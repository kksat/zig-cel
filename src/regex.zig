//! A small regular-expression engine covering the commonly used RE2 syntax
//! subset: literals (UTF-8), '.', character classes with ranges and
//! negation, escapes (\d \D \w \W \s \S \b \B \n \r \t \f \v \a \xHH),
//! anchors (^ $), groups (capturing and (?:...)), alternation, and
//! quantifiers (* + ? {n} {n,} {n,m}) with or without non-greedy '?'.
//!
//! Matching uses a Thompson NFA simulation (Pike VM without captures), so
//! match time is linear in input length times program size -- untrusted
//! patterns cannot cause exponential backtracking. Only a boolean "matches
//! anywhere" result is required, so quantifier greediness is irrelevant and
//! search semantics are implemented by prepending an any-byte loop to the
//! compiled program (a single simulation pass then covers all start
//! positions; `^`/`$` assertions still see true input boundaries).
//!
//! Byte-oriented: '.' is UTF-8 aware; negated classes match non-ASCII bytes
//! individually (documented limitation for exact character-count patterns).

const std = @import("std");
const strsearch = @import("strsearch.zig");

pub const Error = error{ InvalidPattern, TooComplex, OutOfMemory };

const max_program: usize = 8192; // instruction cap
const max_repeat: u32 = 1000; // {n,m} expansion cap

// ---- AST ----

const Node = union(enum) {
    empty: void,
    /// ASCII bitset; `any_high` also matches bytes >= 0x80.
    char: CharMatch,
    /// Byte range (used for UTF-8 sequence matching).
    range: RangeMatch,
    concat: []Node,
    alt: []Node,
    star: *Node,
    plus: *Node,
    opt: *Node,
    /// {min, max}: min copies then (max-min) optionals; max == null means
    /// unbounded (a trailing star).
    repeat: struct { child: *Node, min: u32, max: ?u32 },
    bol: void,
    eol: void,
    word_boundary: bool,
    /// Matches any UTF-8 character except '\n'.
    any: void,
};

const Bitset = [2]u64; // 128 bits for ASCII

const CharMatch = struct { set: Bitset, any_high: bool };
const RangeMatch = struct { lo: u8, hi: u8 };

fn bitsetHas(set: Bitset, c: u8) bool {
    if (c >= 128) return false;
    return (set[c >> 6] >> @intCast(c & 63)) & 1 != 0;
}

fn bitsetSet(set: *Bitset, c: u8) void {
    if (c < 128) set[c >> 6] |= @as(u64, 1) << @intCast(c & 63);
}

fn bitsetSetRange(set: *Bitset, lo: u8, hi: u8) void {
    var c: u16 = lo;
    while (c <= hi and c < 128) : (c += 1) {
        set[@as(u8, @intCast(c)) >> 6] |= @as(u64, 1) << @intCast(c & 63);
    }
}

// ---- pattern parser (to AST) ----

const PatternParser = struct {
    pat: []const u8,
    pos: usize = 0,
    alloc: std.mem.Allocator,
    depth: usize = 0,

    fn peekByte(p: *PatternParser) ?u8 {
        return if (p.pos < p.pat.len) p.pat[p.pos] else null;
    }

    fn nextByte(p: *PatternParser) ?u8 {
        if (p.pos >= p.pat.len) return null;
        const c = p.pat[p.pos];
        p.pos += 1;
        return c;
    }

    fn newNode(p: *PatternParser, n: Node) Error!*Node {
        // Individual allocations are never moved by the arena (unlike
        // ArrayList buffers, which can be remapped), so interior pointers
        // stay valid.
        const node = try p.alloc.create(Node);
        node.* = n;
        return node;
    }

    fn newSlice(p: *PatternParser, kids: []const Node) Error![]Node {
        const s = try p.alloc.alloc(Node, kids.len);
        @memcpy(s, kids);
        return s;
    }

    /// alternation := concat ('|' concat)*
    fn parseAlternation(p: *PatternParser) Error!*Node {
        p.depth += 1;
        defer p.depth -= 1;
        if (p.depth > 200) return error.TooComplex;
        var branches: std.ArrayList(Node) = .empty;
        defer branches.deinit(p.alloc);
        try branches.append(p.alloc, try p.parseConcat());
        while (p.peekByte() == '|') {
            _ = p.nextByte();
            try branches.append(p.alloc, try p.parseConcat());
        }
        if (branches.items.len == 1) {
            const n = branches.items[0];
            // Return a stable pointer: re-append to the node arena.
            return p.newNode(n);
        }
        return p.newNode(.{ .alt = try p.newSlice(branches.items) });
    }

    fn parseConcat(p: *PatternParser) Error!Node {
        var parts: std.ArrayList(Node) = .empty;
        defer parts.deinit(p.alloc);
        while (p.peekByte()) |c| {
            if (c == '|' or c == ')') break;
            try parts.append(p.alloc, try p.parseRepeat());
        }
        if (parts.items.len == 0) return .{ .empty = {} };
        if (parts.items.len == 1) return parts.items[0];
        return .{ .concat = try p.newSlice(parts.items) };
    }

    /// repeat := atom quantifier?
    fn parseRepeat(p: *PatternParser) Error!Node {
        const atom = try p.parseAtom();
        const q = p.peekByte() orelse return atom.*;
        var min: u32 = 0;
        var max: ?u32 = null;
        switch (q) {
            '*' => {
                _ = p.nextByte();
            },
            '+' => {
                _ = p.nextByte();
                min = 1;
            },
            '?' => {
                _ = p.nextByte();
                max = 1;
            },
            '{' => {
                const save = p.pos;
                _ = p.nextByte();
                min = p.parseNumber() catch {
                    p.pos = save;
                    return atom.*;
                };
                if (p.peekByte() == ',') {
                    _ = p.nextByte();
                    if (p.peekByte() == '}') {
                        max = null;
                    } else if (p.peekByte() != null) {
                        max = p.parseNumber() catch {
                            p.pos = save;
                            return atom.*;
                        };
                    } else {
                        p.pos = save;
                        return atom.*;
                    }
                } else {
                    max = min;
                }
                if (p.peekByte() != '}') {
                    p.pos = save;
                    return atom.*;
                }
                _ = p.nextByte();
            },
            else => return atom.*,
        }
        // Non-greedy marker: irrelevant for boolean matching.
        if (p.peekByte() == '?') _ = p.nextByte();

        if (min > max_repeat) return error.TooComplex;
        if (max) |mx| {
            if (mx > max_repeat or mx < min) return error.InvalidPattern;
        }
        if (min == 0 and max == null) return .{ .star = atom };
        if (min == 0 and max == 1) return .{ .opt = atom };
        if (min == 1 and max == null) return .{ .plus = atom };
        return .{ .repeat = .{ .child = atom, .min = min, .max = max } };
    }

    fn parseNumber(p: *PatternParser) Error!u32 {
        var v: u64 = 0;
        const start = p.pos;
        while (p.peekByte()) |c| {
            if (c < '0' or c > '9') break;
            v = v * 10 + (c - '0');
            if (v > 100000) return error.TooComplex;
            p.pos += 1;
        }
        if (p.pos == start) return error.InvalidPattern;
        return @intCast(v);
    }

    fn parseAtom(p: *PatternParser) Error!*Node {
        const c = p.nextByte() orelse return error.InvalidPattern;
        switch (c) {
            '(' => {
                if (p.peekByte() == '?') {
                    _ = p.nextByte();
                    const k = p.nextByte() orelse return error.InvalidPattern;
                    // Only non-capturing groups and harmless flags are
                    // supported; flag-scoped groups are rejected.
                    if (k != ':') return error.InvalidPattern;
                }
                const inner = try p.parseAlternation();
                if (p.nextByte() != ')') return error.InvalidPattern;
                return inner;
            },
            '[' => return p.parseClass(),
            '.' => return p.newNode(.{ .any = {} }),
            '^' => return p.newNode(.{ .bol = {} }),
            '$' => return p.newNode(.{ .eol = {} }),
            '\\' => return p.parseEscape(),
            '*', '+', '?' => return error.InvalidPattern,
            else => {
                if (c >= 0x80) {
                    return p.newNode(.{ .range = .{ .lo = c, .hi = c } });
                }
                var set: Bitset = .{ 0, 0 };
                bitsetSet(&set, c);
                return p.newNode(.{ .char = .{ .set = set, .any_high = false } });
            },
        }
    }

    fn shorthandSet(kind: u8) Bitset {
        var set: Bitset = .{ 0, 0 };
        switch (kind) {
            'd' => bitsetSetRange(&set, '0', '9'),
            'w' => {
                bitsetSetRange(&set, 'a', 'z');
                bitsetSetRange(&set, 'A', 'Z');
                bitsetSetRange(&set, '0', '9');
                bitsetSet(&set, '_');
            },
            's' => {
                bitsetSet(&set, ' ');
                bitsetSet(&set, '\t');
                bitsetSet(&set, '\n');
                bitsetSet(&set, '\r');
                bitsetSet(&set, 0x0b);
                bitsetSet(&set, 0x0c);
            },
            else => unreachable,
        }
        return set;
    }

    fn negateSet(set: Bitset) Bitset {
        var out = set;
        out[0] = ~out[0];
        out[1] = ~out[1];
        return out;
    }

    fn parseEscape(p: *PatternParser) Error!*Node {
        const c = p.nextByte() orelse return error.InvalidPattern;
        switch (c) {
            'd', 'D', 'w', 'W', 's', 'S' => {
                var set = shorthandSet(std.ascii.toLower(c));
                if (std.ascii.isUpper(c)) set = negateSet(set);
                // Negated shorthands also match non-ASCII bytes.
                return p.newNode(.{ .char = .{ .set = set, .any_high = std.ascii.isUpper(c) } });
            },
            'n', 'r', 't', 'f', 'v', 'a', '0' => {
                const b: u8 = switch (c) {
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    'f' => 0x0c,
                    'v' => 0x0b,
                    'a' => 0x07,
                    '0' => 0,
                    else => unreachable,
                };
                var set: Bitset = .{ 0, 0 };
                bitsetSet(&set, b);
                return p.newNode(.{ .char = .{ .set = set, .any_high = false } });
            },
            'x' => {
                const h1 = p.hexDigit() orelse return error.InvalidPattern;
                const h2 = p.hexDigit() orelse return error.InvalidPattern;
                var set: Bitset = .{ 0, 0 };
                bitsetSet(&set, h1 * 16 + h2);
                return p.newNode(.{ .char = .{ .set = set, .any_high = false } });
            },
            'b' => return p.newNode(.{ .word_boundary = true }),
            'B' => return p.newNode(.{ .word_boundary = false }),
            'A' => return p.newNode(.{ .bol = {} }),
            'z' => return p.newNode(.{ .eol = {} }),
            else => {
                // Escaped punctuation matches itself.
                var set: Bitset = .{ 0, 0 };
                bitsetSet(&set, c);
                return p.newNode(.{ .char = .{ .set = set, .any_high = false } });
            },
        }
    }

    fn hexDigit(p: *PatternParser) ?u8 {
        const c = p.nextByte() orelse return null;
        return switch (c) {
            '0'...'9' => c - '0',
            'a'...'f' => c - 'a' + 10,
            'A'...'F' => c - 'A' + 10,
            else => null,
        };
    }

    fn parseClass(p: *PatternParser) Error!*Node {
        var set: Bitset = .{ 0, 0 };
        var negate = false;
        var any_high = false;
        if (p.peekByte() == '^') {
            _ = p.nextByte();
            negate = true;
        }
        var first = true;
        while (true) {
            const c = p.nextByte() orelse return error.InvalidPattern;
            if (c == ']' and !first) break;
            first = false;
            var lo: u8 = c;
            if (c == '\\') {
                const e = p.nextByte() orelse return error.InvalidPattern;
                switch (e) {
                    'd', 'D', 'w', 'W', 's', 'S' => {
                        var sh = shorthandSet(std.ascii.toLower(e));
                        if (std.ascii.isUpper(e)) {
                            sh = negateSet(sh);
                            any_high = true;
                        }
                        set[0] |= sh[0];
                        set[1] |= sh[1];
                        continue;
                    },
                    'n', 'r', 't', 'f', 'v', 'a', '0' => {
                        lo = switch (e) {
                            'n' => '\n',
                            'r' => '\r',
                            't' => '\t',
                            'f' => 0x0c,
                            'v' => 0x0b,
                            'a' => 0x07,
                            '0' => 0,
                            else => unreachable,
                        };
                    },
                    'x' => {
                        const h1 = p.hexDigit() orelse return error.InvalidPattern;
                        const h2 = p.hexDigit() orelse return error.InvalidPattern;
                        lo = h1 * 16 + h2;
                    },
                    'b' => lo = 0x08,
                    else => lo = e,
                }
            } else if (c >= 0x80) {
                // Non-ASCII literal byte: include it via any_high? No --
                // classes are byte-exact; add by range.
                set[1] |= @as(u64, 1) << @intCast(c - 64);
                continue;
            }
            // Range?
            if (p.peekByte() == '-' and p.pos + 1 < p.pat.len and p.pat[p.pos + 1] != ']') {
                _ = p.nextByte(); // '-'
                var hi = p.nextByte() orelse return error.InvalidPattern;
                if (hi == '\\') {
                    const e = p.nextByte() orelse return error.InvalidPattern;
                    hi = switch (e) {
                        'n' => '\n',
                        'r' => '\r',
                        't' => '\t',
                        else => e,
                    };
                }
                if (hi < lo) return error.InvalidPattern;
                bitsetSetRange(&set, lo, hi);
                continue;
            }
            bitsetSet(&set, lo);
        }
        if (negate) {
            set = negateSet(set);
            any_high = true;
        }
        return p.newNode(.{ .char = .{ .set = set, .any_high = any_high } });
    }
};

// ---- codegen (AST -> NFA program) ----

const Inst = union(enum) {
    /// Consume one byte matching the bitset (plus any byte >= 0x80 when
    /// `any_high`).
    char: CharMatch,
    /// Consume one byte in [lo, hi].
    range: RangeMatch,
    /// Try continuation `a` first, then `b`.
    split: struct { a: u32, b: u32 },
    jmp: u32,
    /// Assert position 0.
    bol: void,
    /// Assert position == input length.
    eol: void,
    word_boundary: bool,
    match: void,
};

const CodeGen = struct {
    prog: []Inst,
    len: u32 = 0,

    fn emit(g: *CodeGen, inst: Inst) Error!u32 {
        if (g.len >= g.prog.len) return error.TooComplex;
        g.prog[g.len] = inst;
        g.len += 1;
        return g.len - 1;
    }

    fn here(g: *CodeGen) u32 {
        return g.len;
    }

    fn gen(g: *CodeGen, node: *const Node) Error!void {
        switch (node.*) {
            .empty => {},
            .char => |c| _ = try g.emit(.{ .char = c }),
            .range => |r| _ = try g.emit(.{ .range = r }),
            .bol => _ = try g.emit(.{ .bol = {} }),
            .eol => _ = try g.emit(.{ .eol = {} }),
            .word_boundary => |w| _ = try g.emit(.{ .word_boundary = w }),
            .any => {
                // Any UTF-8 character except '\n':
                //   split(ascii, mb)
                // ascii: one char-inst matching all ASCII except '\n'
                // mb: lead [C2-F4], cont [80-BF], then up to two more
                //     optional continuation bytes.
                const s = try g.emit(.{ .split = .{ .a = 0, .b = 0 } });
                g.prog[s].split.a = g.here();
                var ascii: Bitset = .{ ~@as(u64, 0), ~@as(u64, 0) };
                ascii[0] &= ~(@as(u64, 1) << '\n');
                _ = try g.emit(.{ .char = .{ .set = ascii, .any_high = false } });
                const j = try g.emit(.{ .jmp = 0 });
                const mb = g.here();
                _ = try g.emit(.{ .range = .{ .lo = 0xC2, .hi = 0xF4 } }); // lead
                _ = try g.emit(.{ .range = .{ .lo = 0x80, .hi = 0xBF } }); // cont 1
                const s2 = try g.emit(.{ .split = .{ .a = 0, .b = 0 } });
                g.prog[s2].split.a = g.here();
                _ = try g.emit(.{ .range = .{ .lo = 0x80, .hi = 0xBF } }); // cont 2
                const s3 = try g.emit(.{ .split = .{ .a = 0, .b = 0 } });
                g.prog[s3].split.a = g.here();
                _ = try g.emit(.{ .range = .{ .lo = 0x80, .hi = 0xBF } }); // cont 3
                const end = g.here();
                g.prog[s].split.b = mb;
                g.prog[j].jmp = end;
                g.prog[s2].split.b = end;
                g.prog[s3].split.b = end;
            },
            .concat => |kids| {
                for (kids) |*k| try g.gen(k);
            },
            .alt => |branches| {
                // s_i: split(branch_i, s_{i+1}); branch_i; jmp end; ... last
                // branch falls through to end.
                if (branches.len > 128) return error.TooComplex;
                var jmps: [128]u32 = undefined;
                var splits: [128]u32 = undefined;
                var branch_start: [129]u32 = undefined;
                var nj: usize = 0;
                var ns: usize = 0;
                for (branches, 0..) |*b, i| {
                    if (i + 1 < branches.len) {
                        const s = try g.emit(.{ .split = .{ .a = 0, .b = 0 } });
                        splits[ns] = s;
                        ns += 1;
                        g.prog[s].split.a = g.here();
                    }
                    branch_start[i] = g.here();
                    try g.gen(b);
                    const j = try g.emit(.{ .jmp = 0 });
                    jmps[nj] = j;
                    nj += 1;
                }
                const end = g.here();
                for (jmps[0..nj]) |j| g.prog[j].jmp = end;
                // The split guarding branch k jumps to branch k+1's start.
                for (splits[0..ns], 0..) |s, k| {
                    g.prog[s].split.b = branch_start[k + 1];
                }
            },
            .star => |child| {
                // s: split(s+1, end); child; jmp s; end:
                const s = try g.emit(.{ .split = .{ .a = 0, .b = 0 } });
                g.prog[s].split.a = g.here();
                try g.gen(child);
                _ = try g.emit(.{ .jmp = s });
                g.prog[s].split.b = g.here();
            },
            .plus => |child| {
                const body = g.here();
                try g.gen(child);
                const s = try g.emit(.{ .split = .{ .a = body, .b = 0 } });
                g.prog[s].split.b = g.here();
            },
            .opt => |child| {
                const s = try g.emit(.{ .split = .{ .a = 0, .b = 0 } });
                g.prog[s].split.a = g.here();
                try g.gen(child);
                g.prog[s].split.b = g.here();
            },
            .repeat => |rep| {
                var i: u32 = 0;
                while (i < rep.min) : (i += 1) try g.gen(rep.child);
                if (rep.max) |mx| {
                    var opt = mx - rep.min;
                    while (opt > 0) : (opt -= 1) {
                        const s = try g.emit(.{ .split = .{ .a = 0, .b = 0 } });
                        g.prog[s].split.a = g.here();
                        try g.gen(rep.child);
                        g.prog[s].split.b = g.here();
                    }
                } else {
                    const star_node = Node{ .star = rep.child };
                    try g.gen(&star_node);
                }
            },
        }
    }
};

// ---- compiled regex + Pike VM ----

pub const Regex = struct {
    pattern: []const u8 = "",
    prog: []Inst,
    /// Simulation entry point: 0 for the search prefix loop, or past it
    /// when the pattern is anchored (`^...`), skipping useless thread
    /// spawns at every input position.
    entry: u32 = 0,
    /// Pure-literal fast path when the pattern is just optional `^` + literal
    /// bytes + optional `$` (dispatches directly to `std.mem` SIMD ops).
    literal: ?LiteralFast = null,
    /// Required starting literal prefix for unanchored patterns (enables
    /// SIMD substring prefiltering when the lazy DFA is in its idle start state).
    start_prefix: [32]u8 = undefined,
    start_prefix_len: u8 = 0,
    /// True when the NFA has no word-boundary assertions and can run the
    /// byte-class lazy DFA.
    dfa_eligible: bool = false,
    /// Allocator that owns this regex (for lazy DFA / Pike-VM scratch).
    owner: ?std.mem.Allocator = null,
    /// Lazily allocated byte-class DFA cache (bounded; falls back to Pike VM
    /// on overflow so matching stays linear-time).
    dfa: ?*LazyDfa = null,
    /// Lazily allocated simulation scratch, reused across matches. Makes
    /// `matches` non-thread-safe per Regex (compile one per thread).
    scratch: ?*Scratch = null,

    const LiteralFast = struct {
        buf: [64]u8 = undefined,
        len: u8 = 0,
        anchored_start: bool = false,
        anchored_end: bool = false,

        fn slice(self: *const LiteralFast) []const u8 {
            return self.buf[0..self.len];
        }
    };

    fn singleByteOf(inst: Inst) ?u8 {
        switch (inst) {
            .char => |cc| {
                if (cc.any_high) return null;
                const p0 = @popCount(cc.set[0]);
                const p1 = @popCount(cc.set[1]);
                if (p0 == 1 and p1 == 0) return @intCast(@ctz(cc.set[0]));
                if (p0 == 0 and p1 == 1) return @intCast(64 + @ctz(cc.set[1]));
                return null;
            },
            .range => |br| return if (br.lo == br.hi) br.lo else null,
            else => return null,
        }
    }

    fn detectLiteral(prog: []const Inst, pat_start: u32) ?LiteralFast {
        var lit = LiteralFast{};
        var pc: usize = pat_start;
        if (pc < prog.len and prog[pc] == .bol) {
            lit.anchored_start = true;
            pc += 1;
        }
        while (pc < prog.len) : (pc += 1) {
            if (prog[pc] == .eol) {
                lit.anchored_end = true;
                pc += 1;
                break;
            }
            if (prog[pc] == .match) break;
            const b = singleByteOf(prog[pc]) orelse return null;
            if (lit.len >= lit.buf.len) return null;
            lit.buf[lit.len] = b;
            lit.len += 1;
        }
        if (pc < prog.len and prog[pc] == .match) return lit;
        return null;
    }

    /// Compile a pattern. The program is allocated in `alloc`.
    pub fn compile(alloc: std.mem.Allocator, pattern: []const u8) Error!Regex {
        // Parse into a scratch arena: the AST is built with interior
        // pointers, which an arena keeps stable (its ArrayList growth never
        // moves prior allocations).
        var arena = std.heap.ArenaAllocator.init(alloc);
        defer arena.deinit();
        var p = PatternParser{ .pat = pattern, .alloc = arena.allocator() };
        const root = try p.parseAlternation();
        if (p.pos != pattern.len) return error.InvalidPattern;

        var g = CodeGen{ .prog = try alloc.alloc(Inst, max_program) };
        errdefer alloc.free(g.prog);
        // Reserve the search-prefix slots (split / any-byte / jmp); they
        // are filled below unless the pattern is anchored.
        const s = try g.emit(.{ .split = .{ .a = 0, .b = 0 } });
        _ = try g.emit(.{ .char = .{ .set = .{ ~@as(u64, 0), ~@as(u64, 0) }, .any_high = true } });
        _ = try g.emit(.{ .jmp = s });
        g.prog[s].split.b = g.here();
        const pat_start = g.here();
        try g.gen(root);
        _ = try g.emit(.{ .match = {} });
        var entry: u32 = 0;
        if (pat_start < g.len and g.prog[pat_start] == .bol) {
            // Anchored pattern: start directly at the pattern, skipping the
            // search loop (threads from other positions would die at `^`).
            entry = pat_start;
        } else {
            // Search prefix: loop over any byte so one pass covers all
            // start positions.
            g.prog[s].split.a = s + 1;
        }
        const prog = try alloc.realloc(g.prog, g.len);
        const lit = detectLiteral(prog, pat_start);
        var has_wb = false;
        for (prog[entry..]) |inst| {
            if (inst == .word_boundary) {
                has_wb = true;
                break;
            }
        }
        var start_prefix: [32]u8 = undefined;
        var start_prefix_len: u8 = 0;
        if (entry == 0 and lit == null) {
            var pc: usize = pat_start;
            while (pc < prog.len and start_prefix_len < start_prefix.len) : (pc += 1) {
                const b = singleByteOf(prog[pc]) orelse break;
                start_prefix[start_prefix_len] = b;
                start_prefix_len += 1;
            }
        }
        return .{
            .pattern = pattern,
            .prog = prog,
            .entry = entry,
            .literal = lit,
            .start_prefix = start_prefix,
            .start_prefix_len = start_prefix_len,
            .dfa_eligible = lit == null and !has_wb,
            .owner = alloc,
        };
    }

    pub fn deinit(r: *Regex, alloc: std.mem.Allocator) void {
        alloc.free(r.prog);
        if (r.dfa) |d| {
            if (r.owner) |o| {
                d.deinit(o);
                o.destroy(d);
            }
        }
        r.dfa = null;
        if (r.scratch) |s| {
            if (r.owner) |o| {
                o.free(s.dense[0]);
                o.free(s.seen[0]);
                o.free(s.dense[1]);
                o.free(s.seen[1]);
                o.destroy(s);
            }
        }
        r.scratch = null;
    }

    /// Bounded direct-indexed lazy DFA. States are 1-byte ids in `0..251`
    /// with 256-byte direct rows (`trans[(state << 8) | byte]`) so the hot
    /// loop performs a single table lookup and a single sentinel check per
    /// byte with zero multiplication or byte-class indirection. Rows are
    /// allocated lazily in chunks; exceeding `max_states` falls back to the
    /// Pike VM, preserving guaranteed linear-time matching.
    const LazyDfa = struct {
        const max_states: u16 = 252;
        const special_min: u8 = 253;
        const unknown_state: u8 = 253;
        const dead_state: u8 = 254;
        const match_state: u8 = 255;

        byte_class: [256]u8,
        class_rep: [256]u8,
        num_classes: u16,
        match_empty: bool,
        start_state: u8,
        n_states: u16 = 0,
        cap_states: u16 = 0,
        /// Direct 256-entry transition rows: `trans[(state << 8) | byte]`.
        trans: []u8,
        /// Whether reaching end-of-input in `state` accepts (via `.eol`).
        accept_eol: [max_states]bool = @splat(false),
        /// Stored sorted consuming NFA PCs per DFA state (for lazy expansion).
        state_off: [max_states]u32 = @splat(0),
        state_len: [max_states]u32 = @splat(0),
        state_hash: [max_states]u64 = @splat(0),
        pcs_pool: std.ArrayList(u32) = .empty,
        /// Scratch for closure computation (reused across cache misses).
        seen: []u32,
        gen: u32 = 1,
        tmp_pcs: []u32,
        work: [512]u32 = undefined,

        fn init(alloc: std.mem.Allocator, r: *const Regex) Error!*LazyDfa {
            const d = try alloc.create(LazyDfa);
            errdefer alloc.destroy(d);
            var byte_class: [256]u8 = @splat(0);
            var num_classes: u16 = 1;
            // Partition 0..255 into exact equivalence classes with respect
            // to all char/range instructions in the NFA.
            for (r.prog[r.entry..]) |inst| {
                if (inst != .char and inst != .range) continue;
                var has_yes: [256]bool = @splat(false);
                var has_no: [256]bool = @splat(false);
                for (0..256) |bi| {
                    const b: u8 = @intCast(bi);
                    const m = instMatchesByte(inst, b);
                    if (m) has_yes[byte_class[b]] = true else has_no[byte_class[b]] = true;
                }
                var remap: [256]u8 = undefined;
                for (0..num_classes) |ci| {
                    remap[ci] = @intCast(ci);
                    if (has_yes[ci] and has_no[ci] and num_classes < 256) {
                        remap[ci] = @intCast(num_classes);
                        num_classes += 1;
                    }
                }
                for (0..256) |bi| {
                    const b: u8 = @intCast(bi);
                    const c = byte_class[b];
                    if (remap[c] != c and instMatchesByte(inst, b)) {
                        byte_class[b] = remap[c];
                    }
                }
            }
            var class_rep: [256]u8 = @splat(0);
            var seen_cls: [256]bool = @splat(false);
            for (0..256) |bi| {
                const b: u8 = @intCast(bi);
                const c = byte_class[b];
                if (!seen_cls[c]) {
                    seen_cls[c] = true;
                    class_rep[c] = b;
                }
            }
            const init_cap: u16 = 16;
            const trans = try alloc.alloc(u8, @as(usize, init_cap) * 256);
            errdefer alloc.free(trans);
            const seen = try alloc.alloc(u32, r.prog.len);
            errdefer alloc.free(seen);
            @memset(seen, 0);
            const tmp_pcs = try alloc.alloc(u32, r.prog.len);
            errdefer alloc.free(tmp_pcs);

            d.* = .{
                .byte_class = byte_class,
                .class_rep = class_rep,
                .num_classes = num_classes,
                .match_empty = false,
                .start_state = dead_state,
                .cap_states = init_cap,
                .trans = trans,
                .seen = seen,
                .tmp_pcs = tmp_pcs,
            };
            // Empty-input match check (at_bol = true, at_eol = true).
            d.match_empty = d.closure(r, &.{r.entry}, true, true).matched;
            // Non-empty start state (at_bol = true, at_eol = false).
            const res = d.closure(r, &.{r.entry}, true, false);
            if (res.matched) {
                d.start_state = match_state;
            } else {
                const eol_ok = d.closure(r, &.{r.entry}, true, true).matched;
                d.start_state = d.internState(alloc, res.pcs, eol_ok) orelse dead_state;
            }
            return d;
        }

        fn deinit(d: *LazyDfa, alloc: std.mem.Allocator) void {
            alloc.free(d.trans);
            alloc.free(d.seen);
            alloc.free(d.tmp_pcs);
            d.pcs_pool.deinit(alloc);
        }

        inline fn instMatchesByte(inst: Inst, b: u8) bool {
            return switch (inst) {
                .char => |cc| bitsetHas(cc.set, b) or (cc.any_high and b >= 0x80),
                .range => |br| b >= br.lo and b <= br.hi,
                else => false,
            };
        }

        const ClosureResult = struct {
            pcs: []u32,
            matched: bool,
            accept_eol: bool,
        };

        /// Compute epsilon closure from `seeds`, recording only consuming
        /// instructions (`char`/`range`) and whether `.match` is reached
        /// (directly or via `.eol` when `check_eol_separately`).
        fn closure(d: *LazyDfa, r: *const Regex, seeds: []const u32, at_bol: bool, at_eol: bool) ClosureResult {
            d.gen +%= 1;
            if (d.gen == 0) {
                @memset(d.seen, 0);
                d.gen = 1;
            }
            var depth: usize = 0;
            for (seeds) |s| {
                if (depth < d.work.len) {
                    d.work[depth] = s;
                    depth += 1;
                }
            }
            var count: usize = 0;
            var matched = false;
            var eol_seeds: [64]u32 = undefined;
            var n_eol_seeds: usize = 0;
            while (depth > 0) {
                depth -= 1;
                const pc = d.work[depth];
                if (d.seen[pc] == d.gen) continue;
                d.seen[pc] = d.gen;
                switch (r.prog[pc]) {
                    .match => matched = true,
                    .char, .range => {
                        d.tmp_pcs[count] = pc;
                        count += 1;
                    },
                    .jmp => |t| {
                        if (depth < d.work.len) {
                            d.work[depth] = t;
                            depth += 1;
                        }
                    },
                    .split => |sp2| {
                        if (depth < d.work.len) {
                            d.work[depth] = sp2.b;
                            depth += 1;
                        }
                        if (depth < d.work.len) {
                            d.work[depth] = sp2.a;
                            depth += 1;
                        }
                    },
                    .bol => {
                        if (at_bol and depth < d.work.len) {
                            d.work[depth] = pc + 1;
                            depth += 1;
                        }
                    },
                    .eol => {
                        if (at_eol) {
                            if (depth < d.work.len) {
                                d.work[depth] = pc + 1;
                                depth += 1;
                            }
                        } else if (n_eol_seeds < eol_seeds.len) {
                            eol_seeds[n_eol_seeds] = pc + 1;
                            n_eol_seeds += 1;
                        }
                    },
                    .word_boundary => {},
                }
            }
            var accept_eol = matched;
            if (!accept_eol and n_eol_seeds > 0) {
                // Check if any pending `.eol` continuation reaches `.match`.
                d.gen +%= 1;
                if (d.gen == 0) {
                    @memset(d.seen, 0);
                    d.gen = 1;
                }
                depth = 0;
                for (eol_seeds[0..n_eol_seeds]) |es| {
                    if (depth < d.work.len) {
                        d.work[depth] = es;
                        depth += 1;
                    }
                }
                while (depth > 0) {
                    depth -= 1;
                    const pc = d.work[depth];
                    if (d.seen[pc] == d.gen) continue;
                    d.seen[pc] = d.gen;
                    switch (r.prog[pc]) {
                        .match => {
                            accept_eol = true;
                            break;
                        },
                        .jmp => |t| {
                            if (depth < d.work.len) {
                                d.work[depth] = t;
                                depth += 1;
                            }
                        },
                        .split => |sp2| {
                            if (depth < d.work.len) {
                                d.work[depth] = sp2.b;
                                depth += 1;
                            }
                            if (depth < d.work.len) {
                                d.work[depth] = sp2.a;
                                depth += 1;
                            }
                        },
                        .eol => {
                            if (depth < d.work.len) {
                                d.work[depth] = pc + 1;
                                depth += 1;
                            }
                        },
                        else => {},
                    }
                }
            }
            std.mem.sort(u32, d.tmp_pcs[0..count], {}, std.sort.asc(u32));
            return .{ .pcs = d.tmp_pcs[0..count], .matched = matched, .accept_eol = accept_eol };
        }

        fn internState(d: *LazyDfa, alloc: std.mem.Allocator, pcs: []const u32, accept_eol: bool) ?u8 {
            if (pcs.len == 0 and !accept_eol) return dead_state;
            var h: u64 = if (accept_eol) 0x9E3779B97F4A7C15 else 0x517CC1B727220A95;
            for (pcs) |pc| h = (h ^ pc) *% 0x100000001B3;
            for (0..d.n_states) |si| {
                if (d.state_hash[si] == h and d.accept_eol[si] == accept_eol and d.state_len[si] == pcs.len) {
                    const existing = d.pcs_pool.items[d.state_off[si]..][0..d.state_len[si]];
                    if (std.mem.eql(u32, existing, pcs)) return @intCast(si);
                }
            }
            if (d.n_states >= max_states) return null;
            if (d.n_states >= d.cap_states) {
                const new_cap: u16 = @min(max_states, d.cap_states * 2);
                d.trans = alloc.realloc(d.trans, @as(usize, new_cap) * 256) catch return null;
                d.cap_states = new_cap;
            }
            const id: u8 = @intCast(d.n_states);
            const off: u32 = @intCast(d.pcs_pool.items.len);
            d.pcs_pool.appendSlice(alloc, pcs) catch return null;
            d.state_off[id] = off;
            d.state_len[id] = @intCast(pcs.len);
            d.state_hash[id] = h;
            d.accept_eol[id] = accept_eol;
            @memset(d.trans[@as(usize, id) << 8 ..][0..256], unknown_state);
            d.n_states += 1;
            return id;
        }

        fn computeNext(d: *LazyDfa, r: *const Regex, state: u8, byte: u8) ?u8 {
            const alloc = r.owner orelse return null;
            const cls = d.byte_class[byte];
            const rep = d.class_rep[cls];
            const src_pcs = d.pcs_pool.items[d.state_off[state]..][0..d.state_len[state]];
            var next_seeds: [512]u32 = undefined;
            var n_seeds: usize = 0;
            for (src_pcs) |pc| {
                if (instMatchesByte(r.prog[pc], rep)) {
                    if (n_seeds >= next_seeds.len) return null;
                    next_seeds[n_seeds] = pc + 1;
                    n_seeds += 1;
                }
            }
            const res = d.closure(r, next_seeds[0..n_seeds], false, false);
            const next_id: u8 = if (res.matched)
                match_state
            else
                (d.internState(alloc, res.pcs, res.accept_eol) orelse return null);
            const row = d.trans[@as(usize, state) << 8 ..][0..256];
            for (0..256) |bi| {
                if (d.byte_class[bi] == cls) row[bi] = next_id;
            }
            return next_id;
        }
    };

    /// Pike-VM scratch: two thread lists with generation-stamped `seen`
    /// arrays (no clearing between steps), swapped by index.
    pub const Scratch = struct {
        dense: [2][]u32,
        seen: [2][]u32,
        gen: [2]u32,
        count: [2]usize,
        cur: usize,
        work: [512]u32 = undefined,
    };

    fn ensureScratch(r: *Regex) Error!void {
        if (r.scratch != null) return;
        const alloc = r.owner orelse return error.OutOfMemory;
        const s = try alloc.create(Scratch);
        errdefer alloc.destroy(s);
        const n = r.prog.len;
        s.* = .{
            .dense = .{ try alloc.alloc(u32, n), try alloc.alloc(u32, n) },
            .seen = .{ try alloc.alloc(u32, n), try alloc.alloc(u32, n) },
            .gen = .{ 1, 1 },
            .count = .{ 0, 0 },
            .cur = 0,
        };
        @memset(s.seen[0], 0);
        @memset(s.seen[1], 0);
        r.scratch = s;
    }

    fn ensureDfa(r: *Regex) Error!*LazyDfa {
        if (r.dfa) |d| return d;
        const alloc = r.owner orelse return error.OutOfMemory;
        const d = try LazyDfa.init(alloc, r);
        r.dfa = d;
        return d;
    }

    /// Report whether the regex matches anywhere in `input`.
    pub fn matches(r: *Regex, input: []const u8) bool {
        if (r.literal) |*lit| {
            const pat = lit.slice();
            if (lit.anchored_start and lit.anchored_end) return std.mem.eql(u8, input, pat);
            if (lit.anchored_start) return std.mem.startsWith(u8, input, pat);
            if (lit.anchored_end) return std.mem.endsWith(u8, input, pat);
            return pat.len == 0 or strsearch.indexOf(input, pat) != null;
        }
        if (r.prog.len == 0) return false;
        if (r.dfa_eligible) {
            if (r.ensureDfa()) |d| {
                if (input.len == 0) return d.match_empty;
                var state = d.start_state;
                if (state >= LazyDfa.special_min) return state == LazyDfa.match_state;
                var trans = d.trans;
                var sp: usize = 0;
                if (r.start_prefix_len > 0 and !d.accept_eol[state]) {
                    const prefix = r.start_prefix[0..r.start_prefix_len];
                    while (sp < input.len) {
                        if (state == 0) {
                            sp = strsearch.indexOfPos(input, sp, prefix) orelse return false;
                        }
                        var next = trans[(@as(usize, state) << 8) | input[sp]];
                        if (next >= LazyDfa.special_min) {
                            if (next == LazyDfa.unknown_state) {
                                next = d.computeNext(r, state, input[sp]) orelse return r.matchesPike(input);
                                trans = d.trans;
                            }
                            if (next == LazyDfa.match_state) return true;
                            if (next == LazyDfa.dead_state) return false;
                        }
                        state = next;
                        sp += 1;
                    }
                    return d.accept_eol[state];
                }
                while (sp < input.len) {
                    // 4x-unrolled hot transition loop: single lookup + single sentinel check per byte.
                    while (sp + 4 <= input.len) {
                        const s1 = trans[(@as(usize, state) << 8) | input[sp]];
                        if (s1 >= LazyDfa.special_min) break;
                        const s2 = trans[(@as(usize, s1) << 8) | input[sp + 1]];
                        if (s2 >= LazyDfa.special_min) {
                            state = s1;
                            sp += 1;
                            break;
                        }
                        const s3 = trans[(@as(usize, s2) << 8) | input[sp + 2]];
                        if (s3 >= LazyDfa.special_min) {
                            state = s2;
                            sp += 2;
                            break;
                        }
                        const s4 = trans[(@as(usize, s3) << 8) | input[sp + 3]];
                        if (s4 >= LazyDfa.special_min) {
                            state = s3;
                            sp += 3;
                            break;
                        }
                        state = s4;
                        sp += 4;
                    }
                    if (sp >= input.len) break;
                    var next = trans[(@as(usize, state) << 8) | input[sp]];
                    if (next >= LazyDfa.special_min) {
                        if (next == LazyDfa.unknown_state) {
                            next = d.computeNext(r, state, input[sp]) orelse return r.matchesPike(input);
                            trans = d.trans;
                        }
                        if (next == LazyDfa.match_state) return true;
                        if (next == LazyDfa.dead_state) return false;
                    }
                    state = next;
                    sp += 1;
                }
                return d.accept_eol[state];
            } else |_| {}
        }
        return r.matchesPike(input);
    }

    fn matchesPike(r: *Regex, input: []const u8) bool {
        r.ensureScratch() catch return false;
        const s = r.scratch.?;
        var a = s.cur;
        s.gen[a] +%= 1;
        s.count[a] = 0;
        if (addThread(r, s, a, r.entry, input, 0)) return true;
        var sp: usize = 0;
        while (true) {
            const count = s.count[a];
            const dense = s.dense[a];
            if (sp >= input.len or count == 0) return false;
            const c = input[sp];
            const b = 1 - a;
            s.gen[b] +%= 1;
            s.count[b] = 0;
            for (dense[0..count]) |pc| {
                switch (r.prog[pc]) {
                    .char => |cc| {
                        if (bitsetHas(cc.set, c) or (cc.any_high and c >= 0x80)) {
                            if (addThread(r, s, b, pc + 1, input, sp + 1)) return true;
                        }
                    },
                    .range => |br| {
                        if (c >= br.lo and c <= br.hi) {
                            if (addThread(r, s, b, pc + 1, input, sp + 1)) return true;
                        }
                    },
                    else => {},
                }
            }
            a = b;
            sp += 1;
        }
    }

    fn isWordChar(c: u8) bool {
        return (c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z') or (c >= '0' and c <= '9') or c == '_';
    }

    /// Epsilon closure using `s.work` (avoids per-call stack init and only
    /// appends consuming instructions to `dense`). Returns true immediately
    /// when `.match` is reached.
    fn addThread(r: *Regex, s: *Scratch, list: usize, pc_in: u32, input: []const u8, pos: usize) bool {
        const stack = &s.work;
        var depth: usize = 0;
        stack[depth] = pc_in;
        depth += 1;
        while (depth > 0) {
            depth -= 1;
            const pc = stack[depth];
            if (s.seen[list][pc] == s.gen[list]) continue;
            s.seen[list][pc] = s.gen[list];
            switch (r.prog[pc]) {
                .match => return true,
                .char, .range => {
                    s.dense[list][s.count[list]] = pc;
                    s.count[list] += 1;
                },
                .jmp => |t| {
                    if (depth < stack.len) {
                        stack[depth] = t;
                        depth += 1;
                    }
                },
                .split => |sp2| {
                    if (depth < stack.len) {
                        stack[depth] = sp2.b;
                        depth += 1;
                    }
                    if (depth < stack.len) {
                        stack[depth] = sp2.a;
                        depth += 1;
                    }
                },
                .bol => {
                    if (pos == 0 and depth < stack.len) {
                        stack[depth] = pc + 1;
                        depth += 1;
                    }
                },
                .eol => {
                    if (pos == input.len and depth < stack.len) {
                        stack[depth] = pc + 1;
                        depth += 1;
                    }
                },
                .word_boundary => |want| {
                    const before = pos > 0 and isWordChar(input[pos - 1]);
                    const after = pos < input.len and isWordChar(input[pos]);
                    const boundary = before != after;
                    if (boundary == want and depth < stack.len) {
                        stack[depth] = pc + 1;
                        depth += 1;
                    }
                },
            }
        }
        return false;
    }
};

test {
    _ = tests;
}

const tests = struct {
    const testing = std.testing;

    fn m(pattern: []const u8, input: []const u8) !bool {
        var re = try Regex.compile(testing.allocator, pattern);
        defer re.deinit(testing.allocator);
        return re.matches(input);
    }

    test "literals and dot" {
        try testing.expect(try m("ubb", "hubba"));
        try testing.expect(!try m("ubb", "humba"));
        try testing.expect(try m("", "cows"));
        try testing.expect(try m("bc", "abcd"));
        try testing.expect(try m("a.c", "abc"));
        try testing.expect(!try m("a.c", "ac"));
        try testing.expect(!try m("a.c", "a\nc"));
    }

    test "alternation and groups" {
        try testing.expect(try m("foo|bar", "xfoox"));
        try testing.expect(try m("gr(a|e)y", "grey"));
        try testing.expect(try m("gr(a|e)y", "gray"));
        try testing.expect(!try m("gr(a|e)y", "groy"));
        try testing.expect(try m("(a|b)+", "cbab"));
        try testing.expect(try m("ba(na)*", "banana"));
        try testing.expect(try m("ba(na)*", "ba"));
        try testing.expect(!try m("ba(na)+", "ba"));
        try testing.expect(try m("^(a|b)*$", "abab"));
        try testing.expect(!try m("^(a|b)*$", "aba c"));
    }

    test "classes" {
        try testing.expect(try m("[xyz]+", "zzyyx"));
        try testing.expect(!try m("[abc]+$", "zzyyx"));
        try testing.expect(try m("[abc]+", "xaybc"));
        try testing.expect(!try m("[abc]+", "zzyyx"));
        try testing.expect(try m("[a-z]+", "123abc"));
        try testing.expect(try m("[^0-9]+", "abc"));
        try testing.expect(!try m("^[^0-9]+$", "ab1c"));
        try testing.expect(try m("\\d+", "abc123"));
        try testing.expect(try m("\\w+", "  hi_ "));
        try testing.expect(try m("\\s", "a b"));
        try testing.expect(try m("[]a]", "]"));
    }

    test "anchors and boundaries" {
        try testing.expect(try m("^abc", "abcdef"));
        try testing.expect(!try m("^abc", "xabc"));
        try testing.expect(try m("def$", "abcdef"));
        try testing.expect(!try m("def$", "defx"));
        try testing.expect(try m("^$", ""));
        try testing.expect(try m("\\bfoo\\b", "a foo b"));
        try testing.expect(!try m("\\bfoo\\b", "afoob"));
        try testing.expect(!try m("^abc$", "abcd"));
    }

    test "quantifiers" {
        try testing.expect(try m("a{2,3}", "caaat"));
        try testing.expect(!try m("^a{2,3}$", "aaaa"));
        try testing.expect(try m("^a{2,}$", "aaaa"));
        try testing.expect(!try m("^a{2,}$", "a"));
        try testing.expect(try m("^a?$", ""));
        try testing.expect(try m("^a?$", "a"));
        try testing.expect(!try m("^a?$", "aa"));
        try testing.expect(try m("colou?r", "color"));
        try testing.expect(try m("colou?r", "colour"));
        try testing.expect(!try m("^a{0}$", "a"));
    }

    test "unicode" {
        try testing.expect(try m("a+", "mañana"));
        try testing.expect(try m("ñ+", "mañana"));
        try testing.expect(try m("(a|😀){2}", "🐱😀😀"));
        try testing.expect(!try m("(a|😀){2}", "🐱😀"));
        try testing.expect(try m("^.$", "😀"));
        try testing.expect(!try m("^..$", "😀"));
        try testing.expect(try m("^.$", "é"));
    }

    test "invalid patterns" {
        try testing.expectError(error.InvalidPattern, Regex.compile(testing.allocator, "("));
        try testing.expectError(error.InvalidPattern, Regex.compile(testing.allocator, "a)"));
        try testing.expectError(error.InvalidPattern, Regex.compile(testing.allocator, "[a"));
        try testing.expectError(error.InvalidPattern, Regex.compile(testing.allocator, "*a"));
    }

    test "linear time on adversarial input" {
        // Classic catastrophic-backtracking pattern for backtracking engines.
        var re = try Regex.compile(testing.allocator, "(a+)+b");
        defer re.deinit(testing.allocator);
        const big = try testing.allocator.alloc(u8, 500);
        defer testing.allocator.free(big);
        @memset(big, 'a');
        try testing.expect(!re.matches(big));
    }

    test "lazy dfa edge cases and pike fallback" {
        // Pure-literal fast paths (unanchored, ^, $, ^...$, empty).
        try testing.expect(try m("gateway", "services/payments-gateway/health"));
        try testing.expect(!try m("gateway", "services/payments/health"));
        try testing.expect(try m("^/api/", "/api/v2/items"));
        try testing.expect(!try m("^/api/", "x/api/v2/items"));
        try testing.expect(try m("health$", "/api/health"));
        try testing.expect(!try m("health$", "/api/healthz"));
        try testing.expect(try m("^exact$", "exact"));
        try testing.expect(!try m("^exact$", "exact!"));
        // Unanchored start_byte skip with repeated false starts.
        try testing.expect(try m("env=prod-[a-z]+-[0-9]+", "eeeenv=dev-x-1&env=prod-app-42"));
        try testing.expect(!try m("env=prod-[a-z]+-[0-9]+", "eeeenv=dev-x-1"));
        // Alternation with mixed anchors.
        try testing.expect(try m("^foo|bar$", "fooxxx"));
        try testing.expect(try m("^foo|bar$", "xxxbar"));
        try testing.expect(!try m("^foo|bar$", "xfooxbarx"));
        // Pattern whose subset construction exceeds 256 DFA states falls back
        // cleanly to the Pike VM without losing accuracy.
        var re = try Regex.compile(testing.allocator, "1[01]{9}$");
        defer re.deinit(testing.allocator);
        var buf: [512]u8 = undefined;
        for (&buf, 0..) |*b, i| b.* = if ((i *% 7 + 3) % 2 == 0) '0' else '1';
        @memcpy(buf[buf.len - 10 ..], "1010101010");
        try testing.expect(re.matches(&buf));
        buf[buf.len - 10] = '0';
        try testing.expect(!re.matches(&buf));
    }
};
