//! Bytecode compiler and stack VM for CEL.
//!
//! `compile` lowers an arena AST to a flat instruction stream with:
//! - interned function ids (no name dispatch at eval time),
//! - a constant pool with compile-time constant folding (arithmetic on
//!   literals, literal list/map construction, string concatenation),
//! - precompiled regexes for constant `matches()` patterns,
//! - lexical slots for comprehension variables (no name lookup in loops),
//! - precomputed qualified-name chains for select fallbacks.
//!
//! `run` executes with a stack machine. Errors are values on the operand
//! stack (cel-go's model), so the commutative `&&`/`||` error absorption and
//! macro semantics compose naturally; comprehension predicates run as
//! bounded sub-executions on the same stack.
//!
//! The operand stack, comprehension locals, call-argument buffer, and
//! resolved-variable slots are owned by the Program and reused across runs,
//! so steady-state evaluation of an expression that constructs no
//! lists/maps/strings performs zero heap allocations. This makes `run` on a
//! single Program unsafe to call concurrently (compile one per thread).

const std = @import("std");
const ast = @import("ast.zig");
const value_mod = @import("value.zig");
const stdlib = @import("stdlib.zig");
const regex = @import("regex.zig");
const ext = @import("ext.zig");
const strsearch = @import("strsearch.zig");

pub const Value = value_mod.Value;
pub const Map = value_mod.Map;
pub const Binding = stdlib.Binding;

/// Implementation of a host-provided function, mirroring cel-go's
/// function-level `cel.FunctionBinding` (which receives every argument and
/// is responsible for its own arity/type dispatch): `args` are the call's
/// operands, `ctx` carries the run's arena (for constructing result
/// values) and the error-reporting helpers. Signal evaluation errors with
/// `ctx.fail` / `ctx.noOverloadNamed` (they become absorbable CEL error
/// values, like standard-function errors). Host functions are host-trusted
/// code: unlike expressions they are not covered by RunOptions budgets or
/// cancellation, and must terminate on their own.
pub const HostFunc = fn (ctx: *stdlib.Ctx, args: []const Value) stdlib.Error!Value;

/// A host-provided function registered under a name (like cel-go's
/// `cel.Function("double", ..., cel.FunctionBinding(...))`), resolved for
/// call names the standard library does not define. The struct is borrowed
/// by compiled programs and must outlive them.
pub const HostFn = struct {
    name: []const u8,
    func: *const HostFunc,
};

pub const Error = error{ Compile, OutOfMemory };

/// Errors from `Program.run`: allocation failure, exceeding the optional
/// instruction budget, or cooperative cancellation.
pub const RunError = error{ OutOfMemory, BudgetExceeded, Canceled };

/// Cooperative cancellation for `Program.run`. Polling happens at
/// instruction granularity, so a run aborts promptly even inside a long
/// comprehension.
pub const Cancel = struct {
    canceled: std.atomic.Value(bool) = std.atomic.Value(bool).init(false),

    /// Request cancellation; safe to call from any thread.
    pub fn request(c: *Cancel) void {
        c.canceled.store(true, .release);
    }

    pub fn isCanceled(c: *const Cancel) bool {
        return c.canceled.load(.acquire);
    }
};

/// Options for `Program.run`.
pub const RunOptions = struct {
    /// Instruction budget: the maximum number of VM instructions a run may
    /// execute (comprehension predicate/transform sub-runs included)
    /// before aborting with `error.BudgetExceeded`. Counted conservatively:
    /// every entered instruction range is charged its full length, so
    /// short-circuited branches count their untaken side. `null` (the
    /// default) means unlimited. Bounds untrusted expressions that would
    /// otherwise run long (e.g. a macro over a large range list).
    max_steps: ?u64 = null,
    /// Cancellation flag polled whenever an instruction range begins (per
    /// comprehension iteration at worst); call `request()` on it (from
    /// another thread or a signal handler) to abort the run with
    /// `error.Canceled`.
    cancel: ?*Cancel = null,
};

pub const RunResult = union(enum) {
    value: Value,
    err: []const u8,
};

pub const Op = enum(u8) {
    /// a: const index.
    push_const,
    /// a: local (comprehension variable) slot.
    push_local,
    /// a: name index.
    push_var,
    /// a: name index (referenced once outside loops; skips resolved_vars caching).
    push_var_once,
    /// a: const index (field name), b: chain index or `no_chain`. Pops operand; map select.
    select,
    /// a: const index (field name). Pops operand; presence test (has()).
    select_test,
    /// a: const index (string key). Pops operand; map indexing with pre-hashed string key.
    index_const_str,
    /// a: non-negative list index. Pops operand; list indexing without pushing const.
    index_const_int,
    /// a: const index (string key). Pops operand; map/list membership with pre-hashed string key.
    in_const_str,
    /// a: const-set pool index. Pops needle; O(1)/specialized membership in constant list.
    in_const_set,
    /// a: function id, b: arity. Pops args; propagates error args.
    call,
    /// Specialized fast-path opcodes for hot standard operators (arity 2,
    /// except size_op which is arity 1). Fall back to stdlib on non-fast types.
    add_op,
    sub_op,
    mul_op,
    div_op,
    rem_op,
    eq_op,
    ne_op,
    lt_op,
    le_op,
    gt_op,
    ge_op,
    index_op,
    size_op,
    /// Fused comparison: local[b] <c: FnId> const[a] or local[a].
    cmp_local_const,
    cmp_local_local,
    /// Fused comparison: var[b] <c: FnId> const[a] or var[a].
    cmp_var_const,
    cmp_var_var,
    /// Fused comparison: stack_top <c: FnId> const[a].
    cmp_const,
    /// Fused arithmetic: local[b] <c: FnId> const[a] or stack_top <c: FnId> const[a].
    arith_local_const,
    arith_const,
    /// Fused string prefix/suffix/substring against constant string `consts[a]`.
    starts_with_const,
    ends_with_const,
    contains_const,
    /// Fast math bitwise op (c: FnId): stack_top <op> const[a] or stack[sp-2] <op> stack[sp-1].
    bit_const_op,
    bit_op,
    /// a: host function index, b: arity. Pops args; propagates error
    /// args; invokes the registered host function.
    call_host,
    /// a: regex pool index. Pops input string.
    matches_const,
    /// Pre-compiled constant string.format: a = format pool index, b = unboxed arg count.
    format_const_args,
    /// Pre-compiled constant string.format: a = format pool index; pops arg list.
    format_const_list,
    /// a: target.
    jump,
    /// Ternary: pops condition. a: then, b: else, c: end (error path).
    cond_jump,
    /// a: end target. Peeks; jumps when the operand is the absorbing bool.
    and_check,
    or_check,
    /// Pops rhs and lhs, pushes the combined result.
    and_merge,
    or_merge,
    /// Pops, pushes logical not.
    not,
    /// Pops, pushes arithmetic negation.
    neg,
    /// a: macro index. Pops range; loops the predicate sub-program.
    macro_all,
    macro_exists,
    macro_exists_one,
    macro_filter,
    macro_map,
    macro_map3,
    /// Fused `xs.map(x, T).filter(y, P)`: single sub-program using `set_local`.
    macro_map_filter,
    /// Fused `size(xs.filter(x, P))` / `size(xs.map(x, T).filter(y, P))`: counts matches, zero alloc.
    macro_count,
    /// In-stream comprehension loop entry: a = macro index, c = MacroLoopKind.
    /// Pops range, pushes LoopFrame, falls through to body (or jumps to pred_end if empty/err).
    macro_enter,
    /// In-stream comprehension loop latch: a = body start pc, c = MacroLoopKind.
    /// Consumes body result and either jumps back to `a` or finishes and pushes result.
    macro_step,
    /// a: local slot, b: error target (`.ret`). Pops value; on error re-pushes
    /// and jumps to `b`, else stores into `locals[a]`.
    set_local,
    /// a: skip target (`.ret`). Pops bool; on `true` falls through to transform,
    /// on `false` sets `vm.filter_skip = true` and jumps to `a`, on error/non-bool
    /// pushes the error and jumps to `a`.
    filter_check,
    /// a: const index (pre-formatted message), b: arity to pop. Pushes an
    /// error value.
    fail,
    /// a: element count; pops that many values, pushes the list.
    make_list,
    /// a: entry count; pops 2n values (key, value...), pushes the map.
    make_map,
    /// End of program / sub-program.
    ret,
};

const no_chain: u16 = std.math.maxInt(u16);

pub const Inst = struct {
    op: Op,
    c: u8 = 0,
    b: u16 = 0,
    a: u32 = 0,
};

comptime {
    std.debug.assert(@sizeOf(Inst) == 8);
}

pub const ErrInfo = struct {
    msg: []const u8,
    unbound: bool,
};

/// Internal evaluation value (kept public for API compatibility; the VM
/// operand stack stores 24-byte `Value`s directly with a register `err_mask`
/// error side-band to avoid nested tag wrapping and 12-way conversions).
pub const StackVal = union(enum) {
    val: Value,
    err: ErrInfo,
};

const MacroLoopKind = enum(u8) {
    all,
    exists,
    exists_one,
    filter,
    map,
    map3,
    map_filter,
    count,
};

const MacroInfo = struct {
    var_slot: u32,
    var_slot2: u32 = 0,
    pred_start: u32,
    pred_end: u32,
    transform_start: u32 = 0,
    transform_end: u32 = 0,
};

const LoopFrame = struct {
    is_map: bool,
    list_ptr: [*]const Value,
    map_ptr: [*]const Map.Entry,
    len: usize,
    idx: usize,
    var_slot: u32,
    var_slot2: u32,
    body_len: u32,
    out_ptr: [*]Value,
    out_len: usize,
    count_acc: i64,
    has_err: bool,
    saw_err: ErrInfo,
};

const ConstSet = struct {
    ints: []i64 = &.{},
    map: ?*const Map = null,
    list: []const Value = &.{},
    owned_entries: []Map.Entry = &.{},

    fn deinit(self: ConstSet, alloc: std.mem.Allocator) void {
        if (self.ints.len > 0) alloc.free(self.ints);
        if (self.map) |m| {
            if (m.index.len > 0) alloc.free(m.index);
            alloc.destroy(@constCast(m));
        }
        if (self.owned_entries.len > 0) alloc.free(self.owned_entries);
    }

    inline fn contains(self: *const ConstSet, needle: Value) bool {
        if (self.ints.len > 0 and needle == .int_t) {
            const x = needle.int_t;
            for (self.ints) |v| {
                if (v == x) return true;
            }
            return false;
        }
        if (self.map) |m| return m.has(needle);
        for (self.list) |item| {
            if (Value.eql(needle, item)) return true;
        }
        return false;
    }
};

pub const Program = struct {
    /// Allocator that owns the program (and run-state that persists across
    /// runs, e.g. expanded name candidates).
    backing: std.mem.Allocator,
    /// Enabled extensions for dispatch.
    ext: ext.Extensions = .{},
    /// Host-provided functions (borrowed from CompileOptions).
    host: []const HostFn = &.{},
    insts: []Inst,
    consts: []Value,
    /// Precomputed Wyhash per constant (for `.string_t` constants).
    const_hashes: []u64,
    names: [][]const u8,
    name_abs: []bool,
    chains: [][]const u8,
    chain_abs: []bool,
    macros: []MacroInfo,
    regexes: []*regex.Regex,
    formats: []ext.CompiledFormat,
    const_sets: []ConstSet,
    n_locals: usize,
    max_arity: usize,

    // Run state (reused across runs; see module docs).
    /// Operand stack storing 24-byte `Value`s directly; errors live in
    /// `stack_errs` indexed by slot and tracked by `Vm.err_mask`.
    stack: []Value,
    stack_errs: []StackErrSlot,
    locals: []Value,
    args_buf: []Value,
    resolved_vars: []StackVal,
    /// Cached binding index hint per variable for O(1) resolution when
    /// callers pass bindings in consistent order.
    last_var_idx: []u32,
    /// Cached binding index hint per qualified-name chain.
    last_chain_var_idx: []u32,
    /// Fallback resolved flags when a program references > 64 distinct vars.
    var_resolved_extra: []bool,
    /// Non-null when the entire program folded to a single constant value.
    const_result: ?Value = null,
    /// True when `run_candidates` already holds the empty-container lists.
    chains_empty_ready: bool = false,
    /// Candidates per chain for the current run (container-expanded).
    run_candidates: [][]const []const u8,
    /// Bindings of the current run.
    run_vars: []const Binding,
    /// Active in-stream comprehension loop frames (allocated only if program has macros).
    loop_frames: []LoopFrame,

    /// Variable names referenced by this program, in slot order for `runSlots`.
    pub fn varNames(prog: *const Program) []const []const u8 {
        return prog.names;
    }

    /// Evaluate the program using positional `slots` aligned with `varNames()`
    /// (empty container). Avoids per-run variable name matching and caching
    /// for hosts that repeatedly evaluate a compiled Program over a fixed schema.
    pub fn runSlots(
        prog: *Program,
        alloc: std.mem.Allocator,
        slots: []const Value,
        opts: RunOptions,
    ) RunError!RunResult {
        if (prog.const_result) |v| {
            if (opts.max_steps == null and opts.cancel == null) {
                return .{ .value = v };
            }
        }
        var vm = Vm{
            .prog = prog,
            .ctx = stdlib.Ctx.init(alloc),
            .sp = 0,
            .container = "",
            .slot_vars = slots,
            .limited = opts.max_steps != null or opts.cancel != null,
            .max_steps = opts.max_steps,
            .cancel = opts.cancel,
        };
        vm.ctx.regexes = prog.regexes;
        vm.ctx.ext = prog.ext;
        prog.run_vars = &.{};
        if (prog.var_resolved_extra.len > 0) @memset(prog.var_resolved_extra, false);
        if (prog.chains.len > 0 and !prog.chains_empty_ready) {
            vm.prepareChains("") catch |e| switch (e) {
                error.OutOfMemory => return error.OutOfMemory,
                else => unreachable,
            };
        }
        const r = try vm.execStackVal(0, @intCast(prog.insts.len));
        return switch (r) {
            .val => |v| .{ .value = v },
            .err => |e| .{ .err = e.msg },
        };
    }

    /// Evaluate the program. `alloc` backs values constructed during the
    /// run (lists, maps, strings) and error messages.
    pub fn run(
        prog: *Program,
        alloc: std.mem.Allocator,
        vars: []const Binding,
        container: []const u8,
        opts: RunOptions,
    ) RunError!RunResult {
        if (prog.const_result) |v| {
            if (opts.max_steps == null and opts.cancel == null) {
                return .{ .value = v };
            }
        }
        var vm = Vm{
            .prog = prog,
            .ctx = stdlib.Ctx.init(alloc),
            .sp = 0,
            .container = container,
            .limited = opts.max_steps != null or opts.cancel != null,
            .max_steps = opts.max_steps,
            .cancel = opts.cancel,
        };
        vm.ctx.regexes = prog.regexes;
        vm.ctx.ext = prog.ext;
        prog.run_vars = vars;
        if (prog.var_resolved_extra.len > 0) @memset(prog.var_resolved_extra, false);
        if (prog.chains.len > 0 and !(container.len == 0 and prog.chains_empty_ready)) {
            vm.prepareChains(container) catch |e| switch (e) {
                error.OutOfMemory => return error.OutOfMemory,
                else => unreachable,
            };
        }
        const r = try vm.execStackVal(0, @intCast(prog.insts.len));
        return switch (r) {
            .val => |v| .{ .value = v },
            .err => |e| .{ .err = e.msg },
        };
    }

    pub fn deinit(prog: *Program, alloc: std.mem.Allocator) void {
        alloc.free(prog.insts);
        alloc.free(prog.consts);
        alloc.free(prog.const_hashes);
        alloc.free(prog.names);
        alloc.free(prog.name_abs);
        for (prog.chains) |ch| alloc.free(ch);
        alloc.free(prog.chains);
        alloc.free(prog.chain_abs);
        alloc.free(prog.macros);
        for (prog.regexes) |re| {
            re.deinit(alloc);
            alloc.destroy(re);
        }
        alloc.free(prog.regexes);
        for (prog.formats) |cf| cf.deinit(alloc);
        alloc.free(prog.formats);
        for (prog.const_sets) |cs| cs.deinit(alloc);
        alloc.free(prog.const_sets);
        alloc.free(prog.stack);
        alloc.free(prog.stack_errs);
        alloc.free(prog.locals);
        alloc.free(prog.args_buf);
        alloc.free(prog.resolved_vars);
        alloc.free(prog.last_var_idx);
        alloc.free(prog.last_chain_var_idx);
        alloc.free(prog.var_resolved_extra);
        alloc.free(prog.loop_frames);
        for (prog.run_candidates) |list| alloc.free(list);
        alloc.free(prog.run_candidates);
        alloc.destroy(prog);
    }
};

const StackErrSlot = struct {
    info: ErrInfo = .{ .msg = "", .unbound = false },
    active: bool = false,
};

const Vm = struct {
    prog: *Program,
    ctx: stdlib.Ctx,
    sp: usize,
    /// Bitmask of stack slots [0..62] currently holding an error; bit 63 is
    /// set iff any slot >= 63 holds an error (tracked via `overflow_errs`).
    /// Invariant: slots >= `sp` are never marked as errors.
    err_mask: u64 = 0,
    overflow_errs: u32 = 0,
    container: []const u8,
    /// Optional positional variable slots supplied via `Program.runSlots`.
    slot_vars: ?[]const Value = null,
    /// Bitmask of lazily resolved variables (for indices 0..63).
    resolved_mask: u64 = 0,
    filter_skip: bool = false,
    /// Run limits (RunOptions); enforced at exec entry (see exec docs).
    limited: bool = false,
    steps: u64 = 0,
    max_steps: ?u64 = null,
    cancel: ?*Cancel = null,
    loop_sp: usize = 0,

    const overflow_bit: u64 = @as(u64, 1) << 63;

    inline fn slotIsErr(vm: *const Vm, slot: usize) bool {
        if (vm.err_mask == 0) return false;
        if (slot < 63) return (vm.err_mask & (@as(u64, 1) << @intCast(slot))) != 0;
        return (vm.err_mask & overflow_bit) != 0 and vm.prog.stack_errs[slot].active;
    }

    inline fn pushVal(vm: *Vm, v: Value) void {
        vm.prog.stack[vm.sp] = v;
        vm.sp += 1;
    }

    fn pushErrInfo(vm: *Vm, info: ErrInfo) void {
        const slot = vm.sp;
        vm.prog.stack_errs[slot] = .{ .info = info, .active = true };
        if (slot < 63) {
            vm.err_mask |= @as(u64, 1) << @intCast(slot);
        } else {
            vm.overflow_errs += 1;
            vm.err_mask |= overflow_bit;
        }
        vm.sp += 1;
    }

    inline fn clearErrSlot(vm: *Vm, slot: usize) void {
        if (slot < 63) {
            vm.err_mask &= ~(@as(u64, 1) << @intCast(slot));
        } else if (vm.prog.stack_errs[slot].active) {
            vm.prog.stack_errs[slot].active = false;
            vm.overflow_errs -= 1;
            if (vm.overflow_errs == 0) vm.err_mask &= ~overflow_bit;
        }
    }

    inline fn push(vm: *Vm, v: StackVal) void {
        switch (v) {
            .val => |val| vm.pushVal(val),
            .err => |e| vm.pushErrInfo(e),
        }
    }

    inline fn pop(vm: *Vm) StackVal {
        vm.sp -= 1;
        const slot = vm.sp;
        if (vm.err_mask != 0 and vm.slotIsErr(slot)) {
            vm.clearErrSlot(slot);
            return .{ .err = vm.prog.stack_errs[slot].info };
        }
        return .{ .val = vm.prog.stack[slot] };
    }

    fn pushErr(vm: *Vm, comptime fmt: []const u8, args: anytype) void {
        const msg = std.fmt.allocPrint(vm.ctx.alloc, fmt, args) catch "out of memory";
        vm.pushErrInfo(.{ .msg = msg, .unbound = false });
    }

    fn pushCtxError(vm: *Vm) void {
        vm.pushErrInfo(.{ .msg = vm.ctx.err_msg, .unbound = vm.ctx.unbound });
    }

    /// Expand chain candidates with container prefixes. With an empty
    /// container (the common case) each candidate list is just the chain
    /// itself, pre-built at compile time.
    fn prepareChains(vm: *Vm, container: []const u8) stdlib.Error!void {
        const prog = vm.prog;
        const backing = prog.backing;
        for (prog.chains, 0..) |chain, i| {
            // With an empty (or absolute) chain scope the candidates are
            // just the chain itself; built once and reused.
            if (container.len == 0 or prog.chain_abs[i]) {
                const list = prog.run_candidates[i];
                if (list.len == 1 and std.mem.eql(u8, list[0], chain)) continue;
                if (list.len > 0) backing.free(list);
                const buf = backing.alloc([]const u8, 1) catch return error.OutOfMemory;
                buf[0] = chain;
                prog.run_candidates[i] = buf;
                continue;
            }
            // Container-qualified: rebuild (previous list freed; the strings
            // themselves live in the run arena).
            const old = prog.run_candidates[i];
            var list: std.ArrayList([]const u8) = .empty;
            errdefer list.deinit(backing);
            var end = container.len;
            while (true) {
                const q = std.fmt.allocPrint(vm.ctx.alloc, "{s}.{s}", .{ container[0..end], chain }) catch return error.OutOfMemory;
                try list.append(backing, q);
                const dot = std.mem.lastIndexOfScalar(u8, container[0..end], '.') orelse break;
                end = dot;
            }
            try list.append(backing, chain);
            prog.run_candidates[i] = list.toOwnedSlice(backing) catch return error.OutOfMemory;
            if (old.len > 0) backing.free(old);
        }
        prog.chains_empty_ready = container.len == 0;
    }

    /// Lazily resolve variable `idx` on first access in this run, using
    /// `last_var_idx[idx]` as an O(1) hint before falling back to linear scan.
    inline fn getVar(vm: *Vm, idx: u32) StackVal {
        if (vm.slot_vars) |sv| {
            if (idx < sv.len) return .{ .val = sv[idx] };
            return vm.resolveVarAt(idx);
        }
        if (idx < 64) {
            const bit = @as(u64, 1) << @intCast(idx);
            if ((vm.resolved_mask & bit) != 0) return vm.prog.resolved_vars[idx];
            const sv = vm.resolveVarAt(idx);
            vm.prog.resolved_vars[idx] = sv;
            vm.resolved_mask |= bit;
            return sv;
        }
        const extra_idx = idx - 64;
        if (vm.prog.var_resolved_extra[extra_idx]) return vm.prog.resolved_vars[idx];
        const sv = vm.resolveVarAt(idx);
        vm.prog.resolved_vars[idx] = sv;
        vm.prog.var_resolved_extra[extra_idx] = true;
        return sv;
    }

    inline fn pushVarOnce(vm: *Vm, idx: u32) void {
        if (vm.slot_vars) |sv| {
            if (idx < sv.len) {
                vm.pushVal(sv[idx]);
                return;
            }
        } else {
            const prog = vm.prog;
            if (vm.container.len == 0 or prog.name_abs[idx]) {
                const vars = prog.run_vars;
                const hint = prog.last_var_idx[idx];
                const name = prog.names[idx];
                if (hint < vars.len and std.mem.eql(u8, vars[hint].name, name)) {
                    vm.pushVal(vars[hint].value);
                    return;
                }
            }
        }
        vm.push(vm.resolveVarAt(idx));
    }

    fn resolveVarAt(vm: *Vm, idx: u32) StackVal {
        const prog = vm.prog;
        const name = prog.names[idx];
        const vars = prog.run_vars;
        const abs = prog.name_abs[idx];
        const container = vm.container;
        // Fast path: empty container (or abs) + cached binding index hint.
        if (container.len == 0 or abs) {
            const hint = prog.last_var_idx[idx];
            if (hint < vars.len and std.mem.eql(u8, vars[hint].name, name)) {
                return .{ .val = vars[hint].value };
            }
            for (vars, 0..) |v, vi| {
                if (std.mem.eql(u8, v.name, name)) {
                    prog.last_var_idx[idx] = @intCast(vi);
                    return .{ .val = v.value };
                }
            }
        } else {
            var end = container.len;
            while (true) {
                const q = std.fmt.allocPrint(vm.ctx.alloc, "{s}.{s}", .{ container[0..end], name }) catch return errOf("out of memory");
                for (vars) |v| {
                    if (std.mem.eql(u8, v.name, q)) return .{ .val = v.value };
                }
                const dot = std.mem.lastIndexOfScalar(u8, container[0..end], '.') orelse break;
                end = dot;
            }
            for (vars, 0..) |v, vi| {
                if (std.mem.eql(u8, v.name, name)) {
                    prog.last_var_idx[idx] = @intCast(vi);
                    return .{ .val = v.value };
                }
            }
        }
        // Bare type denotations (int, string, list, ...). `dyn`,
        // `duration`, and `timestamp` are functions, not denotations.
        if (stdlib.bareTypeDenotation(name)) |t| {
            return .{ .val = .{ .type_t = t } };
        }
        const msg = std.fmt.allocPrint(vm.ctx.alloc, "unknown variable: undeclared reference to '{s}' (in container '')", .{name}) catch return errOf("out of memory");
        return .{ .err = .{ .msg = msg, .unbound = true } };
    }

    fn errOf(msg: []const u8) StackVal {
        return .{ .err = .{ .msg = msg, .unbound = false } };
    }

    /// Execute instructions in [start, stop), returning the resulting
    /// StackVal directly (no error-union unwinding for CEL error values).
    /// Specializes on `limited` at comptime so unlimited runs pay zero
    /// budget/cancellation check overhead in loops.
    fn execStackVal(vm: *Vm, start: u32, stop: u32) RunError!StackVal {
        if (vm.limited) return vm.execLoop(true, start, stop);
        return vm.execLoop(false, start, stop);
    }

    fn execLoop(vm: *Vm, comptime limited: bool, start: u32, stop: u32) RunError!StackVal {
        if (limited) {
            if (vm.max_steps) |max| {
                vm.steps += stop - start;
                if (vm.steps > max) return error.BudgetExceeded;
            }
            if (vm.cancel) |c| {
                if (c.isCanceled()) return error.Canceled;
            }
        }
        const insts = vm.prog.insts;
        const consts = vm.prog.consts;
        const locals = vm.prog.locals;
        const stack = vm.prog.stack;
        var pc = start;
        sw: switch (insts[pc].op) {
            .push_const => {
                stack[vm.sp] = consts[insts[pc].a];
                vm.sp += 1;
                pc += 1;
                continue :sw insts[pc].op;
            },
            .push_local => {
                stack[vm.sp] = locals[insts[pc].a];
                vm.sp += 1;
                pc += 1;
                continue :sw insts[pc].op;
            },
            .push_var => {
                vm.push(vm.getVar(insts[pc].a));
                pc += 1;
                continue :sw insts[pc].op;
            },
            .push_var_once => {
                vm.pushVarOnce(insts[pc].a);
                pc += 1;
                continue :sw insts[pc].op;
            },
            .select, .select_test => {
                const inst = insts[pc];
                const operand = vm.pop();
                vm.doSelect(inst, operand);
                pc += 1;
                continue :sw insts[pc].op;
            },
            .index_const_str => {
                const inst = insts[pc];
                const operand = vm.pop();
                vm.doIndexConstStr(inst, operand);
                pc += 1;
                continue :sw insts[pc].op;
            },
            .index_const_int => {
                const idx = insts[pc].a;
                if (vm.err_mask == 0 and stack[vm.sp - 1] == .list_t) {
                    const l = stack[vm.sp - 1].list_t;
                    if (idx < l.len) {
                        stack[vm.sp - 1] = l[idx];
                        pc += 1;
                        continue :sw insts[pc].op;
                    }
                }
                vm.pushVal(.{ .int_t = @intCast(idx) });
                try vm.callStdlibSlow(.index, 2);
                pc += 1;
                continue :sw insts[pc].op;
            },
            .in_const_str => {
                const inst = insts[pc];
                const key = consts[inst.a].string_t;
                if (vm.err_mask == 0) {
                    switch (stack[vm.sp - 1]) {
                        .map_t => |m| {
                            stack[vm.sp - 1] = .{ .bool_t = m.hasString(key, vm.prog.const_hashes[inst.a]) };
                            pc += 1;
                            continue :sw insts[pc].op;
                        },
                        .list_t => |l| {
                            var found = false;
                            for (l) |item| {
                                if (item == .string_t and std.mem.eql(u8, item.string_t, key)) {
                                    found = true;
                                    break;
                                }
                            }
                            stack[vm.sp - 1] = .{ .bool_t = found };
                            pc += 1;
                            continue :sw insts[pc].op;
                        },
                        else => {},
                    }
                }
                const container = vm.pop();
                switch (container) {
                    .err => vm.push(container),
                    .val => |v| {
                        vm.pushVal(.{ .string_t = key });
                        vm.pushVal(v);
                        try vm.callStdlibSlow(.in, 2);
                    },
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .in_const_set => {
                const set = &vm.prog.const_sets[insts[pc].a];
                if (vm.err_mask == 0) {
                    const needle = stack[vm.sp - 1];
                    stack[vm.sp - 1] = .{ .bool_t = set.contains(needle) };
                } else {
                    const sv = vm.pop();
                    switch (sv) {
                        .err => vm.push(sv),
                        .val => |v| vm.pushVal(.{ .bool_t = set.contains(v) }),
                    }
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .call => {
                try vm.doCall(insts[pc]);
                pc += 1;
                continue :sw insts[pc].op;
            },
            .add_op, .sub_op, .mul_op, .div_op, .rem_op => |op| {
                if (vm.err_mask == 0 and stack[vm.sp - 2] == .int_t and stack[vm.sp - 1] == .int_t) {
                    const x = stack[vm.sp - 2].int_t;
                    const y = stack[vm.sp - 1].int_t;
                    vm.sp -= 1;
                    switch (op) {
                        .add_op => {
                            const r = @addWithOverflow(x, y);
                            if (r[1] == 0) {
                                stack[vm.sp - 1] = .{ .int_t = r[0] };
                            } else {
                                vm.sp -= 1;
                                vm.pushErr("return error for overflow: integer addition {d} + {d}", .{ x, y });
                            }
                        },
                        .sub_op => {
                            const r = @subWithOverflow(x, y);
                            if (r[1] == 0) {
                                stack[vm.sp - 1] = .{ .int_t = r[0] };
                            } else {
                                vm.sp -= 1;
                                vm.pushErr("return error for overflow: integer subtraction {d} - {d}", .{ x, y });
                            }
                        },
                        .mul_op => {
                            const r = @mulWithOverflow(x, y);
                            if (r[1] == 0) {
                                stack[vm.sp - 1] = .{ .int_t = r[0] };
                            } else {
                                vm.sp -= 1;
                                vm.pushErr("return error for overflow: integer multiplication {d} * {d}", .{ x, y });
                            }
                        },
                        .div_op => {
                            if (y == 0) {
                                vm.sp -= 1;
                                vm.pushErr("divide by zero (integer division by zero)", .{});
                            } else if (x == std.math.minInt(i64) and y == -1) {
                                vm.sp -= 1;
                                vm.pushErr("return error for overflow: integer division overflow", .{});
                            } else {
                                stack[vm.sp - 1] = .{ .int_t = @divTrunc(x, y) };
                            }
                        },
                        .rem_op => {
                            if (y == 0) {
                                vm.sp -= 1;
                                vm.pushErr("modulus by zero", .{});
                            } else if (x == std.math.minInt(i64) and y == -1) {
                                vm.sp -= 1;
                                vm.pushErr("return error for overflow: integer modulus overflow", .{});
                            } else {
                                stack[vm.sp - 1] = .{ .int_t = @rem(x, y) };
                            }
                        },
                        else => unreachable,
                    }
                } else {
                    const fid: stdlib.FnId = switch (op) {
                        .add_op => .add,
                        .sub_op => .sub,
                        .mul_op => .mul,
                        .div_op => .div,
                        .rem_op => .rem,
                        else => unreachable,
                    };
                    try vm.callStdlibSlow(fid, 2);
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .eq_op, .ne_op => |op| {
                if (vm.err_mask == 0) {
                    const a = stack[vm.sp - 2];
                    const b = stack[vm.sp - 1];
                    const eq = if (a == .int_t and b == .int_t)
                        a.int_t == b.int_t
                    else
                        Value.eql(a, b);
                    vm.sp -= 1;
                    stack[vm.sp - 1] = .{ .bool_t = if (op == .eq_op) eq else !eq };
                } else {
                    const b = vm.pop();
                    const a = vm.pop();
                    if (a == .err) {
                        vm.push(a);
                    } else if (b == .err) {
                        vm.push(b);
                    } else {
                        const eq = Value.eql(a.val, b.val);
                        vm.pushVal(.{ .bool_t = if (op == .eq_op) eq else !eq });
                    }
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .lt_op, .le_op, .gt_op, .ge_op => |op| {
                if (vm.err_mask == 0 and stack[vm.sp - 2] == .int_t and stack[vm.sp - 1] == .int_t) {
                    const x = stack[vm.sp - 2].int_t;
                    const y = stack[vm.sp - 1].int_t;
                    vm.sp -= 1;
                    const res = switch (op) {
                        .lt_op => x < y,
                        .le_op => x <= y,
                        .gt_op => x > y,
                        .ge_op => x >= y,
                        else => unreachable,
                    };
                    stack[vm.sp - 1] = .{ .bool_t = res };
                } else {
                    const fid: stdlib.FnId = switch (op) {
                        .lt_op => .lt,
                        .le_op => .le,
                        .gt_op => .gt,
                        .ge_op => .ge,
                        else => unreachable,
                    };
                    try vm.callStdlibSlow(fid, 2);
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .index_op => {
                if (vm.err_mask == 0) {
                    const a = stack[vm.sp - 2];
                    const b = stack[vm.sp - 1];
                    switch (a) {
                        .list_t => |l| {
                            if (b == .int_t) {
                                const idx = b.int_t;
                                if (idx >= 0 and idx < l.len) {
                                    vm.sp -= 1;
                                    stack[vm.sp - 1] = l[@intCast(idx)];
                                    pc += 1;
                                    continue :sw insts[pc].op;
                                }
                            }
                        },
                        .map_t => |m| {
                            if (m.get(b)) |val| {
                                vm.sp -= 1;
                                stack[vm.sp - 1] = val;
                                pc += 1;
                                continue :sw insts[pc].op;
                            }
                        },
                        else => {},
                    }
                }
                try vm.callStdlibSlow(.index, 2);
                pc += 1;
                continue :sw insts[pc].op;
            },
            .size_op => {
                if (vm.err_mask == 0 or !vm.slotIsErr(vm.sp - 1)) {
                    const v = stack[vm.sp - 1];
                    const n: ?i64 = switch (v) {
                        .list_t => |l| @intCast(l.len),
                        .bytes_t => |s| @intCast(s.len),
                        .map_t => |m| @intCast(m.size()),
                        .string_t => |s| blk: {
                            var i: usize = 0;
                            const V = @Vector(16, u8);
                            while (i + 16 <= s.len) : (i += 16) {
                                const chunk: V = s[i..][0..16].*;
                                if (@reduce(.Or, chunk) >= 0x80) break;
                            }
                            var count: i64 = @intCast(i);
                            while (i < s.len) {
                                const b0 = s[i];
                                if (b0 < 0x80) {
                                    i += 1;
                                } else {
                                    const l = std.unicode.utf8ByteSequenceLength(b0) catch break :blk null;
                                    i += l;
                                }
                                count += 1;
                            }
                            break :blk count;
                        },
                        else => null,
                    };
                    if (n) |count| {
                        stack[vm.sp - 1] = .{ .int_t = count };
                        pc += 1;
                        continue :sw insts[pc].op;
                    }
                }
                try vm.callStdlibSlow(.size, 1);
                pc += 1;
                continue :sw insts[pc].op;
            },
            .cmp_local_const, .cmp_local_local => |op| {
                const inst = insts[pc];
                const lhs = locals[inst.b];
                const rhs = if (op == .cmp_local_const) consts[inst.a] else locals[inst.a];
                const fid: stdlib.FnId = @fromBackingInt(inst.c);
                vm.push(try vm.evalCmpValues(fid, lhs, rhs));
                pc += 1;
                continue :sw insts[pc].op;
            },
            .cmp_var_const => {
                const inst = insts[pc];
                const lhs_sv = vm.getVar(inst.b);
                const rhs = consts[inst.a];
                const fid: stdlib.FnId = @fromBackingInt(inst.c);
                if (lhs_sv == .val and lhs_sv.val == .int_t and rhs == .int_t) {
                    const x = lhs_sv.val.int_t;
                    const y = rhs.int_t;
                    const res = switch (fid) {
                        .eq => x == y,
                        .ne => x != y,
                        .lt => x < y,
                        .le => x <= y,
                        .gt => x > y,
                        .ge => x >= y,
                        else => unreachable,
                    };
                    vm.pushVal(.{ .bool_t = res });
                } else if (lhs_sv == .err) {
                    vm.push(lhs_sv);
                } else {
                    vm.push(try vm.evalCmpSlow(fid, lhs_sv.val, rhs));
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .cmp_var_var => {
                const inst = insts[pc];
                const lhs_sv = vm.getVar(inst.b);
                const rhs_sv = vm.getVar(inst.a);
                const fid: stdlib.FnId = @fromBackingInt(inst.c);
                if (lhs_sv == .val and rhs_sv == .val and lhs_sv.val == .int_t and rhs_sv.val == .int_t) {
                    const x = lhs_sv.val.int_t;
                    const y = rhs_sv.val.int_t;
                    const res = switch (fid) {
                        .eq => x == y,
                        .ne => x != y,
                        .lt => x < y,
                        .le => x <= y,
                        .gt => x > y,
                        .ge => x >= y,
                        else => unreachable,
                    };
                    vm.pushVal(.{ .bool_t = res });
                } else if (lhs_sv == .err) {
                    vm.push(lhs_sv);
                } else if (rhs_sv == .err) {
                    vm.push(rhs_sv);
                } else {
                    vm.push(try vm.evalCmpSlow(fid, lhs_sv.val, rhs_sv.val));
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .cmp_const => {
                const inst = insts[pc];
                const fid: stdlib.FnId = @fromBackingInt(inst.c);
                const rhs = consts[inst.a];
                if (vm.err_mask == 0) {
                    const lhs = stack[vm.sp - 1];
                    if (lhs == .int_t and rhs == .int_t) {
                        const x = lhs.int_t;
                        const y = rhs.int_t;
                        const res = switch (fid) {
                            .eq => x == y,
                            .ne => x != y,
                            .lt => x < y,
                            .le => x <= y,
                            .gt => x > y,
                            .ge => x >= y,
                            else => unreachable,
                        };
                        stack[vm.sp - 1] = .{ .bool_t = res };
                        pc += 1;
                        continue :sw insts[pc].op;
                    }
                    if ((fid == .eq or fid == .ne) and lhs == .string_t and rhs == .string_t) {
                        const eq = std.mem.eql(u8, lhs.string_t, rhs.string_t);
                        stack[vm.sp - 1] = .{ .bool_t = if (fid == .eq) eq else !eq };
                        pc += 1;
                        continue :sw insts[pc].op;
                    }
                    vm.sp -= 1;
                    vm.push(try vm.evalCmpSlow(fid, lhs, rhs));
                } else {
                    const lhs_sv = vm.pop();
                    switch (lhs_sv) {
                        .err => vm.push(lhs_sv),
                        .val => |lhs| vm.push(try vm.evalCmpSlow(fid, lhs, rhs)),
                    }
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .arith_local_const => {
                const inst = insts[pc];
                const lhs = locals[inst.b];
                const rhs = consts[inst.a];
                const fid: stdlib.FnId = @fromBackingInt(inst.c);
                if (lhs == .int_t and rhs == .int_t) {
                    vm.pushIntArith(fid, lhs.int_t, rhs.int_t);
                } else {
                    vm.pushVal(lhs);
                    vm.pushVal(rhs);
                    try vm.callStdlibSlow(fid, 2);
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .arith_const => {
                const inst = insts[pc];
                const rhs = consts[inst.a];
                const fid: stdlib.FnId = @fromBackingInt(inst.c);
                if (vm.err_mask == 0 and stack[vm.sp - 1] == .int_t and rhs == .int_t) {
                    const x = stack[vm.sp - 1].int_t;
                    vm.sp -= 1;
                    vm.pushIntArith(fid, x, rhs.int_t);
                } else {
                    vm.pushVal(rhs);
                    try vm.callStdlibSlow(fid, 2);
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .starts_with_const, .ends_with_const, .contains_const => |op| {
                const needle = consts[insts[pc].a].string_t;
                if (vm.err_mask == 0 and stack[vm.sp - 1] == .string_t) {
                    const hay = stack[vm.sp - 1].string_t;
                    const res = switch (op) {
                        .starts_with_const => std.mem.startsWith(u8, hay, needle),
                        .ends_with_const => std.mem.endsWith(u8, hay, needle),
                        .contains_const => needle.len == 0 or (needle.len <= hay.len and strsearch.indexOf(hay, needle) != null),
                        else => unreachable,
                    };
                    stack[vm.sp - 1] = .{ .bool_t = res };
                } else {
                    vm.pushVal(.{ .string_t = needle });
                    const fid: stdlib.FnId = switch (op) {
                        .starts_with_const => .starts_with,
                        .ends_with_const => .ends_with,
                        .contains_const => .contains,
                        else => unreachable,
                    };
                    try vm.callStdlibSlow(fid, 2);
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .bit_const_op => {
                const inst = insts[pc];
                const rhs = consts[inst.a];
                const fid: stdlib.FnId = @fromBackingInt(inst.c);
                if (vm.err_mask == 0 and stack[vm.sp - 1] == .int_t and rhs == .int_t) {
                    const x = stack[vm.sp - 1].int_t;
                    const y = rhs.int_t;
                    stack[vm.sp - 1] = .{ .int_t = switch (fid) {
                        .math_bit_and => x & y,
                        .math_bit_or => x | y,
                        .math_bit_xor => x ^ y,
                        else => unreachable,
                    } };
                } else {
                    vm.pushVal(rhs);
                    try vm.callStdlibSlow(fid, 2);
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .bit_op => {
                const fid: stdlib.FnId = @fromBackingInt(insts[pc].c);
                if (vm.err_mask == 0 and stack[vm.sp - 2] == .int_t and stack[vm.sp - 1] == .int_t) {
                    const x = stack[vm.sp - 2].int_t;
                    const y = stack[vm.sp - 1].int_t;
                    vm.sp -= 1;
                    stack[vm.sp - 1] = .{ .int_t = switch (fid) {
                        .math_bit_and => x & y,
                        .math_bit_or => x | y,
                        .math_bit_xor => x ^ y,
                        else => unreachable,
                    } };
                } else {
                    try vm.callStdlibSlow(fid, 2);
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .call_host => {
                try vm.doHostCall(insts[pc]);
                pc += 1;
                continue :sw insts[pc].op;
            },
            .matches_const => {
                const inst = insts[pc];
                if (vm.err_mask == 0 and stack[vm.sp - 1] == .string_t) {
                    const s = stack[vm.sp - 1].string_t;
                    const re = vm.prog.regexes[inst.a];
                    stack[vm.sp - 1] = .{ .bool_t = re.matches(s) };
                } else {
                    const input = vm.pop();
                    switch (input) {
                        .err => vm.push(input),
                        .val => |v| {
                            if (v != .string_t) {
                                _ = vm.ctx.noOverload(.matches, &.{v}) catch {};
                                vm.pushCtxError();
                            } else {
                                const re = vm.prog.regexes[inst.a];
                                vm.pushVal(.{ .bool_t = re.matches(v.string_t) });
                            }
                        },
                    }
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .format_const_args => {
                try vm.doFormatConstArgs(insts[pc]);
                pc += 1;
                continue :sw insts[pc].op;
            },
            .format_const_list => {
                try vm.doFormatConstList(insts[pc]);
                pc += 1;
                continue :sw insts[pc].op;
            },
            .jump => {
                pc = insts[pc].a;
                continue :sw insts[pc].op;
            },
            .cond_jump => {
                const inst = insts[pc];
                if (vm.err_mask == 0 and stack[vm.sp - 1] == .bool_t) {
                    vm.sp -= 1;
                    pc = if (stack[vm.sp].bool_t) pc + 1 else inst.a;
                } else {
                    const cond = vm.pop();
                    switch (cond) {
                        .err => {
                            vm.push(cond);
                            pc = inst.a + inst.b;
                        },
                        .val => |v| {
                            if (v == .bool_t) {
                                pc = if (v.bool_t) pc + 1 else inst.a;
                            } else {
                                _ = vm.ctx.noOverload(.ternary, &.{v}) catch {};
                                vm.pushCtxError();
                                pc = inst.a + inst.b;
                            }
                        },
                    }
                }
                continue :sw insts[pc].op;
            },
            .and_check, .or_check => |op| {
                const inst = insts[pc];
                const absorbing = op == .or_check;
                if (!vm.slotIsErr(vm.sp - 1) and stack[vm.sp - 1] == .bool_t and stack[vm.sp - 1].bool_t == absorbing) {
                    pc = inst.a;
                } else {
                    pc += 1;
                }
                continue :sw insts[pc].op;
            },
            .and_merge, .or_merge => |op| {
                if (vm.err_mask == 0 and stack[vm.sp - 2] == .bool_t and stack[vm.sp - 1] == .bool_t) {
                    const lhs_b = stack[vm.sp - 2].bool_t;
                    const rhs_b = stack[vm.sp - 1].bool_t;
                    vm.sp -= 1;
                    stack[vm.sp - 1] = .{ .bool_t = if (op == .or_merge) (lhs_b or rhs_b) else (lhs_b and rhs_b) };
                } else {
                    const rhs = vm.pop();
                    const lhs = vm.pop();
                    vm.push(vm.mergeLogical(op == .or_merge, lhs, rhs));
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .not => {
                if (vm.err_mask == 0 and stack[vm.sp - 1] == .bool_t) {
                    const b = stack[vm.sp - 1].bool_t;
                    stack[vm.sp - 1] = .{ .bool_t = !b };
                } else {
                    const v = vm.pop();
                    switch (v) {
                        .err => vm.push(v),
                        .val => |x| {
                            if (x == .bool_t) {
                                vm.pushVal(.{ .bool_t = !x.bool_t });
                            } else {
                                _ = vm.ctx.noOverload(.not, &.{x}) catch {};
                                vm.pushCtxError();
                            }
                        },
                    }
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .neg => {
                const v = vm.pop();
                switch (v) {
                    .err => vm.push(v),
                    .val => |x| switch (x) {
                        .int_t => |i| {
                            if (i == std.math.minInt(i64)) {
                                vm.pushErr("return error for overflow: negation of min int", .{});
                            } else {
                                vm.pushVal(.{ .int_t = -i });
                            }
                        },
                        .double_t => |d| vm.pushVal(.{ .double_t = -d }),
                        else => {
                            _ = vm.ctx.noOverload(.neg, &.{x}) catch {};
                            vm.pushCtxError();
                        },
                    },
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .macro_all, .macro_exists, .macro_exists_one, .macro_filter, .macro_map, .macro_map3, .macro_map_filter, .macro_count => {
                try vm.doMacro(insts[pc]);
                pc += 1;
                continue :sw insts[pc].op;
            },
            .macro_enter => {
                const inst = insts[pc];
                const info = vm.prog.macros[inst.a];
                const kind: MacroLoopKind = @fromBackingInt(inst.c);
                const range_sv = vm.pop();
                switch (range_sv) {
                    .err => {
                        vm.push(range_sv);
                        pc = info.pred_end;
                    },
                    .val => |v| {
                        var is_map = false;
                        var list_ptr: [*]const Value = undefined;
                        var map_ptr: [*]const Map.Entry = undefined;
                        var len: usize = 0;
                        switch (v) {
                            .list_t => |l| {
                                list_ptr = l.ptr;
                                len = l.len;
                            },
                            .map_t => |m| {
                                is_map = true;
                                map_ptr = m.entries.ptr;
                                len = m.entries.len;
                            },
                            else => {
                                vm.pushErr("no_matching_overload: cannot range over {s}", .{v.typeOf().name()});
                                pc = info.pred_end;
                                continue :sw insts[pc].op;
                            },
                        }
                        if (len == 0) {
                            switch (kind) {
                                .all => vm.pushVal(.{ .bool_t = true }),
                                .exists, .exists_one => vm.pushVal(.{ .bool_t = false }),
                                .filter, .map, .map3, .map_filter => vm.pushVal(.{ .list_t = &.{} }),
                                .count => vm.pushVal(.{ .int_t = 0 }),
                            }
                            pc = info.pred_end;
                            continue :sw insts[pc].op;
                        }
                        var out_ptr: [*]Value = undefined;
                        switch (kind) {
                            .filter, .map, .map3, .map_filter => {
                                const out = vm.ctx.alloc.alloc(Value, len) catch return error.OutOfMemory;
                                out_ptr = out.ptr;
                            },
                            else => {},
                        }
                        const body_len: u32 = info.pred_end - info.pred_start;
                        if (limited) {
                            if (vm.max_steps) |max| {
                                vm.steps += body_len;
                                if (vm.steps > max) return error.BudgetExceeded;
                            }
                            if (vm.cancel) |c| {
                                if (c.isCanceled()) return error.Canceled;
                            }
                        }
                        vm.prog.loop_frames[vm.loop_sp] = .{
                            .is_map = is_map,
                            .list_ptr = list_ptr,
                            .map_ptr = map_ptr,
                            .len = len,
                            .idx = 0,
                            .var_slot = info.var_slot,
                            .var_slot2 = info.var_slot2,
                            .body_len = body_len,
                            .out_ptr = out_ptr,
                            .out_len = 0,
                            .count_acc = 0,
                            .has_err = false,
                            .saw_err = .{ .msg = "", .unbound = false },
                        };
                        vm.loop_sp += 1;
                        locals[info.var_slot] = if (is_map) map_ptr[0].key else list_ptr[0];
                        pc += 1;
                    },
                }
                continue :sw insts[pc].op;
            },
            .macro_step => {
                const inst = insts[pc];
                const kind: MacroLoopKind = @fromBackingInt(inst.c);
                const frame = &vm.prog.loop_frames[vm.loop_sp - 1];
                var done = false;
                switch (kind) {
                    .map3 => {
                        if (vm.filter_skip) {
                            vm.filter_skip = false;
                            vm.sp -= 1; // discard dummy null pushed by filter_check
                        } else if (vm.err_mask == 0) {
                            vm.sp -= 1;
                            frame.out_ptr[frame.out_len] = stack[vm.sp];
                            frame.out_len += 1;
                        } else {
                            const sv = vm.pop();
                            switch (sv) {
                                .val => |val| {
                                    frame.out_ptr[frame.out_len] = val;
                                    frame.out_len += 1;
                                },
                                .err => {
                                    vm.loop_sp -= 1;
                                    vm.push(sv);
                                    done = true;
                                },
                            }
                        }
                    },
                    .map => {
                        if (vm.err_mask == 0) {
                            vm.sp -= 1;
                            frame.out_ptr[frame.out_len] = stack[vm.sp];
                            frame.out_len += 1;
                        } else {
                            const sv = vm.pop();
                            switch (sv) {
                                .val => |val| {
                                    frame.out_ptr[frame.out_len] = val;
                                    frame.out_len += 1;
                                },
                                .err => {
                                    vm.loop_sp -= 1;
                                    vm.push(sv);
                                    done = true;
                                },
                            }
                        }
                    },
                    .filter, .map_filter, .count, .exists_one => {
                        if (vm.err_mask == 0 and stack[vm.sp - 1] == .bool_t) {
                            vm.sp -= 1;
                            if (stack[vm.sp].bool_t) {
                                switch (kind) {
                                    .filter => {
                                        frame.out_ptr[frame.out_len] = locals[frame.var_slot];
                                        frame.out_len += 1;
                                    },
                                    .map_filter => {
                                        frame.out_ptr[frame.out_len] = locals[frame.var_slot2];
                                        frame.out_len += 1;
                                    },
                                    .count, .exists_one => frame.count_acc += 1,
                                    else => unreachable,
                                }
                            }
                        } else {
                            const sv = vm.pop();
                            switch (sv) {
                                .err => {
                                    vm.loop_sp -= 1;
                                    vm.push(sv);
                                    done = true;
                                },
                                .val => |v| {
                                    if (v == .bool_t) {
                                        if (v.bool_t) {
                                            switch (kind) {
                                                .filter => {
                                                    frame.out_ptr[frame.out_len] = locals[frame.var_slot];
                                                    frame.out_len += 1;
                                                },
                                                .map_filter => {
                                                    frame.out_ptr[frame.out_len] = locals[frame.var_slot2];
                                                    frame.out_len += 1;
                                                },
                                                .count, .exists_one => frame.count_acc += 1,
                                                else => unreachable,
                                            }
                                        }
                                    } else {
                                        const err_fn: stdlib.FnId = if (kind == .exists_one) .macro_exists_one else .macro_filter;
                                        _ = vm.ctx.noOverload(err_fn, &.{v}) catch {};
                                        vm.loop_sp -= 1;
                                        vm.pushCtxError();
                                        done = true;
                                    }
                                },
                            }
                        }
                    },
                    .all, .exists => {
                        const is_all = kind == .all;
                        if (vm.err_mask == 0 and stack[vm.sp - 1] == .bool_t) {
                            vm.sp -= 1;
                            if (stack[vm.sp].bool_t == !is_all) {
                                vm.loop_sp -= 1;
                                vm.pushVal(.{ .bool_t = !is_all });
                                done = true;
                            }
                        } else {
                            const sv = vm.pop();
                            switch (sv) {
                                .err => |e| {
                                    frame.saw_err = e;
                                    frame.has_err = true;
                                },
                                .val => |v| {
                                    if (v == .bool_t) {
                                        if (v.bool_t == !is_all) {
                                            vm.loop_sp -= 1;
                                            vm.pushVal(.{ .bool_t = !is_all });
                                            done = true;
                                        }
                                    } else {
                                        _ = vm.ctx.noOverload(if (is_all) .macro_all else .macro_exists, &.{v}) catch {};
                                        vm.loop_sp -= 1;
                                        vm.pushCtxError();
                                        done = true;
                                    }
                                },
                            }
                        }
                    },
                }
                if (done) {
                    pc += 1;
                    continue :sw insts[pc].op;
                }
                const next_idx = frame.idx + 1;
                if (next_idx < frame.len) {
                    if (limited) {
                        if (vm.max_steps) |max| {
                            vm.steps += frame.body_len;
                            if (vm.steps > max) return error.BudgetExceeded;
                        }
                        if (vm.cancel) |c| {
                            if (c.isCanceled()) return error.Canceled;
                        }
                    }
                    frame.idx = next_idx;
                    locals[frame.var_slot] = if (frame.is_map) frame.map_ptr[next_idx].key else frame.list_ptr[next_idx];
                    pc = inst.a;
                    continue :sw insts[pc].op;
                }
                // Loop completed normally.
                vm.loop_sp -= 1;
                switch (kind) {
                    .all => if (frame.has_err) vm.pushErrInfo(frame.saw_err) else vm.pushVal(.{ .bool_t = true }),
                    .exists => if (frame.has_err) vm.pushErrInfo(frame.saw_err) else vm.pushVal(.{ .bool_t = false }),
                    .exists_one => vm.pushVal(.{ .bool_t = frame.count_acc == 1 }),
                    .filter, .map, .map3, .map_filter => vm.pushVal(.{ .list_t = frame.out_ptr[0..frame.out_len] }),
                    .count => vm.pushVal(.{ .int_t = frame.count_acc }),
                }
                pc += 1;
                continue :sw insts[pc].op;
            },
            .set_local => {
                const inst = insts[pc];
                if (vm.err_mask == 0) {
                    vm.sp -= 1;
                    locals[inst.b] = stack[vm.sp];
                    pc += 1;
                } else {
                    const sv = vm.pop();
                    switch (sv) {
                        .val => |v| {
                            locals[inst.b] = v;
                            pc += 1;
                        },
                        .err => {
                            vm.push(sv);
                            pc = inst.a;
                        },
                    }
                }
                continue :sw insts[pc].op;
            },
            .filter_check => {
                const inst = insts[pc];
                if (vm.err_mask == 0 and stack[vm.sp - 1] == .bool_t) {
                    vm.sp -= 1;
                    if (stack[vm.sp].bool_t) {
                        pc += 1;
                    } else {
                        vm.filter_skip = true;
                        vm.pushVal(.{ .null_t = {} });
                        pc = inst.a;
                    }
                } else {
                    const sv = vm.pop();
                    switch (sv) {
                        .val => |v| {
                            if (v == .bool_t) {
                                if (v.bool_t) {
                                    pc += 1;
                                } else {
                                    vm.filter_skip = true;
                                    vm.pushVal(.{ .null_t = {} });
                                    pc = inst.a;
                                }
                            } else {
                                _ = vm.ctx.noOverload(.macro_map, &.{v}) catch {};
                                vm.pushCtxError();
                                pc = inst.a;
                            }
                        },
                        .err => {
                            vm.push(sv);
                            pc = inst.a;
                        },
                    }
                }
                continue :sw insts[pc].op;
            },
            .fail => {
                const inst = insts[pc];
                if (vm.err_mask != 0) {
                    for (vm.sp - inst.b..vm.sp) |s| vm.clearErrSlot(s);
                }
                vm.sp -= inst.b;
                const msg = consts[inst.a].string_t;
                vm.pushErrInfo(.{ .msg = msg, .unbound = false });
                pc += 1;
                continue :sw insts[pc].op;
            },
            .make_list => {
                const n: usize = insts[pc].a;
                if (vm.err_mask != 0) {
                    var failed: ?ErrInfo = null;
                    for (0..n) |i| {
                        const slot = vm.sp - n + i;
                        if (vm.slotIsErr(slot)) {
                            if (failed == null) failed = vm.prog.stack_errs[slot].info;
                            vm.clearErrSlot(slot);
                        }
                    }
                    if (failed) |f| {
                        vm.sp -= n;
                        vm.pushErrInfo(f);
                        pc += 1;
                        continue :sw insts[pc].op;
                    }
                }
                const items = vm.ctx.alloc.alloc(Value, n) catch {
                    vm.sp -= n;
                    vm.pushErrInfo(.{ .msg = "out of memory", .unbound = false });
                    pc += 1;
                    continue :sw insts[pc].op;
                };
                @memcpy(items, stack[vm.sp - n .. vm.sp]);
                vm.sp -= n;
                vm.pushVal(.{ .list_t = items });
                pc += 1;
                continue :sw insts[pc].op;
            },
            .make_map => {
                const n: usize = insts[pc].a;
                var failed: ?ErrInfo = null;
                var bad_key = false;
                if (vm.err_mask != 0) {
                    for (0..n) |i| {
                        const ks = vm.sp - 2 * n + 2 * i;
                        const vs = ks + 1;
                        const k_err = vm.slotIsErr(ks);
                        const v_err = vm.slotIsErr(vs);
                        if (k_err) {
                            if (failed == null) failed = vm.prog.stack_errs[ks].info;
                            vm.clearErrSlot(ks);
                        }
                        if (v_err) {
                            if (failed == null) failed = vm.prog.stack_errs[vs].info;
                            vm.clearErrSlot(vs);
                        }
                        if (failed == null and !k_err and !v_err) {
                            switch (stack[ks]) {
                                .int_t, .uint_t, .bool_t, .string_t => {},
                                else => bad_key = true,
                            }
                        }
                    }
                } else {
                    for (0..n) |i| {
                        const ks = vm.sp - 2 * n + 2 * i;
                        switch (stack[ks]) {
                            .int_t, .uint_t, .bool_t, .string_t => {},
                            else => bad_key = true,
                        }
                    }
                }
                if (failed) |f| {
                    vm.sp -= 2 * n;
                    vm.pushErrInfo(f);
                    pc += 1;
                    continue :sw insts[pc].op;
                }
                if (bad_key) {
                    vm.sp -= 2 * n;
                    vm.pushErr("bad key type: map key must be int, uint, bool, or string", .{});
                    pc += 1;
                    continue :sw insts[pc].op;
                }
                const entries = vm.ctx.alloc.alloc(Map.Entry, n) catch {
                    vm.sp -= 2 * n;
                    vm.pushErrInfo(.{ .msg = "out of memory", .unbound = false });
                    pc += 1;
                    continue :sw insts[pc].op;
                };
                for (0..n) |i| {
                    entries[i] = .{
                        .key = stack[vm.sp - 2 * n + 2 * i],
                        .value = stack[vm.sp - 2 * n + 2 * i + 1],
                    };
                }
                vm.sp -= 2 * n;
                const m = Map.init(vm.ctx.alloc, entries) catch |e| switch (e) {
                    error.OutOfMemory => {
                        vm.pushErrInfo(.{ .msg = "out of memory", .unbound = false });
                        pc += 1;
                        continue :sw insts[pc].op;
                    },
                    error.RepeatedKey => {
                        vm.pushErr("Failed with repeated key", .{});
                        pc += 1;
                        continue :sw insts[pc].op;
                    },
                };
                vm.pushVal(.{ .map_t = m });
                pc += 1;
                continue :sw insts[pc].op;
            },
            .ret => {},
        }
        return vm.pop();
    }

    inline fn pushIntArith(vm: *Vm, fid: stdlib.FnId, x: i64, y: i64) void {
        switch (fid) {
            .add => {
                const r = @addWithOverflow(x, y);
                if (r[1] == 0) vm.pushVal(.{ .int_t = r[0] }) else vm.pushErr("return error for overflow: integer addition {d} + {d}", .{ x, y });
            },
            .sub => {
                const r = @subWithOverflow(x, y);
                if (r[1] == 0) vm.pushVal(.{ .int_t = r[0] }) else vm.pushErr("return error for overflow: integer subtraction {d} - {d}", .{ x, y });
            },
            .mul => {
                const r = @mulWithOverflow(x, y);
                if (r[1] == 0) vm.pushVal(.{ .int_t = r[0] }) else vm.pushErr("return error for overflow: integer multiplication {d} * {d}", .{ x, y });
            },
            .div => {
                if (y == 0) {
                    vm.pushErr("divide by zero (integer division by zero)", .{});
                } else if (x == std.math.minInt(i64) and y == -1) {
                    vm.pushErr("return error for overflow: integer division overflow", .{});
                } else {
                    vm.pushVal(.{ .int_t = @divTrunc(x, y) });
                }
            },
            .rem => {
                if (y == 2) {
                    // Constant power-of-two modulus: compiles to branchless bitops instead of idiv.
                    vm.pushVal(.{ .int_t = @rem(x, @as(i64, 2)) });
                } else if (y == 0) {
                    vm.pushErr("modulus by zero", .{});
                } else if (x == std.math.minInt(i64) and y == -1) {
                    vm.pushErr("return error for overflow: integer modulus overflow", .{});
                } else {
                    vm.pushVal(.{ .int_t = @rem(x, y) });
                }
            },
            else => unreachable,
        }
    }

    inline fn evalCmpValues(vm: *Vm, fid: stdlib.FnId, lhs: Value, rhs: Value) RunError!StackVal {
        if (lhs == .int_t and rhs == .int_t) {
            const x = lhs.int_t;
            const y = rhs.int_t;
            const res = switch (fid) {
                .eq => x == y,
                .ne => x != y,
                .lt => x < y,
                .le => x <= y,
                .gt => x > y,
                .ge => x >= y,
                else => unreachable,
            };
            return .{ .val = .{ .bool_t = res } };
        }
        return vm.evalCmpSlow(fid, lhs, rhs);
    }

    noinline fn evalCmpSlow(vm: *Vm, fid: stdlib.FnId, lhs: Value, rhs: Value) RunError!StackVal {
        if (fid == .eq) return .{ .val = .{ .bool_t = Value.eql(lhs, rhs) } };
        if (fid == .ne) return .{ .val = .{ .bool_t = !Value.eql(lhs, rhs) } };
        const result = stdlib.call(&vm.ctx, fid, &.{ lhs, rhs }) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Eval => return .{ .err = .{ .msg = vm.ctx.err_msg, .unbound = vm.ctx.unbound } },
        };
        return .{ .val = result };
    }

    fn callStdlibSlow(vm: *Vm, fid: stdlib.FnId, arity: usize) RunError!void {
        const base = vm.sp - arity;
        if (vm.err_mask != 0) {
            var failed: ?ErrInfo = null;
            for (0..arity) |i| {
                const slot = base + i;
                if (vm.slotIsErr(slot)) {
                    if (failed == null) failed = vm.prog.stack_errs[slot].info;
                    vm.clearErrSlot(slot);
                }
            }
            if (failed) |f| {
                vm.sp = base;
                vm.pushErrInfo(f);
                return;
            }
        }
        // Pass stack slice directly — zero copy into args_buf!
        const args = vm.prog.stack[base..vm.sp];
        vm.sp = base;
        const result = stdlib.call(&vm.ctx, fid, args) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Eval => {
                vm.pushCtxError();
                return;
            },
        };
        vm.pushVal(result);
    }

    fn mergeLogical(vm: *Vm, is_or: bool, lhs: StackVal, rhs: StackVal) StackVal {
        const absorbing = is_or;
        if (rhs == .val and rhs.val == .bool_t and rhs.val.bool_t == absorbing) {
            return .{ .val = .{ .bool_t = absorbing } };
        }
        if (lhs == .val and lhs.val == .bool_t and lhs.val.bool_t == absorbing) {
            return .{ .val = .{ .bool_t = absorbing } };
        }
        if (lhs == .err) return lhs;
        if (rhs == .err) return rhs;
        const id: stdlib.FnId = if (is_or) .or_msg else .and_msg;
        if (lhs.val != .bool_t) {
            _ = vm.ctx.noOverload(id, &.{lhs.val}) catch {};
            return .{ .err = .{ .msg = vm.ctx.err_msg, .unbound = false } };
        }
        if (rhs.val != .bool_t) {
            _ = vm.ctx.noOverload(id, &.{rhs.val}) catch {};
            return .{ .err = .{ .msg = vm.ctx.err_msg, .unbound = false } };
        }
        return .{ .val = .{ .bool_t = !absorbing } };
    }

    fn doSelect(vm: *Vm, inst: Inst, operand: StackVal) void {
        const field = vm.prog.consts[inst.a].string_t;
        const hash = vm.prog.const_hashes[inst.a];
        switch (operand) {
            .err => |e| {
                if (inst.b != no_chain and e.unbound) {
                    vm.push(vm.resolveQualified(inst.b, operand));
                } else {
                    vm.push(operand);
                }
            },
            .val => |v| switch (v) {
                .map_t => |m| {
                    if (inst.op == .select_test) {
                        vm.pushVal(.{ .bool_t = m.hasString(field, hash) });
                    } else if (m.getString(field, hash)) |val| {
                        vm.pushVal(val);
                    } else {
                        vm.pushErr("no such key: '{s}'", .{field});
                    }
                },
                else => {
                    if (inst.op == .select_test) {
                        vm.pushErr("no such field: has() is only supported on maps", .{});
                    } else {
                        vm.pushErr("no such field: cannot select field '{s}' of {s}", .{ field, v.typeOf().name() });
                    }
                },
            },
        }
    }

    fn doIndexConstStr(vm: *Vm, inst: Inst, operand: StackVal) void {
        const key = vm.prog.consts[inst.a].string_t;
        const hash = vm.prog.const_hashes[inst.a];
        switch (operand) {
            .err => vm.push(operand),
            .val => |v| switch (v) {
                .map_t => |m| {
                    if (m.getString(key, hash)) |val| {
                        vm.pushVal(val);
                    } else {
                        vm.pushErr("no such key: {s}", .{key});
                    }
                },
                .list_t => {
                    vm.pushErr("invalid_argument: list index must be an integer, not string", .{});
                },
                else => {
                    _ = vm.ctx.noOverload(.index, &.{ v, .{ .string_t = key } }) catch {};
                    vm.pushCtxError();
                },
            },
        }
    }

    fn resolveQualified(vm: *Vm, chain_idx: u32, operand: StackVal) StackVal {
        const candidates = vm.prog.run_candidates[chain_idx];
        const vars = vm.prog.run_vars;
        if (vars.len > 0) {
            const hint = vm.prog.last_chain_var_idx[chain_idx];
            if (hint < vars.len) {
                for (candidates) |cand| {
                    if (std.mem.eql(u8, vars[hint].name, cand)) {
                        return .{ .val = vars[hint].value };
                    }
                }
            }
            for (candidates) |cand| {
                for (vars, 0..) |v, vi| {
                    if (std.mem.eql(u8, v.name, cand)) {
                        vm.prog.last_chain_var_idx[chain_idx] = @intCast(vi);
                        return .{ .val = v.value };
                    }
                }
            }
        }
        for (candidates) |cand| {
            if (value_mod.Type.fromName(cand)) |t| {
                return .{ .val = .{ .type_t = t } };
            }
        }
        return operand;
    }

    fn doCall(vm: *Vm, inst: Inst) RunError!void {
        const arity: usize = inst.b;
        const fid: stdlib.FnId = @fromBackingInt(@intCast(inst.a));
        // Fast paths for string functions and list membership.
        if (arity == 2 and vm.err_mask == 0) {
            if (fid == .contains or fid == .starts_with or fid == .ends_with) {
                const a = vm.prog.stack[vm.sp - 2];
                const b = vm.prog.stack[vm.sp - 1];
                if (a == .string_t and b == .string_t) {
                    const hay = a.string_t;
                    const needle = b.string_t;
                    const result = switch (fid) {
                        .contains => needle.len == 0 or (needle.len <= hay.len and strsearch.indexOf(hay, needle) != null),
                        .starts_with => std.mem.startsWith(u8, hay, needle),
                        .ends_with => std.mem.endsWith(u8, hay, needle),
                        else => unreachable,
                    };
                    vm.sp -= 1;
                    vm.prog.stack[vm.sp - 1] = .{ .bool_t = result };
                    return;
                }
            } else if (fid == .in and vm.prog.stack[vm.sp - 1] == .list_t) {
                // List membership fast path.
                const container = vm.prog.stack[vm.sp - 1].list_t;
                const needle = vm.prog.stack[vm.sp - 2];
                var found = false;
                for (container) |item| {
                    if (Value.eql(needle, item)) {
                        found = true;
                        break;
                    }
                }
                vm.sp -= 1;
                vm.prog.stack[vm.sp - 1] = .{ .bool_t = found };
                return;
            }
        }
        try vm.callStdlibSlow(fid, arity);
    }

    fn doFormatConstArgs(vm: *Vm, inst: Inst) RunError!void {
        const arity: usize = inst.b;
        const base = vm.sp - arity;
        if (vm.err_mask != 0) {
            var failed: ?ErrInfo = null;
            for (0..arity) |i| {
                const slot = base + i;
                if (vm.slotIsErr(slot)) {
                    if (failed == null) failed = vm.prog.stack_errs[slot].info;
                    vm.clearErrSlot(slot);
                }
            }
            if (failed) |f| {
                vm.sp = base;
                vm.pushErrInfo(f);
                return;
            }
        }
        const args = vm.prog.stack[base..vm.sp];
        vm.sp = base;
        const cf = &vm.prog.formats[inst.a];
        const result = ext.runCompiledFormat(&vm.ctx, cf, args) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Eval => {
                vm.pushCtxError();
                return;
            },
        };
        vm.pushVal(result);
    }

    fn doFormatConstList(vm: *Vm, inst: Inst) RunError!void {
        const list_sv = vm.pop();
        switch (list_sv) {
            .err => vm.push(list_sv),
            .val => |v| {
                if (v != .list_t) {
                    _ = vm.ctx.noOverload(.ext_format, &.{ .{ .string_t = "" }, v }) catch {};
                    vm.pushCtxError();
                    return;
                }
                const cf = &vm.prog.formats[inst.a];
                const result = ext.runCompiledFormat(&vm.ctx, cf, v.list_t) catch |e| switch (e) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.Eval => {
                        vm.pushCtxError();
                        return;
                    },
                };
                vm.pushVal(result);
            },
        }
    }

    /// Invoke a host-provided function. Error-argument propagation and
    /// error-value semantics mirror the standard call path: host errors
    /// (error.Eval via ctx.fail/noOverloadNamed) become absorbable error
    /// values.
    fn doHostCall(vm: *Vm, inst: Inst) RunError!void {
        const arity: usize = inst.b;
        const base = vm.sp - arity;
        if (vm.err_mask != 0) {
            var failed: ?ErrInfo = null;
            for (0..arity) |i| {
                const slot = base + i;
                if (vm.slotIsErr(slot)) {
                    if (failed == null) failed = vm.prog.stack_errs[slot].info;
                    vm.clearErrSlot(slot);
                }
            }
            if (failed) |f| {
                vm.sp = base;
                vm.pushErrInfo(f);
                return;
            }
        }
        const args = vm.prog.stack[base..vm.sp];
        vm.sp = base;
        const hf = vm.prog.host[inst.a];
        const result = hf.func(&vm.ctx, args) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            error.Eval => {
                vm.pushCtxError();
                return;
            },
        };
        vm.pushVal(result);
    }

    fn doMacro(vm: *Vm, inst: Inst) RunError!void {
        const info = vm.prog.macros[inst.a];
        const range_val = vm.pop();
        switch (range_val) {
            .err => {
                vm.push(range_val);
                return;
            },
            .val => |v| switch (v) {
                .list_t => |l| return vm.doMacroSlice(inst.op, info, Value, l),
                .map_t => |m| return vm.doMacroSlice(inst.op, info, Map.Entry, m.entries),
                else => {
                    vm.pushErr("no_matching_overload: cannot range over {s}", .{v.typeOf().name()});
                    return;
                },
            },
        }
    }

    fn doMacroSlice(vm: *Vm, op: Op, info: MacroInfo, comptime Elem: type, slice: []const Elem) RunError!void {
        // Hoisted native fast loop for single-instruction `cmp_local_const` /
        // `cmp_local_local` predicates over `all` / `exists` / `exists_one` / `count` / `filter`.
        if (!vm.limited and info.pred_end - info.pred_start == 2) {
            const first = vm.prog.insts[info.pred_start];
            if ((first.op == .cmp_local_const or (first.op == .cmp_local_local and first.a != info.var_slot)) and first.b == info.var_slot) {
                const rhs = if (first.op == .cmp_local_const) vm.prog.consts[first.a] else vm.prog.locals[first.a];
                const fid: stdlib.FnId = @fromBackingInt(first.c);
                if (rhs == .int_t and (op == .macro_all or op == .macro_exists)) {
                    const is_all = op == .macro_all;
                    const y = rhs.int_t;
                    for (slice, 0..) |elem, idx| {
                        const v = if (Elem == Value) elem else elem.key;
                        if (v != .int_t) {
                            return vm.doMacroSliceFrom(op, info, Elem, slice, idx);
                        }
                        const x = v.int_t;
                        const p = switch (fid) {
                            .eq => x == y,
                            .ne => x != y,
                            .lt => x < y,
                            .le => x <= y,
                            .gt => x > y,
                            .ge => x >= y,
                            else => unreachable,
                        };
                        if (p == !is_all) {
                            vm.pushVal(.{ .bool_t = !is_all });
                            return;
                        }
                    }
                    vm.pushVal(.{ .bool_t = is_all });
                    return;
                }
                if (rhs == .string_t and (fid == .eq or fid == .ne) and (op == .macro_all or op == .macro_exists)) {
                    const is_all = op == .macro_all;
                    const y = rhs.string_t;
                    for (slice, 0..) |elem, idx| {
                        const v = if (Elem == Value) elem else elem.key;
                        if (v != .string_t) {
                            return vm.doMacroSliceFrom(op, info, Elem, slice, idx);
                        }
                        const eq = std.mem.eql(u8, v.string_t, y);
                        const p = if (fid == .eq) eq else !eq;
                        if (p == !is_all) {
                            vm.pushVal(.{ .bool_t = !is_all });
                            return;
                        }
                    }
                    vm.pushVal(.{ .bool_t = is_all });
                    return;
                }
            }
        }
        return vm.doMacroSliceFrom(op, info, Elem, slice, 0);
    }

    fn doMacroSliceFrom(vm: *Vm, op: Op, info: MacroInfo, comptime Elem: type, slice: []const Elem, start_idx: usize) RunError!void {
        switch (op) {
            .macro_all, .macro_exists => {
                const is_all = op == .macro_all;
                var saw_error: ?StackVal = null;
                for (slice[start_idx..]) |elem| {
                    vm.prog.locals[info.var_slot] = if (Elem == Value) elem else elem.key;
                    const p = try vm.subrun(info.pred_start, info.pred_end);
                    switch (p) {
                        .val => |v| {
                            if (v == .bool_t) {
                                if (v.bool_t == !is_all) {
                                    vm.pushVal(.{ .bool_t = !is_all });
                                    return;
                                }
                            } else {
                                _ = vm.ctx.noOverload(if (is_all) .macro_all else .macro_exists, &.{v}) catch {};
                                vm.pushCtxError();
                                return;
                            }
                        },
                        .err => saw_error = p,
                    }
                }
                if (saw_error) |e| {
                    vm.push(e);
                } else {
                    vm.pushVal(.{ .bool_t = is_all });
                }
            },
            .macro_exists_one => {
                var count: usize = 0;
                for (slice) |elem| {
                    vm.prog.locals[info.var_slot] = if (Elem == Value) elem else elem.key;
                    const p = try vm.subrun(info.pred_start, info.pred_end);
                    switch (p) {
                        .val => |v| {
                            if (v != .bool_t) {
                                _ = vm.ctx.noOverload(.macro_exists_one, &.{v}) catch {};
                                vm.pushCtxError();
                                return;
                            }
                            if (v.bool_t) count += 1;
                        },
                        .err => {
                            vm.push(p);
                            return;
                        },
                    }
                }
                vm.pushVal(.{ .bool_t = count == 1 });
            },
            .macro_filter => {
                const items = vm.ctx.alloc.alloc(Value, slice.len) catch return error.OutOfMemory;
                var n: usize = 0;
                for (slice) |elem| {
                    const item = if (Elem == Value) elem else elem.key;
                    vm.prog.locals[info.var_slot] = item;
                    const p = try vm.subrun(info.pred_start, info.pred_end);
                    switch (p) {
                        .val => |v| {
                            if (v != .bool_t) {
                                _ = vm.ctx.noOverload(.macro_filter, &.{v}) catch {};
                                vm.pushCtxError();
                                return;
                            }
                            if (v.bool_t) {
                                items[n] = item;
                                n += 1;
                            }
                        },
                        .err => {
                            vm.push(p);
                            return;
                        },
                    }
                }
                vm.pushVal(.{ .list_t = items[0..n] });
            },
            .macro_map => {
                const out = vm.ctx.alloc.alloc(Value, slice.len) catch return error.OutOfMemory;
                var n: usize = 0;
                for (slice) |elem| {
                    vm.prog.locals[info.var_slot] = if (Elem == Value) elem else elem.key;
                    const t = try vm.subrun(info.pred_start, info.pred_end);
                    switch (t) {
                        .val => |v| {
                            out[n] = v;
                            n += 1;
                        },
                        .err => {
                            vm.push(t);
                            return;
                        },
                    }
                }
                vm.pushVal(.{ .list_t = out[0..n] });
            },
            .macro_map3 => {
                // Single fused sub-program `[pred, filter_check(ret), transform, ret]`.
                const out = vm.ctx.alloc.alloc(Value, slice.len) catch return error.OutOfMemory;
                var n: usize = 0;
                for (slice) |elem| {
                    vm.prog.locals[info.var_slot] = if (Elem == Value) elem else elem.key;
                    vm.filter_skip = false;
                    const t = try vm.subrun(info.pred_start, info.pred_end);
                    if (vm.filter_skip) continue;
                    switch (t) {
                        .val => |v| {
                            out[n] = v;
                            n += 1;
                        },
                        .err => {
                            vm.push(t);
                            return;
                        },
                    }
                }
                vm.pushVal(.{ .list_t = out[0..n] });
            },
            .macro_map_filter => {
                // Single fused sub-program `[transform, set_local(slot2, ret), pred, ret]`.
                const out = vm.ctx.alloc.alloc(Value, slice.len) catch return error.OutOfMemory;
                var n: usize = 0;
                for (slice) |elem| {
                    vm.prog.locals[info.var_slot] = if (Elem == Value) elem else elem.key;
                    const p = try vm.subrun(info.pred_start, info.pred_end);
                    switch (p) {
                        .val => |v| {
                            if (v != .bool_t) {
                                _ = vm.ctx.noOverload(.macro_filter, &.{v}) catch {};
                                vm.pushCtxError();
                                return;
                            }
                            if (v.bool_t) {
                                out[n] = vm.prog.locals[info.var_slot2];
                                n += 1;
                            }
                        },
                        .err => {
                            vm.push(p);
                            return;
                        },
                    }
                }
                vm.pushVal(.{ .list_t = out[0..n] });
            },
            .macro_count => {
                var n: i64 = 0;
                for (slice) |elem| {
                    vm.prog.locals[info.var_slot] = if (Elem == Value) elem else elem.key;
                    const p = try vm.subrun(info.pred_start, info.pred_end);
                    switch (p) {
                        .val => |v| {
                            if (v != .bool_t) {
                                _ = vm.ctx.noOverload(.macro_filter, &.{v}) catch {};
                                vm.pushCtxError();
                                return;
                            }
                            if (v.bool_t) n += 1;
                        },
                        .err => {
                            vm.push(p);
                            return;
                        },
                    }
                }
                vm.pushVal(.{ .int_t = n });
            },
            else => unreachable,
        }
    }

    /// Run a sub-program leaving its single result value. Fast-paths
    /// single-instruction fused comparisons (`cmp_local_const` /
    /// `cmp_local_local`) without entering `execStackVal`.
    inline fn subrun(vm: *Vm, start: u32, end: u32) RunError!StackVal {
        if (end - start == 2) {
            const first = vm.prog.insts[start];
            if (first.op == .cmp_local_const or first.op == .cmp_local_local) {
                if (vm.limited) {
                    if (vm.max_steps) |max| {
                        vm.steps += 2;
                        if (vm.steps > max) return error.BudgetExceeded;
                    }
                    if (vm.cancel) |c| {
                        if (c.isCanceled()) return error.Canceled;
                    }
                }
                const lhs = vm.prog.locals[first.b];
                const rhs = if (first.op == .cmp_local_const) vm.prog.consts[first.a] else vm.prog.locals[first.a];
                const fid: stdlib.FnId = @fromBackingInt(first.c);
                return vm.evalCmpValues(fid, lhs, rhs);
            }
        }
        return vm.execStackVal(start, end);
    }
};

// ---- compiler ----

const ScopeEntry = struct {
    name: []const u8,
    slot: u32,
};

pub const CompileOptions = struct {
    /// Enabled extensions; dispatched functions are gated on this set.
    ext: ext.Extensions = .{},
    /// Host-provided functions (see HostFn), resolved for call names the
    /// standard library does not define; standard names take precedence
    /// and cannot be overridden. The slice is borrowed: it must outlive
    /// the compiled Program.
    host: []const HostFn = &.{},
};

pub const Compiler = struct {
    const FoldTag = enum(u2) { unknown, non_const, constant };

    alloc: std.mem.Allocator,
    tree: ast.Ast,
    options: CompileOptions = .{},
    insts: std.ArrayList(Inst),
    consts: std.ArrayList(Value),
    names: std.ArrayList([]const u8),
    name_abs: std.ArrayList(bool),
    name_uses: std.ArrayList(u32),
    chains: std.ArrayList([]const u8),
    chain_abs: std.ArrayList(bool),
    macros: std.ArrayList(MacroInfo),
    regexes: std.ArrayList(*regex.Regex),
    formats: std.ArrayList(ext.CompiledFormat),
    const_sets: std.ArrayList(ConstSet),
    scope: std.ArrayList(ScopeEntry),
    n_locals: usize = 0,
    macro_depth: usize = 0,
    max_stack: usize = 0,
    stack_depth: usize = 0,
    max_arity: usize = 0,
    fold_ctx: stdlib.Ctx,
    fold_tags: []FoldTag,
    fold_vals: []Value,
    in_fold: bool = false,

    /// Compile an AST into a heap-allocated Program (call `deinit` on the
    /// program when done). `alloc` must outlive the program.
    pub fn compile(alloc: std.mem.Allocator, tree: ast.Ast, options: CompileOptions) Error!*Program {
        return compileRoot(alloc, tree, tree.root, options, false);
    }

    fn compileRoot(
        alloc: std.mem.Allocator,
        tree: ast.Ast,
        root: ast.NodeIndex,
        options: CompileOptions,
        in_fold: bool,
    ) Error!*Program {
        var stack_tags: [64]FoldTag = undefined;
        var stack_vals: [64]Value = undefined;
        const heap_fold = tree.nodes.len > stack_tags.len;
        const fold_tags: []FoldTag = if (heap_fold)
            (alloc.alloc(FoldTag, tree.nodes.len) catch return error.OutOfMemory)
        else
            stack_tags[0..tree.nodes.len];
        defer if (heap_fold) alloc.free(fold_tags);
        const fold_vals: []Value = if (heap_fold)
            (alloc.alloc(Value, tree.nodes.len) catch return error.OutOfMemory)
        else
            stack_vals[0..tree.nodes.len];
        defer if (heap_fold) alloc.free(fold_vals);
        @memset(fold_tags, .unknown);

        var comp = Compiler{
            .alloc = alloc,
            .tree = tree,
            .options = options,
            .insts = .empty,
            .consts = .empty,
            .names = .empty,
            .name_abs = .empty,
            .name_uses = .empty,
            .chains = .empty,
            .chain_abs = .empty,
            .macros = .empty,
            .regexes = .empty,
            .formats = .empty,
            .const_sets = .empty,
            .scope = .empty,
            .fold_ctx = stdlib.Ctx.init(alloc),
            .fold_tags = fold_tags,
            .fold_vals = fold_vals,
            .in_fold = in_fold,
        };
        comp.fold_ctx.ext = options.ext;
        comp.insts.ensureTotalCapacity(alloc, @max(16, tree.nodes.len * 2)) catch return error.OutOfMemory;
        try comp.emitNode(root);
        try comp.emit(.{ .op = .ret });
        return comp.finish();
    }

    fn emit(c: *Compiler, inst: Inst) Error!void {
        try c.insts.append(c.alloc, inst);
    }

    fn here(c: *Compiler) u32 {
        return @intCast(c.insts.items.len);
    }

    fn addConst(c: *Compiler, v: Value) Error!u32 {
        // Dedup scalar kinds to keep the pool small.
        switch (v) {
            .int_t, .uint_t, .double_t, .bool_t, .null_t, .type_t => {
                for (c.consts.items, 0..) |k, i| {
                    if (std.meta.activeTag(k) == std.meta.activeTag(v) and Value.eql(k, v)) {
                        return @intCast(i);
                    }
                }
            },
            else => {},
        }
        try c.consts.append(c.alloc, v);
        return @intCast(c.consts.items.len - 1);
    }

    fn addName(c: *Compiler, name: []const u8, abs: bool) Error!u32 {
        const weight: u32 = if (c.macro_depth > 0) 2 else 1;
        for (c.names.items, 0..) |n, i| {
            if (std.mem.eql(u8, n, name) and c.name_abs.items[i] == abs) {
                c.name_uses.items[i] +|= weight;
                return @intCast(i);
            }
        }
        try c.names.append(c.alloc, name);
        try c.name_abs.append(c.alloc, abs);
        try c.name_uses.append(c.alloc, weight);
        return @intCast(c.names.items.len - 1);
    }

    fn addChain(c: *Compiler, chain: []const u8, abs: bool) Error!u32 {
        try c.chains.append(c.alloc, chain);
        try c.chain_abs.append(c.alloc, abs);
        return @intCast(c.chains.items.len - 1);
    }

    /// Index of a host function by name, if registered.
    fn hostIndexOf(c: *Compiler, name: []const u8) ?u32 {
        for (c.options.host, 0..) |hf, i| {
            if (std.mem.eql(u8, hf.name, name)) return @intCast(i);
        }
        return null;
    }

    fn addConstSet(c: *Compiler, list: []const Value) Error!u32 {
        var cs = ConstSet{ .list = list };
        // Small homogeneous int list: unrolled i64 scan.
        if (list.len > 0 and list.len <= 8) {
            var all_int = true;
            for (list) |item| {
                if (item != .int_t) {
                    all_int = false;
                    break;
                }
            }
            if (all_int) {
                const ints = c.alloc.alloc(i64, list.len) catch return error.OutOfMemory;
                for (list, 0..) |item, i| ints[i] = item.int_t;
                cs.ints = ints;
            }
        }
        // Larger lists (or >4 non-int lists): build a compile-time hash set.
        if (list.len > 8 or (cs.ints.len == 0 and list.len > 4)) {
            var unique: std.ArrayList(Map.Entry) = .empty;
            defer unique.deinit(c.alloc);
            unique.ensureTotalCapacity(c.alloc, list.len) catch return error.OutOfMemory;
            for (list) |item| {
                var dup = false;
                for (unique.items) |e| {
                    if (Value.eql(e.key, item)) {
                        dup = true;
                        break;
                    }
                }
                if (!dup) {
                    unique.appendAssumeCapacity(.{ .key = item, .value = .{ .bool_t = true } });
                }
            }
            const owned = unique.toOwnedSlice(c.alloc) catch return error.OutOfMemory;
            const m = Map.init(c.alloc, owned) catch |e| switch (e) {
                error.OutOfMemory => {
                    c.alloc.free(owned);
                    return error.OutOfMemory;
                },
                error.RepeatedKey => unreachable,
            };
            cs.map = m;
            cs.owned_entries = owned;
        }
        try c.const_sets.append(c.alloc, cs);
        return @intCast(c.const_sets.items.len - 1);
    }

    fn addRegex(c: *Compiler, pattern: []const u8) Error!?u32 {
        for (c.regexes.items, 0..) |re, i| {
            if (std.mem.eql(u8, re.pattern, pattern)) return @intCast(i);
        }
        const re = c.alloc.create(regex.Regex) catch return error.OutOfMemory;
        re.* = regex.Regex.compile(c.alloc, pattern) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return null, // invalid pattern: runtime reports it
        };
        try c.regexes.append(c.alloc, re);
        return @intCast(c.regexes.items.len - 1);
    }

    fn pushDepth(c: *Compiler) void {
        c.stack_depth += 1;
        if (c.stack_depth > c.max_stack) c.max_stack = c.stack_depth;
    }

    fn popDepth(c: *Compiler, n: usize) void {
        c.stack_depth -= n;
    }

    /// Fold a node to a compile-time constant when possible (memoized O(N)).
    fn tryFold(c: *Compiler, node: ast.NodeIndex) Error!?Value {
        switch (c.fold_tags[node]) {
            .non_const => return null,
            .constant => return c.fold_vals[node],
            .unknown => {},
        }
        const res = try c.tryFoldUncached(node);
        if (res) |v| {
            c.fold_tags[node] = .constant;
            c.fold_vals[node] = v;
        } else {
            c.fold_tags[node] = .non_const;
        }
        return res;
    }

    fn tryFoldUncached(c: *Compiler, node: ast.NodeIndex) Error!?Value {
        const n = c.tree.nodes[node];
        switch (n.kind) {
            .int, .uint, .double, .string, .bytes, .bool_, .null_ => {
                return valueOfLiteral(n);
            },
            .list => {
                const kids = c.tree.children(node);
                // Verify all children fold before allocating in `c.alloc` so
                // non-constant lists never leak throwaway slices into the arena.
                for (kids) |k| {
                    if ((try c.tryFold(k)) == null) return null;
                }
                const items = c.alloc.alloc(Value, kids.len) catch return error.OutOfMemory;
                for (kids, 0..) |k, i| items[i] = c.fold_vals[k];
                return .{ .list_t = items };
            },
            .map => {
                const kids = c.tree.children(node);
                const count = kids.len / 2;
                for (0..count) |i| {
                    const k = (try c.tryFold(kids[2 * i])) orelse return null;
                    switch (k) {
                        .int_t, .uint_t, .bool_t, .string_t => {},
                        else => return null,
                    }
                    if ((try c.tryFold(kids[2 * i + 1])) == null) return null;
                }
                const entries = c.alloc.alloc(Map.Entry, count) catch return error.OutOfMemory;
                for (0..count) |i| {
                    entries[i] = .{ .key = c.fold_vals[kids[2 * i]], .value = c.fold_vals[kids[2 * i + 1]] };
                }
                const m = Map.init(c.alloc, entries) catch return null;
                return .{ .map_t = m };
            },
            .call => {
                const kids = c.tree.children(node);
                if (kids.len == 0 or kids.len > 8) return null;
                const fid = stdlib.fnIdFromName(n.payload.str);
                if (fid == .unknown or fid == .matches) return null;
                var args: [8]Value = undefined;
                for (kids, 0..) |k, i| {
                    args[i] = (try c.tryFold(k)) orelse return null;
                }
                c.fold_ctx.err_msg = "";
                return stdlib.call(&c.fold_ctx, fid, args[0..kids.len]) catch null;
            },
            .neg, .not => {
                const operand = c.tree.children(node)[0];
                const v = (try c.tryFold(operand)) orelse return null;
                c.fold_ctx.err_msg = "";
                const fid: stdlib.FnId = if (n.kind == .neg) .neg else .not;
                return stdlib.call(&c.fold_ctx, fid, &.{v}) catch null;
            },
            .select => {
                const operand = c.tree.children(node)[0];
                const v = (try c.tryFold(operand)) orelse return null;
                if (v != .map_t) return null;
                const key = Value{ .string_t = n.payload.str };
                if (n.flags.test_only) return .{ .bool_t = v.map_t.has(key) };
                return v.map_t.get(key);
            },
            .and_, .or_ => {
                const kids = c.tree.children(node);
                const absorbing = n.kind == .or_;
                const lhs = (try c.tryFold(kids[0])) orelse return null;
                if (lhs != .bool_t) return null;
                if (lhs.bool_t == absorbing) return .{ .bool_t = absorbing };
                const rhs = (try c.tryFold(kids[1])) orelse return null;
                if (rhs != .bool_t) return null;
                return rhs;
            },
            .ternary => {
                const kids = c.tree.children(node);
                const cond = (try c.tryFold(kids[0])) orelse return null;
                if (cond != .bool_t) return null;
                return try c.tryFold(if (cond.bool_t) kids[1] else kids[2]);
            },
            .macro => {
                if (c.in_fold) return null;
                var bound: [16][]const u8 = undefined;
                if (!c.isClosedPure(node, bound[0..0])) return null;
                const sub = Compiler.compileRoot(c.alloc, c.tree, node, c.options, true) catch return null;
                defer sub.deinit(c.alloc);
                const res = sub.run(c.alloc, &.{}, "", .{ .max_steps = 4096 }) catch return null;
                return switch (res) {
                    .value => |v| v,
                    .err => null,
                };
            },
            else => return null,
        }
    }

    /// True when `node` contains no free variables, no host calls, and no
    /// unknown functions, so it can be folded safely at compile time.
    fn isClosedPure(c: *Compiler, node: ast.NodeIndex, bound: []const []const u8) bool {
        const n = c.tree.nodes[node];
        switch (n.kind) {
            .int, .uint, .double, .string, .bytes, .bool_, .null_ => return true,
            .ident => {
                if (n.flags.abs) return false;
                for (bound) |b| {
                    if (std.mem.eql(u8, b, n.payload.str)) return true;
                }
                return false;
            },
            .call => {
                const fid = stdlib.fnIdFromName(n.payload.str);
                if (fid == .unknown or fid == .matches) return false;
                for (c.tree.children(node)) |k| {
                    if (!c.isClosedPure(k, bound)) return false;
                }
                return true;
            },
            .macro => {
                const kids = c.tree.children(node);
                if (!c.isClosedPure(kids[1], bound)) return false;
                if (bound.len >= 16) return false;
                var next_bound: [16][]const u8 = undefined;
                @memcpy(next_bound[0..bound.len], bound);
                next_bound[bound.len] = c.tree.nodes[kids[0]].payload.str;
                const nb = next_bound[0 .. bound.len + 1];
                if (!c.isClosedPure(kids[2], nb)) return false;
                if (kids.len > 3 and !c.isClosedPure(kids[3], nb)) return false;
                return true;
            },
            .struct_ => return false,
            else => {
                for (c.tree.children(node)) |k| {
                    if (!c.isClosedPure(k, bound)) return false;
                }
                return true;
            },
        }
    }

    fn valueOfLiteral(n: ast.Node) Value {
        return switch (n.kind) {
            .int => .{ .int_t = n.payload.int },
            .uint => .{ .uint_t = n.payload.uint },
            .double => .{ .double_t = n.payload.double },
            .string => .{ .string_t = n.payload.str },
            .bytes => .{ .bytes_t = n.payload.str },
            .bool_ => .{ .bool_t = n.payload.int != 0 },
            .null_ => .{ .null_t = {} },
            else => unreachable,
        };
    }

    fn emitNode(c: *Compiler, node: ast.NodeIndex) Error!void {
        const n = c.tree.nodes[node];

        // Constant folding.
        if (try c.tryFold(node)) |v| {
            const idx = try c.addConst(v);
            try c.emit(.{ .op = .push_const, .a = idx });
            c.pushDepth();
            return;
        }

        switch (n.kind) {
            .int, .uint, .double, .string, .bytes, .bool_, .null_ => unreachable,

            .ident => {
                // Comprehension variables shadow outer names.
                if (!n.flags.abs) {
                    var i = c.scope.items.len;
                    while (i > 0) {
                        i -= 1;
                        if (std.mem.eql(u8, c.scope.items[i].name, n.payload.str)) {
                            try c.emit(.{ .op = .push_local, .a = c.scope.items[i].slot });
                            c.pushDepth();
                            return;
                        }
                    }
                }
                const idx = try c.addName(n.payload.str, n.flags.abs);
                try c.emit(.{ .op = .push_var, .a = idx });
                c.pushDepth();
            },

            .select => {
                const operand = c.tree.children(node)[0];
                try c.emitNode(operand);
                const field_idx = try c.addConst(.{ .string_t = n.payload.str });
                const op: Op = if (n.flags.test_only) .select_test else .select;
                // Attach qualified-name fallback directly to `.select` so
                // successful field reads pay zero extra instruction cost.
                var chain_idx: u16 = no_chain;
                if (!n.flags.test_only) {
                    if (c.chainOf(node)) |chain| {
                        chain_idx = @intCast(try c.addChain(chain.name, chain.abs));
                    }
                }
                try c.emit(.{ .op = op, .a = field_idx, .b = chain_idx });
            },

            .call => {
                const kids = c.tree.children(node);
                const fid = stdlib.fnIdFromName(n.payload.str);
                if (fid == .in and kids.len == 2) {
                    if (c.constStringOf(kids[0])) |key| {
                        const key_idx = try c.addConst(.{ .string_t = key });
                        try c.emitNode(kids[1]);
                        try c.emit(.{ .op = .in_const_str, .a = key_idx });
                        return;
                    }
                    if (try c.tryFold(kids[1])) |rhs_val| {
                        if (rhs_val == .list_t) {
                            const set_idx = try c.addConstSet(rhs_val.list_t);
                            try c.emitNode(kids[0]);
                            try c.emit(.{ .op = .in_const_set, .a = set_idx });
                            return;
                        }
                    }
                }
                if (fid == .index and kids.len == 2) {
                    if (c.constStringOf(kids[1])) |key| {
                        const key_idx = try c.addConst(.{ .string_t = key });
                        try c.emitNode(kids[0]);
                        try c.emit(.{ .op = .index_const_str, .a = key_idx });
                        return;
                    }
                    if (try c.tryFold(kids[1])) |idx_val| {
                        if (idx_val == .int_t and idx_val.int_t >= 0 and idx_val.int_t <= std.math.maxInt(u32)) {
                            try c.emitNode(kids[0]);
                            try c.emit(.{ .op = .index_const_int, .a = @intCast(idx_val.int_t) });
                            return;
                        }
                    }
                }
                if ((fid == .starts_with or fid == .ends_with or fid == .contains) and kids.len == 2) {
                    if (c.constStringOf(kids[1])) |needle| {
                        const cidx = try c.addConst(.{ .string_t = needle });
                        try c.emitNode(kids[0]);
                        const sop: Op = switch (fid) {
                            .starts_with => .starts_with_const,
                            .ends_with => .ends_with_const,
                            .contains => .contains_const,
                            else => unreachable,
                        };
                        try c.emit(.{ .op = sop, .a = cidx });
                        return;
                    }
                }
                if (c.options.ext.math and kids.len == 2 and (fid == .math_bit_and or fid == .math_bit_or or fid == .math_bit_xor)) {
                    if (try c.tryFold(kids[1])) |rhs_val| {
                        const cidx = try c.addConst(rhs_val);
                        try c.emitNode(kids[0]);
                        try c.emit(.{ .op = .bit_const_op, .a = cidx, .c = @backingInt(fid) });
                        return;
                    }
                    try c.emitNode(kids[0]);
                    try c.emitNode(kids[1]);
                    c.popDepth(1);
                    try c.emit(.{ .op = .bit_op, .c = @backingInt(fid) });
                    return;
                }
                // Fuse `size(xs.filter(x, P))` and `size(xs.map(x, T).filter(y, P))`
                // into zero-allocation counting comprehensions.
                if (fid == .size and kids.len == 1) {
                    const arg = c.tree.nodes[kids[0]];
                    if (arg.kind == .macro and arg.payload.macro == .filter) {
                        try c.emitCountMacro(kids[0]);
                        return;
                    }
                }
                // Unbox `math.@max([a, b, ...])` / `math.@min([a, b, ...])`
                // emitted by `math.greatest`/`math.least` to avoid allocating
                // a throwaway list per evaluation.
                if ((fid == .math_max or fid == .math_min) and kids.len == 1) {
                    const arg_node = c.tree.nodes[kids[0]];
                    if (arg_node.kind == .list) {
                        const elems = c.tree.children(kids[0]);
                        if (elems.len >= 2) {
                            for (elems) |e| try c.emitNode(e);
                            c.popDepth(elems.len);
                            if (elems.len > c.max_arity) c.max_arity = elems.len;
                            try c.emit(.{ .op = .call, .a = @backingInt(fid), .b = @intCast(elems.len) });
                            c.pushDepth();
                            return;
                        }
                    }
                }
                if (fid == .ext_format and c.options.ext.strings and kids.len == 2) {
                    if (c.constStringOf(kids[0])) |fmt_str| {
                        if (try ext.compileFormat(c.alloc, fmt_str)) |cf| {
                            const fmt_idx: u32 = @intCast(c.formats.items.len);
                            try c.formats.append(c.alloc, cf);
                            const arg_node = c.tree.nodes[kids[1]];
                            if (arg_node.kind == .list) {
                                const elems = c.tree.children(kids[1]);
                                if (elems.len <= std.math.maxInt(u16)) {
                                    for (elems) |e| try c.emitNode(e);
                                    c.popDepth(elems.len);
                                    if (elems.len > c.max_arity) c.max_arity = elems.len;
                                    try c.emit(.{ .op = .format_const_args, .a = fmt_idx, .b = @intCast(elems.len) });
                                    c.pushDepth();
                                    return;
                                }
                            }
                            try c.emitNode(kids[1]);
                            try c.emit(.{ .op = .format_const_list, .a = fmt_idx });
                            return;
                        }
                    }
                }
                if (fid == .matches and kids.len == 2) {
                    if (c.constStringOf(kids[1])) |pattern| {
                        if (try c.addRegex(pattern)) |re_idx| {
                            try c.emitNode(kids[0]);
                            try c.emit(.{ .op = .matches_const, .a = re_idx });
                            c.popDepth(1);
                            c.pushDepth();
                            return;
                        }
                        // Invalid pattern: fall through to the runtime path.
                    }
                }
                if (kids.len == 2 and (fid == .eq or fid == .ne or fid == .lt or fid == .le or fid == .gt or fid == .ge)) {
                    if (c.localSlotOf(kids[0])) |lhs_slot| {
                        if (c.localSlotOf(kids[1])) |rhs_slot| {
                            try c.emit(.{ .op = .cmp_local_local, .a = rhs_slot, .b = @intCast(lhs_slot), .c = @backingInt(fid) });
                            c.pushDepth();
                            return;
                        }
                        if (try c.tryFold(kids[1])) |rhs_val| {
                            const cidx = try c.addConst(rhs_val);
                            try c.emit(.{ .op = .cmp_local_const, .a = cidx, .b = @intCast(lhs_slot), .c = @backingInt(fid) });
                            c.pushDepth();
                            return;
                        }
                    }
                    if (try c.varIdxOf(kids[0])) |lhs_var| {
                        if (lhs_var <= std.math.maxInt(u16)) {
                            if (try c.varIdxOf(kids[1])) |rhs_var| {
                                try c.emit(.{ .op = .cmp_var_var, .a = rhs_var, .b = @intCast(lhs_var), .c = @backingInt(fid) });
                                c.pushDepth();
                                return;
                            }
                            if (try c.tryFold(kids[1])) |rhs_val| {
                                const cidx = try c.addConst(rhs_val);
                                try c.emit(.{ .op = .cmp_var_const, .a = cidx, .b = @intCast(lhs_var), .c = @backingInt(fid) });
                                c.pushDepth();
                                return;
                            }
                        }
                    }
                    if (try c.tryFold(kids[1])) |rhs_val| {
                        const cidx = try c.addConst(rhs_val);
                        try c.emitNode(kids[0]);
                        try c.emit(.{ .op = .cmp_const, .a = cidx, .c = @backingInt(fid) });
                        return;
                    }
                }
                if (kids.len == 2 and (fid == .add or fid == .sub or fid == .mul or fid == .div or fid == .rem)) {
                    if (try c.tryFold(kids[1])) |rhs_val| {
                        const cidx = try c.addConst(rhs_val);
                        if (c.localSlotOf(kids[0])) |lhs_slot| {
                            try c.emit(.{ .op = .arith_local_const, .a = cidx, .b = @intCast(lhs_slot), .c = @backingInt(fid) });
                            c.pushDepth();
                            return;
                        }
                        try c.emitNode(kids[0]);
                        try c.emit(.{ .op = .arith_const, .a = cidx, .c = @backingInt(fid) });
                        return;
                    }
                }
                for (kids) |k| try c.emitNode(k);
                c.popDepth(kids.len);
                if (kids.len > c.max_arity) c.max_arity = kids.len;
                if (fid == .unknown) {
                    // Host-provided function: dispatch through the host
                    // table (interned at compile time; no name lookup at
                    // eval time). Not constant-folded: host functions are
                    // not assumed pure.
                    if (c.hostIndexOf(n.payload.str)) |hi| {
                        try c.emit(.{ .op = .call_host, .a = hi, .b = @intCast(kids.len) });
                        c.pushDepth();
                        return;
                    }
                    // Unknown function: runtime error carrying the name.
                    const msg = std.fmt.allocPrint(c.alloc, "unbound function: '{s}' is not defined", .{n.payload.str}) catch return error.OutOfMemory;
                    const msg_idx = try c.addConst(.{ .string_t = msg });
                    try c.emit(.{ .op = .fail, .a = msg_idx, .b = @intCast(kids.len) });
                    c.pushDepth();
                    return;
                }
                const specialized: ?Op = if (kids.len == 2) switch (fid) {
                    .add => .add_op,
                    .sub => .sub_op,
                    .mul => .mul_op,
                    .div => .div_op,
                    .rem => .rem_op,
                    .eq => .eq_op,
                    .ne => .ne_op,
                    .lt => .lt_op,
                    .le => .le_op,
                    .gt => .gt_op,
                    .ge => .ge_op,
                    .index => .index_op,
                    else => null,
                } else if (kids.len == 1 and fid == .size) .size_op else null;
                if (specialized) |sop| {
                    try c.emit(.{ .op = sop });
                } else {
                    try c.emit(.{ .op = .call, .a = @backingInt(fid), .b = @intCast(kids.len) });
                }
                c.pushDepth();
            },

            .list => {
                const kids = c.tree.children(node);
                for (kids) |k| try c.emitNode(k);
                c.popDepth(kids.len);
                try c.emit(.{ .op = .make_list, .a = @intCast(kids.len) });
                c.pushDepth();
            },

            .map => {
                const kids = c.tree.children(node);
                for (kids) |k| try c.emitNode(k);
                c.popDepth(kids.len);
                try c.emit(.{ .op = .make_map, .a = @intCast(kids.len / 2) });
                c.pushDepth();
            },

            .struct_ => {
                const msg = std.fmt.allocPrint(c.alloc, "unsupported: message literal '{s}' (protobuf messages are not implemented)", .{n.payload.str}) catch return error.OutOfMemory;
                const msg_idx = try c.addConst(.{ .string_t = msg });
                try c.emit(.{ .op = .fail, .a = msg_idx, .b = 0 });
                c.pushDepth();
            },

            .not, .neg => {
                try c.emitNode(c.tree.children(node)[0]);
                try c.emit(.{ .op = if (n.kind == .not) .not else .neg });
            },

            .and_, .or_ => {
                const kids = c.tree.children(node);
                const is_or = n.kind == .or_;
                try c.emitNode(kids[0]);
                const check_pc = c.here();
                try c.emit(.{ .op = if (is_or) .or_check else .and_check, .a = 0 });
                try c.emitNode(kids[1]);
                c.popDepth(1); // rhs consumed by merge
                try c.emit(.{ .op = if (is_or) .or_merge else .and_merge });
                const end = c.here();
                c.insts.items[check_pc].a = end;
            },

            .ternary => {
                const kids = c.tree.children(node);
                try c.emitNode(kids[0]);
                c.popDepth(1);
                const cj = c.here();
                try c.emit(.{ .op = .cond_jump, .a = 0, .b = 0 });
                try c.emitNode(kids[1]);
                c.popDepth(1);
                const j = c.here();
                try c.emit(.{ .op = .jump, .a = 0 });
                const else_pc = c.here();
                try c.emitNode(kids[2]);
                c.popDepth(1);
                const end = c.here();
                c.insts.items[cj].a = else_pc;
                c.insts.items[cj].b = @intCast(end - else_pc);
                c.insts.items[j].a = end;
                c.pushDepth();
            },

            .macro => try c.emitMacro(node),
        }
    }

    fn constStringOf(c: *Compiler, node: ast.NodeIndex) ?[]const u8 {
        const n = c.tree.nodes[node];
        if (n.kind == .string) return n.payload.str;
        return null;
    }

    fn localSlotOf(c: *Compiler, node: ast.NodeIndex) ?u32 {
        const n = c.tree.nodes[node];
        if (n.kind != .ident or n.flags.abs) return null;
        var i = c.scope.items.len;
        while (i > 0) {
            i -= 1;
            if (std.mem.eql(u8, c.scope.items[i].name, n.payload.str)) {
                return c.scope.items[i].slot;
            }
        }
        return null;
    }

    fn varIdxOf(c: *Compiler, node: ast.NodeIndex) Error!?u32 {
        const n = c.tree.nodes[node];
        if (n.kind != .ident) return null;
        if (!n.flags.abs) {
            var i = c.scope.items.len;
            while (i > 0) {
                i -= 1;
                if (std.mem.eql(u8, c.scope.items[i].name, n.payload.str)) return null;
            }
        }
        return try c.addName(n.payload.str, n.flags.abs);
    }

    const Chain = struct { name: []const u8, abs: bool };

    /// The dotted name of a pure select chain rooted at an ident, if this
    /// node is (the tail of) one.
    fn chainOf(c: *Compiler, node: ast.NodeIndex) ?Chain {
        var parts: std.ArrayList([]const u8) = .empty;
        defer parts.deinit(c.alloc);
        var abs = false;
        var cur = node;
        while (true) {
            const n = c.tree.nodes[cur];
            switch (n.kind) {
                .ident => {
                    abs = n.flags.abs;
                    parts.append(c.alloc, n.payload.str) catch return null;
                    break;
                },
                .select => {
                    if (n.flags.test_only) return null;
                    parts.append(c.alloc, n.payload.str) catch return null;
                    cur = c.tree.children(cur)[0];
                },
                else => return null,
            }
        }
        std.mem.reverse([]const u8, parts.items);
        var out: std.ArrayList(u8) = .empty;
        defer out.deinit(c.alloc);
        for (parts.items, 0..) |p, i| {
            if (i > 0) out.append(c.alloc, '.') catch return null;
            out.appendSlice(c.alloc, p) catch return null;
        }
        return .{ .name = out.toOwnedSlice(c.alloc) catch return null, .abs = abs };
    }

    fn emitMacro(c: *Compiler, node: ast.NodeIndex) Error!void {
        const n = c.tree.nodes[node];
        const kids = c.tree.children(node);
        const var_name = c.tree.nodes[kids[0]].payload.str;

        // Fuse `xs.filter(x, P).map(y, T)` into single-subrun `macro_map3`.
        if (n.payload.macro == .map) {
            const range_node = c.tree.nodes[kids[1]];
            if (range_node.kind == .macro and range_node.payload.macro == .filter) {
                const fkids = c.tree.children(kids[1]);
                const fvar = c.tree.nodes[fkids[0]].payload.str;
                try c.emitFilterMapMacro(fkids[1], fvar, fkids[2], var_name, kids[2]);
                return;
            }
        }

        // Fuse `xs.map(x, T).filter(y, P)` into single-subrun `macro_map_filter`.
        if (n.payload.macro == .filter) {
            const range_node = c.tree.nodes[kids[1]];
            if (range_node.kind == .macro and range_node.payload.macro == .map) {
                try c.emitMapFilterMacro(kids[1], var_name, kids[2], .macro_map_filter);
                return;
            }
        }

        // Three-arg `xs.map(x, P, T)` also uses the single-subrun fused form.
        if (n.payload.macro == .map_filter) {
            try c.emitFilterMapMacro(kids[1], var_name, kids[2], var_name, kids[3]);
            return;
        }

        // Range expression.
        try c.emitNode(kids[1]);
        c.popDepth(1);

        // Allocate a local slot for the comprehension variable.
        const slot: u32 = @intCast(c.n_locals);
        c.n_locals += 1;

        const kind: MacroLoopKind = switch (n.payload.macro) {
            .all => .all,
            .exists => .exists,
            .exists_one => .exists_one,
            .filter => .filter,
            .map => .map,
            .map_filter => unreachable,
        };

        // Keep single-instruction `cmp_local_*` predicates on the hoisted native
        // fast loop (`macro_all` / `macro_exists`); lower multi-instruction
        // comprehensions to in-stream `macro_enter` / `macro_step` loops.
        const use_native_cmp = (kind == .all or kind == .exists) and c.isSingleLocalCmp(kids[2], var_name);
        if (use_native_cmp or c.macro_depth >= 16) {
            const skip = c.here();
            try c.emit(.{ .op = .jump, .a = 0 });
            try c.scope.append(c.alloc, .{ .name = var_name, .slot = slot });
            const pred_start = c.here();
            try c.emitNode(kids[2]);
            c.popDepth(1);
            try c.emit(.{ .op = .ret });
            const pred_end = c.here();
            _ = c.scope.pop();
            const after = c.here();
            c.insts.items[skip].a = after;
            try c.macros.append(c.alloc, .{
                .var_slot = slot,
                .pred_start = pred_start,
                .pred_end = pred_end,
            });
            const op: Op = switch (kind) {
                .all => .macro_all,
                .exists => .macro_exists,
                .exists_one => .macro_exists_one,
                .filter => .macro_filter,
                .map => .macro_map,
                else => unreachable,
            };
            try c.emit(.{ .op = op, .a = @intCast(c.macros.items.len - 1) });
            c.pushDepth();
            return;
        }

        const macro_idx: u32 = @intCast(c.macros.items.len);
        try c.macros.append(c.alloc, .{ .var_slot = slot, .pred_start = 0, .pred_end = 0 });
        try c.emit(.{ .op = .macro_enter, .a = macro_idx, .c = @backingInt(kind) });

        c.macro_depth += 1;
        try c.scope.append(c.alloc, .{ .name = var_name, .slot = slot });
        const body_start = c.here();
        try c.emitNode(kids[2]);
        c.popDepth(1);
        _ = c.scope.pop();
        c.macro_depth -= 1;

        try c.emit(.{ .op = .macro_step, .a = body_start, .c = @backingInt(kind) });
        const after = c.here();
        c.macros.items[macro_idx].pred_start = body_start;
        c.macros.items[macro_idx].pred_end = after;
        c.pushDepth();
    }

    fn isSingleLocalCmp(c: *Compiler, node: ast.NodeIndex, var_name: []const u8) bool {
        const n = c.tree.nodes[node];
        if (n.kind != .call) return false;
        const kids = c.tree.children(node);
        if (kids.len != 2) return false;
        const fid = stdlib.fnIdFromName(n.payload.str);
        if (fid != .eq and fid != .ne and fid != .lt and fid != .le and fid != .gt and fid != .ge) return false;
        const lhs = c.tree.nodes[kids[0]];
        if (lhs.kind != .ident or lhs.flags.abs or !std.mem.eql(u8, lhs.payload.str, var_name)) return false;
        if (c.localSlotOf(kids[1]) != null) return true;
        if ((c.tryFold(kids[1]) catch null) != null) return true;
        return false;
    }

    fn emitFilterMapMacro(
        c: *Compiler,
        range_node: ast.NodeIndex,
        pred_var: []const u8,
        pred_node: ast.NodeIndex,
        trans_var: []const u8,
        trans_node: ast.NodeIndex,
    ) Error!void {
        try c.emitNode(range_node);
        c.popDepth(1);
        const slot: u32 = @intCast(c.n_locals);
        c.n_locals += 1;

        if (c.macro_depth >= 16) {
            const skip = c.here();
            try c.emit(.{ .op = .jump, .a = 0 });
            const sub_start = c.here();
            try c.scope.append(c.alloc, .{ .name = pred_var, .slot = slot });
            try c.emitNode(pred_node);
            c.popDepth(1);
            _ = c.scope.pop();
            const fc_pc = c.here();
            try c.emit(.{ .op = .filter_check, .a = 0 });
            try c.scope.append(c.alloc, .{ .name = trans_var, .slot = slot });
            try c.emitNode(trans_node);
            c.popDepth(1);
            _ = c.scope.pop();
            const ret_pc = c.here();
            try c.emit(.{ .op = .ret });
            const sub_end = c.here();
            c.insts.items[fc_pc].a = ret_pc;
            c.insts.items[skip].a = sub_end;
            try c.macros.append(c.alloc, .{ .var_slot = slot, .pred_start = sub_start, .pred_end = sub_end });
            try c.emit(.{ .op = .macro_map3, .a = @intCast(c.macros.items.len - 1) });
            c.pushDepth();
            return;
        }

        const macro_idx: u32 = @intCast(c.macros.items.len);
        try c.macros.append(c.alloc, .{ .var_slot = slot, .pred_start = 0, .pred_end = 0 });
        try c.emit(.{ .op = .macro_enter, .a = macro_idx, .c = @backingInt(MacroLoopKind.map3) });

        c.macro_depth += 1;
        const body_start = c.here();
        try c.scope.append(c.alloc, .{ .name = pred_var, .slot = slot });
        try c.emitNode(pred_node);
        c.popDepth(1);
        _ = c.scope.pop();

        const fc_pc = c.here();
        try c.emit(.{ .op = .filter_check, .a = 0 });

        try c.scope.append(c.alloc, .{ .name = trans_var, .slot = slot });
        try c.emitNode(trans_node);
        c.popDepth(1);
        _ = c.scope.pop();
        c.macro_depth -= 1;

        const step_pc = c.here();
        try c.emit(.{ .op = .macro_step, .a = body_start, .c = @backingInt(MacroLoopKind.map3) });
        const after = c.here();
        c.insts.items[fc_pc].a = step_pc;
        c.macros.items[macro_idx].pred_start = body_start;
        c.macros.items[macro_idx].pred_end = after;
        c.pushDepth();
    }

    fn emitCountMacro(c: *Compiler, filter_node: ast.NodeIndex) Error!void {
        const fkids = c.tree.children(filter_node);
        const fvar = c.tree.nodes[fkids[0]].payload.str;
        const range_node = c.tree.nodes[fkids[1]];
        if (range_node.kind == .macro and range_node.payload.macro == .map) {
            try c.emitMapFilterMacro(fkids[1], fvar, fkids[2], .macro_count);
            return;
        }
        try c.emitNode(fkids[1]);
        c.popDepth(1);
        const slot: u32 = @intCast(c.n_locals);
        c.n_locals += 1;

        if (c.macro_depth >= 16) {
            const skip = c.here();
            try c.emit(.{ .op = .jump, .a = 0 });
            try c.scope.append(c.alloc, .{ .name = fvar, .slot = slot });
            const pred_start = c.here();
            try c.emitNode(fkids[2]);
            c.popDepth(1);
            try c.emit(.{ .op = .ret });
            const pred_end = c.here();
            _ = c.scope.pop();
            const after = c.here();
            c.insts.items[skip].a = after;
            try c.macros.append(c.alloc, .{ .var_slot = slot, .pred_start = pred_start, .pred_end = pred_end });
            try c.emit(.{ .op = .macro_count, .a = @intCast(c.macros.items.len - 1) });
            c.pushDepth();
            return;
        }

        const macro_idx: u32 = @intCast(c.macros.items.len);
        try c.macros.append(c.alloc, .{ .var_slot = slot, .pred_start = 0, .pred_end = 0 });
        try c.emit(.{ .op = .macro_enter, .a = macro_idx, .c = @backingInt(MacroLoopKind.count) });

        c.macro_depth += 1;
        try c.scope.append(c.alloc, .{ .name = fvar, .slot = slot });
        const body_start = c.here();
        try c.emitNode(fkids[2]);
        c.popDepth(1);
        _ = c.scope.pop();
        c.macro_depth -= 1;

        try c.emit(.{ .op = .macro_step, .a = body_start, .c = @backingInt(MacroLoopKind.count) });
        const after = c.here();
        c.macros.items[macro_idx].pred_start = body_start;
        c.macros.items[macro_idx].pred_end = after;
        c.pushDepth();
    }

    fn emitMapFilterMacro(
        c: *Compiler,
        map_node: ast.NodeIndex,
        filter_var: []const u8,
        filter_pred: ast.NodeIndex,
        op: Op,
    ) Error!void {
        const mkids = c.tree.children(map_node);
        const mvar = c.tree.nodes[mkids[0]].payload.str;
        try c.emitNode(mkids[1]);
        c.popDepth(1);
        const slot1: u32 = @intCast(c.n_locals);
        const slot2: u32 = slot1 + 1;
        c.n_locals += 2;
        const kind: MacroLoopKind = if (op == .macro_count) .count else .map_filter;

        if (c.macro_depth >= 16) {
            const skip = c.here();
            try c.emit(.{ .op = .jump, .a = 0 });
            const sub_start = c.here();
            try c.scope.append(c.alloc, .{ .name = mvar, .slot = slot1 });
            try c.emitNode(mkids[2]);
            c.popDepth(1);
            _ = c.scope.pop();
            const set_pc = c.here();
            try c.emit(.{ .op = .set_local, .a = 0, .b = @intCast(slot2) });
            try c.scope.append(c.alloc, .{ .name = filter_var, .slot = slot2 });
            try c.emitNode(filter_pred);
            c.popDepth(1);
            _ = c.scope.pop();
            const ret_pc = c.here();
            try c.emit(.{ .op = .ret });
            const sub_end = c.here();
            c.insts.items[set_pc].a = ret_pc;
            c.insts.items[skip].a = sub_end;
            try c.macros.append(c.alloc, .{ .var_slot = slot1, .var_slot2 = slot2, .pred_start = sub_start, .pred_end = sub_end });
            try c.emit(.{ .op = op, .a = @intCast(c.macros.items.len - 1) });
            c.pushDepth();
            return;
        }

        const macro_idx: u32 = @intCast(c.macros.items.len);
        try c.macros.append(c.alloc, .{ .var_slot = slot1, .var_slot2 = slot2, .pred_start = 0, .pred_end = 0 });
        try c.emit(.{ .op = .macro_enter, .a = macro_idx, .c = @backingInt(kind) });

        c.macro_depth += 1;
        const body_start = c.here();
        try c.scope.append(c.alloc, .{ .name = mvar, .slot = slot1 });
        try c.emitNode(mkids[2]);
        c.popDepth(1);
        _ = c.scope.pop();

        const set_pc = c.here();
        try c.emit(.{ .op = .set_local, .a = 0, .b = @intCast(slot2) });

        try c.scope.append(c.alloc, .{ .name = filter_var, .slot = slot2 });
        try c.emitNode(filter_pred);
        c.popDepth(1);
        _ = c.scope.pop();
        c.macro_depth -= 1;

        const step_pc = c.here();
        try c.emit(.{ .op = .macro_step, .a = body_start, .c = @backingInt(kind) });
        const after = c.here();
        c.insts.items[set_pc].a = step_pc;
        c.macros.items[macro_idx].pred_start = body_start;
        c.macros.items[macro_idx].pred_end = after;
        c.pushDepth();
    }

    fn finish(c: *Compiler) Error!*Program {
        const alloc = c.alloc;
        const prog = alloc.create(Program) catch return error.OutOfMemory;
        errdefer alloc.destroy(prog);

        // Sizes must be captured before the lists are drained by
        // toOwnedSlice.
        const n_names = c.names.items.len;
        const n_chains = c.chains.items.len;

        // Specialize single-use variables outside loops to `push_var_once`.
        for (c.insts.items) |*inst| {
            if (inst.op == .push_var and c.name_uses.items[inst.a] == 1) {
                inst.op = .push_var_once;
            }
        }
        c.name_uses.deinit(alloc);

        prog.backing = alloc;
        prog.ext = c.options.ext;
        prog.host = c.options.host;
        prog.insts = c.insts.toOwnedSlice(alloc) catch return error.OutOfMemory;
        prog.consts = c.consts.toOwnedSlice(alloc) catch return error.OutOfMemory;
        prog.const_result = if (prog.insts.len == 2 and prog.insts[0].op == .push_const and prog.insts[1].op == .ret)
            prog.consts[prog.insts[0].a]
        else
            null;
        prog.const_hashes = alloc.alloc(u64, prog.consts.len) catch return error.OutOfMemory;
        for (prog.consts, 0..) |v, i| {
            prog.const_hashes[i] = if (v == .string_t) Map.hashString(v.string_t) else 0;
        }
        prog.names = c.names.toOwnedSlice(alloc) catch return error.OutOfMemory;
        prog.name_abs = c.name_abs.toOwnedSlice(alloc) catch return error.OutOfMemory;
        prog.chains = c.chains.toOwnedSlice(alloc) catch return error.OutOfMemory;
        prog.chain_abs = c.chain_abs.toOwnedSlice(alloc) catch return error.OutOfMemory;
        prog.macros = c.macros.toOwnedSlice(alloc) catch return error.OutOfMemory;
        prog.regexes = c.regexes.toOwnedSlice(alloc) catch return error.OutOfMemory;
        prog.formats = c.formats.toOwnedSlice(alloc) catch return error.OutOfMemory;
        prog.const_sets = c.const_sets.toOwnedSlice(alloc) catch return error.OutOfMemory;
        prog.n_locals = c.n_locals;
        prog.max_arity = @max(c.max_arity, 2);

        // Run state.
        const stack_cap = @max(c.max_stack, 1) + 16;
        prog.stack = alloc.alloc(Value, stack_cap) catch return error.OutOfMemory;
        prog.stack_errs = alloc.alloc(StackErrSlot, stack_cap) catch return error.OutOfMemory;
        if (stack_cap > 63) @memset(prog.stack_errs[63..], .{});
        prog.locals = alloc.alloc(Value, @max(c.n_locals, 1)) catch return error.OutOfMemory;
        prog.loop_frames = if (prog.macros.len > 0)
            (alloc.alloc(LoopFrame, 16) catch return error.OutOfMemory)
        else
            &.{};
        prog.args_buf = alloc.alloc(Value, prog.max_arity) catch return error.OutOfMemory;
        prog.resolved_vars = alloc.alloc(StackVal, @max(n_names, 1)) catch return error.OutOfMemory;
        prog.last_var_idx = alloc.alloc(u32, @max(n_names, 1)) catch return error.OutOfMemory;
        @memset(prog.last_var_idx, 0);
        prog.last_chain_var_idx = alloc.alloc(u32, @max(n_chains, 1)) catch return error.OutOfMemory;
        @memset(prog.last_chain_var_idx, 0);
        prog.var_resolved_extra = if (n_names > 64)
            (alloc.alloc(bool, n_names - 64) catch return error.OutOfMemory)
        else
            &.{};
        prog.chains_empty_ready = false;
        prog.run_candidates = alloc.alloc([]const []const u8, @max(n_chains, 1)) catch return error.OutOfMemory;
        for (prog.run_candidates) |*list| list.* = &.{};
        prog.run_vars = &.{};
        return prog;
    }
};

test {
    _ = tests;
}

const tests = struct {
    const testing = std.testing;
    const parser = @import("parser.zig");

    /// Parse, compile, run, and format; returns the display form (copied
    /// `twice` binding on int. test memory) or null on any error. The arena is released before
    /// returning.
    fn evalOpts(src: []const u8, vars: []const Binding, opts: CompileOptions) !?[]const u8 {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const r = try parser.parseSrc(arena.allocator(), src, .{});
        const tree = switch (r) {
            .ok => |t| t,
            .err => {
                std.debug.print("parse error (expr: {s})\n", .{src});
                return null;
            },
        };
        const prog = try Compiler.compile(arena.allocator(), tree, opts);
        const result = try prog.run(arena.allocator(), vars, "", .{});
        const v = switch (result) {
            .value => |v| v,
            .err => |e| {
                std.debug.print("vm error: {s} (expr: {s})\n", .{ e, src });
                return null;
            },
        };
        var aw = std.Io.Writer.Allocating.init(arena.allocator());
        try v.format(&aw.writer);
        return try testing.allocator.dupe(u8, aw.written());
    }

    fn evalToDisplay(src: []const u8, vars: []const Binding) !?[]const u8 {
        return evalOpts(src, vars, .{});
    }

    fn check(expr: []const u8, want: []const u8, vars: []const Binding) !void {
        const got = (try evalToDisplay(expr, vars)) orelse return error.TestUnexpectedResult;
        defer testing.allocator.free(got);
        try testing.expectEqualStrings(want, got);
    }

    fn checkHost(expr: []const u8, want: []const u8, vars: []const Binding, host: []const HostFn) !void {
        const got = (try evalOpts(expr, vars, .{ .host = host })) orelse return error.TestUnexpectedResult;
        defer testing.allocator.free(got);
        try testing.expectEqualStrings(want, got);
    }

    /// cel-go's canonical custom-function example, on a non-stdlib name: a
    /// `twice` binding on int.
    fn hostTwice(ctx: *stdlib.Ctx, args: []const Value) stdlib.Error!Value {
        if (args.len != 1 or args[0] != .int_t) return ctx.noOverloadNamed("twice", args);
        return .{ .int_t = args[0].int_t * 2 };
    }

    /// A host function that signals an evaluation error.
    fn hostFail(ctx: *stdlib.Ctx, args: []const Value) stdlib.Error!Value {
        _ = args;
        return ctx.fail("host boom", .{});
    }

    /// A host function constructing a value in the run arena.
    fn hostMakePair(ctx: *stdlib.Ctx, args: []const Value) stdlib.Error!Value {
        if (args.len != 2) return ctx.noOverloadNamed("makePair", args);
        const items = try ctx.alloc.alloc(Value, 2);
        items[0] = args[0];
        items[1] = args[1];
        return .{ .list_t = items };
    }

    test "vm basics" {
        try check("1 + 2 * 3 == 7", "true", &.{});
        try check("'a' + 'b' == 'ab'", "true", &.{});
        try check("1.0 == 1", "true", &.{});
        try check("size([1, 2, 3]) == 3", "true", &.{});
        try check("{1: 'a'}[1] == 'a'", "true", &.{});
        try check("true ? 1 : 2", "1", &.{});
        try check("false ? 1 : 2", "2", &.{});
        try check("!false && (true || false)", "true", &.{});
    }

    test "vm vars and selects" {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const entries = try arena.allocator().alloc(Map.Entry, 1);
        entries[0] = .{ .key = .{ .string_t = "user" }, .value = .{ .string_t = "alice" } };
        const m = try Map.init(arena.allocator(), entries);
        const vars = [_]Binding{
            .{ .name = "x", .value = .{ .int_t = 42 } },
            .{ .name = "payload", .value = .{ .map_t = m } },
        };
        try check("x * 2", "84", &vars);
        try check("payload.user == 'alice'", "true", &vars);
        try check("has(payload.user)", "true", &vars);
        try check("has(payload.nope)", "false", &vars);
        try check("payload['user'] == 'alice'", "true", &vars);
    }

    test "vm unbound and errors" {
        try check("(1 / 0 == 1) || true", "true", &.{});
        try check("(1 / 0 == 1) && false", "false", &.{});
        try check("'horses' && false", "false", &.{});
        // Expected eval errors.
        try testing.expect((try evalToDisplay("y", &.{})) == null);
        try testing.expect((try evalToDisplay("1 / 0", &.{})) == null);
    }

    test "vm macros" {
        const items = [_]Value{ .{ .int_t = 1 }, .{ .int_t = 2 }, .{ .int_t = 3 } };
        const vars = [_]Binding{.{ .name = "items", .value = .{ .list_t = &items } }};
        try check("items.all(x, x > 0)", "true", &vars);
        try check("items.all(x, x > 1)", "false", &vars);
        try check("items.exists(x, x == 2)", "true", &vars);
        try check("items.exists_one(x, x > 2)", "true", &vars);
        try check("items.filter(x, x % 2 == 1).size() == 2", "true", &vars);
        try check("items.map(x, x * x).size() == 3", "true", &vars);
        try check("[1, 2, 3, 4].map(x, x % 2 == 0, x * 2).size() == 2", "true", &vars);
        // Nested macros with shadowing.
        try check("items.all(x, [1, 2].exists(y, x + y > 0))", "true", &vars);
        // Comprehension var shadows binding.
        try check("[10].exists(x, x == 10)", "true", &vars);
    }

    test "vm qualified names" {
        try check("type(duration('1s')) == google.protobuf.Duration", "true", &.{});
        try check("google.protobuf.Timestamp == google.protobuf.Timestamp", "true", &.{});
        try check("type(1) == int", "true", &.{});
    }

    test "vm regex" {
        try check("'banana'.matches('ba(na)*')", "true", &.{});
        try check("'banana'.matches('^cherry$')", "false", &.{});
    }

    test "vm constant folding" {
        // Folded expressions produce a single push_const.
        try check("1 + 2 * 3", "7", &.{});
        try check("'foo' + 'bar'", "foobar", &.{});
        try check("[1, 2] + [3]", "[1, 2, 3]", &.{});
        try check("size([1, 2, 3])", "3", &.{});
        try check("{1: 2}[1]", "2", &.{});
    }

    test "vm host functions" {
        const host = [_]HostFn{
            .{ .name = "twice", .func = &hostTwice },
            .{ .name = "hostFail", .func = &hostFail },
            .{ .name = "makePair", .func = &hostMakePair },
        };
        const vars = [_]Binding{.{ .name = "x", .value = .{ .int_t = 5 } }};

        // Global and receiver-style calls (e.f() is sugar for f(e)).
        try checkHost("twice(21)", "42", &.{}, &host);
        try checkHost("x.twice()", "10", &vars, &host);
        // Usable everywhere a standard function is, including macros and
        // operator expressions.
        try checkHost("[1, 2, 3].map(x, twice(x))", "[2, 4, 6]", &.{}, &host);
        try checkHost("twice(x) == 10", "true", &vars, &host);
        // Host-constructed values live in the run arena like any other.
        try checkHost("size(makePair(1, 2))", "2", &.{}, &host);

        // Host errors are CEL error values: absorbed by && / || like
        // standard-function errors.
        try checkHost("hostFail() && false", "false", &.{}, &host);
        try checkHost("hostFail() || true", "true", &.{}, &host);
        try testing.expect((try evalOpts("hostFail()", &.{}, .{ .host = &host })) == null);

        // Wrong arity: no_matching_overload, shaped like the standard
        // dispatcher's error.
        {
            var arena = std.heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const r = try parser.parseSrc(a, "twice(1, 2)", .{});
            const prog = try Compiler.compile(a, r.ok, .{ .host = &host });
            const result = try prog.run(a, &.{}, "", .{});
            switch (result) {
                .err => |e| try testing.expect(std.mem.indexOf(u8, e, "no_matching_overload: found no matching overload for 'twice' applied to '(int, int)'") != null),
                .value => return error.TestUnexpectedResult,
            }
        }

        // Standard names take precedence and cannot be overridden.
        try checkHost("size([1, 2])", "2", &.{}, &.{.{ .name = "size", .func = &hostTwice }});
        // Unregistered names still fail as unbound functions.
        try testing.expect((try evalOpts("nosuch(1)", &.{}, .{ .host = &host })) == null);
        // Without registration, `twice` is unbound too.
        try testing.expect((try evalOpts("twice(21)", &.{}, .{})) == null);
    }

    test "vm specialized opcodes and fused local comparisons" {
        const items = [_]Value{ .{ .int_t = 1 }, .{ .int_t = 2 }, .{ .int_t = 3 } };
        const mixed = [_]Value{ .{ .int_t = 1 }, .{ .double_t = 2.0 }, .{ .uint_t = 3 } };
        const vars = [_]Binding{
            .{ .name = "items", .value = .{ .list_t = &items } },
            .{ .name = "mixed", .value = .{ .list_t = &mixed } },
            .{ .name = "x", .value = .{ .int_t = 10 } },
            .{ .name = "y", .value = .{ .int_t = 3 } },
            .{ .name = "s", .value = .{ .string_t = "héllo" } },
        };
        try check("(x + y * 2 - 4) / 3 == 4", "true", &vars);
        try check("x % y == 1", "true", &vars);
        try check("items[0] + items[2] == 4", "true", &vars);
        try check("size(items) == 3 && size(s) == 5 && size(b'abc') == 3", "true", &vars);
        // Fused cmp_local_const and cmp_local_local with heterogeneous elements.
        try check("mixed.all(v, v > 0)", "true", &vars);
        try check("mixed.exists(v, v == 2)", "true", &vars);
        try check("items.all(a, mixed.exists(b, a == b))", "true", &vars);
        // Error fallbacks through specialized opcodes.
        try testing.expect((try evalToDisplay("x / 0", &vars)) == null);
        try testing.expect((try evalToDisplay("x % 0", &vars)) == null);
        try testing.expect((try evalToDisplay("items[99]", &vars)) == null);
        try testing.expect((try evalToDisplay("items[-1]", &vars)) == null);
    }

    test "vm lazy var hints, container switching, and pre-hashed map lookups" {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();

        // Reordered bindings across runs on the same Program must invalidate
        // the cached index hint cleanly.
        const p1 = try parser.parseSrc(a, "x > 10 && y < 20 || missing_var == 1", .{});
        const prog1 = try Compiler.compile(a, p1.ok, .{});
        const vars_a = [_]Binding{
            .{ .name = "pad0", .value = .{ .int_t = 0 } },
            .{ .name = "x", .value = .{ .int_t = 15 } },
            .{ .name = "y", .value = .{ .int_t = 5 } },
        };
        const vars_b = [_]Binding{
            .{ .name = "y", .value = .{ .int_t = 5 } },
            .{ .name = "x", .value = .{ .int_t = 15 } },
        };
        const r1 = try prog1.run(a, &vars_a, "", .{});
        try testing.expect(r1 == .value and r1.value == .bool_t and r1.value.bool_t);
        const r2 = try prog1.run(a, &vars_b, "", .{});
        try testing.expect(r2 == .value and r2.value == .bool_t and r2.value.bool_t);

        // Large map (> linear_scan_max) select, has(), and constant string index.
        const entries = try a.alloc(Map.Entry, 12);
        for (entries, 0..) |*e, i| {
            const k = try std.fmt.allocPrint(a, "k{d}", .{i});
            e.* = .{ .key = .{ .string_t = k }, .value = .{ .int_t = @intCast(i) } };
        }
        const big = try Map.init(a, entries);
        const mvars = [_]Binding{.{ .name = "m", .value = .{ .map_t = big } }};
        try check("m.k10 == 10 && m['k11'] == 11 && has(m.k9) && !has(m.nope)", "true", &mvars);
        try testing.expect((try evalToDisplay("m['nope']", &mvars)) == null);
        // Pre-hashed in_const_str and compile-time ConstSet for `in [...]`.
        try check("'k10' in m && !('nope' in m)", "true", &mvars);
        const in_vars = [_]Binding{
            .{ .name = "x", .value = .{ .int_t = 42 } },
            .{ .name = "d", .value = .{ .double_t = 42.0 } },
            .{ .name = "role", .value = .{ .string_t = "r9" } },
        };
        try check("x in [1, 42, 99] && d in [1, 42, 99] && !(5 in [1, 42, 99])", "true", &in_vars);
        try check("role in ['r0','r1','r2','r3','r4','r5','r6','r7','r8','r9','r9','r10']", "true", &in_vars);
        try check("!(role in ['r0','r1','r2','r3','r4','r5','r6','r7','r8','r10'])", "true", &in_vars);
    }

    test "vm comprehension fusion and constant macro folding" {
        const items = [_]Value{ .{ .int_t = 1 }, .{ .int_t = 2 }, .{ .int_t = 3 }, .{ .int_t = 4 } };
        const vars = [_]Binding{
            .{ .name = "items", .value = .{ .list_t = &items } },
            .{ .name = "x", .value = .{ .int_t = 100 } },
        };
        // filter().map() fusion, including shadowing of outer `x`.
        try check("items.filter(x, x % 2 == 0).map(y, y + x)", "[102, 104]", &vars);
        try check("items.filter(x, x > 1).map(x, x * 10)", "[20, 30, 40]", &vars);
        // map().filter() fusion, including shadowing of outer `x`.
        try check("items.map(x, x * 2).filter(y, y > 4)", "[6, 8]", &vars);
        try check("items.map(v, v + 1).filter(y, y + x > 103)", "[4, 5]", &vars);
        // Counting fusion: size(filter()) and size(map().filter()).
        try check("items.filter(v, v > 1).size()", "3", &vars);
        try check("items.map(v, v * 2).filter(y, y >= 4).size()", "3", &vars);
        // Error propagation in fused comprehensions.
        try testing.expect((try evalToDisplay("items.filter(v, v > 0).map(v, 1 / (v - 2))", &vars)) == null);
        try testing.expect((try evalToDisplay("items.map(v, 1 / (v - 2)).filter(y, y > 0)", &vars)) == null);
        // Constant macro folding produces a single push_const + ret.
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const parsed = try parser.parseSrc(a, "[1, 2, 3, 4].filter(v, v % 2 == 0).map(v, v * v)", .{});
        const prog = try Compiler.compile(a, parsed.ok, .{});
        try testing.expectEqual(@as(usize, 2), prog.insts.len);
        const res = try prog.run(a, &.{}, "", .{});
        try testing.expect(res == .value and res.value == .list_t and res.value.list_t.len == 2);
    }

    test "vm run budget and cancellation" {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const parsed = try parser.parseSrc(a, "x + 1", .{});
        const tree = switch (parsed) {
            .ok => |t| t,
            .err => return error.TestUnexpectedResult,
        };
        const prog = try Compiler.compile(a, tree, .{});
        // push_var, arith_const, ret.
        try testing.expectEqual(@as(usize, 3), prog.insts.len);
        const vars = [_]Binding{.{ .name = "x", .value = .{ .int_t = 1 } }};

        // Unlimited (default): fine.
        const ok = try prog.run(a, &vars, "", .{});
        try testing.expect(ok == .value);

        // Budget exactly covering the program: fine.
        const exact = try prog.run(a, &vars, "", .{ .max_steps = 3 });
        try testing.expect(exact == .value);

        // One short: distinct error.
        try testing.expectError(error.BudgetExceeded, prog.run(a, &vars, "", .{ .max_steps = 2 }));

        // Cancellation flag polled in the exec loop.
        var cancel = Cancel{};
        cancel.request();
        try testing.expectError(error.Canceled, prog.run(a, &vars, "", .{ .cancel = &cancel }));
        cancel = Cancel{};
        const uncancelled = try prog.run(a, &vars, "", .{ .cancel = &cancel });
        try testing.expect(uncancelled == .value);

        // Budget spans comprehension sub-runs: a macro over 10 elements
        // needs one predicate execution per element.
        const items = try a.alloc(Value, 10);
        for (items, 0..) |*v, i| v.* = .{ .int_t = @intCast(i) };
        const ivars = [_]Binding{.{ .name = "items", .value = .{ .list_t = items } }};
        const parsed_m = try parser.parseSrc(a, "items.all(x, x >= 0)", .{});
        const prog_m = try Compiler.compile(a, switch (parsed_m) {
            .ok => |t| t,
            .err => return error.TestUnexpectedResult,
        }, .{});
        const all = try prog_m.run(a, &ivars, "", .{});
        try testing.expect(all == .value);
        // Budget charges each entered instruction range its full length:
        // 10 iterations of a 4-instruction predicate cannot fit in 10.
        try testing.expectError(error.BudgetExceeded, prog_m.run(a, &ivars, "", .{ .max_steps = 10 }));
    }

    test "vm runSlots schema-bound activation" {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();

        const parsed = try parser.parseSrc(a, "x < 100 && x > 10 || y == 42", .{});
        const prog = try Compiler.compile(a, parsed.ok, .{});
        const names = prog.varNames();
        try testing.expectEqual(@as(usize, 2), names.len);
        try testing.expectEqualStrings("x", names[0]);
        try testing.expectEqualStrings("y", names[1]);

        const slots1 = [_]Value{ .{ .int_t = 42 }, .{ .int_t = 17 } };
        const r1 = try prog.runSlots(a, &slots1, .{});
        try testing.expect(r1 == .value and r1.value == .bool_t and r1.value.bool_t);

        const slots2 = [_]Value{ .{ .int_t = 5 }, .{ .int_t = 17 } };
        const r2 = try prog.runSlots(a, &slots2, .{});
        try testing.expect(r2 == .value and r2.value == .bool_t and !r2.value.bool_t);

        const slots3 = [_]Value{ .{ .int_t = 5 }, .{ .int_t = 42 } };
        const r3 = try prog.runSlots(a, &slots3, .{});
        try testing.expect(r3 == .value and r3.value == .bool_t and r3.value.bool_t);

        // Constant-folded program still honors RunOptions budgets/cancel.
        const cp = try parser.parseSrc(a, "1 + 2 * 3", .{});
        const cprog = try Compiler.compile(a, cp.ok, .{});
        const cr = try cprog.runSlots(a, &.{}, .{});
        try testing.expect(cr == .value and cr.value == .int_t and cr.value.int_t == 7);
        try testing.expectError(error.BudgetExceeded, cprog.runSlots(a, &.{}, .{ .max_steps = 1 }));
    }
};
