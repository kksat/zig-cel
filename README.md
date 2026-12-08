# zig-cel

A [CEL (Common Expression Language)](https://github.com/cel-expr/cel-spec)
implementation in Zig: lexer, parser, macro expansion, a bytecode compiler,
and a stack-VM evaluator, validated against the official `cel-spec` simple
conformance suite.

CEL is a small, side-effect-free, terminating expression language for
untrusted code. This project implements the language (values, operators,
standard functions, macros) with a focus on **low evaluation latency and low
memory usage**:

- one-time parse + compile to a flat stream of 8-byte packed instructions
  executed by a labeled-switch threaded VM; evaluate many times;
- compile-time constant folding and precomputation (literal arithmetic,
  comparisons, logic, list/map/string construction, closed pure macros,
  constant `in` hash sets, precompiled `string.format` templates, and
  pooled regexes for constant patterns);
- specialized and fused opcodes for hot paths (arithmetic, comparisons,
  indexing, `size`, bitwise ops, constant string methods, pre-hashed map
  lookups, `in`), with a 24-byte `Value` operand stack and register
  `err_mask` error side-band;
- comprehension variables compiled to lexical slots, in-stream
  comprehension loops, fused chained comprehensions (`filter`+`map`,
  `map`+`filter`, `size(filter(...))`), and hoisted native comparison
  loops;
- program-owned operand stack / locals / argument buffers reused across
  runs, with lazy cached-index variable resolution (or positional
  `Program.runSlots` for fixed schemas): steady-state evaluation of
  expressions that construct no lists/maps/strings performs **zero heap
  allocations**;
- a linear-time regex engine (RE2 syntax subset) with pure-literal SIMD
  fast paths, a bounded lazy DFA with SIMD prefix prefiltering, and a
  Pike-VM fallback;
- heterogeneous runtime semantics per the spec (cross-type numeric
  equality/ordering via int→double cast, commutative `&&`/`||` error
  absorption, `?:` short-circuiting, container-based name resolution).

## Performance

Benchmarks (`zig build -Doptimize=ReleaseFast bench`, batched monotonic
timing, single thread, AMD64) versus
[cel-go](https://github.com/cel-expr/cel-go) v0.33.4 (Go 1.27, typed
environment, `Program.Eval`) on the same corpus and machine:

| case                    | cel-go (min) | zig-cel (min) | speedup | cel-go allocs/op | zig-cel allocs/op |
| ----------------------- | -----------: | ------------: | ------: | ---------------: | ----------------: |
| literal arithmetic      |       153 ns |          6 ns |   25.5x |                0 |                 0 |
| variable comparison     |       130 ns |         51 ns |    2.5x |                0 |                 0 |
| string ops (3 calls)    |       223 ns |         80 ns |    2.8x |                3 |                 0 |
| anchored regex match    |     3,842 ns |         70 ns |   54.9x |               64 |                 0 |
| map access              |       204 ns |         93 ns |    2.2x |                1 |                 0 |
| ternary chain           |       192 ns |         72 ns |    2.7x |                0 |                 0 |
| `all` over 10 elements  |     1,263 ns |         47 ns |   26.9x |                1 |                 0 |
| `exists` over 10        |       941 ns |         44 ns |   21.4x |                1 |                 0 |
| `filter` + `map`        |     3,336 ns |        277 ns |   12.0x |               37 |                0* |
| nested macros (10x10)   |     9,515 ns |        257 ns |   37.0x |               11 |                 0 |
| conversions             |       271 ns |          6 ns |   45.2x |                2 |                 0 |
| size checks             |       195 ns |         68 ns |    2.9x |                2 |                 0 |
| math.greatest (list)    |       403 ns |         70 ns |    5.8x |                2 |                 0 |
| math.greatest (4 args)  |       351 ns |         76 ns |    4.6x |                3 |                 0 |
| math bitwise ops        |       198 ns |         53 ns |    3.7x |                0 |                 0 |
| charAt + indexOf        |       396 ns |        108 ns |    3.7x |                4 |                 0 |
| string.format           |     1,199 ns |        110 ns |   10.9x |               21 |                0* |
| split + join            |       587 ns |        103 ns |    5.7x |                9 |                0* |

\* aggregate outputs are allocated in the caller's per-run arena (bump
allocation); no allocator round-trips in steady state.

Parse: ~1.6 us/expression; compile: ~1.7 us/expression (one-time costs).

Measurement methodology (batched timing, per-run counting arena) is in
`bench/bench.zig`; optimization history is in the commit log. The table
above benchmarks `Program.run` with named `Binding` slices — callers
evaluating a compiled `Program` repeatedly over a fixed schema can use
`Program.runSlots` to avoid variable-name matching. Further evaluator
gains beyond the current bytecode VM would mainly come from tighter or
unboxed value representations (below the current 24-byte tagged `Value`),
register-based bytecode, or JIT/AOT lowering.

## Conformance

`zig build conformance` runs the vendored cel-spec simple suites
(including `math_ext` and `string_ext`):

```
TOTAL: 1574 passed, 0 failed, 327 skipped (74 message mismatches, non-fatal)
```

Skipped and unvendored tests require unimplemented features: protocol
buffer messages (`proto2`/`proto3`/`enums`/`wrappers`/`dynamic` JSON
values), other extension libraries (`cel.bind`, optional types, etc.),
unknown-set semantics, or check-phase type deduction. Error message
*content* mismatches are reported but non-fatal (the spec's error strings
are runtime-specific; the official runners do not match them exactly
either).

## Usage

Command line (`--math` and `--strings` enable the corresponding extensions):

    zig build
    ./zig-out/bin/cel eval '1 + 2 * 3 == size([1, 2, 3])'
    ./zig-out/bin/cel eval --bind x=42 --bind items='[1, 2, 3]' \
        'items.filter(x, x > 1).map(x, x * x)'
    ./zig-out/bin/cel eval --strings --bind name='"alice"' \
        "'hello %s'.format([name])"

As a library (requires Zig 0.17.1+), add the package
(`zig fetch --save=cel <tarball-or-url>` writes the `.dependencies` entry)
and wire up the module:

```zig
// build.zig
const dep = b.dependency("cel", .{ .target = target, .optimize = optimize });
exe_mod.addImport("cel", dep.module("cel"));
```

Then:

```zig
const std = @import("std");
const cel = @import("cel");

pub fn main() !void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Parse + compile once.
    const parsed = try cel.parser.parseSrc(a, "size(items) > 3 && items[0] > 0", .{});
    const tree = switch (parsed) {
        .ok => |t| t,
        .err => |e| {
            std.debug.print("parse error: {s} (at byte {d})\n", .{ e.msg, e.pos });
            return;
        },
    };
    const prog = try cel.vm.Compiler.compile(a, tree, .{});

    // Evaluate many times (values constructed during the run live in the
    // caller-provided arena).
    const items = [_]cel.vm.Value{ .{ .int_t = 1 }, .{ .int_t = 2 }, .{ .int_t = 3 } };
    const result = try prog.run(a, &.{
        .{ .name = "items", .value = .{ .list_t = &items } },
    }, "", .{});
    switch (result) {
        .value => |v| {
            var aw = std.Io.Writer.Allocating.init(a);
            try v.format(&aw.writer);
            std.debug.print("{s}\n", .{aw.written()});
        },
        .err => |e| std.debug.print("error: {s}\n", .{e}),
    }
}
```

`Program.run` reuses the program's stack and buffers, so a single Program
must not be evaluated concurrently (compile one per thread). Values built
by a run reference the arena passed to it. For hosts repeatedly evaluating
a compiled `Program` over a fixed schema, `Program.runSlots(alloc, slots, opts)`
accepts a positional `[]const Value` slice aligned with `Program.varNames()`
to skip per-run variable-name matching.

For untrusted expressions, `Program.run` and `Program.runSlots` take
`RunOptions`: an optional `max_steps` instruction budget (runs exceeding
it abort with `error.BudgetExceeded`) and an optional `cancel: *cel.vm.Cancel`
flag (aborting with `error.Canceled`, polled at comprehension-iteration
granularity; call `Cancel.request()` from another thread or signal
handler). The budget is charged conservatively — every entered instruction
range counts in full, so short-circuited branches count their untaken side
— and compiled out of the unlimited dispatch loop (benchmarks are
unchanged without limits).

## Host functions

Applications can register native functions, like cel-go's
`cel.Function("name", ..., cel.FunctionBinding(...))`. Functions are
registered by name at compile time and resolved only for names the
standard library does not define (standard names take precedence and
cannot be overridden):

```zig
const cel = @import("cel");

// The binding receives every argument and does its own arity/type
// dispatch, like a cel-go function-level FunctionBinding. Results are
// constructed in the run arena via ctx.alloc.
fn twice(ctx: *cel.stdlib.Ctx, args: []const cel.vm.Value) cel.stdlib.Error!cel.vm.Value {
    if (args.len != 1 or args[0] != .int_t) {
        return ctx.noOverloadNamed("twice", args);
    }
    return .{ .int_t = args[0].int_t * 2 };
}

const prog = try cel.vm.Compiler.compile(a, tree, .{
    .host = &.{.{ .name = "twice", .func = &twice }},
});
// twice(21) == 42, x.twice() == 2 * x (e.f() is sugar for f(e))
```

Semantics follow the standard functions: host errors reported via
`ctx.fail` / `ctx.noOverloadNamed` become CEL error values (absorbed by
`&&`/`||`), host calls are usable anywhere a standard call is (macros,
receiver position), and they are not constant-folded. The `host` slice is
borrowed: it must outlive the compiled Program. Host functions are
host-trusted code: they are not covered by `RunOptions` budgets or
cancellation, and must terminate on their own.

## Status

- Lexer / parser: full CEL grammar including raw, triple-quoted, and bytes
  literals, reserved words (allowed as selectors and receiver functions),
  comments, min-int literal folding.
- Macros: `has`, `all`, `exists`, `exists_one`, `filter`, `map` (both
  forms).
- Values: null, bool, int, uint, double, string, bytes, list, map, type,
  duration, timestamp.
- Standard functions: arithmetic, comparisons, equality, `in`, indexing,
  `size`, `contains`/`startsWith`/`endsWith`/`matches`, conversions,
  timestamp/duration accessors with timezones.
- Extensions (opt-in at parse and compile time via `parser.Options.ext`
  and `vm.CompileOptions.ext`, or CLI `--math`/`--strings`, like cel-go):
  - **math**: `math.greatest`/`math.least` var-arg macros (expanding to
    `math.@min`/`math.@max` with heterogeneous numeric comparison),
    `ceil`, `floor`, `round`, `trunc`, `abs`, `sign`, `isInf`, `isNaN`,
    `isFinite`, `sqrt`, and the bitwise functions (`bitAnd`, `bitOr`,
    `bitXor`, `bitNot`, `bitShiftLeft`, `bitShiftRight`) with cel-go/Go
    shift semantics.
  - **strings**: `charAt`, `indexOf`, `lastIndexOf`, `lowerAscii`,
    `upperAscii`, `replace`, `split`, `substring`, `trim`, `join`,
    `strings.quote`, `reverse`, and `format` (v2 semantics: unquoted
    strings inside lists/maps, maps sorted by formatted key, and
    Go-`strconv`-compatible `%.Nf`/`%.Ne` rounding via exact decimal
    expansion of the double).
- Not implemented: protocol buffer messages (no protobuf dependency),
  protobuf wrappers, `google.protobuf.Any` unwrapping, other extension
  libraries (`cel.bind`, optional types, etc.), unknown-set semantics, and
  the optional type-checking phase.

## Development

Requires Zig 0.17.1+.

    zig build test        # unit + conformance tests
    zig build conformance # conformance suite only (also installs cel-conformance)
    zig build -Doptimize=ReleaseFast bench  # latency + memory benchmarks

CI (`.github/workflows/ci.yml`) checks formatting (`zig fmt --check`), runs
the unit + conformance tests in Debug and ReleaseFast, and builds
`ci/consumer` — a downstream package that depends on zig-cel exactly the
way external repos do and exercises the documented public API — so that
breaking interface changes fail CI. When the public API intentionally
changes, update `ci/consumer/src/main.zig` to match and bump the package
version in `build.zig.zon`.

## License

Apache License 2.0. See [LICENSE](LICENSE). Conformance test data is
vendored from [cel-spec](https://github.com/cel-expr/cel-spec) (Apache-2.0).
