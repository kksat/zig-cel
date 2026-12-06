//! Interface-conformance consumer for zig-cel.
//!
//! This package stands in for the external repos that depend on zig-cel
//! through the published package interface (build.zig.zon dependency +
//! the "cel" module). It compiles and runs against zig-cel exactly the way
//! a downstream package would and exercises the documented public API
//! surface. CI runs `zig build test` here so that any breaking change to
//! the interface — a removed or renamed declaration, a changed function
//! signature or type — fails CI even when zig-cel's own tests still pass.
//!
//! When zig-cel's public API intentionally changes, update these tests to
//! match the new interface and bump the package version in the root
//! build.zig.zon so dependents can pin it.

const std = @import("std");
const cel = @import("cel");

test {
    // Force semantic analysis of every public declaration reachable from
    // the root module: removals, renames, and signature changes break this
    // build first. (0.17 std.testing only has non-recursive refAllDecls.)
    refAllDeclsRecursive(cel);
}

fn refAllDeclsRecursive(comptime T: type) void {
    inline for (comptime std.meta.declarations(T)) |decl_name| {
        if (@TypeOf(@field(T, decl_name)) == type) {
            switch (@typeInfo(@field(T, decl_name))) {
                .@"struct", .@"enum", .@"union", .@"opaque" => refAllDeclsRecursive(@field(T, decl_name)),
                else => {},
            }
        }
        _ = &@field(T, decl_name);
    }
}

test "module re-exports" {
    // The namespaces downstream code imports through `@import("cel")`.
    const namespaces = .{
        "lexer", "token", "parser", "ast",   "value", "stdlib",
        "vm",    "ext",   "eval",   "regex", "time",
    };
    inline for (namespaces) |name| {
        try std.testing.expect(@hasDecl(cel, name));
    }
}

test "parse, compile, run (README usage)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const parsed = try cel.parser.parseSrc(a, "size(items) > 3 && items[0] > 0", .{});
    const tree = switch (parsed) {
        .ok => |t| t,
        .err => |e| {
            std.debug.print("parse error: {s} (at byte {d})\n", .{ e.msg, e.pos });
            return error.TestUnexpectedResult;
        },
    };
    const prog = try cel.vm.Compiler.compile(a, tree, .{});
    defer prog.deinit(a);

    const items = [_]cel.vm.Value{ .{ .int_t = 1 }, .{ .int_t = 2 }, .{ .int_t = 3 }, .{ .int_t = 4 } };
    const result = try prog.run(a, &.{
        .{ .name = "items", .value = .{ .list_t = &items } },
    }, "", .{});
    switch (result) {
        .value => |v| try std.testing.expect(v.eql(.{ .bool_t = true })),
        .err => |e| {
            std.debug.print("eval error: {s}\n", .{e});
            return error.TestUnexpectedResult;
        },
    }
}

test "parse errors carry a diagnostic" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const parsed = try cel.parser.parseSrc(arena.allocator(), "1 +", .{});
    switch (parsed) {
        .ok => return error.TestUnexpectedResult,
        .err => |e| try std.testing.expect(e.msg.len > 0),
    }
}

test "eval results are values or error strings" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = switch (try cel.parser.parseSrc(a, "1 / 0 == 1", .{})) {
        .ok => |t| t,
        .err => return error.TestUnexpectedResult,
    };
    const prog = try cel.vm.Compiler.compile(a, tree, .{});
    defer prog.deinit(a);
    const result = try prog.run(a, &.{}, "", .{});
    switch (result) {
        .value => return error.TestUnexpectedResult,
        .err => |e| try std.testing.expect(e.len > 0),
    }
}

test "host functions (cel-go FunctionBinding equivalent)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = switch (try cel.parser.parseSrc(a, "twice(21) == 42 && 21.twice() == 42", .{})) {
        .ok => |t| t,
        .err => return error.TestUnexpectedResult,
    };
    const prog = try cel.vm.Compiler.compile(a, tree, .{
        .host = &.{.{ .name = "twice", .func = &twice }},
    });
    defer prog.deinit(a);

    const result = try prog.run(a, &.{}, "", .{});
    switch (result) {
        .value => |v| try std.testing.expect(v.eql(.{ .bool_t = true })),
        .err => |e| {
            std.debug.print("eval error: {s}\n", .{e});
            return error.TestUnexpectedResult;
        },
    }
}

fn twice(ctx: *cel.stdlib.Ctx, args: []const cel.vm.Value) cel.stdlib.Error!cel.vm.Value {
    if (args.len != 1 or args[0] != .int_t) {
        return ctx.noOverloadNamed("twice", args);
    }
    return .{ .int_t = args[0].int_t * 2 };
}

test "RunOptions: step budget and cancellation" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = switch (try cel.parser.parseSrc(a, "[1, 2, 3, 4].map(x, x * 2)", .{})) {
        .ok => |t| t,
        .err => return error.TestUnexpectedResult,
    };
    const prog = try cel.vm.Compiler.compile(a, tree, .{});
    defer prog.deinit(a);

    // Instruction budget: a tiny budget aborts the run.
    try std.testing.expectError(
        error.BudgetExceeded,
        prog.run(a, &.{}, "", .{ .max_steps = 1 }),
    );

    // Cancellation: a requested cancel aborts the run.
    var cancel = cel.vm.Cancel{};
    cancel.request();
    try std.testing.expectError(
        error.Canceled,
        prog.run(a, &.{}, "", .{ .cancel = &cancel }),
    );
}

test "eval.Evaluator (AST interpreter API)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const tree = switch (try cel.parser.parseSrc(a, "x + 1", .{})) {
        .ok => |t| t,
        .err => return error.TestUnexpectedResult,
    };
    var ev = cel.eval.Evaluator.init(a, tree);
    const v = try ev.run(&.{.{ .name = "x", .value = .{ .int_t = 41 } }});
    try std.testing.expect(v.eql(.{ .int_t = 42 }));
}

test "Value API: equality, ordering, typing, formatting, maps" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const one = cel.value.Value{ .int_t = 1 };
    const two = cel.value.Value{ .int_t = 2 };
    try std.testing.expect(one.eql(one));
    try std.testing.expect(!one.eql(two));
    try std.testing.expectEqual(std.math.Order.lt, one.compare(two).?);
    try std.testing.expectEqualStrings("int", one.typeOf().name());
    try std.testing.expect(one.isNumeric());

    var aw = std.Io.Writer.Allocating.init(a);
    try two.format(&aw.writer);
    try std.testing.expectEqualStrings("2", aw.written());

    var entries = [_]cel.value.Map.Entry{.{ .key = one, .value = two }};
    const map = try cel.value.Map.init(a, &entries);
    try std.testing.expect(map.get(one).?.eql(two));
    try std.testing.expect(map.has(one));
    try std.testing.expectEqual(@as(usize, 1), map.size());
}

test "parser options and operator names" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // disable_macros: `has()` parses as an ordinary call.
    const parsed = try cel.parser.parseSrc(arena.allocator(), "has(a.b)", .{ .disable_macros = true });
    try std.testing.expect(parsed == .ok);

    // Internal operator function names, following cel-go's scheme.
    try std.testing.expectEqualStrings("_+_", cel.parser.ops.add);
    try std.testing.expectEqualStrings("@in", cel.parser.ops.in_);
}
