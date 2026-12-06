const std = @import("std");

// Downstream-package build: depend on zig-cel the way external repos do
// (build.zig.zon dependency + the "cel" module), compile a test binary
// against it, and run it. Any breaking change to the public interface
// fails this build even when zig-cel's own tests still pass.
pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});

    const cel = b.dependency("cel", .{
        .target = target,
        .optimize = optimize,
    });

    const mod = b.createModule(.{
        .root_source_file = b.path("src/main.zig"),
        .target = target,
        .optimize = optimize,
    });
    mod.addImport("cel", cel.module("cel"));

    const tests = b.addTest(.{ .root_module = mod });
    const run_tests = b.addRunArtifact(tests);
    const test_step = b.step("test", "Run interface-conformance tests");
    test_step.dependOn(&run_tests.step);
}
