//! SIMD-accelerated two-byte (first + last byte) substring search.
//!
//! Avoids Zig's `std.mem.indexOfPos` / `lastIndexOf` 2KB stack skip-table
//! initialization on >= 52B haystacks and scalar fallback on shorter needles.

const std = @import("std");

const wide_len: usize = std.simd.suggestVectorLength(u8) orelse 16;

pub inline fn indexOf(haystack: []const u8, needle: []const u8) ?usize {
    return indexOfPos(haystack, 0, needle);
}

pub fn indexOfPos(haystack: []const u8, start: usize, needle: []const u8) ?usize {
    if (needle.len == 0) return if (start <= haystack.len) start else null;
    if (needle.len > haystack.len or start > haystack.len - needle.len) return null;
    if (needle.len == 1) return std.mem.indexOfScalarPos(u8, haystack, start, needle[0]);

    const last_idx = needle.len - 1;
    const first = needle[0];
    const last = needle[last_idx];
    const limit = haystack.len - needle.len + 1;
    var i: usize = start;

    if (wide_len >= 32 and i + 32 <= limit) {
        const V = @Vector(32, u8);
        const v_first: V = @splat(first);
        const v_last: V = @splat(last);
        while (i + 32 <= limit) : (i += 32) {
            const b0: V = haystack[i..][0..32].*;
            const b1: V = haystack[i + last_idx ..][0..32].*;
            var mask: u32 = @bitCast((b0 == v_first) & (b1 == v_last));
            while (mask != 0) {
                const pos = i + @ctz(mask);
                if (needle.len == 2 or std.mem.eql(u8, haystack[pos + 1 .. pos + last_idx], needle[1..last_idx])) {
                    return pos;
                }
                mask &= mask - 1;
            }
        }
    }

    if (i + 16 <= limit) {
        const V = @Vector(16, u8);
        const v_first: V = @splat(first);
        const v_last: V = @splat(last);
        while (i + 16 <= limit) : (i += 16) {
            const b0: V = haystack[i..][0..16].*;
            const b1: V = haystack[i + last_idx ..][0..16].*;
            var mask: u16 = @bitCast((b0 == v_first) & (b1 == v_last));
            while (mask != 0) {
                const pos = i + @ctz(mask);
                if (needle.len == 2 or std.mem.eql(u8, haystack[pos + 1 .. pos + last_idx], needle[1..last_idx])) {
                    return pos;
                }
                mask &= mask - 1;
            }
        }
    }

    while (i < limit) : (i += 1) {
        if (haystack[i] == first and haystack[i + last_idx] == last) {
            if (needle.len == 2 or std.mem.eql(u8, haystack[i + 1 .. i + last_idx], needle[1..last_idx])) {
                return i;
            }
        }
    }
    return null;
}

pub fn lastIndexOf(haystack: []const u8, needle: []const u8) ?usize {
    if (needle.len == 0) return haystack.len;
    if (needle.len > haystack.len) return null;
    if (needle.len == 1) return std.mem.lastIndexOfScalar(u8, haystack, needle[0]);

    const last_idx = needle.len - 1;
    const first = needle[0];
    const last = needle[last_idx];
    var rem: usize = haystack.len - needle.len + 1;

    if (wide_len >= 32 and rem >= 32) {
        const V = @Vector(32, u8);
        const v_first: V = @splat(first);
        const v_last: V = @splat(last);
        while (rem >= 32) {
            const base = rem - 32;
            const b0: V = haystack[base..][0..32].*;
            const b1: V = haystack[base + last_idx ..][0..32].*;
            var mask: u32 = @bitCast((b0 == v_first) & (b1 == v_last));
            while (mask != 0) {
                const bit: u5 = @intCast(31 - @clz(mask));
                const pos = base + bit;
                if (needle.len == 2 or std.mem.eql(u8, haystack[pos + 1 .. pos + last_idx], needle[1..last_idx])) {
                    return pos;
                }
                mask &= ~(@as(u32, 1) << bit);
            }
            rem = base;
        }
    }

    if (rem >= 16) {
        const V = @Vector(16, u8);
        const v_first: V = @splat(first);
        const v_last: V = @splat(last);
        while (rem >= 16) {
            const base = rem - 16;
            const b0: V = haystack[base..][0..16].*;
            const b1: V = haystack[base + last_idx ..][0..16].*;
            var mask: u16 = @bitCast((b0 == v_first) & (b1 == v_last));
            while (mask != 0) {
                const bit: u4 = @intCast(15 - @clz(mask));
                const pos = base + bit;
                if (needle.len == 2 or std.mem.eql(u8, haystack[pos + 1 .. pos + last_idx], needle[1..last_idx])) {
                    return pos;
                }
                mask &= ~(@as(u16, 1) << bit);
            }
            rem = base;
        }
    }

    while (rem > 0) {
        rem -= 1;
        if (haystack[rem] == first and haystack[rem + last_idx] == last) {
            if (needle.len == 2 or std.mem.eql(u8, haystack[rem + 1 .. rem + last_idx], needle[1..last_idx])) {
                return rem;
            }
        }
    }
    return null;
}

test "strsearch indexOf and lastIndexOf" {
    const t = std.testing;
    try t.expectEqual(@as(?usize, 0), indexOf("", ""));
    try t.expectEqual(@as(?usize, null), indexOf("", "a"));
    try t.expectEqual(@as(?usize, 0), indexOf("abc", ""));
    try t.expectEqual(@as(?usize, 1), indexOf("abc", "b"));
    try t.expectEqual(@as(?usize, 1), indexOf("abc", "bc"));
    try t.expectEqual(@as(?usize, 7), indexOf("prefix-middle-suffix", "middle"));
    try t.expectEqual(@as(?usize, 0), indexOf("ab", "ab"));
    try t.expectEqual(@as(?usize, null), indexOf("ab", "abc"));

    // Long haystack exercising 32B and 16B SIMD loops plus tail.
    var buf: [256]u8 = @splat('a');
    @memcpy(buf[240..246], "needle");
    try t.expectEqual(@as(?usize, 240), indexOf(&buf, "needle"));
    try t.expectEqual(@as(?usize, 240), indexOfPos(&buf, 100, "needle"));
    try t.expectEqual(@as(?usize, null), indexOfPos(&buf, 241, "needle"));
    try t.expectEqual(@as(?usize, 240), lastIndexOf(&buf, "needle"));

    // False-positive first/last byte matches and multiple occurrences.
    @memcpy(buf[10..16], "nxxxxe");
    @memcpy(buf[50..56], "needle");
    try t.expectEqual(@as(?usize, 50), indexOf(&buf, "needle"));
    try t.expectEqual(@as(?usize, 240), lastIndexOf(&buf, "needle"));
    try t.expectEqual(@as(?usize, 240), indexOfPos(&buf, 51, "needle"));
}
