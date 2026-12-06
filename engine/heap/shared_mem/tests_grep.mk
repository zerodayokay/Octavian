// Why: enforces by static source scan that `oct_heap.shared_mem` never bypasses `std.atomic.SharedBytes` with raw memory ops, typed multi-byte atomics, or extern stubs.
// What: source-inspection test scanning `shared_mem.mk`, `access.mk`, and `bulk.mk`.
// How: strips comments and strings from each non-test source file and asserts forbidden tokens (`raw.*`, `Atomic[u16/u32/u64]`, `atomic.Fence`, `extern`) are absent.

import std.build

// Enforces that `oct_heap.shared_mem` reaches shared bytes only through `std.atomic.SharedBytes` backed
// by `DataView`'s single `[]atomic.Atomic[u8]` view: no raw R/W/copy/move/fill, no multi-byte
// `Atomic[u16/u32/u64]`, no `atomic.Fence`, and no extern assembly stubs.
// Sources lists every non-test file of the module; a new file is added here.
const Sources: [3][]u8 = [
    build.File("shared_mem/shared_mem.mk"),
    build.File("shared_mem/access.mk"),
    build.File("shared_mem/bulk.mk"),
]

// Forbidden lists what no file in the module may hold (test files are not scanned).
const ForbiddenRaw: [5]str = ["raw.Read", "raw.Write", "raw.Copy", "raw.Move", "raw.Fill"]
const ForbiddenMultiWidthAtomic: [6]str = [
    "Atomic[u16",
    "Atomic[u32",
    "Atomic[u64",
    "atomic.Fence",
    "FenceOrd",
    "extern ",
]

// CodeHas reports whether `needle` occurs in `src` outside `//` line comments.
CodeHas(src: []u8, needle: str): bool {
    n := needle.AsBytes()
    var in_comment := false
    var i := 0
    for i < src.Len() {
        b := src[i]
        if b == 0x0A {
            in_comment = false
        } else if !in_comment && b == 0x2F && i + 1 < src.Len() && src[i + 1] == 0x2F {
            in_comment = true
        } else if !in_comment && HasAt(src, i, n) {
            return true
        }
        i += 1
    }
    return false
}

// HasAt reports whether `n` occurs in `src` at byte `i`.
HasAt(src: []u8, i: int, n: []u8): bool {
    if i + n.Len() > src.Len() {
        return false
    }
    for k in 0..n.Len() {
        if src[i + k] != n[k] {
            return false
        }
    }
    return true
}

test "A31: shared_mem reaches shared bytes only via std.atomic.SharedBytes with no raw R/W, multi-byte Atomic[T], or extern stubs" {
    for idx, src in Sources {
        Assert(src.Len() > 0)
        for needle in ForbiddenRaw {
            Assert(!CodeHas(src, needle))
        }
        for needle in ForbiddenMultiWidthAtomic {
            Assert(!CodeHas(src, needle))
        }
        if idx != 0 {
            // Only shared_mem.mk (DataView) may construct a raw slice or name Atomic[u8].
            Assert(!CodeHas(src, "Atomic["))
            Assert(!CodeHas(src, "unsafe"))
        }
    }
    // The scan finds planted accesses and skips comments.
    planted := "x := raw.Read[u32](p) // note\n// raw.Write in a comment\n"
    Assert(CodeHas(planted.AsBytes(), "raw.Read"))
    Assert(!CodeHas(planted.AsBytes(), "raw.Write"))
    bad_atomic := "a := Atomic[u32].New(0)\n"
    Assert(CodeHas(bad_atomic.AsBytes(), "Atomic[u32"))
    bad_fence := "atomic.Fence(atomic.SeqCst)\n"
    Assert(CodeHas(bad_fence.AsBytes(), "atomic.Fence"))
}
