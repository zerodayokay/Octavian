// Why: Implements `rel32` reach verification and all-or-nothing relocation patching for finished x86-64 code objects.
// What: `Reach`, `Rel32`, `CheckReach`, and `Relocate`.
// How: Checks `rel32` bounds (and optional single-chunk containment in far mode) and validates every `Imm32` limit before writing into the buffer, preserving upper descriptor kind bits on `Imm32CodeObject`.

import layout

/// Where a code object is installed, for the reach check: the chunk that holds it, and whether
/// the `far-chunks` hook's far mode is on, in which every `CodeRel32` target outside that chunk is out of reach,
/// while `SharedStub` and `ShimSlot` targets keep the rel32 rule.
export struct Reach {
    /// The address of the chunk's first byte.
    export chunk: u64
    /// The chunk's size in bytes.
    export chunk_len: u64
    /// The far mode of `far-chunks`.
    export far: bool
}

// The bounds of a rel32 displacement.
const Rel32Min: i64 = -0x8000_0000
const Rel32Max: i64 = 0x7FFF_FFFF

/// The rel32 that takes a field at address `field` to `target`: measured from the field's end, which is the
/// instruction's end for every rel32 site. None when it does not fit 32 bits. The subtraction wraps, as the
/// processor's does, so no pair of addresses panics. O(1).
export Rel32(field: u64, target: u64): ?i32 {
    d := Trunc[i64](target -% (field +% 4))
    if d < Rel32Min || d > Rel32Max {
        return none
    }
    return some(Trunc[i32](d))
}

/// Reach check: for a code object of object_len bytes at address base (the whole object, its
/// pool included: `Enc.Bytes().Len()`, not `Enc.CodeLen()`, since an Abs64 site lies in the pool), every rel32 site
/// in relocs (`ShimSlot`, `SharedStub`, `CodeRel32`) reaches targets[i] in 32 bits, and in far mode no `CodeRel32`
/// target lies outside the chunk. A `ShimSlot`'s target is the address of its slot in the region's
/// shim table, not the shim's; a `SharedStub`'s the cluster's copy of the stub in the region; a `CodeRel32`'s the
/// callee's entry. `CompileError.Reach` at the first site that does not reach, in either mode;
/// `CompileError.Internal` when the lists differ in length or a site's field lies outside the object. The other
/// kinds are not reach-checked. O(relocs); allocates nothing.
export CheckReach(object_len: int, base: u64, relocs: []Reloc, targets: []u64, r: &Reach): layout.CompileError!void {
    if relocs.Len() != targets.Len() {
        fail layout.CompileError.Internal()
    }
    for i in 0..relocs.Len() {
        s := relocs[i]
        if Cast[int](s.at) + s.kind.Width() > object_len {
            fail layout.CompileError.Internal()
        }
        if !s.kind.IsRel32() {
            continue
        }
        if Rel32(base +% u64(s.at), targets[i]).IsNone() {
            fail layout.CompileError.Reach()
        }
        // The far mode of `far-chunks`: only a target inside the code object's own chunk counts as in reach.
        if r.far && s.kind == RelocKind.CodeRel32 && targets[i] -% r.chunk >= r.chunk_len {
            fail layout.CompileError.Reach()
        }
    }
}

/// Fills every relocation of code, a finished code object (`Enc.Bytes`) that will run at address base: the rel32 of
/// each `ShimSlot`, `SharedStub` and `CodeRel32` site toward targets[i], the 8-byte address targets[i] into each
/// Abs64 entry, and the 4-byte value targets[i] into each Imm32 site (a fresh install passes each record's `arg`;
/// saved code's load passes the values of this process). An `Imm32CodeObject` site's target is a code-object
/// index of at most 28 bits: it replaces bits 27..0 of the field and keeps bits 31..28 as compiled, which hold a
/// descriptor's frame kind (zero in the dependency test's displacement), so a relocated descriptor
/// keeps its kind (the record's `arg` is the index alone, relocs.mk). It runs `CheckReach` and checks every
/// Imm32 value meets its kind's limit before it writes, so it writes all or nothing. All other Imm32 kinds must
/// fit as nonnegative signed 32-bit values. O(relocs); allocates nothing.
export Relocate(code: mut []u8, base: u64, relocs: []Reloc, targets: []u64, r: &Reach): layout.CompileError!void {
    try CheckReach(code.Len(), base, relocs, targets, r)
    for i in 0..relocs.Len() {
        k := relocs[i].kind
        if k.IsImm32() && targets[i] > ImmLimit(k) {
            fail layout.CompileError.Internal()
        }
    }
    for i in 0..relocs.Len() {
        s := relocs[i]
        at := Cast[int](s.at)
        if s.kind.IsRel32() {
            // CheckReach found this displacement in 32 bits, so the else never runs.
            d := Rel32(base +% u64(s.at), targets[i]) else { 0 }
            LeInto(mut code[at..at + 4], Cast[int](d))
        } else if s.kind == RelocKind.Imm32CodeObject {
            kept := Le32Of(code[at..at + 4]) & ~u64(layout.DescriptorIndexMask)
            LeInto(mut code[at..at + 4], Trunc[int](kept | targets[i]))
        } else {
            LeInto(mut code[at..at + s.kind.Width()], Trunc[int](targets[i]))
        }
    }
}

// ImmLimit is the largest value an Imm32 site of kind k takes: a code-object index's 28 bits for `Imm32CodeObject`
// (the field's bits 31..28 are kept), else the largest nonnegative signed 32-bit value.
ImmLimit(k: RelocKind): u64 {
    return if k == RelocKind.Imm32CodeObject { u64(layout.DescriptorIndexMask) } else { 0x7FFF_FFFF }
}

// Le32Of is the unsigned little-endian value of the 4 bytes b.
Le32Of(b: []u8): u64 {
    return u64(b[0]) | (u64(b[1]) << 8) | (u64(b[2]) << 16) | (u64(b[3]) << 24)
}
