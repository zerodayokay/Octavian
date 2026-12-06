// Why: Speculative bounds-check bypass (Spectre v1) on array elements and TypedArray accesses must be prevented when index masking is enabled, alongside safe cage, element, and write-barrier guards.
// What: `SpectreMaskKind`, `SpectreMaskSite`, `TypedArrayScalarKind`, `SpectreCapacityMask`, `Glint.SpectreMaskIndexConst`, `Glint.SpectreMaskIndex`, `Glint.BoundsCheckMaskConst`, `Glint.BoundsCheckMask`, element and TypedArray load/store macros, `Glint.DecodeCageIndex`, `SpectreDisassemble`, and runtime guards.
// How: Compares `u32(idx) < u32(len)` and, when `SpectreIndexMask()` is enabled, masks `idx` by `pow2_ceil(cap) - 1` using a compile-time constant or branchless `bsr`+`cmovbe` clamped to `0` for `cap <= 1`.

import layout
import oct_heap.barrier
import oct_heap.cage
import oct_heap.word
import masm_x64

const GlintAux8ElemsKindMask: i32 = 0x1F
const GlintTaBufferOff: i32 = Trunc[i32](layout.ObjectHeaderBytes)
const GlintTaByteOffsetOff: i32 = Trunc[i32](layout.ObjectHeaderBytes + 8)
const GlintTaArrayLengthOff: i32 = Trunc[i32](layout.ObjectHeaderBytes + 24)
const GlintAbMetaOff: i32 = Trunc[i32](layout.ObjectHeaderBytes)
const GlintAbFlagDetached: i32 = Trunc[i32](0x8000_0000)
const GlintAbLenMask: i32 = 0x7FFF_FFFF
const GlintMaxSmiU32: i32 = 0x7FFF_FFFF
const GlintShiftRefTag: u8 = 48
const GlintRefBaseHi16: i32 = Trunc[i32](word.RefBase >> 48)
const GlintRefSpanHi16MinusOne: i32 = Trunc[i32]((word.RefSpan >> 48) - 1)

/// Kind of emitted Spectre index mask recorded for `--dump=code` visibility.
export enum SpectreMaskKind: u8 {
    /// Constant backing-store capacity: single `and idx32, pow2_ceil(cap) - 1` (0 for cap <= 1).
    Const
    /// Dynamic capacity in a GPR: branchless `bsr` + `cmovbe` + `and` clamping cap <= 1 to mask 0.
    Dynamic
}

/// Metadata for an emitted Spectre index mask sequence inside a `Glint` code object.
export struct SpectreMaskSite {
    /// Byte offset inside the code buffer where the masking sequence starts.
    export offset: int
    /// Whether the mask used a compile-time constant capacity or a dynamic capacity register.
    export kind: SpectreMaskKind
    /// The index register masked.
    export reg: Gpr
    /// Compile-time capacity (for `Const`), or 0 for `Dynamic`.
    export cap_const: u32
    /// Precomputed `pow2_ceil(cap) - 1` mask (for `Const`), or 0 for `Dynamic`.
    export mask_const: u32
}

/// Typed-array scalar kinds; Float16 (19) is unsupported and refused.
export enum TypedArrayScalarKind: u8 {
    Int8 = 12
    Uint8 = 13
    Uint8Clamped = 14
    Int16 = 15
    Uint16 = 16
    Int32 = 17
    Uint32 = 18
    Float32 = 20
    Float64 = 21
    BigInt64 = 22
    BigUint64 = 23
}

/// Computes `pow2_ceil(cap) - 1` for Spectre bounds-check index masking.
/// Empty or singleton backing stores (`cap <= 1`) yield mask `0`, clamping speculative accesses to slot `0`.
export SpectreCapacityMask(cap: u32): u32 {
    if cap <= 1 {
        return 0
    }
    var v := cap - 1
    v |= v >> 1
    v |= v >> 2
    v |= v >> 4
    v |= v >> 8
    v |= v >> 16
    return v
}

/// Unconditionally masks `idx` using constant capacity `cap`: `and idx32, pow2_ceil(cap) - 1` (zero-extends to 64 bits).
export Glint.SpectreMaskIndexConst(mut self, idx: Gpr, cap: u32) {
    if !self.Free(idx) {
        return
    }
    mask := SpectreCapacityMask(cap)
    off := self.Offset()
    self.code.enc.AluRI(AluOp.And, Width.W32, idx, Trunc[i32](mask))
    self.spectre_mask_sites.Push(SpectreMaskSite(
        offset: off, kind: SpectreMaskKind.Const, reg: idx, cap_const: cap, mask_const: mask,
    )) else {
        self.Refuse(Fault.OutOfMemory)
    }
}

/// Unconditionally masks `idx` by `pow2_ceil(cap) - 1` (0 when `cap <= 1`) using branchless baseline x86-64 forms.
/// `cl_tmp` must be `Gpr.Rcx`; `idx`, `cap`, `mask_tmp`, `cl_tmp` must all be distinct; `idx`, `mask_tmp`, `cl_tmp` writable.
/// Preserves `cap`.
export Glint.SpectreMaskIndex(mut self, idx: Gpr, cap: Gpr, mask_tmp: Gpr, cl_tmp: Gpr) {
    if cl_tmp != Gpr.Rcx {
        self.Refuse(Fault.BadForm)
        return
    }
    if !self.Free(idx) || !self.Free(mask_tmp) || !self.Free(cl_tmp) {
        return
    }
    if !self.Distinct(idx, cap) || !self.Distinct(idx, mask_tmp) || !self.Distinct(idx, cl_tmp) ||
        !self.Distinct(cap, mask_tmp) || !self.Distinct(cap, cl_tmp) || !self.Distinct(mask_tmp, cl_tmp) {
        return
    }
    off := self.Offset()
    // Branchless pow2_ceil(cap) - 1, clamping cap <= 1 to 0.
    // `or ecx, 1` guarantees a non-zero BSR input so BSR is always well-defined.
    self.code.enc.MovRR(Width.W32, cl_tmp, cap)
    self.code.enc.AluRI(AluOp.Sub, Width.W32, cl_tmp, 1)
    self.code.enc.AluRI(AluOp.Or, Width.W32, cl_tmp, 1)
    self.code.enc.ScanRR(masm_x64.ScanOp.Bsr, Width.W32, cl_tmp, cl_tmp)
    self.code.enc.AluRI(AluOp.Xor, Width.W32, cl_tmp, 31)
    self.code.enc.MovRI(Width.W32, mask_tmp, -1)
    self.code.enc.ShiftRCl(masm_x64.ShiftOp.Shr, Width.W32, mask_tmp)
    self.code.enc.AluRR(AluOp.Xor, Width.W32, cl_tmp, cl_tmp)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, cap, 1)
    self.code.enc.CmovRR(Cond.Be, Width.W32, mask_tmp, cl_tmp)
    self.code.enc.AluRR(AluOp.And, Width.W32, idx, mask_tmp)
    self.spectre_mask_sites.Push(SpectreMaskSite(
        offset: off, kind: SpectreMaskKind.Dynamic, reg: idx, cap_const: 0, mask_const: 0,
    )) else {
        self.Refuse(Fault.OutOfMemory)
    }
}

/// Checks `u32(idx) < u32(len)`, branching to `oob` otherwise.
/// When `self.SpectreIndexMask()` is enabled, masks `idx` with `pow2_ceil(cap) - 1`.
export Glint.BoundsCheckMaskConst(mut self, idx: Gpr, len: Gpr, cap: u32, oob: Label) {
    if !self.Distinct(idx, len) {
        return
    }
    self.code.enc.AluRR(AluOp.Cmp, Width.W32, idx, len)
    self.Jcc(Cond.Ae, oob)
    if self.spectre_index_mask {
        self.SpectreMaskIndexConst(idx, cap)
    }
}

/// Checks `u32(idx) < u32(len)`, branching to `oob` otherwise.
/// When `self.SpectreIndexMask()` is enabled, masks `idx` using `cap` (may equal `len`).
export Glint.BoundsCheckMask(mut self, idx: Gpr, len: Gpr, cap: Gpr, mask_tmp: Gpr, cl_tmp: Gpr, oob: Label) {
    if cl_tmp != Gpr.Rcx {
        self.Refuse(Fault.BadForm)
        return
    }
    if !self.Free(idx) || !self.Free(mask_tmp) || !self.Free(cl_tmp) {
        return
    }
    if !self.Distinct(idx, len) || !self.Distinct(idx, cap) || !self.Distinct(idx, mask_tmp) ||
        !self.Distinct(idx, cl_tmp) || !self.Distinct(cap, mask_tmp) || !self.Distinct(cap, cl_tmp) ||
        !self.Distinct(mask_tmp, cl_tmp) {
        return
    }
    self.code.enc.AluRR(AluOp.Cmp, Width.W32, idx, len)
    self.Jcc(Cond.Ae, oob)
    if self.spectre_index_mask {
        self.SpectreMaskIndex(idx, cap, mask_tmp, cl_tmp)
    }
}

/// Bounds-checks `idx` against `[elems_ptr + ElemsLength]`, computes ring slot `(ElemsStart + idx) mod 2^32 < ElemsCapacity`,
/// Spectre-masks the physical slot from `[elems_ptr + ElemsCapacity]` if enabled, and loads the 64-bit tagged word into `dst`.
export Glint.LoadElementTagged(
    mut self, dst: Gpr, elems_ptr: Gpr, idx: Gpr, len_tmp: Gpr, cap_tmp: Gpr, cl_tmp: Gpr, oob: Label,
) {
    if cl_tmp != Gpr.Rcx {
        self.Refuse(Fault.BadForm)
        return
    }
    if !self.Free(dst) || !self.Free(idx) || !self.Free(len_tmp) || !self.Free(cap_tmp) || !self.Free(cl_tmp) {
        return
    }
    if !self.Distinct(elems_ptr, idx) || !self.Distinct(elems_ptr, len_tmp) ||
        !self.Distinct(elems_ptr, cap_tmp) || !self.Distinct(elems_ptr, cl_tmp) ||
        !self.Distinct(len_tmp, cap_tmp) || !self.Distinct(len_tmp, idx) ||
        !self.Distinct(idx, cap_tmp) || !self.Distinct(idx, cl_tmp) ||
        !self.Distinct(cap_tmp, cl_tmp) || !self.Distinct(len_tmp, cl_tmp) {
        return
    }
    self.code.enc.MovRM(Width.W32, len_tmp, Mem.Plus(elems_ptr, Trunc[i32](layout.ElemsLength)))
    self.code.enc.AluRR(AluOp.Cmp, Width.W32, idx, len_tmp)
    self.Jcc(Cond.Ae, oob)
    self.code.enc.MovRM(Width.W32, cap_tmp, Mem.Plus(elems_ptr, Trunc[i32](layout.ElemsCapacity)))
    self.code.enc.MovRM(Width.W32, len_tmp, Mem.Plus(elems_ptr, Trunc[i32](layout.ElemsStart)))
    self.code.enc.AluRR(AluOp.Add, Width.W32, len_tmp, idx)
    self.code.enc.AluRR(AluOp.Cmp, Width.W32, len_tmp, cap_tmp)
    self.Jcc(Cond.Ae, oob)
    self.code.enc.MovRR(Width.W32, idx, len_tmp)
    if self.spectre_index_mask {
        // Reuse `len_tmp` as `mask_tmp` after `idx` holds the physical ring-buffer slot.
        self.SpectreMaskIndex(idx, cap_tmp, len_tmp, cl_tmp)
    }
    self.code.enc.MovRM(Width.W64, dst, Mem.Indexed(elems_ptr, idx, Scale.S8, Trunc[i32](layout.ElemsHeaderBytes)))
}

/// Bounds-checks `idx` against `[elems_ptr + ElemsLength]`, wraps ring `ElemsStart`, applies constant `cap` Spectre mask if enabled, and loads.
export Glint.LoadElementTaggedConst(mut self, dst: Gpr, elems_ptr: Gpr, idx: Gpr, len_tmp: Gpr, cap: u32, oob: Label) {
    if !self.Free(dst) || !self.Free(idx) || !self.Free(len_tmp) {
        return
    }
    if !self.Distinct(elems_ptr, idx) || !self.Distinct(elems_ptr, len_tmp) || !self.Distinct(idx, len_tmp) {
        return
    }
    self.code.enc.MovRM(Width.W32, len_tmp, Mem.Plus(elems_ptr, Trunc[i32](layout.ElemsLength)))
    self.code.enc.AluRR(AluOp.Cmp, Width.W32, idx, len_tmp)
    self.Jcc(Cond.Ae, oob)
    self.code.enc.MovRM(Width.W32, len_tmp, Mem.Plus(elems_ptr, Trunc[i32](layout.ElemsStart)))
    self.code.enc.AluRR(AluOp.Add, Width.W32, len_tmp, idx)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, len_tmp, Trunc[i32](cap))
    self.Jcc(Cond.Ae, oob)
    self.code.enc.MovRR(Width.W32, idx, len_tmp)
    if self.spectre_index_mask {
        self.SpectreMaskIndexConst(idx, cap)
    }
    self.code.enc.MovRM(Width.W64, dst, Mem.Indexed(elems_ptr, idx, Scale.S8, Trunc[i32](layout.ElemsHeaderBytes)))
}

/// Bounds-checks `idx` against `[elems_ptr + ElemsLength]`, computes ring slot `(ElemsStart + idx) mod 2^32 < ElemsCapacity`,
/// Spectre-masks the physical slot from `[elems_ptr + ElemsCapacity]` if enabled, and stores the 64-bit tagged word `val`.
export Glint.StoreElementTagged(
    mut self, elems_ptr: Gpr, idx: Gpr, val: Gpr, len_tmp: Gpr, cap_tmp: Gpr, cl_tmp: Gpr, oob: Label,
) {
    if cl_tmp != Gpr.Rcx {
        self.Refuse(Fault.BadForm)
        return
    }
    if !self.Free(idx) || !self.Free(len_tmp) || !self.Free(cap_tmp) || !self.Free(cl_tmp) {
        return
    }
    if !self.Distinct(elems_ptr, idx) || !self.Distinct(elems_ptr, len_tmp) ||
        !self.Distinct(elems_ptr, cap_tmp) || !self.Distinct(elems_ptr, cl_tmp) ||
        !self.Distinct(len_tmp, cap_tmp) || !self.Distinct(len_tmp, idx) ||
        !self.Distinct(idx, cap_tmp) || !self.Distinct(idx, cl_tmp) ||
        !self.Distinct(cap_tmp, cl_tmp) || !self.Distinct(len_tmp, cl_tmp) ||
        !self.Distinct(val, len_tmp) || !self.Distinct(val, cap_tmp) || !self.Distinct(val, cl_tmp) ||
        !self.Distinct(val, idx) {
        return
    }
    self.code.enc.MovRM(Width.W32, len_tmp, Mem.Plus(elems_ptr, Trunc[i32](layout.ElemsLength)))
    self.code.enc.AluRR(AluOp.Cmp, Width.W32, idx, len_tmp)
    self.Jcc(Cond.Ae, oob)
    self.code.enc.MovRM(Width.W32, cap_tmp, Mem.Plus(elems_ptr, Trunc[i32](layout.ElemsCapacity)))
    self.code.enc.MovRM(Width.W32, len_tmp, Mem.Plus(elems_ptr, Trunc[i32](layout.ElemsStart)))
    self.code.enc.AluRR(AluOp.Add, Width.W32, len_tmp, idx)
    self.code.enc.AluRR(AluOp.Cmp, Width.W32, len_tmp, cap_tmp)
    self.Jcc(Cond.Ae, oob)
    self.code.enc.MovRR(Width.W32, idx, len_tmp)
    if self.spectre_index_mask {
        self.SpectreMaskIndex(idx, cap_tmp, len_tmp, cl_tmp)
    }
    self.code.enc.MovMR(Width.W64, Mem.Indexed(elems_ptr, idx, Scale.S8, Trunc[i32](layout.ElemsHeaderBytes)), val)
}

/// Bounds-checks `idx` against `[elems_ptr + ElemsLength]`, wraps ring `ElemsStart`, applies constant `cap` Spectre mask if enabled, and stores.
export Glint.StoreElementTaggedConst(mut self, elems_ptr: Gpr, idx: Gpr, val: Gpr, len_tmp: Gpr, cap: u32, oob: Label) {
    if !self.Free(idx) || !self.Free(len_tmp) {
        return
    }
    if !self.Distinct(elems_ptr, idx) || !self.Distinct(elems_ptr, len_tmp) || !self.Distinct(idx, len_tmp) ||
        !self.Distinct(val, len_tmp) || !self.Distinct(val, idx) {
        return
    }
    self.code.enc.MovRM(Width.W32, len_tmp, Mem.Plus(elems_ptr, Trunc[i32](layout.ElemsLength)))
    self.code.enc.AluRR(AluOp.Cmp, Width.W32, idx, len_tmp)
    self.Jcc(Cond.Ae, oob)
    self.code.enc.MovRM(Width.W32, len_tmp, Mem.Plus(elems_ptr, Trunc[i32](layout.ElemsStart)))
    self.code.enc.AluRR(AluOp.Add, Width.W32, len_tmp, idx)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, len_tmp, Trunc[i32](cap))
    self.Jcc(Cond.Ae, oob)
    self.code.enc.MovRR(Width.W32, idx, len_tmp)
    if self.spectre_index_mask {
        self.SpectreMaskIndexConst(idx, cap)
    }
    self.code.enc.MovMR(Width.W64, Mem.Indexed(elems_ptr, idx, Scale.S8, Trunc[i32](layout.ElemsHeaderBytes)), val)
}

TypedArrayMem(kind: TypedArrayScalarKind, base: Gpr, idx: Gpr): Mem {
    scale := match kind {
        .Int8 | .Uint8 | .Uint8Clamped { Scale.S1 }
        .Int16 | .Uint16 { Scale.S2 }
        .Int32 | .Uint32 | .Float32 { Scale.S4 }
        .Float64 | .BigInt64 | .BigUint64 { Scale.S8 }
    }
    return Mem.Indexed(base, idx, scale, NoDisp)
}

/// Emits an unmasked typed-array scalar load from `mem` into `dst_gpr` (integer/bigint) or `dst_xmm` (float).
Glint.EmitTypedLoadMem(mut self, kind: TypedArrayScalarKind, dst_gpr: Gpr, dst_xmm: Xmm, mem: Mem) {
    match kind {
        .Int8 {
            if self.Free(dst_gpr) {
                self.code.enc.MovsxRM(Width.W32, dst_gpr, Width.W8, mem)
            }
        }
        .Uint8 | .Uint8Clamped {
            if self.Free(dst_gpr) {
                self.code.enc.MovzxRM(Width.W32, dst_gpr, Width.W8, mem)
            }
        }
        .Int16 {
            if self.Free(dst_gpr) {
                self.code.enc.MovsxRM(Width.W32, dst_gpr, Width.W16, mem)
            }
        }
        .Uint16 {
            if self.Free(dst_gpr) {
                self.code.enc.MovzxRM(Width.W32, dst_gpr, Width.W16, mem)
            }
        }
        .Int32 {
            if self.Free(dst_gpr) {
                self.code.enc.MovsxdRM(dst_gpr, mem)
            }
        }
        .Uint32 {
            if self.Free(dst_gpr) {
                self.code.enc.MovRM(Width.W32, dst_gpr, mem)
            }
        }
        .Float32 {
            self.code.enc.SseLoad(masm_x64.VecMove.Movss, dst_xmm, mem)
        }
        .Float64 {
            self.code.enc.SseLoad(masm_x64.VecMove.Movsd, dst_xmm, mem)
        }
        .BigInt64 | .BigUint64 {
            if self.Free(dst_gpr) {
                self.code.enc.MovRM(Width.W64, dst_gpr, mem)
            }
        }
    }
}

/// Emits an unmasked typed-array scalar store to `mem` from `val_gpr` (integer/bigint) or `val_xmm` (float).
Glint.EmitTypedStoreMem(mut self, kind: TypedArrayScalarKind, mem: Mem, val_gpr: Gpr, val_xmm: Xmm) {
    match kind {
        .Int8 | .Uint8 | .Uint8Clamped {
            self.code.enc.MovMR(Width.W8, mem, val_gpr)
        }
        .Int16 | .Uint16 {
            self.code.enc.MovMR(Width.W16, mem, val_gpr)
        }
        .Int32 | .Uint32 {
            self.code.enc.MovMR(Width.W32, mem, val_gpr)
        }
        .Float32 {
            self.code.enc.SseStore(masm_x64.VecMove.Movss, mem, val_xmm)
        }
        .Float64 {
            self.code.enc.SseStore(masm_x64.VecMove.Movsd, mem, val_xmm)
        }
        .BigInt64 | .BigUint64 {
            self.code.enc.MovMR(Width.W64, mem, val_gpr)
        }
    }
}

/// Decodes a cage word index `idx_reg` (`r14 + idx_reg * 8`) into `dst`.
export Glint.DecodeCageIndex(mut self, dst: Gpr, idx_reg: Gpr) {
    if !self.Free(dst) {
        return
    }
    self.code.enc.Lea(Width.W64, dst, Mem.Indexed(Gpr.R14, idx_reg, Scale.S8, NoDisp))
}

/// Disassembles `code` via `llvm-objdump` (`masm_x64.Disassemble`) without exposing `masm_x64` to higher tiers.
export SpectreDisassemble(sys: &System, code: []u8): OutOfMemory!?List[str] from sys {
    out := try masm_x64.Disassemble(sys, code, false)
    if !out.found {
        return none
    }
    return some(try masm_x64.Instructions(sys.arena, out.text))
}

/// Bounds-checks `idx < len_or_cap`, Spectre-masks `idx` by `pow2_ceil(len_or_cap) - 1` if enabled, and loads.
export Glint.LoadTypedArray(
    mut self, kind: TypedArrayScalarKind, dst_gpr: Gpr, dst_xmm: Xmm,
    base: Gpr, idx: Gpr, len_or_cap: Gpr, mask_tmp: Gpr, cl_tmp: Gpr, oob: Label,
) {
    if !self.Distinct(base, idx) || !self.Distinct(base, mask_tmp) || !self.Distinct(base, cl_tmp) {
        return
    }
    self.BoundsCheckMask(idx, len_or_cap, len_or_cap, mask_tmp, cl_tmp, oob)
    if !self.spectre_index_mask {
        // Ensure bits 63..32 of `idx` are clear before 64-bit `[base + idx*scale]` addressing.
        self.code.enc.MovRR(Width.W32, idx, idx)
    }
    self.EmitTypedLoadMem(kind, dst_gpr, dst_xmm, TypedArrayMem(kind, base, idx))
}

/// Bounds-checks `idx < len`, Spectre-masks `idx` by constant `cap` if enabled, and loads.
export Glint.LoadTypedArrayConst(
    mut self, kind: TypedArrayScalarKind, dst_gpr: Gpr, dst_xmm: Xmm,
    base: Gpr, idx: Gpr, len: Gpr, cap: u32, oob: Label,
) {
    if !self.Free(idx) || !self.Distinct(base, idx) {
        return
    }
    self.BoundsCheckMaskConst(idx, len, cap, oob)
    if !self.spectre_index_mask {
        self.code.enc.MovRR(Width.W32, idx, idx)
    }
    self.EmitTypedLoadMem(kind, dst_gpr, dst_xmm, TypedArrayMem(kind, base, idx))
}

/// Bounds-checks `idx < len_or_cap`, Spectre-masks `idx` by `pow2_ceil(len_or_cap) - 1` if enabled, and stores.
export Glint.StoreTypedArray(
    mut self, kind: TypedArrayScalarKind,
    base: Gpr, idx: Gpr, val_gpr: Gpr, val_xmm: Xmm, len_or_cap: Gpr, mask_tmp: Gpr, cl_tmp: Gpr, oob: Label,
) {
    if !self.Distinct(base, idx) || !self.Distinct(base, mask_tmp) || !self.Distinct(base, cl_tmp) ||
        !self.Distinct(val_gpr, mask_tmp) || !self.Distinct(val_gpr, cl_tmp) {
        return
    }
    self.BoundsCheckMask(idx, len_or_cap, len_or_cap, mask_tmp, cl_tmp, oob)
    if !self.spectre_index_mask {
        self.code.enc.MovRR(Width.W32, idx, idx)
    }
    self.EmitTypedStoreMem(kind, TypedArrayMem(kind, base, idx), val_gpr, val_xmm)
}

/// Bounds-checks `idx < len`, Spectre-masks `idx` by constant `cap` if enabled, and stores.
export Glint.StoreTypedArrayConst(
    mut self, kind: TypedArrayScalarKind,
    base: Gpr, idx: Gpr, val_gpr: Gpr, val_xmm: Xmm, len: Gpr, cap: u32, oob: Label,
) {
    if !self.Free(idx) || !self.Distinct(base, idx) {
        return
    }
    self.BoundsCheckMaskConst(idx, len, cap, oob)
    if !self.spectre_index_mask {
        self.code.enc.MovRR(Width.W32, idx, idx)
    }
    self.EmitTypedStoreMem(kind, TypedArrayMem(kind, base, idx), val_gpr, val_xmm)
}

/// Guards that `word_reg` holds a non-zero `HiObject` cage reference and decodes its cage cell pointer into `dst`.
export Glint.GuardObjectCagePtr(mut self, dst: Gpr, word_reg: Gpr, tmp: Gpr, miss: Label) {
    if !self.Free(dst) || !self.Free(tmp) || !self.Distinct(word_reg, tmp) || !self.Distinct(dst, tmp) {
        return
    }
    self.TestHigh(word_reg, tmp, word.HiObject, miss)
    self.code.enc.MovRR(Width.W32, dst, word_reg)
    self.code.enc.TestRR(Width.W32, dst, dst)
    self.Jcc(Cond.E, miss)
    self.DecodeCageIndex(dst, dst)
}

/// Guards that object cell `obj_ptr` has `PackedAny` or `HoleyAny` elements kind and resolves its non-zero `LayoutAnyStore` pointer into `elems_ptr`.
export Glint.GuardElementsAnyStore(mut self, elems_ptr: Gpr, obj_ptr: Gpr, tmp: Gpr, miss: Label) {
    if !self.Free(elems_ptr) || !self.Free(tmp) || !self.Distinct(elems_ptr, tmp) || !self.Distinct(obj_ptr, tmp) {
        return
    }
    self.code.enc.MovzxRM(Width.W32, tmp, Width.W8, Mem.Plus(obj_ptr, Trunc[i32](layout.ObjAux8)))
    self.code.enc.AluRI(AluOp.And, Width.W32, tmp, GlintAux8ElemsKindMask)
    self.code.enc.AluRI(AluOp.Sub, Width.W32, tmp, Trunc[i32](layout.ElemsKindPackedAny))
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, tmp, 1)
    self.Jcc(Cond.A, miss)
    self.code.enc.MovRM(Width.W32, elems_ptr, Mem.Plus(obj_ptr, Trunc[i32](layout.ObjElements)))
    self.code.enc.TestRR(Width.W32, elems_ptr, elems_ptr)
    self.Jcc(Cond.E, miss)
    self.DecodeCageIndex(elems_ptr, elems_ptr)
    self.code.enc.MovRM(Width.W32, tmp, Mem.Plus(elems_ptr, Trunc[i32](layout.ObjShapeId)))
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, tmp, Trunc[i32](layout.ElemsLayoutAnyStore))
    self.Jcc(Cond.Ne, miss)
}

/// Guards that `val` is not `word.Hole`.
export Glint.GuardNotHole(mut self, val: Gpr, tmp: Gpr, miss: Label) {
    if !self.Free(tmp) || !self.Distinct(val, tmp) {
        return
    }
    self.code.enc.MovAbs(tmp, Trunc[i64](word.Hole))
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, val, tmp)
    self.Jcc(Cond.E, miss)
}

/// Non-calling pre-store barrier check before writing `val` into `cell_ptr` (`miss` if marking active or reference value stored into GcBarrier cell).
export Glint.GuardPreStoreBarrier(mut self, cell_ptr: Gpr, val: Gpr, tmp: Gpr, miss: Label) {
    if !self.Free(tmp) || !self.Distinct(cell_ptr, tmp) || !self.Distinct(val, tmp) || !self.Distinct(cell_ptr, val) {
        return
    }
    skip_gc := self.NewLabel()
    self.code.enc.TestMI(
        Width.W8, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxBarrierState)), Trunc[i32](barrier.BarrierStateMarkingMask),
    )
    self.Jcc(Cond.Ne, miss)
    self.code.enc.MovRR(Width.W64, tmp, val)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, Width.W64, tmp, GlintShiftRefTag)
    self.code.enc.AluRI(AluOp.Sub, Width.W32, tmp, GlintRefBaseHi16)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, tmp, GlintRefSpanHi16MinusOne)
    self.Jcc(Cond.A, skip_gc)
    self.code.enc.TestMI(Width.W8, Mem.Plus(cell_ptr, Trunc[i32](layout.ObjGc)), Trunc[i32](cage.GcBarrier))
    self.Jcc(Cond.Ne, miss)
    self.Bind(skip_gc)
}

/// Guards that `obj_ptr` is an attached non-shared zero-offset `Uint32Array`, resolving backing data pointer into `data_ptr` and length into `len_out`.
export Glint.GuardTypedUint32DataAndLen(
    mut self, data_ptr: Gpr, len_out: Gpr, obj_ptr: Gpr, tmp1: Gpr, tmp2: Gpr, tmp3: Gpr, miss: Label,
) {
    if !self.Free(data_ptr) || !self.Free(len_out) || !self.Free(tmp1) || !self.Free(tmp2) || !self.Free(tmp3) {
        return
    }
    if !self.Distinct(data_ptr, len_out) || !self.Distinct(data_ptr, tmp1) || !self.Distinct(data_ptr, tmp2) ||
        !self.Distinct(data_ptr, tmp3) || !self.Distinct(len_out, tmp1) || !self.Distinct(len_out, tmp2) ||
        !self.Distinct(len_out, tmp3) || !self.Distinct(tmp1, tmp2) || !self.Distinct(tmp1, tmp3) ||
        !self.Distinct(tmp2, tmp3) || !self.Distinct(obj_ptr, len_out) || !self.Distinct(obj_ptr, tmp1) ||
        !self.Distinct(obj_ptr, tmp2) || !self.Distinct(obj_ptr, tmp3) {
        return
    }
    self.code.enc.MovzxRM(Width.W32, tmp1, Width.W8, Mem.Plus(obj_ptr, Trunc[i32](layout.ObjAux8)))
    self.code.enc.AluRI(AluOp.And, Width.W32, tmp1, GlintAux8ElemsKindMask)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, tmp1, Trunc[i32](layout.ElemsKindTypedUint32))
    self.Jcc(Cond.Ne, miss)

    self.code.enc.MovRM(Width.W64, tmp1, Mem.Plus(obj_ptr, GlintTaByteOffsetOff))
    self.code.enc.TestRR(Width.W64, tmp1, tmp1)
    self.Jcc(Cond.Ne, miss)

    self.code.enc.MovRM(Width.W64, len_out, Mem.Plus(obj_ptr, GlintTaArrayLengthOff))
    self.code.enc.MovRR(Width.W64, tmp1, len_out)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, Width.W64, tmp1, 31)
    self.code.enc.TestRR(Width.W64, tmp1, tmp1)
    self.Jcc(Cond.Ne, miss)

    self.code.enc.MovRM(Width.W64, tmp1, Mem.Plus(obj_ptr, GlintTaBufferOff))
    self.GuardObjectCagePtr(tmp1, tmp1, tmp2, miss)

    self.code.enc.MovRM(Width.W32, tmp2, Mem.Plus(tmp1, GlintAbMetaOff))
    self.code.enc.TestRI(Width.W32, tmp2, GlintAbFlagDetached)
    self.Jcc(Cond.Ne, miss)
    self.code.enc.AluRI(AluOp.And, Width.W32, tmp2, GlintAbLenMask)
    self.code.enc.MovRR(Width.W32, tmp3, len_out)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, tmp3, 2)
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, tmp3, tmp2)
    self.Jcc(Cond.A, miss)

    self.code.enc.MovRM(Width.W32, data_ptr, Mem.Plus(tmp1, Trunc[i32](layout.ObjElements)))
    self.code.enc.TestRR(Width.W32, data_ptr, data_ptr)
    self.Jcc(Cond.E, miss)
    self.DecodeCageIndex(data_ptr, data_ptr)
    self.code.enc.MovRM(Width.W32, tmp1, Mem.Plus(data_ptr, Trunc[i32](layout.ObjShapeId)))
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, tmp1, Trunc[i32](layout.ElemsLayoutInt32Store))
    self.Jcc(Cond.Ne, miss)
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, len_out, Mem.Plus(data_ptr, Trunc[i32](layout.ElemsCapacity)))
    self.Jcc(Cond.A, miss)
    self.code.enc.Lea(Width.W64, data_ptr, Mem.Plus(data_ptr, Trunc[i32](layout.ElemsHeaderBytes)))
}

/// Guards that unsigned 32-bit `val` fits in signed Int32 (`<= 0x7FFF_FFFF`), else branches to `miss`.
export Glint.GuardUint32Boxable(mut self, val: Gpr, miss: Label) {
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, val, GlintMaxSmiU32)
    self.Jcc(Cond.A, miss)
}
