// Why: Defines the `StubLower` lowering cursor, ABI register mappings, Spectre elements masking helper, and shared object/prototype/barrier codegen primitives.
// What: `StubLower`, `NewStubLower`, `InputReg`, `StubPhysReg`, `LoadArg64`/`LoadArg32`, `StoreDst64`/`StoreDst32`, `EmitSpectreMaskElemsSlot`, `EmitGuardHighTag32`, `EmitGuardWord64`, `EmitPreStoreBarrierCheck`, `EmitResolveProtoInHolder`, `EmitLoadObjSlot`, and `EmitStoreObjSlot`.
// How: Uses `masm_x64.Enc.NewStub` with non-clobbering ABI scratch registers (`rax`, `r12`, plus `r0..r3` physical regs and `rbp` spill slots `r4..r7`) while routing every layout offset through `oct_jit.layout` constants.

import layout
import oct_exec.ic
import oct_heap.barrier
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import masm_x64
import std.mem

// Named non-literal zero displacement (satisfied for `jit-disp` lint: zero integer literals in disp positions).
const ZeroDisp: i32 = 0

// Byte offset of ShapeRecord.instance_type (0), obtained via mem.OffsetOf.
const ShapeInstanceTypeDisp: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("instance_type"))

// Byte offset of ShapeRecord.prototype (16), obtained via mem.OffsetOf.
const ShapePrototypeDisp: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("prototype"))

// Byte offset of ShapeRecord.realm_subspace (34), obtained via mem.OffsetOf.
const ShapeRealmSubspaceDisp: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("realm_subspace"))

// Bit shift corresponding to ShapeSlotBytes (64 bytes per slot = 1 << 6).
const ShapeSlotShift: u8 = 6

// 2^24 - 1 index mask keeping shape lookups within the 16M ShapeTable reservation.
const ShapeTableIndexMask: i32 = 0x00FF_FFFF

// Low 5 bits of ObjAux8 carry the elements kind tag.
const Aux8ElemsKindMask: i32 = 0x1F

// Upper 32 bits of Int32 tag word shifted into position (`FFF9_0000 << 32`) for `boxInt32`.
const Int32TagWord: i64 = Trunc[i64](u64(word.HiInt32) << 32)

// Signed 64-bit representation of NaN-boxing thresholds and special value words for `MovAbs`.
const DoubleLimitBits: i64 = Trunc[i64](word.DoubleLimit)
const NumberLimitBits: i64 = Trunc[i64](word.NumberLimit)
const UndefinedBits: i64 = Trunc[i64](word.Undefined)
const NullBits: i64 = Trunc[i64](word.Null)
const TrueBits: i64 = Trunc[i64](word.True)
const FalseBits: i64 = Trunc[i64](word.False)
const HoleBits: i64 = Trunc[i64](word.Hole)
const MaxSignedI32: i32 = 0x7FFF_FFFF
const OneImm32: i32 = 1
const ZeroImm32: i32 = 0
const MaxProtoHopsImm: i32 = Trunc[i32](MaxProtoHops)
const FirstStubImm: i32 = Trunc[i32](ic.FirstStub)
const IcStubCodeKindImm: i32 = Trunc[i32](trusted.CodeKindIcStub)
const CodeKindMaskImm: i32 = 0x0F
const DescriptorIndexMaskImm: i32 = Trunc[i32](layout.DescriptorIndexMask)
const MinCellSlotOffImm: i32 = Trunc[i32](layout.CellHeaderBytes)
const MinOverflowSlotOffImm: i32 = Trunc[i32](layout.ObjectHeaderBytes)
const IntrinsicCountImm: i32 = Trunc[i32](realm.IntrinsicCount)
const LayoutAnyStoreImm: i32 = Trunc[i32](elements.LayoutAnyStore)
const FuncTypeMinImm: i32 = Trunc[i32](cell.InstanceFunction)
const FuncTypeSpanImm: i32 = Trunc[i32](cell.InstanceAsyncGeneratorFunction - cell.InstanceFunction)
const IntrinsicProtoHi32Imm: i32 = Trunc[i32](0xFFFF_0000)
const ShiftRefTag: u8 = 48
const ShiftPackHi: u8 = 8
const LowByteMaskImm: i32 = 0xFF
const RefBaseHi16Imm: i32 = Trunc[i32](word.RefBase >> 48)
const RefSpanHi16MinusOneImm: i32 = Trunc[i32]((word.RefSpan >> 48) - 1)

// Precomputed StubParams displacements (24, 32, 40, 48, 56) using layout constants so calls carry zero literals.
const StubParam0Disp: i32 = Trunc[i32](layout.StubParams)
const StubParam1Disp: i32 = Trunc[i32](layout.StubParams + layout.StubParamBytes)
const StubParam2Disp: i32 = Trunc[i32](layout.StubParams + 2 * layout.StubParamBytes)
const StubParam3Disp: i32 = Trunc[i32](layout.StubParams + 3 * layout.StubParamBytes)
const StubParam4Disp: i32 = Trunc[i32](layout.StubParams + 4 * layout.StubParamBytes)

// Named shift constants for Enc.ShiftRI calls.
const ShiftHighHalf: u8 = 32
const ShiftCodeEntry: u8 = Trunc[u8](layout.CodeEntryShift)
const ShiftStubRecord: u8 = Trunc[u8](layout.StubRecordShift)

// Resolves StubParams[idx] displacement without array indexing or integer literals in Mem calls.
StubParamDisp(idx: u8): i32 {
    return match idx {
        0 { StubParam0Disp }
        1 { StubParam1Disp }
        2 { StubParam2Disp }
        3 { StubParam3Disp }
        _ { StubParam4Disp }
    }
}

// Resolves Glint spill slot displacement for stub registers r4..r7 without array indexing or literals.
SpillSlotDisp(reg: u8): i32 {
    return match reg {
        4 { Trunc[i32](layout.GlintStubR4) }
        5 { Trunc[i32](layout.GlintStubR5) }
        6 { Trunc[i32](layout.GlintStubR6) }
        _ { Trunc[i32](layout.GlintStubR7) }
    }
}

// ABI input operand registers, read-only across guards.
// Win64: rcx, rdx, r8, r9; SysV: rdi, rsi, rdx, rcx (r10 carries StubRecord in both).
InputReg(abi: IcAbi, idx: u8): masm_x64.Gpr {
    if abi == IcAbi.Win64 {
        return match idx {
            0 { masm_x64.Gpr.Rcx }
            1 { masm_x64.Gpr.Rdx }
            2 { masm_x64.Gpr.R8 }
            _ { masm_x64.Gpr.R9 }
        }
    }
    return match idx {
        0 { masm_x64.Gpr.Rdi }
        1 { masm_x64.Gpr.Rsi }
        2 { masm_x64.Gpr.Rdx }
        _ { masm_x64.Gpr.Rcx }
    }
}

// Physical GPR for volatile stub registers r0..r3 without colliding with ABI inputs or pinned regs.
// Win64: r13, rsi, rdi, r11; SysV: r8, r9, r11, r13.
StubPhysReg(abi: IcAbi, reg: u8): masm_x64.Gpr {
    if abi == IcAbi.Win64 {
        return match reg {
            0 { masm_x64.Gpr.R13 }
            1 { masm_x64.Gpr.Rsi }
            2 { masm_x64.Gpr.Rdi }
            _ { masm_x64.Gpr.R11 }
        }
    }
    return match reg {
        0 { masm_x64.Gpr.R8 }
        1 { masm_x64.Gpr.R9 }
        2 { masm_x64.Gpr.R11 }
        _ { masm_x64.Gpr.R13 }
    }
}

// Accessor closure target register for IcCallAccessor handoff (r11 on both ABIs).
const AccessorTargetReg: masm_x64.Gpr = masm_x64.Gpr.R11

// Primary scratch & result return register (rax) and secondary non-pinned scratch register (r12).
const ScratchPrimary: masm_x64.Gpr = masm_x64.Gpr.Rax
const ScratchAux: masm_x64.Gpr = masm_x64.Gpr.R12

// Active IC StubRecord base register (`r10` on both Win64 and SysV).
const StubRecordReg: masm_x64.Gpr = masm_x64.Gpr.R10

// Mutable lowering cursor wrapping `masm_x64.Enc.NewStub`.
view struct StubLower {
    enc: masm_x64.Enc
    abi: IcAbi
    miss: masm_x64.Label
    uses_spills: bool
    has_terminated: bool
    live_reg_mask: u8
    spectre_index_mask: bool
}

// Allocates a safe stub-mode encoder (`Enc.NewStub`: zero calls, pinned rbx/rbp/r14/r15/rsp enforced).
NewStubLower(a: &Arena, abi: IcAbi, spectre_index_mask: bool): StubLower from a {
    var enc := masm_x64.Enc.NewStub(a)
    miss := enc.NewLabel()
    return StubLower(
        enc: enc,
        abi: abi,
        miss: miss,
        uses_spills: false,
        has_terminated: false,
        live_reg_mask: 0,
        spectre_index_mask: spectre_index_mask,
    )
}

// Loads a 64-bit StubOpArg into `dst` (must be ScratchPrimary or ScratchAux or a free StubPhysReg).
StubLower.LoadArg64(mut self, arg: StubOpArg, dst: masm_x64.Gpr) {
    match arg.kind {
        .Reg {
            if arg.index < 4 {
                phys := StubPhysReg(self.abi, arg.index)
                if phys != dst {
                    self.enc.MovRR(masm_x64.Width.W64, dst, phys)
                }
            } else {
                self.uses_spills = true
                self.enc.MovRM(masm_x64.Width.W64, dst, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, SpillSlotDisp(arg.index)))
            }
        }
        .Operand {
            src := InputReg(self.abi, arg.index)
            if src != dst {
                self.enc.MovRR(masm_x64.Width.W64, dst, src)
            }
        }
        .Param {
            self.enc.MovRM(masm_x64.Width.W64, dst, masm_x64.Mem.Plus(StubRecordReg, StubParamDisp(arg.index)))
        }
    }
}

// Loads a 32-bit zero-extended StubOpArg into `dst`.
StubLower.LoadArg32(mut self, arg: StubOpArg, dst: masm_x64.Gpr) {
    match arg.kind {
        .Reg {
            if arg.index < 4 {
                self.enc.MovRR(masm_x64.Width.W32, dst, StubPhysReg(self.abi, arg.index))
            } else {
                self.uses_spills = true
                self.enc.MovRM(masm_x64.Width.W32, dst, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, SpillSlotDisp(arg.index)))
            }
        }
        .Operand {
            self.enc.MovRR(masm_x64.Width.W32, dst, InputReg(self.abi, arg.index))
        }
        .Param {
            self.enc.MovRM(masm_x64.Width.W32, dst, masm_x64.Mem.Plus(StubRecordReg, StubParamDisp(arg.index)))
        }
    }
}

// Adds a 32-bit zero-extended StubOpArg into 32-bit register `dst` without modifying input registers.
StubLower.AddArg32(mut self, arg: StubOpArg, dst: masm_x64.Gpr) {
    match arg.kind {
        .Reg {
            if arg.index < 4 {
                self.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W32, dst, StubPhysReg(self.abi, arg.index))
            } else {
                self.uses_spills = true
                self.enc.AluRM(
                    masm_x64.AluOp.Add,
                    masm_x64.Width.W32,
                    dst,
                    masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, SpillSlotDisp(arg.index)),
                )
            }
        }
        .Operand {
            self.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W32, dst, InputReg(self.abi, arg.index))
        }
        .Param {
            self.enc.AluRM(
                masm_x64.AluOp.Add,
                masm_x64.Width.W32,
                dst,
                masm_x64.Mem.Plus(StubRecordReg, StubParamDisp(arg.index)),
            )
        }
    }
}

// Computes branchless Spectre mask `pow2_ceil(ElemsCapacity) - 1` (`0` for `cap <= 1`) using only `ScratchPrimary` (`rax`)
// and `ScratchAux` (`r12`), preserving `rcx` and all ABI input registers, then leaves `ScratchPrimary = elems_idx` and
// `ScratchAux = ((ElemsStart + idx) mod 2^32) & mask` (both 32-bit zero-extended in 64-bit registers).
StubLower.EmitSpectreMaskElemsSlot(mut self, elems_arg: StubOpArg, idx_arg: StubOpArg) {
    // Assumes `ScratchPrimary` currently holds `elems_idx`.
    self.enc.MovRM(
        masm_x64.Width.W32,
        ScratchPrimary,
        masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ElemsCapacity)),
    )
    self.enc.MovRR(masm_x64.Width.W32, ScratchAux, ScratchPrimary)
    self.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W32, ScratchAux, OneImm32)
    shifts: [5]u8 = [1, 2, 4, 8, 16]
    for s in shifts {
        self.enc.MovRR(masm_x64.Width.W32, ScratchPrimary, ScratchAux)
        self.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, ScratchPrimary, s)
        self.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, ScratchAux, ScratchPrimary)
    }
    self.LoadArg32(elems_arg, ScratchPrimary)
    self.enc.MovRM(
        masm_x64.Width.W32,
        ScratchPrimary,
        masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ElemsCapacity)),
    )
    self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchPrimary, OneImm32)
    self.enc.SetccR(masm_x64.Cond.A, ScratchPrimary)
    self.enc.MovzxRR(masm_x64.Width.W32, ScratchPrimary, masm_x64.Width.W8, ScratchPrimary)
    self.enc.UnaryR(masm_x64.UnOp.Neg, masm_x64.Width.W32, ScratchPrimary)
    self.enc.AluRR(masm_x64.AluOp.And, masm_x64.Width.W32, ScratchAux, ScratchPrimary)
    self.LoadArg32(elems_arg, ScratchPrimary)
    self.enc.MovRM(
        masm_x64.Width.W32,
        ScratchPrimary,
        masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ElemsStart)),
    )
    self.AddArg32(idx_arg, ScratchPrimary)
    self.enc.AluRR(masm_x64.AluOp.And, masm_x64.Width.W32, ScratchPrimary, ScratchAux)
    self.enc.MovRR(masm_x64.Width.W32, ScratchAux, ScratchPrimary)
    self.LoadArg32(elems_arg, ScratchPrimary)
}

// Writes `src` into `dst_reg` when `dst_reg != NoStubReg`, tracking spill usage and liveness.
StubLower.StoreDst64(mut self, dst_reg: u8, src: masm_x64.Gpr) {
    if dst_reg == NoStubReg {
        return
    }
    self.live_reg_mask |= 1 << dst_reg
    if dst_reg < 4 {
        phys := StubPhysReg(self.abi, dst_reg)
        if phys != src {
            self.enc.MovRR(masm_x64.Width.W64, phys, src)
        }
    } else {
        self.uses_spills = true
        self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, SpillSlotDisp(dst_reg)), src)
    }
}

// Writes 32-bit zero-extended `src` into `dst_reg` when `dst_reg != NoStubReg`.
StubLower.StoreDst32(mut self, dst_reg: u8, src: masm_x64.Gpr) {
    if dst_reg == NoStubReg {
        return
    }
    self.live_reg_mask |= 1 << dst_reg
    if dst_reg < 4 {
        self.enc.MovRR(masm_x64.Width.W32, StubPhysReg(self.abi, dst_reg), src)
    } else {
        self.uses_spills = true
        self.enc.MovRR(masm_x64.Width.W32, ScratchPrimary, src)
        self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, SpillSlotDisp(dst_reg)), ScratchPrimary)
    }
}

// Picks a physical scratch register in `r0..r3` not clobbering any active reg or `dst_reg`, for proto walks.
StubLower.PickProtoHolderReg(&self, dst_reg: u8): ?masm_x64.Gpr {
    if dst_reg < 4 {
        return some(StubPhysReg(self.abi, dst_reg))
    }
    for r in 0..4 {
        bit := u8(1) << Trunc[u8](r)
        if (self.live_reg_mask & bit) == 0 {
            return some(StubPhysReg(self.abi, Trunc[u8](r)))
        }
    }
    return none
}

// Emits an upper-32-bit tag check (`w >> 32 == hi`) and extracts the 32-bit payload/cage index.
// When `reject_zero` is true (heap references), index 0 misses cleanly instead of hitting NullRegion.
StubLower.EmitGuardHighTag32(mut self, op: &StubOp, hi: u32, reject_zero: bool) {
    self.LoadArg64(op.args[0], ScratchPrimary)
    self.enc.MovRR(masm_x64.Width.W64, ScratchAux, ScratchPrimary)
    self.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, ScratchAux, ShiftHighHalf)
    self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchAux, Trunc[i32](hi))
    self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
    self.enc.MovRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
    if reject_zero {
        self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
        self.enc.Jcc(masm_x64.Cond.E, self.miss)
    }
    self.StoreDst32(op.dst, ScratchPrimary)
}

// Emits an exact 64-bit special word guard (`cmp src, imm64; jne miss`).
StubLower.EmitGuardWord64(mut self, op: &StubOp, expected_bits: i64) {
    self.LoadArg64(op.args[0], ScratchPrimary)
    self.enc.MovAbs(ScratchAux, expected_bits)
    self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
    self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
    self.StoreDst64(op.dst, ScratchPrimary)
}

// Emits a non-calling SATB/generational pre-store barrier check preserving `cell_reg`:
// bails to `self.miss` before writing if GC marking is active or if storing a heap ref into a GcBarrier cell.
StubLower.EmitPreStoreBarrierCheck(mut self, cell_reg: masm_x64.Gpr, val_arg: StubOpArg) {
    skip_gc := self.enc.NewLabel()
    self.enc.TestMI(
        masm_x64.Width.W8,
        masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxBarrierState)),
        Trunc[i32](barrier.BarrierStateMarkingMask),
    )
    self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
    self.LoadArg64(val_arg, ScratchAux)
    self.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, ScratchAux, ShiftRefTag)
    self.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W32, ScratchAux, RefBaseHi16Imm)
    self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchAux, RefSpanHi16MinusOneImm)
    self.enc.Jcc(masm_x64.Cond.A, skip_gc)
    self.enc.TestMI(
        masm_x64.Width.W8,
        masm_x64.Mem.Indexed(masm_x64.Gpr.R14, cell_reg, masm_x64.Scale.S8, Trunc[i32](layout.ObjGc)),
        Trunc[i32](cage.GcBarrier),
    )
    self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
    self.enc.Bind(skip_gc)
}

// Resolves `ShapeRecord.prototype` for 32-bit `shape_id` in `holder` (HiObject or EncodeIntrinsicProto via CxRealm),
// replacing `holder` with the resolved non-zero prototype object cage index or jumping to `self.miss`.
// When `keep_r12_hops` is true, packs `(hops << 8) | intr_id` across realm lookup to preserve low-byte hop count.
StubLower.EmitResolveProtoInHolder(mut self, holder: masm_x64.Gpr, keep_r12_hops: bool) {
    is_obj := self.enc.NewLabel()
    self.enc.TestRR(masm_x64.Width.W32, holder, holder)
    self.enc.Jcc(masm_x64.Cond.E, self.miss)
    self.enc.MovRM(masm_x64.Width.W64, ScratchPrimary, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxShapeTable)))
    self.enc.TestRR(masm_x64.Width.W64, ScratchPrimary, ScratchPrimary)
    self.enc.Jcc(masm_x64.Cond.E, self.miss)
    self.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, holder, ShapeTableIndexMask)
    self.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, holder, ShapeSlotShift)
    self.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, holder, ScratchPrimary)
    self.enc.MovRM(
        masm_x64.Width.W64,
        ScratchPrimary,
        masm_x64.Mem.Plus(holder, ShapePrototypeDisp),
    )
    self.enc.ShiftRI(masm_x64.ShiftOp.Ror, masm_x64.Width.W64, ScratchPrimary, ShiftHighHalf)
    self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchPrimary, Trunc[i32](word.HiObject))
    self.enc.Jcc(masm_x64.Cond.E, is_obj)
    self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchPrimary, IntrinsicProtoHi32Imm)
    self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
    self.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, ScratchPrimary, ShiftHighHalf)
    self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchPrimary, IntrinsicCountImm)
    self.enc.Jcc(masm_x64.Cond.Ae, self.miss)
    if keep_r12_hops {
        self.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, ScratchAux, ShiftPackHi)
        self.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, ScratchAux, ScratchPrimary)
    } else {
        self.enc.MovRR(masm_x64.Width.W32, ScratchAux, ScratchPrimary)
    }
    self.enc.MovzxRM(
        masm_x64.Width.W32,
        ScratchPrimary,
        masm_x64.Width.W16,
        masm_x64.Mem.Plus(holder, ShapeRealmSubspaceDisp),
    )
    self.enc.MovRM(masm_x64.Width.W64, holder, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxRealm)))
    self.enc.TestRR(masm_x64.Width.W64, holder, holder)
    self.enc.Jcc(masm_x64.Cond.E, self.miss)
    self.enc.AluRM(
        masm_x64.AluOp.And,
        masm_x64.Width.W32,
        ScratchPrimary,
        masm_x64.Mem.Plus(holder, Trunc[i32](layout.RealmSubspaceMask)),
    )
    self.enc.MovRM(
        masm_x64.Width.W64,
        holder,
        masm_x64.Mem.Plus(holder, Trunc[i32](layout.RealmSubspaceBase)),
    )
    self.enc.TestRR(masm_x64.Width.W64, holder, holder)
    self.enc.Jcc(masm_x64.Cond.E, self.miss)
    self.enc.MovRM(
        masm_x64.Width.W64,
        holder,
        masm_x64.Mem.Indexed(holder, ScratchPrimary, masm_x64.Scale.S8, ZeroDisp),
    )
    self.enc.TestRR(masm_x64.Width.W64, holder, holder)
    self.enc.Jcc(masm_x64.Cond.E, self.miss)
    self.enc.MovRR(masm_x64.Width.W32, ScratchPrimary, ScratchAux)
    if keep_r12_hops {
        self.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, ScratchPrimary, LowByteMaskImm)
        self.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, ScratchAux, ShiftPackHi)
    }
    self.enc.MovRM(
        masm_x64.Width.W64,
        ScratchPrimary,
        masm_x64.Mem.Indexed(holder, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.RealmIntrinsics)),
    )
    self.enc.ShiftRI(masm_x64.ShiftOp.Ror, masm_x64.Width.W64, ScratchPrimary, ShiftHighHalf)
    self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchPrimary, Trunc[i32](word.HiObject))
    self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
    self.enc.Bind(is_obj)
    self.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, ScratchPrimary, ShiftHighHalf)
    self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
    self.enc.Jcc(masm_x64.Cond.E, self.miss)
    self.enc.MovRR(masm_x64.Width.W32, holder, ScratchPrimary)
}

// Loads a value slot at 64-bit validated byte offset `args[1]` (`>= min_off` and `<= MaxSignedI32`),
// dereferencing `ObjOverflow` first when `is_overflow` is true.
StubLower.EmitLoadObjSlot(mut self, op: &StubOp, is_overflow: bool, min_off: i32) {
    self.LoadArg64(op.args[1], ScratchAux)
    self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchAux, min_off)
    self.enc.Jcc(masm_x64.Cond.B, self.miss)
    self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchAux, MaxSignedI32)
    self.enc.Jcc(masm_x64.Cond.A, self.miss)
    self.LoadArg32(op.args[0], ScratchPrimary)
    self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
    self.enc.Jcc(masm_x64.Cond.E, self.miss)
    if is_overflow {
        self.enc.MovRM(
            masm_x64.Width.W32,
            ScratchPrimary,
            masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ObjOverflow)),
        )
        self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
        self.enc.Jcc(masm_x64.Cond.E, self.miss)
    }
    self.enc.Lea(
        masm_x64.Width.W64,
        ScratchPrimary,
        masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, ZeroDisp),
    )
    self.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
    self.enc.MovRM(masm_x64.Width.W64, ScratchPrimary, masm_x64.Mem.At(ScratchPrimary))
    self.StoreDst64(op.dst, ScratchPrimary)
}

// Barriered store of `args[2]` at 64-bit validated byte offset `args[1]` (`>= min_off` and `<= MaxSignedI32`),
// dereferencing `ObjOverflow` first when `is_overflow` is true.
StubLower.EmitStoreObjSlot(mut self, op: &StubOp, is_overflow: bool, min_off: i32) {
    self.LoadArg64(op.args[1], ScratchAux)
    self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchAux, min_off)
    self.enc.Jcc(masm_x64.Cond.B, self.miss)
    self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchAux, MaxSignedI32)
    self.enc.Jcc(masm_x64.Cond.A, self.miss)
    self.LoadArg32(op.args[0], ScratchPrimary)
    self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
    self.enc.Jcc(masm_x64.Cond.E, self.miss)
    if is_overflow {
        self.enc.MovRM(
            masm_x64.Width.W32,
            ScratchPrimary,
            masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ObjOverflow)),
        )
        self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
        self.enc.Jcc(masm_x64.Cond.E, self.miss)
    }
    self.EmitPreStoreBarrierCheck(ScratchPrimary, op.args[2])
    self.enc.Lea(
        masm_x64.Width.W64,
        ScratchPrimary,
        masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, ZeroDisp),
    )
    self.LoadArg32(op.args[1], ScratchAux)
    self.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
    self.LoadArg64(op.args[2], ScratchAux)
    self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.At(ScratchPrimary), ScratchAux)
    self.enc.MovRR(masm_x64.Width.W64, ScratchPrimary, ScratchAux)
    self.StoreDst64(op.dst, ScratchPrimary)
}

// Lowers a single validated StubOp into x86-64 machine instructions on `self.enc`.
