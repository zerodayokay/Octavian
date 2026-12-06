// Why: Lowers each validated `sem.StepOp` in an IC stub sequence to x86-64 machine instructions.
// What: `StubLower.EmitOp` covering all 45 IC guard, shape/brand, prototype walk, property/element load/store, intrinsic, boxing, constant, and tail-call steps.
// How: Branches to `self.miss` on any tag, shape, brand-range, bounds, validity, hole, or pre-store write-barrier failure, keeping mutating operations strictly after all missable steps.

import layout
import oct_heap.word
import oct_object.protector
import masm_x64

StubLower.EmitOp(mut self, op: &StubOp): IccError!void {
    match op.op {
        .GuardInt32 { self.EmitGuardHighTag32(op, word.HiInt32, false) }
        .GuardObject { self.EmitGuardHighTag32(op, word.HiObject, true) }
        .GuardString { self.EmitGuardHighTag32(op, word.HiString, true) }
        .GuardSymbol { self.EmitGuardHighTag32(op, word.HiSymbol, true) }
        .GuardBigInt { self.EmitGuardHighTag32(op, word.HiBigInt, true) }
        .GuardDouble {
            self.LoadArg64(op.args[0], ScratchPrimary)
            self.enc.MovAbs(ScratchAux, DoubleLimitBits)
            self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.Ae, self.miss)
            self.StoreDst64(op.dst, ScratchPrimary)
        }
        .GuardNumber {
            self.LoadArg64(op.args[0], ScratchPrimary)
            self.enc.MovAbs(ScratchAux, NumberLimitBits)
            self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.Ae, self.miss)
            self.StoreDst64(op.dst, ScratchPrimary)
        }
        .GuardUndefined { self.EmitGuardWord64(op, UndefinedBits) }
        .GuardNull { self.EmitGuardWord64(op, NullBits) }
        .GuardTrue {
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            if op.dst != NoStubReg {
                self.enc.MovRI(masm_x64.Width.W32, ScratchPrimary, OneImm32)
                self.StoreDst32(op.dst, ScratchPrimary)
            }
        }
        .GuardFalse {
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
            if op.dst != NoStubReg {
                self.enc.MovRI(masm_x64.Width.W32, ScratchPrimary, ZeroImm32)
                self.StoreDst32(op.dst, ScratchPrimary)
            }
        }
        .GuardNullish {
            ok := self.enc.NewLabel()
            self.LoadArg64(op.args[0], ScratchPrimary)
            self.enc.MovAbs(ScratchAux, UndefinedBits)
            self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.E, ok)
            self.enc.MovAbs(ScratchAux, NullBits)
            self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
            self.enc.Bind(ok)
            self.StoreDst64(op.dst, ScratchPrimary)
        }
        .GuardBool {
            self.LoadArg64(op.args[0], ScratchPrimary)
            self.enc.MovRR(masm_x64.Width.W64, ScratchAux, ScratchPrimary)
            self.enc.MovAbs(ScratchPrimary, FalseBits)
            self.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, ScratchAux, ScratchPrimary)
            self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchAux, OneImm32)
            self.enc.Jcc(masm_x64.Cond.A, self.miss)
            self.StoreDst32(op.dst, ScratchAux)
        }
        .GuardShape {
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.MovRM(
                masm_x64.Width.W32,
                ScratchPrimary,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)),
            )
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.LoadArg64(op.args[1], ScratchAux)
            self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
            if op.dst != NoStubReg {
                self.LoadArg32(op.args[0], ScratchPrimary)
                self.StoreDst32(op.dst, ScratchPrimary)
            }
        }
        .GuardBrandRange {
            // Check ShapeRecord.instance_type in full 64-bit unsigned [lo, hi].
            self.enc.MovRM(masm_x64.Width.W64, ScratchPrimary, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxShapeTable)))
            self.enc.TestRR(masm_x64.Width.W64, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.LoadArg32(op.args[0], ScratchAux)
            self.enc.TestRR(masm_x64.Width.W32, ScratchAux, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, ScratchAux, ShapeTableIndexMask)
            self.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, ScratchAux, ShapeSlotShift)
            self.enc.MovzxRM(
                masm_x64.Width.W32,
                ScratchPrimary,
                masm_x64.Width.W16,
                masm_x64.Mem.Indexed(ScratchPrimary, ScratchAux, masm_x64.Scale.S1, ShapeInstanceTypeDisp),
            )
            // Instance type 0 marks InvalidShapeRecord (freed or uninitialized slot).
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.LoadArg64(op.args[1], ScratchAux)
            self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.B, self.miss)
            self.LoadArg64(op.args[2], ScratchAux)
            self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.A, self.miss)
            if op.dst != NoStubReg {
                self.enc.MovRI(masm_x64.Width.W32, ScratchPrimary, OneImm32)
                self.StoreDst32(op.dst, ScratchPrimary)
            }
        }
        .GuardValid {
            self.enc.MovRM(masm_x64.Width.W64, ScratchPrimary, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxRealm)))
            self.enc.TestRR(masm_x64.Width.W64, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.LoadArg32(op.args[0], ScratchAux)
            self.enc.AluRM(
                masm_x64.AluOp.And,
                masm_x64.Width.W32,
                ScratchAux,
                masm_x64.Mem.Plus(ScratchPrimary, Trunc[i32](layout.RealmCellsMask)),
            )
            self.enc.MovRM(
                masm_x64.Width.W64,
                ScratchPrimary,
                masm_x64.Mem.Plus(ScratchPrimary, Trunc[i32](layout.RealmCellsBase)),
            )
            self.enc.TestRR(masm_x64.Width.W64, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.AluMI(
                masm_x64.AluOp.Cmp,
                masm_x64.Width.W32,
                masm_x64.Mem.Indexed(ScratchPrimary, ScratchAux, masm_x64.Scale.S4, ZeroDisp),
                Trunc[i32](protector.CellValid),
            )
            self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
        }
        .GuardElemsKind {
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.MovzxRM(
                masm_x64.Width.W32,
                ScratchPrimary,
                masm_x64.Width.W8,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ObjAux8)),
            )
            self.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, ScratchPrimary, Aux8ElemsKindMask)
            self.LoadArg32(op.args[1], ScratchAux)
            self.enc.BtRR(masm_x64.Width.W32, ScratchAux, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.Ae, self.miss)
            if op.dst != NoStubReg {
                self.LoadArg32(op.args[0], ScratchPrimary)
                self.StoreDst32(op.dst, ScratchPrimary)
            }
        }
        .GuardInBounds {
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.LoadArg32(op.args[1], ScratchAux)
            self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchPrimary, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.Ae, self.miss)
            self.StoreDst32(op.dst, ScratchPrimary)
        }
        .GuardSame {
            self.LoadArg64(op.args[0], ScratchPrimary)
            self.LoadArg64(op.args[1], ScratchAux)
            self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
        }
        .LoadShape {
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.MovRM(
                masm_x64.Width.W32,
                ScratchPrimary,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)),
            )
            self.StoreDst32(op.dst, ScratchPrimary)
        }
        .LoadProtoOf {
            holder := self.PickProtoHolderReg(op.dst) else {
                fail IccError(kind: IccErrorKind.BadRegister)
            }
            self.LoadArg32(op.args[0], holder)
            self.EmitResolveProtoInHolder(holder, false)
            self.enc.MovRR(masm_x64.Width.W32, ScratchPrimary, holder)
            self.StoreDst32(op.dst, holder)
        }
        .LoadProtoHops {
            holder := self.PickProtoHolderReg(op.dst) else {
                fail IccError(kind: IccErrorKind.BadRegister)
            }
            loop_lbl := self.enc.NewLabel()
            done_lbl := self.enc.NewLabel()
            self.LoadArg64(op.args[1], ScratchAux)
            self.enc.TestRR(masm_x64.Width.W64, ScratchAux, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchAux, MaxProtoHopsImm)
            self.enc.Jcc(masm_x64.Cond.A, self.miss)
            self.LoadArg32(op.args[0], holder)
            self.enc.Bind(loop_lbl)
            self.EmitResolveProtoInHolder(holder, true)
            self.enc.StepR(masm_x64.StepOp.Dec, masm_x64.Width.W32, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.E, done_lbl)
            self.enc.MovRM(
                masm_x64.Width.W32,
                holder,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, holder, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)),
            )
            self.enc.Jmp(loop_lbl)
            self.enc.Bind(done_lbl)
            self.enc.MovRR(masm_x64.Width.W32, ScratchPrimary, holder)
            self.StoreDst32(op.dst, holder)
        }
        .LoadSlot | .LoadMember { self.EmitLoadObjSlot(op, false, MinCellSlotOffImm) }
        .LoadOverflow { self.EmitLoadObjSlot(op, true, MinOverflowSlotOffImm) }
        .LoadElems {
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.MovRM(
                masm_x64.Width.W32,
                ScratchPrimary,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ObjElements)),
            )
            self.StoreDst32(op.dst, ScratchPrimary)
        }
        .LoadLength {
            done_len := self.enc.NewLabel()
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, done_len)
            self.enc.MovRM(
                masm_x64.Width.W32,
                ScratchPrimary,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ElemsLength)),
            )
            self.enc.Bind(done_len)
            self.StoreDst32(op.dst, ScratchPrimary)
        }
        .StrLen16 {
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.MovRM(
                masm_x64.Width.W32,
                ScratchPrimary,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.StrUnits)),
            )
            self.StoreDst32(op.dst, ScratchPrimary)
        }
        .LoadElem {
            // Check non-zero store & AnyStore layout, wrap slot = (ElemsStart + idx) mod 2^32, verify slot < ElemsCapacity, and guard hole.
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.AluMI(
                masm_x64.AluOp.Cmp,
                masm_x64.Width.W32,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)),
                LayoutAnyStoreImm,
            )
            self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
            self.LoadArg32(op.args[1], ScratchAux)
            self.enc.AluRM(
                masm_x64.AluOp.Add,
                masm_x64.Width.W32,
                ScratchAux,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ElemsStart)),
            )
            self.enc.AluRM(
                masm_x64.AluOp.Cmp,
                masm_x64.Width.W32,
                ScratchAux,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ElemsCapacity)),
            )
            self.enc.Jcc(masm_x64.Cond.Ae, self.miss)
            if self.spectre_index_mask {
                self.EmitSpectreMaskElemsSlot(op.args[0], op.args[1])
            }
            self.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.enc.MovRM(
                masm_x64.Width.W64,
                ScratchPrimary,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ElemsHeaderBytes)),
            )
            self.enc.MovAbs(ScratchAux, HoleBits)
            self.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.StoreDst64(op.dst, ScratchPrimary)
        }
        .LoadCodeIndex {
            // Verify receiver is a non-zero closure instance_type (`InstanceFunction..InstanceAsyncGeneratorFunction`) before reading ClosureFunctionIndex.
            self.LoadArg32(op.args[0], ScratchAux)
            self.enc.TestRR(masm_x64.Width.W32, ScratchAux, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.MovRM(
                masm_x64.Width.W32,
                ScratchAux,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchAux, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)),
            )
            self.enc.TestRR(masm_x64.Width.W32, ScratchAux, ScratchAux)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.MovRM(masm_x64.Width.W64, ScratchPrimary, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxShapeTable)))
            self.enc.TestRR(masm_x64.Width.W64, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, ScratchAux, ShapeTableIndexMask)
            self.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, ScratchAux, ShapeSlotShift)
            self.enc.MovzxRM(
                masm_x64.Width.W32,
                ScratchAux,
                masm_x64.Width.W16,
                masm_x64.Mem.Indexed(ScratchPrimary, ScratchAux, masm_x64.Scale.S1, ShapeInstanceTypeDisp),
            )
            self.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W32, ScratchAux, FuncTypeMinImm)
            self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchAux, FuncTypeSpanImm)
            self.enc.Jcc(masm_x64.Cond.A, self.miss)
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.MovRM(
                masm_x64.Width.W32,
                ScratchPrimary,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ClosureFunctionIndex)),
            )
            self.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, ScratchPrimary, DescriptorIndexMaskImm)
            self.StoreDst32(op.dst, ScratchPrimary)
        }
        .StoreSlot | .StoreMember { self.EmitStoreObjSlot(op, false, MinCellSlotOffImm) }
        .StoreOverflow { self.EmitStoreObjSlot(op, true, MinOverflowSlotOffImm) }
        .StoreElem {
            // Check non-zero store & AnyStore layout, run pre-store barrier, and wrap slot = (ElemsStart + idx) mod 2^32 < ElemsCapacity.
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.enc.AluMI(
                masm_x64.AluOp.Cmp,
                masm_x64.Width.W32,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)),
                LayoutAnyStoreImm,
            )
            self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
            self.LoadArg32(op.args[1], ScratchAux)
            self.enc.AluRM(
                masm_x64.AluOp.Add,
                masm_x64.Width.W32,
                ScratchAux,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ElemsStart)),
            )
            self.enc.AluRM(
                masm_x64.AluOp.Cmp,
                masm_x64.Width.W32,
                ScratchAux,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ElemsCapacity)),
            )
            self.enc.Jcc(masm_x64.Cond.Ae, self.miss)
            self.EmitPreStoreBarrierCheck(ScratchPrimary, op.args[2])
            if self.spectre_index_mask {
                self.EmitSpectreMaskElemsSlot(op.args[0], op.args[1])
            } else {
                self.LoadArg32(op.args[1], ScratchAux)
                self.enc.AluRM(
                    masm_x64.AluOp.Add,
                    masm_x64.Width.W32,
                    ScratchAux,
                    masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ElemsStart)),
                )
            }
            self.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.enc.Lea(
                masm_x64.Width.W64,
                ScratchPrimary,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ElemsHeaderBytes)),
            )
            self.LoadArg64(op.args[2], ScratchAux)
            self.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.At(ScratchPrimary), ScratchAux)
            self.enc.MovRR(masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.StoreDst64(op.dst, ScratchPrimary)
        }
        .SetShape {
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.LoadArg32(op.args[1], ScratchAux)
            self.enc.MovMR(
                masm_x64.Width.W32,
                masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)),
                ScratchAux,
            )
            self.StoreDst32(op.dst, ScratchPrimary)
        }
        .Intrinsic {
            self.enc.MovRM(masm_x64.Width.W64, ScratchPrimary, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxRealm)))
            self.enc.TestRR(masm_x64.Width.W64, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.LoadArg64(op.args[0], ScratchAux)
            self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, ScratchAux, IntrinsicCountImm)
            self.enc.Jcc(masm_x64.Cond.Ae, self.miss)
            self.enc.Lea(
                masm_x64.Width.W64,
                ScratchPrimary,
                masm_x64.Mem.Plus(ScratchPrimary, Trunc[i32](layout.RealmIntrinsics)),
            )
            self.enc.MovRM(
                masm_x64.Width.W64,
                ScratchPrimary,
                masm_x64.Mem.Indexed(ScratchPrimary, ScratchAux, masm_x64.Scale.S8, ZeroDisp),
            )
            self.enc.ShiftRI(masm_x64.ShiftOp.Ror, masm_x64.Width.W64, ScratchPrimary, ShiftHighHalf)
            self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchPrimary, Trunc[i32](word.HiObject))
            self.enc.Jcc(masm_x64.Cond.Ne, self.miss)
            self.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, ScratchPrimary, ShiftHighHalf)
            self.enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
            self.enc.Jcc(masm_x64.Cond.E, self.miss)
            self.StoreDst32(op.dst, ScratchPrimary)
        }
        .BoxInt32 {
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.MovAbs(ScratchAux, Int32TagWord)
            self.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.StoreDst64(op.dst, ScratchPrimary)
        }
        .BoxUint32 {
            self.LoadArg32(op.args[0], ScratchPrimary)
            self.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchPrimary, MaxSignedI32)
            self.enc.Jcc(masm_x64.Cond.A, self.miss)
            self.enc.MovAbs(ScratchAux, Int32TagWord)
            self.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W64, ScratchPrimary, ScratchAux)
            self.StoreDst64(op.dst, ScratchPrimary)
        }
        .Undefined {
            self.enc.MovAbs(ScratchPrimary, UndefinedBits)
            self.StoreDst64(op.dst, ScratchPrimary)
        }
        .Null {
            self.enc.MovAbs(ScratchPrimary, NullBits)
            self.StoreDst64(op.dst, ScratchPrimary)
        }
        .TrueVal {
            self.enc.MovAbs(ScratchPrimary, TrueBits)
            self.StoreDst64(op.dst, ScratchPrimary)
        }
        .FalseVal {
            self.enc.MovAbs(ScratchPrimary, FalseBits)
            self.StoreDst64(op.dst, ScratchPrimary)
        }
        .MovVal {
            self.LoadArg64(op.args[0], ScratchPrimary)
            self.StoreDst64(op.dst, ScratchPrimary)
        }
        .ReturnVal {
            self.LoadArg64(op.args[0], ScratchPrimary)
            self.enc.Ret()
            self.has_terminated = true
        }
        .CallJs {
            // Tail jump into SharedStubs IcCallAccessor with closure in r11.
            self.LoadArg64(op.args[0], AccessorTargetReg)
            self.has_terminated = true
        }
        _ {
            fail IccError(kind: IccErrorKind.UnsupportedOp)
        }
    }
}
