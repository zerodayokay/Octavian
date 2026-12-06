// Why: Tests `CompileBrandSlotInlineGet` and `CompileBrandSlotInlineSet` offset validation, hash uniqueness, IC ABI compliance, and SATB write-barrier enforcement.
// What: Unit test executing generated Win64 and SysV `BrandSlot` templates in the x86-64 IC emulator.
// How: Verifies rejection of header/unaligned offsets (`< 16`), distinct `op_hash` per offset, object/shape guards, non-ref store enforcement, and bailout when `CxBarrierState` marking bits are active.

import layout
import oct_heap.barrier
import oct_heap.word

test "O11 [B-6]: CompileBrandSlotInlineGet/Set reject Word-1 offsets, distinguish offset hashes, and enforce IC ABI & CT6.2 barrier" (sys: &System) {
    a := sys.arena
    targets := DefaultIcTargets()

    for abi in [IcAbi.Win64, IcAbi.SysV] {
        // 1. Offset validation: reject offset 8 (Word 1) and unaligned offset 18.
        match CompileBrandSlotInlineGet(a, abi, &targets, 8) {
            ok(_) { Assert(false) }
            err(e) { Assert(e.kind == IccErrorKind.BadOffset) }
        }
        match CompileBrandSlotInlineSet(a, abi, &targets, 8) {
            ok(_) { Assert(false) }
            err(e) { Assert(e.kind == IccErrorKind.BadOffset) }
        }
        match CompileBrandSlotInlineGet(a, abi, &targets, 18) {
            ok(_) { Assert(false) }
            err(e) { Assert(e.kind == IccErrorKind.BadOffset) }
        }

        // 2. Distinct member offsets must produce distinct template hashes in TierIcCache.
        get16 := CompileBrandSlotInlineGet(a, abi, &targets, 16).Must()
        get24 := CompileBrandSlotInlineGet(a, abi, &targets, 24).Must()
        set16 := CompileBrandSlotInlineSet(a, abi, &targets, 16).Must()
        set24 := CompileBrandSlotInlineSet(a, abi, &targets, 24).Must()
        Assert(get16.op_hash != get24.op_hash)
        Assert(set16.op_hash != set24.op_hash)
        Assert(get16.op_hash != set16.op_hash)

        // 3. Execute Get & Set through the x86-64 IC emulator using tagged `word.Value` receivers.
        var mem := NewEmuMem()
        obj_idx: u32 = 32
        brand_shape: u32 = 41
        obj_addr := EmuCageBase + u64(obj_idx) * 8
        word1_sentinel: u64 = 0x1122_3344_5566_7788
        mem.WriteU32(obj_addr + Cast[u64](layout.ObjShapeId), brand_shape)
        mem.WriteU64(obj_addr + 8, word1_sentinel)
        mem.WriteU64(obj_addr + 16, word.BoxInt32(1234))
        mem.WriteU64(obj_addr + 24, word.BoxInt32(5678))

        // StubRecord 0 at EmuStubTblBase: StubParams[0] = brand_shape.
        mem.WriteU64(EmuStubTblBase + Cast[u64](layout.StubParams), u64(brand_shape))
        recv_val := word.EncodeObjectUnchecked(obj_idx)

        // Get hit on offset 16 & offset 24.
        g16 := MountAndRun(mut mem, &get16, abi, EmuStubTblBase, [recv_val, 0, 0, 0], false)
        Assert(g16.outcome == EmuOutcome.Hit && g16.rax == word.BoxInt32(1234))
        g24 := MountAndRun(mut mem, &get24, abi, EmuStubTblBase, [recv_val, 0, 0, 0], false)
        Assert(g24.outcome == EmuOutcome.Hit && g24.rax == word.BoxInt32(5678))

        // Get misses: non-object, zero cage index, mismatched shape, and shape_id == 0.
        Assert(MountAndRun(mut mem, &get16, abi, EmuStubTblBase, [word.BoxInt32(7), 0, 0, 0], false).outcome == EmuOutcome.Miss)
        Assert(MountAndRun(mut mem, &get16, abi, EmuStubTblBase, [word.Undefined, 0, 0, 0], false).outcome == EmuOutcome.Miss)
        zero_obj_val: u64 = u64(word.HiObject) << 32
        Assert(MountAndRun(mut mem, &get16, abi, EmuStubTblBase, [zero_obj_val, 0, 0, 0], false).outcome == EmuOutcome.Miss)
        mem.WriteU32(obj_addr + Cast[u64](layout.ObjShapeId), 99)
        Assert(MountAndRun(mut mem, &get16, abi, EmuStubTblBase, [recv_val, 0, 0, 0], false).outcome == EmuOutcome.Miss)
        mem.WriteU32(obj_addr + Cast[u64](layout.ObjShapeId), 0)
        mem.WriteU64(EmuStubTblBase + Cast[u64](layout.StubParams), 0)
        Assert(MountAndRun(mut mem, &get16, abi, EmuStubTblBase, [recv_val, 0, 0, 0], false).outcome == EmuOutcome.Miss)

        // Restore valid shape for Set tests.
        mem.WriteU32(obj_addr + Cast[u64](layout.ObjShapeId), brand_shape)
        mem.WriteU64(EmuStubTblBase + Cast[u64](layout.StubParams), u64(brand_shape))
        mem.WriteU8(EmuCxBase + Cast[u64](layout.CxBarrierState), 0)

        // Set hit on non-ref Int32 value; Word 1 remains untouched.
        s16 := MountAndRun(mut mem, &set16, abi, EmuStubTblBase, [recv_val, word.BoxInt32(4321), 0, 0], false)
        Assert(s16.outcome == EmuOutcome.Hit && s16.rax == word.BoxInt32(4321))
        Assert(mem.ReadU64(obj_addr + 16) == word.BoxInt32(4321))
        Assert(mem.ReadU64(obj_addr + 8) == word1_sentinel)

        // Set miss on SATB marking barrier active (`CxBarrierState != 0`), leaving field untouched.
        mem.WriteU8(EmuCxBase + Cast[u64](layout.CxBarrierState), Trunc[u8](barrier.BarrierStatePrivateMark))
        s_mark := MountAndRun(mut mem, &set16, abi, EmuStubTblBase, [recv_val, word.BoxInt32(9999), 0, 0], false)
        Assert(s_mark.outcome == EmuOutcome.Miss && mem.ReadU64(obj_addr + 16) == word.BoxInt32(4321))
        mem.WriteU8(EmuCxBase + Cast[u64](layout.CxBarrierState), 0)

        // Set miss on heap-ref value, non-object receiver, and zero shape_id.
        Assert(MountAndRun(mut mem, &set16, abi, EmuStubTblBase, [recv_val, recv_val, 0, 0], false).outcome == EmuOutcome.Miss)
        Assert(MountAndRun(mut mem, &set16, abi, EmuStubTblBase, [word.BoxInt32(1), word.BoxInt32(2), 0, 0], false).outcome == EmuOutcome.Miss)
        mem.WriteU32(obj_addr + Cast[u64](layout.ObjShapeId), 0)
        mem.WriteU64(EmuStubTblBase + Cast[u64](layout.StubParams), 0)
        Assert(MountAndRun(mut mem, &set16, abi, EmuStubTblBase, [recv_val, word.BoxInt32(2), 0, 0], false).outcome == EmuOutcome.Miss)
    }
}
