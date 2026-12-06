// Why: legacy CodeTable entry layouts, adapter patching, tier updates, block hooks, index bounds, and reservation lifecycle must hold across growth and retirement.
// What: unit tests covering CodeTableEntry bit packing, Ray/Native addr=0 initialization, PatchAdapters, block-hook rollback, and CodeObjectReservation validation.
// How: verifies entry offsets and masks, exercises growth across page boundaries, and checks reservation cancellation and foreign-table rejection.

import oct_platform.vm
import std.mem

test "code table entry layout SizeOf OffsetOf and kind packing" {
    Assert(SizeOf[CodeTableEntry]() == 16)
    Assert(CodeTableEntrySize == 16)
    Assert(OffCodeKindWord == 0)
    Assert(OffCodeAddr == 8)
    Assert(mem.OffsetOf[CodeTableEntry]("kind_word") == 0)
    Assert(mem.OffsetOf[CodeTableEntry]("addr") == 8)

    Assert(FreeCodeEntry.IsFree())
    Assert(!FreeCodeEntry.IsFunction())
    Assert(!FreeCodeEntry.IsCodeObject())
    Assert(FreeCodeEntry.EntryAddr() == 0)

    // Verify all 16 4-bit kind values partition cleanly into Free, Function, and CodeObject.
    Assert(IsFreeCodeKind(CodeKindFree))
    Assert(IsFunctionCodeKind(CodeKindRay))
    Assert(IsFunctionCodeKind(CodeKindNative))
    Assert(IsFunctionCodeKind(CodeKindFnGlint))
    Assert(IsFunctionCodeKind(CodeKindFnHeliosO1))
    Assert(IsFunctionCodeKind(CodeKindFnHeliosO2))
    Assert(IsFunctionCodeKind(CodeKindFnWasm))
    Assert(!IsCodeObjectKind(CodeKindRay))
    Assert(!IsCodeObjectKind(CodeKindFnWasm))

    Assert(IsCodeObjectKind(CodeKindGlintFn))
    Assert(IsCodeObjectKind(CodeKindHeliosFn))
    Assert(IsCodeObjectKind(CodeKindHeliosOsr))
    Assert(IsCodeObjectKind(CodeKindIcStub))
    Assert(IsCodeObjectKind(CodeKindEntryStub))
    Assert(IsCodeObjectKind(CodeKindExitContinuation))
    Assert(IsCodeObjectKind(CodeKindSharedStubs))
    Assert(IsCodeObjectKind(CodeKindRegex))
    Assert(IsCodeObjectKind(CodeKindWasmFn))
    Assert(!IsFunctionCodeKind(CodeKindGlintFn))
    Assert(!IsFunctionCodeKind(CodeKindWasmFn))

    // Pack and unpack max code_index (28-bit), arity A (16-bit), and regs R (16-bit).
    e := MakeFunctionEntry(CodeKindFnHeliosO2, 0x0000_7FF0_1234_5600, 0x0ABC_DEF1, 17, 513)
    Assert(e.Kind() == CodeKindFnHeliosO2)
    Assert(e.IsFunction())
    Assert(!e.IsCodeObject())
    Assert(e.CodeIndex() == 0x0ABC_DEF1)
    Assert(e.Arity() == 17)
    Assert(e.Regs() == 513)
    Assert(e.EntryAddr() == 0x0000_7FF0_1234_5600)
}

test "code table Ray and Native addr=0 entries, adapter patching, tier updates, J8 validation, and C2 uncommitted-page masking" {
    var ct := CodeTable.New(1024, 16) else {
        Assert(false)
        return
    }
    defer ct.Release()

    // Allocate Ray-kind and Native-kind entries with addr == 0.
    ray_idx := ct.AllocRayFunction(3, 8) else {
        Assert(false)
        return
    }
    nat_idx := ct.AllocNativeFunction() else {
        Assert(false)
        return
    }
    obj_idx := ct.AllocCodeObject(CodeKindGlintFn, 0x1000_2000) else {
        Assert(false)
        return
    }
    Assert(ray_idx == 0 && nat_idx == 1 && obj_idx == 2)

    // J8 validation: JIT function kinds reject addr == 0; code_index > 2^28 - 1 rejected; GetByKind(CodeKindFree) returns none.
    var bad_jit_zero := false
    _ = ct.AllocFunction(CodeKindFnGlint, 0, obj_idx, 1, 2) else { bad_jit_zero = true }
    Assert(bad_jit_zero)
    var bad_code_idx := false
    _ = ct.AllocFunction(CodeKindRay, 0, 0x1000_0000, 1, 2) else { bad_code_idx = true }
    Assert(bad_code_idx)
    Assert(!ct.UpdateFunctionTier(ray_idx, CodeKindFnHeliosO1, 0, obj_idx))
    Assert(!ct.UpdateFunctionTier(ray_idx, CodeKindFnHeliosO1, 0x1000_3000, 0x1000_0000))
    if free_hit := ct.GetByKind(7, CodeKindFree) {
        _ = free_hit
        Assert(false)
    }

    if r := ct.GetFunction(ray_idx) {
        Assert(r.Kind() == CodeKindRay)
        Assert(r.EntryAddr() == 0)
        Assert(r.Arity() == 3 && r.Regs() == 8)
    } else {
        Assert(false)
    }

    if n := ct.GetFunction(nat_idx) {
        Assert(n.Kind() == CodeKindNative)
        Assert(n.EntryAddr() == 0)
        Assert(n.Arity() == 0 && n.Regs() == 0)
    } else {
        Assert(false)
    }

    // CT8.1 / C2: GetFunction rejects a code-object index; GetCodeObject rejects a function index.
    if bad := ct.GetFunction(obj_idx) {
        _ = bad
        Assert(false)
    }
    if bad := ct.GetCodeObject(ray_idx) {
        _ = bad
        Assert(false)
    }
    if co := ct.GetCodeObject(obj_idx) {
        Assert(co.Kind() == CodeKindGlintFn && co.EntryAddr() == 0x1000_2000 && co.CodeIndex() == obj_idx)
    } else {
        Assert(false)
    }

    // Entry 512 lies in an uncommitted page (512 * 16 = 8192 >= 4096).
    // Corrupted indices pointing into uncommitted space mask via TrustedTable.Get without touching or committing it.
    if vm.QuerySupported() {
        q_before := ct.table.QueryPage(512)
        Assert(q_before.ok && q_before.is_reserved && !q_before.is_committed)
    }
    if r_corrupt := ct.GetFunction(512 +% ray_idx) {
        Assert(r_corrupt.Kind() == CodeKindRay && r_corrupt.Arity() == 3 && r_corrupt.Regs() == 8)
    } else {
        Assert(false)
    }
    if r_corrupt2 := ct.GetFunction(ray_idx | 0xFFFF_0000) {
        Assert(r_corrupt2.Kind() == CodeKindRay && r_corrupt2.Arity() == 3 && r_corrupt2.Regs() == 8)
    } else {
        Assert(false)
    }
    if bad := ct.GetFunction(512 +% obj_idx) {
        _ = bad
        Assert(false)
    }
    if co_corrupt := ct.GetCodeObject(512 +% obj_idx) {
        Assert(co_corrupt.Kind() == CodeKindGlintFn && co_corrupt.EntryAddr() == 0x1000_2000)
    } else {
        Assert(false)
    }
    if bad := ct.GetFunction(0xFFFF_FFF0 +% 7) {
        _ = bad
        Assert(false)
    }
    if bad := ct.GetCodeObject(0xFFFF_FFF0 +% 7) {
        _ = bad
        Assert(false)
    }
    if vm.QuerySupported() {
        q_after := ct.table.QueryPage(512)
        Assert(q_after.ok && q_after.is_reserved && !q_after.is_committed)
    }

    // First JIT install patches existing addr==0 Ray/Native entries with EnterRay / EnterNative.
    patched := ct.PatchAdapters(0x2000_0100, 0x2000_0200)
    Assert(patched == 2)
    if r2 := ct.GetFunction(ray_idx) {
        Assert(r2.EntryAddr() == 0x2000_0100 && r2.Arity() == 3 && r2.Regs() == 8)
    } else {
        Assert(false)
    }
    if n2 := ct.GetFunction(nat_idx) {
        Assert(n2.EntryAddr() == 0x2000_0200)
    } else {
        Assert(false)
    }

    // Entries allocated after first install receive the adapter address immediately at creation.
    ray_after := ct.AllocRayFunction(2, 5) else {
        Assert(false)
        return
    }
    if ra := ct.GetFunction(ray_after) {
        Assert(ra.Kind() == CodeKindRay && ra.EntryAddr() == 0x2000_0100 && ra.Arity() == 2 && ra.Regs() == 5)
    } else {
        Assert(false)
    }

    // Tiering up updates kind, addr, and code_index while preserving A and R.
    Assert(ct.UpdateFunctionTier(ray_idx, CodeKindFnGlint, 0x1000_2000, obj_idx))
    if r3 := ct.GetFunction(ray_idx) {
        Assert(r3.Kind() == CodeKindFnGlint && r3.EntryAddr() == 0x1000_2000 && r3.CodeIndex() == obj_idx)
        Assert(r3.Arity() == 3 && r3.Regs() == 8)
    } else {
        Assert(false)
    }

    // Freeing writes FreeCodeEntry so subsequent GetCodeObject returns none (SX8 rule 5).
    Assert(ct.FreeEntry(obj_idx))
    if bad := ct.GetCodeObject(obj_idx) {
        _ = bad
        Assert(false)
    }
    Assert(ct.GetRaw(obj_idx).IsFree())
}

TestBlockHookLimit2(ctx: uint, block_id: u32): bool {
    _ = ctx
    return block_id < 2
}

TestBlockHookAllow(ctx: uint, block_id: u32): bool {
    _ = ctx
    return block_id < 100
}

test "code table growth, registered block hook across allocators, and hook failure rollback" {
    var ct := CodeTable.New(64, 8) else {
        Assert(false)
        return
    }
    defer ct.Release()

    Assert(ct.CommittedLen() == 8 && ct.MaxLen() == 64)
    Assert(ct.CommittedBlocks() == 0)

    // Register a cluster block hook that permits blocks 0 and 1, failing on block 2 (index 16).
    ct.SetBlockHook(some(TestBlockHookLimit2), 0xBEEF)

    var i: u32 = 0
    for i < 16 {
        idx := if (i & 1) == 0 {
            ct.AllocRayFunction(Trunc[u16](i), Trunc[u16](i +% 2)) else {
                Assert(false)
                return
            }
        } else {
            ct.AllocNativeFunction() else {
                Assert(false)
                return
            }
        }
        Assert(idx == i)
        i = i +% 1
    }
    Assert(ct.CommittedLen() == 16)
    Assert(ct.CommittedBlocks() == 2)
    Assert(ct.AllocatedCount() == 16)

    // Crossing into block 2 fails cleanly with OutOfMemory without advancing AllocatedCount or CommittedBlocks.
    var hook_failed := false
    _ = ct.ReserveCodeObject(CodeKindGlintFn) else { hook_failed = true }
    Assert(hook_failed)
    Assert(ct.CommittedBlocks() == 2)
    Assert(ct.AllocatedCount() == 16)

    // Replace with permitting hook and allocate through block 2 (indices 16..19).
    ct.SetBlockHook(some(TestBlockHookAllow), 0xABCD)
    r := ct.ReserveCodeObject(CodeKindGlintFn).Must()
    Assert(r.Index() == i && ct.GetCodeObject(i).IsNone())
    i += 1
    for i < 20 {
        idx := ct.AllocFunctionWithHook(
            CodeKindRay,
            0,
            0,
            Trunc[u16](i),
            Trunc[u16](i +% 2),
            none,
            0,
        ) else {
            Assert(false)
            return
        }
        Assert(idx == i)
        i = i +% 1
    }
    Assert(ct.CommittedLen() == 32)
    Assert(ct.CommittedBlocks() == 3)
    Assert(ct.AllocatedCount() == 20)

    if last := ct.GetFunction(19) {
        Assert(last.Arity() == 19 && last.Regs() == 21)
    } else {
        Assert(false)
    }
}

test "CT8.8 reservations stay free to readers and reject foreign, invalid, retired and consumed tokens" {
    var ct := CodeTable.New(8, 2).Must()
    defer ct.Release()
    var other := CodeTable.New(8, 2).Must()
    defer other.Release()
    f := ct.AllocNativeFunction().Must()
    _ = other.AllocNativeFunction().Must()
    r := ct.ReserveCodeObject(CodeKindGlintFn).Must()
    s := other.ReserveCodeObject(CodeKindGlintFn).Must()
    i := r.Index()
    Assert(i == s.Index() && f != i)
    Assert(ct.GetRaw(i).kind_word == 0 && ct.GetRaw(i).addr == 0)
    Assert(ct.GetCodeObject(i).IsNone() && ct.GetFunction(i).IsNone() && ct.GetByKind(i, CodeKindGlintFn).IsNone())
    Assert(!ct.FreeEntry(i) && !ct.PublishReservedCodeObject(r, 0))
    Assert(!ct.HasCodeObjectReservation(s, CodeKindGlintFn) && !ct.HasCodeObjectReservation(r, CodeKindHeliosFn))
    Assert(!ct.CancelCodeObjectReservation(s) && !ct.PublishReservedCodeObject(s, 0x1000))

    bad := CodeObjectReservation(owner: r.owner, index: i + ct.CommittedLen(), kind: r.kind)
    Assert(!ct.HasCodeObjectReservation(bad, CodeKindGlintFn) && !ct.CancelCodeObjectReservation(bad))
    var refused := false
    _ = ct.ReserveCodeObject(CodeKindRay) else { refused = true }
    Assert(refused && ct.AllocatedCount() == i + 1)

    Assert(ct.PublishReservedCodeObject(r, 0x1000) && !ct.PublishReservedCodeObject(r, 0x2000))
    Assert(ct.GetCodeObject(i).Must().EntryAddr() == 0x1000)
    Assert(!ct.CancelCodeObjectReservation(r))
    Assert(ct.FreeEntry(i) && ct.GetCodeObject(i).IsNone())
    Assert(!ct.PublishReservedCodeObject(r, 0x1000))
    next := ct.ReserveCodeObject(CodeKindGlintFn).Must()
    Assert(next.Index() > i && ct.CancelCodeObjectReservation(next) && !ct.CancelCodeObjectReservation(next))
}
