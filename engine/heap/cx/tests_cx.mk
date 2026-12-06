// Why: verifies that `Cx` matches its frozen 208-byte ABI offsets and that upward hook structs default and dispatch safely.
// What: tests for `CxSize` and `Off*` layout constants, default flags, `HeapHooks`, `VerifyHooks`, `ChecksHooks`, `AtomicsHooks`, and `PublishHooks`.
// How: asserts field offsets in declaration order against expected byte positions and exercises callback dispatch and unset defaults.

import word

// The number of Cx fields with a size (the zero-size `nosend` marker is not one).
const CxFieldCount: int = 30

test "cx CT1: 208 bytes, every field at its frozen offset, packed in declaration order (L-163, L4-11)" {
    Assert(Layer() == 1 + word.Layer())
    Assert(SizeOf[Cx]() == 208 && AlignOf[Cx]() == 8 && CxSize == 208)
    // Each field in declaration order: its offset const, the offset 11 CT1 freezes, and its width. Each starts where
    // the one before it ends and the last ends at CxSize, so a field moved, resized or padded fails here.
    offs: [CxFieldCount]int = [
        OffCageBase, OffRealm, OffVmSp, OffVmLimit, OffJsDepth, OffJsDepthLimit, OffVmBase, OffExitFp, OffExitPc,
        OffTierBudget, OffSatbCursor, OffAllocTop, OffAllocLimit, OffBarrierState, OffLumenPc, OffCodeTable,
        OffShapeTable, OffLumenFp, OffSatbLimit, OffStackLimit, OffEntryTop, OffPending, OffCollectDue,
        OffReserved168, OffAgentId, OffFlags, OffStress, OffObjectState, OffHooks, OffCode,
    ]
    frozen: [CxFieldCount]int = [
        0, 8, 16, 24, 32, 36, 40, 48, 56, 64, 72, 80, 88, 96, 100, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176,
        180, 184, 188, 192, 200,
    ]
    w64 := SizeOf[u64]()
    w32 := SizeOf[u32]()
    wu := SizeOf[uint]()
    widths: [CxFieldCount]int = [
        w64, wu, w64, w64, w32, w32, wu, wu, wu, wu, wu, wu, wu, w32, w32, wu, wu, w64, wu, w64, wu,
        SizeOf[word.Value](), w64, w64, w32, w32, w32, w32, wu, wu,
    ]
    var at := 0
    for i in 0..CxFieldCount {
        Assert(offs[i] == frozen[i] && offs[i] == at)
        at += widths[i]
    }
    Assert(at == CxSize)
}

TestIndexHook(ctx: uint, block: u32): bool {
    return ctx == 0x1234 && block == 7
}

TestChecksumHook(ctx: uint, shape_id: u32): u64 {
    return Cast[u64](ctx) ^ Cast[u64](shape_id)
}

TestCheckObjectHook(ctx: uint, id: u32): u32 {
    if ctx == 0x5678 && id != 0 {
        return CheckPassed
    }
    return InvariantCode(0x4F, 4)
}

TestCheckShapeHook(ctx: uint, id: u32): u32 {
    if ctx == 0x5678 && id >= 256 {
        return CheckPassed
    }
    return InvariantCode(0x53, 13)
}

TestRecordShapeChecksum(ctx: uint, shape_id: u32, sum: u64) {
    // The test's context word names nothing; the recorder only checks what it is handed.
    // INVARIANT cx-hook-record: the test hands Record exactly these words, so a dispatch that loses one fails here.
    Assert(ctx == 0x9999 && shape_id == 1 && sum == 0x1234_5678)
}

// The heap and verify parts of a hooks block, for the dispatch test.
struct TestHookParts {
    heap: HeapHooks
    verify: VerifyHooks
}

test "cx defaults flags and the heap and verify hooks" {
    var c := NewCx()
    Assert(c.cage_base == 0)
    Assert(c.realm == 0)
    Assert(c.vm_sp == 0)
    Assert(c.vm_limit == 0)
    Assert(c.js_depth == 0)
    Assert(c.js_depth_limit == 0)
    Assert(c.vm_base == 0)
    Assert(c.exit_fp == 0)
    Assert(c.exit_pc == 0)
    Assert(c.tier_budget == 0)
    Assert(c.satb_cursor == 0)
    Assert(c.alloc_top == 0)
    Assert(c.alloc_limit == 0)
    Assert(c.barrier_state == 0)
    Assert(c.lumen_pc == 0)
    Assert(c.code_table == 0)
    Assert(c.shape_table == 0)
    Assert(c.lumen_fp == 0)
    Assert(c.satb_limit == 0)
    Assert(c.stack_limit == 0)
    Assert(c.entry_top == 0)
    Assert(c.pending == word.Undefined)
    Assert(c.collect_due == 0)
    Assert(c.reserved168 == 0)
    Assert(c.agent_id == 0)
    Assert(c.flags == 0)
    Assert(c.stress == 0)
    Assert(c.object_state == 0)
    Assert(c.hooks == 0)
    Assert(c.code == 0)

    Assert(FlagIntegrity == 1)
    Assert(FlagNoCollect == 2)
    Assert(FlagReserved2 == 4)
    Assert(FlagChecking == 8)
    Assert((FlagIntegrity | FlagNoCollect | FlagReserved2 | FlagChecking) == 0xF)
    Assert((FlagIntegrity & FlagNoCollect) == 0)
    Assert((FlagReserved2 & FlagChecking) == 0)

    // The hooks block itself is `oct_heap.trusted`'s (it names the agent's views); its heap and verify parts are here.
    var hb := TestHookParts(
        heap: HeapHooks(ctx: 0, on_index_block: none, run_helpers: none, retire_code: none, trace_c_host: none, describe_cell: none),
        verify: NoVerifyHooks,
    )
    Assert(hb.verify.ctx == 0)
    Assert(hb.verify.shape_checksum.IsNone())
    Assert(hb.verify.check_object.IsNone())
    Assert(hb.verify.check_shape.IsNone())

    // Verify plain-word hooks install and invoke cleanly without unsafe.
    hb.heap.ctx = 0x1234
    hb.heap.on_index_block = some(TestIndexHook)
    hb.verify.ctx = 0x5678
    hb.verify.shape_checksum = some(TestChecksumHook)
    if f := hb.heap.on_index_block {
        Assert(f(hb.heap.ctx, 7))
        Assert(!f(hb.heap.ctx, 8))
    } else {
        Assert(false)
    }
    if g := hb.verify.shape_checksum {
        Assert(g(hb.verify.ctx, 0x00FF) == (0x5678 ^ 0x00FF))
    } else {
        Assert(false)
    }

    // `VerifyHooks` entries dispatch with their context word; an unset entry yields none or passes.
    hb.verify.check_object = some(TestCheckObjectHook)
    if sum := hb.verify.InvokeShapeChecksum(0x00AA) {
        Assert(sum == (0x5678 ^ 0x00AA))
    } else {
        Assert(false)
    }
    Assert(hb.verify.InvokeCheckObject(1) == CheckPassed)
    Assert(hb.verify.InvokeCheckObject(0) == InvariantCode(0x4F, 4))
    hb.verify.check_shape = some(TestCheckShapeHook)
    Assert(hb.verify.InvokeCheckShape(256) == CheckPassed)
    Assert(hb.verify.InvokeCheckShape(7) == InvariantCode(0x53, 13))
    // A failure code names its invariant: 'S' 13 packs to 0x530D and never collides with `CheckPassed`.
    Assert(InvariantCode(0x53, 13) == 0x530D && InvariantCode(0x41, 0) != CheckPassed)
    empty := NoVerifyHooks
    Assert(empty.InvokeShapeChecksum(1).IsNone() && empty.InvokeCheckObject(1) == CheckPassed && empty.InvokeCheckShape(1) == CheckPassed)

    // The S1 recorder receives its context word, the shape id and the checksum; NoChecksHooks records nothing.
    ch := ChecksHooks(ctx: 0x9999, record_shape_checksum: some(TestRecordShapeChecksum))
    ch.Record(1, 0x1234_5678)
    NoChecksHooks.Record(1, 0)

    // `AtomicsHooks` default to `AtomicsTypeError` for wait/notify/waitAsync and mutex/condition hooks and support custom callbacks plus pause flag.
    Assert(NoAtomicsHooks.InvokeWait(1, 0, false, 0, false, 0.0) == AtomicsTypeError)
    nr0 := NoAtomicsHooks.InvokeNotify(1, 0, 1)
    Assert(nr0.status == AtomicsTypeError && nr0.woken == 0)
    wr0 := NoAtomicsHooks.InvokeWaitAsync(1, 0, false, 0, false, 0.0)
    Assert(wr0.status == AtomicsTypeError && wr0.token == 0)
    Assert(!NoAtomicsHooks.pause_flag)
    Assert(NoAtomicsHooks.InvokeMutexLock(10) == AtomicsTypeError)
    Assert(NoAtomicsHooks.InvokeMutexTryLock(10, true, 5.0) == AtomicsTypeError)
    Assert(NoAtomicsHooks.InvokeMutexUnlock(10) == AtomicsTypeError)
    Assert(NoAtomicsHooks.InvokeCondWait(10, 20, false, 0.0) == AtomicsTypeError)
    cnr0 := NoAtomicsHooks.InvokeCondNotify(10, 1)
    Assert(cnr0.status == AtomicsTypeError && cnr0.woken == 0)
    Assert(NoAtomicsHooks.HeldMutexCount() == 0)

    var ah := AtomicsHooks(
        ctx: 0x42,
        wait: some(TestAtomicsWaitHook),
        notify: some(TestAtomicsNotifyHook),
        wait_async: some(TestAtomicsWaitAsyncHook),
        pause_flag: false,
        on_pause: some(TestAtomicsPauseHook),
        mutex_lock: some(TestMutexLockHook),
        mutex_try_lock: some(TestMutexTryLockHook),
        mutex_unlock: some(TestMutexUnlockHook),
        cond_wait: some(TestCondWaitHook),
        cond_notify: some(TestCondNotifyHook),
        mutex_policy: 1,
        held_mutex_inline: [0; 32],
        held_token_seq_inline: [0; 32],
        held_mutex_len: 0,
        held_overflow_count: 0,
        next_token_seq: 1,
        soft_exc_thrown: false,
        unlock_token_proto_pin: 0,
        park_ack_idx: 0,
        park_ack_pin: 0,
    )
    Assert(ah.InvokeWait(3, 8, false, 7, true, 100.0) == AtomicsNotEqual)
    nr1 := ah.InvokeNotify(3, 8, 2)
    Assert(nr1.status == AtomicsOk && nr1.woken == 2)
    wr1 := ah.InvokeWaitAsync(3, 8, true, 9, false, 0.0)
    Assert(wr1.status == AtomicsTimedOut && wr1.token == 0x42)
    ah.SetPauseFlag(true)
    Assert(ah.pause_flag)
    ah.SetPauseFlag(false)
    Assert(!ah.pause_flag)
    Assert(ah.InvokeMutexLock(11) == AtomicsOk)
    Assert(ah.InvokeMutexTryLock(11, true, 250.0) == AtomicsTimedOut)
    Assert(ah.InvokeMutexUnlock(11) == AtomicsOk)
    Assert(ah.InvokeCondWait(12, 11, true, 50.0) == AtomicsOk)
    cnr1 := ah.InvokeCondNotify(12, 4)
    Assert(cnr1.status == AtomicsOk && cnr1.woken == 4)
    Assert(ah.mutex_policy == 1)
    s1 := ah.NextTokenSeq()
    s2 := ah.NextTokenSeq()
    Assert(s1 == 1 && s2 == 2)
    Assert(ah.PushHeldMutexWithSeq(100, s1))
    Assert(ah.PushHeldMutexWithSeq(200, s2))
    Assert(ah.HeldMutexCount() == 2)
    Assert(ah.HeldMutexAt(0) == 100 && ah.HeldMutexAt(1) == 200)
    Assert(ah.HasHeldMutexSeq(100, s1))
    Assert(!ah.RemoveHeldMutexWithSeq(100, s2))
    Assert(ah.RemoveHeldMutexWithSeq(100, s1))
    Assert(!ah.HasHeldMutexSeq(100, s1))
    Assert(!ah.RemoveHeldMutex(100))
    Assert(ah.HeldMutexCount() == 1 && ah.HeldMutexAt(0) == 200)
    Assert(ah.HasHeldMutexSeq(200, s2))
    ah.ClearHeldMutexes()
    Assert(ah.HeldMutexCount() == 0)
}

test "PublishHooks default and dispatch (L6-14)" {
    empty := NoPublishHooks
    Assert(empty.InvokePublishCell(7) == 0)

    ph := PublishHooks(
        ctx: 0x55,
        publish_cell: some(TestPublishCellHook),
    )
    Assert(ph.InvokePublishCell(9) == 0x5E)
    Assert(ph.InvokePublishCell(0) == 0)
}

TestPublishCellHook(ctx: uint, cell_idx: u32): u32 {
    if ctx == 0x55 && cell_idx != 0 {
        return Trunc[u32](ctx) + cell_idx
    }
    return 0
}

TestAtomicsWaitHook(ctx: uint, store_idx: u32, byte_off: u64, is_i64: bool, expected: i64, has_timeout: bool, timeout_ns: f64): u32 {
    if !(ctx == 0x42 && store_idx == 3 && byte_off == 8 && !is_i64 && expected == 7 && has_timeout && timeout_ns == 100.0) {
        return AtomicsExc
    }
    return AtomicsNotEqual
}

TestAtomicsNotifyHook(ctx: uint, store_idx: u32, byte_off: u64, count: u64): AtomicsNotifyResult {
    if !(ctx == 0x42 && store_idx == 3 && byte_off == 8 && count == 2) {
        return AtomicsNotifyResult(status: AtomicsExc, woken: 0)
    }
    return AtomicsNotifyResult(status: AtomicsOk, woken: 2)
}

TestAtomicsWaitAsyncHook(ctx: uint, store_idx: u32, byte_off: u64, is_i64: bool, expected: i64, has_timeout: bool, timeout_ns: f64): AtomicsWaitAsyncResult {
    if !(ctx == 0x42 && store_idx == 3 && byte_off == 8 && is_i64 && expected == 9 && !has_timeout) {
        return AtomicsWaitAsyncResult(status: AtomicsExc, token: 0)
    }
    return AtomicsWaitAsyncResult(status: AtomicsTimedOut, token: u64(ctx))
}

TestAtomicsPauseHook(ctx: uint, spinning: bool) {
    _ = ctx
    _ = spinning
}

TestMutexLockHook(ctx: uint, mutex_idx: u32): u32 {
    if ctx == 0x42 && mutex_idx == 11 {
        return AtomicsOk
    }
    return AtomicsTypeError
}

TestMutexTryLockHook(ctx: uint, mutex_idx: u32, has_timeout: bool, timeout_ns: f64): u32 {
    if ctx == 0x42 && mutex_idx == 11 && has_timeout && timeout_ns == 250.0 {
        return AtomicsTimedOut
    }
    return AtomicsTypeError
}

TestMutexUnlockHook(ctx: uint, mutex_idx: u32): u32 {
    if ctx == 0x42 && mutex_idx == 11 {
        return AtomicsOk
    }
    return AtomicsTypeError
}

TestCondWaitHook(ctx: uint, cond_idx: u32, mutex_idx: u32, has_timeout: bool, timeout_ns: f64): u32 {
    if ctx == 0x42 && cond_idx == 12 && mutex_idx == 11 && has_timeout && timeout_ns == 50.0 {
        return AtomicsOk
    }
    return AtomicsTypeError
}

TestCondNotifyHook(ctx: uint, cond_idx: u32, count: u64): AtomicsNotifyResult {
    if ctx == 0x42 && cond_idx == 12 && count == 4 {
        return AtomicsNotifyResult(status: AtomicsOk, woken: 4)
    }
    return AtomicsNotifyResult(status: AtomicsTypeError, woken: 0)
}
