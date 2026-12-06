// Why: Verifies `Atomics.Mutex`, `Atomics.Condition`, `UnlockToken` disarming/`Symbol.dispose`, `[[CanBlock]]` enforcement, and `SharedStruct`/`SharedArray` integration.
// What: `McBody` and the `Atomics.Mutex`/`Atomics.Condition` test block covering locking, condition waits, `UnlockToken`, `[[CanBlock]]`, and hooks.
// How: Exercises fast-path lock/unlock, `UnlockToken` one-shot semantics, `[[CanBlock]] == false` `TypeError` refusal, `experimental_structs` gating, and hook dispatch.

import builtins.buffer
import builtins.typedarray
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object_bigint = oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_platform.vm
import runtime

MockHookMutexLockOk(ctx: uint, mutex_idx: u32): u32 {
    _ = ctx
    _ = mutex_idx
    return cx.AtomicsOk
}

MockHookMutexTryTimedOut(ctx: uint, mutex_idx: u32, has_timeout: bool, timeout_ns: f64): u32 {
    _ = ctx
    _ = mutex_idx
    _ = has_timeout
    _ = timeout_ns
    return cx.AtomicsTimedOut
}

MockHookMutexUnlockOk(ctx: uint, mutex_idx: u32): u32 {
    _ = ctx
    _ = mutex_idx
    return cx.AtomicsOk
}

MockHookCondWaitTrue(ctx: uint, cond_idx: u32, mutex_idx: u32, has_timeout: bool, timeout_ns: f64): u32 {
    _ = ctx
    _ = cond_idx
    _ = mutex_idx
    _ = has_timeout
    _ = timeout_ns
    return cx.AtomicsOk
}

MockHookCondNotifyThree(ctx: uint, cond_idx: u32, count: u64): cx.AtomicsNotifyResult {
    _ = ctx
    _ = cond_idx
    _ = count
    return cx.AtomicsNotifyResult(status: cx.AtomicsOk, woken: 3)
}

type McBody = fn(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks): void

view struct McRun {
    body: McBody
    sys: &System
    ck: string.Checks
}

WithEnvMc(sys: &System, body: McBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := McRun(body: body, sys: sys, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, EnvOnHeapMc, mut run)
    return run.ck.AllHeld()
}

EnvOnHeapMc(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut McRun): string.HeapError!void {
    _ = input
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 262_144)
    defer {
        _ = talloc.Release()
    }
    s.agent_cx.agent_id = TestAgent
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, TestAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, TestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.NewWithStores(a, &ss, none, 1, 0, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TestSecret, s.c, 256)
    defer r1.Release()
    r1.SetSharedMemory(true)
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    var fns := List[runtime.NativeFn].New(a)
    for n in Natives {
        try fns.Push(n.call)
    }
    for tn in typedarray.Natives {
        try fns.Push(tn.call)
    }
    for bn in buffer.Natives {
        try fns.Push(bn.call)
    }
    for f in Callbacks {
        try fns.Push(f)
    }
    mc_offset := Trunc[u32](Cast[u64](fns.Len()))
    for mc in [
        AtomicsMutexConstructor,
        AtomicsMutexLock,
        AtomicsMutexLockIfAvailable,
        AtomicsMutexUnlock,
        AtomicsUnlockTokenUnlock,
        AtomicsConditionConstructor,
        AtomicsConditionWait,
        AtomicsConditionWaitFor,
        AtomicsConditionNotify,
    ] {
        try fns.Push(mc)
    }
    natives := try runtime.RegisterNatives(mut ct, fns.Items())
    var out := List[u8].New(a)
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try string.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)
    try oct_object_bigint.RegisterTypes(mut types)
    var jobs := runtime.JobQueue.New(a)
    var env := runtime.Env(
        s: mut *s,
        pk: henv.pk,
        cycle: mut cyc,
        ss: &ss,
        agent: some(&agent),
        atoms: henv.atoms,
        realm: mut r1,
        names: names,
        call: runtime.Call,
        vs: mut vs,
        code: mut ct,
        ray: none,
        tier: none,
        first_glint_budget: none,
        natives: natives,
        out: mut out,
        script: none,
        scratch: a,
        jobs: mut jobs,
        trusted_rem: mut trem,
        types: &types,
        after_collect: none,
        proxy: none,
        clock: none,
        symbol_reg: none,
        hash_gen: none,
        pinned_syms: none,
        random_state: runtime.RandomState.Default(),
        global_object: word.Undefined,
        root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks,
        host_event_loop: none,
        module_hooks: none,
    )
    run.ck.That(try InstallIntrinsics(mut env))
    atomics_idx := try NewPlain(mut env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
    if !env.realm.SetIntrinsic(realm.IntrinsicId.Atomics, word.EncodeObjectUnchecked(atomics_idx)) {
        run.ck.That(false)
        return
    }
    hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
    wk := symbol.NewWellKnownSymbols(mut *env.s, env.atoms, &hasher) else {
        run.ck.That(false)
        return
    }
    env.names.dispose = wk.Get(symbol.WellKnownId.Dispose)
    env.names.to_string_tag = wk.Get(symbol.WellKnownId.ToStringTag)
    try InstallMutexAndCondition(
        mut env,
        natives.Index(mc_offset +% 0),
        natives.Index(mc_offset +% 1),
        natives.Index(mc_offset +% 2),
        natives.Index(mc_offset +% 3),
        natives.Index(mc_offset +% 4),
        natives.Index(mc_offset +% 5),
        natives.Index(mc_offset +% 6),
        natives.Index(mc_offset +% 7),
        natives.Index(mc_offset +% 8),
    )
    run.body(mut env, a, run.sys, mut run.ck)
}

BodyMutexCondBuiltins(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    t := runtime.ReserveTop(env, 7) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    atomics_obj := env.realm.GetIntrinsic(realm.IntrinsicId.Atomics)
    mutex_ctor := Prop(env, atomics_obj, "Mutex")
    cond_ctor := Prop(env, atomics_obj, "Condition")
    t.Store(mut *env.vs, 0, mutex_ctor)
    t.Store(mut *env.vs, 1, cond_ctor)

    // 1. With experimental_structs false, constructors throw TypeError.
    env.jobs.SetExperimentalStructs(false)
    ck.That(ThrewType(env, runtime.Construct(env, t.Load(&*env.vs, 0), NoArgs[..], t.Load(&*env.vs, 0))))
    ck.That(ThrewType(env, runtime.Construct(env, t.Load(&*env.vs, 1), NoArgs[..], t.Load(&*env.vs, 1))))

    // 2. Enable experimental_structs: construct Mutex and Condition (require `new`).
    env.jobs.SetExperimentalStructs(true)
    ck.That(ThrewType(env, runtime.CallFunction(env, t.Load(&*env.vs, 0), word.Undefined, NoArgs[..])))
    ck.That(ThrewType(env, runtime.CallFunction(env, t.Load(&*env.vs, 1), word.Undefined, NoArgs[..])))
    m_val := runtime.Construct(env, t.Load(&*env.vs, 0), NoArgs[..], t.Load(&*env.vs, 0))
    c_val := runtime.Construct(env, t.Load(&*env.vs, 1), NoArgs[..], t.Load(&*env.vs, 1))
    ck.That(word.IsObject(m_val) && word.IsObject(c_val))
    t.Store(mut *env.vs, 2, m_val)
    t.Store(mut *env.vs, 3, c_val)

    // 3. Direct fast-path lock -> UnlockToken -> unlock() idempotency & [Symbol.dispose]().
    lock_fn := Prop(env, t.Load(&*env.vs, 0), "lock")
    try_fn := Prop(env, t.Load(&*env.vs, 0), "lockIfAvailable")
    unlock_fn := Prop(env, t.Load(&*env.vs, 0), "unlock")
    t.Store(mut *env.vs, 4, lock_fn)
    tok := runtime.CallFunction(env, t.Load(&*env.vs, 4), t.Load(&*env.vs, 0), [t.Load(&*env.vs, 2)][..])
    ck.That(word.IsObject(tok))
    t.Store(mut *env.vs, 5, tok)
    midx := word.RefIndex(t.Load(&*env.vs, 2))
    ck.That((env.s.c.LoadAlignedWordSeqCst(midx, exotic.MutexCellSize, exotic.OffSharedLockWord).val & 1) == 1)

    // Non-blocking tryLock fails immediately (`undefined`) while locked.
    ck.That(runtime.CallFunction(env, try_fn, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 2)][..]) == word.Undefined)

    // Token.unlock() releases lock and double unlock() is a clean no-op.
    tok_unlock := Prop(env, t.Load(&*env.vs, 5), "unlock")
    ck.That(runtime.CallFunction(env, tok_unlock, t.Load(&*env.vs, 5), NoArgs[..]) == word.Undefined)
    ck.That(env.s.c.LoadAlignedWordSeqCst(midx, exotic.MutexCellSize, exotic.OffSharedLockWord).val == 0)
    ck.That(runtime.CallFunction(env, tok_unlock, t.Load(&*env.vs, 5), NoArgs[..]) == word.Undefined)
    // Mutex.unlock on unheld mutex throws TypeError.
    ck.That(ThrewType(env, runtime.CallFunction(env, unlock_fn, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 2)][..])))

    // Acquire via lockIfAvailable and dispose via [Symbol.dispose]().
    tok2 := runtime.CallFunction(env, try_fn, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 2), word.BoxInt32(0)][..])
    ck.That(word.IsObject(tok2))
    t.Store(mut *env.vs, 5, tok2)
    disp_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), env.names.dispose))
    disp_fn := runtime.GetProperty(env, word.RefIndex(t.Load(&*env.vs, 5)), disp_key, t.Load(&*env.vs, 5))
    ck.That(runtime.CallFunction(env, disp_fn, t.Load(&*env.vs, 5), NoArgs[..]) == word.Undefined)
    ck.That(env.s.c.LoadAlignedWordSeqCst(midx, exotic.MutexCellSize, exotic.OffSharedLockWord).val == 0)

    // 4. [[CanBlock]] == false throws TypeError cleanly without mutating lock/condition words.
    tok3 := runtime.CallFunction(env, t.Load(&*env.vs, 4), t.Load(&*env.vs, 0), [t.Load(&*env.vs, 2)][..])
    t.Store(mut *env.vs, 5, tok3)
    lw_before := env.s.c.LoadAlignedWordSeqCst(midx, exotic.MutexCellSize, exotic.OffSharedLockWord).val
    cidx := word.RefIndex(t.Load(&*env.vs, 3))
    seq_before := env.s.c.LoadAlignedWordSeqCst(cidx, exotic.ConditionCellSize, exotic.OffConditionSeq).val
    env.jobs.SetCanBlock(false)
    wait_fn := Prop(env, t.Load(&*env.vs, 1), "wait")
    wait_for_fn := Prop(env, t.Load(&*env.vs, 1), "waitFor")
    ck.That(ThrewType(env, runtime.CallFunction(env, t.Load(&*env.vs, 4), t.Load(&*env.vs, 0), [t.Load(&*env.vs, 2)][..])))
    ck.That(ThrewType(env, runtime.CallFunction(env, try_fn, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 2), word.BoxInt32(5)][..])))
    ck.That(ThrewType(env, runtime.CallFunction(env, wait_fn, t.Load(&*env.vs, 1), [t.Load(&*env.vs, 3), t.Load(&*env.vs, 5)][..])))
    ck.That(ThrewType(env, runtime.CallFunction(env, wait_for_fn, t.Load(&*env.vs, 1), [t.Load(&*env.vs, 3), t.Load(&*env.vs, 5), t.Load(&*env.vs, 4)][..])))
    // lockIfAvailable(m) / lockIfAvailable(m, 0) does NOT throw TypeError even with [[CanBlock]] == false.
    ck.That(runtime.CallFunction(env, try_fn, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 2), word.BoxInt32(0)][..]) == word.Undefined)
    ck.That(env.s.c.LoadAlignedWordSeqCst(midx, exotic.MutexCellSize, exotic.OffSharedLockWord).val == lw_before)
    ck.That(env.s.c.LoadAlignedWordSeqCst(cidx, exotic.ConditionCellSize, exotic.OffConditionSeq).val == seq_before)
    env.jobs.SetCanBlock(true)
    _ = runtime.CallFunction(env, unlock_fn, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 2)][..])
    // tok3 was invalidated by direct Atomics.Mutex.unlock(m):
    // 1) Re-locking produces tok_new; tok3.unlock() MUST throw TypeError and NOT steal tok_new's lock.
    // 2) While tok_new is held, Condition.wait(c, stale_tok3) MUST refuse stale_tok3 with TypeError.
    ck.That(ThrewType(env, runtime.CallFunction(env, wait_fn, t.Load(&*env.vs, 1), [t.Load(&*env.vs, 3), t.Load(&*env.vs, 5)][..])))
    tok_new := runtime.CallFunction(env, t.Load(&*env.vs, 4), t.Load(&*env.vs, 0), [t.Load(&*env.vs, 2)][..])
    ck.That(word.IsObject(tok_new))
    t.Store(mut *env.vs, 6, tok_new)
    ck.That(ThrewType(env, runtime.CallFunction(env, wait_fn, t.Load(&*env.vs, 1), [t.Load(&*env.vs, 3), t.Load(&*env.vs, 5)][..])))
    ck.That(ThrewType(env, runtime.CallFunction(env, tok_unlock, t.Load(&*env.vs, 5), NoArgs[..])))
    ck.That((env.s.c.LoadAlignedWordSeqCst(midx, exotic.MutexCellSize, exotic.OffSharedLockWord).val & 1) == 1)
    ck.That(runtime.CallFunction(env, tok_unlock, t.Load(&*env.vs, 6), NoArgs[..]) == word.Undefined)
    ck.That(env.s.c.LoadAlignedWordSeqCst(midx, exotic.MutexCellSize, exotic.OffSharedLockWord).val == 0)

    // 5. Mutex and Condition instances are accepted in SharedStruct & SharedArray fields.
    ck.That(exotic.IsAllowedSharedFieldValue(env.s.c, &*env.s.bt, env.ss.Table(), t.Load(&*env.vs, 2)))
    ck.That(exotic.IsAllowedSharedFieldValue(env.s.c, &*env.s.bt, env.ss.Table(), t.Load(&*env.vs, 3)))
    sa := NewSharedArrayIn(env, 2)
    ck.That(word.IsObject(sa))
    t.Store(mut *env.vs, 4, sa)
    ck.That(CallAtomics(env, "store", [t.Load(&*env.vs, 4), word.BoxInt32(0), t.Load(&*env.vs, 2)][..]) == t.Load(&*env.vs, 2))
    ck.That(CallAtomics(env, "store", [t.Load(&*env.vs, 4), word.BoxInt32(1), t.Load(&*env.vs, 3)][..]) == t.Load(&*env.vs, 3))
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 4), word.BoxInt32(0)][..]) == t.Load(&*env.vs, 2))
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 4), word.BoxInt32(1)][..]) == t.Load(&*env.vs, 3))

    // 6. Custom AtomicsHooks dispatch for Mutex & Condition slots.
    prev_pin := env.realm.AtomicsHooks().unlock_token_proto_pin
    env.realm.SetAtomicsHooks(cx.AtomicsHooks(
        ctx: 0,
        wait: none,
        notify: none,
        wait_async: none,
        pause_flag: false,
        on_pause: none,
        mutex_lock: some(MockHookMutexLockOk),
        mutex_try_lock: some(MockHookMutexTryTimedOut),
        mutex_unlock: some(MockHookMutexUnlockOk),
        cond_wait: some(MockHookCondWaitTrue),
        cond_notify: some(MockHookCondNotifyThree),
        mutex_policy: 0,
        held_mutex_inline: [0; 32],
        held_token_seq_inline: [0; 32],
        held_mutex_len: 0,
        held_overflow_count: 0,
        next_token_seq: 1,
        soft_exc_thrown: false,
        unlock_token_proto_pin: prev_pin,
        park_ack_idx: 0,
        park_ack_pin: 0,
    ))
    tok4 := runtime.CallFunction(env, Prop(env, t.Load(&*env.vs, 0), "lock"), t.Load(&*env.vs, 0), [t.Load(&*env.vs, 2)][..])
    ck.That(word.IsObject(tok4))
    t.Store(mut *env.vs, 5, tok4)
    ck.That(runtime.CallFunction(env, try_fn, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 2), word.BoxInt32(1)][..]) == word.Undefined)
    ck.That(runtime.CallFunction(env, wait_fn, t.Load(&*env.vs, 1), [t.Load(&*env.vs, 3), t.Load(&*env.vs, 5), word.BoxInt32(5)][..]) == word.True)
    notify_fn := Prop(env, t.Load(&*env.vs, 1), "notify")
    ck.That(runtime.CallFunction(env, notify_fn, t.Load(&*env.vs, 1), [t.Load(&*env.vs, 3), word.BoxInt32(4)][..]) == word.BoxInt32(3))
    ck.That(runtime.CallFunction(env, unlock_fn, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 5)][..]) == word.Undefined)
}

test "L6-12 Atomics.Mutex and Atomics.Condition builtins, A13, A15, UnlockToken, and hooks" (sys: &System) {
    Assert(try WithEnvMc(sys, BodyMutexCondBuiltins))
}
