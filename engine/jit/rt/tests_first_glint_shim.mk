// Why: First-Glint shim wiring needs tests ensuring scalar TierCheck refills only the owned budget slot and validates Env loans.
// What: Tests for FirstGlintTierCheck, scalar Env loan validation, and BuildFirstGlintShimTable.
// How: Verifies exact budget slot decrement/refill behavior and confirms unreachable shim slots remain zeroed.

import layout
import oct_base.hash
import oct_exec.runtime
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm
import masm
import std.raw
import tuning

test "L-450 first Glint TierCheck refills only the owned invocation slot" {
    var block := trusted.AgentBlock.NewUnpublished().Must()
    var other_block := trusted.AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    var other := other_block.Split()
    {
        budgets := trusted.TierBudgetTable.New(agent.AgentPoke(), 1024, 16).Must()
        defer budgets.Release()
        alternate := trusted.TierBudgetTable.New(agent.AgentPoke(), 1024, 16).Must()
        Assert(budgets.Install(agent.CxMut()))

        index: u32 = 5
        pc := masm.TierCheckInvocationPc
        budget := some(runtime.FirstGlintBudget(table: &budgets, function_index: index))
        slot := FirstGlintBudgetSlot(budget, agent.Cx(), index)
        Assert(slot.IsSome())
        Assert(!FirstGlintRefill(budget, agent.Cx(), index, pc))
        slot.Reset(0, 7)
        Assert(slot.Spend(1))

        // Neither a guessed offset nor a copied Cx mirror supplies the loan or its ownership proof.
        other.CxMut().tier_budget = agent.Cx().tier_budget
        Assert(!FirstGlintRefill(budget, other.Cx(), index, pc))
        other.CxMut().tier_budget = 0
        Assert(!FirstGlintRefill(some(runtime.FirstGlintBudget(table: &alternate, function_index: index)), agent.Cx(), index, pc))
        Assert(!FirstGlintRefill(none, agent.Cx(), index, pc))
        Assert(!FirstGlintRefill(budget, agent.Cx(), index, 0))
        Assert(!FirstGlintRefill(budget, agent.Cx(), index + 1, pc))
        Assert(!FirstGlintRefill(some(runtime.FirstGlintBudget(table: &budgets, function_index: 16)), agent.Cx(), 16, pc))
        Assert(!FirstGlintRefill(some(runtime.FirstGlintBudget(table: &budgets, function_index: 0xFFFF_FFFF)), agent.Cx(), 0xFFFF_FFFF, pc))
        Assert(slot.Load().budget == -1)
        Assert(budgets.Uninstall(agent.CxMut()))
        Assert(!FirstGlintRefill(budget, agent.Cx(), index, pc))
        Assert(budgets.Install(agent.CxMut()))

        Assert(FirstGlintRefill(budget, agent.Cx(), index, pc))
        Assert(slot.Load().budget == tuning.TierBudgetRefill - 1 && slot.Load().quick_fails == 7)
        Assert(!FirstGlintRefill(budget, agent.Cx(), index, pc))
        Assert(budgets.SlotOf(agent.Cx(), index + 1).Load().budget == 0)
        for _ in 1..tuning.TierBudgetRefill {
            Assert(!slot.Spend(1))
        }
        Assert(slot.Spend(1))
        slot.Reset(-2, 7)
        Assert(!FirstGlintRefill(budget, agent.Cx(), index, pc) && slot.Load().budget == -2)
        Assert(budgets.Uninstall(agent.CxMut()))
        alternate.Release()
    }
    _ = other_block.Free()
    _ = block.Free()
}

test "L-450 first Glint scalar TierCheck uses the entry's live Env loan" (sys: &System) {
    var ck := string.Checks.New()
    data: [0]u8 = []
    try string.RunOnHeap(sys.arena, &data, hash.Secret(k0: 17, k1: 23), FirstGlintTestEnvOnHeap, mut ck)
    Assert(ck.AllHeld())
}

FirstGlintFixtureNoCall(env: mut runtime.Env, f: u64, this: u64, args: []u64): u64 {
    return EntInternal(env)
}

FirstGlintTestEnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, h: &string.HeapEnv, ck: mut string.Checks): string.HeapError!void {
    var store := trusted.ClusterTrustedAlloc.New(h.pool, trusted.UnlimitedTrustedBytes)
    defer { _ = store.Release() }
    var ss := try shape.ShapeSpace.New(h.pool, &store, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }
    s.agent_cx.agent_id = 1
    var cycle := try halo.OldCycle.New(a, h.pool, 1, s.old.SweepEpoch(), 1024)
    defer cycle.Release()
    var r := try realm.Realm.New(a, &ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), s.secret)
    defer r.Release()
    names := try runtime.InternNames(mut *s, h.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var code := try trusted.CodeTable.New(16, 16)
    defer code.Release()
    fns: [0]runtime.NativeFn = []
    natives := try runtime.RegisterNatives(mut code, &fns)
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    var jobs := runtime.JobQueue.New(a)
    var rem := halo.TrustedRemembered.New(a)
    defer rem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    budgets := try trusted.TierBudgetTable.New(h.pk, 16, 16)
    defer budgets.Release()
    if !budgets.Install(mut *s.agent_cx) {
        fail vm.Unsupported
    }
    defer { _ = budgets.Uninstall(mut *s.agent_cx) }
    budget := runtime.FirstGlintBudget(table: &budgets, function_index: 5)
    var env := runtime.Env(s: mut *s, pk: h.pk, cycle: mut cycle, ss: &ss, agent: none, atoms: h.atoms, realm: mut r,
        names: names, call: FirstGlintFixtureNoCall, vs: mut vs, code: mut code, ray: none, tier: none,
        first_glint_budget: some(budget), natives: natives, out: mut out, embed_buf: mut embed_buf, script: none, scratch: a, jobs: mut jobs,
        trusted_rem: mut rem, types: &types, after_collect: none, proxy: none, clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none, random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none, interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none)
    try FirstGlintTestEntry(mut env, ck)
}

FirstGlintTestEntry(env: mut runtime.Env, ck: mut string.Checks): string.HeapError!void {
    index: u32 = 5
    pc := masm.TierCheckInvocationPc
    ck.That(FirstGlintBudgetReady(&*env, index))
    ck.That(!FirstGlintBudgetReady(&*env, index + 1))
    slot := FirstGlintBudgetSlot(env.first_glint_budget, &*env.s.agent_cx, index)
    ck.That(slot.Spend(1))
    ck.That(!FirstGlintBudgetReady(&*env, index))
    // Mirror the route-3 caller's own parameter loan without executing generated code.
    entry := stack.EntryRecord(caller_vm_sp: 0, prev_entry_top: 0, prev_exit_fp: 0, prev_exit_pc: 0,
        caller_realm: 0, start_rbp: 0, env: u64(raw.Addr(raw.OfMut(env))))
    cx_addr := raw.Addr(raw.OfMut(mut *env.s.agent_cx))
    entry_addr := raw.Addr(raw.Of(&entry))
    check: EntShimThree = FirstGlintTierCheck
    env.s.agent_cx.pending = word.Undefined
    var block := try trusted.AgentBlock.NewUnpublished()
    var foreign := block.Split()
    foreign.CxMut().pending = word.Undefined
    foreign.CxMut().entry_top = entry_addr
    foreign_addr := raw.Addr(raw.Of(foreign.Cx()))
    ck.That(check(foreign_addr, index, pc) == word.Exc)
    ck.That(foreign.Cx().pending == word.Undefined && env.s.agent_cx.pending == word.Undefined)
    foreign.CxMut().entry_top = 0
    _ = block.Free()

    inner := stack.EntryRecord(caller_vm_sp: 0, prev_entry_top: u64(entry_addr), prev_exit_fp: 0, prev_exit_pc: 0,
        caller_realm: 0, start_rbp: 0, env: 0)
    env.s.agent_cx.entry_top = raw.Addr(raw.Of(&inner))
    ck.That(check(cx_addr, index, pc) == word.Exc)
    ck.That(env.s.agent_cx.pending == word.Undefined)
    env.s.agent_cx.entry_top = entry_addr
    ck.That(check(cx_addr, index, 0) == word.Exc)
    ck.That(env.s.agent_cx.pending == runtime.PlaceholderError(runtime.ErrorKind.Internal))
    ck.That(FirstGlintBudgetSlot(env.first_glint_budget, &*env.s.agent_cx, index).Load().budget == -1)
    env.s.agent_cx.pending = word.Undefined
    ck.That(check(cx_addr, index, pc) == 0)
    ck.That(env.s.agent_cx.pending == word.Undefined)
    ck.That(FirstGlintBudgetReady(&*env, index))
    ck.That(FirstGlintBudgetSlot(env.first_glint_budget, &*env.s.agent_cx, index).Load().budget == tuning.TierBudgetRefill - 1)
    env.s.agent_cx.entry_top = 0
    ck.That(FirstGlintBudgetSlot(env.first_glint_budget, &*env.s.agent_cx, index).Spend(tuning.TierBudgetRefill))
    ck.That(check(cx_addr, index, pc) == word.Exc)
    ck.That(env.s.agent_cx.pending == word.Undefined)
    ck.That(FirstGlintBudgetSlot(env.first_glint_budget, &*env.s.agent_cx, index).Load().budget == -1)
}

test "L-450 first Glint shim table binds exactly the reachable scalar bodies" {
    addrs := BuildFirstGlintShimTable().Must()
    intr: EntShimOne = FirstGlintLiveInterrupt
    range: EntShimOne = FirstGlintLiveRange
    ray: EntShimTwo = FirstGlintLiveRunRay
    check: EntShimThree = FirstGlintLiveTierCheck
    Assert(addrs[masm.ShimId.Interrupt.Slot()] == EntBodyAddr(&intr))
    Assert(addrs[masm.ShimId.StackRangeError.Slot()] == EntBodyAddr(&range))
    Assert(addrs[masm.ShimId.DepthRangeError.Slot()] == EntBodyAddr(&range))
    Assert(addrs[masm.ShimId.RunRay.Slot()] == EntBodyAddr(&ray))
    Assert(addrs[masm.ShimId.TierCheck.Slot()] == EntBodyAddr(&check))
    var count := 0
    for addr in addrs {
        if addr != 0 {
            count += 1
        }
    }
    Assert(count == 5 && addrs[masm.ShimId.CallNative.Slot()] == 0)
    for id in FirstGlintShimIds {
        var missing := addrs
        missing[id.Slot()] = 0
        _ = FirstGlintSelectShims(&missing) else err {
            Assert(err.kind == layout.CompileErrorKind.Internal)
            continue
        }
        Assert(false)
    }
    Assert(check(0, 0, masm.TierCheckInvocationPc) == word.Exc)
    Assert(intr(0) == word.Exc && range(0) == word.Exc && ray(0, 0) == word.Exc)
    var block := trusted.AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    Assert(check(raw.Addr(raw.Of(agent.Cx())), 0, masm.TierCheckInvocationPc) == word.Exc)
    _ = block.Free()
}
