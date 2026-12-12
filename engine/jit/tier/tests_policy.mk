// Why: tier budget accounting and atomic compile claiming must hold under single and concurrent agents.
//
// What: unit tests for TierOptions, TierState, TierBudgetDecision, and TierOnBudget, plus
// TierTestContender and TierTestSpend helpers.
//
// How: exercises budget exhaustion, refill clamping, lockdown/debug/mask suppression, failure-limit
// capping, and barrier-synchronized multi-agent contention for a single pending Glint claim.

import oct_heap.trusted
import std.atomic
import std.runtime
import std.sync
import tuning

test "J03a sums consumed units once per due check and requests one in-agent compile at the threshold" {
    var b1 := trusted.AgentBlock.NewUnpublished().Must()
    var a1 := b1.Split()
    t1 := trusted.TierBudgetTable.New(a1.AgentPoke(), 16, 16).Must()
    var b2 := trusted.AgentBlock.NewUnpublished().Must()
    var a2 := b2.Split()
    t2 := trusted.TierBudgetTable.New(a2.AgentPoke(), 16, 16).Must()
    Assert(t1.Install(a1.CxMut()) && t2.Install(a2.CxMut()))
    s1 := t1.SlotOf(a1.Cx(), 3)
    s2 := t2.SlotOf(a2.Cx(), 3)
    opts := TierOptions.Default()
    state := TierState.New()
    var input := TierBudgetInput(function_index: 3, prior_refill: 0, function_kind: trusted.CodeKindRay, has_debug_copy: false)
    Assert(TierOnBudget(trusted.NoBudgetSlot, &input, &opts, &state).IsNone())
    Assert(TierOnBudget(s1, &input, &opts, &state).IsNone())

    s1.Reset(0, 19)
    Assert(s1.Spend(1))
    first := TierOnBudget(s1, &input, &opts, &state).Must()
    Assert(first.request.IsNone() && first.refill == Trunc[i32](tuning.TierGlintThreshold - 2) && state.TierHotness() == 1)
    Assert(s1.Load().budget == -1)
    first.TierRefill()
    Assert(s1.Load().budget == first.refill && s1.Load().quick_fails == 19)

    // The same agent reaches zero one unit before the threshold and requests a job on the next spend.
    input.prior_refill = Trunc[u16](first.refill)
    Assert(!s1.Spend(first.refill) && TierOnBudget(s1, &input, &opts, &state).IsNone())
    Assert(s1.Spend(1))
    next := TierOnBudget(s1, &input, &opts, &state).Must()
    Assert(next.request.Must().function_index == 3 && state.TierHotness() == tuning.TierGlintThreshold)
    Assert(next.refill == tuning.TierBudgetRefill - 1)

    input.prior_refill = 0
    Assert(s2.Spend(3))
    pending := TierOnBudget(s2, &input, &opts, &state).Must()
    charged := tuning.TierGlintThreshold + 3
    Assert(pending.request.IsNone() && state.TierHotness() == charged && pending.refill == tuning.TierBudgetRefill - 1)
    pending.TierRefill()
    state.TierFinishGlint(true)
    s1.Reset(-1, 20)
    next.TierRefill()
    Assert(state.TierGlintFailures() == 1 && s1.Load().budget == next.refill && s1.Load().quick_fails == 20)

    input.prior_refill = Trunc[u16](next.refill)
    // Ray-only agents still contribute their budget consumption to the shared hotness.
    ray_only := TierOptions(tier_mask: 0, lockdown: false, spectre_index_mask: false)
    Assert(!s1.Spend(next.refill) && s1.Spend(1))
    masked := TierOnBudget(s1, &input, &ray_only, &state).Must()
    whole_refill := u64(input.prior_refill) + 1
    Assert(masked.request.IsNone() && state.TierHotness() == charged + whole_refill)
    masked.TierRefill()
    Assert(s2.Spend(tuning.TierBudgetRefill))
    retry := TierOnBudget(s2, &input, &opts, &state).Must()
    Assert(retry.request.IsSome() && state.TierHotness() == charged + 2 * whole_refill)
    state.TierFinishGlint(false)
    retry.TierRefill()
    Assert(state.TierGlintFailures() == 1)
    Assert(s2.Spend(tuning.TierBudgetRefill))
    second_failure := TierOnBudget(s2, &input, &opts, &state).Must()
    Assert(second_failure.request.IsSome())
    state.TierFinishGlint(true)
    second_failure.TierRefill()
    Assert(s1.Spend(tuning.TierBudgetRefill))
    capped := TierOnBudget(s1, &input, &opts, &state).Must()
    Assert(capped.request.IsNone() && state.TierGlintFailures() == u32(tuning.TierGlintFailureLimit))
    capped.TierRefill()

    // A weighted back-edge on the second agent crosses the shared threshold while the first agent has budget left.
    crossing := TierState.New()
    s1.Reset(0, 0)
    s2.Reset(0, 0)
    input.prior_refill = 0
    Assert(s1.Spend(Trunc[i32](tuning.TierGlintThreshold) - 2))
    before_loop := TierOnBudget(s1, &input, &opts, &crossing).Must()
    Assert(before_loop.refill == 1 && before_loop.request.IsNone())
    before_loop.TierRefill()
    Assert(s2.Spend(3))
    loop := TierOnBudget(s2, &input, &opts, &crossing).Must()
    Assert(loop.request.IsSome() && crossing.TierHotness() == tuning.TierGlintThreshold + 1 && s1.Load().budget == 1)
    crossing.TierFinishGlint(false)
    loop.TierRefill()

    Assert(t2.Uninstall(a2.CxMut()) && t1.Uninstall(a1.CxMut()))
    t2.Release()
    _ = b2.Free()
    t1.Release()
    _ = b1.Free()
}

test "J03a leaves Ray alone for a masked tier, lockdown or a debug copy and refills the local slot" {
    var block := trusted.AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    {
        table := trusted.TierBudgetTable.New(agent.AgentPoke(), 16, 16).Must()
        defer table.Release()
        Assert(table.Install(agent.CxMut()))
        slot := table.SlotOf(agent.Cx(), 3)
        state := TierState.New()
        for disabled in 0..4 {
            options := TierOptions(tier_mask: if disabled == 0 { 0 } else { TierMaskGlint }, lockdown: disabled == 1, spectre_index_mask: false)
            // Default Spectre index masking is off and preserves tier policy when toggled.
            Assert(!TierOptions.Default().spectre_index_mask)
            Assert(options.WithSpectreIndexMask(true).spectre_index_mask && !options.spectre_index_mask)
            input := TierBudgetInput(function_index: 3, prior_refill: 0, has_debug_copy: disabled == 2,
                function_kind: if disabled == 3 { trusted.CodeKindFnGlint } else { trusted.CodeKindRay })
            slot.Reset(0, 7)
            Assert(slot.Spend(Trunc[i32](tuning.TierGlintThreshold)))
            due := TierOnBudget(slot, &input, &options, &state).Must()
            Assert(due.request.IsNone() && due.refill == tuning.TierBudgetRefill - 1)
            due.TierRefill()
            Assert(slot.Load().budget == due.refill && slot.Load().quick_fails == 7)
            Assert(state.TierHotness() == Trunc[u64](disabled + 1) * tuning.TierGlintThreshold && state.TierGlintFailures() == 0)
        }
        Assert(table.Uninstall(agent.CxMut()))
    }
    _ = block.Free()
}

TierTestContender(io: Io, state: &TierState, wins: &atomic.Atomic[u32], barrier: &sync.Barrier) {
    scope s := io.Scope() {
        s.go TierTestSpend(io, state, wins, barrier)
    }
}

TierTestSpend(io: Io, state: &TierState, wins: &atomic.Atomic[u32], barrier: &sync.Barrier) {
    _ = barrier.Wait(io) else { return }
    var block := trusted.AgentBlock.NewUnpublished() else { return }
    var agent := block.Split()
    {
        table := trusted.TierBudgetTable.New(agent.AgentPoke(), 16, 16) else {
            _ = block.Free()
            return
        }
        defer table.Release()
        if table.Install(agent.CxMut()) {
            slot := table.SlotOf(agent.Cx(), 3)
            if slot.Spend(Trunc[i32](tuning.TierGlintThreshold)) {
                input := TierBudgetInput(function_index: 3, prior_refill: 0, function_kind: trusted.CodeKindRay, has_debug_copy: false)
                opts := TierOptions.Default()
                if due := TierOnBudget(slot, &input, &opts, state) {
                    // Keep the mock job pending until both agents join.
                    if due.request.IsSome() {
                        // Relaxed: the parent reads the sum after both contender scopes finish.
                        _ = wins.FetchAdd(1, atomic.Relaxed)
                    }
                    due.TierRefill()
                }
            }
            _ = table.Uninstall(agent.CxMut())
        }
    }
    _ = block.Free()
}

test "J03a independent agents share hotness and acquire only one pending claim" (sys: &System) {
    state := TierState.New()
    wins := atomic.Atomic[u32].New(0)
    barrier := sync.Barrier.New(2)
    scope s := sys.io.Scope() {
        for _ in 0..2 {
            contender := runtime.Dedicated(sys.io)
            s.go TierTestContender(contender, &state, &wins, &barrier)
        }
    }
    // Relaxed: both contenders joined.
    Assert(wins.Load(atomic.Relaxed) == 1 && state.TierHotness() == 2 * tuning.TierGlintThreshold)
    state.TierFinishGlint(false)
}
