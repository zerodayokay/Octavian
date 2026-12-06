// Why: Staged first-Glint execution needs a minimal shim table and one-shot TierCheck refill handler bound to the active Env.
// What: BuildFirstGlintShimTable and FirstGlintTierCheck.
// How: Populates only the five reachable shim slots, pairs the active Cx with its budget slot, and refills an exhausted invocation countdown once.

import layout
import oct_exec.runtime
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import masm
import std.raw
import tuning

const FirstGlintShimIds: [5]masm.ShimId = [masm.ShimId.TierCheck, masm.ShimId.Interrupt,
    masm.ShimId.StackRangeError, masm.ShimId.DepthRangeError, masm.ShimId.RunRay]

// Restricted shim table for the private first-Glint installer after proving the artifact and stub closure.
// It is not a complete region table. Every other slot stays zero, including CallNative.
BuildFirstGlintShimTable(): layout.CompileError![masm.ShimCount]u64 {
    var addrs: [masm.ShimCount]u64 = [0; masm.ShimCount]
    check: EntShimThree = FirstGlintLiveTierCheck
    intr: EntShimOne = FirstGlintLiveInterrupt
    range: EntShimOne = FirstGlintLiveRange
    ray: EntShimTwo = FirstGlintLiveRunRay
    addrs[masm.ShimId.TierCheck.Slot()] = EntBodyAddr(&check)
    addrs[masm.ShimId.Interrupt.Slot()] = EntBodyAddr(&intr)
    addrs[masm.ShimId.StackRangeError.Slot()] = EntBodyAddr(&range)
    addrs[masm.ShimId.DepthRangeError.Slot()] = EntBodyAddr(&range)
    addrs[masm.ShimId.RunRay.Slot()] = EntBodyAddr(&ray)
    return try FirstGlintSelectShims(&addrs)
}

FirstGlintSelectShims(addrs: &[masm.ShimCount]u64): layout.CompileError![masm.ShimCount]u64 {
    var selected: [masm.ShimCount]u64 = [0; masm.ShimCount]
    for id in FirstGlintShimIds {
        slot := id.Slot()
        addr := (*addrs)[slot]
        if addr == 0 {
            fail layout.CompileError.Internal()
        }
        selected[slot] = addr
    }
    return selected
}

struct FirstGlintTierCheckArgs {
    cx_addr: uint
    function_index: u32
    pc: u32
}

FirstGlintTierCheck(cx_addr: uint, function_index: u32, pc: u32): u64 {
    args := FirstGlintTierCheckArgs(cx_addr: cx_addr, function_index: function_index, pc: pc)
    return EntDispatchEnv[FirstGlintTierCheckArgs](cx_addr, args, fn(env: mut runtime.Env, a: FirstGlintTierCheckArgs): u64 {
        return FirstGlintTierCheckIn(env, a.cx_addr, a.function_index, a.pc)
    })
}

FirstGlintTierCheckIn(env: mut runtime.Env, cx_addr: uint, function_index: u32, pc: u32): u64 {
    c := &*env.s.agent_cx
    if raw.Addr(raw.Of(c)) != cx_addr || !env.pk.Pairs(c) {
        return word.Exc
    }
    if !FirstGlintRefill(env.first_glint_budget, c, function_index, pc) {
        return EntInternal(env)
    }
    return 0
}

FirstGlintBudgetSlot(budget: ?runtime.FirstGlintBudget, c: &cx.Cx, function_index: u32): trusted.BudgetSlot from budget {
    bound := budget else { return trusted.NoBudgetSlot }
    if bound.function_index != function_index {
        return trusted.NoBudgetSlot
    }
    return bound.table.SlotOf(c, function_index)
}

// The entry owner uses this before machine code reads the mirrored table. End the shared Env loan before entry.
FirstGlintBudgetReady(env: &runtime.Env, function_index: u32): bool {
    c := &*env.s.agent_cx
    if !env.pk.Pairs(c) {
        return false
    }
    slot := FirstGlintBudgetSlot(env.first_glint_budget, c, function_index)
    return slot.IsSome() && slot.Load().budget >= 0
}

// The one-shot witness can only exhaust an invocation that began at zero.
FirstGlintRefill(budget: ?runtime.FirstGlintBudget, c: &cx.Cx, function_index: u32, pc: u32): bool {
    if pc != masm.TierCheckInvocationPc {
        return false
    }
    slot := FirstGlintBudgetSlot(budget, c, function_index)
    if !slot.IsSome() {
        return false
    }
    entry := slot.Load()
    if entry.budget != -1 {
        return false
    }
    // OCT: no tier state or replacement for the one-use witness; stores distance minus one.
    slot.Reset(tuning.TierBudgetRefill - 1, entry.quick_fails)
    return true
}
