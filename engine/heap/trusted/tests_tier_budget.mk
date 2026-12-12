// Why: TierBudgetTable must match the 16-byte JIT entry contract, commit blocks on demand, require owning Cx on lookup, and reject invalid capacities.
// What: unit tests covering BudgetEntry offsets, Spend/Reset behavior, Cx ownership validation, committed-index bounds, and power-of-two New rejections.
// How: creates unpublished AgentBlocks, installs TierBudgetTable on Cx, and checks slot isolation and negative-budget transitions.

import cx
import std.mem

test "tier budget: 16-byte entries, the budget at 0, quick_fails at 4, the overlay at 8 (12-jit.md 8.1, L-248, L-294)" {
    // oct_jit.layout's tables.mk writes the same words for Glint and Helios: a change here is a contract change.
    Assert(BudgetEntryBytes == 16 && OffBudget == 0 && OffQuickFails == 4 && OffOverlay == 8)
    Assert(mem.OffsetOf[BudgetEntry]("reserved") == 6)
}

test "tier budget: a fresh entry reads 0, a spend goes negative, a reset keeps the overlay, and no table spends nothing" {
    var block := AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    {
        t := TierBudgetTable.New(agent.AgentPoke(), 1024, 16).Must()
        defer t.Release()
        none_slot := t.SlotOf(agent.Cx(), 3)
        Assert(!none_slot.IsSome() && !none_slot.Spend(5) && none_slot.Load().budget == 0)
        none_slot.Reset(7, 1)

        Assert(t.Install(agent.CxMut()))
        Assert(u64(agent.Cx().tier_budget) == t.Entries() && t.CommittedLen() == 16)
        s := t.SlotOf(agent.Cx(), 3)
        Assert(s.IsSome())
        // 8.1: a freshly committed entry is a budget of 0, no quick_fails and no overlay, so the first call goes negative.
        e0 := s.Load()
        Assert(e0.budget == 0 && e0.quick_fails == 0 && e0.overlay == 0)
        Assert(s.Spend(1) && s.Load().budget == -1)
        s.Reset(10, 2)
        Assert(!s.Spend(4) && !s.Spend(6) && s.Spend(1))
        e1 := s.Load()
        Assert(e1.budget == -1 && e1.quick_fails == 2 && e1.overlay == 0)
        // Entries are per function index: another index is untouched.
        Assert(t.SlotOf(agent.Cx(), 4).Load().budget == 0)

        Assert(t.Uninstall(agent.CxMut()))
        Assert(agent.Cx().tier_budget == 0 && !t.SlotOf(agent.Cx(), 3).IsSome())
    }
    _ = block.Free()
}

test "tier budget: a lookup requires its owning Cx and a committed exact index" {
    var block := AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    {
        var t := TierBudgetTable.New(agent.AgentPoke(), 1024, 16).Must()
        defer t.Release()
        Assert(t.Install(agent.CxMut()))
        Assert(!t.Install(agent.CxMut()))

        var standalone := cx.NewCx()
        Assert(!t.Install(mut standalone) && !t.SlotOf(&standalone, 3).IsSome())
        var other_block := AgentBlock.NewUnpublished().Must()
        var other := other_block.Split()
        other_table := TierBudgetTable.New(other.AgentPoke(), 1024, 16).Must()
        Assert(other_table.Install(other.CxMut()))
        Assert(!t.Install(other.CxMut()) && !t.Uninstall(other.CxMut()) && !t.SlotOf(other.Cx(), 3).IsSome())
        Assert(other_table.SlotOf(other.Cx(), 3).IsSome())
        Assert(other_table.Uninstall(other.CxMut()))
        other_table.Release()
        _ = other_block.Free()

        t.SlotOf(agent.Cx(), 3).Reset(42, 0)
        Assert(!t.SlotOf(agent.Cx(), 19).IsSome() && !t.SlotOf(agent.Cx(), 511).IsSome())
        // Block 1 of 256 entries (CodeIndexBlockSize) commits entries up to 512: 19 is its own entry, reading 0.
        Assert(t.CommitBlock(1, CodeIndexBlockSize))
        Assert(t.CommittedLen() == 512 && t.SlotOf(agent.Cx(), 19).Load().budget == 0 && t.SlotOf(agent.Cx(), 3).Load().budget == 42)
        // An entry in the newly committed pages is writable.
        t.SlotOf(agent.Cx(), 511).Reset(9, 0)
        Assert(t.SlotOf(agent.Cx(), 511).Load().budget == 9 && !t.SlotOf(agent.Cx(), 512).IsSome())
        // A block past the reservation's maximum is refused, and nothing changes.
        Assert(!t.CommitBlock(4, CodeIndexBlockSize) && !t.CommitBlock(0, 0) && t.CommittedLen() == 512)
        Assert(t.Uninstall(agent.CxMut()))
    }
    _ = block.Free()
}

// True when New refuses max and init.
Refused(ap: AgentPoke, max: u32, init: u32): bool {
    t := TierBudgetTable.New(ap, max, init) else {
        return true
    }
    t.Release()
    return false
}

test "tier budget: New refuses sizes that are not powers of two or exceed the maximum" {
    var block := AgentBlock.NewUnpublished().Must()
    agent := block.Split()
    ap := agent.AgentPoke()
    Assert(Refused(ap, 1000, 16) && Refused(ap, 1024, 24) && Refused(ap, 16, 32) && !Refused(ap, 16, 16))
    _ = block.Free()
}
