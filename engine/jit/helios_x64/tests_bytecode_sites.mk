// Why: Two neighboring instructions can share a lazy offset, even when
// one has no binding or when both have the same opcode.
// What: Boundary ordering for source positions and emission hints.
// How: Check a short table with adjacent opcodes, gaps and an empty end.

test "Helios site lookup keeps the exact preceding instruction at a shared boundary" {
    plain := BytecodeSite(op_code: 1, ins_pc: 0, next_pc: 3, slot: NoBindingSlot,
        key_atom: 0, realm_addr: 0, has_fold: false, fold: 0)
    var assigned := plain
    assigned.ins_pc = 3
    assigned.next_pc = 7
    assigned.slot = 2
    var other := plain
    other.ins_pc = 7
    other.next_pc = 12
    other.op_code = 2
    sites := [plain, assigned, other]
    Assert(SiteAt(&NoBytecodeSites, AnySiteOp, 0).IsNone())
    Assert(SiteAt(&sites, AnySiteOp, 0).Must().ins_pc == 0)
    Assert(SlottedSite(SiteAt(&sites, 1, 3)).IsNone())
    Assert(SlottedSite(SiteAt(&sites, 1, 7)).Must().slot == 2)
    Assert(SiteAt(&sites, 2, 7).Must().ins_pc == 7)
    Assert(SiteAt(&sites, AnySiteOp, 7).Must().ins_pc == 3)
    Assert(SiteAt(&sites, 2, 12).Must().ins_pc == 7)
    Assert(SiteAt(&sites, 2, 1).IsNone())
    Assert(SiteAt(&sites, AnySiteOp, 6).IsNone())
    Assert(SiteAt(&sites, AnySiteOp, 13).IsNone())
    Assert(DirectPc(SiteAt(&sites, 1, 7), 7) == (ExactInstructionPc | 3))
    Assert(DirectPc(none, 7) == 7)
}
