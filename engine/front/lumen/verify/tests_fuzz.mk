// Why: verify that the bytecode verifier fuzz target accepts all unmutated unit records, exercises
// every outcome, and catches invariant breaks.
//
// What: MutantInput helper and unit tests for FuzzBytecodeVerify and AcceptedInvariants.
//
// How: sweeps unmutated sources and targeted image byte XORs inside the fuzz target's fixed heap
// budget.

import lumen
import std.mem

// The input that picks record `j` of unit source `i` and XORs image byte `at` with `mask`.
MutantInput(i: int, j: int, at: int, mask: u8): [5]u8 {
    return [Trunc[u8](i), Trunc[u8](j), Trunc[u8](at >> 8), Trunc[u8](at), mask]
}

test "bytecode: the verifier half accepts every generated record unmutated, within its fixed heap" (sys: &System) {
    for i in 0..GenUnitSources.Len() {
        var scratch: [BytecodeHeapBytes]u8 = [0; BytecodeHeapBytes]
        fh := mem.FixedHeap.New(mut scratch[0..BytecodeHeapBytes])
        var a := Arena.NewIn(fh.Alloc()).Must()
        count := GenRecordsOf(&a, i).Must().recs.Len()
        for j in 0..count {
            // A zero mask changes nothing.
            input := MutantInput(i, j, 0, 0)
            Assert(VerifyMutant(&a, input[..]).Must() == MutantEnd.Accepted)
        }
        a.Free()
    }
}

test "bytecode: mutations of generated records reach every outcome of the verifier half" (sys: &System) {
    var seen: [3]int = [0, 0, 0]
    for i in 0..GenUnitSources.Len() {
        for at in [0, 3, 9, 17, 40, 64, 100, 160, 250, 400] {
            for mask in [u8(0x01), u8(0x80), u8(0xFF)] {
                var a := Arena.New(sys.heap).Must()
                input := MutantInput(i, at, at, mask)
                end := VerifyMutant(&a, input[..]).Must()
                k := match end {
                    MutantEnd.Unreadable { 0 }
                    MutantEnd.Rejected { 1 }
                    MutantEnd.Accepted { 2 }
                }
                seen[k] += 1
                a.Free()
            }
        }
    }
    Assert(seen[0] > 0 && seen[1] > 0 && seen[2] > 0)
}

test "bytecode: AcceptedInvariants refuses a register outside the frame and a constant outside the pool" (sys: &System) {
    a := sys.arena
    g := GenRecordsOf(a, 0).Must()
    rec := &g.recs.Items()[0]
    Assert(AcceptedInvariants(a, rec).Must())
    // The script's registers are named by its code, so a frame of none puts them outside it.
    var no_regs := lumen.ReadImage(a, lumen.WriteImage(a, rec).Must()).Must()
    no_regs.reg_count = 0
    no_regs.param_count = 0
    Assert(!AcceptedInvariants(a, &no_regs).Must())
    // Its constants (1, 2, 3) are named by its code, so an empty pool puts them outside it.
    var no_consts := lumen.ReadImage(a, lumen.WriteImage(a, rec).Must()).Must()
    no_consts.consts.entries.Clear()
    Assert(!AcceptedInvariants(a, &no_consts).Must())
    // A code array cut inside an instruction does not decode to its end.
    var cut := lumen.ReadImage(a, lumen.WriteImage(a, rec).Must()).Must()
    cut.code.Truncate(cut.code.Len() - 1)
    Assert(!AcceptedInvariants(a, &cut).Must())
}
