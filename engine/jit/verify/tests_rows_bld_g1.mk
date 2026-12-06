// Why: malformed or mutated bytecode must never cause graph building or verifier rows to panic.
//
// What: panic-freedom test mutating every byte of a loop-in-try bytecode record under a speculating hook.
//
// How: flips single bytes across the bytecode buffer and asserts every input either returns an error cleanly
// or produces a Graph accepted by SSA and all graph-building verifier rows.

import helios
import helios_ir
import layout
import oct_front.lumen

// Builds `rec` in an arena of its own: none when the build is refused, else whether every row is silent on it.
BldG1Rows(sys: &System, rec: &lumen.CodeRecord, profs: []helios.SiteProfile): layout.CompileError!?bool {
    var a := Arena.New(sys.heap) else { fail layout.CompileError.Internal() }
    defer a.Free()
    var g := helios_ir.Graph.New(&a)
    p := BldBuildWith(&a, rec, profs, BldGuardHook(call_first: false), mut g) else { return none }
    b := p.Builder()
    ssa := (try FirstFinding(&g, &a)).IsNone()
    states := (try CheckBuildFrameStates(&g, b, &a)).IsNone()
    term := (try CheckBuildTerm(&g, b.HandlerBlocks(), &a)).IsNone()
    ledger := CheckBuildLedger(&g, b.Ledger()).IsNone()
    eager := (try CheckBuildEager(&g, b.Marks(), &a)).IsNone()
    return some(ssa && states && term && ledger && eager)
}

test "L5-04/L5-05 rows G1: every one-byte change of a loop in a try is refused or builds a graph every row accepts" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitLoopTry(mut cb)
    var rec := try cb.Build()
    profs := try BldRan(&arena, 8)
    var built := 0
    for i in 0..rec.code.Len() {
        keep := rec.code[i]
        for v in 0..256 {
            rec.code[i] = Trunc[u8](v)
            if clean := try BldG1Rows(sys, &rec, profs[..]) {
                Assert(clean)
                built += 1
            }
        }
        rec.code[i] = keep
    }
    // Some changes still build (an operand's value, a register), so the rows ran on graphs that are not the test's.
    Assert(built > rec.code.Len())
}
