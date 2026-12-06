// Why: Graph building must never panic on arbitrary corrupted bytecode or malformed exception handler tables.
// What: Panic-freedom sweep test over single-byte mutations, truncations, and exhaustive handler start/end/target offsets.
// How: Mutates valid bytecode and handler records across all byte/offset combinations and asserts BuildPass either builds a valid graph or returns a CompileError without panicking.

import helios_ir
import layout
import oct_front.lumen

// True when the prepass's two liveness views agree: each block's live-in (the sweeps' summary, which `Arrive` and
// `EnterBc` use) is the live table's row before its first instruction (which the frame states use).
BldLiveAgrees(cfg: &BuildCfg): bool {
    for b in 0..cfg.BlockCount() {
        t := Trunc[u32](b)
        row := cfg.LiveRow(t, 0)
        for j, w in cfg.LiveIn(t) {
            if row[j] != w {
                return false
            }
        }
    }
    return true
}

// Builds `rec` with the stub in an arena of its own, freed after: the index into a sweep's counts of what happened
// (0 built, 1 refused, 2 built with liveness views that disagree).
BldG1Outcome(sys: &System, rec: &lumen.CodeRecord, profs: []SiteProfile): layout.CompileError!int {
    var a := Arena.New(sys.heap) else { fail layout.CompileError.Internal() }
    defer a.Free()
    var g := helios_ir.Graph.New(&a)
    p := BldBuild(&a, rec, profs, mut g, DefaultStepBudget) else { return 1 }
    return if BldLiveAgrees(p.Builder().Cfg()) { 0 } else { 2 }
}

// Every one-byte change and every truncation of `rec`'s code, the code restored after each; counts builds and
// refusals into `n` (`BldG1Outcome`'s indexes).
BldG1Code(sys: &System, rec: mut lumen.CodeRecord, profs: []SiteProfile, n: mut [3]int): layout.CompileError!void {
    len := rec.code.Len()
    for i in 0..len {
        keep := rec.code[i]
        for v in 0..256 {
            rec.code[i] = Trunc[u8](v)
            n[try BldG1Outcome(sys, &*rec, profs)] += 1
        }
        rec.code[i] = keep
    }
    // Truncations, shortest first: each restores the bytes it cut.
    var tail: [64]u8 = [0; 64]
    for k in 1..len {
        for j in k..len {
            tail[j - k] = rec.code[j]
        }
        rec.code.Truncate(k)
        n[try BldG1Outcome(sys, &*rec, profs)] += 1
        for j in 0..len - k {
            rec.code.Push(tail[j]) else { fail layout.CompileError.Internal() }
        }
    }
}

// Every value from 0 to past the code's end for each bound of each handler entry of `rec`, one at a time.
BldG1Handlers(sys: &System, rec: mut lumen.CodeRecord, profs: []SiteProfile, n: mut [3]int): layout.CompileError!void {
    top := Trunc[u32](rec.code.Len() + 3)
    for i in 0..rec.handlers.Len() {
        keep := rec.handlers[i]
        for v in 0..top {
            for which in 0..3 {
                var h := keep
                if which == 0 {
                    h.start_pc = v
                } else if which == 1 {
                    h.end_pc = v
                } else {
                    h.handler_pc = v
                }
                rec.handlers[i] = h
                n[try BldG1Outcome(sys, &*rec, profs)] += 1
            }
        }
        rec.handlers[i] = keep
    }
}

test "L5-04 G1: every one-byte change, truncation and handler bound builds or is refused, never a panic" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    profs := try BldProfiles(&arena, 8, true)
    var n: [3]int = [0, 0, 0]
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    _ = try BldEmitLoop(mut cb)
    var loop := try cb.Build()
    try BldG1Code(sys, mut loop, profs[..], mut n)
    var cb2 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitNested(mut cb2)
    var nested := try cb2.Build()
    try BldG1Code(sys, mut nested, profs[..], mut n)
    try BldG1Handlers(sys, mut nested, profs[..], mut n)
    // The sweep reached both outcomes, every graph that built had its liveness views agree, and the unchanged
    // programs still build.
    Assert(n[0] > 0 && n[1] > 0 && n[2] == 0)
    Assert(try BldG1Outcome(sys, &loop, profs[..]) == 0 && try BldG1Outcome(sys, &nested, profs[..]) == 0)
}
