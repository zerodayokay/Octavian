// Why: the IR verifier must never panic on malformed, detached, forwarded, or partially mutated graphs.
//
// What: panic-freedom fuzz test running all SSA verifier rows over randomly generated and mutated Graphs.
//
// How: builds random control-flow graphs with deterministic PRNG, applies structural mutations (removes,
// forwards, rep changes, detached nodes, dead blocks), and runs FirstFinding without panicking.

import helios_ir
import layout

// A xorshift64 state, so every run builds the same graphs.
struct SsaRand {
    s: u64
}

SsaRand.Next(mut self, n: int): int {
    self.s = self.s ^ (self.s << 13)
    self.s = self.s ^ (self.s >> 7)
    self.s = self.s ^ (self.s << 17)
    return Trunc[int](self.s % Cast[u64](n))
}

// The ops the generator picks from: pure, effectful, checks, calls, and ones no pass should leave on a list.
const SsaFuzzOps: [16]helios_ir.Op = [
    helios_ir.Op.ConstInt32, helios_ir.Op.Int32Add, helios_ir.Op.Param, helios_ir.Op.UnboxIndex,
    helios_ir.Op.DecodeIndex, helios_ir.Op.LoadRaw, helios_ir.Op.LoadField, helios_ir.Op.StoreField,
    helios_ir.Op.CallRuntime, helios_ir.Op.Poll, helios_ir.Op.CheckTag, helios_ir.Op.Guard, helios_ir.Op.TagTest,
    helios_ir.Op.AllocObject, helios_ir.Op.Copy, helios_ir.Op.Return,
]

// A random node id of `g`, or NoNode.
SsaAnyNode(g: &helios_ir.Graph, r: mut SsaRand): helios_ir.NodeId {
    if g.NodeCount() == 0 || r.Next(8) == 0 {
        return helios_ir.NoNode
    }
    return Trunc[u32](r.Next(g.NodeCount()))
}

// Builds one random graph of up to six blocks in `g`; a builder that refuses a step ends the building (the refusal
// is G1 too), and the graph so far is verified.
SsaFuzzGraph(g: mut helios_ir.Graph, r: mut SsaRand): layout.CompileError!void {
    nb := 1 + r.Next(6)
    for _ in 0..nb {
        _ = try g.AddBlock()
    }
    for _ in 0..r.Next(24) {
        b := Trunc[u32](r.Next(nb))
        op := SsaFuzzOps[r.Next(SsaFuzzOps.Len())]
        k := r.Next(4)
        var ins: [3]helios_ir.NodeId = [helios_ir.NoNode; 3]
        for i in 0..k {
            if i < 3 {
                ins[i] = SsaAnyNode(&*g, r)
            }
        }
        place := if r.Next(5) == 0 { helios_ir.NoBlock } else { b }
        reps := [helios_ir.Rep.Tagged, helios_ir.Rep.Int32, helios_ir.Rep.Addr, helios_ir.Rep.Bit, helios_ir.Rep.None]
        n := try g.Add(place, op, reps[r.Next(5)], ins[0..k])
        if r.Next(3) == 0 {
            vals := [SsaAnyNode(&*g, r), SsaAnyNode(&*g, r), SsaAnyNode(&*g, r), SsaAnyNode(&*g, r), SsaAnyNode(&*g, r)]
            parent := if g.FrameStateCount() > 0 && r.Next(2) == 0 { Trunc[u32](r.Next(g.FrameStateCount())) } else { helios_ir.NoFrameState }
            fs := try g.InternFrameState(0, Trunc[u32](r.Next(9)), parent, Trunc[u32](r.Next(3)), vals[..])
            try g.SetFrameState(n, fs)
        }
        if r.Next(4) == 0 {
            try g.SetFlags(n, Trunc[u8](r.Next(16)))
        }
    }
    for i in 0..nb {
        b := Trunc[u32](i)
        t := Trunc[u32](r.Next(nb))
        u := Trunc[u32](r.Next(nb))
        match r.Next(6) {
            0 { _ = try g.SetJump(b, t) }
            1 { _ = try g.SetBranch(b, SsaAnyNode(&*g, r), t, u) }
            2 { _ = try g.SetReturn(b, SsaAnyNode(&*g, r)) }
            3 { _ = try g.SetSwitch(b, SsaAnyNode(&*g, r), [u32(1)][..], [t][..], u) }
            4 { _ = try g.SetReturnSentinel(b, helios_ir.SentinelExc) }
            _ {}
        }
        if r.Next(3) == 0 {
            p := try g.AddPhi(t, helios_ir.Rep.Tagged)
            if g.InputCount(p) > 0 {
                try g.SetInput(p, r.Next(g.InputCount(p)), SsaAnyNode(&*g, r))
            }
        }
    }
}

// Mutates `g` as a buggy pass might: one of detach, remove, forward, re-type, re-point, or drop a block.
SsaFuzzMutate(g: mut helios_ir.Graph, r: mut SsaRand): layout.CompileError!void {
    n := SsaAnyNode(&*g, r)
    if n == helios_ir.NoNode {
        return
    }
    match r.Next(7) {
        0 { try g.Unlink(n) }
        1 { try g.Remove(n) }
        2 {
            m := SsaAnyNode(&*g, r)
            if m != helios_ir.NoNode {
                try g.ReplaceUses(n, m)
            }
        }
        3 { try g.SetRep(n, helios_ir.Rep.Addr) }
        4 { try g.SetEffect(n, helios_ir.Effect.Pure) }
        5 {
            if g.InputCount(n) > 0 {
                try g.SetInput(n, 0, SsaAnyNode(&*g, r))
            }
        }
        _ { try g.RemoveBlock(Trunc[u32](r.Next(g.BlockCount()))) }
    }
}

test "L5-03 verify: no random or mutated graph makes a row panic (G1)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var r := SsaRand(s: 0x9E37_79B9_7F4A_7C15)
    var found := 0
    for _ in 0..3000 {
        var scratch := try Arena.NewIn(arena.Alloc())
        defer scratch.Free()
        var g := helios_ir.Graph.New(&scratch)
        // A refused step (G1) ends the building or the mutations early; what was built is verified.
        built := match SsaFuzzGraph(mut g, mut r) {
            ok(_) { true }
            err(_) { false }
        }
        for _ in 0..r.Next(4) {
            mutated := match SsaFuzzMutate(mut g, mut r) {
                ok(_) { true }
                err(_) { false }
            }
            _ = mutated
        }
        _ = built
        f := try FirstFinding(&g, &scratch)
        found += if f.IsSome() { 1 } else { 0 }
        _ = CheckCallEdges(&g)
        _ = CheckPurity(&g)
        _ = try CheckAddrSafepoints(&g, &scratch)
        g.CompactForwarding()
        _ = try FirstFinding(&g, &scratch)
    }
    // Nearly every random graph breaks some row; the rows report it rather than crash.
    Assert(found > 2500)
}
