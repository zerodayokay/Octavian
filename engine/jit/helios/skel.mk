// Why: Helios O2's sea-of-nodes e-graph requires separating effectful skeleton operations and explicit guards from detached pure computation nodes.
// What: SkelSplit, SkelSplit.New, SkelSplit.NewWithSpectre, and SkelSplitProtected.New.
// How: Rewrites checked O1 arithmetic and pure-test checks into pure ops plus Guard nodes, assigns fixed alias classes to memory ops, detaches pure nodes for the e-graph, and optionally anchors Spectre-protected nodes in place.

import helios_ir
import layout

/// The skeleton split's state: the next node to visit and the node count when it started.
export struct SkelSplit {
    next: int
    end: int
    preserve_spectre: bool
}

/// The pass's state for `g`.
export SkelSplit.New(g: &helios_ir.Graph): SkelSplit {
    return SkelSplit(next: 0, end: g.NodeCount(), preserve_spectre: false)
}

/// Skeleton split with explicit `preserve_spectre`: keeps Spectre mask nodes anchored in their skeleton blocks.
export SkelSplit.NewWithSpectre(g: &helios_ir.Graph, preserve_spectre: bool): SkelSplit {
    return SkelSplit(next: 0, end: g.NodeCount(), preserve_spectre: preserve_spectre)
}

impl SteppedPass for SkelSplit {
    /// Splits up to `budget` nodes.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.next < self.end {
            n := Trunc[u32](self.next)
            self.next += 1
            left -= 1
            if helios_ir.IsLiveNode(&*g, n) && !g.IsFloating(n) {
                keep := self.preserve_spectre && HeliosIsSpectreMaskNode(&*g, n)
                try SkelSplitNodeWithPreserve(g, n, keep, self.preserve_spectre)
            }
        }
        return if self.next == self.end { StepResult.Done } else { StepResult.More }
    }
}

/// Spectre-hardened skeleton split keeping all `HeliosSpectreProtectedNodes` (masks, dynamic smear chains, and
/// bounds-guard comparisons) anchored in place instead of detaching them into the e-graph.
export view struct SkelSplitProtected {
    next: int
    end: int
    protected: []bool
}

/// Builds a Spectre-hardened skeleton split over `g`, storing its protected-node bitmap in `a`.
export SkelSplitProtected.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!SkelSplitProtected from a {
    prot := try HeliosSpectreProtectedNodes(a, g)
    return SkelSplitProtected(next: 0, end: g.NodeCount(), protected: prot)
}

impl SteppedPass for SkelSplitProtected {
    /// Splits up to `budget` nodes while preserving every Spectre-protected node in place.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.next < self.end {
            n := Trunc[u32](self.next)
            self.next += 1
            left -= 1
            if helios_ir.IsLiveNode(&*g, n) && !g.IsFloating(n) {
                keep := (int(n) < self.protected.Len() && self.protected[int(n)]) || HeliosIsSpectreMaskNode(&*g, n)
                try SkelSplitNodeWithPreserve(g, n, keep, true)
            }
        }
        return if self.next == self.end { StepResult.Done } else { StepResult.More }
    }
}

// The pure operation and pure test an O1 checked operation splits into, or none.
SkelCheckedParts(op: helios_ir.Op): ?SkelParts {
    return match op {
        .Int32AddChecked { some(SkelParts(op: helios_ir.Op.Int32Add, fits: helios_ir.Op.Int32AddFits)) }
        .Int32SubChecked { some(SkelParts(op: helios_ir.Op.Int32Sub, fits: helios_ir.Op.Int32SubFits)) }
        .Int32MulChecked { some(SkelParts(op: helios_ir.Op.Int32Mul, fits: helios_ir.Op.Int32MulFits)) }
        .Int32NegChecked { some(SkelParts(op: helios_ir.Op.Int32Neg, fits: helios_ir.Op.Int32NegFits)) }
        .Int32DivChecked { some(SkelParts(op: helios_ir.Op.Int32Div, fits: helios_ir.Op.Int32DivFits)) }
        .Int32ModChecked { some(SkelParts(op: helios_ir.Op.Int32Mod, fits: helios_ir.Op.Int32ModFits)) }
        _ { none }
    }
}

// An O1 checked operation's two pure parts.
struct SkelParts {
    op: helios_ir.Op
    fits: helios_ir.Op
}

// Steps 1 to 4 for placed node `n` (see the file comment).
SkelSplitNode(g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!void {
    try SkelSplitNodeWithPreserve(g, n, false, false)
}

SkelSplitNodeWithPreserve(g: mut helios_ir.Graph, n: helios_ir.NodeId, preserve_pure: bool, preserve_spectre: bool): layout.CompileError!void {
    op := g.Op(n)
    if op == helios_ir.Op.Phi || helios_ir.Info(op).terminator {
        return
    }
    // 1. O1's checked operations.
    if parts := SkelCheckedParts(op) {
        var ins := [helios_ir.NoNode; 2]
        k := g.InputCount(n)
        for j in 0..k {
            ins[j] = g.Input(n, j)
        }
        v := try g.Add(helios_ir.NoBlock, parts.op, g.RepOf(n), ins[0..k])
        ok := try g.Add(helios_ir.NoBlock, parts.fits, helios_ir.Rep.Bit, ins[0..k])
        try SkelGuard(g, n, ok)
        try g.ReplaceUses(n, v)
        try g.Remove(n)
        return
    }
    // 2. Checks whose test is pure.
    match op {
        .CheckTag {
            t := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.TagTest, helios_ir.Rep.Bit, g.NodeAt(n).imm, [g.Input(n, 0)][..])
            try SkelGuard(g, n, t)
            try g.Remove(n)
            return
        }
        .CheckBounds {
            if preserve_spectre {
                u := try g.InsertBefore(n, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [g.Input(n, 0)][..])
                lt := try g.InsertBefore(n, helios_ir.Op.Uint32Lt, helios_ir.Rep.Bit, [u, g.Input(n, 1)][..])
                try SkelGuard(g, n, lt)
                try g.Remove(n)
                return
            }
            u := try g.Add(helios_ir.NoBlock, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [g.Input(n, 0)][..])
            lt := try g.Add(helios_ir.NoBlock, helios_ir.Op.Uint32Lt, helios_ir.Rep.Bit, [u, g.Input(n, 1)][..])
            try SkelGuard(g, n, lt)
            try g.Remove(n)
            return
        }
        .CheckNotHole {
            hole := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Hole)), [g.Input(n, 0)][..])
            present := try g.Add(helios_ir.NoBlock, helios_ir.Op.BitNot, helios_ir.Rep.Bit, [hole][..])
            try SkelGuard(g, n, present)
            try g.Remove(n)
            return
        }
        _ {}
    }
    // 3. The alias classes a memory operation's op fixes.
    if g.NodeAt(n).locs.IsUnknown() {
        if locs := SkelLocs(op, g.NodeAt(n).imm) {
            try g.SetLocs(n, locs)
        }
    }
    // 4. Pure nodes leave the skeleton unless preserved (Spectre index masks stay anchored after checks).
    if helios_ir.Info(op).pure && !preserve_pure {
        try g.Unlink(n)
    }
}

// Puts a `Guard` on `cond` just before check `n`, with `n`'s check kind, frame state and site.
SkelGuard(g: mut helios_ir.Graph, n: helios_ir.NodeId, cond: helios_ir.NodeId): layout.CompileError!void {
    nd := *g.NodeAt(n)
    guard := try g.InsertBefore(n, helios_ir.Op.Guard, helios_ir.Rep.None, [cond][..])
    try g.SetCheckKind(guard, nd.check)
    try g.SetFrameState(guard, nd.frame_state)
    if nd.site != helios_ir.NoSite {
        s := g.SiteOf(n)
        try g.SetSite(guard, s.code, s.offset)
    }
}

// The location set an op fixes for its accesses (step 3), or none.
SkelLocs(op: helios_ir.Op, imm: u64): ?helios_ir.LocSet {
    return match op {
        .LoadElement | .StoreElement | .LoadTypedArray | .StoreTypedArray { some(helios_ir.LocSet.Elements(Trunc[u8](imm))) }
        .LoadGlobal | .StoreGlobal { some(helios_ir.LocSet.Globals()) }
        .StringLength | .StringCodeUnit { some(helios_ir.LocSet.Empty()) }
        .OsrValue { some(helios_ir.LocSet.Frame()) }
        _ { none }
    }
}
