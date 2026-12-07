// Escape analysis's merges (see pea.mk; 12 6.7): a block's entry state from its predecessors' exit states, and in an
// apply round the phis and the materializations on its edges.
//
// An object virtual with one shape, the same written slots and one representation per slot on every edge stays
// virtual (unless the block is a forced loop header), with one phi per slot whose values differ; an object absent on
// some edge is absent; any other object is materialized on each edge where it is still virtual. An edge also materializes what a phi operand on it
// lets escape (an original phi, or a slot phi whose operand is a virtual object's alias), and every escape closes
// over fields, so the sets are grown to a fixpoint. A materialization on an edge whose predecessor has other
// successors goes in a block split into the edge, so no other path sees it.

import helios_ir
import layout

// True when block `start` or any block reachable from it may observe any tracked candidate (directly, through an
// original phi, through a `mayref` operand/cone, through a FrameState, or via a node/FrameState created by `Apply`).
// Returns the identical result across `Dry` and `Apply` rounds so dead merges (e.g., `exc_block`/`term_block` or
// peeled sentinel blocks leading only to `ReturnSentinel`) never force dead materializations on `before_term_test` edges.
PeaPass.ReachableTracked(mut self, g: &helios_ir.Graph, start: helios_ir.BlockId): layout.CompileError!bool {
    nb := g.BlockCount()
    var seen_bits: [64]u64 = [0; 64]
    var seen_big := if nb > 4096 { try PeaFlags(self.arena, nb) } else { try PeaFlags(self.arena, 0) }
    var fast_q: [256]helios_ir.BlockId = [0; 256]
    var fast_len := 1
    fast_q[0] = start
    var spill_q := List[helios_ir.BlockId].New(self.arena)
    if nb <= 4096 {
        seen_bits[int(start) >> 6] |= u64(1) << (int(start) & 63)
    } else {
        seen_big[int(start)] = true
    }
    for fast_len > 0 || spill_q.Len() > 0 {
        q := if spill_q.Len() > 0 {
            spill_q.Pop() else { break }
        } else {
            fast_len -= 1
            fast_q[fast_len]
        }
        var ph := g.FirstPhi(q)
        for ph != helios_ir.NoNode {
            if helios_ir.IsLiveNode(g, ph) {
                if int(ph) >= self.norig || self.alias[int(ph)] != PeaNoAlias {
                    return true
                }
                for k in 0..g.InputCount(ph) {
                    d := g.Input(ph, k)
                    if d != helios_ir.NoNode && (int(d) >= self.norig || self.Tracked(d) || self.Tracked(self.Res(g, d))) {
                        return true
                    }
                }
            }
            ph = g.Next(ph)
        }
        var n := g.First(q)
        for n != helios_ir.NoNode {
            if helios_ir.IsLiveNode(g, n) {
                if int(n) >= self.norig || self.cand[int(n)] != PeaNoVirt {
                    return true
                }
                // `LoadField` transiently writes an ephemeral `PeaElems` alias cleared in `Transfer` on each round,
                // so always inspect its operands instead of skipping on stale `self.alias[n]` from a prior Dry round.
                if self.alias[int(n)] == PeaNoAlias || g.Op(n) == helios_ir.Op.LoadField {
                    for k in 0..g.InputCount(n) {
                        d := g.Input(n, k)
                        if d != helios_ir.NoNode && (int(d) >= self.norig || self.Tracked(d) || self.Tracked(self.Res(g, d))) {
                            return true
                        }
                    }
                    fs := g.NodeAt(n).frame_state
                    if fs != helios_ir.NoFrameState && (int(fs) >= self.fs_refs.Len() || (try self.ChainTracked(g, fs))) {
                        return true
                    }
                }
            }
            n = g.Next(n)
        }
        t := g.Terminator(q)
        if t != helios_ir.NoNode && helios_ir.IsLiveNode(g, t) {
            if int(t) >= self.norig {
                return true
            }
            for k in 0..g.InputCount(t) {
                d := g.Input(t, k)
                if d != helios_ir.NoNode && (int(d) >= self.norig || self.Tracked(d) || self.Tracked(self.Res(g, d))) {
                    return true
                }
            }
            fs := g.NodeAt(t).frame_state
            if fs != helios_ir.NoFrameState && (int(fs) >= self.fs_refs.Len() || (try self.ChainTracked(g, fs))) {
                return true
            }
        }
        for s in g.Succs(q) {
            si := int(s)
            already := if nb <= 4096 { (seen_bits[si >> 6] & (u64(1) << (si & 63))) != 0 } else { seen_big[si] }
            if !already {
                if nb <= 4096 {
                    seen_bits[si >> 6] |= u64(1) << (si & 63)
                } else {
                    seen_big[si] = true
                }
                if fast_len < 256 {
                    fast_q[fast_len] = s
                    fast_len += 1
                } else {
                    spill_q.Push(s) else { fail helios_ir.LimitError() }
                }
            }
        }
    }
    return false
}

// The entry state of block `b` in the current working state.
PeaPass.Enter(mut self, g: mut helios_ir.Graph, b: helios_ir.BlockId, apply: bool): layout.CompileError!void {
    self.preds.Clear()
    for p in g.Preds(b) {
        self.preds.Push(p) else { fail helios_ir.LimitError() }
    }
    np := self.preds.Len()
    if b == helios_ir.EntryBlock || np == 0 {
        self.ClearCurrent()
        return
    }
    self.esc.Clear()
    self.dirty_work[PeaCur] = 0
    for i in 0..np {
        self.esc.Push(0) else { fail helios_ir.LimitError() }
        if self.arrays != 0 && self.Usable(i) {
            self.dirty_work[PeaCur] |= self.dirty_out[int(self.preds[i])]
        }
    }
    dead_merge := np >= 2 && !(try self.ReachableTracked(&*g, b))
    for {
        if dead_merge {
            self.ClearCurrent()
        } else {
            self.MeetStatus(&*g, b)
        }
        self.FindSlotPhis(&*g, b, apply)
        var grew := false
        if !dead_merge {
            for i in 0..np {
                if !self.Usable(i) {
                    continue
                }
                add := try self.EdgeEscapes(&*g, b, i)
                if (add & ~self.esc[i]) != 0 {
                    self.esc[i] |= add
                    grew = true
                }
            }
        }
        if !grew {
            break
        }
    }
    if apply {
        try self.EnterApply(g, b)
    } else {
        self.EnterDry(&*g, b)
    }
}

// Every object absent: the entry block's state.
PeaPass.ClearCurrent(mut self) {
    self.dirty_work[PeaCur] = 0
    for v in 0..self.nv {
        self.SetStatus(PeaCur, v, PeaAbsent)
        self.SetInfo(PeaCur, v, 0)
    }
    for i in 0..self.ns {
        self.work.slots[i] = helios_ir.NoNode
    }
}

// True when predecessor edge `i` has an exit state: a reachable predecessor walked in this or an earlier round.
PeaPass.Usable(&self, i: int): bool {
    p := self.preds[i]
    return self.rpo.Reachable(p) && self.have[int(p)]
}

// True when predecessor edge `i` of `b` is a back edge.
PeaPass.Back(&self, b: helios_ir.BlockId, i: int): bool {
    return self.rpo.index[int(self.preds[i])] >= self.rpo.index[int(b)]
}

// The status of `v` on edge `i`, counting the edge's escapes.
PeaPass.EdgeStatus(&self, i: int, v: int): u8 {
    if (self.esc[i] & PeaBit(v)) != 0 {
        return PeaMat
    }
    return self.OutStatus(self.preds[i], v)
}

// The entry statuses of `b` (and a virtual object's shape) from the usable edges and their escapes.
PeaPass.MeetStatus(mut self, g: &helios_ir.Graph, b: helios_ir.BlockId) {
    for v in 0..self.nv {
        var res := PeaVirtual
        var first := -1
        var first_v := v
        for i in 0..self.preds.Len() {
            if !self.Usable(i) {
                continue
            }
            sv := self.SourceVirt(g, b, v, i)
            s := self.EdgeStatus(i, sv)
            if s == PeaAbsent {
                res = PeaAbsent
                break
            }
            if s != PeaVirtual {
                res = PeaMat
            } else if first < 0 {
                first = i
                first_v = sv
            } else if res == PeaVirtual && !self.SameShapeBetween(g, first_v, self.preds[first], sv, self.preds[i]) {
                res = PeaMat
            }
        }
        if res == PeaVirtual && self.forced[int(b)] {
            res = PeaMat
        }
        self.SetStatus(PeaCur, v, res)
        self.SetInfo(PeaCur, v, if res == PeaVirtual && first >= 0 { self.OutInfo(self.preds[first], first_v) } else { 0 })
    }
}

// True when `v1` at `p`'s exit and `v2` at `q`'s exit have one shape and the same written slots, each differing slot's
// values of one representation (so a slot phi is well formed).
PeaPass.SameShapeBetween(&self, g: &helios_ir.Graph, v1: int, p: helios_ir.BlockId, v2: int, q: helios_ir.BlockId): bool {
    if self.OutInfo(p, v1) != self.OutInfo(q, v2) {
        return false
    }
    c1 := int(self.virts[v1].cap)
    c2 := int(self.virts[v2].cap)
    cap := if c1 > c2 { c1 } else { c2 }
    for k in 0..cap {
        x := self.SafeOutField(p, v1, k)
        y := self.SafeOutField(q, v2, k)
        if (x == helios_ir.NoNode) != (y == helios_ir.NoNode) {
            return false
        }
        if x != y && x != helios_ir.NoNode && self.SlotRep(g, x) != self.SlotRep(g, y) {
            return false
        }
    }
    return true
}

// Compute whether a slot needs a phi once per meet, rather than re-walking the same predecessors for each edge.
PeaPass.FindSlotPhis(mut self, g: &helios_ir.Graph, b: helios_ir.BlockId, apply: bool) {
    for v in 0..self.nv {
        if self.Status(PeaCur, v) == PeaVirtual {
            vt := self.virts[v]
            for k in 0..int(vt.cap) {
                self.slot_phi[int(vt.at) + k] = self.SlotIsPhi(g, b, v, k, apply)
            }
        }
    }
}

// True when slot `k` of `v`, virtual at `b`'s entry, needs a phi: its values differ on the usable edges, or, in an
// apply round at a loop header, the last dry round found them differ.
PeaPass.SlotIsPhi(&self, g: &helios_ir.Graph, b: helios_ir.BlockId, v: int, k: int, apply: bool): bool {
    if apply && self.header[int(b)] {
        return PeaIsMarker(self.hin[int(self.hidx[int(b)]) * self.ns + int(self.virts[v].at) + k])
    }
    var first := helios_ir.NoNode
    var seen := false
    for i in 0..self.preds.Len() {
        if !self.Usable(i) {
            continue
        }
        sv := self.SourceVirt(g, b, v, i)
        x := self.SafeOutField(self.preds[i], sv, k)
        if !seen {
            first = x
            seen = true
        } else if x != first {
            return true
        }
    }
    return false
}

// What edge `i` of `b` must materialize beyond its current escapes: objects materialized at the entry but virtual
// on the edge, and what the edge's phi operands let escape, closed over fields.
PeaPass.EdgeEscapes(mut self, g: &helios_ir.Graph, b: helios_ir.BlockId, i: int): layout.CompileError!u64 {
    p := self.preds[i]
    self.Load(PeaTmp, p)
    for v in 0..self.nv {
        if (self.esc[i] & PeaBit(v)) != 0 {
            self.SetStatus(PeaTmp, v, PeaMat)
        }
    }
    var add: u64 = 0
    for v in 0..self.nv {
        sv := self.SourceVirt(g, b, v, i)
        if self.Status(PeaCur, v) == PeaMat && self.Status(PeaTmp, sv) == PeaVirtual {
            add |= PeaBit(sv)
        }
        if self.Status(PeaCur, v) != PeaVirtual {
            continue
        }
        for k in 0..int(self.virts[v].cap) {
            x := self.SafeSlotOf(PeaTmp, sv, k)
            if x != helios_ir.NoNode && self.slot_phi[int(self.virts[v].at) + k] {
                add |= try self.Collect(g, x, PeaTmp)
            }
        }
    }
    var ph := g.FirstPhi(b)
    for ph != helios_ir.NoNode {
        if int(ph) < self.norig && self.alias[int(ph)] == PeaNoAlias && i < g.InputCount(ph) {
            add |= try self.Collect(g, g.Input(ph, i), PeaTmp)
        }
        ph = g.Next(ph)
    }
    return try self.Closure(g, PeaTmp, add)
}

// A dry round's entry fields: a virtual object's slot keeps the edges' common value, or the marker of a phi (of the
// edges' one representation); a loop header keeps them, and its statuses, for the apply round.
PeaPass.EnterDry(mut self, g: &helios_ir.Graph, b: helios_ir.BlockId) {
    hdr := self.header[int(b)]
    for v in 0..self.nv {
        virtual := self.Status(PeaCur, v) == PeaVirtual
        for k in 0..int(self.virts[v].cap) {
            var x := helios_ir.NoNode
            if virtual {
                x = self.FirstField(g, b, v, k)
                if x != helios_ir.NoNode && self.slot_phi[int(self.virts[v].at) + k] {
                    x = PeaMarkerOf(self.SlotRep(g, x))
                }
            }
            self.SetSlot(PeaCur, v, k, x)
            if hdr {
                self.hin[int(self.hidx[int(b)]) * self.ns + int(self.virts[v].at) + k] = x
            }
        }
        if hdr {
            self.hst[int(self.hidx[int(b)]) * self.nv + v] = u32(self.Status(PeaCur, v))
        }
    }
}

// Slot `k` of `v` on the first usable edge.
PeaPass.FirstField(&self, g: &helios_ir.Graph, b: helios_ir.BlockId, v: int, k: int): u32 {
    for i in 0..self.preds.Len() {
        if self.Usable(i) {
            sv := self.SourceVirt(g, b, v, i)
            return self.SafeOutField(self.preds[i], sv, k)
        }
    }
    return helios_ir.NoNode
}

// An apply round's entry: the slot phis (and a loop header's phis of materialized nodes), then each forward edge's
// materializations and phi operands, then the phis of materialized nodes that differ on the edges.
PeaPass.EnterApply(mut self, g: mut helios_ir.Graph, b: helios_ir.BlockId): layout.CompileError!void {
    start := self.phis.Len()
    hdr := self.header[int(b)]
    for v in 0..self.nv {
        s := self.Status(PeaCur, v)
        for k in 0..int(self.virts[v].cap) {
            var x := helios_ir.NoNode
            if s == PeaVirtual {
                x = self.FirstForwardField(&*g, b, v, k)
                if x != helios_ir.NoNode && self.slot_phi[int(self.virts[v].at) + k] {
                    x = try self.NewPhi(g, b, v, k, g.RepOf(self.Res(&*g, x)))
                }
            }
            self.SetSlot(PeaCur, v, k, x)
        }
        if s == PeaMat && hdr {
            self.SetInfo(PeaCur, v, try self.NewPhi(g, b, v, -1, helios_ir.Rep.Index32))
        }
    }
    self.edge_m.Clear()
    for i in 0..self.preds.Len() {
        for _ in 0..self.nv {
            self.edge_m.Push(helios_ir.NoNode) else { fail helios_ir.LimitError() }
        }
        if self.Usable(i) && !self.Back(b, i) {
            try self.ApplyEdge(g, b, i, start)
        }
    }
    if !hdr {
        try self.MergeMaterialized(g, b)
    }
    try self.FillUnreachable(g, b, start)
    self.phi_at[int(b)] = Trunc[u32](start)
    self.phi_n[int(b)] = Trunc[u32](self.phis.Len() - start)
    if hdr {
        for v in 0..self.nv {
            self.hst[int(self.hidx[int(b)]) * self.nv + v] = u32(self.Status(PeaCur, v))
        }
    }
}

// Slot `k` of `v` on the first usable forward edge of `b` (a loop header's back edges hold dry values).
PeaPass.FirstForwardField(&self, g: &helios_ir.Graph, b: helios_ir.BlockId, v: int, k: int): u32 {
    for i in 0..self.preds.Len() {
        if self.Usable(i) && !self.Back(b, i) {
            sv := self.SourceVirt(g, b, v, i)
            return self.SafeOutField(self.preds[i], sv, k)
        }
    }
    return helios_ir.NoNode
}

// A phi of `rep` at `b` for slot `k` of `v` (-1: its materialized node), with no operands filled.
PeaPass.NewPhi(mut self, g: mut helios_ir.Graph, b: helios_ir.BlockId, v: int, k: int, rep: helios_ir.Rep): layout.CompileError!helios_ir.NodeId {
    phi := try g.AddPhi(b, rep)
    self.phis.Push(PeaPhi(block: b, v: Trunc[u32](v), slot: k, phi: phi)) else { fail helios_ir.LimitError() }
    return phi
}

// Forward edge `i` of `b` in an apply round: its escapes materialized (in a split block when its predecessor has
// other successors), then the operands it gives this block's new phis (from `start`) and original phis.
PeaPass.ApplyEdge(mut self, g: mut helios_ir.Graph, b: helios_ir.BlockId, i: int, start: int): layout.CompileError!void {
    p := self.preds[i]
    self.Load(PeaTmp, p)
    esc := self.esc[i]
    try self.EmitEdge(g, p, -1, esc, b, i, start, self.phis.Len())
    for v in 0..self.nv {
        self.edge_m[i * self.nv + v] = self.Info(PeaTmp, v)
    }
}

// Materialize escaping objects and then fill the phis. A reload in FillEdge can need an edge block even when
// no object escapes here. Keep the original terminator as an anchor so one edge gets at most one split.
PeaPass.EmitEdge(mut self, g: mut helios_ir.Graph, p: helios_ir.BlockId, slot: int, esc: u64, b: helios_ir.BlockId, i: int, from: int, to: int): layout.CompileError!void {
    at := g.Terminator(p)
    self.edge_at = at
    self.edge_slot = slot
    self.edge_to = b
    self.edge_pred = i
    defer { self.edge_at = helios_ir.NoNode }
    if esc != 0 {
        try self.Materialize(g, PeaTmp, esc, at, true)
    }
    try self.FillEdge(g, b, i, from, to, at)
}

// The first effect on a branching edge splits it; subsequent effects use the same split block. A materialization
// needed on the sentinel path before the TERM test has no legal placement on that edge.
PeaPass.EffectAnchor(mut self, g: mut helios_ir.Graph, at: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    if at != self.edge_at {
        if at != helios_ir.NoNode && int(at) < self.norig && self.protected_anchor[int(at)] {
            fail helios_ir.UnsupportedError()
        }
        return at
    }
    p := g.NodeAt(at).block
    if g.Succs(p).Len() == 1 {
        if self.before_term_test[int(p)] {
            fail helios_ir.UnsupportedError()
        }
        return at
    }
    if self.edge_slot < 0 {
        self.edge_slot = PeaEdgeSlot(&*g, self.edge_to, p, self.edge_pred)
        if self.edge_slot < 0 {
            fail layout.CompileError.Internal()
        }
    }
    if self.edge_slot == 0 && self.before_term_test[int(p)] {
        fail helios_ir.UnsupportedError()
    }
    split := g.Succs(p)[self.edge_slot]
    if int(split) >= self.nb {
        return g.Terminator(split)
    }
    return g.Terminator(try g.SplitEdge(p, self.edge_slot))
}

// The operands edge `i` of `b` gives the phis made at `b` (entries `from` to `to` of `phis`) and `b`'s original
// phis, read in working state `PeaTmp` (the edge's exit state, its escapes materialized).
PeaPass.FillEdge(mut self, g: mut helios_ir.Graph, b: helios_ir.BlockId, i: int, from: int, to: int, at: helios_ir.NodeId): layout.CompileError!void {
    for e in from..to {
        en := self.phis[e]
        sv := self.SourceVirt(&*g, b, int(en.v), i)
        y := if en.slot >= 0 { try self.Rebuild(g, self.SafeSlotOf(PeaTmp, sv, en.slot), PeaTmp, at) } else { self.Info(PeaTmp, sv) }
        try g.SetInput(en.phi, i, y)
    }
    var ph := g.FirstPhi(b)
    for ph != helios_ir.NoNode {
        if int(ph) < self.norig && self.alias[int(ph)] == PeaNoAlias && i < g.InputCount(ph) {
            d := g.Input(ph, i)
            y := try self.Rebuild(g, d, PeaTmp, at)
            if y != d {
                try g.SetInput(ph, i, y)
            }
        }
        ph = g.Next(ph)
    }
}

// At a merge that is no loop header, a materialized object's node: the edges' common node, else a phi of them.
PeaPass.MergeMaterialized(mut self, g: mut helios_ir.Graph, b: helios_ir.BlockId): layout.CompileError!void {
    for v in 0..self.nv {
        if self.Status(PeaCur, v) != PeaMat {
            continue
        }
        var m := helios_ir.NoNode
        var differ := false
        for i in 0..self.preds.Len() {
            if !self.Usable(i) {
                continue
            }
            x := self.edge_m[i * self.nv + v]
            if m == helios_ir.NoNode {
                m = x
            } else if x != m {
                differ = true
            }
        }
        if differ {
            phi := try self.NewPhi(g, b, v, -1, helios_ir.Rep.Index32)
            for i in 0..self.preds.Len() {
                if self.Usable(i) {
                    try g.SetInput(phi, i, self.edge_m[i * self.nv + v])
                }
            }
            m = phi
        }
        self.SetInfo(PeaCur, v, m)
    }
}

// Gives every phi made at `b` an operand on each unreachable edge, and every original phi one where its operand
// there may name a candidate (which `Finish` removes): the operand of its first filled usable forward edge, which
// this round has rewritten (a back edge's is rewritten only when its source is walked). No run takes such an edge,
// so any value that is defined serves.
PeaPass.FillUnreachable(mut self, g: mut helios_ir.Graph, b: helios_ir.BlockId, start: int): layout.CompileError!void {
    for e in start..self.phis.Len() {
        phi := self.phis[e].phi
        try self.FillUnreachableOf(g, phi, false)
    }
    var ph := g.FirstPhi(b)
    for ph != helios_ir.NoNode {
        if int(ph) < self.norig && self.alias[int(ph)] == PeaNoAlias {
            try self.FillUnreachableOf(g, ph, true)
        }
        ph = g.Next(ph)
    }
}

// Phi `phi`'s operands on the unreachable edges of the block entered (only those that may name a candidate when
// `tracked_only`).
PeaPass.FillUnreachableOf(mut self, g: mut helios_ir.Graph, phi: helios_ir.NodeId, tracked_only: bool): layout.CompileError!void {
    b := g.NodeAt(phi).block
    var any := helios_ir.NoNode
    for i in 0..self.preds.Len() {
        if self.Usable(i) && !self.Back(b, i) && g.Input(phi, i) != helios_ir.NoNode {
            any = g.Input(phi, i)
            break
        }
    }
    for i in 0..self.preds.Len() {
        if !self.rpo.Reachable(self.preds[i]) && (!tracked_only || self.Tracked(self.Res(&*g, g.Input(phi, i)))) {
            try g.SetInput(phi, i, any)
        }
    }
}

// After walking `p` in an apply round, its back edges into loop headers: the converged escapes materialized (a
// split block when `p` has other successors), then the operands of the header's phis on that edge.
PeaPass.CloseBackEdges(mut self, g: mut helios_ir.Graph, p: helios_ir.BlockId): layout.CompileError!void {
    for j in 0..g.Succs(p).Len() {
        s := g.Succs(p)[j]
        if !self.header[int(s)] || self.rpo.index[int(p)] < self.rpo.index[int(s)] {
            continue
        }
        i := PeaPredEdge(&*g, s, p, j)
        self.CopyWork(PeaTmp, PeaCur)
        from := int(self.phi_at[int(s)])
        to := from + int(self.phi_n[int(s)])
        add := try self.BackEscapes(&*g, s, i, from, to)
        try self.EmitEdge(g, p, j, add, s, i, from, to)
    }
}

// The escapes of back edge `i` into header `s` in working state `PeaTmp`, by the header's converged statuses.
PeaPass.BackEscapes(mut self, g: &helios_ir.Graph, s: helios_ir.BlockId, i: int, from: int, to: int): layout.CompileError!u64 {
    h := int(self.hidx[int(s)])
    var add: u64 = 0
    for v in 0..self.nv {
        sv := self.SourceVirt(g, s, v, i)
        if self.hst[h * self.nv + v] == u32(PeaMat) && self.Status(PeaTmp, sv) == PeaVirtual {
            add |= PeaBit(sv)
        }
    }
    for e in from..to {
        en := self.phis[e]
        if en.slot >= 0 {
            sv := self.SourceVirt(g, s, int(en.v), i)
            add |= try self.Collect(g, self.SafeSlotOf(PeaTmp, sv, en.slot), PeaTmp)
        }
    }
    var ph := g.FirstPhi(s)
    for ph != helios_ir.NoNode {
        if int(ph) < self.norig && self.alias[int(ph)] == PeaNoAlias && i < g.InputCount(ph) {
            add |= try self.Collect(g, g.Input(ph, i), PeaTmp)
        }
        ph = g.Next(ph)
    }
    return try self.Closure(g, PeaTmp, add)
}

// The successor slot of `p` that is predecessor edge `i` of `b`: the same occurrence of `b` among `p`'s successors
// as of `p` among `b`'s predecessors before `i`.
PeaEdgeSlot(g: &helios_ir.Graph, b: helios_ir.BlockId, p: helios_ir.BlockId, i: int): int {
    succs := g.Succs(p)
    var first := -1
    var repeated := false
    for j, s in succs {
        if s == b {
            if first >= 0 {
                repeated = true
                break
            }
            first = j
        }
    }
    if !repeated {
        return first
    }
    preds := g.Preds(b)
    var nth := 0
    for k in 0..i {
        if preds[k] == p {
            nth += 1
        }
    }
    for j in first..succs.Len() {
        if succs[j] == b {
            if nth == 0 {
                return j
            }
            nth -= 1
        }
    }
    return -1
}

// The predecessor edge of `s` that successor slot `j` of `p` is.
PeaPredEdge(g: &helios_ir.Graph, s: helios_ir.BlockId, p: helios_ir.BlockId, j: int): int {
    succs := g.Succs(p)
    var nth := 0
    for k in 0..j {
        if succs[k] == s {
            nth += 1
        }
    }
    for i, q in g.Preds(s) {
        if q == p {
            if nth == 0 {
                return i
            }
            nth -= 1
        }
    }
    return 0
}

// The end of the pass: a phi it made whose operands are one value (or itself) is replaced by that value; the
// candidates' allocations, their aliases and the loads of virtual elements stores go; BR4 is checked again where a
// materialization sits inside a block; dead-node removal (the next phase) takes the pure cones the rewritten uses
// no longer read; J33's map covers every node.
PeaPass.Finish(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    var again := true
    for again {
        again = false
        for e in 0..self.phis.Len() {
            phi := self.phis[e].phi
            if !helios_ir.IsLiveNode(&*g, phi) {
                continue
            }
            if x := PeaTrivial(&*g, phi) {
                try g.ReplaceUses(phi, x)
                try g.Remove(phi)
                again = true
            }
        }
    }
    for n in self.dead {
        if helios_ir.IsLiveNode(&*g, n) {
            try g.Remove(n)
        }
    }
    for i in 0..self.norig {
        n := Trunc[u32](i)
        if self.alias[i] != PeaNoAlias && helios_ir.IsLiveNode(&*g, n) {
            try g.Remove(n)
        }
    }
    try self.RecheckInitStores(g)
    self.sweep = try DeadNodes.New(self.arena, &*g)
    for self.virt_of.Len() < g.NodeCount() {
        self.virt_of.Push(PeaNoVirt) else { fail helios_ir.LimitError() }
    }
}

// The one value phi `phi` stands for when every operand is it or itself, else none.
PeaTrivial(g: &helios_ir.Graph, phi: helios_ir.NodeId): ?helios_ir.NodeId {
    var x := helios_ir.NoNode
    for k in 0..g.InputCount(phi) {
        d := g.Input(phi, k)
        if d == phi || d == helios_ir.NoNode || d == x {
            continue
        }
        if x != helios_ir.NoNode {
            return none
        }
        x = d
    }
    return if x == helios_ir.NoNode { none } else { some(x) }
}
