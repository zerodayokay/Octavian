// Escape analysis's preparation (see pea.mk): the candidates, the nodes that alias a candidate's reference, the
// nodes that may hold one, the loop headers, and the state arrays. O(nodes + operands + blocks + edges).

import helios_ir
import layout

// Makes every modelled allocation of a reachable block a candidate, up to `PeaMaxVirtual`.
PeaPass.FindCandidates(mut self, g: &helios_ir.Graph): layout.CompileError!void {
    for i in 0..g.NodeCount() {
        if self.virts.Len() == PeaMaxVirtual {
            break
        }
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) || g.IsFloating(n) {
            continue
        }
        b := g.NodeAt(n).block
        if !self.rpo.Reachable(b) {
            continue
        }
        var kind := PeaKind.Object
        var cap := -1
        var imm: u64 = 0
        match g.Op(n) {
            .AllocObject {
                raw_imm := g.NodeAt(n).imm
                s := self.shapes.Find(raw_imm & 0xFFFF_FFFF)
                if s >= 0 {
                    cap = self.shapes.Capacity(Trunc[u32](s))
                    // Preserve optional packed `total_words` in bits 32..39 alongside shape index `s` in bits 0..31.
                    imm = (raw_imm & 0xFF_0000_0000) | u64(Trunc[u32](s))
                }
            }
            .AllocArray {
                kind = PeaKind.Array
                cap = PeaConstLength(g, g.Input(n, 0))
                imm = g.NodeAt(n).imm
            }
            .AllocArguments {
                kind = PeaKind.Arguments
                if g.InputCount(n) <= PeaMaxFields {
                    cap = g.InputCount(n)
                }
            }
            _ {}
        }
        if cap < 0 {
            continue
        }
        self.virts.Push(PeaVirt(node: n, kind: kind, at: Trunc[u32](self.ns), cap: Trunc[u32](cap), birth: b, imm: imm, is_phi: false, phi_kind: 0)) else { fail helios_ir.LimitError() }
        self.ns += cap
    }
    // The exit states are per block: in a function of many blocks, the last candidates go until they fit.
    for self.virts.Len() > 0 && self.nb * (self.ns + self.virts.Len()) > PeaMaxStateWords {
        last := self.virts.Pop() else { break }
        self.ns -= int(last.cap)
    }
    self.nv = self.virts.Len()
}

// The length of an array allocated with length `d`: a `ConstInt32` from 0 to `PeaMaxFields`, else -1.
PeaConstLength(g: &helios_ir.Graph, d: helios_ir.NodeId): int {
    len := PeaConstOf(g, d, helios_ir.Op.ConstInt32) else { return -1 }
    return if (len & 0xFFFF_FFFF) <= u64(PeaMaxFields) { int(Trunc[u32](len)) } else { -1 }
}

// The immediate of `x` when it is a node of constant op `op`, else none (`NoNode` and a dry round's marker are none).
PeaConstOf(g: &helios_ir.Graph, x: helios_ir.NodeId, op: helios_ir.Op): ?u64 {
    if x == helios_ir.NoNode || PeaIsMarker(x) || int(x) >= g.NodeCount() || g.Op(x) != op {
        return none
    }
    return some(g.NodeAt(x).imm)
}

// The node-sized arrays, once there is a candidate: its candidate index per allocation, aliases, `mayref`,
// replacements, the cone walks' stamps, and the frame-state memo.
PeaPass.AllocNodes(mut self, a: &Arena into self, g: &helios_ir.Graph): layout.CompileError!void {
    nn := self.norig
    self.cand = try PeaFilled32(a, nn, PeaNoVirt)
    self.alias = try PeaFilled32(a, nn, PeaNoAlias)
    self.mayref = try PeaFlags(a, nn)
    self.repl = try PeaFilled32(a, nn, helios_ir.NoNode)
    self.seen = try PeaFilled32(a, nn, 0)
    self.built = try PeaFilled32(a, nn, helios_ir.NoNode)
    self.fs_refs = try PeaBytes(a, g.FrameStateCount())
    self.before_term_test = try PeaFlags(a, self.nb)
    self.protected_anchor = try PeaFlags(a, nn)
    self.MarkBeforeTermTest(g)
    for v in 0..self.nv {
        self.cand[int(self.virts[v].node)] = Trunc[u32](v)
        if self.virts[v].kind == PeaKind.Array {
            self.arrays |= PeaBit(v)
        }
    }
}

// The aliases of every candidate (`BoxIndex`, `UnboxIndex` and `Copy` of one, a phi all of whose operands are one)
// and the nodes that may hold a candidate's reference (`mayref`: an alias, a pure node or a phi with such an
// operand, a load from such an object), by a worklist over the use index. Also drops any candidate that would be
// live at a multi-predecessor `before_term_test` merge (e.g., peeled `try/catch` where the object is used in `catch`),
// keeping its original pre-call allocation in place instead of failing in `EffectAnchor`.
PeaPass.FindAliases(mut self, a: &Arena, g: &helios_ir.Graph): layout.CompileError!void {
    if self.nv == 0 {
        return
    }
    try self.PropagateAliases(a, g)
    try self.DropBeforeTermMergeCandidates(a, g)
}

// Runs the alias and `mayref` worklist over the current `self.virts`.
PeaPass.PropagateAliases(mut self, a: &Arena, g: &helios_ir.Graph): layout.CompileError!void {
    uses := try helios_ir.BuildUseIndex(g, a)
    var work := List[helios_ir.NodeId].New(a)
    for v in 0..self.nv {
        n := self.virts[v].node
        self.alias[int(n)] = (Trunc[u32](v) << 2) | PeaRaw
        self.mayref[int(n)] = true
        work.Push(n) else { fail helios_ir.LimitError() }
    }
    for work.Len() > 0 {
        x := work.Pop() else { break }
        for u in uses.Users(x) {
            if int(u) >= self.norig || !helios_ir.IsLiveNode(g, u) {
                continue
            }
            if g.Op(u) == helios_ir.Op.Refine && g.IsFloating(u) {
                // A legacy graph may have detached the narrowing. Do not rewrite it at a different use site.
                fail helios_ir.UnsupportedError()
            }
            grew := self.Derive(g, u, x)
            if grew {
                work.Push(u) else { fail helios_ir.LimitError() }
            }
        }
    }
}

// True when predecessor edge `i` (`p -> b`) sits on a throwing call's sentinel path before its TERM test.
PeaPass.IsBeforeTermPred(&self, g: &helios_ir.Graph, b: helios_ir.BlockId, p: helios_ir.BlockId, i: int): bool {
    if !self.before_term_test[int(p)] {
        return false
    }
    if g.Succs(p).Len() == 1 {
        return true
    }
    return PeaEdgeSlot(g, b, p, i) == 0
}

// Collects the bitset of candidates that can flow into node `root` via `mayref` nodes.
PeaPass.CandsOfNode(mut self, g: &helios_ir.Graph, root: helios_ir.NodeId): layout.CompileError!u64 {
    r := g.Resolve(root)
    if !self.Tracked(r) {
        return 0
    }
    al := self.alias[int(r)]
    if al != PeaNoAlias {
        return PeaBit(int(al >> 2))
    }
    self.NextStamp()
    var bits: u64 = 0
    base := self.stack.Len()
    self.stack.Push(r) else { fail helios_ir.LimitError() }
    self.seen[int(r)] = self.stamp
    for self.stack.Len() > base {
        x := self.stack.Pop() else { break }
        xa := self.alias[int(x)]
        if xa != PeaNoAlias {
            bits |= PeaBit(int(xa >> 2))
            continue
        }
        for k in 0..g.InputCount(x) {
            o := g.Resolve(g.Input(x, k))
            if self.Tracked(o) && self.seen[int(o)] != self.stamp {
                self.seen[int(o)] = self.stamp
                self.stack.Push(o) else { fail helios_ir.LimitError() }
            }
        }
    }
    return bits
}

// Returns the bitset of candidates observable at or reachable from block `start` (closed over stores into them).
PeaPass.ReachableCands(mut self, a: &Arena, g: &helios_ir.Graph, start: helios_ir.BlockId): layout.CompileError!u64 {
    nb := g.BlockCount()
    var seen_bits: [64]u64 = [0; 64]
    var seen_big := if nb > 4096 { try PeaFlags(a, nb) } else { try PeaFlags(a, 0) }
    var qstack := List[helios_ir.BlockId].New(a)
    if nb <= 4096 {
        seen_bits[int(start) >> 6] |= u64(1) << (int(start) & 63)
    } else {
        seen_big[int(start)] = true
    }
    qstack.Push(start) else { fail helios_ir.LimitError() }
    var live: u64 = 0
    for qstack.Len() > 0 {
        q := qstack.Pop() else { break }
        var ph := g.FirstPhi(q)
        for ph != helios_ir.NoNode {
            if helios_ir.IsLiveNode(g, ph) {
                for k in 0..g.InputCount(ph) {
                    live |= try self.CandsOfNode(g, g.Input(ph, k))
                }
            }
            ph = g.Next(ph)
        }
        var n := g.First(q)
        for n != helios_ir.NoNode {
            if helios_ir.IsLiveNode(g, n) {
                if int(n) < self.norig && self.cand[int(n)] != PeaNoVirt {
                    live |= PeaBit(int(self.cand[int(n)]))
                }
                if int(n) >= self.norig || self.alias[int(n)] == PeaNoAlias {
                    for k in 0..g.InputCount(n) {
                        live |= try self.CandsOfNode(g, g.Input(n, k))
                    }
                    var fs := g.NodeAt(n).frame_state
                    for fs != helios_ir.NoFrameState {
                        fst := *g.FrameStateAt(fs)
                        for k in 0..int(fst.nvalues) {
                            live |= try self.CandsOfNode(g, g.FrameStateValue(fs, k))
                        }
                        fs = fst.parent
                    }
                }
            }
            n = g.Next(n)
        }
        t := g.Terminator(q)
        if t != helios_ir.NoNode && helios_ir.IsLiveNode(g, t) {
            for k in 0..g.InputCount(t) {
                live |= try self.CandsOfNode(g, g.Input(t, k))
            }
            var fs := g.NodeAt(t).frame_state
            for fs != helios_ir.NoFrameState {
                fst := *g.FrameStateAt(fs)
                for k in 0..int(fst.nvalues) {
                    live |= try self.CandsOfNode(g, g.FrameStateValue(fs, k))
                }
                fs = fst.parent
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
                qstack.Push(s) else { fail helios_ir.LimitError() }
            }
        }
    }
    if live == 0 {
        return 0
    }
    var grew := true
    for grew {
        grew = false
        for ni in 0..self.norig {
            n := Trunc[u32](ni)
            if !helios_ir.IsLiveNode(g, n) || g.IsFloating(n) {
                continue
            }
            op := g.Op(n)
            if op == helios_ir.Op.StoreField && g.InputCount(n) >= 2 {
                al := self.AliasOf(g.Resolve(g.Input(n, 0)))
                if al != PeaNoAlias && (live & PeaBit(int(al >> 2))) != 0 {
                    add := try self.CandsOfNode(g, g.Input(n, 1))
                    if (add & ~live) != 0 {
                        live |= add
                        grew = true
                    }
                }
            } else if op == helios_ir.Op.StoreElement && g.InputCount(n) >= 3 {
                dst_cands := try self.CandsOfNode(g, g.Input(n, 0))
                if (dst_cands & live) != 0 {
                    add := try self.CandsOfNode(g, g.Input(n, 2))
                    if (add & ~live) != 0 {
                        live |= add
                        grew = true
                    }
                }
            }
        }
    }
    return live
}

// Drops candidates that are live at a multi-predecessor `before_term_test` merge block so they remain materialized
// at their original pre-call birth sites instead of forcing illegal edge materializations before a TERM test.
PeaPass.DropBeforeTermMergeCandidates(mut self, a: &Arena, g: &helios_ir.Graph): layout.CompileError!void {
    var drop_mask: u64 = 0
    for b in self.rpo.order {
        preds := g.Preds(b)
        if preds.Len() < 2 {
            continue
        }
        var has_before := false
        for i, p in preds {
            if self.rpo.Reachable(p) && self.IsBeforeTermPred(g, b, p, i) {
                has_before = true
                break
            }
        }
        if !has_before {
            continue
        }
        drop_mask |= try self.ReachableCands(a, g, b)
    }
    if drop_mask == 0 {
        return
    }
    var kept := 0
    var new_ns := 0
    for v in 0..self.nv {
        if (drop_mask & PeaBit(v)) != 0 {
            continue
        }
        var vt := self.virts[v]
        vt.at = Trunc[u32](new_ns)
        self.virts[kept] = vt
        new_ns += int(vt.cap)
        kept += 1
    }
    self.virts.Truncate(kept)
    self.nv = kept
    self.ns = new_ns
    self.arrays = 0
    (mut self.cand).Fill(PeaNoVirt)
    (mut self.alias).Fill(PeaNoAlias)
    (mut self.mayref).Fill(false)
    (mut self.fs_refs).Fill(0)
    for v in 0..self.nv {
        self.cand[int(self.virts[v].node)] = Trunc[u32](v)
        if self.virts[v].kind == PeaKind.Array {
            self.arrays |= PeaBit(v)
        }
    }
    if self.nv > 0 {
        try self.PropagateAliases(a, g)
    }
}

// Updates `u`'s alias and `mayref` from its operand `x`; true when either grew.
PeaPass.Derive(mut self, g: &helios_ir.Graph, u: helios_ir.NodeId, x: helios_ir.NodeId): bool {
    var grew := false
    ax := self.alias[int(x)]
    if self.alias[int(u)] == PeaNoAlias && ax != PeaNoAlias {
        derived := match g.Op(u) {
            .BoxIndex { if (ax & 3) == PeaRaw { (ax & ~u32(3)) | PeaBoxed } else { PeaNoAlias } }
            .UnboxIndex { if (ax & 3) == PeaBoxed { (ax & ~u32(3)) | PeaRaw } else { PeaNoAlias } }
            .Copy { ax }
            .Phi { if self.PhiOf(g, u, ax) { ax } else { PeaNoAlias } }
            _ { PeaNoAlias }
        }
        if derived != PeaNoAlias {
            self.alias[int(u)] = derived
            grew = true
        }
    }
    if !self.mayref[int(u)] && self.mayref[int(x)] {
        op := g.Op(u)
        holds := PeaMovable(op) || op == helios_ir.Op.Phi || ((op == helios_ir.Op.LoadField || op == helios_ir.Op.LoadElement) && g.Input(u, 0) == x)
        if holds {
            self.mayref[int(u)] = true
            grew = true
        }
    }
    return grew
}

// True when every operand of phi `u` other than itself is alias `al`.
PeaPass.PhiOf(&self, g: &helios_ir.Graph, u: helios_ir.NodeId, al: u32): bool {
    for k in 0..g.InputCount(u) {
        d := g.Input(u, k)
        if d == u {
            continue
        }
        if d == helios_ir.NoNode || int(d) >= self.norig || self.alias[int(d)] != al {
            return false
        }
    }
    return true
}

// Marks every reachable block that a back edge enters (a predecessor not before it in reverse post-order) and gives
// each its row of dry entry fields.
PeaPass.FindHeaders(mut self, a: &Arena into self, g: &helios_ir.Graph): layout.CompileError!void {
    self.header = try PeaFlags(a, self.nb)
    self.hidx = try PeaFilled32(a, self.nb, PeaNoVirt)
    var nh: u32 = 0
    for b in self.rpo.order {
        for p in g.Preds(b) {
            if self.rpo.Reachable(p) && self.rpo.index[int(p)] >= self.rpo.index[int(b)] {
                self.header[int(b)] = true
            }
        }
        if self.header[int(b)] {
            self.hidx[int(b)] = nh
            nh += 1
        }
    }
    self.loops = nh > 0
    self.nheaders = int(nh)
}

// True when `ph2` is a sibling phi in header block `b` merging the exact same source virtual objects as `ph1` on
// every reachable predecessor edge (so `ph2` aliases `ph1`'s promoted phi-virtual instead of competing with it).
PeaPass.SamePhiSources(&self, g: &helios_ir.Graph, b: helios_ir.BlockId, ph1: helios_ir.NodeId, ph2: helios_ir.NodeId): bool {
    if ph2 == ph1 || int(ph2) >= self.norig || !helios_ir.IsLiveNode(g, ph2) || g.Op(ph2) != helios_ir.Op.Phi ||
        g.NodeAt(ph2).block != b || self.alias[int(ph2)] != PeaNoAlias {
        return false
    }
    preds := g.Preds(b)
    if g.InputCount(ph2) != preds.Len() {
        return false
    }
    rep2 := g.RepOf(ph2)
    if rep2 != helios_ir.Rep.Tagged && rep2 != helios_ir.Rep.Index32 {
        return false
    }
    k2 := if rep2 == helios_ir.Rep.Tagged { PeaBoxed } else { PeaRaw }
    for i in 0..preds.Len() {
        if !self.rpo.Reachable(preds[i]) {
            continue
        }
        d1 := g.Input(ph1, i)
        d2 := g.Input(ph2, i)
        if d1 == ph1 {
            if d2 != ph2 {
                return false
            }
            continue
        }
        if d2 == ph2 {
            return false
        }
        al1 := self.AliasOf(d1)
        al2 := self.AliasOf(d2)
        if al1 == PeaNoAlias || al2 == PeaNoAlias || (al2 & 3) != k2 || (al1 >> 2) != (al2 >> 2) {
            return false
        }
    }
    return true
}

// Identifies loop-header phis merging exclusively-owned virtual `Object` candidates (e.g., post-peel
// `keep = Phi(box_peel, box_body)` in `for (...) keep = { x: i, y: keep === null ? 0 : 1 };`) and promotes
// them to phi-virtual `PeaVirt` entries so same-shape loop-carried objects stay scalar-replaced as per-slot phis.
// Rejects any phi whose input candidate has any escaping/aliased operand use or (for pre-header inputs) liveness
// reachable from header `b`. FrameState-only uses (e.g., in-loop `Poll`/`Guard`) are kept virtual via `RematFrame`.
PeaPass.FindPhiVirtuals(mut self, a: &Arena, g: &helios_ir.Graph): layout.CompileError!void {
    base_nv := self.nv
    if base_nv == 0 || base_nv >= PeaMaxVirtual {
        return
    }
    uses := try helios_ir.BuildUseIndex(g, a)
    // Per block: bitset of base candidates named in any live placed node's FrameState chain inside that block.
    var blk_fs_virts := a.Slice[u64](self.nb) else { fail helios_ir.LimitError() }
    blk_fs_virts.Fill(0)
    for ni in 0..self.norig {
        n := Trunc[u32](ni)
        if !helios_ir.IsLiveNode(g, n) || g.IsFloating(n) {
            continue
        }
        var fs := g.NodeAt(n).frame_state
        if fs == helios_ir.NoFrameState {
            continue
        }
        blk := g.NodeAt(n).block
        if !self.rpo.Reachable(blk) {
            continue
        }
        var bits: u64 = 0
        for fs != helios_ir.NoFrameState {
            fst := g.FrameStateAt(fs)
            for k in 0..int(fst.nvalues) {
                d := g.FrameStateValue(fs, k)
                al := self.AliasOf(d)
                if al != PeaNoAlias {
                    v := int(al >> 2)
                    if v < base_nv {
                        bits |= PeaBit(v)
                    }
                }
            }
            fs = fst.parent
        }
        blk_fs_virts[int(blk)] |= bits
    }
    var used_input: [PeaMaxVirtual]bool = [false; PeaMaxVirtual]
    var work := List[helios_ir.NodeId].New(a)
    var rstack := List[helios_ir.BlockId].New(a)
    var reach_blk := try PeaFlags(a, self.nb)
    for b in self.rpo.order {
        if !self.header[int(b)] || self.virts.Len() >= PeaMaxVirtual {
            continue
        }
        preds := g.Preds(b)
        if preds.Len() < 2 {
            continue
        }
        // Compute exact blocks reachable from header `b` (catches outer-loop headers reachable via back-edges too)
        // and the union of all candidates named in FrameStates reachable from `b`.
        reach_blk.Fill(false)
        rstack.Clear()
        reach_blk[int(b)] = true
        rstack.Push(b) else { fail helios_ir.LimitError() }
        var reach_fs_virts: u64 = 0
        for rstack.Len() > 0 {
            q := rstack.Pop() else { break }
            reach_fs_virts |= blk_fs_virts[int(q)]
            for s in g.Succs(q) {
                if int(s) < self.nb && !reach_blk[int(s)] {
                    reach_blk[int(s)] = true
                    rstack.Push(s) else { fail helios_ir.LimitError() }
                }
            }
        }
        rpo_b := int(self.rpo.index[int(b)])
        var ph := g.FirstPhi(b)
        for ph != helios_ir.NoNode {
            if self.virts.Len() >= PeaMaxVirtual {
                break
            }
            if int(ph) >= self.norig || !helios_ir.IsLiveNode(g, ph) || self.alias[int(ph)] != PeaNoAlias || g.InputCount(ph) != preds.Len() {
                ph = g.Next(ph)
                continue
            }
            rep := g.RepOf(ph)
            if rep != helios_ir.Rep.Tagged && rep != helios_ir.Rep.Index32 {
                ph = g.Next(ph)
                continue
            }
            phi_kind := if rep == helios_ir.Rep.Tagged { PeaBoxed } else { PeaRaw }
            var ok := true
            var src_bits: u64 = 0
            var distinct := 0
            var max_cap := 0
            var has_words := false
            var common_words: u64 = 0
            var words_match := true
            for i in 0..preds.Len() {
                if !self.rpo.Reachable(preds[i]) {
                    continue
                }
                d := g.Input(ph, i)
                if d == ph {
                    continue
                }
                al := self.AliasOf(d)
                if al == PeaNoAlias || (al & 3) != phi_kind {
                    ok = false
                    break
                }
                sv := int(al >> 2)
                if sv >= base_nv || self.virts[sv].kind != PeaKind.Object || used_input[sv] {
                    ok = false
                    break
                }
                if (src_bits & PeaBit(sv)) == 0 {
                    src_bits |= PeaBit(sv)
                    distinct += 1
                    c := int(self.virts[sv].cap)
                    if c > max_cap {
                        max_cap = c
                    }
                    w := self.virts[sv].imm & 0xFF_0000_0000
                    if !has_words {
                        common_words = w
                        has_words = true
                    } else if w != common_words {
                        words_match = false
                    }
                }
            }
            if !ok || distinct < 2 || max_cap <= 0 || max_cap > PeaMaxFields {
                ph = g.Next(ph)
                continue
            }
            if self.nb * (self.ns + max_cap + self.virts.Len() + 1) > PeaMaxStateWords {
                ph = g.Next(ph)
                continue
            }
            // Exclusive-ownership check on every input candidate `sv`: no escaping/aliased operand uses, and any
            // candidate born before header `b` must be dead (both operands and FrameStates) everywhere reachable from
            // `b` except via `ph` (or an identical sibling phi in `b`).
            var rest := src_bits
            for rest != 0 && ok {
                var sv := 0
                for sv < base_nv && (rest & PeaBit(sv)) == 0 {
                    sv += 1
                }
                rest &= ~PeaBit(sv)
                pre_hdr := int(self.rpo.index[int(self.virts[sv].birth)]) < rpo_b
                if pre_hdr && (reach_fs_virts & PeaBit(sv)) != 0 {
                    ok = false
                    break
                }
                for xi in 0..self.norig {
                    al := self.alias[xi]
                    if al == PeaNoAlias || int(al >> 2) != sv {
                        continue
                    }
                    x := Trunc[u32](xi)
                    for u in uses.Users(x) {
                        if !helios_ir.IsLiveNode(g, u) || u == ph {
                            continue
                        }
                        // `BuildUseIndex` includes FrameState-only references (`Poll`, `Guard`, etc.); those are
                        // rematerialized via `RematFrame` (and pre-header FS liveness is already checked above).
                        var is_opd := false
                        for k in 0..g.InputCount(u) {
                            if g.Input(u, k) == x {
                                is_opd = true
                                break
                            }
                        }
                        if !is_opd {
                            continue
                        }
                        if self.SamePhiSources(g, b, ph, u) {
                            continue
                        }
                        uop := g.Op(u)
                        allowed := match uop {
                            .BoxIndex | .UnboxIndex | .Copy { true }
                            .StoreField { g.InputCount(u) == 2 && g.Input(u, 0) == x && g.Input(u, 1) != x }
                            .LoadField | .CheckShape { g.InputCount(u) >= 1 && g.Input(u, 0) == x }
                            .CheckTag { g.InputCount(u) >= 1 && g.Input(u, 0) == x && g.NodeAt(u).imm == u64(u8(helios_ir.TagKind.Object)) }
                            .TaggedEq {
                                (al & 3) == PeaBoxed && g.InputCount(u) == 2 &&
                                    ((g.Input(u, 0) == x && PeaIsNonObject(g, g.Input(u, 1))) ||
                                        (g.Input(u, 1) == x && PeaIsNonObject(g, g.Input(u, 0))))
                            }
                            _ { false }
                        }
                        if !allowed {
                            ok = false
                            break
                        }
                        if pre_hdr && !g.IsFloating(u) {
                            ub := g.NodeAt(u).block
                            if self.rpo.Reachable(ub) && (reach_blk[int(ub)] || int(self.rpo.index[int(ub)]) >= rpo_b) {
                                ok = false
                                break
                            }
                        }
                    }
                    if !ok {
                        break
                    }
                }
            }
            if ok {
                vp := self.virts.Len()
                imm_w := if words_match { common_words } else { u64(0) }
                self.virts.Push(PeaVirt(
                    node: ph,
                    kind: PeaKind.Object,
                    at: Trunc[u32](self.ns),
                    cap: Trunc[u32](max_cap),
                    birth: b,
                    imm: imm_w,
                    is_phi: true,
                    phi_kind: phi_kind,
                )) else { fail helios_ir.LimitError() }
                self.ns += max_cap
                self.nv = self.virts.Len()
                var mark := src_bits
                for mark != 0 {
                    var sv := 0
                    for sv < base_nv && (mark & PeaBit(sv)) == 0 {
                        sv += 1
                    }
                    mark &= ~PeaBit(sv)
                    used_input[sv] = true
                }
                self.alias[int(ph)] = (Trunc[u32](vp) << 2) | phi_kind
                self.mayref[int(ph)] = true
                work.Push(ph) else { fail helios_ir.LimitError() }
                var sib := g.FirstPhi(b)
                for sib != helios_ir.NoNode {
                    if self.SamePhiSources(g, b, ph, sib) {
                        sib_kind := if g.RepOf(sib) == helios_ir.Rep.Tagged { PeaBoxed } else { PeaRaw }
                        self.alias[int(sib)] = (Trunc[u32](vp) << 2) | sib_kind
                        self.mayref[int(sib)] = true
                        work.Push(sib) else { fail helios_ir.LimitError() }
                    }
                    sib = g.Next(sib)
                }
            }
            ph = g.Next(ph)
        }
    }
    // Propagate aliases (`UnboxIndex`, `Copy`, single-candidate `Phi`) and `mayref` from promoted phi-virtuals.
    for work.Len() > 0 {
        x := work.Pop() else { break }
        for u in uses.Users(x) {
            if int(u) >= self.norig || !helios_ir.IsLiveNode(g, u) {
                continue
            }
            if g.Op(u) == helios_ir.Op.Refine && g.IsFloating(u) {
                fail helios_ir.UnsupportedError()
            }
            if self.Derive(g, u, x) {
                work.Push(u) else { fail helios_ir.LimitError() }
            }
        }
    }
}

// The per-block flags and exit states, the two working states, and the per-object recipe and box records.
PeaPass.AllocStates(mut self, a: &Arena into self): layout.CompileError!void {
    self.hin = try PeaFilled32(a, self.nheaders * self.ns, helios_ir.NoNode)
    self.hst = try PeaFilled32(a, self.nheaders * self.nv, 0)
    self.forced = try PeaFlags(a, self.nb)
    self.have = try PeaFlags(a, self.nb)
    self.mid = try PeaFlags(a, self.nb)
    self.phi_at = try PeaFilled32(a, self.nb, 0)
    self.phi_n = try PeaFilled32(a, self.nb, 0)
    self.out = try PeaStateNew(a, self.nb * self.nv, self.nb * self.ns)
    if self.arrays != 0 {
        self.dirty_out = a.Slice[u64](self.nb) else { fail helios_ir.LimitError() }
        (mut self.dirty_out).Fill(0)
    }
    self.work = try PeaStateNew(a, 2 * self.nv, 2 * self.ns)
    self.slot_phi = try PeaFlags(a, self.ns)
    self.remat = try PeaFilled32(a, self.nv, helios_ir.NoNode)
    self.remat_at = try PeaFilled32(a, self.nv, 0)
    self.boxed_of = try PeaFilled32(a, self.nv, helios_ir.NoNode)
    self.boxed = try PeaFilled32(a, self.nv, helios_ir.NoNode)
    for _ in 0..(2 + PeaMaxFields + 1) {
        self.consts.Push(helios_ir.NoNode) else { fail helios_ir.LimitError() }
    }
}

// A state of `nv` statuses and `ns` slots in `a`, every object absent.
PeaStateNew(a: &Arena, nv: int, ns: int): layout.CompileError!PeaState from a {
    var status := a.Slice[u8](nv) else { fail helios_ir.LimitError() }
    status.Fill(PeaAbsent)
    return PeaState(status: status, info: try PeaFilled32(a, nv, 0), slots: try PeaFilled32(a, ns, helios_ir.NoNode))
}

// The status of virtual object `v` in working state `w` (`PeaCur` or `PeaTmp`).
PeaPass.Status(&self, w: int, v: int): u8 {
    return self.work.status[w * self.nv + v]
}

// The info of `v` in working state `w`: a virtual object's shape index, a materialized one's node.
PeaPass.Info(&self, w: int, v: int): u32 {
    return self.work.info[w * self.nv + v]
}

// Slot `k` of `v` in working state `w`.
PeaPass.SlotOf(&self, w: int, v: int, k: int): u32 {
    return self.work.slots[w * self.ns + int(self.virts[v].at) + k]
}

// Sets `v`'s status in working state `w`. A change of the current state moves the epoch (recipes made before no
// longer hold), here and in the two setters below.
PeaPass.SetStatus(mut self, w: int, v: int, s: u8) {
    self.work.status[w * self.nv + v] = s
    if w == PeaCur {
        self.epoch +%= 1
    }
}

// Sets `v`'s info in working state `w`.
PeaPass.SetInfo(mut self, w: int, v: int, x: u32) {
    self.work.info[w * self.nv + v] = x
    if w == PeaCur {
        self.epoch +%= 1
    }
}

// Sets slot `k` of `v` in working state `w`.
PeaPass.SetSlot(mut self, w: int, v: int, k: int, x: u32) {
    self.work.slots[w * self.ns + int(self.virts[v].at) + k] = x
    if w == PeaCur {
        self.epoch +%= 1
    }
}

// Copies block `b`'s exit state into working state `w`.
PeaPass.Load(mut self, w: int, b: helios_ir.BlockId) {
    if self.arrays != 0 {
        self.dirty_work[w] = self.dirty_out[int(b)]
    }
    v0 := int(b) * self.nv
    s0 := int(b) * self.ns
    (mut self.work.status[w * self.nv..(w + 1) * self.nv]).CopyFrom(self.out.status[v0..v0 + self.nv])
    (mut self.work.info[w * self.nv..(w + 1) * self.nv]).CopyFrom(self.out.info[v0..v0 + self.nv])
    (mut self.work.slots[w * self.ns..(w + 1) * self.ns]).CopyFrom(self.out.slots[s0..s0 + self.ns])
}

// Copies working state `from` into working state `to`.
PeaPass.CopyWork(mut self, to: int, from: int) {
    self.dirty_work[to] = self.dirty_work[from]
    for i in 0..self.nv {
        self.work.status[to * self.nv + i] = self.work.status[from * self.nv + i]
        self.work.info[to * self.nv + i] = self.work.info[from * self.nv + i]
    }
    for i in 0..self.ns {
        self.work.slots[to * self.ns + i] = self.work.slots[from * self.ns + i]
    }
}

// Stores the current state as block `b`'s exit state; true when it differs from the one stored before.
PeaPass.Save(mut self, b: helios_ir.BlockId): bool {
    v0 := int(b) * self.nv
    s0 := int(b) * self.ns
    var same := self.have[int(b)]
    if self.arrays != 0 {
        same = same && self.dirty_out[int(b)] == self.dirty_work[PeaCur]
        self.dirty_out[int(b)] = self.dirty_work[PeaCur]
    }
    for i in 0..self.nv {
        if same && (self.out.status[v0 + i] != self.work.status[i] || self.out.info[v0 + i] != self.work.info[i]) {
            same = false
        }
        self.out.status[v0 + i] = self.work.status[i]
        self.out.info[v0 + i] = self.work.info[i]
    }
    for i in 0..self.ns {
        if same && self.out.slots[s0 + i] != self.work.slots[i] {
            same = false
        }
        self.out.slots[s0 + i] = self.work.slots[i]
    }
    self.have[int(b)] = true
    return !same
}

// The status of virtual object `v` in block `b`'s exit state.
PeaPass.OutStatus(&self, b: helios_ir.BlockId, v: int): u8 {
    return self.out.status[int(b) * self.nv + v]
}

// The info of `v` in block `b`'s exit state.
PeaPass.OutInfo(&self, b: helios_ir.BlockId, v: int): u32 {
    return self.out.info[int(b) * self.nv + v]
}

// Slot `k` of `v` in working state `w`, returning `NoNode` when `k >= v`'s slot capacity.
PeaPass.SafeSlotOf(&self, w: int, v: int, k: int): u32 {
    if k < 0 || k >= int(self.virts[v].cap) {
        return helios_ir.NoNode
    }
    return self.SlotOf(w, v, k)
}

// Slot `k` of `v` in block `b`'s exit state, returning `NoNode` when `k >= v`'s slot capacity.
PeaPass.SafeOutField(&self, b: helios_ir.BlockId, v: int, k: int): u32 {
    if k < 0 || k >= int(self.virts[v].cap) {
        return helios_ir.NoNode
    }
    return self.OutField(b, v, k)
}

// The source virtual object feeding `v` on predecessor edge `i` of block `b`: `v` itself for normal candidates or
// blocks other than a phi-virtual's birth header, else the candidate aliased by `g.Input(phi, i)`.
PeaPass.SourceVirt(&self, g: &helios_ir.Graph, b: helios_ir.BlockId, v: int, i: int): int {
    vt := self.virts[v]
    if !vt.is_phi || vt.birth != b {
        return v
    }
    d := g.Input(vt.node, i)
    if d == vt.node {
        return v
    }
    al := self.AliasOf(d)
    return if al != PeaNoAlias { int(al >> 2) } else { v }
}

// Slot `k` of `v` in block `b`'s exit state.
PeaPass.OutField(&self, b: helios_ir.BlockId, v: int, k: int): u32 {
    return self.out.slots[int(b) * self.ns + int(self.virts[v].at) + k]
}

// A call's sentinel-taken edge and any jump-only prefix to its TERM test must stay effect-free (5.3 step 5).
// Each jump is marked at most once, so overlapping prefixes and even malformed cycles stay linear.
PeaPass.MarkBeforeTermTest(mut self, g: &helios_ir.Graph) {
    for b in self.rpo.order {
        t := g.Terminator(b)
        if t == helios_ir.NoNode || g.Op(t) != helios_ir.Op.Branch || g.Succs(b).Len() == 0 {
            continue
        }
        var n := g.Last(b)
        for n != helios_ir.NoNode && g.NodeAt(n).effect == helios_ir.Effect.Pure {
            n = g.Prev(n)
        }
        if n == helios_ir.NoNode || g.NodeAt(n).effect != helios_ir.Effect.Call || g.Op(n) == helios_ir.Op.Poll || (g.NodeAt(n).flags & helios_ir.CallMayThrow) == 0 {
            continue
        }
        self.before_term_test[int(b)] = true
        self.ProtectAnchors(g, g.Next(n), t)
        var x := g.Succs(b)[0]
        for {
            term := g.Terminator(x)
            if term == helios_ir.NoNode || self.protected_anchor[int(term)] {
                break
            }
            self.ProtectAnchors(g, g.First(x), term)
            if g.Op(term) != helios_ir.Op.Jump || g.Succs(x).Len() == 0 {
                break
            }
            self.before_term_test[int(x)] = true
            x = g.Succs(x)[0]
        }
    }
}

// Protects the rest of a call's block, or a whole block on the path to its TERM test.
PeaPass.ProtectAnchors(mut self, g: &helios_ir.Graph, first: helios_ir.NodeId, term: helios_ir.NodeId) {
    var n := first
    for n != helios_ir.NoNode {
        self.protected_anchor[int(n)] = true
        n = g.Next(n)
    }
    self.protected_anchor[int(term)] = true
}
