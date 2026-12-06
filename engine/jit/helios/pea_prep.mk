// Why: Before running dataflow, partial escape analysis must identify candidate allocations, track reference aliases, detect loop headers, and allocate state tables.
// What: PeaPass preparation methods FindCandidates, AllocNodes, FindAliases, Derive, PhiOf, FindHeaders, AllocStates, Load, CopyWork, Save, and state accessors.
// How: Scans reachable blocks in linear time to collect bounded AllocObject/AllocArray/AllocArguments candidates, propagates alias markers across copies and phis, marks retreating-edge headers, and allocates compact per-block exit state arrays.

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
                s := self.shapes.Find(g.NodeAt(n).imm)
                if s >= 0 {
                    cap = self.shapes.Capacity(Trunc[u32](s))
                    imm = u64(Trunc[u32](s))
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
        self.virts.Push(PeaVirt(node: n, kind: kind, at: Trunc[u32](self.ns), cap: Trunc[u32](cap), birth: b, imm: imm)) else { fail helios_ir.LimitError() }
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
// operand, a load from such an object), by a worklist over the use index.
PeaPass.FindAliases(mut self, a: &Arena, g: &helios_ir.Graph): layout.CompileError!void {
    if self.nv == 0 {
        return
    }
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
    self.hin = try PeaFilled32(a, int(nh) * self.ns, helios_ir.NoNode)
    self.hst = try PeaFilled32(a, int(nh) * self.nv, 0)
}

// The per-block flags and exit states, the two working states, and the per-object recipe and box records.
PeaPass.AllocStates(mut self, a: &Arena into self): layout.CompileError!void {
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
