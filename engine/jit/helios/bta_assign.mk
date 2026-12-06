// Why: Implements the priority-queue register assignment, eviction, and live-range splitting loop for `BacktrackAlloc`.
// What: Internal `BtaProbe`, `BtaFirstRes`, `BtaFold`, and `BacktrackAlloc` methods (`QueueStep`, `ProbeRange`, `Probe`, `Place`, `OccInsert`, `OccRemove`, `Assign`, `EvictFrom`, `Unassign`).
// How: Tracks per-register occupied ranges in threaded treaps alongside fixed reservations and clobber points; assigns free registers (hints first), evicts strictly lighter bundles up to `BtaEvictLimit`, splits at the latest first conflict, or falls back to minimal pieces and spill slots.

import helios_ir
import layout

// The outcome of probing one register for one bundle: the first point it conflicts at (BtaNone when free) and the
// heaviest weight among what conflicts (BtaFixed when something cannot be evicted).
struct BtaProbe {
    first: u32
    cost: u32
}

// One unit of the allocation loop: the next bundle off the queue.
BacktrackAlloc.QueueStep(mut self, f: &helios_ir.MachFunc): layout.CompileError!void {
    b := self.HeapPop() else {
        self.Next(BtaPhase.Slots)
        return
    }
    if self.bundles[int(b)].state == BtaState.Queued {
        try self.Place(f, b)
    }
}

// The first node index in register `reg`'s occupancy treap whose range ends after point `p`, or BtaNone.
BacktrackAlloc.OccFirstAfter(&self, reg: int, p: u32): u32 {
    var cur := self.occ_root[reg]
    var best := BtaNone
    for cur != BtaNone {
        n := self.occ_nodes[int(cur)]
        if n.to <= p {
            cur = n.right
        } else {
            best = cur
            cur = n.left
        }
    }
    return best
}

// The first index of reservation list `res` whose span ends after point `p`.
BtaFirstRes(list: []BtaRes, p: u32): int {
    var lo := 0
    var hi := list.Len()
    for lo < hi {
        mid := (lo + hi) / 2
        if list[mid].to <= p {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return lo
}

// The first conflict of range `r` with register `reg` and the heaviest weight it meets, folded into `pr`.
BacktrackAlloc.ProbeRange(&self, reg: int, r: BtaLR, pr: BtaProbe): BtaProbe {
    var out := pr
    // Clobbers: the first instruction i with `2i >= r.from` and `2i + 2 <= r.to` (a crossing).
    cl := self.clob[reg].Items()
    c := BtaFirstInst(cl, (r.from + 1) / 2)
    if c < cl.Len() && cl[c] * 2 + 2 <= r.to {
        out = BtaFold(out, cl[c] * 2 + 1, BtaFixed)
    }
    rs := self.res[reg].Items()
    var x := BtaFirstRes(rs, r.from)
    for x < rs.Len() && rs[x].from < r.to {
        if rs[x].vreg != r.vreg {
            out = BtaFold(out, if rs[x].from > r.from { rs[x].from } else { r.from }, BtaFixed)
            break
        }
        x += 1
    }
    var y := self.OccFirstAfter(reg, r.from)
    for y != BtaNone {
        n := self.occ_nodes[int(y)]
        if n.from >= r.to {
            break
        }
        out = BtaFold(out, if n.from > r.from { n.from } else { r.from }, self.bundles[int(n.bundle)].weight)
        y = n.next
    }
    return out
}

// `pr` with a conflict at point `p` of weight `w` added.
BtaFold(pr: BtaProbe, p: u32, w: u32): BtaProbe {
    return BtaProbe(first: if p < pr.first { p } else { pr.first }, cost: if w > pr.cost { w } else { pr.cost })
}

// Probes register `reg` for bundle `b`; stops once the cost reaches `bound` (nothing to evict then) with a conflict
// found.
BacktrackAlloc.Probe(&self, b: u32, reg: int, bound: u32): BtaProbe {
    bd := self.bundles[int(b)]
    var pr := BtaProbe(first: BtaNone, cost: 0)
    for k in 0..bd.n {
        pr = self.ProbeRange(reg, self.lrs[int(bd.at + k)], pr)
        if pr.first != BtaNone && pr.cost >= bound {
            break
        }
    }
    return pr
}

// Places bundle `b` (see the file comment).
BacktrackAlloc.Place(mut self, f: &helios_ir.MachFunc, b: u32): layout.CompileError!void {
    bd := self.bundles[int(b)]
    regs := BtaClassRegs(bd.class)
    if regs.IsEmpty() {
        fail BtaBad()
    }
    var best := -1
    var best_cost := BtaFixed
    var latest: u32 = 0
    var tried_hint := false
    var bits := regs.bits
    if bd.hint != BtaNoReg && (regs.bits & (u32(1) << u32(bd.hint))) != 0 {
        tried_hint = true
    }
    for {
        var reg := 0
        if tried_hint {
            reg = int(bd.hint)
            tried_hint = false
            bits &= ~(u32(1) << u32(bd.hint))
        } else {
            if bits == 0 {
                break
            }
            reg = BtaLowBit(u64(bits))
            bits &= bits - 1
        }
        try self.Spend(int(bd.n))
        pr := self.Probe(b, reg, bd.weight)
        if pr.first == BtaNone {
            try self.Assign(b, reg)
            return
        }
        if pr.cost < best_cost {
            best_cost = pr.cost
            best = reg
        }
        if pr.first > latest {
            latest = pr.first
        }
    }
    if best >= 0 && best_cost < bd.weight && (bd.minimal || bd.evicted < BtaEvictLimit) {
        try self.EvictFrom(b, best)
        try self.Assign(b, best)
        return
    }
    if !bd.needs_reg {
        try self.SpillWhole(b)
        return
    }
    if bd.minimal {
        // More values need a register of this class at one instruction than it has, or two are fixed in one.
        fail BtaUnsupported()
    }
    p := self.SplitPoint(b, latest)
    if p != BtaNone {
        try self.SplitAt(f, b, p)
        return
    }
    try self.SplitMinimal(f, b)
}

// Replaces child `old` of `parent` (or the root of `reg` when `parent` is BtaNone) with `rep`.
BacktrackAlloc.OccReplaceChild(mut self, reg: int, parent: u32, old: u32, rep: u32) {
    if parent == BtaNone {
        self.occ_root[reg] = rep
    } else if self.occ_nodes[int(parent)].left == old {
        self.occ_nodes[int(parent)].left = rep
    } else {
        self.occ_nodes[int(parent)].right = rep
    }
}

// Inserts [from, to) of `bundle` into register `reg`'s threaded occupancy treap.
BacktrackAlloc.OccInsert(mut self, reg: int, from: u32, to: u32, bundle: u32): layout.CompileError!void {
    self.occ_path.Clear()
    var cur := self.occ_root[reg]
    var pred := BtaNone
    var succ := BtaNone
    for cur != BtaNone {
        self.occ_path.Push(cur) else { fail BtaOom() }
        n := self.occ_nodes[int(cur)]
        if from < n.from {
            succ = cur
            cur = n.left
        } else if from > n.from {
            pred = cur
            cur = n.right
        } else {
            fail BtaBad()
        }
    }
    if from >= to || (pred != BtaNone && self.occ_nodes[int(pred)].to > from) || (succ != BtaNone && to > self.occ_nodes[int(succ)].from) {
        fail BtaBad()
    }
    var x := self.occ_rng
    x ^= x << 13
    x ^= x >> 17
    x ^= x << 5
    self.occ_rng = x
    var idx := BtaNone
    if free := self.occ_free.Pop() {
        idx = free
        self.occ_nodes[int(idx)] = BtaOccNode(from: from, to: to, bundle: bundle, prio: x, left: BtaNone, right: BtaNone, prev: pred, next: succ)
    } else {
        idx = Trunc[u32](self.occ_nodes.Len())
        self.occ_nodes.Push(BtaOccNode(from: from, to: to, bundle: bundle, prio: x, left: BtaNone, right: BtaNone, prev: pred, next: succ)) else { fail BtaOom() }
    }
    if pred != BtaNone {
        self.occ_nodes[int(pred)].next = idx
    }
    if succ != BtaNone {
        self.occ_nodes[int(succ)].prev = idx
    }
    if self.occ_path.Len() == 0 {
        self.occ_root[reg] = idx
        return
    }
    top := self.occ_path[self.occ_path.Len() - 1]
    if from < self.occ_nodes[int(top)].from {
        self.occ_nodes[int(top)].left = idx
    } else {
        self.occ_nodes[int(top)].right = idx
    }
    for self.occ_path.Len() > 0 {
        p := self.occ_path.Pop() else { break }
        if self.occ_nodes[int(idx)].prio >= self.occ_nodes[int(p)].prio {
            break
        }
        gp := if self.occ_path.Len() > 0 { self.occ_path[self.occ_path.Len() - 1] } else { BtaNone }
        if self.occ_nodes[int(p)].left == idx {
            self.occ_nodes[int(p)].left = self.occ_nodes[int(idx)].right
            self.occ_nodes[int(idx)].right = p
        } else {
            self.occ_nodes[int(p)].right = self.occ_nodes[int(idx)].left
            self.occ_nodes[int(idx)].left = p
        }
        self.OccReplaceChild(reg, gp, p, idx)
    }
}

// Removes the node at `from` owned by `bundle` from register `reg`'s threaded occupancy treap.
BacktrackAlloc.OccRemove(mut self, reg: int, from: u32, bundle: u32): layout.CompileError!void {
    var parent := BtaNone
    var cur := self.occ_root[reg]
    for cur != BtaNone {
        n := self.occ_nodes[int(cur)]
        if from < n.from {
            parent = cur
            cur = n.left
        } else if from > n.from {
            parent = cur
            cur = n.right
        } else {
            break
        }
    }
    if cur == BtaNone || self.occ_nodes[int(cur)].bundle != bundle {
        fail BtaBad()
    }
    pr := self.occ_nodes[int(cur)].prev
    nx := self.occ_nodes[int(cur)].next
    if pr != BtaNone {
        self.occ_nodes[int(pr)].next = nx
    }
    if nx != BtaNone {
        self.occ_nodes[int(nx)].prev = pr
    }
    for {
        nd := self.occ_nodes[int(cur)]
        if nd.left == BtaNone && nd.right == BtaNone {
            self.OccReplaceChild(reg, parent, cur, BtaNone)
            break
        }
        if nd.left == BtaNone {
            self.OccReplaceChild(reg, parent, cur, nd.right)
            break
        }
        if nd.right == BtaNone {
            self.OccReplaceChild(reg, parent, cur, nd.left)
            break
        }
        if self.occ_nodes[int(nd.left)].prio < self.occ_nodes[int(nd.right)].prio {
            c := nd.left
            self.occ_nodes[int(cur)].left = self.occ_nodes[int(c)].right
            self.occ_nodes[int(c)].right = cur
            self.OccReplaceChild(reg, parent, cur, c)
            parent = c
        } else {
            c := nd.right
            self.occ_nodes[int(cur)].right = self.occ_nodes[int(c)].left
            self.occ_nodes[int(c)].left = cur
            self.OccReplaceChild(reg, parent, cur, c)
            parent = c
        }
    }
    self.occ_free.Push(cur) else { fail BtaOom() }
}

// Assigns bundle `b` to register `reg`: its ranges join `occ_root[reg]`.
BacktrackAlloc.Assign(mut self, b: u32, reg: int): layout.CompileError!void {
    bd := self.bundles[int(b)]
    for k in 0..bd.n {
        r := self.lrs[int(bd.at + k)]
        try self.OccInsert(reg, r.from, r.to, b)
    }
    self.bundles[int(b)].state = BtaState.Assigned
    self.bundles[int(b)].reg = Trunc[u8](reg)
}

// Evicts every bundle assigned to register `reg` that conflicts with bundle `b`, and queues it again.
BacktrackAlloc.EvictFrom(mut self, b: u32, reg: int): layout.CompileError!void {
    bd := self.bundles[int(b)]
    self.mark += 1
    self.conflicts.Clear()
    for k in 0..bd.n {
        r := self.lrs[int(bd.at + k)]
        var y := self.OccFirstAfter(reg, r.from)
        for y != BtaNone {
            n := self.occ_nodes[int(y)]
            if n.from >= r.to {
                break
            }
            x := n.bundle
            if self.marks[int(x)] != self.mark {
                self.marks[int(x)] = self.mark
                self.conflicts.Push(x) else { fail BtaOom() }
            }
            y = n.next
        }
    }
    try self.Spend(self.conflicts.Len())
    for c in 0..self.conflicts.Len() {
        x := self.conflicts[c]
        try self.Unassign(x, reg)
        if self.bundles[int(x)].evicted < 255 {
            self.bundles[int(x)].evicted += 1
        }
        self.stats.evictions += 1
        try self.HeapPush(x)
    }
}

// Takes bundle `x`'s ranges out of `occ_root[reg]` and marks it queued.
BacktrackAlloc.Unassign(mut self, x: u32, reg: int): layout.CompileError!void {
    bd := self.bundles[int(x)]
    for k in 0..bd.n {
        r := self.lrs[int(bd.at + k)]
        try self.OccRemove(reg, r.from, x)
    }
    self.bundles[int(x)].state = BtaState.Queued
    self.bundles[int(x)].reg = BtaNoReg
}
