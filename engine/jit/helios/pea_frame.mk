// Why: Exits in scalar-replaced code must either reconstruct non-escaping virtual objects via Remat recipes or materialize them beforehand when recipes cannot represent them.
// What: PeaPass methods ChainTracked, FrameEscapes, RematBlocked, Unexpressible, RematFrame, RematValue, RematOf, HasRemat, PendingField, and MakeRemat.
// How: Checks whether virtual objects named in a frame state can be expressed as acyclic RematObject/RematArguments nodes with all fields initialized, materializes unexpressible closures before the exit, and builds deduplicated Remat recipes.

import helios_ir
import layout

// True when frame state `fs`'s chain holds a value that may reference a candidate, so a chain that holds none costs
// O(1) at every node that carries it. Memoized per original frame state, so the test is static: `Tracked` of the
// value itself, not of what a replaced load stands for this round (a replaced load is `Tracked` itself, and a value
// that is not is never replaced or forwarded by the pass).
PeaPass.ChainTracked(mut self, g: &helios_ir.Graph, fs: helios_ir.FrameStateId): layout.CompileError!bool {
    // Outward to the first memoized state (or the end), then inward: a state's chain holds one when its parent's
    // does or one of its own values is.
    self.chain.Clear()
    var f := fs
    var any := false
    for f != helios_ir.NoFrameState {
        if int(f) < self.fs_refs.Len() && self.fs_refs[int(f)] != 0 {
            any = self.fs_refs[int(f)] == 2
            break
        }
        self.chain.Push(f) else { fail helios_ir.LimitError() }
        f = g.FrameStateAt(f).parent
    }
    var i := self.chain.Len()
    for i > 0 {
        i -= 1
        s := self.chain[i]
        st := *g.FrameStateAt(s)
        for k in 0..int(st.nvalues) {
            if any {
                break
            }
            any = self.Tracked(g.FrameStateValue(s, k))
        }
        if int(s) < self.fs_refs.Len() {
            self.fs_refs[int(s)] = if any { 2 } else { 1 }
        }
    }
    return any
}

// The virtual objects of work state `w` that node `n`'s frame state lets escape: every one it names when `n` is a call that
// may run script (6.7), else the ones no recipe can express and the escapes of its other values' cones.
PeaPass.FrameEscapes(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId, w: int): layout.CompileError!u64 {
    nd := g.NodeAt(n)
    var fs := nd.frame_state
    if !try self.ChainTracked(g, fs) {
        return 0
    }
    runs := nd.effect == helios_ir.Effect.Call && (nd.flags & helios_ir.CallMayRunScript) != 0
    var bits: u64 = 0
    var named: u64 = 0
    for fs != helios_ir.NoFrameState {
        fst := *g.FrameStateAt(fs)
        for k in 0..int(fst.nvalues) {
            d := g.FrameStateValue(fs, k)
            if d == helios_ir.NoNode {
                continue
            }
            al := self.AliasOf(self.Res(g, d))
            if al != PeaNoAlias && self.Status(w, int(al >> 2)) == PeaVirtual {
                v := int(al >> 2)
                if runs || (al & 3) == PeaElems {
                    bits |= PeaBit(v)
                } else {
                    named |= PeaBit(v)
                }
                continue
            }
            bits |= try self.Collect(g, d, w)
        }
        fs = fst.parent
    }
    return bits | try self.RematBlocked(g, w, named)
}

// The virtual objects reachable through fields from `roots` that a recipe cannot express (an array, an object with
// a slot of its shape not written, an elements-store field value, a cycle), and the escapes of field values' cones.
// An explicit-stack depth-first walk: `grey` objects are on the stack, `black` ones done.
PeaPass.RematBlocked(mut self, g: &helios_ir.Graph, w: int, roots: u64): layout.CompileError!u64 {
    var blocked: u64 = 0
    var grey: u64 = 0
    var black: u64 = 0
    var next: [64]u8 = [0; 64]
    var path: [64]u8 = [0; 64]
    for r in 0..self.nv {
        if (roots & PeaBit(r)) == 0 || (black & PeaBit(r)) != 0 {
            continue
        }
        var depth := 1
        path[0] = Trunc[u8](r)
        next[r] = 0
        grey |= PeaBit(r)
        blocked |= self.Unexpressible(g, w, r)
        for depth > 0 {
            v := int(path[depth - 1])
            vt := self.virts[v]
            if int(next[v]) >= int(vt.cap) {
                grey &= ~PeaBit(v)
                black |= PeaBit(v)
                depth -= 1
                continue
            }
            k := int(next[v])
            next[v] += 1
            d := self.SlotOf(w, v, k)
            if d == helios_ir.NoNode {
                continue
            }
            al := self.AliasOf(self.Res(g, d))
            if al == PeaNoAlias || self.Status(w, int(al >> 2)) != PeaVirtual {
                blocked |= try self.Collect(g, d, w)
                continue
            }
            u := int(al >> 2)
            if (al & 3) == PeaElems || (grey & PeaBit(u)) != 0 {
                blocked |= PeaBit(u)
                continue
            }
            if (black & PeaBit(u)) == 0 {
                if depth == PeaMaxVirtual {
                    fail layout.CompileError.Internal()
                }
                grey |= PeaBit(u)
                blocked |= self.Unexpressible(g, w, u)
                next[u] = 0
                path[depth] = Trunc[u8](u)
                depth += 1
            }
        }
    }
    return blocked
}

// `v`'s bit when no recipe can express it: an array, or an object with a slot of its shape not written or holding a
// value that is not a value word (a `Remat` field recipe gives a value word, 5.9, which an `Int32` field's raw bits
// are not, and an `Index32` one has no recipe form, J42).
PeaPass.Unexpressible(&self, g: &helios_ir.Graph, w: int, v: int): u64 {
    vt := self.virts[v]
    if vt.kind == PeaKind.Array {
        return PeaBit(v)
    }
    if vt.kind == PeaKind.Object {
        for k in 0..self.shapes.Count(self.Info(w, v)) {
            x := self.SlotOf(w, v, k)
            if x == helios_ir.NoNode || self.SlotRep(g, x) != helios_ir.Rep.Tagged {
                return PeaBit(v)
            }
        }
    }
    return 0
}

// Rewrites node `n`'s frame-state chain for work state `w` (its escapes already materialized): a virtual object becomes its
// recipe node, an alias of a materialized one that node, a cone its rebuilt copy; each changed frame is interned
// anew, outermost first, so frames other nodes share stay as they are. While the state has not changed since the
// last rewrite in this block, the same frame state gets the same rewrite, so the guards of one bytecode keep
// sharing one frame state (5.9's shared exit snippet). Apply rounds only.
PeaPass.RematFrame(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, w: int): layout.CompileError!void {
    top := g.NodeAt(n).frame_state
    if !try self.ChainTracked(&*g, top) {
        return
    }
    if top == self.last_fs && self.epoch == self.last_epoch {
        if self.last_new != top {
            try g.SetFrameState(n, self.last_new)
        }
        return
    }
    self.chain.Clear()
    var fs := top
    for fs != helios_ir.NoFrameState {
        self.chain.Push(fs) else { fail helios_ir.LimitError() }
        fs = g.FrameStateAt(fs).parent
    }
    var parent := helios_ir.NoFrameState
    var i := self.chain.Len()
    for i > 0 {
        i -= 1
        old := self.chain[i]
        fst := *g.FrameStateAt(old)
        var changed := fst.parent != parent
        self.vals.Clear()
        for k in 0..int(fst.nvalues) {
            d := g.FrameStateValue(old, k)
            y := if d == helios_ir.NoNode { d } else { try self.RematValue(g, d, w, n) }
            if y != d {
                changed = true
            }
            self.vals.Push(y) else { fail helios_ir.LimitError() }
        }
        parent = if changed { try g.InternFrameState(fst.code, fst.offset, parent, fst.pending, self.vals.Items()) } else { old }
    }
    if parent != top {
        try g.SetFrameState(n, parent)
    }
    // Making recipes changes no state, so the epoch is the one the rewrite was made in.
    self.last_fs = top
    self.last_new = parent
    self.last_epoch = self.epoch
}

// The frame-state value for `d` in work state `w`: a virtual object's recipe node, else the rebuilt value.
PeaPass.RematValue(mut self, g: mut helios_ir.Graph, d: helios_ir.NodeId, w: int, at: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    al := self.AliasOf(self.Res(&*g, d))
    if al != PeaNoAlias && self.Status(w, int(al >> 2)) == PeaVirtual {
        return try self.RematOf(g, int(al >> 2), w, at)
    }
    return try self.Rebuild(g, d, w, at)
}

// The recipe node of virtual object `root` and, first, of every virtual object its fields reach (no cycle:
// `RematBlocked` materialized those), each made once per epoch (`remat`, `remat_at`): two registers naming one
// object name one recipe, so the exit rebuilds one object, and the next exit of the block reuses it while the state
// is unchanged.
PeaPass.RematOf(mut self, g: mut helios_ir.Graph, root: int, w: int, at: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    var path: [64]u8 = [0; 64]
    var depth := 1
    path[0] = Trunc[u8](root)
    for depth > 0 {
        v := int(path[depth - 1])
        if self.HasRemat(v) {
            depth -= 1
            continue
        }
        if u := self.PendingField(&*g, w, v) {
            if depth == PeaMaxVirtual {
                // A cycle RematBlocked did not materialize: a bug of this pass, reported as a failed compile.
                fail layout.CompileError.Internal()
            }
            path[depth] = Trunc[u8](u)
            depth += 1
            continue
        }
        self.remat[v] = try self.MakeRemat(g, v, w, at)
        self.remat_at[v] = self.epoch
        depth -= 1
    }
    return self.remat[root]
}

// True when `v`'s recipe was made in the current epoch.
PeaPass.HasRemat(&self, v: int): bool {
    return self.remat_at[v] == self.epoch
}

// A virtual object a field of `v` names whose recipe is not made yet, or none.
PeaPass.PendingField(&self, g: &helios_ir.Graph, w: int, v: int): ?int {
    vt := self.virts[v]
    for k in 0..int(vt.cap) {
        d := self.SlotOf(w, v, k)
        if d == helios_ir.NoNode {
            continue
        }
        al := self.AliasOf(self.Res(g, d))
        if al != PeaNoAlias && self.Status(w, int(al >> 2)) == PeaVirtual && !self.HasRemat(int(al >> 2)) {
            return some(int(al >> 2))
        }
    }
    return none
}

// The detached recipe node of `v`, whose field recipes exist: `RematObject` of its shape and slots, or
// `RematArguments` of its operands.
PeaPass.MakeRemat(mut self, g: mut helios_ir.Graph, v: int, w: int, at: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    vt := self.virts[v]
    var ins: [16]helios_ir.NodeId = [helios_ir.NoNode; 16]
    n := if vt.kind == PeaKind.Object { self.shapes.Count(self.Info(w, v)) } else { int(vt.cap) }
    for k in 0..n {
        d := self.SlotOf(w, v, k)
        al := self.AliasOf(self.Res(&*g, d))
        ins[k] = if al != PeaNoAlias && self.Status(w, int(al >> 2)) == PeaVirtual { self.remat[int(al >> 2)] } else { try self.Rebuild(g, d, w, at) }
    }
    var r := helios_ir.NoNode
    if vt.kind == PeaKind.Object {
        r = try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, self.shapes.Id(self.Info(w, v)), ins[..n])
    } else {
        r = try g.Add(helios_ir.NoBlock, helios_ir.Op.RematArguments, helios_ir.Rep.Tagged, ins[..n])
    }
    try self.Mark(r, v)
    return r
}
