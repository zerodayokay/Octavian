// Why: Executes per-node redundancy checks, load forwarding, and memory-table invalidations for `LinRedundancy`.
// What: Internal helpers (`LinDrop`, `LinIn`, `LinBoxProves`, `LinBoxIndexProves`, `LinConstProves`, `LinLoadKey`) and `LinRedundancy` node visitors (`ValueCheck`, `MemoryCheck`, `Load`, `Write`, `Call`, `Safepoint`, `Visit`).
// How: Eliminates checks already proved by dominating checks or boxed producers, forwards compatible non-narrowing loads, updates shape facts on code-emitted transitions, and conservatively clears aliasing/shared/GC-mutable entries on stores, atomics, calls, and safepoints.

// What `LinRedundancy` does at each node (lin_elim.mk has the walk and the tables): a check against the value facts
// or the memory table, a load against the memory table, and the kills of writes and calls (12 5.8, 6.6; 04 14.7,
// ).

import helios_ir
import layout
import oct_heap.word

// Replaces `n` by `by` (when `n` defines a value) and removes it.
LinDrop(g: mut helios_ir.Graph, n: helios_ir.NodeId, by: helios_ir.NodeId): layout.CompileError!void {
    if g.RepOf(n) != helios_ir.Rep.None {
        try g.ReplaceUses(n, by)
    }
    try g.Remove(n)
}

// Operand `i` of `n`, or `NoNode` past its operands.
LinIn(g: &helios_ir.Graph, n: helios_ir.NodeId, i: int): helios_ir.NodeId {
    return if i < g.InputCount(n) { g.Input(n, i) } else { helios_ir.NoNode }
}

// True when a tag check of kind `tag` on a value made by `def` cannot fail: the box itself proves the tag (12 5.8's
// "an Int32 check on a value whose representation is Int32").
LinBoxProves(def: helios_ir.Op, tag: u64): bool {
    k := LinTag(tag) else { return false }
    return match def {
        .BoxInt32 { k == helios_ir.TagKind.Int32 || k == helios_ir.TagKind.Number }
        .BoxFloat64 { k == helios_ir.TagKind.Double || k == helios_ir.TagKind.Number }
        .BoxUint32 { k == helios_ir.TagKind.Number }
        .BoxBit { k == helios_ir.TagKind.Boolean }
        _ { false }
    }
}

// True when a `BoxIndex` with tag `bk` proves a `CheckTag` of kind `tag`.
LinBoxIndexProves(g: &helios_ir.Graph, a: helios_ir.NodeId, tag: u64): bool {
    if g.Op(a) != helios_ir.Op.BoxIndex {
        return false
    }
    k := LinTag(tag) else { return false }
    bk := LinTag(g.NodeAt(a).imm) else { return false }
    if k == bk {
        return true
    }
    return k == helios_ir.TagKind.Reference && (bk == helios_ir.TagKind.Object || bk == helios_ir.TagKind.String || bk == helios_ir.TagKind.Symbol || bk == helios_ir.TagKind.BigInt)
}

// A tagged literal proves only a modeled tag of an exact, valid primitive word.
LinConstProves(g: &helios_ir.Graph, n: helios_ir.NodeId, tag: u64): bool {
    k := LinTag(tag) else { return false }
    if g.Op(n) != helios_ir.Op.ConstTagged || g.RepOf(n) != helios_ir.Rep.Tagged {
        return false
    }
    w := g.NodeAt(n).imm
    if !(word.IsInt32(w) || word.IsSpecial(w) || word.IsValidBoxedDouble(w)) {
        return false
    }
    actual := LatWordKinds(w)
    want := LatTagKinds(u8(k))
    return actual != LatAny && want != LatAny && (actual & want) == actual
}

// The tag kind a `CheckTag` immediate names, or none past the enum.
LinTag(imm: u64): ?helios_ir.TagKind {
    if imm >= u64(Trunc[u32](helios_ir.TagKindCount)) {
        return none
    }
    return some(Cast[helios_ir.TagKind](Trunc[u8](imm)))
}

// True for the checks whose fact is about a value, which no write or call changes.
LinValueCheck(op: helios_ir.Op): bool {
    return match op {
        .Guard | .CheckTag | .CheckBounds | .CheckNotHole | .CheckFunction | .CheckSameRealm | .CheckBrandRange { true }
        .Int32AddChecked | .Int32SubChecked | .Int32MulChecked | .Int32NegChecked | .Int32DivChecked | .Int32ModChecked { true }
        _ { false }
    }
}

// A value check: removed when an identical one dominates it (or, for a tag, an implying one, its box or literal), else
// recorded.
LinRedundancy.ValueCheck(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!bool {
    op := g.Op(n)
    imm := match op {
        .CheckTag | .CheckFunction | .CheckBrandRange { g.NodeAt(n).imm }
        _ { 0 }
    }
    var a := LinIn(&*g, n, 0)
    var b := LinIn(&*g, n, 1)
    if helios_ir.Info(op).commutative && b < a {
        t := a
        a = b
        b = t
    }
    if op == helios_ir.Op.Guard && a != helios_ir.NoNode && g.Op(a) == helios_ir.Op.TagTest {
        tv := LinIn(&*g, a, 0)
        tk := g.NodeAt(a).imm
        if tv != helios_ir.NoNode && (LinBoxProves(g.Op(tv), tk) || LinBoxIndexProves(&*g, tv, tk) || LinConstProves(&*g, tv, tk)) {
            try g.Remove(n)
            return true
        }
    }
    if op == helios_ir.Op.CheckTag {
        if a != helios_ir.NoNode && (LinBoxProves(g.Op(a), imm) || LinBoxIndexProves(&*g, a, imm) || LinConstProves(&*g, a, imm)) {
            try g.Remove(n)
            return true
        }
        // An Int32 or a Double check implies a Number check.
        if imm == u64(u8(helios_ir.TagKind.Number)) {
            for k in [helios_ir.TagKind.Int32, helios_ir.TagKind.Double] {
                if by := self.FindValue(op, u64(u8(k)), a, b) {
                    try LinDrop(g, n, by)
                    return true
                }
            }
        }
    }
    if by := self.FindValue(op, imm, a, b) {
        try LinDrop(g, n, by)
        return true
    }
    try self.AddValue(op, imm, a, b, n)
    return false
}

// True when every shape of fact `f` is in the extra run `run` of a `CheckShape`.
LinShapesWithin(g: &helios_ir.Graph, f: &LinMemEntry, run: u64): bool {
    check := g.ExtraRun(run)
    if !f.run {
        return LinInRun(check, Trunc[u32](f.imm))
    }
    for s in g.ExtraRun(f.imm) {
        if !LinInRun(check, s) {
            return false
        }
    }
    return true
}

LinInRun(run: []u32, s: u32): bool {
    for x in run {
        if x == s {
            return true
        }
    }
    return false
}

// A check of mutable memory (shape, elements kind, attachment): removed when the memory table already holds its
// fact, else recorded there.
LinRedundancy.MemoryCheck(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, fact: LinFact): layout.CompileError!bool {
    obj := LinIn(&*g, n, 0)
    imm := g.NodeAt(n).imm
    if f := self.mem.FindFact(fact, obj) {
        holds := match fact {
            .Shape { LinShapesWithin(&*g, &f, imm) }
            .Kind { f.imm == imm }
            _ { true }
        }
        if holds {
            try g.Remove(n)
            return true
        }
    }
    e := LinMemEntry(live: true, fact: fact, op: g.Op(n), imm: imm, run: fact == LinFact.Shape, a: obj, b: helios_ir.NoNode, val: n, locs: helios_ir.LocSet.Empty())
    self.mem.PutFact(e)
    return false
}

// The memory-table key of a load op: (base, index), or none for a read the table does not forward.
LinLoadKey(g: &helios_ir.Graph, n: helios_ir.NodeId): ?[2]helios_ir.NodeId {
    return match g.Op(n) {
        .LoadField { some([LinIn(g, n, 0), helios_ir.NoNode]) }
        .LoadElement | .LoadTypedArray { some([LinIn(g, n, 0), LinIn(g, n, 1)]) }
        .LoadGlobal { some([helios_ir.NoNode, helios_ir.NoNode]) }
        _ { none }
    }
}

// A load: replaced by the value the table holds for its key when the representations agree, else recorded.
// Also folds `ToBoolean(BoxBit(b))` -> `b` (a boxed boolean never reads `[[IsHTMLDDA]]`, unlocking IV/range/BCE/unroll).
LinRedundancy.Load(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!bool {
    if g.Op(n) == helios_ir.Op.ToBoolean && g.InputCount(n) == 1 {
        src := g.Input(n, 0)
        if src != helios_ir.NoNode && !g.IsDead(src) && g.Op(src) == helios_ir.Op.BoxBit && g.InputCount(src) == 1 {
            bit := g.Input(src, 0)
            if bit != helios_ir.NoNode && !g.IsDead(bit) && g.RepOf(bit) == helios_ir.Rep.Bit {
                try LinDrop(g, n, bit)
                return true
            }
        }
    }
    // A redundant raw address load might make its previous value live past a safepoint or into another block (J26).
    if g.RepOf(n) == helios_ir.Rep.Addr {
        return false
    }
    key := LinLoadKey(&*g, n) else { return false }
    nd := g.NodeAt(n)
    op := nd.op
    imm := nd.imm
    locs := if op == helios_ir.Op.LoadTypedArray || (nd.flags & helios_ir.LoadSharedMem) != 0 {
        nd.locs.Union(helios_ir.LocSet.TypedArrays())
    } else {
        nd.locs
    }
    if v := self.mem.FindLoad(op, imm, key[0], key[1], locs) {
        if v != n && v != helios_ir.NoNode && int(v) < g.NodeCount() && g.RepOf(v) == g.RepOf(n) && helios_ir.IsLiveNode(&*g, v) {
            try LinDrop(g, n, v)
            return true
        }
    }
    self.mem.PutLoad(op, imm, key[0], key[1], n, locs)
    return false
}

// A write: it clears what it may overwrite, then records what it stored. A typed-array store records nothing (its
// kind may narrow the value, and J6 canonicalizes a NaN it stores), so only a load forwards to a typed-array load;
// a double stored into elements records nothing either (01 E8).
LinRedundancy.Write(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId) {
    nd := g.NodeAt(n)
    op := nd.op
    if op == helios_ir.Op.StoreGlobal {
        self.mem.KillGlobalSlot(nd.imm, nd.locs)
    } else {
        self.mem.KillLoads(nd.locs)
    }
    if (op == helios_ir.Op.StoreField && nd.imm < LinHeaderBytes) || op == helios_ir.Op.StoreRaw {
        self.mem.KillFacts(LinFact.Shape)
        self.mem.KillFacts(LinFact.Kind)
    }
    if nd.locs.MayAlias(helios_ir.LocSet.BufferState()) {
        self.mem.KillFacts(LinFact.Attached)
    }
    match op {
        .StoreField {
            obj := LinIn(g, n, 0)
            val := LinIn(g, n, 1)
            if (nd.flags & helios_ir.StoreSharedStruct) != 0 {
                // 04 5.1 / 14.7 (A13/A36): shared-struct stores write shared memory; kill shared loads and never forward.
                self.mem.KillShared()
            } else {
                self.mem.PutLoad(helios_ir.Op.LoadField, nd.imm, obj, helios_ir.NoNode, val, nd.locs)
            }
            // The code's own transition: a constant stored at the shape offset is the object's shape now (6.6).
            if s := PeaShapeStore(g, n, LinShapeOffset) {
                self.mem.PutFact(LinMemEntry(live: true, fact: LinFact.Shape, op: op, imm: s, run: false, a: obj, b: helios_ir.NoNode, val: n, locs: helios_ir.LocSet.Empty()))
            }
        }
        .StoreElement {
            // 01 E8: a Double store replaces every NaN by FFF8_0000_0000_0000, so what a later load reads may not
            // be a Float64 value's bits (the hole NaN among them); only a value of another representation forwards.
            val := LinIn(g, n, 2)
            if val != helios_ir.NoNode && g.RepOf(val) != helios_ir.Rep.Float64 {
                self.mem.PutLoad(helios_ir.Op.LoadElement, nd.imm, LinIn(g, n, 0), LinIn(g, n, 1), val, nd.locs)
            }
        }
        .StoreGlobal {
            self.mem.PutLoad(helios_ir.Op.LoadGlobal, nd.imm, helios_ir.NoNode, helios_ir.NoNode, LinIn(g, n, 0), nd.locs)
        }
        // 04 14.7, an Atomics operation clears every typed-array class whose buffer is not proved unshared.
        // A typed-array store does too: views of two element kinds may share one buffer, so its own class does not
        // bound what it overwrites (status: question 6).
        .Atomic | .StoreTypedArray | .VecStore { self.mem.KillShared() }
        _ {}
    }
}

// Calls kill aliasing loads and typed-array loads. A poll is also a safepoint even if its write
// set becomes empty: collection may still change header bytes and narrow an array's elements kind.
LinRedundancy.Call(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId) {
    locs := g.NodeAt(n).locs
    self.mem.KillLoads(locs)
    self.mem.KillShared()
    if g.IsSafepoint(n) || g.Op(n) == helios_ir.Op.Poll {
        self.Safepoint(g)
    }
    if g.Op(n) == helios_ir.Op.Poll && locs.IsEmpty() {
        return
    }
    self.mem.KillFacts(LinFact.Shape)
    self.mem.KillFacts(LinFact.Kind)
    self.mem.KillFacts(LinFact.Attached)
}

// An allocation, a safepoint (CT3.1): a collection there may narrow an array no root of the pause names, rewriting
// its elements store and then its kind byte (01 E6). E7 requires the backing-store index be reloaded and the
// kept kind check roots the receiver. Shapes, attachment and the values of ordinary fields are not rewritten.
LinRedundancy.Safepoint(mut self, g: &helios_ir.Graph) {
    self.mem.KillFacts(LinFact.Kind)
    self.mem.KillGcLoads(g)
}

// Visits node `n`; true when it removed it.
LinRedundancy.Visit(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!bool {
    op := g.Op(n)
    return match g.NodeAt(n).effect {
        .Check {
            match op {
                .CheckShape { try self.MemoryCheck(g, n, LinFact.Shape) }
                .CheckElementsKind { try self.MemoryCheck(g, n, LinFact.Kind) }
                .CheckNotDetached { try self.MemoryCheck(g, n, LinFact.Attached) }
                _ {
                    if LinValueCheck(op) { try self.ValueCheck(g, n) } else { false }
                }
            }
        }
        .Read { try self.Load(g, n) }
        .Write {
            self.Write(&*g, n)
            false
        }
        .Call {
            self.Call(&*g, n)
            false
        }
        .Alloc {
            self.Safepoint(&*g)
            false
        }
        _ { false }
    }
}
