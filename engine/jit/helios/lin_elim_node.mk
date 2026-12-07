// What `LinRedundancy` does at each node (lin_elim.mk has the walk and the tables): a check against the value facts
// or the memory table, a load against the memory table, and the kills of writes and calls (12 5.8, 6.6; 04 14.7,
// ).

import helios_ir
import layout
import oct_front.spectrum.sem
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

// True when a runtime call proves tag `tag` on its normal (non-sentinel, non-fallback) return value.
LinCallProves(g: &helios_ir.Graph, n: helios_ir.NodeId, tag: u64): bool {
    if g.Op(n) != helios_ir.Op.CallRuntime {
        return false
    }
    k := LinTag(tag) else { return false }
    imm := g.NodeAt(n).imm
    if imm >= Trunc[u64](sem.RtEffects.Len()) {
        return false
    }
    if sem.RtEffects[Cast[int](imm)].name == "StringConcat" {
        return k == helios_ir.TagKind.String || k == helios_ir.TagKind.Reference
    }
    return false
}

// Strips `Copy`/`Refine`/forwarding chains to the underlying defining node.
LinStripCopy(g: &helios_ir.Graph, raw: helios_ir.NodeId): helios_ir.NodeId {
    var cur := g.Resolve(raw)
    for _ in 0..8 {
        if cur == helios_ir.NoNode || int(cur) >= g.NodeCount() || g.IsDead(cur) {
            return cur
        }
        op := g.Op(cur)
        if (op == helios_ir.Op.Copy || op == helios_ir.Op.Refine) && g.InputCount(cur) >= 1 {
            nxt := g.Resolve(g.Input(cur, 0))
            if nxt == cur {
                break
            }
            cur = nxt
            continue
        }
        break
    }
    return cur
}

// True when `root` statically proves `tag`, propagating through `Copy`, `Refine`, `Select`, and loop-carried /
// nested `Phi`s (co-inductively bounded, requiring at least one non-cycle leaf so degenerate cycles return false).
LinValueProves(g: &helios_ir.Graph, root: helios_ir.NodeId, tag: u64): bool {
    var work: [32]helios_ir.NodeId = [helios_ir.NoNode; 32]
    var visited: [16]helios_ir.NodeId = [helios_ir.NoNode; 16]
    var sp := 1
    var nvis := 0
    var saw_leaf := false
    work[0] = root
    for sp > 0 {
        sp -= 1
        x := g.Resolve(work[sp])
        if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) {
            return false
        }
        op := g.Op(x)
        if (op == helios_ir.Op.Copy || op == helios_ir.Op.Refine) && g.InputCount(x) >= 1 {
            if sp >= 32 {
                return false
            }
            work[sp] = g.Input(x, 0)
            sp += 1
            continue
        }
        if op == helios_ir.Op.Select && g.InputCount(x) == 3 {
            if sp + 2 > 32 {
                return false
            }
            work[sp] = g.Input(x, 1)
            work[sp + 1] = g.Input(x, 2)
            sp += 2
            continue
        }
        if op == helios_ir.Op.Phi {
            var seen := false
            for i in 0..nvis {
                if visited[i] == x {
                    seen = true
                    break
                }
            }
            if seen {
                continue
            }
            nin := g.InputCount(x)
            if nin == 0 || nvis >= 16 || sp + nin > 32 {
                return false
            }
            visited[nvis] = x
            nvis += 1
            for k in 0..nin {
                work[sp] = g.Input(x, k)
                sp += 1
            }
            continue
        }
        if !(LinBoxProves(op, tag) || LinBoxIndexProves(g, x, tag) || LinConstProves(g, x, tag) || LinCallProves(g, x, tag)) {
            return false
        }
        saw_leaf = true
    }
    return saw_leaf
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
        if tv != helios_ir.NoNode && LinValueProves(&*g, tv, tk) {
            try g.Remove(n)
            return true
        }
    }
    if op == helios_ir.Op.CheckTag {
        if a != helios_ir.NoNode && LinValueProves(&*g, a, imm) {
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
        .LoadField | .StringLength { some([LinIn(g, n, 0), helios_ir.NoNode]) }
        .LoadElement | .LoadTypedArray { some([LinIn(g, n, 0), LinIn(g, n, 1)]) }
        .LoadGlobal { some([helios_ir.NoNode, helios_ir.NoNode]) }
        _ { none }
    }
}

// Pure address/cast/clamp ops eligible for dominator-scoped GVN (`Index32ToWord64` intentionally excluded for B-9).
LinGvnPureOp(op: helios_ir.Op): bool {
    return match op {
        .UnboxIndex | .Int32ToUint32 | .Uint32ToWord64 | .Word64ToInt32 |
            .IndexClamp | .Int32Add | .Int32And { true }
        _ { false }
    }
}

// Dominator-scoped pure-op GVN: shares an identical dominating pure op (including `IndexClamp(idx_w, len_w)` so
// `StoreElement -> LoadElement` and `StoreField -> LoadField` keys match cleanly; never removes the dominating clamp).
LinRedundancy.PureGvn(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!bool {
    op := g.Op(n)
    if !LinGvnPureOp(op) {
        return false
    }
    if self.preserve_spectre && int(n) < self.protected.Len() && self.protected[int(n)] {
        return false
    }
    nin := g.InputCount(n)
    if nin < 1 || nin > 2 {
        return false
    }
    var a := LinIn(&*g, n, 0)
    var b := LinIn(&*g, n, 1)
    if a == helios_ir.NoNode || (nin == 2 && b == helios_ir.NoNode) {
        return false
    }
    if helios_ir.Info(op).commutative && b < a {
        t := a
        a = b
        b = t
    }
    imm := g.NodeAt(n).imm
    if by := self.FindValue(op, imm, a, b) {
        if by != n && by != helios_ir.NoNode && int(by) < g.NodeCount() && g.RepOf(by) == g.RepOf(n) && helios_ir.IsLiveNode(&*g, by) {
            try LinDrop(g, n, by)
            return true
        }
    }
    try self.AddValue(op, imm, a, b, n)
    return false
}

// Rewrites `StringLength(UnboxIndex(CallRuntime("StringConcat", a, b)))` to `Int32Add(StringLength(a), StringLength(b))`.
// Exact for all JS strings (normal return guarantees `units(a) + units(b) <= StringMaxUnits < 2^30 << 2^31 - 1`),
// places new `StringLength(a/b)` reads before `call` so `a`/`b` (`Index32` GC refs) are never kept live across the
// safepoint, avoids store-to-load stalls on the freshly written rope cell, and lets LICM hoist constant RHS lengths.
LinRedundancy.FoldStringConcatLength(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!bool {
    if g.RepOf(n) != helios_ir.Rep.Int32 || g.InputCount(n) != 1 {
        return false
    }
    raw_in := g.Input(n, 0)
    src := LinStripCopy(&*g, raw_in)
    if src == helios_ir.NoNode || int(src) >= g.NodeCount() || g.IsDead(src) ||
        g.Op(src) != helios_ir.Op.UnboxIndex || g.InputCount(src) != 1 {
        return false
    }
    call := LinStripCopy(&*g, g.Input(src, 0))
    if call == helios_ir.NoNode || int(call) >= g.NodeCount() || g.IsDead(call) || g.IsFloating(call) ||
        g.Op(call) != helios_ir.Op.CallRuntime || g.InputCount(call) != 2 {
        return false
    }
    imm := g.NodeAt(call).imm
    if imm >= Trunc[u64](sem.RtEffects.Len()) || sem.RtEffects[Cast[int](imm)].name != "StringConcat" {
        return false
    }
    a_idx := g.Input(call, 0)
    b_idx := g.Input(call, 1)
    if a_idx == helios_ir.NoNode || b_idx == helios_ir.NoNode || int(a_idx) >= g.NodeCount() || int(b_idx) >= g.NodeCount() ||
        g.IsDead(a_idx) || g.IsDead(b_idx) ||
        g.RepOf(a_idx) != helios_ir.Rep.Index32 || g.RepOf(b_idx) != helios_ir.Rep.Index32 {
        return false
    }
    c_blk := g.NodeAt(call).block
    n_blk := g.NodeAt(n).block
    if !self.dom.Dominates(c_blk, n_blk) {
        return false
    }
    empty := helios_ir.LocSet.Empty()
    var la := helios_ir.NoNode
    if v := self.mem.FindLoad(helios_ir.Op.StringLength, 0, a_idx, helios_ir.NoNode, empty) {
        if v != n && v != helios_ir.NoNode && int(v) < g.NodeCount() && g.RepOf(v) == helios_ir.Rep.Int32 && helios_ir.IsLiveNode(&*g, v) {
            la = v
        }
    }
    if la == helios_ir.NoNode {
        la = try g.InsertBefore(call, helios_ir.Op.StringLength, helios_ir.Rep.Int32, [a_idx][..])
        try g.SetLocs(la, empty)
        self.mem.PutLoad(helios_ir.Op.StringLength, 0, a_idx, helios_ir.NoNode, la, empty)
    }
    var lb := helios_ir.NoNode
    if v := self.mem.FindLoad(helios_ir.Op.StringLength, 0, b_idx, helios_ir.NoNode, empty) {
        if v != n && v != helios_ir.NoNode && int(v) < g.NodeCount() && g.RepOf(v) == helios_ir.Rep.Int32 && helios_ir.IsLiveNode(&*g, v) {
            lb = v
        }
    }
    if lb == helios_ir.NoNode {
        lb = try g.InsertBefore(call, helios_ir.Op.StringLength, helios_ir.Rep.Int32, [b_idx][..])
        try g.SetLocs(lb, empty)
        self.mem.PutLoad(helios_ir.Op.StringLength, 0, b_idx, helios_ir.NoNode, lb, empty)
    }
    sum := try g.InsertBefore(n, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [la, lb][..])
    self.mem.PutLoad(helios_ir.Op.StringLength, 0, raw_in, helios_ir.NoNode, sum, empty)
    try LinDrop(g, n, sum)
    return true
}

// A load: replaced by the value the table holds for its key when the representations agree, else recorded.
// Also folds `ToBoolean(BoxBit(b))` -> `b` (a boxed boolean never reads `[[IsHTMLDDA]]`, unlocking IV/range/BCE/unroll)
// and `StringLength(UnboxIndex(CallRuntime("StringConcat", a, b)))` -> `Int32Add(StringLength(a), StringLength(b))`.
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
    if op == helios_ir.Op.StringLength && (try self.FoldStringConcatLength(g, n)) {
        return true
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
        // 04 14.7, : an Atomics operation clears every typed-array class whose buffer is not proved unshared.
        // A typed-array store does too: views of two element kinds may share one buffer, so its own class does not
        // bound what it overwrites (status: question 6).
        .Atomic | .StoreTypedArray | .VecStore { self.mem.KillShared() }
        _ {}
    }
}

// Calls kill aliasing loads and typed-array loads (04 14.7, ). A poll is also a safepoint even if its write
// set becomes empty : collection may still change header bytes and narrow an array's elements kind.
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
        .Pure { try self.PureGvn(g, n) }
        _ { false }
    }
}
