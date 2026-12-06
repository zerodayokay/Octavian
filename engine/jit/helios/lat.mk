// Why: Runs Helios O1 forward type-lattice dataflow analysis over the IR graph to drive speculative unboxing and check specialization.
// What: `LatInt32`..`LatReference`, `LatMaxShapes`, `LatType` (`Bottom`, `Of`, `IsInt32`, `IsNumber`, `AnyShape`), `LatTypes`, and `LatPass` (`New`, `Types`, `SteppedPass`).
// How: Tracks a 9-bit JS value-kind mask plus up to `LatMaxShapes` object shape ids per node; refines phi inputs along edges from dominating `CheckTag`/`CheckShape` nodes without collapsing unions to `Any`, ensuring fixed lattice height and O((nodes + operands) x height) convergence.

import helios_ir
import layout
import oct_heap.word

/// Lattice kind bit: an int32 value word (or a raw Int32 value).
export const LatInt32: u16 = 0x001
/// Lattice kind bit: a double value word (or a raw Float64 value).
export const LatFloat64: u16 = 0x002
/// Lattice kind bit: `true` or `false` (or a raw Bit).
export const LatBoolean: u16 = 0x004
/// Lattice kind bit: a string.
export const LatString: u16 = 0x008
/// Lattice kind bit: a symbol.
export const LatSymbol: u16 = 0x010
/// Lattice kind bit: a BigInt.
export const LatBigInt: u16 = 0x020
/// Lattice kind bit: `undefined`.
export const LatUndefined: u16 = 0x040
/// Lattice kind bit: `null`.
export const LatNull: u16 = 0x080
/// Lattice kind bit: an object (of the type's shape set).
export const LatObject: u16 = 0x100
/// `Number`: Int32 or Float64.
export const LatNumber: u16 = 0x003
/// `Any`: every kind.
export const LatAny: u16 = 0x1FF
/// The kinds a cage reference may have: Object, String, Symbol, BigInt.
export const LatReference: u16 = LatObject | LatString | LatSymbol | LatBigInt

/// The most shape ids an Object type names; one more widens it to Object of any shape (matching `CheckShape`'s max of 4).
export const LatMaxShapes: int = 4

// `LatType.nshapes` of an Object of any shape.
const LatAnyShapes: u8 = 0xFF

/// One lattice element (8 bytes). The bottom element (no kind) is the type of a node not yet reached.
export struct LatType {
    /// The kind bits (`LatInt32` ...).
    export kinds: u16
    /// With the Object bit: the number of shape ids at `at` in the table's shape pool, or 0xFF for any shape.
    export nshapes: u8
    /// The first shape id's index in the shape pool.
    export at: u32
}

/// The bottom element: no value yet.
export LatType.Bottom(): LatType {
    return LatType(kinds: 0, nshapes: 0, at: 0)
}

/// The element of kinds `kinds`, any shape when it includes Object.
export LatType.Of(kinds: u16): LatType {
    n: u8 = if (kinds & LatObject) != 0 { LatAnyShapes } else { 0 }
    return LatType(kinds: kinds, nshapes: n, at: 0)
}

/// True when every value is an int32 (and some value exists).
export LatType.IsInt32(self): bool {
    return self.kinds == LatInt32
}

/// True when every value is a number (and some value exists).
export LatType.IsNumber(self): bool {
    return self.kinds != 0 && (self.kinds & ~LatNumber) == 0
}

/// True when every value is a boolean (and some value exists).
export LatType.IsBoolean(self): bool {
    return self.kinds == LatBoolean
}

/// True when the shape set is "any shape" (or there is no Object bit).
export LatType.AnyShape(self): bool {
    return self.nshapes == LatAnyShapes
}

// A lattice element being computed: its shape ids inline, sorted ascending, so two are compared in O(1).
struct LatVal {
    kinds: u16
    n: u8
    ids: [4]u32
}

// The value of no kind.
LatNone(): LatVal {
    return LatVal(kinds: 0, n: 0, ids: [0, 0, 0, 0])
}

// The value of kinds `kinds`, any shape.
LatKinds(kinds: u16): LatVal {
    n: u8 = if (kinds & LatObject) != 0 { LatAnyShapes } else { 0 }
    return LatVal(kinds: kinds, n: n, ids: [0, 0, 0, 0])
}

// An Object of exactly the shapes `ids` (one to four of them), sorted; more than four is any shape.
LatShapes(ids: []u32): LatVal {
    var v := LatVal(kinds: LatObject, n: 0, ids: [0, 0, 0, 0])
    for id in ids {
        v = LatAddShape(v, id)
    }
    if ids.Len() == 0 {
        v.n = LatAnyShapes
    }
    return v
}

// `v` with shape id `id` added in order; past `LatMaxShapes` ids it is any shape.
LatAddShape(v: LatVal, id: u32): LatVal {
    if v.n == LatAnyShapes {
        return v
    }
    var r := v
    var i := 0
    for i < int(r.n) && r.ids[i] < id {
        i += 1
    }
    if i < int(r.n) && r.ids[i] == id {
        return r
    }
    if int(r.n) == LatMaxShapes {
        r.n = LatAnyShapes
        return r
    }
    var k := int(r.n)
    for k > i {
        r.ids[k] = r.ids[k - 1]
        k -= 1
    }
    r.ids[i] = id
    r.n += 1
    return r
}

// The join of `x` and `y`: the union of their kinds and of their shape sets.
LatJoin(x: LatVal, y: LatVal): LatVal {
    if x.kinds == 0 {
        return y
    }
    if y.kinds == 0 {
        return x
    }
    var r := x
    r.kinds = x.kinds | y.kinds
    if (r.kinds & LatObject) == 0 {
        r.n = 0
        return r
    }
    if (x.kinds & LatObject) == 0 {
        r.n = y.n
        r.ids = y.ids
        return r
    }
    if (y.kinds & LatObject) == 0 || y.n == LatAnyShapes {
        r.n = if (y.kinds & LatObject) == 0 { x.n } else { LatAnyShapes }
        return r
    }
    for i in 0..int(y.n) {
        r = LatAddShape(r, y.ids[i])
    }
    return r
}

// `v` with only the kinds of `mask` (and no shape set once the Object bit goes).
LatMeetKinds(v: LatVal, mask: u16): LatVal {
    var r := v
    r.kinds = v.kinds & mask
    if (r.kinds & LatObject) == 0 {
        r.n = 0
    }
    return r
}

// What `v` is where check `c` on it has passed: met with `CheckTag`'s kinds, or with `CheckShape`'s ids as its shape
// set (the shape at the check; see the file comment), its kinds kept.
LatMeetCheck(g: &helios_ir.Graph, v: LatVal, c: helios_ir.NodeId): LatVal {
    nd := g.NodeAt(c)
    if nd.op == helios_ir.Op.CheckTag {
        return LatMeetKinds(v, LatTagKinds(Trunc[u8](nd.imm)))
    }
    if (v.kinds & LatObject) == 0 {
        return v
    }
    var r := LatShapes(g.ExtraRun(nd.imm))
    r.kinds = v.kinds
    return r
}

// The kinds a `TagKind` (`CheckTag`'s, `BoxIndex`'s immediate) admits; every kind for one that names no JavaScript
// value kind (the hole, the sentinels).
LatTagKinds(tag: u8): u16 {
    if int(tag) >= helios_ir.TagKindCount {
        return LatAny
    }
    return match Cast[helios_ir.TagKind](tag) {
        .Int32 { LatInt32 }
        .Double { LatFloat64 }
        .Number { LatNumber }
        .String { LatString }
        .Symbol { LatSymbol }
        .BigInt { LatBigInt }
        .Object { LatObject }
        .Undefined { LatUndefined }
        .Null { LatNull }
        .Nullish { LatUndefined | LatNull }
        .Boolean { LatBoolean }
        .Reference { LatReference }
        _ { LatAny }
    }
}

// The kind of the value word `w` (a `ConstTagged` immediate); `LatAny` for a non-JS value.
LatWordKinds(w: u64): u16 {
    if word.IsInt32(w) {
        return LatInt32
    }
    if word.IsDouble(w) {
        return LatFloat64
    }
    if word.IsObject(w) {
        return LatObject
    }
    if word.IsString(w) {
        return LatString
    }
    if word.IsSymbol(w) {
        return LatSymbol
    }
    if word.IsBigInt(w) {
        return LatBigInt
    }
    if word.IsBoolean(w) {
        return LatBoolean
    }
    if word.IsUndefined(w) {
        return LatUndefined
    }
    if word.IsNull(w) {
        return LatNull
    }
    return LatAny
}

/// The result of the lattice pass: a type per node id, dense, and the shape pool the types' shape sets live in.
export view struct LatTypes {
    types: List[LatType]
    pool: List[u32]
}

/// An empty table in `a`.
export LatTypes.New(a: &Arena): LatTypes from a {
    return LatTypes(types: List[LatType].New(a), pool: List[u32].New(a))
}

/// The type of node `n`: Any for a node made after the table was filled, which no pass has typed.
export LatTypes.TypeOf(&self, n: helios_ir.NodeId): LatType {
    if int(n) >= self.types.Len() {
        return LatType.Of(LatAny)
    }
    return self.types[int(n)]
}

/// The shape ids of `t`'s shape set (empty for any shape or no Object bit).
export LatTypes.ShapesOf(&self, t: LatType): []u32 from self {
    if t.nshapes == LatAnyShapes || t.nshapes == 0 {
        return self.pool.Items()[0..0]
    }
    return self.pool.Items()[int(t.at)..int(t.at) + int(t.nshapes)]
}

/// Gives node `n` the type `t`, growing the table to `n` (for a node a pass inserts).
export LatTypes.Set(mut self, n: helios_ir.NodeId, t: LatType): layout.CompileError!void {
    for self.types.Len() <= int(n) {
        self.types.Push(LatType.Of(LatAny)) else { fail LatOom() }
    }
    self.types[int(n)] = t
}

// The working value of `n`'s stored type.
LatTypes.Val(&self, n: helios_ir.NodeId): LatVal {
    t := self.TypeOf(n)
    var v := LatVal(kinds: t.kinds, n: t.nshapes, ids: [0, 0, 0, 0])
    if t.nshapes != LatAnyShapes {
        for i in 0..int(t.nshapes) {
            v.ids[i] = self.pool[int(t.at) + i]
        }
    }
    return v
}

// True when `v` equals `n`'s stored type.
LatTypes.Same(&self, n: helios_ir.NodeId, v: LatVal): bool {
    t := self.types[int(n)]
    if t.kinds != v.kinds || t.nshapes != v.n {
        return false
    }
    if v.n == LatAnyShapes {
        return true
    }
    for i in 0..int(v.n) {
        if self.pool[int(t.at) + i] != v.ids[i] {
            return false
        }
    }
    return true
}

// Stores `v` as `n`'s type, its shape ids appended to the pool (a type grows at most five times, so the pool is
// O(nodes)).
LatTypes.Store(mut self, n: helios_ir.NodeId, v: LatVal): layout.CompileError!void {
    at := Trunc[u32](self.pool.Len())
    if v.n != LatAnyShapes {
        for i in 0..int(v.n) {
            self.pool.Push(v.ids[i]) else { fail LatOom() }
        }
    }
    self.types[int(n)] = LatType(kinds: v.kinds, nshapes: v.n, at: at)
}

// The error an exhausted arena becomes.
LatOom(): layout.CompileError {
    return helios_ir.LimitError()
}

// The phases of the lattice pass.
enum LatPhase {
    // Queueing every live node, placed ones in reverse post-order, then the detached ones.
    Seed
    // Re-evaluating queued nodes until none changes.
    Solve
    // Finished.
    Done
}

/// The stepped type-lattice pass: one unit of budget is one node queued or evaluated. `New` builds
/// the use index, the orders and the index of checks per operand in O(nodes + operands) before the first step.
export view struct LatPass {
    phase: LatPhase
    cursor: int
    rpo: helios_ir.Rpo
    dom: helios_ir.DomTree
    pos: []u32
    uses: helios_ir.UseIndex
    // The CheckTag and CheckShape nodes on each operand: `checks[check_at[n]..check_at[n + 1]]`.
    check_at: []u32
    checks: []helios_ir.NodeId
    queued: mut []bool
    work: List[helios_ir.NodeId]
    types: LatTypes
}

/// The pass's state for `g`, in `a`.
export LatPass.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LatPass from a {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    pos := try helios_ir.ComputePositions(g, a)
    uses := try helios_ir.BuildUseIndex(g, a)
    nn := g.NodeCount()
    var check_at := a.Slice[u32](nn + 1) else { fail LatOom() }
    for i in 0..nn {
        n := Trunc[u32](i)
        if LatIsCheckOn(g, n) {
            check_at[int(LatSubject(g, n)) + 1] += 1
        }
    }
    for i in 0..nn {
        check_at[i + 1] += check_at[i]
    }
    var checks := a.Slice[u32](int(check_at[nn])) else { fail LatOom() }
    var fill := a.Slice[u32](nn) else { fail LatOom() }
    for i in 0..nn {
        fill[i] = check_at[i]
    }
    for i in 0..nn {
        n := Trunc[u32](i)
        if LatIsCheckOn(g, n) {
            d := int(LatSubject(g, n))
            checks[int(fill[d])] = n
            fill[d] += 1
        }
    }
    var queued := a.Slice[bool](nn) else { fail LatOom() }
    var types := LatTypes.New(a)
    for _ in 0..nn {
        types.types.Push(LatType.Bottom()) else { fail LatOom() }
    }
    return LatPass(
        phase: LatPhase.Seed,
        cursor: 0,
        rpo: rpo,
        dom: dom,
        pos: pos,
        uses: uses,
        check_at: check_at[..],
        checks: checks[..],
        queued: queued,
        work: List[helios_ir.NodeId].New(a),
        types: types,
    )
}

/// The types the pass computed; complete once it is done.
export LatPass.Types(&self): &LatTypes from self {
    return &self.types
}

// True when `n` is a live, placed `CheckTag` or `CheckShape` with its operand set: a check that refines that
// operand where it dominates.
LatIsCheckOn(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    op := g.Op(n)
    if op != helios_ir.Op.CheckTag && op != helios_ir.Op.CheckShape {
        return false
    }
    return helios_ir.IsLiveNode(g, n) && !g.IsFloating(n) && g.InputCount(n) == 1 && g.Input(n, 0) != helios_ir.NoNode
}

// The node check `n` (one `LatIsCheckOn` accepts) refines: its operand, or for a `CheckShape` on the `UnboxIndex` of
// a value, that value.
LatSubject(g: &helios_ir.Graph, n: helios_ir.NodeId): helios_ir.NodeId {
    x := g.Input(n, 0)
    if g.Op(n) == helios_ir.Op.CheckShape && g.Op(x) == helios_ir.Op.UnboxIndex && g.InputCount(x) == 1 {
        y := g.Input(x, 0)
        if y != helios_ir.NoNode {
            return y
        }
    }
    return x
}

// Queues `n` unless it is queued already.
LatPass.Push(mut self, n: helios_ir.NodeId): layout.CompileError!void {
    if self.queued[int(n)] {
        return
    }
    self.queued[int(n)] = true
    self.work.Push(n) else { fail LatOom() }
}

// The type of value x where it is used, narrowed by checks that dominate that use. A Refine keeps the
// path's type on its own SSA value rather than widening it to the input's type on other paths.
LatPass.CheckedVal(&self, g: &helios_ir.Graph, x: helios_ir.NodeId, end: helios_ir.NodeId): LatVal {
    if x == helios_ir.NoNode {
        return LatNone()
    }
    var v := self.types.Val(x)
    if end == helios_ir.NoNode || v.kinds == 0 {
        return v
    }
    for i in int(self.check_at[int(x)])..int(self.check_at[int(x) + 1]) {
        c := self.checks[i]
        if helios_ir.NodeDominates(g, &self.dom, self.pos, c, end) {
            v = LatMeetCheck(g, v, c)
        }
    }
    return v
}

// Like `CheckedVal`, but strictly excludes `end` itself and tolerates post-lattice inserted nodes (e.g. `Box*`
// from `ReprPhi`), so `ReprPass.ObserveNode` can prove a `CheckTag` dominated by an earlier `CheckTag` on `x`.
LatPass.CheckedValStrict(&self, g: &helios_ir.Graph, x: helios_ir.NodeId, end: helios_ir.NodeId): LatVal {
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) {
        return LatNone()
    }
    var v := if int(x) < self.types.types.Len() {
        self.types.Val(x)
    } else {
        match g.Op(x) {
            .BoxInt32 { LatKinds(LatInt32) }
            .BoxUint32 | .BoxFloat64 { LatKinds(LatInt32 | LatFloat64) }
            .BoxBit { LatKinds(LatBoolean) }
            .BoxIndex { LatKinds(LatTagKinds(Trunc[u8](g.NodeAt(x).imm))) }
            _ { LatKinds(LatAny) }
        }
    }
    if end == helios_ir.NoNode || v.kinds == 0 || int(end) >= self.pos.Len() || int(x) + 1 >= self.check_at.Len() {
        return v
    }
    for i in int(self.check_at[int(x)])..int(self.check_at[int(x) + 1]) {
        c := self.checks[i]
        if c != end && int(c) < self.pos.Len() && helios_ir.IsLiveNode(g, c) && !g.IsFloating(c) &&
            helios_ir.NodeDominates(g, &self.dom, self.pos, c, end) {
            v = LatMeetCheck(g, v, c)
        }
    }
    return v
}

// The join of phi `n`'s operands over its reachable predecessor edges, each refined on its edge.
LatPass.PhiVal(&self, g: &helios_ir.Graph, n: helios_ir.NodeId): LatVal {
    b := g.NodeAt(n).block
    preds := g.Preds(b)
    var v := LatNone()
    for k in 0..g.InputCount(n) {
        if k >= preds.Len() || !self.rpo.Reachable(preds[k]) {
            continue
        }
        v = LatJoin(v, self.CheckedVal(g, g.Input(n, k), g.Terminator(preds[k])))
    }
    return v
}

// The type node `n`'s value has now, from its representation, its op and its operands' current types.
LatPass.Transfer(&self, g: &helios_ir.Graph, n: helios_ir.NodeId): LatVal {
    nd := g.NodeAt(n)
    // A raw value's representation decides its kind; a value word's or a cage index's, its op.
    match nd.rep {
        .Int32 { return LatKinds(LatInt32) }
        .Uint32 { return LatKinds(LatNumber) }
        .Float64 { return LatKinds(LatFloat64) }
        .Bit { return LatKinds(LatBoolean) }
        .Tagged | .Index32 {}
        _ { return LatKinds(LatAny) }
    }
    return match nd.op {
        .ConstTagged { LatKinds(LatWordKinds(nd.imm)) }
        .BoxInt32 { LatKinds(LatInt32) }
        .BoxUint32 { LatKinds(LatNumber) }
        .BoxFloat64 { LatKinds(LatFloat64) }
        .BoxBit { LatKinds(LatBoolean) }
        .BoxIndex { LatMeetKinds(self.InputVal(g, n, 0), LatTagKinds(Trunc[u8](nd.imm))) }
        .UnboxIndex { LatKinds(LatReference) }
        .AllocObject { LatShapes([Trunc[u32](nd.imm)][..]) }
        .AllocArray | .AllocArguments { LatKinds(LatObject) }
        .TypeOf { LatKinds(LatString) }
        .Phi { self.PhiVal(g, n) }
        .Copy { self.InputVal(g, n, 0) }
        .Refine {
            if g.InputCount(n) == 2 { self.CheckedVal(g, g.Input(n, 0), n) } else { LatKinds(LatAny) }
        }
        .Select { LatJoin(self.InputVal(g, n, 1), self.InputVal(g, n, 2)) }
        _ { LatKinds(LatAny) }
    }
}

// The current type of operand `k` of `n` (nothing for an unset one).
LatPass.InputVal(&self, g: &helios_ir.Graph, n: helios_ir.NodeId, k: int): LatVal {
    if k >= g.InputCount(n) {
        return LatNone()
    }
    x := g.Input(n, k)
    if x == helios_ir.NoNode {
        return LatNone()
    }
    return self.types.Val(x)
}

// Re-evaluates `n`: a grown type is stored and `n`'s users are queued.
LatPass.Eval(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!void {
    // Joining with the old type keeps the sequence monotone, so the fixpoint is reached in height steps.
    v := LatJoin(self.types.Val(n), self.Transfer(g, n))
    if self.types.Same(n, v) {
        return
    }
    try self.types.Store(n, v)
    for i in 0..self.uses.Count(n) {
        u := self.uses.Users(n)[i]
        // A user that defines no value (a check, a store, a terminator, a frame state's carrier of that kind) has
        // no type to grow: the seed gave it its one.
        if g.RepOf(u) != helios_ir.Rep.None {
            try self.Push(u)
        }
    }
}

// Queues the nodes of the `cursor`-th seed slot: the phis and nodes of the block at that RPO index, then (past the
// blocks) one detached node per slot.
LatPass.SeedSlot(mut self, g: &helios_ir.Graph, slot: int): layout.CompileError!void {
    if slot < self.rpo.order.Len() {
        b := self.rpo.order[slot]
        var n := g.FirstPhi(b)
        for n != helios_ir.NoNode {
            try self.Push(n)
            n = g.Next(n)
        }
        n = g.First(b)
        for n != helios_ir.NoNode {
            try self.Push(n)
            n = g.Next(n)
        }
        return
    }
    n := Trunc[u32](slot - self.rpo.order.Len())
    if g.IsFloating(n) && helios_ir.IsLiveNode(g, n) {
        try self.Push(n)
    }
}

impl SteppedPass for LatPass {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        slots := self.rpo.order.Len() + g.NodeCount()
        for left > 0 {
            match self.phase {
                .Seed {
                    if self.cursor == slots {
                        self.phase = LatPhase.Solve
                        self.cursor = 0
                        continue
                    }
                    try self.SeedSlot(&*g, self.cursor)
                    self.cursor += 1
                }
                .Solve {
                    // The queue is first in, first out (`cursor` is its head), so a node is evaluated after the
                    // operands seeded before it; it holds at most O((nodes + operands) x height) entries in all.
                    if self.cursor == self.work.Len() {
                        self.work.Clear()
                        self.cursor = 0
                        self.phase = LatPhase.Done
                        return StepResult.Done
                    }
                    n := self.work[self.cursor]
                    self.cursor += 1
                    self.queued[int(n)] = false
                    try self.Eval(&*g, n)
                }
                .Done {
                    return StepResult.Done
                }
            }
            left -= 1
        }
        return StepResult.More
    }
}
