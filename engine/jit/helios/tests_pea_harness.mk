// Why: Escape-analysis correctness requires checking that transformed graphs preserve observable program outputs, exit recipes, and reachable heap cells up to a consistent allocation-identity bijection.
// What: `PeaTFake`, `PeaTField`, `PeaTElems`, `PeaTArgs`, `PeaTParse`, `PeaTPass`, `PeaTRunOf`, `PeaTRun`, `PeaTMap`, `PeaTSameRuns`, `PeaTSameFrames`, `PeaTDigest`, `PeaTSameHeaps`, `PeaTAgree`, and 1 self-check `test` block.
// How: Implements a mock `PeaLayout` (`PeaTFake`) and compares pre- and post-PEA IR interpreter runs by matching allocated object indices bijectively and verifying `RematObject` field digests.

import helios_ir
import layout
import oct_heap.word

// The fake layout: shape word at 0; shape 100 has fields at 16 and 24, shape 101 adds 32 (a transition from 100),
// shape 102 one field at 16; any other shape is unknown. Arrays: length at 48, elements store at 40. Every field is
// location class bit 0, the elements-store field bit 1.
struct PeaTFake {
    unused: u8
}

impl PeaLayout for PeaTFake {
    FieldCount(&self, s: u64): ?int {
        return match s {
            100 { some(2) }
            101 { some(3) }
            102 { some(1) }
            _ { none }
        }
    }
    FieldOffset(&self, s: u64, i: int): u64 {
        return 16 + 8 * u64(Trunc[u32](i))
    }
    FieldLocs(&self, s: u64, i: int): helios_ir.LocSet {
        return PeaTField
    }
    Transition(&self, from: u64, to: u64): bool {
        return from == 100 && to == 101
    }
    ShapeOffset(&self): u64 {
        return 0
    }
    LengthOffset(&self): u64 {
        return 48
    }
    ElementsOffset(&self): u64 {
        return 40
    }
    ElementsLocs(&self): helios_ir.LocSet {
        return helios_ir.LocSet(bits: 2)
    }
}

// The location set of every fake field (`{0x1}` in the text form).
const PeaTField: helios_ir.LocSet = helios_ir.LocSet(bits: 1)

// The fake layout's elements-store offset.
const PeaTElems: u64 = 40

// The boundary argument pairs every equality test runs (zero, one, the int32 limits, undefined, and an
// object of the caller's heap).
PeaTArgs(): [5][2]u64 {
    return [
        [PeaTW(0), PeaTW(1)],
        [PeaTW(-1), PeaTW(2147483647)],
        [PeaTW(-2147483648), word.Undefined],
        [PeaTObj(9), PeaTW(5)],
        [word.True, PeaTObj(10)],
    ]
}

// The value word of int32 `n`.
PeaTW(n: i32): u64 {
    return word.BoxInt32(n)
}

// An object reference word with cage index `idx`.
PeaTObj(idx: u32): u64 {
    return (u64(word.TagObject) << 48) | u64(idx)
}

// Parses `text`, a test's own graph; one that does not parse fails the test.
PeaTParse(a: &Arena, text: str): layout.CompileError!helios_ir.Graph from a {
    return ParseGraph(a, text) else { fail layout.CompileError.Internal() }
}

// Parses `text` and runs escape analysis over it with budget `budget`.
PeaTPass(a: &Arena, text: str, budget: int): layout.CompileError!helios_ir.Graph from a {
    var g := try PeaTParse(a, text)
    fake := PeaTFake(unused: 0)
    _ = try PeaRun(a, mut g, &fake, budget)
    return g
}

// The number of live nodes of op `op` on reachable block lists or detached.
PeaTCount(g: &helios_ir.Graph, op: helios_ir.Op): int {
    var n := 0
    for i in 0..g.NodeCount() {
        x := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, x) && g.Op(x) == op {
            n += 1
        }
    }
    return n
}

// One run: its outcome and the model it left.
struct PeaTRunOf {
    o: Outcome
    m: Model
}

// Runs `g` on arguments `x`, `y` with a model of seed 7.
PeaTRun(a: &Arena, g: &helios_ir.Graph, x: u64, y: u64): layout.CompileError!PeaTRunOf from a {
    var m := try Model.New(a, 7, 10000)
    ins := [word.Undefined, word.Undefined, 2, word.Undefined, x, y]
    o := try Run(a, g, ins[..], mut m)
    return PeaTRunOf(o: o, m: m)
}

// A bijection between the allocated objects (and arrays' elements stores) of two runs.
view struct PeaTMap {
    left: List[u64]
    right: List[u64]
    grew: bool
}

// True when `v` refers to an object the run allocated: its cage index is one `Model.Alloc` gives, raw or boxed.
PeaTIsAlloc(v: u64): bool {
    lo := v & 0xFFFF_FFFF
    hi := v >> 32
    return (hi == 0 || hi == (u64(word.TagObject) << 16)) && lo >= 0x4000_0000 && lo < 0x4000_1000
}

// True when index `x` of the left run and `y` of the right run are the same object under `mp` (adding the pair
// when neither is mapped yet).
PeaTMap.Pair(mut self, x: u64, y: u64): layout.CompileError!bool {
    for i in 0..self.left.Len() {
        if self.left[i] == x || self.right[i] == y {
            return self.left[i] == x && self.right[i] == y
        }
    }
    self.left.Push(x) else { fail layout.CompileError.Internal() }
    self.right.Push(y) else { fail layout.CompileError.Internal() }
    self.grew = true
    return true
}

// The right index mapped to left index `x`, or none.
PeaTMap.Of(&self, x: u64): ?u64 {
    for i in 0..self.left.Len() {
        if self.left[i] == x {
            return some(self.right[i])
        }
    }
    return none
}

// True when value `x` of the left run and `y` of the right run agree: equal, or references to mapped objects.
PeaTMap.Same(mut self, x: u64, y: u64): layout.CompileError!bool {
    if PeaTIsAlloc(x) || PeaTIsAlloc(y) {
        if !PeaTIsAlloc(x) || !PeaTIsAlloc(y) || (x >> 32) != (y >> 32) {
            return false
        }
        return try self.Pair(x & 0xFFFF_FFFF, y & 0xFFFF_FFFF)
    }
    return x == y
}

// True when the two runs agree on what the program sees: the outcome (exit frames with recipes of `g2` read against
// `r1`'s heap) and every reachable heap cell, under one bijection of their objects.
PeaTSameRuns(a: &Arena, g2: &helios_ir.Graph, r1: &PeaTRunOf, r2: &PeaTRunOf, ins: []u64): layout.CompileError!bool {
    var mp := PeaTMap(left: List[u64].New(a), right: List[u64].New(a), grew: false)
    o1 := &r1.o
    o2 := &r2.o
    if o1.kind != o2.kind {
        return false
    }
    match o1.kind {
        .Returned | .Sentinel {
            if !try mp.Same(o1.value, o2.value) {
                return false
            }
        }
        .Exited {
            if o1.check != o2.check || !try PeaTSameFrames(mut mp, g2, o2.node, &r1.m, o1, o2, ins) {
                return false
            }
        }
        _ {}
    }
    return try PeaTSameHeaps(mut mp, &r1.m, &r2.m)
}

// True when exit frames agree: a value of the right run that a `RematObject` recipe gives agrees with the left
// run's object whose fields agree with the recipe's.
PeaTSameFrames(mp: mut PeaTMap, g2: &helios_ir.Graph, node: helios_ir.NodeId, m1: &Model, o1: &Outcome, o2: &Outcome, ins: []u64): layout.CompileError!bool {
    if o1.frames.Len() != o2.frames.Len() {
        return false
    }
    var fs := g2.NodeAt(node).frame_state
    for f in 0..o1.frames.Len() {
        x := &o1.frames[f]
        y := &o2.frames[f]
        if x.code != y.code || x.offset != y.offset || x.pending != y.pending || x.values.Len() != y.values.Len() {
            return false
        }
        for k in 0..x.values.Len() {
            d := g2.FrameStateValue(fs, k)
            if d != helios_ir.NoNode && (g2.Op(d) == helios_ir.Op.RematObject || g2.Op(d) == helios_ir.Op.RematArguments) {
                if !PeaTIsAlloc(x.values[k]) || try PeaTDigest(mp, g2, d, m1, x.values[k] & 0xFFFF_FFFF, ins) != y.values[k] {
                    return false
                }
                continue
            }
            if !try mp.Same(x.values[k], y.values[k]) {
                return false
            }
        }
        fs = g2.FrameStateAt(fs).parent
    }
    return true
}

// The interpreter's value of recipe `d` (interp_run.mk's digest) when it stands for the left run's object `obj`:
// its fields read from `m1` (an arguments recipe's operands are parameters or constants), each a nested recipe's
// value, the mapped object, or the value itself.
PeaTDigest(mp: mut PeaTMap, g2: &helios_ir.Graph, d: helios_ir.NodeId, m1: &Model, obj: u64, ins: []u64): layout.CompileError!u64 {
    nd := g2.NodeAt(d)
    var h := InterpMix(nd.imm ^ u64(u16(nd.op)))
    for k in 0..g2.InputCount(d) {
        o := g2.Input(d, k)
        var v: u64 = 0
        if nd.op == helios_ir.Op.RematArguments {
            v = if g2.Op(o) == helios_ir.Op.Param { ins[int(Trunc[u32](g2.NodeAt(o).imm))] } else { g2.NodeAt(o).imm }
        } else {
            f := m1.Read(ModelClass.Field, obj, 16 + 8 * u64(Trunc[u32](k)), PeaTField)
            if g2.Op(o) == helios_ir.Op.RematObject {
                v = try PeaTDigest(mp, g2, o, m1, f & 0xFFFF_FFFF, ins)
            } else if PeaTIsAlloc(f) {
                right := mp.Of(f & 0xFFFF_FFFF) else { return 0 }
                v = (f & ~u64(0xFFFF_FFFF)) | right
            } else {
                v = f
            }
        }
        h = InterpMix(h ^ v)
    }
    return h
}

// True when every heap cell the program can reach agrees: a cell of an object both runs have (mapped, or not
// allocated by either) holds agreeing values in both; a cell of a left object never mapped is a virtual object's;
// every right cell is matched. Mapping an array pair maps their elements stores too. Iterates while the map grows.
PeaTSameHeaps(mp: mut PeaTMap, m1: &Model, m2: &Model): layout.CompileError!bool {
    var rounds := 0
    mp.grew = true
    for mp.grew {
        mp.grew = false
        rounds += 1
        if rounds > 64 {
            return false
        }
        // A mapped pair of objects maps their elements stores (an array's; for other objects the pair is unused).
        n := mp.left.Len()
        for i in 0..n {
            x := mp.left[i]
            y := mp.right[i]
            if PeaTIsAlloc(x) {
                _ = try mp.Pair(m1.Read(ModelClass.Field, x, PeaTElems, helios_ir.LocSet.Empty()) & 0xFFFF_FFFF, m2.Read(ModelClass.Field, y, PeaTElems, helios_ir.LocSet.Empty()) & 0xFFFF_FFFF)
            }
        }
        var matched := 0
        for c in &m1.cells {
            var key := c.a
            if PeaTIsAlloc(c.a) || PeaTIsElements(m1, c.a) {
                key = mp.Of(c.a) else { continue }
            }
            other := m2.Find(c.class, key, c.b)
            if other < 0 {
                return false
            }
            matched += 1
            if !try mp.Same(m1.Read(c.class, c.a, c.b, helios_ir.LocSet.Empty()), m2.Read(c.class, key, c.b, helios_ir.LocSet.Empty())) {
                return false
            }
        }
        if !mp.grew && matched != PeaTVisibleCells(&*mp, m2) {
            return false
        }
    }
    return true
}

// The cells of `m2` the program can see: those of objects it did not allocate, and of allocated objects (or their
// elements stores) the map relates to the left run's. An allocated object no outcome and no visible cell reaches
// (one only a call saw: the model's calls read nothing) is invisible in both runs.
PeaTVisibleCells(mp: &PeaTMap, m2: &Model): int {
    var n := 0
    for c in &m2.cells {
        if !(PeaTIsAlloc(c.a) || PeaTIsElements(m2, c.a)) || mp.Mapped(c.a) {
            n += 1
        }
    }
    return n
}

// True when right index `y` is mapped.
PeaTMap.Mapped(&self, y: u64): bool {
    for r in &self.right {
        if *r == y {
            return true
        }
    }
    return false
}

// True when `e` is the elements store of an object run `m` allocated (an unconstrained value of its never-written
// elements field).
PeaTIsElements(m: &Model, e: u64): bool {
    for k in 1..int(m.allocs) + 1 {
        if (m.Read(ModelClass.Field, 0x4000_0000 | u64(Trunc[u32](k)), PeaTElems, helios_ir.LocSet.Empty()) & 0xFFFF_FFFF) == e {
            return true
        }
    }
    return false
}

// True when `g1` (the graph in) and `g2` (the graph out) agree on every boundary pair, neither malformed.
PeaTAgree(a: &Arena, g1: &helios_ir.Graph, g2: &helios_ir.Graph): layout.CompileError!bool {
    for pair in PeaTArgs() {
        r1 := try PeaTRun(a, g1, pair[0], pair[1])
        r2 := try PeaTRun(a, g2, pair[0], pair[1])
        if r1.o.kind == OutcomeKind.Malformed || r2.o.kind == OutcomeKind.Malformed {
            return false
        }
        ins := [word.Undefined, word.Undefined, 2, word.Undefined, pair[0], pair[1]]
        if !try PeaTSameRuns(a, g2, &r1, &r2, ins[..]) {
            return false
        }
    }
    return true
}
// One object stored into two fields of an argument's object, and two objects stored one each: the comparison must
// tell them apart (a pass that split an object's identity would pass a weaker one).
const PeaTOneObject: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v1, v4 #0x10 {0x1}
      v5 = StoreField:- v1, v4 #0x18 {0x1}
      Return v0
    floating:
      v4 = BoxIndex:T v2 #0x6
    """

const PeaTTwoObjects: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = AllocObject:X #0x66
      v6 = AllocObject:X #0x66
      v3 = StoreField:- v1, v4 #0x10 {0x1}
      v5 = StoreField:- v1, v7 #0x18 {0x1}
      Return v0
    floating:
      v4 = BoxIndex:T v2 #0x6
      v7 = BoxIndex:T v6 #0x6
    """

test "L7-07 escape analysis harness: the run comparison holds object identity and field values" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    one := try PeaTParse(a, PeaTOneObject)
    two := try PeaTParse(a, PeaTTwoObjects)
    ins := [word.Undefined, word.Undefined, 2, word.Undefined, PeaTObj(9), PeaTW(0)]
    r1 := try PeaTRun(a, &one, PeaTObj(9), PeaTW(0))
    r2 := try PeaTRun(a, &two, PeaTObj(9), PeaTW(0))
    r3 := try PeaTRun(a, &one, PeaTObj(9), PeaTW(0))
    Assert(try PeaTSameRuns(a, &one, &r1, &r3, ins[..]))
    Assert(!try PeaTSameRuns(a, &two, &r1, &r2, ins[..]) && !try PeaTSameRuns(a, &one, &r2, &r1, ins[..]))
    // A different returned value is told apart too.
    g := try PeaTParse(a, PeaTNoEscape)
    x := try PeaTRun(a, &g, PeaTW(1), PeaTW(2))
    y := try PeaTRun(a, &g, PeaTW(1), PeaTW(3))
    Assert(!try PeaTSameRuns(a, &g, &x, &y, ins[..]))
}
