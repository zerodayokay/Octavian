// Why: property addition, step-back deletion, dictionary version stability, integrity transitions, dictionary triggers, and stress mode must obey object invariants.
// What: tests for AddProperty, DeleteProperty step-back/dictionary fallback, DictionaryVersion stability, seal/freeze transitions, S18 triggers, stress-dictionary birth, and deterministic key enumeration.
// How: exercises fast and dictionary objects across two clusters with distinct hash secrets to verify hash-independent key enumeration order.

import cell
import elements
import oct_base.hash
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import shape
import string
import tuning

const SecretA: hash.Secret = hash.Secret(k0: 0x0123_4567_89AB_CDEF, k1: 0xFEDC_BA98_7654_3210)
const SecretB: hash.Secret = hash.Secret(k0: 0x0F1E_2D3C_4B5A_6978, k1: 0x8796_A5B4_C3D2_E1F0)

/// Keys stand in for atoms (below SymbolBase, String-tagged) and symbols (Symbol-tagged); their cached hash is the
/// keyed mix of the index under the cluster's secret, as an atom's would be under HS1.
const SymbolBase: u32 = 0x8000

/// The tests' KeySource: a cluster's secret.
struct TestKeys {
    secret: hash.Secret
}

/// Key `key` with its word and hash (the stand-in reads no cell).
TestKeys.Of(&self, key: u32): PropKey {
    return PropKey(word: TestWord(key), hash: hash.MixU32(key, self.secret), private_cell: false)
}

/// The word of stand-in key `key`: a symbol at or past SymbolBase, else an atom.
TestWord(key: u32): word.Value {
    if key >= SymbolBase {
        return word.EncodeSymbolUnchecked(key)
    }
    return word.EncodeStringUnchecked(key)
}

impl KeySource for TestKeys {
    Key(&self, cl: string.Cells, key: u32): PropKey {
        _ = cl
        return self.Of(key)
    }

    Word(&self, cl: string.Cells, key: u32): word.Value {
        _ = cl
        return TestWord(key)
    }
}

/// Counts the failed checks of a test body: a body is a helper, not a test block, so it holds no panic site (CS12);
/// its test block asserts that none failed. `first` numbers the first failed check, for a debugger.
struct Checks {
    failed: u32
    first: u32
    seen: u32
}

/// Records one check.
Checks.That(mut self, ok: bool) {
    self.seen = self.seen +% 1
    if !ok {
        if self.failed == 0 {
            self.first = self.seen
        }
        self.failed = self.failed +% 1
    }
}

const NoChecks: Checks = Checks(failed: 0, first: 0, seen: 0)

/// The heap pieces a body works over.
struct Env {
    keys: TestKeys
    root: u32
}

/// Runs `body` over a fresh agent heap and shape space of one cluster with secret `secret`.
WithObjects(sys: &System, secret: hash.Secret, body: fn(h: mut elements.ObjectHeap, ck: mut Checks, ss: &shape.ShapeSpace, env: &Env, sys: &System): void, ck: mut Checks) {
    var a := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0) else {
        ck.That(false)
        return
    }
    defer c.Release(mut tbl)
    var ts := trusted.TrustedSpace.New(&a, mut tbl, 1, 67_108_864) else {
        ck.That(false)
        return
    }
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := shape.ShapeSpace.New(&pool, &ss_store, 4096, 16, cx.NoChecksHooks) else {
        ck.That(false)
        return
    }
    defer {
        _ = ss.Release()
    }
    var bt := trusted.BlockTable.NewDefault() else {
        ck.That(false)
        return
    }
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 7)
    defer old.Close()
    var large := halo.LargeAllocator.New(&a, 1, 3)
    defer large.Close()
    // The agent's nursery, unattached: these heaps' objects are old (ObjectHeap.Alloc).
    var nursery := halo.Nursery.New(&a, 1)
    defer nursery.Forget()
    var agent_cx := cx.NewCx()
    var bctx := barrier.BarrierContext.NewWithCaps(&a, &pool, 4, 1024, 1024, mut agent_cx) else {
        ck.That(false)
        return
    }
    defer bctx.Release()
    root := ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(shape.InstanceOrdinary, 1, 2, 0, 0, 0)) else {
        ck.That(false)
        return
    }
    env := Env(keys: TestKeys(secret: secret), root: root)
    var h := elements.ObjectHeap.New(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut nursery, mut large, mut bctx, mut agent_cx, secret)
    body(mut h, ck, &ss, &env, sys)
}

/// Allocates an empty ordinary object of the root shape: two inline slots, `undefined` (AL7).
NewObj(h: mut elements.ObjectHeap, ck: mut Checks, env: &Env): u32 {
    size := cell.ObjectCellSize(0, 2)
    obj := h.Alloc(size, env.root, 0) else {
        ck.That(false)
        return 0
    }
    ck.That(h.InitValue(obj, size, 16, word.Undefined) && h.InitValue(obj, size, 24, word.Undefined))
    return obj
}

/// Key `k` as the tests' KeySource gives it.
Key(env: &Env, k: u32): PropKey {
    return env.keys.Of(k)
}

/// Adds data property `k` = Int32 `v` with default attributes.
Add(h: mut elements.ObjectHeap, ck: mut Checks, ss: &shape.ShapeSpace, env: &Env, obj: u32, k: u32, v: i32) {
    AddGrowing[TestKeys](h, ss, none, &env.keys, obj, Key(env, k), word.BoxInt32(v), shape.AttrDefaultData) else {
        ck.That(false)
    }
}

/// Returns property `k`'s value, or the hole word when absent.
Val(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, env: &Env, obj: u32, k: u32): word.Value {
    p := GetOwnProperty[TestKeys](h, ss, &env.keys, obj, Key(env, k)) else {
        return word.Hole
    }
    return p.value
}

IsDict(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, obj: u32): bool {
    return (ss.GetShape(h.ShapeId(obj)).flags & shape.ShapeFlagDictionary) != 0
}

Del(h: mut elements.ObjectHeap, ss: &shape.ShapeSpace, env: &Env, obj: u32, k: u32): bool {
    return DeleteProperty[TestKeys](h, ss, none, &env.keys, obj, Key(env, k)) else { false }
}

/// S6: deleting the last-added property steps back along its add; deleting another, or the last after an integrity
/// edge, goes to dictionary mode (S18), keeping every other property and its order.
S6Body(h: mut elements.ObjectHeap, ck: mut Checks, ss: &shape.ShapeSpace, env: &Env, sys: &System) {
    _ = sys
    o := NewObj(h, ck, env)
    Add(h, ck, ss, env, o, 10, 1)
    after_a := h.ShapeId(o)
    Add(h, ck, ss, env, o, 11, 2)
    Add(h, ck, ss, env, o, 12, 3)
    ck.That(Val(&*h, ss, env, o, 12) == word.BoxInt32(3))
    // 12 is in the overflow store (two inline slots): stepping back clears it.
    ck.That(Del(h, ss, env, o, 12) && !IsDict(&*h, ss, o) && Val(&*h, ss, env, o, 12) == word.Hole)
    ck.That(Del(h, ss, env, o, 11) && h.ShapeId(o) == after_a)
    // Re-adding takes the interned shape again (S2).
    Add(h, ck, ss, env, o, 11, 2)
    o2 := NewObj(h, ck, env)
    Add(h, ck, ss, env, o2, 10, 1)
    Add(h, ck, ss, env, o2, 11, 2)
    ck.That(h.ShapeId(o) == h.ShapeId(o2))
    // Deleting a property other than the last: dictionary mode.
    ck.That(Del(h, ss, env, o2, 10) && IsDict(&*h, ss, o2))
    ck.That(Val(&*h, ss, env, o2, 10) == word.Hole && Val(&*h, ss, env, o2, 11) == word.BoxInt32(2))
    // The last property after an integrity edge does not step back past it (its parent is extensible).
    o3 := NewObj(h, ck, env)
    Add(h, ck, ss, env, o3, 20, 5)
    SetIntegrity(h, ss, none, o3, shape.EdgePreventExtensions) else {
        ck.That(false)
    }
    ck.That(Del(h, ss, env, o3, 20) && IsDict(&*h, ss, o3))
    ck.That((ss.GetShape(h.ShapeId(o3)).flags & shape.ShapeFlagExtensible) == 0)
    // A non-configurable property is not deleted.
    o4 := NewObj(h, ck, env)
    AddGrowing[TestKeys](h, ss, none, &env.keys, o4, Key(env, 30), word.True, shape.AttrWritable) else {
        ck.That(false)
    }
    ck.That(!Del(h, ss, env, o4, 30) && Val(&*h, ss, env, o4, 30) == word.True)
}

test "L1-16 S6 delete steps back along the last add, else dictionary mode" (sys: &System) {
    var ck := NoChecks
    WithObjects(sys, SecretA, S6Body, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// S7: a dictionary object's version changes on every add, delete and attribute change, and not on a value store;
/// S18: two dictionary objects with one prototype share the dictionary shape, so versions are per object.
S7Body(h: mut elements.ObjectHeap, ck: mut Checks, ss: &shape.ShapeSpace, env: &Env, sys: &System) {
    _ = sys
    o := NewObj(h, ck, env)
    Add(h, ck, ss, env, o, 1, 1)
    Add(h, ck, ss, env, o, 2, 2)
    ck.That(DictionaryVersion(&*h, ss, o).IsNone())
    ck.That(Del(h, ss, env, o, 1))
    v0 := DictionaryVersion(&*h, ss, o) else {
        ck.That(false)
        return
    }
    Add(h, ck, ss, env, o, 3, 3)
    v1 := DictionaryVersion(&*h, ss, o) else { 0 }
    ck.That(v1 != v0)
    ck.That(SetOwnValue[TestKeys](h, ss, &env.keys, o, Key(env, 3), word.BoxInt32(30)) else { false })
    ck.That((DictionaryVersion(&*h, ss, o) else { 0 }) == v1 && Val(&*h, ss, env, o, 3) == word.BoxInt32(30))
    ck.That(DefineAttributes[TestKeys](h, ss, none, &env.keys, o, Key(env, 2), word.BoxInt32(20), shape.AttrEnumerable) else { false })
    v2 := DictionaryVersion(&*h, ss, o) else { 0 }
    ck.That(v2 != v1)
    p := GetOwnProperty[TestKeys](&*h, ss, &env.keys, o, Key(env, 2)) else {
        ck.That(false)
        return
    }
    ck.That(p.attrs == shape.AttrEnumerable && p.value == word.BoxInt32(20))
    // Redefining an absent key changes nothing (one probe, no insert).
    ck.That(!(DefineAttributes[TestKeys](h, ss, none, &env.keys, o, Key(env, 77), word.True, shape.AttrEnumerable) else { true }))
    ck.That((DictionaryVersion(&*h, ss, o) else { 0 }) == v2 && Val(&*h, ss, env, o, 77) == word.Hole)
    ck.That(Del(h, ss, env, o, 3) && (DictionaryVersion(&*h, ss, o) else { v2 }) != v2)
    // A second dictionary object of the same prototype shares the dictionary shape.
    o2 := NewObj(h, ck, env)
    Add(h, ck, ss, env, o2, 7, 7)
    Add(h, ck, ss, env, o2, 8, 8)
    ck.That(Del(h, ss, env, o2, 7))
    ck.That(IsDict(&*h, ss, o2) && h.ShapeId(o2) == h.ShapeId(o))
}

test "L1-16 S7 dictionary versions change with the layout only" (sys: &System) {
    var ck := NoChecks
    WithObjects(sys, SecretA, S7Body, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// S10: preventExtensions, seal and freeze are transitions whose flags apply to every descriptor read; in dictionary
/// mode they are dictionary shapes with the flags.
S10Body(h: mut elements.ObjectHeap, ck: mut Checks, ss: &shape.ShapeSpace, env: &Env, sys: &System) {
    _ = sys
    o := NewObj(h, ck, env)
    Add(h, ck, ss, env, o, 1, 1)
    before := h.ShapeId(o)
    SetIntegrity(h, ss, none, o, shape.EdgeSeal) else {
        ck.That(false)
    }
    sealed := ss.GetShape(h.ShapeId(o))
    ck.That(h.ShapeId(o) != before && sealed.parent == before && (sealed.flags & shape.ShapeFlagSealed) != 0)
    p := GetOwnProperty[TestKeys](&*h, ss, &env.keys, o, Key(env, 1)) else {
        ck.That(false)
        return
    }
    ck.That(p.attrs == (shape.AttrWritable | shape.AttrEnumerable))
    SetIntegrity(h, ss, none, o, shape.EdgeFreeze) else {
        ck.That(false)
    }
    f := GetOwnProperty[TestKeys](&*h, ss, &env.keys, o, Key(env, 1)) else {
        ck.That(false)
        return
    }
    ck.That(f.attrs == shape.AttrEnumerable)
    // An edge whose flags already hold makes no shape.
    frozen_id := h.ShapeId(o)
    SetIntegrity(h, ss, none, o, shape.EdgeSeal) else {
        ck.That(false)
    }
    ck.That(h.ShapeId(o) == frozen_id)
    // The same edges on another object reach the same shapes (S2).
    o2 := NewObj(h, ck, env)
    Add(h, ck, ss, env, o2, 1, 9)
    SetIntegrity(h, ss, none, o2, shape.EdgeSeal) else {
        ck.That(false)
    }
    SetIntegrity(h, ss, none, o2, shape.EdgeFreeze) else {
        ck.That(false)
    }
    ck.That(h.ShapeId(o2) == h.ShapeId(o))

    // Dictionary mode: freezing gives the frozen dictionary shape, and every entry reads frozen.
    d := NewObj(h, ck, env)
    Add(h, ck, ss, env, d, 1, 1)
    Add(h, ck, ss, env, d, 2, 2)
    ck.That(Del(h, ss, env, d, 1))
    plain_dict := h.ShapeId(d)
    SetIntegrity(h, ss, none, d, shape.EdgeFreeze) else {
        ck.That(false)
    }
    fd := ss.GetShape(h.ShapeId(d))
    ck.That(h.ShapeId(d) != plain_dict && (fd.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagFrozen)) == (shape.ShapeFlagDictionary | shape.ShapeFlagFrozen))
    ck.That((fd.flags & shape.ShapeFlagExtensible) == 0)
    g := GetOwnProperty[TestKeys](&*h, ss, &env.keys, d, Key(env, 2)) else {
        ck.That(false)
        return
    }
    ck.That(g.attrs == shape.AttrEnumerable)
    // Its entries, configurable as stored, are not deleted (OrdinaryDelete step 4 under the shape's flags).
    ck.That(!Del(h, ss, env, d, 2) && Val(&*h, ss, env, d, 2) == word.BoxInt32(2))
    // A sealed fast object's property is not deleted either, nor does the refusal leave fast mode.
    s := NewObj(h, ck, env)
    Add(h, ck, ss, env, s, 1, 1)
    SetIntegrity(h, ss, none, s, shape.EdgeSeal) else {
        ck.That(false)
    }
    ck.That(!Del(h, ss, env, s, 1) && !IsDict(&*h, ss, s) && Val(&*h, ss, env, s, 1) == word.BoxInt32(1))
}

test "L1-16 S10 integrity levels are shape transitions, in fast and dictionary mode" (sys: &System) {
    var ck := NoChecks
    WithObjects(sys, SecretA, S10Body, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// S18's triggers: a delete other than the last (S6, above), a chain past 128 properties, an attribute change of a
/// property other than the last; the 65th child and a prototype's 32nd layout change are decided by AddTrigger and
/// PrototypeTrigger from counts the caller passes. Moving keeps the properties and their creation order.
S18Body(h: mut elements.ObjectHeap, ck: mut Checks, ss: &shape.ShapeSpace, env: &Env, sys: &System) {
    var arena := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer arena.Free()
    // A chain past 128 properties.
    o := NewObj(h, ck, env)
    var k: u32 = 0
    for k < 128 {
        Add(h, ck, ss, env, o, 100 +% k, Trunc[i32](k))
        k = k +% 1
    }
    ck.That(!IsDict(&*h, ss, o))
    Add(h, ck, ss, env, o, 100 +% 128, 128)
    ck.That(IsDict(&*h, ss, o) && Val(&*h, ss, env, o, 100) == word.BoxInt32(0) && Val(&*h, ss, env, o, 228) == word.BoxInt32(128))
    var keys := List[word.Value].New(&arena)
    OwnPropertyKeys[TestKeys](&*h, ss, &env.keys, o, mut keys) else {
        ck.That(false)
    }
    ck.That(keys.Len() == 129 && keys.Items()[0] == Key(env, 100).word && keys.Items()[128] == Key(env, 228).word)

    // An attribute change of a property other than the last; the last changes by a transition.
    a := NewObj(h, ck, env)
    Add(h, ck, ss, env, a, 1, 1)
    Add(h, ck, ss, env, a, 2, 2)
    // Unchanged attributes store the value and keep the shape.
    plain := h.ShapeId(a)
    ck.That(DefineAttributes[TestKeys](h, ss, none, &env.keys, a, Key(env, 2), word.BoxInt32(22), shape.AttrDefaultData) else { false })
    ck.That(h.ShapeId(a) == plain && Val(&*h, ss, env, a, 2) == word.BoxInt32(22))
    ck.That(DefineAttributes[TestKeys](h, ss, none, &env.keys, a, Key(env, 2), word.BoxInt32(2), shape.AttrEnumerable) else { false })
    ck.That(!IsDict(&*h, ss, a) && ss.GetShape(h.ShapeId(a)).transition_kind == shape.EdgeChangeAttrs)
    ck.That(DefineAttributes[TestKeys](h, ss, none, &env.keys, a, Key(env, 1), word.BoxInt32(1), shape.AttrEnumerable) else { false })
    ck.That(IsDict(&*h, ss, a))
    p1 := GetOwnProperty[TestKeys](&*h, ss, &env.keys, a, Key(env, 1)) else {
        ck.That(false)
        return
    }
    p2 := GetOwnProperty[TestKeys](&*h, ss, &env.keys, a, Key(env, 2)) else {
        ck.That(false)
        return
    }
    ck.That(p1.attrs == shape.AttrEnumerable && p2.attrs == shape.AttrEnumerable && p2.value == word.BoxInt32(2))

    // The decisions for the counts no record holds yet.
    rec := ss.GetShape(env.root)
    ck.That(shape.AddTrigger(&rec, 63, 0) == shape.DictionaryTrigger.None)
    ck.That(shape.AddTrigger(&rec, 64, 0) == shape.DictionaryTrigger.TooManyChildren)
    var proto := rec
    proto.flags = proto.flags | shape.ShapeFlagIsPrototype
    ck.That(shape.PrototypeTrigger(&proto, tuning.DictPrototypeLayoutChanges - 2) == shape.DictionaryTrigger.None)
    ck.That(shape.PrototypeTrigger(&proto, tuning.DictPrototypeLayoutChanges - 1) == shape.DictionaryTrigger.PrototypeChurn)
    ck.That(shape.PrototypeTrigger(&rec, tuning.DictPrototypeLayoutChanges - 1) == shape.DictionaryTrigger.None)

    // Objects of one prototype share their dictionary shape (the prototype's unique one is shape's test).
    pa := ss.DictionaryShape(none, h.ShapeId(NewObj(h, ck, env))) else { 0 }
    pb := ss.DictionaryShape(none, env.root) else { 1 }
    ck.That(pa == pb)
}

test "L1-16 S18 each trigger moves the properties into the dictionary in creation order" (sys: &System) {
    var ck := NoChecks
    WithObjects(sys, SecretA, S18Body, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// S16: under the stress word every transition is a fresh shape, flagged unstable; without it, transitions intern.
/// Every fourth object counted goes to dictionary mode at once.
S16Body(h: mut elements.ObjectHeap, ck: mut Checks, ss: &shape.ShapeSpace, env: &Env, sys: &System) {
    _ = sys
    a := NewObj(h, ck, env)
    b := NewObj(h, ck, env)
    Add(h, ck, ss, env, a, 1, 1)
    Add(h, ck, ss, env, b, 1, 1)
    ck.That(h.ShapeId(a) == h.ShapeId(b))
    h.CxMut().stress = shape.StressShapes
    c := NewObj(h, ck, env)
    d := NewObj(h, ck, env)
    Add(h, ck, ss, env, c, 1, 1)
    Add(h, ck, ss, env, d, 1, 1)
    sc := ss.GetShape(h.ShapeId(c))
    ck.That(h.ShapeId(c) != h.ShapeId(d) && h.ShapeId(c) != h.ShapeId(a) && (sc.flags & shape.ShapeFlagUnstable) != 0)
    ck.That(sc.parent == env.root && Val(&*h, ss, env, c, 1) == word.BoxInt32(1))
    var counter: u32 = 0
    var made: u32 = 0
    var i: u32 = 0
    for i < 8 {
        o := NewObj(h, ck, env)
        Add(h, ck, ss, env, o, 5, 5)
        if StressDictionaryAtBirth[TestKeys](h, ss, none, &env.keys, o, mut counter) else { false } {
            ck.That(IsDict(&*h, ss, o) && Val(&*h, ss, env, o, 5) == word.BoxInt32(5))
            made = made +% 1
        }
        i = i +% 1
    }
    ck.That(made == 2)
    // S16 skips interning. Repeated additions of even one key must still
    // reach the dictionary threshold, then stop consuming fresh ids.
    var last := c
    for _ in 0..tuning.DictMaxChildren {
        last = NewObj(h, ck, env)
        Add(h, ck, ss, env, last, 1, 17)
    }
    ck.That(IsDict(&*h, ss, last) && Val(&*h, ss, env, last, 1) == word.BoxInt32(17))
    before := ss.Table().FreshChildCount(env.root)
    for _ in 0..tuning.DictMaxChildren {
        extra := NewObj(h, ck, env)
        Add(h, ck, ss, env, extra, 1, 3)
        ck.That(IsDict(&*h, ss, extra) && h.ShapeId(last) == h.ShapeId(extra))
    }
    ck.That(before > 0 && ss.Table().FreshChildCount(env.root) == before)
    h.CxMut().stress = 0
    e := NewObj(h, ck, env)
    Add(h, ck, ss, env, e, 1, 1)
    ck.That(h.ShapeId(e) == h.ShapeId(a))
}

test "L1-16 S16 branch taken under the Cx stress word" (sys: &System) {
    var ck := NoChecks
    WithObjects(sys, SecretA, S16Body, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// The keys every HS4 run inserts, in this order; their hashes differ under the two secrets.
const Hs4Keys: [8]u32 = [41, 7, 0x8003, 19, 3, 0x8001, 88, 2]

/// HS4: a dictionary object's keys enumerate in insertion order (strings, then symbols), never hash order.
Hs4Body(h: mut elements.ObjectHeap, ck: mut Checks, ss: &shape.ShapeSpace, env: &Env, sys: &System) {
    var arena := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer arena.Free()
    o := NewObj(h, ck, env)
    Add(h, ck, ss, env, o, 998, 0)
    Add(h, ck, ss, env, o, 999, 0)
    ck.That(Del(h, ss, env, o, 998) && IsDict(&*h, ss, o))
    for k in Hs4Keys {
        Add(h, ck, ss, env, o, k, 1)
    }
    var keys := List[word.Value].New(&arena)
    OwnPropertyKeys[TestKeys](&*h, ss, &env.keys, o, mut keys) else {
        ck.That(false)
    }
    want: [9]u32 = [999, 41, 7, 19, 3, 88, 2, 0x8003, 0x8001]
    ck.That(keys.Len() == 9)
    for i in 0..9 {
        ck.That(keys.Items()[i] == Key(env, want[i]).word)
    }
}

test "L1-16 HS4 two clusters with different secrets enumerate a dictionary object's keys in one order" (sys: &System) {
    var ck := NoChecks
    Assert(hash.MixU32(41, SecretA) != hash.MixU32(41, SecretB))
    WithObjects(sys, SecretA, Hs4Body, mut ck)
    WithObjects(sys, SecretB, Hs4Body, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// AddProperty's three steps for a test (whose values no collection moves): the attempt, then the
/// overflow store it asks for made and installed, then the attempt again, which must need nothing.
AddGrowing[K: KeySource](
    h: mut elements.ObjectHeap,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    keys: &K,
    obj: u32,
    key: PropKey,
    value: word.Value,
    attrs: u8,
): vm.Error!void {
    cap := try AddProperty[K](h, ss, agent, keys, obj, key, value, attrs)
    if cap == 0 {
        return
    }
    ov := try AllocOverflow(h, cap)
    try InstallOverflow(h, obj, ov, cap)
    if (try AddProperty[K](h, ss, agent, keys, obj, key, value, attrs)) != 0 {
        fail vm.RangeError
    }
}

OverflowBody(h: mut elements.ObjectHeap, ck: mut Checks, ss: &shape.ShapeSpace, env: &Env, sys: &System) {
    _ = ss
    _ = sys
    obj := NewObj(h, ck, env)
    old_value := word.EncodeObjectUnchecked(NewObj(h, ck, env))
    start := AllocOverflow(h, 4) else {
        ck.That(false)
        return
    }
    last := AllocOverflow(h, 16) else {
        ck.That(false)
        return
    }
    InstallOverflow(h, obj, start, 4) else {
        ck.That(false)
        return
    }
    start_size := cell.OverflowCellSize(4)
    ck.That(h.StoreRaw32(start, start_size, cell.OffOverflowHash, 73))
    ck.That(h.StoreValue(start, start_size, cell.OverflowSlotOffset(0), old_value))
    ck.That(h.StoreValue(start, start_size, cell.OverflowSlotOffset(2), word.True))

    InstallOverflow(h, obj, last, 16) else {
        ck.That(false)
        return
    }
    ck.That(OverflowOf(&*h, obj) == last)
    size := cell.OverflowCellSize(16)
    ck.That(h.LoadU32(last, size, cell.OffOverflowHash) == 73)
    ck.That(h.LoadU32(last, size, cell.OffOverflowCap) == 16)
    for i in 0..16 {
        expected := if i == 0 { old_value } else if i == 2 { word.True } else { word.Undefined }
        ck.That(h.LoadValue(last, size, cell.OverflowSlotOffset(Trunc[u32](i))) == expected)
    }
}

test "property overflow preserves sparse slots and the object's identity hash" (sys: &System) {
    var ck := NoChecks
    WithObjects(sys, SecretA, OverflowBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}
