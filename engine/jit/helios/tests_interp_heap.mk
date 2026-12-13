// Why: The IR interpreter's heap model must enforce alias-class invalidation across calls, canonical NaNs in typed arrays, immutable strings, seq-cst atomics, and JS `ToBoolean`/`typeof` semantics.
// What: `HtOneBlock`, `HtStartBlock`, `HtAddCall`, `HtFinish`, `HtFieldThroughCall`, `HtStoreLoad`, and 8 `test` blocks covering alias classes, calls/polls, typed arrays, atomics, strings, `AllocObject`, `Refine`, and `ToBoolean`/`typeof`.
// How: Seeds deterministic `Model` heaps and compares load/store behavior across calls, `Atomic` writes, `AllocObject` shape initialization, and pinned `Refine` nodes.

import helios_ir
import layout
import oct_heap.word

// The graph of one block that runs `body` and returns its last value boxed: built by the callers below.
struct HtOneBlock {
    g: helios_ir.Graph
    b: helios_ir.BlockId
    obj: helios_ir.NodeId
    val: helios_ir.NodeId
}

// b0 with p0 (an object) unboxed to its index and p1 (an int32) as operands.
HtStartBlock(a: &Arena): layout.CompileError!HtOneBlock from a {
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p0 := try HtArg(mut g, b, 0)
    p1 := try HtArg(mut g, b, 1)
    obj := try g.Add(b, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[p0])
    return HtOneBlock(g: g, b: b, obj: obj, val: p1)
}

// A call of op `op` writing `locs`, with operands `ins`, at the end of `b`.
HtAddCall(g: mut helios_ir.Graph, b: helios_ir.BlockId, op: helios_ir.Op, locs: helios_ir.LocSet, ins: []helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    c := try g.Add(b, op, helios_ir.Rep.Tagged, ins)
    try g.SetLocs(c, locs)
    try g.SetFlags(c, helios_ir.CallAll)
    return c
}

// Ends `t.b` returning `v` and runs the graph on (Obj(9), W(5)) with seed `seed`.
HtFinish(a: &Arena, t: mut HtOneBlock, v: helios_ir.NodeId, seed: u64): layout.CompileError!Outcome from a {
    _ = try t.g.SetReturn(t.b, v)
    var m := try Model.New(a, seed, 1000)
    ins := HtInputs(HtObj(9), HtW(5))
    return try Run(a, &t.g, &ins, mut m)
}

// Stores p1 to a field of p0, makes a call writing `call_locs` (none when `with_call` is false), and reloads it.
HtFieldThroughCall(a: &Arena, with_call: bool, call_locs: helios_ir.LocSet, seed: u64): layout.CompileError!Outcome from a {
    var t := try HtStartBlock(a)
    field := helios_ir.LocSet.Field(1, 16)
    st := try t.g.AddImm(t.b, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, &[t.obj, t.val])
    try t.g.SetLocs(st, field)
    if with_call {
        _ = try HtAddCall(mut t.g, t.b, helios_ir.Op.CallRuntime, call_locs, &[t.val])
    }
    ld := try t.g.AddImm(t.b, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 16, &[t.obj])
    try t.g.SetLocs(ld, field)
    return try HtFinish(a, mut t, ld, seed)
}

test "L7-31 interpreter: a call writes every alias class it may write and returns an unconstrained value" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // A load after a store of the same field sees the stored value.
    plain := try HtFieldThroughCall(a, false, helios_ir.LocSet.Empty(), 7)
    Assert(plain.kind == OutcomeKind.Returned && plain.value == HtW(5))
    // A call whose set misses the field's class leaves it.
    kept := try HtFieldThroughCall(a, true, helios_ir.LocSet.Globals(), 7)
    Assert(kept.value == HtW(5))
    // A call that may write it (the unknown set) makes the load unconstrained: not the stored value, the same in
    // every run with the same seed, and another value under another seed.
    lost := try HtFieldThroughCall(a, true, helios_ir.LocSet.Unknown(), 7)
    again := try HtFieldThroughCall(a, true, helios_ir.LocSet.Unknown(), 7)
    other := try HtFieldThroughCall(a, true, helios_ir.LocSet.Unknown(), 8)
    Assert(lost.value != HtW(5) && lost.Same(&again) && !lost.Same(&other))
}

test "L7-31 interpreter: every call op returns the model's value for its ordinal, and Poll writes its classes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    ops := [
        helios_ir.Op.CallJs, helios_ir.Op.ConstructJs, helios_ir.Op.CallFast, helios_ir.Op.CallRuntime,
        helios_ir.Op.CallStub, helios_ir.Op.CallGeneric,
    ]
    var first: [6]u64 = [0; 6]
    for i, op in ops {
        var t := try HtStartBlock(&arena)
        p0 := t.g.Input(t.obj, 0)
        c := try HtAddCall(mut t.g, t.b, op, helios_ir.LocSet.Unknown(), &[p0, p0, t.val])
        o := try HtFinish(&arena, mut t, c, 7)
        Assert(o.kind == OutcomeKind.Returned)
        first[i] = o.value
    }
    // Each is the first call of its run, so all return the model's first call value.
    for v in first {
        Assert(v == first[0])
    }
    // Poll writes its set like a call: a field reloaded after it is unconstrained.
    var t := try HtStartBlock(&arena)
    field := helios_ir.LocSet.Field(1, 16)
    st := try t.g.AddImm(t.b, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, &[t.obj, t.val])
    try t.g.SetLocs(st, field)
    poll := try t.g.Add(t.b, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try t.g.SetLocs(poll, field)
    ld := try t.g.AddImm(t.b, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 16, &[t.obj])
    try t.g.SetLocs(ld, field)
    o := try HtFinish(&arena, mut t, ld, 7)
    Assert(o.kind == OutcomeKind.Returned && o.value != HtW(5))
}

// Stores p1 with `store` and reloads it with `load`: elements at (object, p1's int32), typed-array data at (the
// object's index as a data offset, p1's int32 as a word), the raw word at the object's address, or a global.
HtStoreLoad(a: &Arena, store: helios_ir.Op, load: helios_ir.Op, imm: u64, locs: helios_ir.LocSet): layout.CompileError!Outcome from a {
    var t := try HtStartBlock(a)
    b := t.b
    i := try t.g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[t.val])
    var sins: [3]helios_ir.NodeId = [t.val, t.val, t.val]
    var lins: [2]helios_ir.NodeId = [t.obj, t.obj]
    var ns := 1
    var nl := 0
    if store == helios_ir.Op.StoreElement {
        sins = [t.obj, i, t.val]
        lins = [t.obj, i]
        ns = 3
        nl = 2
    } else if store == helios_ir.Op.StoreTypedArray {
        w := try t.g.Add(b, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, &[t.obj])
        iw := try t.g.Add(b, helios_ir.Op.Int32ToWord64, helios_ir.Rep.Word64, &[i])
        sins = [w, iw, t.val]
        lins = [w, iw]
        ns = 3
        nl = 2
    } else if store == helios_ir.Op.StoreRaw {
        addr := try t.g.Add(b, helios_ir.Op.DecodeIndex, helios_ir.Rep.Addr, &[t.obj])
        sins = [addr, t.val, t.val]
        lins = [addr, addr]
        ns = 2
        nl = 1
    }
    st := try t.g.AddImm(b, store, helios_ir.Rep.None, imm, sins[0..ns])
    try t.g.SetLocs(st, locs)
    ld := try t.g.AddImm(b, load, helios_ir.Rep.Tagged, imm, lins[0..nl])
    try t.g.SetLocs(ld, locs)
    return try HtFinish(a, mut t, ld, 7)
}

test "L7-31 interpreter: elements, typed arrays, raw words and globals store and reload by location class" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    e := try HtStoreLoad(a, helios_ir.Op.StoreElement, helios_ir.Op.LoadElement, 6, helios_ir.LocSet.Elements(6))
    Assert(e.kind == OutcomeKind.Returned && e.value == HtW(5))
    ta := try HtStoreLoad(a, helios_ir.Op.StoreTypedArray, helios_ir.Op.LoadTypedArray, 13, helios_ir.LocSet.Elements(13))
    Assert(ta.value == HtW(5))
    raw := try HtStoreLoad(a, helios_ir.Op.StoreRaw, helios_ir.Op.LoadRaw, 24, helios_ir.LocSet.Unknown())
    Assert(raw.value == HtW(5))
    gl := try HtStoreLoad(a, helios_ir.Op.StoreGlobal, helios_ir.Op.LoadGlobal, 3, helios_ir.LocSet.Globals())
    Assert(gl.value == HtW(5))
}

test "L7-31 interpreter: a NaN stored to typed-array memory is canonical (J6); an Atomic node writes all typed memory" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var t := try HtStartBlock(&arena)
    b := t.b
    w := try t.g.Add(b, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, &[t.obj])
    // A NaN with a payload, stored as a double, reloads as the canonical NaN.
    nan := try t.g.AddImm(b, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, 0x7FF8_0000_0000_1234, helios_ir.NoInputs)
    st := try t.g.AddImm(b, helios_ir.Op.StoreTypedArray, helios_ir.Rep.None, 21, &[w, w, nan])
    try t.g.SetLocs(st, helios_ir.LocSet.Elements(21))
    ld := try t.g.AddImm(b, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Word64, 21, &[w, w])
    try t.g.SetLocs(ld, helios_ir.LocSet.Elements(21))
    same := try t.g.Add(b, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, [ld, try t.g.AddImm(b, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, word.CanonicalNaN, helios_ir.NoInputs)][..])
    r := try t.g.Add(b, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, &[same])
    o := try HtFinish(&arena, mut t, r, 7)
    Assert(o.kind == OutcomeKind.Returned && o.value == word.True)
    // An Atomic node, whatever its set says, is a seq-cst write of every typed-array class: a typed
    // load after it is unconstrained, so a pass that forwards a typed-array load across it differs. Its result is
    // unconstrained and the same under one seed.
    for with_atomic in [false, true] {
        var u := try HtStartBlock(&arena)
        uw := try u.g.Add(u.b, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, &[u.obj])
        five := try u.g.AddImm(u.b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5, helios_ir.NoInputs)
        st2 := try u.g.AddImm(u.b, helios_ir.Op.StoreTypedArray, helios_ir.Rep.None, 17, &[uw, uw, five])
        try u.g.SetLocs(st2, helios_ir.LocSet.Elements(17))
        if with_atomic {
            one := try u.g.AddImm(u.b, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
            at := try u.g.AddImm(u.b, helios_ir.Op.Atomic, helios_ir.Rep.Word64, 0, &[uw, uw, one])
            try u.g.SetLocs(at, helios_ir.LocSet.Empty())
        }
        ld2 := try u.g.AddImm(u.b, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Tagged, 17, &[uw, uw])
        try u.g.SetLocs(ld2, helios_ir.LocSet.Elements(17))
        q := try HtFinish(&arena, mut u, ld2, 7)
        Assert(q.kind == OutcomeKind.Returned && (q.value == HtW(5)) == !with_atomic)
    }
}

test "L7-31 interpreter: strings are immutable across calls; intrinsics and OSR cells read the model" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var t := try HtStartBlock(&arena)
    b := t.b
    i := try t.g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 2, helios_ir.NoInputs)
    len1 := try t.g.Add(b, helios_ir.Op.StringLength, helios_ir.Rep.Int32, &[t.obj])
    try t.g.SetLocs(len1, helios_ir.LocSet.Empty())
    cu1 := try t.g.Add(b, helios_ir.Op.StringCodeUnit, helios_ir.Rep.Int32, &[t.obj, i])
    try t.g.SetLocs(cu1, helios_ir.LocSet.Empty())
    _ = try HtAddCall(mut t.g, b, helios_ir.Op.CallRuntime, helios_ir.LocSet.Unknown(), helios_ir.NoInputs)
    len2 := try t.g.Add(b, helios_ir.Op.StringLength, helios_ir.Rep.Int32, &[t.obj])
    try t.g.SetLocs(len2, helios_ir.LocSet.Empty())
    cu2 := try t.g.Add(b, helios_ir.Op.StringCodeUnit, helios_ir.Rep.Int32, &[t.obj, i])
    try t.g.SetLocs(cu2, helios_ir.LocSet.Empty())
    same := try t.g.Add(b, helios_ir.Op.BitAnd, helios_ir.Rep.Bit, [try t.g.Add(b, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, &[len1, len2]), try t.g.Add(b, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, &[cu1, cu2])][..])
    r := try t.g.Add(b, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, &[same])
    o := try HtFinish(&arena, mut t, r, 7)
    Assert(o.kind == OutcomeKind.Returned && o.value == word.True)
    // The model keeps a shape's prototype distinct from the same-numbered realm intrinsic.
    var u := try HtStartBlock(&arena)
    intr := try u.g.AddImm(u.b, helios_ir.Op.LoadIntrinsic, helios_ir.Rep.Tagged, 4, helios_ir.NoInputs)
    osr := try u.g.AddImm(u.b, helios_ir.Op.OsrValue, helios_ir.Rep.Tagged, 6, helios_ir.NoInputs)
    eq := try u.g.Add(u.b, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, &[intr, osr])
    proto := try u.g.AddImm(u.b, helios_ir.Op.LoadShapePrototype, helios_ir.Rep.Tagged, 4, helios_ir.NoInputs)
    receiver := u.g.Input(u.obj, 0)
    peq := try u.g.Add(u.b, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, &[proto, receiver])
    both := try u.g.Add(u.b, helios_ir.Op.BitAnd, helios_ir.Rep.Bit, &[eq, peq])
    rr := try u.g.Add(u.b, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, &[both])
    _ = try u.g.SetReturn(u.b, rr)
    var m := try Model.New(&arena, 7, 100)
    try m.Write(ModelClass.Global, 4, 1, helios_ir.LocSet.Empty(), HtW(42))
    try m.Write(ModelClass.Frame, 6, 0, helios_ir.LocSet.Empty(), HtW(42))
    try m.Write(ModelClass.Global, 4, 2, helios_ir.LocSet.Empty(), HtObj(9))
    ins := HtInputs(HtObj(9), HtW(5))
    o2 := try Run(&arena, &u.g, &ins, mut m)
    Assert(o2.kind == OutcomeKind.Returned && o2.value == word.True)
}

test "HI1 interpreter: AllocObject initializes the shape word read by CheckShape and LoadField" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for shape in [u32(17), 18] {
        var t := try HtStartBlock(&arena)
        obj := try t.g.AddImm(t.b, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 17, helios_ir.NoInputs)
        ids := try t.g.AddExtra(&[shape])
        check := try t.g.AddImm(t.b, helios_ir.Op.CheckShape, helios_ir.Rep.None, ids, &[obj])
        try t.g.SetCheckKind(check, helios_ir.CheckKind.Shape)
        try t.g.SetFrameState(check, try HtState(mut t.g, 0, t.val))
        loaded := try t.g.AddImm(t.b, helios_ir.Op.LoadField, helios_ir.Rep.Int32, 0, &[obj])
        boxed := try t.g.Add(t.b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, &[loaded])
        o := try HtFinish(&arena, mut t, boxed, 7)
        if shape == 17 {
            Assert(o.kind == OutcomeKind.Returned && o.value == HtW(17))
        } else {
            Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.Shape)
        }
    }
}

test "HI1 interpreter: a pinned Refine between a field store and load leaves the stored value" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var t := try HtStartBlock(&arena)
    field := helios_ir.LocSet.Field(1, 16)
    st := try t.g.AddImm(t.b, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, &[t.obj, t.val])
    try t.g.SetLocs(st, field)
    r := try t.g.AddImm(t.b, helios_ir.Op.Refine, helios_ir.Rep.Tagged, u64(u8(helios_ir.CmpCode.Le)), &[t.val, t.val])
    Assert(t.g.NodeAt(r).effect == helios_ir.Effect.Pure && t.g.NodeAt(r).locs.IsEmpty())
    ld := try t.g.AddImm(t.b, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 16, &[t.obj])
    try t.g.SetLocs(ld, field)
    _ = try t.g.SetReturn(t.b, ld)
    var dce := try DeadNodes.New(&arena, &t.g)
    // Run both forms: a placed Refine is effect-free and a dead one may be removed.
    for i in 0..2 {
        var m := try Model.New(&arena, 7, 100)
        ins := HtInputs(HtObj(9), HtW(5))
        result := try Run(&arena, &t.g, &ins, mut m)
        Assert(result.kind == OutcomeKind.Returned && result.value == HtW(5))
        if i == 0 {
            _ = try RunStepped(mut dce, mut t.g, 1 << 20)
            Assert(t.g.IsDead(r))
        }
    }
}

test "L7-31 interpreter: allocations give fresh indexes; ToBoolean and typeof follow ECMA-262" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var t := try HtStartBlock(&arena)
    b := t.b
    i := try t.g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    o1 := try t.g.AddImm(b, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 5, helios_ir.NoInputs)
    o2 := try t.g.AddImm(b, helios_ir.Op.AllocArray, helios_ir.Rep.Index32, 0, &[i])
    o3 := try t.g.Add(b, helios_ir.Op.AllocCell, helios_ir.Rep.Index32, &[t.val])
    o4 := try t.g.Add(b, helios_ir.Op.AllocArguments, helios_ir.Rep.Index32, &[t.val, t.val])
    // All four differ from each other and from the parameter's index 9.
    var diff := try t.g.Add(b, helios_ir.Op.Uint32Eq, helios_ir.Rep.Bit, &[t.obj, t.obj])
    nodes := [o1, o2, o3, o4, t.obj]
    for x in 0..5 {
        for y in x + 1..5 {
            ne := try t.g.Add(b, helios_ir.Op.BitNot, helios_ir.Rep.Bit, [try t.g.Add(b, helios_ir.Op.Uint32Eq, helios_ir.Rep.Bit, &[nodes[x], nodes[y]])][..])
            diff = try t.g.Add(b, helios_ir.Op.BitAnd, helios_ir.Rep.Bit, &[diff, ne])
        }
    }
    r := try t.g.Add(b, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, &[diff])
    o := try HtFinish(&arena, mut t, r, 7)
    Assert(o.kind == OutcomeKind.Returned && o.value == word.True)
    // ToBoolean: 0, -0 and NaN are false; 5 and an object are true. typeof undefined is string 1 of the model.
    words := [HtW(0), word.Box(-0.0), word.CanonicalNaN, HtW(5), HtObj(9), word.Undefined]
    want := [word.False, word.False, word.False, word.True, word.True, word.False]
    for k in 0..6 {
        var u := try HtStartBlock(&arena)
        p := u.g.Input(u.obj, 0)
        tb := try u.g.Add(u.b, helios_ir.Op.ToBoolean, helios_ir.Rep.Bit, &[p])
        bx := try u.g.Add(u.b, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, &[tb])
        _ = try u.g.SetReturn(u.b, bx)
        var m := try Model.New(&arena, 7, 100)
        ins := HtInputs(words[k], HtW(0))
        res := try Run(&arena, &u.g, &ins, mut m)
        Assert(res.value == want[k])
    }
    var v := try HtStartBlock(&arena)
    ty := try v.g.Add(v.b, helios_ir.Op.TypeOf, helios_ir.Rep.Tagged, &[v.val])
    tres := try HtFinish(&arena, mut v, ty, 7)
    // p1 is W(5), a number: string 4 of the model's typeof strings.
    Assert(tres.value == (u64(word.TagString) << 48) | 4)
}
