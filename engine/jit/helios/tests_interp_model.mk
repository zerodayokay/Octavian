// Why: The abstract heap model must preserve contract invariants around throwing calls, typed-array aliasing, word-0 shape/kind layout, immutable closure headers, and exit recipe words.
// What: `HtCallGraph`, `HtWord0`, `NoIds`, `HtExitWith`, `HtTypedCase`, `HtTypedRoundTrip`, and 8 `test` blocks verifying model seeds, header words, closure immutability, exit values, and typed-array byte-level conversions.
// How: Sweeps model seeds and typed-array element kinds (`Int8` through `Float64`, `Uint8Clamped`) to assert sentinel throws, word-0 mutations, canonical NaNs, and overlapping buffer views.

import helios_ir
import layout
import oct_heap.word

// A one-block graph that returns the result of a call with `flags`.
HtCallGraph(a: &Arena, flags: u8): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p := try HtArg(mut g, b, 0)
    c := try g.Add(b, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, [p][..])
    try g.SetFlags(c, flags)
    _ = try g.SetReturn(b, c)
    return g
}

test "L7-31 model: a call that may throw returns EXC or TERM on some seeds, and one that cannot never does" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    may := try HtCallGraph(&arena, helios_ir.CallAll)
    cannot := try HtCallGraph(&arena, helios_ir.CallMayCollect | helios_ir.CallMayRunScript)
    var exc := 0
    var term := 0
    var kinds: [3]int = [0; 3]
    for seed in 0..64 {
        ins := HtInputs(HtW(1), HtW(0))
        var m1 := try Model.New(&arena, Cast[u64](seed), 100)
        o := try Run(&arena, &may, ins[..], mut m1)
        exc += if o.value == word.Exc { 1 } else { 0 }
        term += if o.value == word.Term { 1 } else { 0 }
        var m2 := try Model.New(&arena, Cast[u64](seed), 100)
        q := try Run(&arena, &cannot, ins[..], mut m2)
        Assert(!word.IsSentinel(q.value))
        // The results spread over value kinds, so a test reaches the paths that branch on the result's type.
        kinds[0] += if word.IsInt32(q.value) { 1 } else { 0 }
        kinds[1] += if word.IsObject(q.value) { 1 } else { 0 }
        kinds[2] += if word.IsDouble(q.value) { 1 } else { 0 }
    }
    Assert(exc > 0 && term > 0 && kinds[0] > 0 && kinds[1] > 0 && kinds[2] > 0)
}

test "L7-31 model: a call's exceptional edge runs on some seeds, and a forced result drives it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // b0: c = call; Branch TagTest(c, Sentinel) -> b1, b2. b1: Branch TagTest(c, Term) -> b3 (TERM), b4 (EXC).
    var g := helios_ir.Graph.New(&arena)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    b4 := try g.AddBlock()
    p := try HtArg(mut g, b0, 0)
    c := try g.Add(b0, helios_ir.Op.CallJs, helios_ir.Rep.Tagged, [p, p][..])
    s := try g.AddImm(b0, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Sentinel)), [c][..])
    _ = try g.SetBranch(b0, s, b1, b2)
    t := try g.AddImm(b1, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Term)), [c][..])
    _ = try g.SetBranch(b1, t, b3, b4)
    _ = try g.SetReturn(b2, c)
    _ = try g.SetReturnSentinel(b3, helios_ir.SentinelTerm)
    _ = try g.SetReturnSentinel(b4, helios_ir.SentinelExc)
    var seen: [3]bool = [false; 3]
    for seed in 0..64 {
        var m := try Model.New(&arena, Cast[u64](seed), 100)
        ins := HtInputs(HtW(1), HtW(0))
        o := try Run(&arena, &g, ins[..], mut m)
        if o.kind == OutcomeKind.Returned {
            seen[0] = true
        } else if o.kind == OutcomeKind.Sentinel {
            seen[if o.value == helios_ir.SentinelTerm { 1 } else { 2 }] = true
        }
    }
    Assert(seen[0] && seen[1] && seen[2])
    // A forced result reaches the TERM path whatever the seed.
    var m := try Model.New(&arena, 7, 100)
    try m.ForceCall(1, word.Term)
    ins := HtInputs(HtW(1), HtW(0))
    o := try Run(&arena, &g, ins[..], mut m)
    Assert(o.kind == OutcomeKind.Sentinel && o.value == helios_ir.SentinelTerm)
}

test "L7-31 model: any call writes typed-array memory, whatever its set says (L-275)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for with_call in [false, true] {
        var t := try HtStartBlock(&arena)
        b := t.b
        base := try t.g.AddImm(b, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 64, helios_ir.NoInputs)
        i := try t.g.AddImm(b, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
        five := try t.g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5, helios_ir.NoInputs)
        typed := helios_ir.LocSet.Elements(17)
        st := try t.g.AddImm(b, helios_ir.Op.StoreTypedArray, helios_ir.Rep.None, 17, [base, i, five][..])
        try t.g.SetLocs(st, typed)
        if with_call {
            // The call's summary names only the globals: it still counts as writing every typed-array class.
            c := try HtAddCall(mut t.g, b, helios_ir.Op.CallRuntime, helios_ir.LocSet.Globals(), helios_ir.NoInputs)
            try t.g.SetFlags(c, helios_ir.CallMayCollect)
        }
        ld := try t.g.AddImm(b, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Tagged, 17, [base, i][..])
        try t.g.SetLocs(ld, typed)
        o := try HtFinish(&arena, mut t, ld, 7)
        Assert(o.kind == OutcomeKind.Returned && (o.value == HtW(5)) == !with_call)
    }
}

// Stores `v` (op `vop`, representation `vrep`, immediate `vimm`) to word 0 of the parameter's object at `offset` and
// runs check `chk` (immediate `imm`, or a shape run of `ids`), over a model whose header words for object 9 are
// `shape` and `kind`. The outcome.
HtWord0(a: &Arena, offset: u64, value: u64, chk: helios_ir.Op, imm: u64, ids: []u32): layout.CompileError!Outcome from a {
    var t := try HtStartBlock(a)
    b := t.b
    v := try t.g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, value, helios_ir.NoInputs)
    st := try t.g.AddImm(b, helios_ir.Op.StoreField, helios_ir.Rep.None, offset, [t.obj, v][..])
    try t.g.SetLocs(st, helios_ir.LocSet.Field(0, Trunc[u32](offset)))
    c := try t.g.Add(b, chk, helios_ir.Rep.None, [t.obj][..])
    try t.g.SetImm(c, if ids.Len() > 0 { try t.g.AddExtra(ids) } else { imm })
    try t.g.SetCheckKind(c, helios_ir.CheckKind.Shape)
    try t.g.SetFrameState(c, try HtState(mut t.g, 0, t.val))
    _ = try t.g.SetReturn(b, t.val)
    var m := try Model.New(a, 7, 100)
    try m.Write(ModelClass.Header, 9, HeaderShape, helios_ir.LocSet.Empty(), 11)
    try m.Write(ModelClass.Header, 9, HeaderKind, helios_ir.LocSet.Empty(), 2)
    ins := HtInputs(HtObj(9), HtW(5))
    return try Run(a, &t.g, ins[..], mut m)
}

test "L7-31 model: the shape id and kind byte are word 0's fields, which the code's own stores change" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // SetShape is a StoreField at byte 0: a check of the new shape passes, one of the old shape exits.
    Assert((try HtWord0(a, 0, 12, helios_ir.Op.CheckShape, 0, [u32(12)][..])).kind == OutcomeKind.Returned)
    Assert((try HtWord0(a, 0, 12, helios_ir.Op.CheckShape, 0, [u32(11)][..])).kind == OutcomeKind.Exited)
    // A kind transition is a store of the kind byte at byte 4.
    Assert((try HtWord0(a, 4, 3, helios_ir.Op.CheckElementsKind, 3, NoIds)).kind == OutcomeKind.Returned)
    Assert((try HtWord0(a, 4, 3, helios_ir.Op.CheckElementsKind, 2, NoIds)).kind == OutcomeKind.Exited)
    // LoadShape is a LoadField at byte 0: it reads the header word a test preset.
    var t := try HtStartBlock(a)
    ld := try t.g.AddImm(t.b, helios_ir.Op.LoadField, helios_ir.Rep.Int32, 0, [t.obj][..])
    boxed := try t.g.Add(t.b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ld][..])
    _ = try t.g.SetReturn(t.b, boxed)
    var m := try Model.New(a, 7, 100)
    try m.Write(ModelClass.Header, 9, HeaderShape, helios_ir.LocSet.Empty(), 11)
    ins := HtInputs(HtObj(9), HtW(5))
    Assert((try Run(a, &t.g, ins[..], mut m)).value == HtW(11))
}

const NoIds: []u32 = []

test "L7-31 model: a closure's function index and realm survive any call (they are immutable)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var t := try HtStartBlock(&arena)
    p0 := t.g.Input(t.obj, 0)
    _ = try HtAddCall(mut t.g, t.b, helios_ir.Op.CallRuntime, helios_ir.LocSet.Unknown(), helios_ir.NoInputs)
    fs := try HtState(mut t.g, 0, t.val)
    f := try t.g.AddImm(t.b, helios_ir.Op.CheckFunction, helios_ir.Rep.None, 77, [p0][..])
    r := try t.g.Add(t.b, helios_ir.Op.CheckSameRealm, helios_ir.Rep.None, [p0][..])
    try t.g.SetFrameState(f, fs)
    try t.g.SetFrameState(r, fs)
    _ = try t.g.SetReturn(t.b, t.val)
    var m := try Model.New(&arena, 7, 100)
    try m.Write(ModelClass.Header, 9, HeaderFunction, helios_ir.LocSet.Empty(), 77)
    try m.Write(ModelClass.Header, 9, HeaderRealm, helios_ir.LocSet.Empty(), ModelRealm)
    ins := HtInputs(HtObj(9), HtW(5))
    o := try Run(&arena, &t.g, ins[..], mut m)
    Assert(o.kind == OutcomeKind.Returned)
}

// A guard that always fails, whose frame state's register holds the parameter's int32 boxed (`which` 0) or raw (1),
// or a NaN double with a payload (2) or the canonical NaN word (3).
HtExitWith(a: &Arena, which: int): layout.CompileError!Outcome from a {
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p := try HtArg(mut g, b, 0)
    x := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    v: helios_ir.NodeId = match which {
        0 { try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [x][..]) }
        1 { x }
        2 { try g.AddImm(b, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, 0x7FF8_0000_0000_1234, helios_ir.NoInputs) }
        _ { try g.AddImm(b, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.CanonicalNaN, helios_ir.NoInputs) }
    }
    fs := try g.InternFrameState(0, 2, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p, v][..])
    no := try g.AddImm(b, helios_ir.Op.ConstBit, helios_ir.Rep.Bit, 0, helios_ir.NoInputs)
    guard := try g.Add(b, helios_ir.Op.Guard, helios_ir.Rep.None, [no][..])
    try g.SetCheckKind(guard, helios_ir.CheckKind.Int32)
    try g.SetFrameState(guard, fs)
    _ = try g.SetReturn(b, p)
    return try HtRunOn(a, &g, [HtW(-3), HtW(0)][..])
}

test "L7-31 model: an exit's values are the words its recipes write, whatever representation holds them" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    boxed := try HtExitWith(&arena, 0)
    raw := try HtExitWith(&arena, 1)
    // A register held as an Int32 or as its box exits as the same value word.
    Assert(boxed.kind == OutcomeKind.Exited && boxed.Same(&raw) && raw.frames[0].values[4] == HtW(-3))
    // A double NaN with a payload exits as the canonical NaN (`SlotF64`).
    Assert((try HtExitWith(&arena, 2)).Same(&(try HtExitWith(&arena, 3))))
}

// Stores constant `bits` of representation `vrep` as element `si` of kind `sk` at data-cage offset 64, loads
// element `li` of kind `lk` there as representation `lrep`, and returns the loaded value (a `Word64` compared with
// `want` as a boolean).
HtTypedCase(a: &Arena, sk: u64, si: u64, vrep: helios_ir.Rep, bits: u64, lk: u64, li: u64, lrep: helios_ir.Rep, want: u64): layout.CompileError!Outcome from a {
    var t := try HtStartBlock(a)
    b := t.b
    base := try t.g.AddImm(b, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 64, helios_ir.NoInputs)
    sidx := try t.g.AddImm(b, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, si, helios_ir.NoInputs)
    lidx := try t.g.AddImm(b, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, li, helios_ir.NoInputs)
    vop := match vrep {
        .Int32 { helios_ir.Op.ConstInt32 }
        .Float64 { helios_ir.Op.ConstFloat64 }
        _ { helios_ir.Op.ConstWord64 }
    }
    v := try t.g.AddImm(b, vop, vrep, bits, helios_ir.NoInputs)
    st := try t.g.AddImm(b, helios_ir.Op.StoreTypedArray, helios_ir.Rep.None, sk, [base, sidx, v][..])
    try t.g.SetLocs(st, helios_ir.LocSet.TypedArrays())
    ld := try t.g.AddImm(b, helios_ir.Op.LoadTypedArray, lrep, lk, [base, lidx][..])
    try t.g.SetLocs(ld, helios_ir.LocSet.TypedArrays())
    var r := ld
    if lrep == helios_ir.Rep.Word64 {
        w := try t.g.AddImm(b, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, want, helios_ir.NoInputs)
        r = try t.g.Add(b, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [try t.g.Add(b, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, [ld, w][..])][..])
    }
    return try HtFinish(a, mut t, r, 7)
}

// The returned value of a typed store and load of one element of one kind, loaded as a value word.
HtTypedRoundTrip(a: &Arena, kind: u64, vrep: helios_ir.Rep, bits: u64): layout.CompileError!u64 {
    o := try HtTypedCase(a, kind, 0, vrep, bits, kind, 0, helios_ir.Rep.Tagged, 0)
    return o.value
}

test "L7-31 model: typed-array elements convert as their kinds do (truncation, clamping, rounding, NaN)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    ri := helios_ir.Rep.Int32
    f := helios_ir.Rep.Float64
    // Int8 12, Uint8 13, Uint8Clamped 14, Int16 15, Uint16 16, Int32 17, Uint32 18, Float32 20, Float64 21.
    Assert((try HtTypedRoundTrip(a, 13, ri, 300)) == HtW(44))
    Assert((try HtTypedRoundTrip(a, 12, ri, 200)) == HtW(-56))
    Assert((try HtTypedRoundTrip(a, 15, ri, 40000)) == HtW(-25536))
    Assert((try HtTypedRoundTrip(a, 16, ri, 70000)) == HtW(4464))
    Assert((try HtTypedRoundTrip(a, 18, ri, 0xFFFF_FFFF)) == word.Box(4294967295.0))
    // Uint8Clamped: ToUint8Clamp (7.1.12), ties to even.
    Assert((try HtTypedRoundTrip(a, 14, ri, 300)) == HtW(255))
    Assert((try HtTypedRoundTrip(a, 14, ri, 0xFFFF_FFFB)) == HtW(0))
    Assert((try HtTypedRoundTrip(a, 14, f, HtF(2.5))) == HtW(2))
    Assert((try HtTypedRoundTrip(a, 14, f, HtF(3.5))) == HtW(4))
    Assert((try HtTypedRoundTrip(a, 14, f, HtF(254.5))) == HtW(254))
    Assert((try HtTypedRoundTrip(a, 14, f, 0x7FF8_0000_0000_0001)) == HtW(0))
    // A double stored to a Float32Array is rounded to float.
    Assert((try HtTypedRoundTrip(a, 20, f, HtF(1.1))) == word.Box(1.100000023841858))
    // A NaN is stored as the canonical NaN of the element's width.
    Assert((try HtTypedCase(a, 21, 0, f, 0x7FF8_0000_0000_1234, 21, 0, helios_ir.Rep.Word64, word.CanonicalNaN)).value == word.True)
    Assert((try HtTypedCase(a, 20, 0, f, 0x7FF8_0000_0000_1234, 20, 0, helios_ir.Rep.Word64, 0x7FC0_0000)).value == word.True)
}

test "L7-31 model: typed views of two kinds over one buffer alias byte for byte" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // 1.0 stored as Float64 element 1 (bytes 8 to 15): Int32 element 3 is its high word, element 2 its low one.
    hi := try HtTypedCase(a, 21, 1, helios_ir.Rep.Float64, HtF(1.0), 17, 3, helios_ir.Rep.Tagged, 0)
    lo := try HtTypedCase(a, 21, 1, helios_ir.Rep.Float64, HtF(1.0), 17, 2, helios_ir.Rep.Tagged, 0)
    Assert(hi.value == HtW(0x3FF0_0000) && lo.value == HtW(0))
    // A Uint8 view sees the double's top byte at element 15.
    top := try HtTypedCase(a, 21, 1, helios_ir.Rep.Float64, HtF(1.0), 13, 15, helios_ir.Rep.Tagged, 0)
    Assert(top.value == HtW(0x3F))
    // Float16 is not modelled.
    f16 := try HtTypedCase(a, 19, 0, helios_ir.Rep.Float64, HtF(1.0), 19, 0, helios_ir.Rep.Tagged, 0)
    Assert(f16.kind == OutcomeKind.Unsupported)
}
