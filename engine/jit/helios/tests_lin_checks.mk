// Why: Redundant-check elimination must remove dominated checks with matching keys while invalidating facts across mutating stores, allocations, buffer writes, and calls.
// What: `LinTKeyedChecks`, `LinTKindChecks`, `LinTKindOther`, `LinTAllocChecks`, `LinTAttachedChecks`, and 6 `test` blocks covering literal tag proofs, keyed checks, elements-kind invalidation, allocations, attachment checks, and post-done stepping.
// How: Uses text-IR graphs and `LinTCheck` to assert check removal/preservation and full IR interpreter outcome equivalence across boundary inputs.

import helios_ir
import oct_heap.word

test "L5-10 literal tag proof rejects mismatches, malformed words and unmodeled tags" (sys: &System) {
    a := sys.arena
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    i := try g.AddImm(b, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(17), helios_ir.NoInputs)
    bad := try g.AddImm(b, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, 0x7FF0_0000_0000_0001, helios_ir.NoInputs)
    Assert(LinConstProves(&g, i, u64(u8(helios_ir.TagKind.Int32))))
    Assert(LinConstProves(&g, i, u64(u8(helios_ir.TagKind.Number))))
    Assert(!LinConstProves(&g, i, u64(u8(helios_ir.TagKind.Double))))
    Assert(!LinConstProves(&g, i, u64(u8(helios_ir.TagKind.Hole))))
    Assert(!LinConstProves(&g, i, 0x100))
    Assert(!LinConstProves(&g, bad, u64(u8(helios_ir.TagKind.Double))))

    for offset, tag in [helios_ir.TagKind.Int32, helios_ir.TagKind.Number, helios_ir.TagKind.Double] {
        fs := try g.InternFrameState(0, Trunc[u32](offset), helios_ir.NoFrameState, helios_ir.NoReg, [i, i, i, i][..])
        n := try g.AddImm(b, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(tag)), [i][..])
        try g.SetCheckKind(n, if tag == helios_ir.TagKind.Int32 { helios_ir.CheckKind.Int32 } else { helios_ir.CheckKind.Number })
        try g.SetFrameState(n, fs)
    }
    _ = try g.SetReturn(b, i)
    before := try LinTRunWith(a, &g, word.Undefined, word.Undefined, LinTNoCells)
    Assert(before.kind == OutcomeKind.Exited && before.frames.Len() == 1 && before.frames[0].offset == 2)
    var p := try LinRedundancy.New(a, &g, LinScope.Block)
    _ = try RunStepped(mut p, mut g, DefaultStepBudget)
    after := try LinTRunWith(a, &g, word.Undefined, word.Undefined, LinTNoCells)
    Assert(p.removed == 2 && before.Same(&after))
}

// Value checks: each of bounds, hole, function, realm, brand and a guard twice (the second removed), then a bounds
// check of a shorter length, a guard on another condition, a brand check of a narrower range and a function check of
// another function (kept: the first checks do not prove them).
const LinTKeyedChecks: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = UnboxIndex:X v0
      v3 = UnboxInt32:I32 v1
      v4 = ConstUint32:U32 #0x10
      v5 = ConstUint32:U32 #0x8
      v6 = TagTest:B v0 #0x6
      v7 = TagTest:B v1 #0x0
      v8 = CheckBounds:- v3, v4 !Bounds @fs0
      v9 = CheckNotHole:- v1 !NotHole @fs1
      v10 = CheckFunction:- v0 #0x4d !Function @fs2
      v11 = CheckSameRealm:- v0 !SameRealm @fs3
      v12 = CheckBrandRange:- v2 #0x64000000c8 !BrandRange @fs4
      v13 = Guard:- v6 !Object @fs5
      v14 = CheckBounds:- v3, v4 !Bounds @fs6
      v15 = CheckNotHole:- v1 !NotHole @fs7
      v16 = CheckFunction:- v0 #0x4d !Function @fs8
      v17 = CheckSameRealm:- v0 !SameRealm @fs9
      v18 = CheckBrandRange:- v2 #0x64000000c8 !BrandRange @fs10
      v19 = Guard:- v6 !Object @fs11
      v20 = CheckBounds:- v3, v5 !Bounds @fs12
      v21 = Guard:- v7 !Int32 @fs13
      v22 = CheckBrandRange:- v2 #0xa0000000c8 !BrandRange @fs14
      v23 = CheckFunction:- v0 #0x4e !Function @fs15
      Return v0
    fs0 = 0 4 - - [v0, v0, v0, v0, v1]
    fs1 = 0 5 - - [v0, v0, v0, v0, v1]
    fs2 = 0 6 - - [v0, v0, v0, v0, v1]
    fs3 = 0 7 - - [v0, v0, v0, v0, v1]
    fs4 = 0 8 - - [v0, v0, v0, v0, v1]
    fs5 = 0 9 - - [v0, v0, v0, v0, v1]
    fs6 = 0 10 - - [v0, v0, v0, v0, v1]
    fs7 = 0 11 - - [v0, v0, v0, v0, v1]
    fs8 = 0 12 - - [v0, v0, v0, v0, v1]
    fs9 = 0 13 - - [v0, v0, v0, v0, v1]
    fs10 = 0 14 - - [v0, v0, v0, v0, v1]
    fs11 = 0 15 - - [v0, v0, v0, v0, v1]
    fs12 = 0 16 - - [v0, v0, v0, v0, v1]
    fs13 = 0 17 - - [v0, v0, v0, v0, v1]
    fs14 = 0 18 - - [v0, v0, v0, v0, v1]
    fs15 = 0 19 - - [v0, v0, v0, v0, v1]
    """

// Closure 9 is function 77 of the model's realm, and wrapper 9 has brand 150.
LinTClosure9(): [3]LinTCell {
    return [
        LinTCell(class: ModelClass.Header, a: 9, b: HeaderFunction, value: 77),
        LinTCell(class: ModelClass.Header, a: 9, b: HeaderRealm, value: ModelRealm),
        LinTCell(class: ModelClass.Header, a: 9, b: HeaderBrand, value: 150),
    ]
}

test "L7-06 redundant-check removal: a dominated check of the same key goes, one of another key stays" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    cells := LinTClosure9()
    // Index 0 passes every bounds check, 9 passes `< 16` and fails `< 8`; the hole fails at once; `undefined` (index
    // 1) passes the bounds checks and fails the guard on an int32 second argument.
    vals := [HtObj(9), HtW(0), HtW(9), word.Hole, HtW(1), word.Undefined]
    for p in [LinTPass.ElimBlock, LinTPass.ElimExtended] {
        before := LinTParse(a, LinTKeyedChecks)
        g := try LinTCheck(a, LinTKeyedChecks, [p][..], cells[..])
        Assert(try LinTSameFor(a, &before, &g, vals[..], cells[..]))
        Assert(LinTCount(&g, helios_ir.Op.CheckBounds) == 2 && LinTCount(&g, helios_ir.Op.CheckNotHole) == 1)
        Assert(LinTCount(&g, helios_ir.Op.CheckFunction) == 2 && LinTCount(&g, helios_ir.Op.CheckSameRealm) == 1)
        Assert(LinTCount(&g, helios_ir.Op.CheckBrandRange) == 2 && LinTCount(&g, helios_ir.Op.Guard) == 2)
        // Brand 150 is outside [160, 200]: the narrower check stays and exits.
        o := try LinTRunWith(a, &g, HtObj(9), HtW(0), cells[..])
        Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.BrandRange)
    }
}

// Elements-kind checks: a dominated one of the same kind goes; a store into word 0's kind byte, a `StoreRaw` and a
// call each end the fact, so the check after each stays; a check of another kind after a known kind stays.
const LinTKindChecks: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = UnboxIndex:X v0
      v3 = CheckElementsKind:- v2 #0x3 !ElementsKind @fs0
      v4 = CheckElementsKind:- v2 #0x3 !ElementsKind @fs1
      v5 = ConstInt32:I32 #0x3
      v6 = StoreField:- v2, v5 #0x4 {0x1}
      v7 = CheckElementsKind:- v2 #0x3 !ElementsKind @fs2
      v8 = DecodeIndex:A v2
      v9 = StoreRaw:- v8, v1 #0x10 {0xffffffffffffffff}
      v10 = CheckElementsKind:- v2 #0x3 !ElementsKind @fs3
      v11 = CallRuntime:T v1 #0x3 %0xd {0x100000000000000} @fs4
      v12 = CheckElementsKind:- v2 #0x3 !ElementsKind @fs5
      v13 = CheckElementsKind:- v2 #0x3 !ElementsKind @fs6
      v14 = CheckElementsKind:- v2 #0x4 !ElementsKind @fs7
      Return v0
    fs0 = 0 4 - - [v0, v0, v0, v0, v1]
    fs1 = 0 5 - - [v0, v0, v0, v0, v1]
    fs2 = 0 6 - - [v0, v0, v0, v0, v1]
    fs3 = 0 7 - - [v0, v0, v0, v0, v1]
    fs4 = 0 8 - - [v0, v0, v0, v0, v1]
    fs5 = 0 9 - - [v0, v0, v0, v0, v1]
    fs6 = 0 10 - - [v0, v0, v0, v0, v1]
    fs7 = 0 11 - - [v0, v0, v0, v0, v1]
    """

// A check of kind 4 right after one of kind 3, with no write between: the first does not prove the second.
const LinTKindOther: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = CheckElementsKind:- v1 #0x3 !ElementsKind @fs0
      v3 = CheckElementsKind:- v1 #0x4 !ElementsKind @fs1
      Return v0
    fs0 = 0 4 - - [v0, v0, v0, v0, v0]
    fs1 = 0 5 - - [v0, v0, v0, v0, v0]
    """

// Object 9's elements kind is 3.
LinTKind3(): [1]LinTCell {
    return [LinTCell(class: ModelClass.Header, a: 9, b: HeaderKind, value: 3)]
}

test "L7-06 redundant-check removal: an elements-kind fact ends at word 0's kind byte, a raw store and a call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    cells := LinTKind3()
    for p in [LinTPass.ElimBlock, LinTPass.ElimExtended] {
        g := try LinTCheck(a, LinTKindChecks, [p][..], cells[..])
        // v4 and v13 go; v3, v7, v10, v12 and v14 stay.
        Assert(LinTCount(&g, helios_ir.Op.CheckElementsKind) == 5)
        other := try LinTCheck(a, LinTKindOther, [p][..], cells[..])
        Assert(LinTCount(&other, helios_ir.Op.CheckElementsKind) == 2)
        // Kind 3 passes the first check and exits at the second.
        o := try LinTRunWith(a, &other, HtObj(9), HtW(0), cells[..])
        Assert(o.kind == OutcomeKind.Exited && o.frames.Len() == 1 && o.frames[0].offset == 5)
    }
}

// Across an allocation (a safepoint, where a collection may narrow an unrooted array): the kind check
// and the load of word 0 after it stay; a shape check, an attachment check and a load of another field after it go.
const LinTAllocChecks: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = UnboxIndex:X v0
      v3 = CheckElementsKind:- v2 #0x3 !ElementsKind @fs0
      v4 = CheckShape:- v2 [5] !Shape @fs1
      v5 = CheckNotDetached:- v2 !NotDetached @fs2
      v6 = LoadField:W v2 #0x4 {0x1}
      v7 = LoadField:T v2 #0x10 {0x2}
      v8 = AllocObject:X #0x7
      v9 = CheckElementsKind:- v2 #0x3 !ElementsKind @fs3
      v10 = CheckShape:- v2 [5] !Shape @fs4
      v11 = CheckNotDetached:- v2 !NotDetached @fs5
      v12 = LoadField:W v2 #0x4 {0x1}
      v13 = LoadField:T v2 #0x10 {0x2}
      v14 = StoreField:- v8, v6 #0x10 {0x8}
      v15 = StoreField:- v8, v7 #0x18 {0x8}
      v16 = StoreField:- v8, v12 #0x20 {0x8}
      v17 = StoreField:- v8, v13 #0x28 {0x8}
      Return v0
    fs0 = 0 4 - - [v0, v0, v0, v0, v1]
    fs1 = 0 5 - - [v0, v0, v0, v0, v1]
    fs2 = 0 6 - - [v0, v0, v0, v0, v1]
    fs3 = 0 7 - - [v0, v0, v0, v0, v1]
    fs4 = 0 8 - - [v0, v0, v0, v0, v1]
    fs5 = 0 9 - - [v0, v0, v0, v0, v1]
    """

test "L7-06 redundant-check removal: an allocation ends the kind facts and the loads of word 0 (01 E6, E7)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    cells := [
        LinTCell(class: ModelClass.Header, a: 9, b: HeaderKind, value: 3),
        LinTCell(class: ModelClass.Header, a: 9, b: HeaderShape, value: 5),
        LinTCell(class: ModelClass.Header, a: 9, b: HeaderDetached, value: 0),
    ]
    for p in [LinTPass.ElimBlock, LinTPass.ElimExtended] {
        g := try LinTCheck(a, LinTAllocChecks, [p][..], cells[..])
        // v9 and v12 stay; v10, v11 and v13 go.
        Assert(LinTCount(&g, helios_ir.Op.CheckElementsKind) == 2 && LinTCount(&g, helios_ir.Op.CheckShape) == 1)
        Assert(LinTCount(&g, helios_ir.Op.CheckNotDetached) == 1 && LinTCount(&g, helios_ir.Op.LoadField) == 3)
    }
}

// Attachment checks: a dominated one goes; a write that may alias buffer state (detach, resize) and a call each end
// the fact, so the check after each stays.
const LinTAttachedChecks: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = UnboxIndex:X v0
      v3 = CheckNotDetached:- v2 !NotDetached @fs0
      v4 = CheckNotDetached:- v2 !NotDetached @fs1
      v5 = StoreField:- v2, v1 #0x18 {0x400000000000000}
      v6 = CheckNotDetached:- v2 !NotDetached @fs2
      v7 = CheckNotDetached:- v2 !NotDetached @fs3
      v8 = CallRuntime:T v1 #0x3 %0xd {0x100000000000000} @fs4
      v9 = CheckNotDetached:- v2 !NotDetached @fs5
      Return v0
    fs0 = 0 4 - - [v0, v0, v0, v0, v1]
    fs1 = 0 5 - - [v0, v0, v0, v0, v1]
    fs2 = 0 6 - - [v0, v0, v0, v0, v1]
    fs3 = 0 7 - - [v0, v0, v0, v0, v1]
    fs4 = 0 8 - - [v0, v0, v0, v0, v1]
    fs5 = 0 9 - - [v0, v0, v0, v0, v1]
    """

test "L7-06 redundant-check removal: an attachment fact ends at a buffer-state write and at a call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // Typed array 9 is attached until a call may detach it.
    cells := [LinTCell(class: ModelClass.Header, a: 9, b: HeaderDetached, value: 0)]
    for p in [LinTPass.ElimBlock, LinTPass.ElimExtended] {
        g := try LinTCheck(a, LinTAttachedChecks, [p][..], cells[..])
        // v4 and v7 go; v3, v6 and v9 stay.
        Assert(LinTCount(&g, helios_ir.Op.CheckNotDetached) == 3)
    }
}

test "L7-06 the passes: a step after Done is Done again, never a panic (J2)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := LinTParse(a, LinTKeyedChecks)
    for reach in [LinScope.Block, LinScope.Extended] {
        var s := try LinRedundancy.New(a, &g, reach)
        _ = try RunStepped(mut s, mut g, 3)
        r := try s.Step(mut g, 5)
        Assert(r == StepResult.Done)
    }
    var f := try LinConstFold.New(a, &g)
    _ = try RunStepped(mut f, mut g, 3)
    rf := try f.Step(mut g, 5)
    var b := LinBranchFold.New(a, &g)
    _ = try RunStepped(mut b, mut g, 3)
    rb := try b.Step(mut g, 5)
    var c := try LinCopyProp.New(a, &g)
    _ = try RunStepped(mut c, mut g, 3)
    rc := try c.Step(mut g, 5)
    Assert(rf == StepResult.Done && rb == StepResult.Done && rc == StepResult.Done)
}
