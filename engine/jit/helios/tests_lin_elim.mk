// Why: Dominance-scoped (O1) and extended forward-flow (O2) check and load elimination must forward safe loads and remove redundant checks without crossing aliasing writes, calls, or atomics.
// What: `LinTValueChecks`, `LinTShapeChecks`, `LinTFieldLoads`, `LinTElementLoads`, `LinTTypedLoads`, `LinTScopedLoads`, and 9 `test` blocks verifying check elimination and load forwarding across both scopes.
// How: Compares O1 `LinScope.Block` and O2 `LinScope.Extended` pass outputs stepped at budget 1 vs unstepped, verifying identical IR interpreter outcomes on boundary values.

import helios_ir

// Value checks: a dominated identical tag check, a Number check under an Int32 one, an Int32 check of a `BoxInt32`
// (removed), and an identical check in the merge that only one arm made (kept). Each check exits through its own
// frame state, so a check wrongly removed changes the Outcome even when a later check of its kind would exit.
const LinTValueChecks: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = CheckTag:- v0 #0x0 !Int32 @fs0
      v3 = TagTest:B v1 #0x0
      Branch v3 -> b1, b2
    b1 <- b0:
      v4 = CheckTag:- v0 #0x0 !Int32 @fs1
      v5 = CheckTag:- v0 #0x2 !Number @fs2
      v6 = CheckTag:- v1 #0x6 !Object @fs3
      Jump -> b3
    b2 <- b0:
      v7 = UnboxInt32:I32 v0
      v8 = BoxInt32:T v7
      v9 = CheckTag:- v8 #0x0 !Int32 @fs4
      Jump -> b3
    b3 <- b1, b2:
      v10 = CheckTag:- v1 #0x6 !Object @fs5
      Return v0
    fs0 = 0 4 - - [v0, v0, v0, v0, v1]
    fs1 = 0 5 - - [v0, v0, v0, v0, v1]
    fs2 = 0 6 - - [v0, v0, v0, v0, v1]
    fs3 = 0 7 - - [v0, v0, v0, v0, v1]
    fs4 = 0 8 - - [v0, v0, v0, v0, v1]
    fs5 = 0 9 - - [v0, v0, v0, v0, v1]
    """

test "L5-10 check elimination: a check dominated by an identical or implying one, or proved by its box, goes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for p in [LinTPass.ElimBlock, LinTPass.ElimExtended] {
        g := try LinTCheck(a, LinTValueChecks, [p][..], LinTNoCells)
        // v2, v6 and v10 stay: v10's twin v6 is on one arm only.
        Assert(LinTCount(&g, helios_ir.Op.CheckTag) == 3)
    }
}

test "L5-10 check elimination: a dominated identical checked op is replaced, operands in either order" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    src := """
        b0:
          v0 = Param:T #0x4
          v1 = Param:T #0x5
          v2 = UnboxInt32:I32 v0
          v3 = UnboxInt32:I32 v1
          v4 = Int32AddChecked:I32 v2, v3 !NoOverflow @fs0
          v5 = Int32AddChecked:I32 v3, v2 !NoOverflow @fs0
          v6 = Int32SubChecked:I32 v3, v2 !NoOverflow @fs0
          v7 = Int32SubChecked:I32 v2, v3 !NoOverflow @fs0
          v8 = Int32Sub:I32 v4, v5
          v9 = Int32Add:I32 v8, v6
          v10 = Int32Add:I32 v9, v7
          v11 = BoxInt32:T v10
          Return v11
        fs0 = 0 4 - - [v0, v0, v0, v0, v1]
        """
    g := try LinTCheck(a, src, [LinTPass.ElimBlock][..], LinTNoCells)
    // The commuted add goes; the two subtractions differ and stay.
    Assert(LinTCount(&g, helios_ir.Op.Int32AddChecked) == 1 && LinTCount(&g, helios_ir.Op.Int32SubChecked) == 2)
}

// Shape checks: one in b0, one under it in a single-predecessor arm (a superset: removed in the extended scope only),
// one after a call (kept: the call may transition the shape), and one in the merge (kept: one path crosses the call).
const LinTShapeChecks: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = UnboxIndex:X v0
      v3 = CheckShape:- v2 [5] !Shape @fs0
      v4 = TagTest:B v1 #0x0
      Branch v4 -> b1, b2
    b1 <- b0:
      v5 = CheckShape:- v2 [5, 6] !Shape @fs1
      v6 = CallRuntime:T v1 #0x3 %0xd {0xffffffffffffffff} @fs2
      v7 = CheckShape:- v2 [5] !Shape @fs3
      Jump -> b3
    b2 <- b0:
      Jump -> b3
    b3 <- b1, b2:
      v8 = CheckShape:- v2 [5] !Shape @fs4
      Return v0
    fs0 = 0 4 - - [v0, v0, v0, v0, v1]
    fs1 = 0 5 - - [v0, v0, v0, v0, v1]
    fs2 = 0 6 - - [v0, v0, v0, v0, v1]
    fs3 = 0 7 - - [v0, v0, v0, v0, v1]
    fs4 = 0 8 - - [v0, v0, v0, v0, v1]
    """

// Object 9's shape is 5.
LinTShape5(): [1]LinTCell {
    return [LinTCell(class: ModelClass.Header, a: 9, b: HeaderShape, value: 5)]
}

test "L7-06 redundant-check removal: memory checks across calls and merges, in both scopes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    cells := LinTShape5()
    block := try LinTCheck(a, LinTShapeChecks, [LinTPass.ElimBlock][..], cells[..])
    Assert(LinTCount(&block, helios_ir.Op.CheckShape) == 4)
    ext := try LinTCheck(a, LinTShapeChecks, [LinTPass.ElimExtended][..], cells[..])
    Assert(LinTCount(&ext, helios_ir.Op.CheckShape) == 3)
    // The kept ones are the first, the one after the call, and the merge's.
    o := try HtRunOn(a, &ext, [HtObj(9), HtW(1)][..])
    Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.Shape)
}

test "L7-06 redundant-check removal: a Check(Shape(s)) after the code's own store of shape s goes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    src := """
        b0:
          v0 = Param:T #0x4
          v1 = UnboxIndex:X v0
          v2 = ConstInt32:I32 #0x5
          v3 = StoreField:- v1, v2 #0x0 {0x1}
          v4 = StoreField:- v1, v0 #0x10 {0x2}
          v5 = CheckShape:- v1 [4, 5] !Shape @fs0
          v6 = StoreField:- v1, v2 #0x4 {0x1}
          v7 = CheckShape:- v1 [5] !Shape @fs0
          Return v0
        fs0 = 0 4 - - [v0, v0, v0, v0, v0]
        """
    for p in [LinTPass.ElimBlock, LinTPass.ElimExtended] {
        before := LinTParse(a, src)
        after := try LinTApply(a, src, [p][..])
        // The store of 5 at the shape offset proves the first check; a store into word 0 (the kind byte) ends it.
        Assert(LinTCount(&after, helios_ir.Op.CheckShape) == 1)
        // The model maps CheckShape and StoreField at offset 0 onto the same shape-id cell.
        Assert(try LinTSameFor(a, &before, &after, [HtObj(9)][..], LinTNoCells))
    }
}

// Field loads: forwarded from a load and across a call that writes no field class; a store through another object
// node of the class ends it; a store forwards to the load of its field; a call that may write everything ends it.
// Every load is stored, so the heaps compare the values.
const LinTFieldLoads: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = UnboxIndex:X v0
      v3 = UnboxIndex:X v1
      v4 = LoadField:T v2 #0x10 {0x1}
      v5 = LoadField:T v2 #0x10 {0x1}
      v6 = CallRuntime:T v1 #0x3 %0xd {0x100000000000000} @fs0
      v7 = LoadField:T v2 #0x10 {0x1}
      v8 = StoreField:- v3, v1 #0x10 {0x1}
      v9 = LoadField:T v2 #0x10 {0x1}
      v10 = StoreField:- v2, v0 #0x18 {0x4}
      v11 = LoadField:T v2 #0x18 {0x4}
      v12 = CallRuntime:T v1 #0x3 %0xd {0xffffffffffffffff} @fs0
      v13 = LoadField:T v2 #0x18 {0x4}
      v14 = StoreField:- v2, v4 #0x20 {0x8}
      v15 = StoreField:- v2, v5 #0x28 {0x8}
      v16 = StoreField:- v2, v7 #0x30 {0x8}
      v17 = StoreField:- v2, v9 #0x38 {0x8}
      v18 = StoreField:- v2, v11 #0x40 {0x8}
      v19 = StoreField:- v2, v13 #0x48 {0x8}
      Return v0
    fs0 = 0 4 - - [v0, v0, v0, v0, v1]
    """

test "L7-06 load forwarding: within an alias class, ended by an overlapping write or a call that may write it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for p in [LinTPass.ElimBlock, LinTPass.ElimExtended] {
        g := try LinTCheck(a, LinTFieldLoads, [p][..], LinTNoCells)
        // v5, v7 and v11 go; v4, v9 and v13 stay.
        Assert(LinTCount(&g, helios_ir.Op.LoadField) == 3)
    }
}

// Element and global loads: a store forwards to the load of its element or cell, and a load to a later load; a
// double stored into elements does not forward (the Double store replaces a NaN, so the load may read other
// bits); a call that may write everything ends them. Every load is stored, so the heaps compare the values.
const LinTElementLoads: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = UnboxIndex:X v0
      v3 = UnboxInt32:I32 v1
      v4 = StoreElement:- v2, v3, v1 #0x6 {0x4000000000}
      v5 = LoadElement:T v2, v3 #0x6 {0x4000000000}
      v6 = UnboxFloat64:F64 v1
      v7 = StoreElement:- v2, v3, v6 #0x2 {0x400000000}
      v8 = LoadElement:F64 v2, v3 #0x2 {0x400000000}
      v9 = LoadElement:F64 v2, v3 #0x2 {0x400000000}
      v10 = StoreGlobal:- v1 #0x3 {0x100000000000000}
      v11 = LoadGlobal:T #0x3 {0x100000000000000}
      v12 = CallRuntime:T v1 #0x3 %0xd {0xffffffffffffffff} @fs0
      v13 = LoadGlobal:T #0x3 {0x100000000000000}
      v14 = LoadElement:T v2, v3 #0x6 {0x4000000000}
      v15 = BoxFloat64:T v8
      v16 = BoxFloat64:T v9
      v17 = StoreField:- v2, v5 #0x20 {0x8}
      v18 = StoreField:- v2, v15 #0x28 {0x8}
      v19 = StoreField:- v2, v16 #0x30 {0x8}
      v20 = StoreField:- v2, v11 #0x38 {0x8}
      v21 = StoreField:- v2, v13 #0x40 {0x8}
      v22 = StoreField:- v2, v14 #0x48 {0x8}
      Return v0
    fs0 = 0 4 - - [v0, v0, v0, v0, v1]
    """

test "L7-06 load forwarding: elements and globals, a double into elements kept (01 E8), ended by a call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for p in [LinTPass.ElimBlock, LinTPass.ElimExtended] {
        g := try LinTCheck(a, LinTElementLoads, [p][..], LinTNoCells)
        // v5 (the stored v1), v9 (the load v8) and v11 (the stored global) go; v8, v13 and v14 stay.
        Assert(LinTCount(&g, helios_ir.Op.LoadElement) == 2 && LinTCount(&g, helios_ir.Op.LoadGlobal) == 1)
    }
}

// Typed-array loads: forwarded from a load with nothing between, never across an `Atomic` (of another
// typed class, even), a call that writes no typed-array class, or a `Poll`.
const LinTTypedLoads: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = UnboxInt32:I32 v0
      v3 = Int32ToWord64:W v2
      v4 = UnboxInt32:I32 v1
      v5 = Int32ToWord64:W v4
      v6 = LoadTypedArray:W v3, v5 #0xc {0x100000000000}
      v7 = LoadTypedArray:W v3, v5 #0xc {0x100000000000}
      v8 = Atomic:W v3, v5 #0x1 {0x200000000000}
      v9 = LoadTypedArray:W v3, v5 #0xc {0x100000000000}
      v10 = CallRuntime:T v1 #0x3 %0x0 {0x100000000000000} @fs0
      v11 = LoadTypedArray:W v3, v5 #0xc {0x100000000000}
      v12 = Poll:- {0x0} @fs0
      v13 = LoadTypedArray:W v3, v5 #0xc {0x100000000000}
      v14 = Word64Add:W v6, v7
      v15 = Word64Add:W v14, v9
      v16 = Word64Add:W v15, v11
      v17 = Word64Add:W v16, v13
      v18 = Word64ToInt32:I32 v17
      v19 = BoxInt32:T v18
      Return v19
    fs0 = 0 4 - - [v0, v0, v0, v0, v1]
    """

test "L7-06 L-275: a typed-array load is not forwarded across an Atomics node or a Call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for p in [LinTPass.ElimBlock, LinTPass.ElimExtended] {
        g := try LinTCheck(a, LinTTypedLoads, [p][..], LinTNoCells)
        // Only v7 goes. The model does not clobber memory at an `Atomic` or at a call that writes no typed class,
        // so the Outcome alone cannot show the rule: the count does.
        Assert(LinTCount(&g, helios_ir.Op.LoadTypedArray) == 4)
        ld := LinTFirst(&g, helios_ir.Op.Word64Add)
        Assert(g.Input(ld, 0) == g.Input(ld, 1))
    }
}

test "L7-06 load forwarding: a typed-array store of another element kind ends a typed-array load (one buffer)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    src := """
        b0:
          v0 = Param:T #0x4
          v1 = Param:T #0x5
          v2 = UnboxInt32:I32 v0
          v3 = Int32ToWord64:W v2
          v4 = UnboxInt32:I32 v1
          v5 = Int32ToWord64:W v4
          v6 = LoadTypedArray:W v3, v5 #0xc {0x100000000000}
          v7 = StoreTypedArray:- v3, v5, v5 #0xd {0x200000000000}
          v8 = LoadTypedArray:W v3, v5 #0xc {0x100000000000}
          v9 = Word64Add:W v6, v8
          v10 = Word64ToInt32:I32 v9
          v11 = BoxInt32:T v10
          Return v11
        fs0 = 0 4 - - [v0, v0, v0, v0, v1]
        """
    for p in [LinTPass.ElimBlock, LinTPass.ElimExtended] {
        // The model keys typed-array memory by (data, index) whatever the view's kind, so a forward shows here.
        g := try LinTCheck(a, src, [p][..], LinTNoCells)
        Assert(LinTCount(&g, helios_ir.Op.LoadTypedArray) == 2)
    }
}

// A load in b0, again in a single-predecessor arm (forwarded in the extended scope only), and in the merge after a
// store on the other arm (kept in both).
const LinTScopedLoads: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = UnboxIndex:X v0
      v3 = LoadField:T v2 #0x10 {0x1}
      v4 = TagTest:B v1 #0x0
      Branch v4 -> b1, b2
    b1 <- b0:
      v5 = LoadField:T v2 #0x10 {0x1}
      v6 = StoreField:- v2, v5 #0x20 {0x8}
      Jump -> b3
    b2 <- b0:
      v7 = StoreField:- v2, v1 #0x10 {0x1}
      Jump -> b3
    b3 <- b1, b2:
      v8 = LoadField:T v2 #0x10 {0x1}
      v9 = StoreField:- v2, v8 #0x28 {0x8}
      Return v3
    """

test "L7-06 load forwarding: O1 forwards within a block, O2 along single-predecessor edges, neither into a merge" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    block := try LinTCheck(a, LinTScopedLoads, [LinTPass.ElimBlock][..], LinTNoCells)
    Assert(LinTCount(&block, helios_ir.Op.LoadField) == 3)
    ext := try LinTCheck(a, LinTScopedLoads, [LinTPass.ElimExtended][..], LinTNoCells)
    Assert(LinTCount(&ext, helios_ir.Op.LoadField) == 2)
}
