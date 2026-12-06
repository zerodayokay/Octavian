// Why: Partial escape analysis (PEA) must scalar-replace non-escaping allocations, materialize objects before escapes/throws/calls, emit `RematObject`/`RematArguments` exit recipes, fold virtual identity checks, and follow shape transitions.
// What: 12 text-IR fixture constants (`PeaTNoEscape` through `PeaTThrown`) and 12 `test` blocks covering each escape kind and materialization rule.
// How: Runs PEA via the `tests_pea_harness.mk` comparison harness, checking both structural materialization counts/positions and object-identity-preserving interpreter equivalence.

import helios_ir

// No escape: two stores and a load of a fresh object; the load reads the stored value, nothing is allocated.
const PeaTNoEscape: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0x64
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      v4 = StoreField:- v2, v1 #0x18 %0x2 {0x1}
      v5 = LoadField:T v2 #0x18 {0x1}
      Return v5
    """

test "L7-07 escape analysis: an object that does not escape is scalar-replaced" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTNoEscape)
    g2 := try PeaTPass(a, PeaTNoEscape, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 0 && PeaTCount(&g2, helios_ir.Op.StoreField) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.LoadField) == 0)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// Escape by return; the first store to field 16 is overwritten before the escape, the store to 24 is not.
const PeaTReturned: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0x64
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      v4 = StoreField:- v2, v1 #0x18 %0x2 {0x1}
      v5 = StoreField:- v2, v1 #0x10 {0x1}
      Return v6
    floating:
      v6 = BoxIndex:T v2 #0x6
    """

test "L7-07 escape analysis: a returned object is materialized once, with initializing stores of its last values" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTReturned)
    g2 := try PeaTPass(a, PeaTReturned, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 1)
    // One store per field: the overwritten store went; both carry StoreInit (BR4: no safepoint since the allocation).
    Assert(PeaTCount(&g2, helios_ir.Op.StoreField) == 2)
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.StoreField {
            Assert(g2.NodeAt(n).flags == helios_ir.StoreInit)
            Assert(g2.NodeAt(n).imm != 0x10 || g2.Op(g2.Input(n, 1)) == helios_ir.Op.Param && g2.NodeAt(g2.Input(n, 1)).imm == 5)
        }
    }
    Assert(try PeaTAgree(a, &g1, &g2))
}

// Escape by a store into an object the code did not allocate (argument 0's).
const PeaTStoredAway: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = UnboxIndex:X v0
      v3 = AllocObject:X #0x66
      v4 = StoreField:- v3, v1 #0x10 %0x2 {0x1}
      v5 = StoreField:- v2, v6 #0x18 {0x1}
      v7 = LoadField:T v3 #0x10 {0x1}
      Return v7
    floating:
      v6 = BoxIndex:T v3 #0x6
    """

test "L7-07 escape analysis: a store into an object that is not virtual materializes the stored object" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTStoredAway)
    g2 := try PeaTPass(a, PeaTStoredAway, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 1 && PeaTCount(&g2, helios_ir.Op.StoreField) == 2)
    // After materialization the load reads the real object: it stays, on the materialized node.
    Assert(PeaTCount(&g2, helios_ir.Op.LoadField) == 1)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// Escape by a call that is not inlined; the store before the escape is kept (as the materialization's
// initializing store), the one overwritten before it is removed, and the store after it stays a real store.
const PeaTCalled: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      v4 = StoreField:- v2, v1 #0x10 {0x1}
      v5 = CallRuntime:T v6 #0x3 %0x1 {0x2}
      v7 = StoreField:- v2, v0 #0x10 {0x1}
      v8 = LoadField:T v2 #0x10 {0x1}
      Return v8
    floating:
      v6 = BoxIndex:T v2 #0x6
    """

test "L7-07 escape analysis: a call materializes its operand; a store before the escape is kept, an overwritten one goes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTCalled)
    g2 := try PeaTPass(a, PeaTCalled, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 1)
    // The initializing store of v1 (v3's value went: overwritten before the escape) and the store after the call.
    Assert(PeaTCount(&g2, helios_ir.Op.StoreField) == 2)
    var init := 0
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.StoreField && g2.NodeAt(n).flags == helios_ir.StoreInit {
            init += 1
            Assert(g2.NodeAt(g2.Input(n, 1)).imm == 5)
        }
    }
    Assert(init == 1)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// A guard's exit names the object: the exit keeps it virtual through a `RematObject` of its fields.
const PeaTGuardExit: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0x64
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      v4 = StoreField:- v2, v1 #0x18 %0x2 {0x1}
      v5 = TagTest:B v0
      v6 = Guard:- v5 !Int32 @fs0
      v7 = LoadField:T v2 #0x18 {0x1}
      Return v7
    floating:
      v8 = BoxIndex:T v2 #0x6
    fs0 = 0 4 - - [v0, v0, v0, v0, v8, v1]
    """

test "L7-08 escape analysis: an exit whose frame state names a virtual object names its RematObject recipe" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTGuardExit)
    g2 := try PeaTPass(a, PeaTGuardExit, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 0 && PeaTCount(&g2, helios_ir.Op.RematObject) == 1)
    // The recipe has the object's shape and one operand per field, the values stored.
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.RematObject {
            Assert(g2.NodeAt(n).imm == 100 && g2.InputCount(n) == 2)
            Assert(g2.NodeAt(g2.Input(n, 0)).imm == 4 && g2.NodeAt(g2.Input(n, 1)).imm == 5)
        }
    }
    // The boundary inputs include ones that exit (not an int32) and ones that return.
    Assert(try PeaTAgree(a, &g1, &g2))
}

// A call that may run script captures the object in its frame state: that is an escape. A call that may not keeps
// it virtual in its (lazy exit's) frame state.
const PeaTCaptured: str = """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x64
      v2 = StoreField:- v1, v0 #0x10 %0x2 {0x1}
      v3 = StoreField:- v1, v0 #0x18 %0x2 {0x1}
      v4 = CallRuntime:T v0 #0x3 %0x1 {0x2} @fs0
      v5 = CallRuntime:T v0 #0x4 %0x4 {0x2} @fs0
      v6 = LoadField:T v1 #0x10 {0x1}
      Return v6
    floating:
      v7 = BoxIndex:T v1 #0x6
    fs0 = 0 4 - - [v0, v0, v0, v0, v7]
    """

test "L7-07 escape analysis: capture by the frame state of a call that may run script materializes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTCaptured)
    g2 := try PeaTPass(a, PeaTCaptured, 1000)
    // The first call (may collect, runs no script) names a recipe; the second (may run script) makes it real.
    Assert(PeaTCount(&g2, helios_ir.Op.RematObject) == 1 && PeaTCount(&g2, helios_ir.Op.AllocObject) == 1)
    var calls := 0
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(&g2, n) || g2.Op(n) != helios_ir.Op.CallRuntime {
            continue
        }
        calls += 1
        d := g2.FrameStateValue(g2.NodeAt(n).frame_state, 4)
        if g2.NodeAt(n).imm == 3 {
            Assert(g2.Op(d) == helios_ir.Op.RematObject)
        } else {
            Assert(g2.Op(d) == helios_ir.Op.BoxIndex && g2.Op(g2.Input(d, 0)) == helios_ir.Op.AllocObject)
        }
    }
    Assert(calls == 2)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// Identity compares: an object with itself folds to 1, two virtual objects to 0, a virtual object and an argument
// to 0; the branch that reads them runs on constants and nothing is allocated.
const PeaTIdentity: str = """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x66
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v1, v0 #0x10 %0x2 {0x1}
      v4 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      Branch v7 -> b1, b4
    b1 <- b0:
      Branch v8 -> b4, b2
    b2 <- b1:
      Branch v9 -> b4, b3
    b3 <- b2:
      Return v0
    b4 <- b0, b1, b2:
      v10 = ConstTagged:T #0x1
      Return v10
    floating:
      v5 = BoxIndex:T v1 #0x6
      v6 = BoxIndex:T v2 #0x6
      v7 = TaggedEq:B v5, v5
      v11 = BitNot:B v7
      v8 = TaggedEq:B v5, v6
      v9 = TaggedEq:B v5, v0
    """

test "L7-07 escape analysis: identity compares of virtual objects fold, and agree with the interpreter's identity" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTIdentity)
    g2 := try PeaTPass(a, PeaTIdentity, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 0 && PeaTCount(&g2, helios_ir.Op.TaggedEq) == 0)
    // Every branch reads a constant.
    for b in 0..3 {
        t := g2.Terminator(Trunc[u32](b))
        Assert(g2.Op(g2.Input(t, 0)) == helios_ir.Op.ConstBit)
    }
    Assert(try PeaTAgree(a, &g1, &g2))
}

// A transition by a shape-word store: shape 100 moves to 101 and the new field is a slot like the others.
const PeaTTransition: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0x64
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      v4 = StoreField:- v2, v0 #0x18 %0x2 {0x1}
      v5 = ConstInt32:I32 #0x65
      v6 = StoreField:- v2, v5 {0x1}
      v7 = StoreField:- v2, v1 #0x20 {0x1}
      v8 = LoadField:T v2 #0x20 {0x1}
      v9 = CallRuntime:T v10 #0x3 %0x1 {0x2}
      Return v8
    floating:
      v10 = BoxIndex:T v2 #0x6
    """

test "L7-07 escape analysis: a shape-word store follows the transition table; the object is materialized in its new shape" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g2 := try PeaTPass(a, PeaTTransition, 1000)
    // The load read the slot; the call materialized one object of shape 101 with three initializing stores.
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 1 && PeaTCount(&g2, helios_ir.Op.StoreField) == 3)
    Assert(PeaTCount(&g2, helios_ir.Op.LoadField) == 0)
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.AllocObject {
            Assert(g2.NodeAt(n).imm == 101)
        }
    }
    // The original stores the new shape, while the materialized allocation is born in it.
    g1 := try PeaTParse(a, PeaTTransition)
    r1 := try PeaTRun(a, &g1, PeaTW(1), PeaTW(2))
    r2 := try PeaTRun(a, &g2, PeaTW(1), PeaTW(2))
    Assert(r1.o.kind == OutcomeKind.Returned && r1.o.Same(&r2.o))
}

// A constant-length array: its elements are slots, reached through its elements store at constant indexes.
const PeaTArray: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = ConstInt32:I32 #0x3
      v3 = AllocArray:X v2
      v4 = LoadField:X v3 #0x28 {0x2}
      v5 = ConstInt32:I32 #0x0
      v6 = ConstInt32:I32 #0x2
      v7 = StoreElement:- v4, v5, v0 %0x2 {0x100000000}
      v8 = StoreElement:- v4, v6, v1 %0x2 {0x100000000}
      v9 = LoadElement:T v4, v6 {0x100000000}
      Branch v10 -> b1, b2
    b1 <- b0:
      Return v9
    b2 <- b0:
      Return v11
    floating:
      v10 = TagTest:B v0
      v11 = BoxIndex:T v3 #0x6
    """

test "L7-07 escape analysis: an array of constant length is scalar-replaced, and materialized where it escapes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTArray)
    g2 := try PeaTPass(a, PeaTArray, 1000)
    // The load read slot 2; only the returning branch materializes the array, with its two written elements, which
    // share one load of its elements store.
    Assert(PeaTCount(&g2, helios_ir.Op.LoadElement) == 0 && PeaTCount(&g2, helios_ir.Op.AllocArray) == 1)
    Assert(PeaTCount(&g2, helios_ir.Op.StoreElement) == 2 && PeaTCount(&g2, helios_ir.Op.LoadField) == 1)
    t1 := g2.Terminator(1)
    Assert(g2.Op(g2.Input(t1, 0)) == helios_ir.Op.Param)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// An `arguments` object only an exit's frame state names stays virtual: the exit names `RematArguments`.
const PeaTArguments: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocArguments:X v0, v1
      v3 = TagTest:B v1
      v4 = Guard:- v3 !Int32 @fs0
      Return v0
    floating:
      v5 = BoxIndex:T v2 #0x6
    fs0 = 0 2 - - [v0, v0, v0, v0, v5]
    """

test "L7-08 escape analysis: an arguments object only an exit names is elided into a RematArguments recipe" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTArguments)
    g2 := try PeaTPass(a, PeaTArguments, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocArguments) == 0 && PeaTCount(&g2, helios_ir.Op.RematArguments) == 1)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// Two virtual objects in a cycle that an exit names: no recipe can express a cycle, so both are materialized
// before the exit, the second link taking the barrier (an allocation came between).
const PeaTCycle: str = """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x66
      v2 = AllocObject:X #0x66
      v3 = StoreField:- v1, v6 #0x10 %0x2 {0x1}
      v4 = StoreField:- v2, v5 #0x10 %0x2 {0x1}
      v7 = TagTest:B v0
      v8 = Guard:- v7 !Int32 @fs0
      Return v0
    floating:
      v5 = BoxIndex:T v1 #0x6
      v6 = BoxIndex:T v2 #0x6
    fs0 = 0 2 - - [v0, v0, v0, v0, v5]
    """

test "L7-08 escape analysis: a cycle of virtual objects an exit names is materialized, linked with a barrier" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTCycle)
    g2 := try PeaTPass(a, PeaTCycle, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 2 && PeaTCount(&g2, helios_ir.Op.RematObject) == 0)
    var init := 0
    var barrier := 0
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.StoreField {
            if g2.NodeAt(n).flags == helios_ir.StoreInit {
                init += 1
            } else if g2.NodeAt(n).flags == helios_ir.StoreBarrier {
                barrier += 1
            }
        }
    }
    Assert(init == 1 && barrier == 1)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// Escape by throw: a call that may throw takes the object; its sentinel result branches to the out-of-line block
// (`TERM` tested first), which returns the sentinel. The object is materialized before the call.
const PeaTThrown: str = """
    b0:
      v0 = Param:T #0x4
      v1 = AllocObject:X #0x66
      v2 = StoreField:- v1, v0 #0x10 %0x2 {0x1}
      v3 = CallRuntime:T v4 #0x5 %0x2 {0x2} @fs0
      Branch v5 -> b1, b4
    b1 <- b0:
      Branch v6 -> b2, b3
    b2 <- b1:
      ReturnSentinel #0x1
    b3 <- b1:
      ReturnSentinel #0x0
    b4 <- b0:
      Return v0
    floating:
      v4 = BoxIndex:T v1 #0x6
      v5 = TagTest:B v3 #0xc
      v6 = TagTest:B v3 #0xd
    fs0 = 0 2 - 0 [v0, v0, v0, v0, -]
    """

test "L7-07 escape analysis: an object passed to a call that may throw is materialized before it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTThrown)
    g2 := try PeaTPass(a, PeaTThrown, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 1 && PeaTCount(&g2, helios_ir.Op.StoreField) == 1)
    // BR4's recheck of the block (a materialization sits before the call) reads store flags only on stores: the
    // call's flags byte holds call flags, whose bit 1 (may throw) is `StoreInit`'s.
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.CallRuntime {
            Assert(g2.NodeAt(n).flags == helios_ir.CallMayThrow)
        }
    }
    Assert(try PeaTAgree(a, &g1, &g2))
}
