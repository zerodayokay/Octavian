// Why: Dead-store elimination (DSE) after escape analysis must drop overwritten stores on non-escaping or pre-escape objects while preserving stores observed by loads, exit captures, safepoints, or cross-block escapes.
// What: `PeaTDse`, `PeaTDseKept`, `PeaTDseEscapedBefore`, and 3 `test` blocks verifying store removal and preservation windows.
// How: Uses unmodeled shape 200 allocations so escape analysis leaves them intact, then checks DSE store counts and outcome equivalence.

import helios_ir

const PeaTDse: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0xc8
      v3 = StoreField:- v2, v0 #0x10 %0x2 {0x1}
      v4 = StoreField:- v2, v1 #0x10 {0x1}
      v5 = StoreField:- v2, v0 #0x18 %0x2 {0x1}
      v6 = CallRuntime:T v7 #0x3 %0x1 {0x2}
      v8 = StoreField:- v2, v1 #0x18 {0x1}
      Return v7
    floating:
      v7 = BoxIndex:T v2 #0x6
    """

test "L7-07 dead-store removal: a store overwritten before its object escapes goes; stores before and after the escape stay" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTDse)
    var g2 := try PeaTParse(a, PeaTDse)
    try DseRun(a, mut g2, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.StoreField) == 3)
    // Field 16 keeps only the overwriting store of argument 1, now the field's initializing store (BR4: no
    // safepoint since the allocation).
    var at16 := 0
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.StoreField && g2.NodeAt(n).imm == 0x10 {
            at16 += 1
            Assert(g2.NodeAt(g2.Input(n, 1)).imm == 5 && g2.NodeAt(n).flags == helios_ir.StoreInit)
        }
    }
    Assert(at16 == 1)
    Assert(try PeaTAgree(a, &g1, &g2))
    // Stepped one node at a time, the same graph.
    var g3 := try PeaTParse(a, PeaTDse)
    try DseRun(a, mut g3, 1)
    Assert(try PrintGraph(a, &g2) == try PrintGraph(a, &g3))
}

// What keeps the first store: a load of its field, an exit naming the object, a safepoint after an initializing
// store. Each block stores field 16 twice around one of them.
const PeaTDseKept: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0xc8
      v3 = StoreField:- v2, v0 #0x10 {0x1}
      v4 = LoadField:T v2 #0x10 {0x1}
      v5 = StoreField:- v2, v1 #0x10 {0x1}
      v6 = TagTest:B v1
      v7 = StoreField:- v2, v4 #0x18 {0x1}
      v8 = Guard:- v6 !Int32 @fs0
      v9 = StoreField:- v2, v0 #0x18 {0x1}
      v10 = AllocObject:X #0xc8
      v11 = StoreField:- v10, v0 #0x10 %0x2 {0x1}
      v12 = AllocCell:X v0
      v13 = StoreField:- v10, v1 #0x10 {0x1}
      Return v14
    floating:
      v14 = BoxIndex:T v2 #0x6
    fs0 = 0 2 - - [v0, v0, v0, v0, v14]
    """

test "L7-07 dead-store removal: a load, an exit's capture, or a safepoint after an initializing store keeps the store" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTDseKept)
    var g2 := try PeaTParse(a, PeaTDseKept)
    try DseRun(a, mut g2, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.StoreField) == 6)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// An object that escaped in an earlier block: a later block's two stores to one field both stay, since the call
// between may read the field through the escaped reference.
const PeaTDseEscapedBefore: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = AllocObject:X #0xc8
      v3 = CallRuntime:T v4 #0x3 %0x1 {0x2}
      Jump -> b1
    b1 <- b0:
      v5 = StoreField:- v2, v0 #0x10 {0x1}
      v6 = CallRuntime:T v0 #0x4 %0x1 {0x1}
      v7 = StoreField:- v2, v1 #0x10 {0x1}
      Return v0
    floating:
      v4 = BoxIndex:T v2 #0x6
    """

test "L7-07 dead-store removal: an object allocated or escaped in another block opens no window" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, PeaTDseEscapedBefore)
    var g2 := try PeaTParse(a, PeaTDseEscapedBefore)
    try DseRun(a, mut g2, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.StoreField) == 2)
    Assert(try PeaTAgree(a, &g1, &g2))
}
