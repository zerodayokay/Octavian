// Why: Helios's packed `push` writes past the length only after checking that %Array.prototype% and %Object.prototype%
// keep their shapes and hold no elements. A call in the same loop can give either one an indexed setter, so those
// checks (the `CheckShape` on the `LoadIntrinsic`, the `OffElements` load and its `CaseMiss` guard) must run on every
// iteration after the call, never once in the preheader, and the second of two pushes must not reuse the first's.
// What: A fake `LowSource` with a packed-push hint and three functions lowered through `HeliosO2BuildRun` (a loop
// calling `push` and another function, a loop calling only `push`, `push; call; push`), plus the checks' own nodes in
// text graphs run through `LoptLicm` and `LinRedundancy` with and without a call.
// How: After the full O2 pipeline, count the prototype checks and where they sit: inside the loop, never with
// `CheckKind.Hoist`, one set per push; the packed arm (a `StoreElement`) and its full-call fallback must be present, so
// the counts are about the code the hint selects. The two loops carry no register, so code motion could move the
// checks out of them and only the calls' effects stop it: these tests fail when `LoptEffectsOf` ignores calls. The
// straight-line function is a pin of the O2 output only: each push loads its intrinsics afresh and its join empties
// the memory table, so the second push keeps its checks even when both passes ignore calls. The text graphs show
// each pass's rule on the checks' own nodes: moved or reused when no call intervenes, kept when the fallback's call
// does.

import helios_ir
import layout
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cage
import oct_object.elements

// The native table base the fake source reports: any value leaving room for the `push` ordinal above it.
const LpgNativeBase: u32 = 4096
// Shape ids of the pushed array and the two prototypes in the fake hint.
const LpgArrayShape: u32 = 41
const LpgArrayProtoShape: u32 = 42
const LpgObjectProtoShape: u32 = 43
// The prototypes each packed push checks (%Array.prototype% and %Object.prototype%).
const LpgProtosPerPush: int = 2
// The pushes of the straight-line function.
const LpgStraightPushes: int = 2

// Lowers with generated rows, and a packed-push hint for an ordinary array shape.
struct LpgSource {
    stub: LowStubSource
}

impl LowSource for LpgSource {
    Rows(&self, op: ops.Op): ?LowRows {
        return self.stub.Rows(op)
    }

    Record(&self, kind: u8, index: u32): ic.StubRecord {
        return self.stub.Record(kind, index)
    }

    Exotic(&self, sh: u32): bool {
        return sh != LpgArrayShape
    }

    NativeBase(&self): u32 {
        return LpgNativeBase
    }

    HostFast(&self, target: u32): ?LowHostFast {
        return self.stub.HostFast(target)
    }

    HostEntry(&self, entry: u32): ?LowHostFast {
        return self.stub.HostEntry(entry)
    }

    RayPropSite(&self, fn_index: u32, pc: u32, key_atom: u32): ?ic.PropIcSite {
        return self.stub.RayPropSite(fn_index, pc, key_atom)
    }

    RayKeyedSite(&self, fn_index: u32, pc: u32): ?ic.KeyedIcSite {
        return self.stub.RayKeyedSite(fn_index, pc)
    }

    PackedPushSite(&self): ?ic.PackedPush {
        return some(ic.PackedPush(
            realm_id: 0,
            sid: LpgArrayShape,
            array_proto: LpgArrayProtoShape,
            object_proto: LpgObjectProtoShape,
            kind: elements.KindPackedInt32,
        ))
    }

    GlobalInfo(&self, fn_index: u32, pc: u32, key_atom: u32): ?LowGlobalInfo {
        return self.stub.GlobalInfo(fn_index, pc, key_atom)
    }

    ShapeKind(&self, shape_id: u32): LowShapeKind {
        if shape_id == LpgArrayShape {
            return LowShapeKind.Array
        }
        return self.stub.ShapeKind(shape_id)
    }

    ObjectBoilerplateShape(&self, blueprint_shape: u32): ?u32 {
        return self.stub.ObjectBoilerplateShape(blueprint_shape)
    }

    ViewLength(&self, key_atom: u32, entry: &ic.PropIcEntry): ?LowViewLength {
        return self.stub.ViewLength(key_atom, entry)
    }

    BrandAccessor(&self, fn_index: u32, pc: u32): ?LowBrandAccessor {
        return self.stub.BrandAccessor(fn_index, pc)
    }

    JsFastTarget(&self, target: u32): ?LowJsFast {
        return self.stub.JsFastTarget(target)
    }

    AtomicsFeedback(&self, fn_index: u32, pc: u32): ?LowAtomicsInfo {
        return self.stub.AtomicsFeedback(fn_index, pc)
    }

    PublicAtom(&self, atom_id: u32): ?u32 {
        return self.stub.PublicAtom(atom_id)
    }

    DataBufferFeedback(&self, fn_index: u32, pc: u32): ?LowDataBufferInfo {
        return self.stub.DataBufferFeedback(fn_index, pc)
    }

    IsSharedArrayBufferShape(&self, shape_id: u32): bool {
        return self.stub.IsSharedArrayBufferShape(shape_id)
    }

    IsArrayBufferShape(&self, shape_id: u32): bool {
        return self.stub.IsArrayBufferShape(shape_id)
    }

    ClosureDesc(&self, child_fn_index: u32): ?LowClosureDesc from self {
        return self.stub.ClosureDesc(child_fn_index)
    }

    AddInlineProtoCell(&self, shape_id: u32, key_atom: u32): u32 {
        return self.stub.AddInlineProtoCell(shape_id, key_atom)
    }

    WasmInlineSite(&self, fn_index: u32, pc: u32): ?LowWasmInlineBody {
        return self.stub.WasmInlineSite(fn_index, pc)
    }
}

plain view struct LpgLowering {
    a: &Arena
    src: LpgSource
}

impl BuildLowering for LpgLowering {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        var low := LowSpectrum[LpgSource].New(self.a, self.src)
        return try low.Lower(b, g, cells, ins)
    }
}

// The function `push` resolves to, as the call-site feedback names it.
LpgPushTarget(): u32 {
    return LowFnIndexOf(LpgNativeBase, LowBuiltinOrdinals().push)
}

// A call site's profile: `push` when `push`, else a site that ran with no single target.
LpgCallProfile(push: bool): SiteProfile {
    var p := BuildEmptyProfile()
    p.types = sem.FbAny
    if push {
        p.ntargets = 1
        p.targets[0] = LpgPushTarget()
    }
    return p
}

// Parameters of both functions (`arr`, `push`, `other`, and `n` or `v`).
const LpgParams: u16 = 4
// Slots the two functions allocate, in order (`AllocSlot` numbers them from zero).
const LpgLoopSlots: int = 4
const LpgStraightSlots: int = 3

// Compiles `rec` into `g` through the O2 pipeline with the fake source and `profs`; true when the pipeline finished.
LpgCompile(a: &Arena, g: mut helios_ir.Graph, rec: &lumen.CodeRecord, profs: []SiteProfile): layout.CompileError!bool {
    input := CompileInput(rec: rec, profiles: profs)
    low := LpgLowering(a: a, src: LpgSource(stub: LowStubSource(unused: 0)))
    callees := O12aCallees.Empty()
    p := try HeliosO2BuildRun(a, g, &input, low, &callees, PipelineNoCells(unused: 0), PipelineNoPeaLayout(unused: 0), helios_ir.Abi.Win64, PipelineLimits.O2(), 1, 0, DefaultStepBudget)
    return p.IsDone()
}

// `function f(arr, push, other, n) { const v = 0; while (v < n) { push.call(arr, v); if CALL other.call(arr, v) } }`
// as one `Call` per method (r1 arr, r2 push, r3 other, r4 n; r5 v) emitted into `cb`, a builder of four parameters;
// its `LpgLoopSlots` profiles written to `profs`. The loop carries no register, so the state of its back-edge poll
// names only values from before the loop: loop-invariant code motion can rebuild it at the entry and would move the
// prototype checks there but for what the loop's calls may do. (A counted loop's poll names the next `i`, so no check
// moves out of it whatever the calls do.)
LpgLoop(cb: mut lumen.CodeBuilder, call: bool, profs: mut []SiteProfile): lumen.LumenError!void {
    cb.SetRegisters(8, 8)
    sl_lt := try cb.AllocSlot(sem.SlotKind.Compare)
    sl_push := try cb.AllocSlot(sem.SlotKind.Call)
    sl_other := try cb.AllocSlot(sem.SlotKind.Call)
    sl_lp := try cb.AllocSlot(sem.SlotKind.Loop)
    head := try cb.NewLabel()
    exit := try cb.NewLabel()
    _ = try cb.Emit(ops.Op.LdInt, &[lumen.OpReg(5), lumen.OpImm(0)])
    try cb.BindLabel(head)
    _ = try cb.Emit(ops.Op.Lt, &[lumen.OpReg(6), lumen.OpReg(5), lumen.OpReg(4), lumen.OpSlot(sl_lt)])
    _ = try cb.EmitCondJump(ops.Op.JmpFalse, 6, exit)
    _ = try cb.Emit(ops.Op.Call, &[lumen.OpReg(7), lumen.OpReg(2), lumen.OpReg(1), lumen.OpRegRun(5, 1), lumen.OpSlot(sl_push)])
    if call {
        _ = try cb.Emit(ops.Op.Call, &[lumen.OpReg(7), lumen.OpReg(3), lumen.OpReg(1), lumen.OpRegRun(5, 1), lumen.OpSlot(sl_other)])
    }
    _ = try cb.EmitLoop(head, sl_lp)
    try cb.BindLabel(exit)
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(1)])
    for sl in [sl_lt, sl_lp] {
        profs[int(sl)] = BuildEmptyProfile()
        profs[int(sl)].types = sem.FbInt32
    }
    profs[int(sl_push)] = LpgCallProfile(true)
    profs[int(sl_other)] = LpgCallProfile(false)
}

// `function f(arr, push, other, v) { push.call(arr, v); other.call(arr, v); return push.call(arr, v) }` emitted
// into `cb`, a builder of four parameters; its `LpgStraightSlots` profiles written to `profs`.
LpgStraight(cb: mut lumen.CodeBuilder, profs: mut []SiteProfile): lumen.LumenError!void {
    cb.SetRegisters(8, 8)
    sl_first := try cb.AllocSlot(sem.SlotKind.Call)
    sl_other := try cb.AllocSlot(sem.SlotKind.Call)
    sl_second := try cb.AllocSlot(sem.SlotKind.Call)
    _ = try cb.Emit(ops.Op.Call, &[lumen.OpReg(5), lumen.OpReg(2), lumen.OpReg(1), lumen.OpRegRun(4, 1), lumen.OpSlot(sl_first)])
    _ = try cb.Emit(ops.Op.Call, &[lumen.OpReg(6), lumen.OpReg(3), lumen.OpReg(1), lumen.OpRegRun(4, 1), lumen.OpSlot(sl_other)])
    _ = try cb.Emit(ops.Op.Call, &[lumen.OpReg(7), lumen.OpReg(2), lumen.OpReg(1), lumen.OpRegRun(4, 1), lumen.OpSlot(sl_second)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(7)])
    profs[int(sl_first)] = LpgCallProfile(true)
    profs[int(sl_other)] = LpgCallProfile(false)
    profs[int(sl_second)] = LpgCallProfile(true)
}

// What the compiled graph holds of the packed pushes' prototype checks.
struct LpgCount {
    // `CheckShape`s of an object from `LoadIntrinsic`, and how many sit in a loop.
    shapes: int
    shapes_in_loop: int
    // `OffElements` loads of such an object, and how many sit in a loop.
    stores: int
    stores_in_loop: int
    // `CaseMiss` guards that such a store is zero, and how many sit in a loop.
    empties: int
    empties_in_loop: int
    // Any of the above moved to a preheader by loop-invariant code motion.
    hoisted: int
    // The packed arm's element stores, the fallback's full `push` calls, and other calls that may run script.
    element_stores: int
    push_calls: int
    script_calls: int
}

// True when `n` is an object read from an intrinsic (`UnboxIndex(LoadIntrinsic)`).
LpgIsIntrinsicObject(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    if n == helios_ir.NoNode || g.IsDead(n) || g.Op(n) != helios_ir.Op.UnboxIndex || g.InputCount(n) != 1 {
        return false
    }
    p := g.Input(n, 0)
    return p != helios_ir.NoNode && !g.IsDead(p) && g.Op(p) == helios_ir.Op.LoadIntrinsic
}

// True when `n` is the `OffElements` load of an intrinsic object.
LpgIsPrototypeStore(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    return n != helios_ir.NoNode && !g.IsDead(n) && g.Op(n) == helios_ir.Op.LoadField && g.NodeAt(n).imm == cage.OffElements &&
        g.InputCount(n) == 1 && LpgIsIntrinsicObject(g, g.Input(n, 0))
}

// True when guard `n` tests that a prototype's store is zero (`Word64Eq(Index32ToWord64(store), 0)`).
LpgIsEmptyGuard(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    if g.Op(n) != helios_ir.Op.Guard || g.InputCount(n) != 1 {
        return false
    }
    eq := g.Input(n, 0)
    if eq == helios_ir.NoNode || g.IsDead(eq) || g.Op(eq) != helios_ir.Op.Word64Eq {
        return false
    }
    for k in 0..g.InputCount(eq) {
        w := g.Input(eq, k)
        if w != helios_ir.NoNode && !g.IsDead(w) && g.Op(w) == helios_ir.Op.Index32ToWord64 && LpgIsPrototypeStore(g, g.Input(w, 0)) {
            return true
        }
    }
    return false
}

LpgCountOf(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LpgCount {
    facts := try LoptFacts.Build(a, g)
    var c := LpgCount(
        shapes: 0, shapes_in_loop: 0, stores: 0, stores_in_loop: 0, empties: 0, empties_in_loop: 0, hoisted: 0,
        element_stores: 0, push_calls: 0, script_calls: 0,
    )
    push_imm := LowHostEntryBit | u64(LowHostBuiltinDirect)
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) {
            continue
        }
        nd := g.NodeAt(n)
        in_loop := facts.tree.DepthOf(nd.block) > 0
        var mine := false
        if nd.op == helios_ir.Op.CheckShape && LpgIsIntrinsicObject(g, g.Input(n, 0)) {
            mine = true
            c.shapes += 1
            if in_loop { c.shapes_in_loop += 1 }
        } else if LpgIsPrototypeStore(g, n) {
            mine = true
            c.stores += 1
            if in_loop { c.stores_in_loop += 1 }
        } else if LpgIsEmptyGuard(g, n) {
            mine = true
            c.empties += 1
            if in_loop { c.empties_in_loop += 1 }
        } else if nd.op == helios_ir.Op.StoreElement {
            c.element_stores += 1
        } else if nd.op == helios_ir.Op.CallFast && nd.imm == push_imm {
            c.push_calls += 1
        } else if nd.effect == helios_ir.Effect.Call && nd.op != helios_ir.Op.Poll && (nd.flags & helios_ir.CallMayRunScript) != 0 {
            c.script_calls += 1
        }
        if mine && nd.effect == helios_ir.Effect.Check && nd.check == helios_ir.CheckKind.Hoist {
            c.hoisted += 1
        }
    }
    return c
}

test "Helios O2 keeps a packed push's prototype checks inside a loop that also calls a function" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    Assert(LpgPushTarget() != LowNoOrdinal)
    var profs := a.Slice[SiteProfile](LpgLoopSlots) else { fail layout.CompileError.Internal() }
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, LpgParams)
    try LpgLoop(mut cb, true, profs)
    rec := try cb.Build()
    var g := helios_ir.Graph.New(a)
    Assert(try LpgCompile(a, mut g, &rec, profs[..]))
    c := try LpgCountOf(a, &g)
    // The hint selected the packed arm, its full-call fallback, and the other call stayed a call that may run script.
    Assert(c.element_stores >= 1 && c.push_calls >= 1 && c.script_calls >= 1)
    // Both prototypes are checked in the loop, after the call of the previous iteration, and nothing was hoisted.
    Assert(c.shapes_in_loop >= LpgProtosPerPush && c.stores_in_loop >= LpgProtosPerPush && c.empties_in_loop >= LpgProtosPerPush)
    Assert(c.hoisted == 0)
}

test "Helios O2 keeps a packed push's prototype checks inside a loop whose only call is push's own fallback" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var profs := a.Slice[SiteProfile](LpgLoopSlots) else { fail layout.CompileError.Internal() }
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, LpgParams)
    try LpgLoop(mut cb, false, profs)
    rec := try cb.Build()
    var g := helios_ir.Graph.New(a)
    Assert(try LpgCompile(a, mut g, &rec, profs[..]))
    c := try LpgCountOf(a, &g)
    // The fallback is a call that may run script (a setter, a proxy trap); with it in the loop the checks stay.
    Assert(c.element_stores >= 1 && c.push_calls >= 1 && c.script_calls == 0)
    Assert(c.shapes_in_loop >= LpgProtosPerPush && c.stores_in_loop >= LpgProtosPerPush && c.empties_in_loop >= LpgProtosPerPush)
    Assert(c.hoisted == 0)
}

test "Helios O2 output keeps a full set of prototype checks for each of two pushes around a call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var profs := a.Slice[SiteProfile](LpgStraightSlots) else { fail layout.CompileError.Internal() }
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, LpgParams)
    try LpgStraight(mut cb, profs)
    rec := try cb.Build()
    var g := helios_ir.Graph.New(a)
    Assert(try LpgCompile(a, mut g, &rec, profs[..]))
    c := try LpgCountOf(a, &g)
    want := LpgStraightPushes * LpgProtosPerPush
    Assert(c.element_stores >= LpgStraightPushes && c.push_calls >= LpgStraightPushes && c.script_calls >= 1)
    // Every check and load of the second push is still there. A structural pin: see the file comment.
    Assert(c.shapes == want && c.stores == want && c.empties == want)
    Assert(c.hoisted == 0)
}

// `for (i = 0; i < n; i++) { BODY; <one prototype's emptiness check> }`, the nodes `LowEmptyPrototype` emits:
// the intrinsic, its shape check, its `OffElements` load and the `CaseMiss` guard that the load is zero.
const LpgMotionText: str = """
    b0:
      v0 = Param:T #0x4
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v30 = Poll:- {0x0} @fs1
      BODY
      v40 = LoadIntrinsic:T #0x4 {0x0}
      v41 = UnboxIndex:X v40
      v42 = CheckShape:- v41 [0x2a] !Shape @fs0
      v43 = LoadField:X v41 #0x8 {0x4}
      v44 = Index32ToWord64:W v43
      v45 = ConstWord64:W
      v46 = Word64Eq:B v45, v44
      v47 = Guard:- v46 !CaseMiss @fs0
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0, v7]
    fs1 = 0 2 - - [v0, v0, v0, v0, v7]
    """

// The push fallback's call: `CallFast` of the direct builtin entry, which may collect, throw and run script.
const LpgFallbackCall: str = "v50 = CallFast:T v0, v0, v0 #0x800000001b000001 %0x7 @fs0"

test "loop-invariant code motion hoists a prototype's shape check only from a loop with no call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // Control: with nothing in the loop that may change a shape, the check runs once, before the loop.
    var plain := RngParse(a, try LpgMotionText.Replace(a, "BODY", "// none"))
    _ = try LoptRunLicm(a, mut plain, DefaultStepBudget)
    free := RngFind(&plain, helios_ir.Op.CheckShape, 0)
    Assert(plain.NodeAt(free).block == 0 && plain.NodeAt(free).check == helios_ir.CheckKind.Hoist)
    // A call that may run script writes every location and the header: the check, the load and the guard stay.
    var called := RngParse(a, try LpgMotionText.Replace(a, "BODY", LpgFallbackCall))
    _ = try LoptRunLicm(a, mut called, DefaultStepBudget)
    kept := RngFind(&called, helios_ir.Op.CheckShape, 0)
    Assert(called.NodeAt(kept).block == 2 && called.NodeAt(kept).check == helios_ir.CheckKind.Shape)
    Assert(LoptBlockOf(&called, helios_ir.Op.LoadField) == 2 && LoptBlockOf(&called, helios_ir.Op.Guard) == 2)
}

// Two emptiness checks of one prototype object in one block, CALL between them: the second set names the same object
// node, the case most open to reuse.
const LpgTwiceText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = LoadIntrinsic:T #0x4 {0x0}
      v2 = UnboxIndex:X v1
      v3 = CheckShape:- v2 [0x2a] !Shape @fs0
      v4 = LoadField:X v2 #0x8 {0x4}
      v5 = Index32ToWord64:W v4
      v6 = ConstWord64:W
      v7 = Word64Eq:B v6, v5
      v8 = Guard:- v7 !CaseMiss @fs0
      CALL
      v13 = CheckShape:- v2 [0x2a] !Shape @fs0
      v14 = LoadField:X v2 #0x8 {0x4}
      v15 = Index32ToWord64:W v14
      v16 = Word64Eq:B v6, v15
      v17 = Guard:- v16 !CaseMiss @fs0
      Return v0
    fs0 = 0 4 - - [v0, v0, v0, v0]
    """

test "redundancy removal reuses a prototype's checks only when no call separates them" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // Control: the second shape check repeats the first and goes, and the second load reads the first's value.
    var plain := RngParse(a, try LpgTwiceText.Replace(a, "CALL", "// none"))
    var p1 := try LinRedundancy.New(a, &plain, LinScope.Extended)
    _ = try RunStepped(mut p1, mut plain, DefaultStepBudget)
    Assert(W4bCountOp(&plain, helios_ir.Op.CheckShape) == 1 && W4bCountOp(&plain, helios_ir.Op.LoadField) == 1)
    // The call kills every shape fact and, writing every location, the load: the second set stays.
    var called := RngParse(a, try LpgTwiceText.Replace(a, "CALL", LpgFallbackCall))
    var p2 := try LinRedundancy.New(a, &called, LinScope.Extended)
    _ = try RunStepped(mut p2, mut called, DefaultStepBudget)
    Assert(W4bCountOp(&called, helios_ir.Op.CheckShape) == 2 && W4bCountOp(&called, helios_ir.Op.Guard) == 2)
    Assert(W4bCountOp(&called, helios_ir.Op.LoadField) == 2)
}
