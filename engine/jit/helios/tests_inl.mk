// Why: Function inlining must preserve callee semantics, chain caller/callee frame states, handle missing or extra arguments, propagate validity-cell dependencies, and match when stepped.
// What: `InlTestCells`, `InlTestLowering`, `InlTestFn`, `InlTestTable`, `InlBuild`, `InlBoundary`, and 5 `test` blocks covering arithmetic inlining, frame-state chaining, argument counts, `deps` joining, and budget-1 stepping.
// How: Uses a minimal `BuildLowering` and `InlineCallees` harness over synthetic `CodeRecord` functions, checking IR interpreter outcomes across boundary inputs and frame-state structure.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word
import std.math

// A fake of the validity cells: the realm cell `held` holds.
struct InlTestCells {
    held: u32
}

impl ValidityCells for InlTestCells {
    Holds(&self, cell: Assumption): bool {
        return !cell.cluster && cell.cell == self.held
    }
}

// A minimal test lowering of int32 arithmetic: `LdInt` a constant; `Add` and `AddImm`
// `Int32` guards, unboxes, a wrapping add and a box; `LdUndef` `undefined`, first assuming cell `cell` when it is
// not `BuildNoCell` (so a frame gets `deps`); `LdCallee` the builder's callee header node (matching production `LoadCallee`
// step); anything else the stub's generic call.
struct InlTestLowering {
    cell: u32
}

// The register operand `k` of `ins`.
InlReg(ins: &lumen.DecodedInstr, k: int): int {
    return int(ins.operands[k].val)
}

// `v` behind an `Int32` guard, unboxed.
InlTestInt[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, v: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    s := SpecGuard(helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, v, u64(u8(helios_ir.TagKind.Int32)))
    _ = try b.Speculate(g, cells, &s)
    return try g.Add(b.Block(), helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [v][..])
}

// Writes the boxed int32 sum of `x` and `y` to register `d`.
InlTestSum(b: mut Builder, g: mut helios_ir.Graph, d: int, x: helios_ir.NodeId, y: helios_ir.NodeId): layout.CompileError!void {
    s := try g.Add(b.Block(), helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [x, y][..])
    try b.SetReg(d, try g.Add(b.Block(), helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [s][..]))
}

impl BuildLowering for InlTestLowering {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        return try InlTestLower(self.cell, b, g, cells, ins)
    }
}

// The test lowering of `ins`, assuming `cell` at a `LdUndef`.
InlTestLower[V: ValidityCells](cell: u32, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
    blk := b.Block()
    match ins.op {
        ops.Op.LdInt {
            c := try g.AddImm(blk, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(Trunc[i32](ins.operands[1].val)), helios_ir.NoInputs)
            try b.SetReg(InlReg(ins, 0), c)
        }
        ops.Op.Add {
            x := try InlTestInt(b, g, cells, try b.Reg(InlReg(ins, 1)))
            y := try InlTestInt(b, g, cells, try b.Reg(InlReg(ins, 2)))
            try InlTestSum(b, g, InlReg(ins, 0), x, y)
        }
        ops.Op.AddImm {
            x := try InlTestInt(b, g, cells, try b.Reg(InlReg(ins, 1)))
            y := try g.AddImm(b.Block(), helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, Trunc[u64](ins.operands[2].val) & 0xFFFF_FFFF, helios_ir.NoInputs)
            try InlTestSum(b, g, InlReg(ins, 0), x, y)
        }
        ops.Op.LdUndef {
            if cell != BuildNoCell {
                var s := SpecGuard(helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, helios_ir.NoNode, 0)
                s.cell = Assumption(cluster: false, cell: cell)
                _ = try b.Speculate(g, cells, &s)
            }
            c := try g.AddImm(blk, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
            try b.SetReg(InlReg(ins, 0), c)
        }
        ops.Op.LdCallee {
            try b.SetReg(InlReg(ins, 0), b.callee)
        }
        _ {
            return try BldLowerGeneric(b, g, ins)
        }
    }
    return helios_ir.NoNode
}

// One callee of the fake code table.
struct InlTestFn {
    index: u32
    rec: &lumen.CodeRecord
    profiles: []SiteProfile
    has_feedback: bool
    rest: bool
    no_debug: u32
}

// The fake code table: up to two callees.
struct InlTestTable {
    fns: []InlTestFn
}

impl InlineCallees for InlTestTable {
    Callee(&self, fn_index: u32): ?InlineCallee from self {
        for f in self.fns {
            if f.index == fn_index {
                return some(InlineCallee(input: CompileInput(rec: f.rec, profiles: f.profiles), has_feedback: f.has_feedback, rest: f.rest, no_debug: f.no_debug, closure_shape: NoFunctionShape))
            }
        }
        return none
    }
}

// `n` profiles that saw int32s.
InlTestProfiles(a: &Arena, n: int): layout.CompileError!mut []SiteProfile from a {
    var p := a.Slice[SiteProfile](n) else { fail layout.CompileError.Internal() }
    for i in 0..n {
        p[i] = BuildEmptyProfile()
        p[i].types = sem.FbInt32
    }
    return p
}

// A call site's profile naming `targets` (one to four).
InlTestCallProfile(targets: []u32): SiteProfile {
    var p := BuildEmptyProfile()
    p.ntargets = Trunc[u8](targets.Len())
    for i, t in targets {
        p.targets[i] = t
    }
    return p
}

/// The caller, A = 3 (r1 the callee's closure, r2 and r3 the arguments), R = 1:
/// `CallUndefThis r4, r1, (r2..r3 or r2 alone), f0; Return r4`.
InlEmitCaller(cb: mut lumen.CodeBuilder, argc: u32): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    s := try cb.AllocSlot(sem.SlotKind.Call)
    _ = try cb.Emit(ops.Op.CallUndefThis, [lumen.OpReg(4), lumen.OpReg(1), lumen.OpRegRun(2, argc), lumen.OpSlot(s)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(4)][..])
}

// The offset after the caller's call: its `Return`.
InlAfterCall(rec: &lumen.CodeRecord): u32 {
    ins := lumen.DecodeInstruction(rec.code.Items(), 0) else { return 0 }
    return ins.len
}

/// The callee of pure arithmetic, A = 2, R = 1: `Add r3, r1, r2, f0; AddImm r3, r3, 7, f1; Return r3`.
InlEmitAdd(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    s0 := try cb.AllocSlot(sem.SlotKind.Arith)
    s1 := try cb.AllocSlot(sem.SlotKind.Arith)
    _ = try cb.Emit(ops.Op.Add, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(s0)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(3), lumen.OpImm(7), lumen.OpSlot(s1)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
}

// The closure the tests call: an object of cage index 5.
const InlClosureIdx: u32 = 5

// The closure's value word.
InlClosure(): u64 {
    return word.EncodeObjectUnchecked(InlClosureIdx)
}

// A model whose closure has function index `fn_index` (in its header, which `CheckFunction` reads, and in its
// function-index field, which the polymorphic dispatch loads) in the model's realm.
InlModel(a: &Arena, fn_index: u64, field: u64): layout.CompileError!Model from a {
    var m := try Model.New(a, 11, 10_000)
    try m.Write(ModelClass.Header, u64(InlClosureIdx), HeaderFunction, helios_ir.LocSet.Empty(), fn_index)
    try m.Write(ModelClass.Header, u64(InlClosureIdx), HeaderRealm, helios_ir.LocSet.Empty(), ModelRealm)
    try m.Write(ModelClass.Field, u64(InlClosureIdx), 16, helios_ir.LocSet.Empty(), field)
    return m
}

// Builds `rec` (function index 1) with inlining under `limits`, callees `table`, the test lowering assuming `cell`,
// the test cells holding `held`, in steps of `budget`, into `g`.
InlBuild(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, table: &InlTestTable, limits: InlineLimits, cell: u32, held: u32, g: mut helios_ir.Graph, budget: int): layout.CompileError!InlinePass[InlTestLowering, InlTestTable, InlTestCells] from a, rec, profs, table {
    var b := Builder.New(a, CompileInput(rec: rec, profiles: profs), BuildFrame.Outer())
    try b.EnterDefault(g)
    var p := InlinePass.New(a, b, InlTestLowering(cell: cell), table, InlTestCells(held: held), limits, 1, 0)
    _ = try RunStepped(mut p, g, budget)
    return p
}

// Boundary inputs for an int32 add: the int32 edges (wrapping), then values that are not int32 words
// (a fraction, -0, NaN, an infinity, 2^31 and 2^53 as doubles).
InlBoundary(): [11]u64 {
    return [
        word.BoxInt32(0), word.BoxInt32(1), word.BoxInt32(-1), word.BoxInt32(2147483647), word.BoxInt32(-2147483648),
        word.Box(0.5), word.Box(-0.0), word.CanonicalNaN, word.Box(math.Inf), word.Box(2147483648.0), word.Box(9007199254740992.0),
    ]
}

test "L5-08 inlining: a callee of pure arithmetic gives its own result and its own exits, under the caller's frame" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 3)
    try InlEmitCaller(mut ccb, 2)
    caller := try ccb.Build()
    ret_pc := InlAfterCall(&caller)
    var gcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    try InlEmitAdd(mut gcb)
    callee := try gcb.Build()
    cprofs := try InlTestProfiles(&arena, 1)
    cprofs[0] = InlTestCallProfile([u32(7)][..])
    gprofs := try InlTestProfiles(&arena, 2)
    fns := [InlTestFn(index: 7, rec: &callee, profiles: gprofs[..], has_feedback: true, rest: false, no_debug: BuildNoCell)]
    table := InlTestTable(fns: fns[..])
    var g := helios_ir.Graph.New(&arena)
    p := try InlBuild(&arena, &caller, cprofs[..], &table, InlineLimitsO1(), BuildNoCell, BuildNoCell, mut g, DefaultStepBudget)
    // Inlined: no call is left, and one frame was made.
    Assert(BldCount(&g, helios_ir.Op.CallGeneric) == 0 && p.Frames().Len() == 1)
    // The callee alone, as the compiled function, on the same inputs.
    var g1 := helios_ir.Graph.New(&arena)
    var b1 := Builder.New(&arena, CompileInput(rec: &callee, profiles: gprofs[..]), BuildFrame.Outer())
    try b1.EnterDefault(mut g1)
    var p1 := BuildPass.New(&arena, b1, InlTestLowering(cell: BuildNoCell), InlTestCells(held: BuildNoCell), 0)
    _ = try RunStepped(mut p1, mut g1, DefaultStepBudget)
    xs := InlBoundary()
    for x in xs {
        for y in xs {
            var m1 := try InlModel(&arena, 7, 7)
            var m2 := try InlModel(&arena, 7, 7)
            own := try Run(&arena, &g1, [InlClosure(), word.Undefined, 2, word.Undefined, x, y][..], mut m1)
            got := try Run(&arena, &g, [word.EncodeObjectUnchecked(9), word.Undefined, 3, word.Undefined, InlClosure(), x, y][..], mut m2)
            Assert(own.kind == got.kind)
            if own.kind == OutcomeKind.Returned {
                Assert(own.value == got.value)
                continue
            }
            // An exit in the callee: its own frame (code 1), then the caller's after the call, the result pending.
            Assert(own.kind == OutcomeKind.Exited && got.check == own.check && got.frames.Len() == 2)
            inner := &got.frames[0]
            Assert(inner.code == 1 && inner.offset == own.frames[0].offset && inner.pending == helios_ir.NoReg)
            Assert(inner.values.Len() == own.frames[0].values.Len())
            for k in 0..inner.values.Len() {
                Assert(inner.values[k] == own.frames[0].values[k])
            }
            outer := &got.frames[1]
            Assert(outer.code == 0 && outer.offset == ret_pc && outer.pending == 4)
        }
    }
}

test "L5-08 inlining: the callee's frame state has the caller's at the call as parent, the destination pending" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 3)
    try InlEmitCaller(mut ccb, 2)
    caller := try ccb.Build()
    ret_pc := InlAfterCall(&caller)
    var gcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    try InlEmitAdd(mut gcb)
    callee := try gcb.Build()
    cprofs := try InlTestProfiles(&arena, 1)
    cprofs[0] = InlTestCallProfile([u32(7)][..])
    gprofs := try InlTestProfiles(&arena, 2)
    fns := [InlTestFn(index: 7, rec: &callee, profiles: gprofs[..], has_feedback: true, rest: false, no_debug: BuildNoCell)]
    table := InlTestTable(fns: fns[..])
    var g := helios_ir.Graph.New(&arena)
    p := try InlBuild(&arena, &caller, cprofs[..], &table, InlineLimitsO1(), BuildNoCell, BuildNoCell, mut g, DefaultStepBudget)
    // Every check of the callee: its state is code 1's, whose parent resumes the caller after the call into r4.
    var seen := 0
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(&g, n) || g.Op(n) != helios_ir.Op.CheckTag {
            continue
        }
        st := g.FrameStateAt(g.NodeAt(n).frame_state)
        Assert(st.code == 1 && st.parent != helios_ir.NoFrameState)
        ps := g.FrameStateAt(st.parent)
        Assert(ps.code == 0 && ps.offset == ret_pc && ps.pending == 4 && ps.parent == helios_ir.NoFrameState)
        // The caller's live registers at the call's continuation: none but the pending one; its header is its own.
        Assert(g.Op(g.FrameStateValue(st.parent, helios_ir.FsCallee)) == helios_ir.Op.Param)
        seen += 1
    }
    Assert(seen == 3)
    // The function and same-realm guards on the closure, before the frame (tested directly with seeded violations).
    Assert(BldCount(&g, helios_ir.Op.CheckFunction) == 1 && BldCount(&g, helios_ir.Op.CheckSameRealm) == 1)
    // One return: the join's phi was trivial, and the post-build cleanup sweep over every frame removed it.
    Assert(BldCount(&g, helios_ir.Op.Phi) == 0)
    f := p.Frames()[0]
    Assert(f.code == 1 && f.fn_index == 7 && g.Op(f.closure) == helios_ir.Op.Param && g.NodeAt(f.closure).imm == helios_ir.ParamArg0)
}

test "L5-08 inlining: missing arguments are undefined constants, the argument count the one passed" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 3)
    try InlEmitCaller(mut ccb, 1)
    caller := try ccb.Build()
    var gcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    try InlEmitAdd(mut gcb)
    callee := try gcb.Build()
    cprofs := try InlTestProfiles(&arena, 1)
    cprofs[0] = InlTestCallProfile([u32(7)][..])
    gprofs := try InlTestProfiles(&arena, 2)
    fns := [InlTestFn(index: 7, rec: &callee, profiles: gprofs[..], has_feedback: true, rest: false, no_debug: BuildNoCell)]
    table := InlTestTable(fns: fns[..])
    var g := helios_ir.Graph.New(&arena)
    _ = try InlBuild(&arena, &caller, cprofs[..], &table, InlineLimitsO1(), BuildNoCell, BuildNoCell, mut g, DefaultStepBudget)
    // The callee's `b` (r2) is `undefined`: its Int32 guard reads the constant, and the run exits there.
    var found := false
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(&g, n) || g.Op(n) != helios_ir.Op.CheckTag {
            continue
        }
        v := g.Input(n, 0)
        if g.Op(v) == helios_ir.Op.ConstTagged && g.NodeAt(v).imm == word.Undefined {
            found = true
            st := g.FrameStateAt(g.NodeAt(n).frame_state)
            argc := g.FrameStateValue(g.NodeAt(n).frame_state, helios_ir.FsArgc)
            Assert(st.code == 1 && g.Op(argc) == helios_ir.Op.ConstWord64 && g.NodeAt(argc).imm == 1)
        }
    }
    Assert(found)
    var m := try InlModel(&arena, 7, 7)
    o := try Run(&arena, &g, [word.EncodeObjectUnchecked(9), word.Undefined, 3, word.Undefined, InlClosure(), word.BoxInt32(4)][..], mut m)
    Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.Int32 && o.frames.Len() == 2)
    Assert(o.frames[0].values[BuildFsSlot(2)] == word.Undefined && o.frames[0].values[BuildFsSlot(1)] == word.BoxInt32(4))
}

/// A callee that assumes a cell: `LdUndef r2; Return r2`, A = 1, R = 1.
InlEmitAssume(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    _ = try cb.Emit(ops.Op.LdUndef, [lumen.OpReg(2)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
}

/// The caller of `InlEmitCaller` with its call made twice: `CallUndefThis r4, r1, (r2), f0; CallUndefThis r4, r1,
/// (r2), f1; Return r4`.
InlEmitCallTwice(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    s0 := try cb.AllocSlot(sem.SlotKind.Call)
    s1 := try cb.AllocSlot(sem.SlotKind.Call)
    _ = try cb.Emit(ops.Op.CallUndefThis, [lumen.OpReg(4), lumen.OpReg(1), lumen.OpRegRun(2, 1), lumen.OpSlot(s0)][..])
    _ = try cb.Emit(ops.Op.CallUndefThis, [lumen.OpReg(4), lumen.OpReg(1), lumen.OpRegRun(2, 1), lumen.OpSlot(s1)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(4)][..])
}

test "L5-08 inlining: the callee's deps join the caller's (J32)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 3)
    try InlEmitCallTwice(mut ccb)
    caller := try ccb.Build()
    var gcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitAssume(mut gcb)
    callee := try gcb.Build()
    cprofs := try InlTestProfiles(&arena, 2)
    cprofs[0] = InlTestCallProfile([u32(7)][..])
    cprofs[1] = InlTestCallProfile([u32(7)][..])
    gprofs := try InlTestProfiles(&arena, 0)
    fns := [InlTestFn(index: 7, rec: &callee, profiles: gprofs[..], has_feedback: true, rest: false, no_debug: 5)]
    table := InlTestTable(fns: fns[..])
    var g := helios_ir.Graph.New(&arena)
    p := try InlBuild(&arena, &caller, cprofs[..], &table, InlineLimitsO1(), 9, 9, mut g, DefaultStepBudget)
    // The caller assumes nothing (it has no LdUndef); the compile's deps hold the cell both copies of the callee
    // assumed and the callee's no-debug cell, each once.
    Assert(p.Frames().Len() == 2)
    deps := p.Deps()
    Assert(deps.Len() == 2 && !deps[0].cluster && deps[0].cell == 9 && deps[1].cluster && deps[1].cell == 5)
    var m := try InlModel(&arena, 7, 7)
    o := try Run(&arena, &g, [word.EncodeObjectUnchecked(9), word.Undefined, 3, word.Undefined, InlClosure(), word.BoxInt32(4)][..], mut m)
    Assert(o.kind == OutcomeKind.Returned && o.value == word.Undefined)
    // A closure of another function leaves by the Function guard, at the call, before the callee.
    var m2 := try InlModel(&arena, 8, 8)
    o2 := try Run(&arena, &g, [word.EncodeObjectUnchecked(9), word.Undefined, 3, word.Undefined, InlClosure(), word.BoxInt32(4)][..], mut m2)
    Assert(o2.kind == OutcomeKind.Exited && o2.check == helios_ir.CheckKind.Function && o2.frames.Len() == 1 && o2.frames[0].offset == 0)
}

test "L5-08 inlining: stepped with budget 1 equals unstepped" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 3)
    try InlEmitCaller(mut ccb, 2)
    caller := try ccb.Build()
    var gcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    try InlEmitAdd(mut gcb)
    callee := try gcb.Build()
    cprofs := try InlTestProfiles(&arena, 1)
    cprofs[0] = InlTestCallProfile([u32(7)][..])
    gprofs := try InlTestProfiles(&arena, 2)
    fns := [InlTestFn(index: 7, rec: &callee, profiles: gprofs[..], has_feedback: true, rest: false, no_debug: BuildNoCell)]
    table := InlTestTable(fns: fns[..])
    var g1 := helios_ir.Graph.New(&arena)
    var g2 := helios_ir.Graph.New(&arena)
    _ = try InlBuild(&arena, &caller, cprofs[..], &table, InlineLimitsO1(), BuildNoCell, BuildNoCell, mut g1, 1)
    _ = try InlBuild(&arena, &caller, cprofs[..], &table, InlineLimitsO1(), BuildNoCell, BuildNoCell, mut g2, 1 << 30)
    Assert(g1.NodeCount() == g2.NodeCount() && g1.BlockCount() == g2.BlockCount())
    for i in 0..g1.NodeCount() {
        n := Trunc[u32](i)
        x := g1.NodeAt(n)
        y := g2.NodeAt(n)
        Assert(x.op == y.op && x.imm == y.imm && x.block == y.block && x.frame_state == y.frame_state)
        Assert(helios_ir.IsLiveNode(&g1, n) == helios_ir.IsLiveNode(&g2, n) && g1.InputCount(n) == g2.InputCount(n))
        for k in 0..g1.InputCount(n) {
            Assert(g1.Input(n, k) == g2.Input(n, k))
        }
    }
}
