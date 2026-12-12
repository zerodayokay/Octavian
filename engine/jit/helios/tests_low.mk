// Why: Spectrum-to-Helios bytecode lowering must accurately transpile semantic definitions, branches, guard ledgers, fallbacks, conditional jumps, comparisons, allocations, and minus-zero checks.
// What: `LowFake`, `LowFakeOf`, `LowBuild`, `LowEmitBinary`, `LowProfile`, `LowRecordAdd`, `LowBuildAdd`, `LowFallsToGeneric`, `LowRecordJmpTrue`, `LowEmitJmpTrue`, and 11 `test` blocks.
// How: Verifies both the 58 production `SemData` rows and synthetic `LowFake` definitions, comparing lowered IR against interpreter outcomes on boundary inputs and budget-1 stepping.

import helios_ir
import layout
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word

test "Helios production lookup exposes all 58 generated Spectrum SemData rows" {
    var count := 0
    for op in ops.AllOps {
        rows := LowRowsFor(op)
        if r := rows {
            Assert(r.op == op && r.meta.opcode == ops.OpCode(op))
            Assert(r.cases.Len() > 0 && r.steps.Len() > 0 && r.nvals > 0)
            want_ic := match op {
                .GetNamed | .GetNamedOpt | .GetKeyed { ic.StubKindGet }
                .SetNamed | .SetKeyed { ic.StubKindSet }
                .HasKeyed { ic.StubKindHas }
                _ { LowNoIcKind }
            }
            Assert(r.ic_kind == want_ic)
            count += 1
        }
    }
    Assert(count == 58)
}

test "Helios generated AddImm preserves signed immediates, eager state, and fallback" (sys: &System) {
    a := sys.arena
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    slot := try cb.AllocSlot(sem.SlotKind.Arith)
    _ = try cb.Emit(ops.Op.AddImm, &[lumen.OpReg(1), lumen.OpReg(1), lumen.OpImm(-300), lumen.OpSlot(slot)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(1)])
    rec := try cb.Build()
    ret := lumen.DecodeInstruction(rec.code.Items(), 0).Must().len
    src := LowStubSource(unused: 0)
    min := word.BoxInt32(-2147483647 - 1)

    var ints := helios_ir.Graph.New(a)
    i32_profile := try LowProfile(a, sem.FbInt32, 0)
    _ = try LowBuild(a, &rec, i32_profile[..], src, BuildNoCell, mut ints, DefaultStepBudget)
    Assert(BldReturned(&(try BldRunOn(a, &ints, word.BoxInt32(7), 7)), word.BoxInt32(-293)))
    overflow := try BldRunOn(a, &ints, min, 7)
    Assert(BldExitedAt(&overflow, helios_ir.CheckKind.NoOverflow, 0, &[min]))
    wrong_tag := try BldRunOn(a, &ints, word.Undefined, 7)
    Assert(BldExitedAt(&wrong_tag, helios_ir.CheckKind.Int32, 0, &[word.Undefined]))

    var numbers := helios_ir.Graph.New(a)
    num_profile := try LowProfile(a, sem.FbInt32 | sem.FbDouble, 0)
    _ = try LowBuild(a, &rec, num_profile[..], src, BuildNoCell, mut numbers, DefaultStepBudget)
    Assert(BldReturned(&(try BldRunOn(a, &numbers, min, 7)), word.Box(-2147483948.0)))
    Assert(BldReturned(&(try BldRunOn(a, &numbers, word.Box(0.5), 7)), word.Box(-299.5)))
    miss := try BldRunOn(a, &numbers, word.Undefined, 7)
    Assert(BldExitedAt(&miss, helios_ir.CheckKind.CaseMiss, 0, &[word.Undefined]))

    var generic := helios_ir.Graph.New(a)
    other := try LowProfile(a, sem.FbAny, 0)
    _ = try LowBuild(a, &rec, other[..], src, BuildNoCell, mut generic, DefaultStepBudget)
    call := BldCallOf(&generic, ops.Op.AddImm)
    Assert(call != helios_ir.NoNode && BldCount(&generic, helios_ir.Op.CheckTag) == 0)
    fs := generic.FrameStateAt(generic.NodeAt(call).frame_state)
    Assert(fs.offset == ret && fs.pending == 1)
}

// A source of one operation's rows, an IC chain's records (by record index), one exotic shape and one host function.
plain view struct LowFake {
    rows: LowRows
    records: []ic.StubRecord
    exotic: u32
    host_target: u32
    host: ?LowHostFast
}

impl LowSource for LowFake {
    Rows(&self, op: ops.Op): ?LowRows {
        return if op == self.rows.op { some(self.rows) } else { none }
    }

    Record(&self, kind: u8, index: u32): ic.StubRecord {
        if int(index) < self.records.Len() {
            return self.records[int(index)]
        }
        return LowGenericRecord(kind)
    }

    Exotic(&self, shape: u32): bool {
        return shape == self.exotic
    }

    NativeBase(&self): u32 {
        return LowNoOrdinal
    }

    HostFast(&self, target: u32): ?LowHostFast {
        return if target == self.host_target { self.host } else { none }
    }

    HostEntry(&self, entry: u32): ?LowHostFast {
        h := self.host else { return none }
        return if h.entry == entry { some(h) } else { none }
    }

    RayPropSite(&self, fn_index: u32, pc: u32, key_atom: u32): ?ic.PropIcSite {
        _ = fn_index
        _ = pc
        _ = key_atom
        return none
    }

    RayKeyedSite(&self, fn_index: u32, pc: u32): ?ic.KeyedIcSite {
        _ = fn_index
        _ = pc
        return none
    }

    PackedPushSite(&self): ?ic.PackedPush {
        return none
    }

    GlobalInfo(&self, fn_index: u32, pc: u32, key_atom: u32): ?LowGlobalInfo {
        _ = fn_index
        _ = pc
        _ = key_atom
        return none
    }

    ShapeKind(&self, shape_id: u32): LowShapeKind {
        return if shape_id == self.exotic { LowShapeKind.Exotic } else { LowShapeKind.Ordinary }
    }

    ObjectBoilerplateShape(&self, blueprint_shape: u32): ?u32 {
        _ = blueprint_shape
        return none
    }

    ViewLength(&self, key_atom: u32, entry: &ic.PropIcEntry): ?LowViewLength {
        _ = key_atom
        _ = entry
        return none
    }

    BrandAccessor(&self, fn_index: u32, pc: u32): ?LowBrandAccessor {
        _ = fn_index
        _ = pc
        return none
    }

    JsFastTarget(&self, target: u32): ?LowJsFast {
        _ = target
        return none
    }

    AtomicsFeedback(&self, fn_index: u32, pc: u32): ?LowAtomicsInfo {
        _ = fn_index
        _ = pc
        return none
    }

    PublicAtom(&self, atom_id: u32): ?u32 {
        _ = atom_id
        return none
    }

    DataBufferFeedback(&self, fn_index: u32, pc: u32): ?LowDataBufferInfo {
        _ = fn_index
        _ = pc
        return none
    }

    IsSharedArrayBufferShape(&self, shape_id: u32): bool {
        _ = shape_id
        return false
    }

    IsArrayBufferShape(&self, shape_id: u32): bool {
        _ = shape_id
        return false
    }

    ClosureDesc(&self, child_fn_index: u32): ?LowClosureDesc from self {
        _ = child_fn_index
        return none
    }

    AddInlineProtoCell(&self, shape_id: u32, key_atom: u32): u32 {
        _ = shape_id
        _ = key_atom
        return BuildNoCell
    }

    WasmInlineSite(&self, fn_index: u32, pc: u32): ?LowWasmInlineBody {
        _ = fn_index
        _ = pc
        return none
    }
}

// A source of `rows` alone (no chain records, no exotic shape, no host function), its empty table in `a`.
LowFakeOf(a: &Arena, rows: LowRows): layout.CompileError!LowFake from a, rows {
    recs := a.Slice[ic.StubRecord](0) else { fail layout.CompileError.Internal() }
    return LowFake(rows: rows, records: recs[..], exotic: 0xFFFF_FFFF, host_target: 0xFFFF_FFFF, host: none)
}

// Builds `rec` with the Spectrum lowering over `src`, profiles `profs`, realm cell `held` holding, in steps of
// `budget`, into `g`; returns the pass.
LowBuild[S: LowSource + Plain](a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, src: S, held: u32, g: mut helios_ir.Graph, budget: int): layout.CompileError!BuildPass[LowSpectrum[S], BldCells] from a, rec, profs, src {
    var b := Builder.New(a, CompileInput(rec: rec, profiles: profs), BuildFrame.Outer())
    try b.EnterDefault(g)
    var p := BuildPass.New(a, b, LowSpectrum.New(a, src), BldCells(held: held), 0)
    _ = try RunStepped(mut p, g, budget)
    return p
}

/// A = 2, one register: `op r3, r1, r2, s0; Return r3`, `s0` a slot of kind `kind`.
LowEmitBinary(cb: mut lumen.CodeBuilder, op: ops.Op, kind: sem.SlotKind): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    s0 := try cb.AllocSlot(kind)
    _ = try cb.Emit(op, &[lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(s0)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(3)])
}

// One profile that saw `types`, with ledger word `ledger`.
LowProfile(a: &Arena, types: u32, ledger: u32): layout.CompileError!mut []SiteProfile from a {
    var p := a.Slice[SiteProfile](1) else { fail layout.CompileError.Internal() }
    p[0] = BuildEmptyProfile()
    p[0].types = types
    p[0].ledger = ledger
    return p
}

/// Hand-recorded `Add` definition (`BinArithWithBigInt`): the int32 case, the
/// double case, the BigInt case's runtime call, `Otherwise` the generic add.
LowRecordAdd(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Add)))
    y := s.Operand(2)
    x := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Arith)
    ci := s.Case("int32", sem.FbInt32)
    xi := s.GuardInt32(ci, x)
    yi := s.GuardInt32(ci, y)
    s.Return(ci, s.BoxInt32(ci, s.BinInt32(ci, sem.StepOp.AddOverflow, xi, yi)))
    cd := s.Case("double", sem.FbDouble)
    xd := s.GuardNumber(cd, x)
    yd := s.GuardNumber(cd, y)
    s.Return(cd, s.BoxDouble(cd, s.BinDouble(cd, sem.StepOp.AddF, xd, yd)))
    cb := s.Case("bigint", sem.FbBigInt)
    xb := s.GuardBigInt(cb, x)
    yb := s.GuardBigInt(cb, y)
    args := [xb, yb]
    s.Return(cb, s.CallRuntime(cb, "BigIntAdd", &args))
    s.Otherwise("GenericAdd")
}

// The kinds of the live `CheckTag` nodes in node order, as a bit set, and their count.
LowTagChecks(g: &helios_ir.Graph): [2]u32 {
    var bits: u32 = 0
    var n: u32 = 0
    for i in 0..g.NodeCount() {
        x := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, x) && g.Op(x) == helios_ir.Op.CheckTag {
            bits |= BuildLedgerBit(g.NodeAt(x).check)
            n += 1
        }
    }
    return [bits, n]
}

// The live `Exit` of kind `kind`, or `NoNode`.
LowExitOf(g: &helios_ir.Graph, kind: helios_ir.CheckKind): helios_ir.NodeId {
    for i in 0..g.NodeCount() {
        x := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, x) && g.Op(x) == helios_ir.Op.Exit && g.NodeAt(x).check == kind {
            return x
        }
    }
    return helios_ir.NoNode
}

// Builds `Add r3, r1, r2` with `Add`'s rows and a profile of `types` and `ledger` into `g`.
LowBuildAdd(a: &Arena, s: &sem.Sem, types: u32, ledger: u32, g: mut helios_ir.Graph, budget: int): layout.CompileError!void {
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    LowEmitBinary(mut cb, ops.Op.Add, sem.SlotKind.Arith) else { fail layout.CompileError.Internal() }
    rec := cb.Build() else { fail layout.CompileError.Internal() }
    profs := try LowProfile(a, types, ledger)
    _ = try LowBuild(a, &rec, profs[..], try LowFakeOf(a, LowRowsOf(ops.Op.Add, s, LowNoIcKind)), BuildNoCell, g, budget)
}

// True when call `c`'s result is compared with the Fallback word and the equal edge starts the generic call.
LowFallsToGeneric(g: &helios_ir.Graph, c: helios_ir.NodeId): bool {
    for i in 0..g.NodeCount() {
        x := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, x) || g.Op(x) != helios_ir.Op.TaggedEq || g.Input(x, 0) != c {
            continue
        }
        k := g.Input(x, 1)
        t := g.Terminator(g.NodeAt(x).block)
        if g.Op(k) != helios_ir.Op.ConstTagged || g.NodeAt(k).imm != LowFallbackWord || t == helios_ir.NoNode || g.Op(t) != helios_ir.Op.Branch || g.Input(t, 0) != x {
            continue
        }
        first := g.First(g.Succs(g.NodeAt(x).block)[0])
        return first != helios_ir.NoNode && g.Op(first) == helios_ir.Op.CallGeneric
    }
    return false
}

// Runs `g` on arguments `x`, `y`.
LowRun2(a: &Arena, g: &helios_ir.Graph, x: u64, y: u64): layout.CompileError!Outcome from a {
    ins := [word.Undefined, word.Undefined, 2, word.Undefined, x, y]
    var m := try Model.New(a, 7, 10000)
    return try Run(a, g, &ins, mut m)
}

test "L5-07 lowering: the site's only case is checks; its effects are its steps'; boundary inputs run as Add defines" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    LowRecordAdd(mut s)
    var g := helios_ir.Graph.New(a)
    try LowBuildAdd(a, &s, sem.FbInt32, 0, mut g, DefaultStepBudget)
    // The only case's guards become `Check`s of their kinds, and the add becomes its checked node.
    tags := LowTagChecks(&g)
    Assert(tags[1] == 2 && tags[0] == BuildLedgerBit(helios_ir.CheckKind.Int32))
    add := BldFirst(&g, helios_ir.Op.Int32AddChecked)
    Assert(add != helios_ir.NoNode && g.NodeAt(add).check == helios_ir.CheckKind.NoOverflow && g.RepOf(add) == helios_ir.Rep.Int32)
    Assert(BldCount(&g, helios_ir.Op.BoxInt32) == 1 && BldCount(&g, helios_ir.Op.Branch) == 0)
    // No miss exit and no generic call: the checks exit themselves.
    Assert(LowExitOf(&g, helios_ir.CheckKind.CaseMiss) == helios_ir.NoNode && BldCount(&g, helios_ir.Op.CallGeneric) == 0)
    // Boundary behavior: int32 sums wrap nowhere; 2^31 - 1 + 1 exits NoOverflow; a double exits Int32.
    o1 := try LowRun2(a, &g, word.BoxInt32(-2), word.BoxInt32(5))
    Assert(o1.kind == OutcomeKind.Returned && o1.value == word.BoxInt32(3))
    o2 := try LowRun2(a, &g, word.BoxInt32(2147483647), word.BoxInt32(1))
    Assert(o2.kind == OutcomeKind.Exited && o2.check == helios_ir.CheckKind.NoOverflow)
    o3 := try LowRun2(a, &g, word.Box(0.5), word.BoxInt32(1))
    Assert(o3.kind == OutcomeKind.Exited && o3.check == helios_ir.CheckKind.Int32)
    // The exits resume at the Add's start (eager exit).
    Assert(o2.frames.Len() == 1 && o2.frames[0].offset == 0)
}

test "L5-07 lowering: taken cases in definition order as branches, then CaseMiss; a held CaseMiss or a run generic path takes the call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    LowRecordAdd(mut s)
    var g := helios_ir.Graph.New(a)
    try LowBuildAdd(a, &s, sem.FbInt32 | sem.FbDouble, 0, mut g, DefaultStepBudget)
    // Branches, no tag check: the int32 case's two tests, then the double case's two.
    Assert(LowTagChecks(&g)[1] == 0)
    var tests: [4]u64 = [0; 4]
    var nt := 0
    for i in 0..g.NodeCount() {
        x := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g, x) && g.Op(x) == helios_ir.Op.TagTest && nt < 4 && g.NodeAt(x).imm != u64(u8(helios_ir.TagKind.Sentinel)) {
            tests[nt] = g.NodeAt(x).imm
            nt += 1
        }
    }
    Assert(nt == 4 && tests[0] == u64(u8(helios_ir.TagKind.Int32)) && tests[2] == u64(u8(helios_ir.TagKind.Number)))
    miss := LowExitOf(&g, helios_ir.CheckKind.CaseMiss)
    Assert(miss != helios_ir.NoNode && BldCount(&g, helios_ir.Op.CallGeneric) == 0)
    // The two cases meet in a phi; int32s and doubles return, a string misses.
    Assert(BldCount(&g, helios_ir.Op.Phi) == 1)
    o1 := try LowRun2(a, &g, word.BoxInt32(-2147483648), word.BoxInt32(-1))
    // -2^31 + -1 overflows the int32 case, which falls to the double case (leaving the destination untouched).
    Assert(o1.kind == OutcomeKind.Returned && o1.value == word.Box(-2147483649.0))
    o2 := try LowRun2(a, &g, word.Box(0.5), word.Box(-0.0))
    Assert(o2.kind == OutcomeKind.Returned && o2.value == word.Box(0.5))
    o3 := try LowRun2(a, &g, word.EncodeStringUnchecked(3), word.BoxInt32(1))
    Assert(o3.kind == OutcomeKind.Exited && o3.check == helios_ir.CheckKind.CaseMiss)
    // The ledger holds CaseMiss: no miss exit, the generic call instead, with the `Otherwise` flags.
    var g2 := helios_ir.Graph.New(a)
    try LowBuildAdd(a, &s, sem.FbInt32 | sem.FbDouble, BuildLedgerBit(helios_ir.CheckKind.CaseMiss), mut g2, DefaultStepBudget)
    Assert(LowExitOf(&g2, helios_ir.CheckKind.CaseMiss) == helios_ir.NoNode)
    call := BldFirst(&g2, helios_ir.Op.CallGeneric)
    Assert(call != helios_ir.NoNode && g2.NodeAt(call).flags == helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript)
    // The generic path ran at the site (FbAny): the tail is the call too.
    var g3 := helios_ir.Graph.New(a)
    try LowBuildAdd(a, &s, sem.FbInt32 | sem.FbAny, 0, mut g3, DefaultStepBudget)
    Assert(LowExitOf(&g3, helios_ir.CheckKind.CaseMiss) == helios_ir.NoNode && BldCount(&g3, helios_ir.Op.CallGeneric) == 1)
    o4 := try LowRun2(a, &g3, word.BoxInt32(4), word.BoxInt32(5))
    Assert(o4.kind == OutcomeKind.Returned && o4.value == word.BoxInt32(9))
}

test "L5-07 lowering: a runtime call is a Call with its RtEffects row's flags; a held guard kind takes the generic path" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    LowRecordAdd(mut s)
    var g := helios_ir.Graph.New(a)
    try LowBuildAdd(a, &s, sem.FbBigInt, 0, mut g, DefaultStepBudget)
    // BigIntAdd: reads, allocates, may throw (sem's EffAllocThrow): may collect and may throw, writes nothing.
    c := BldFirst(&g, helios_ir.Op.CallRuntime)
    Assert(c != helios_ir.NoNode && g.NodeAt(c).flags == helios_ir.CallMayCollect | helios_ir.CallMayThrow)
    Assert(g.NodeAt(c).locs.IsEmpty() && g.NodeAt(c).imm == (LowRtIndex("BigIntAdd") else { 0 }))
    // Its lazy exit resumes after the Add with the result pending for r3; it may throw, so check the sentinel first.
    st := g.FrameStateAt(g.NodeAt(c).frame_state)
    Assert(st.pending == 3 && BldCount(&g, helios_ir.Op.ReturnSentinel) == 2)
    // Its Fallback answer goes to the generic call, as Ray's case falls to its fallback: the
    // reserved word never reaches r3.
    Assert(LowFallsToGeneric(&g, c) && BldCount(&g, helios_ir.Op.CallGeneric) == 1)
    // The ledger holds Int32 at the site: the int32 case's guards branch to the generic call with no check.
    var g2 := helios_ir.Graph.New(a)
    try LowBuildAdd(a, &s, sem.FbInt32, BuildLedgerBit(helios_ir.CheckKind.Int32), mut g2, DefaultStepBudget)
    Assert(LowTagChecks(&g2)[1] == 0 && BldCount(&g2, helios_ir.Op.CallGeneric) == 1)
    Assert(BldFirst(&g2, helios_ir.Op.Int32AddChecked) != helios_ir.NoNode)
}

test "L5-07 lowering: stepped with budget 1 equals unstepped (12 8.3)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    LowRecordAdd(mut s)
    var g1 := helios_ir.Graph.New(a)
    try LowBuildAdd(a, &s, sem.FbInt32 | sem.FbDouble, 0, mut g1, DefaultStepBudget)
    var g2 := helios_ir.Graph.New(a)
    try LowBuildAdd(a, &s, sem.FbInt32 | sem.FbDouble, 0, mut g2, 1)
    Assert(try PrintGraph(a, &g1) == try PrintGraph(a, &g2))
}

test "L5-07 lowering: no rows, or a step with no Helios form, is the generic lowering" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    try LowEmitBinary(mut cb, ops.Op.Add, sem.SlotKind.Arith)
    rec := try cb.Build()
    profs := try LowProfile(a, sem.FbInt32, 0)
    // Stub-only ops (like DeleteKeyed) have no SemData rows and stay generic.
    Assert(LowRowsFor(ops.Op.DeleteKeyed).IsNone())
    Assert(LowRowsFor(ops.Op.Add).IsSome())
    var cb_del := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb_del.SetRegisters(1, 1)
    _ = try cb_del.Emit(ops.Op.DeleteKeyed, &[lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2)])
    _ = try cb_del.Emit(ops.Op.Return, &[lumen.OpReg(3)])
    rec_del := try cb_del.Build()
    var g := helios_ir.Graph.New(a)
    var b := Builder.New(a, CompileInput(rec: &rec_del, profiles: profs[0..0]), BuildFrame.Outer())
    try b.EnterDefault(mut g)
    var p := BuildPass.New(a, b, LowSpectrum.New(a, LowStubSource(unused: 0)), BldCells(held: BuildNoCell), 0)
    _ = try RunStepped(mut p, mut g, DefaultStepBudget)
    Assert(BldCount(&g, helios_ir.Op.CallGeneric) == 1 && LowTagChecks(&g)[1] == 0)
    // `Otherwise` with its declared effect (running script writes every location).
    Assert(g.NodeAt(BldFirst(&g, helios_ir.Op.CallGeneric)).locs.IsUnknown())
    // A definition whose taken case reads the constant pool (no Helios form yet): generic, not half lowered.
    var s := sem.Sem.New(a)
    s.Begin(Cast[int](ops.OpCode(ops.Op.Add)))
    x := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Arith)
    c := s.Case("int32", sem.FbInt32)
    xi := s.GuardInt32(c, x)
    s.Return(c, s.ValueStep(c, sem.StepOp.ConstVal, [s.BoxInt32(c, xi)][..]))
    s.Otherwise("GenericAdd")
    var g2 := helios_ir.Graph.New(a)
    _ = try LowBuild(a, &rec, profs[..], try LowFakeOf(a, LowRowsOf(ops.Op.Add, &s, LowNoIcKind)), BuildNoCell, mut g2, DefaultStepBudget)
    Assert(BldCount(&g2, helios_ir.Op.CallGeneric) == 1 && LowTagChecks(&g2)[1] == 0)
}

/// `JmpTrue`'s definition (spectrum/defs/control), recorded by hand: taken on a true ToBoolean, else fall through.
LowRecordJmpTrue(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.JmpTrue)))
    cond := s.Operand(0)
    ct := s.Case("taken", sem.FbNone)
    s.GuardTrue(ct, s.ToBool(ct, cond))
    s.Jump(ct, 1)
    cf := s.Case("not-taken", sem.FbNone)
    s.GuardFalse(cf, s.ToBool(cf, cond))
    s.Return(cf, cond)
    s.Otherwise("GenericJmpTrue")
}

/// A = 2: `JmpTrue r1, L; Return r2; L: Return r1`.
LowEmitJmpTrue(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(0, 0)
    l := try cb.NewLabel()
    _ = try cb.EmitCondJump(ops.Op.JmpTrue, 1, l)
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(2)])
    try cb.BindLabel(l)
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(1)])
}

test "L5-07 lowering: a conditional jump keeps the driver's one test, never its cases and a phi of their bits" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    LowRecordJmpTrue(mut s)
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    LowEmitJmpTrue(mut cb) else { fail layout.CompileError.Internal() }
    rec := cb.Build() else { fail layout.CompileError.Internal() }
    profs := try LowProfile(a, sem.FbNone, 0)
    var g := helios_ir.Graph.New(a)
    _ = try LowBuild(a, &rec, profs[..], try LowFakeOf(a, LowRowsOf(ops.Op.JmpTrue, &s, LowNoIcKind)), BuildNoCell, mut g, DefaultStepBudget)
    // JmpTrue's two cases would test ToBoolean three times (taken, not taken, the no-slot generic tail) and branch
    // again on a phi of their bits; the driver's test is one ToBoolean and one Branch on it.
    tb := BldFirst(&g, helios_ir.Op.ToBoolean)
    Assert(BldCount(&g, helios_ir.Op.ToBoolean) == 1 && BldCount(&g, helios_ir.Op.Phi) == 0 && BldCount(&g, helios_ir.Op.ConstBit) == 0)
    var used := 0
    for i in 0..g.BlockCount() {
        b := Trunc[u32](i)
        t := g.Terminator(b)
        if !g.BlockAt(b).dead && t != helios_ir.NoNode && g.Op(t) == helios_ir.Op.Branch {
            Assert(g.Input(t, 0) == tb)
            used += 1
        }
    }
    Assert(used == 1)
    // A truthy value takes the jump and returns r1; a falsy one falls through to r2.
    t1 := try LowRun2(a, &g, word.BoxInt32(7), word.Null)
    Assert(t1.kind == OutcomeKind.Returned && t1.value == word.BoxInt32(7))
    t2 := try LowRun2(a, &g, word.BoxInt32(0), word.Null)
    Assert(t2.kind == OutcomeKind.Returned && t2.value == word.Null)
}

test "L5-07 lowering: a compare is its Int32 node (operands swapped for >); an allocation is an Alloc safepoint" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    s.Begin(Cast[int](ops.OpCode(ops.Op.Add)))
    y := s.Operand(2)
    x := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Arith)
    c := s.Case("gt", sem.FbInt32)
    xi := s.GuardInt32(c, x)
    yi := s.GuardInt32(c, y)
    s.Return(c, s.BoxBool(c, s.CmpInt32(c, sem.StepOp.CmpGtI, xi, yi)))
    ca := s.Case("cell", sem.FbDouble)
    s.Return(ca, s.BoxObj(ca, s.AllocCell(ca, x)))
    s.Otherwise("GenericAdd")
    var g := helios_ir.Graph.New(a)
    try LowBuildAdd(a, &s, sem.FbInt32, 0, mut g, DefaultStepBudget)
    lt := BldFirst(&g, helios_ir.Op.Int32Lt)
    // x > y is y < x: the first operand unboxes the second argument.
    Assert(lt != helios_ir.NoNode && g.Op(g.Input(lt, 0)) == helios_ir.Op.UnboxInt32)
    Assert(g.NodeAt(g.Input(g.Input(lt, 0), 0)).imm == helios_ir.ParamArg0 + 1)
    o1 := try LowRun2(a, &g, word.BoxInt32(3), word.BoxInt32(2))
    Assert(o1.kind == OutcomeKind.Returned && o1.value == word.True)
    o2 := try LowRun2(a, &g, word.BoxInt32(2), word.BoxInt32(2))
    Assert(o2.kind == OutcomeKind.Returned && o2.value == word.False)
    var g2 := helios_ir.Graph.New(a)
    try LowBuildAdd(a, &s, sem.FbDouble, 0, mut g2, DefaultStepBudget)
    cell := BldFirst(&g2, helios_ir.Op.AllocCell)
    Assert(cell != helios_ir.NoNode && g2.NodeAt(cell).effect == helios_ir.Effect.Alloc && g2.IsSafepoint(cell))
    box := BldFirst(&g2, helios_ir.Op.BoxIndex)
    Assert(box != helios_ir.NoNode && g2.Input(box, 0) == cell && g2.NodeAt(box).imm == u64(u8(helios_ir.TagKind.Object)))
}

test "HI1 Spectrum lowering: a global store still goes to the generic shim with a recorded case" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    k := try cb.consts.AddAtom(7, "x")
    f := try cb.AllocSlot(sem.SlotKind.Prop)
    _ = try cb.Emit(ops.Op.SetGlobal, &[lumen.OpConst(k), lumen.OpReg(1), lumen.OpSlot(f)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(1)])
    rec := try cb.Build()
    var s := sem.Sem.New(a)
    s.Begin(Cast[int](ops.OpCode(ops.Op.SetGlobal)))
    v := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Prop)
    c := s.Case("other", sem.FbNone)
    s.Return(c, v)
    s.Otherwise("GenericSetGlobal")
    profs := try LowProfile(a, sem.FbMono, 0)
    var g := helios_ir.Graph.New(a)
    _ = try LowBuild(a, &rec, profs[..], try LowFakeOf(a, LowRowsOf(ops.Op.SetGlobal, &s, LowNoIcKind)), BuildNoCell, mut g, DefaultStepBudget)
    call := BldCallOf(&g, ops.Op.SetGlobal)
    Assert(call != helios_ir.NoNode && g.InputCount(call) == 1)
    Assert(BldCount(&g, helios_ir.Op.StoreGlobal) == 0 && BldCount(&g, helios_ir.Op.CallStub) == 0)
}

test "HI1 lowering: checked multiplication gets one minus-zero guard, and branch cases preserve minus zero" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    try LowEmitBinary(mut cb, ops.Op.Mul, sem.SlotKind.Arith)
    rec := try cb.Build()
    var s := sem.Sem.New(a)
    s.Begin(Cast[int](ops.OpCode(ops.Op.Mul)))
    x := s.Operand(1)
    y := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Arith)
    i := s.Case("int32", sem.FbInt32)
    ix := s.GuardInt32(i, x)
    iy := s.GuardInt32(i, y)
    s.Return(i, s.BoxInt32(i, s.BinInt32(i, sem.StepOp.MulOverflow, ix, iy)))
    d := s.Case("double", sem.FbDouble)
    dx := s.GuardNumber(d, x)
    dy := s.GuardNumber(d, y)
    s.Return(d, s.BoxDouble(d, s.BinDouble(d, sem.StepOp.MulF, dx, dy)))
    s.Otherwise("GenericMul")
    src := try LowFakeOf(a, LowRowsOf(ops.Op.Mul, &s, LowNoIcKind))
    mono := try LowProfile(a, sem.FbInt32, 0)
    var g := helios_ir.Graph.New(a)
    _ = try LowBuild(a, &rec, mono[..], src, BuildNoCell, mut g, DefaultStepBudget)
    _ = try ReprRunPlain(a, mut g, DefaultStepBudget)
    Assert(BldCount(&g, helios_ir.Op.Int32MulNotMinusZero) == 1)
    out := try LowRun2(a, &g, word.BoxInt32(0), word.BoxInt32(-1))
    Assert(out.kind == OutcomeKind.Exited && out.check == helios_ir.CheckKind.NotMinusZero)
    poly := try LowProfile(a, sem.FbInt32 | sem.FbDouble, 0)
    var branches := helios_ir.Graph.New(a)
    _ = try LowBuild(a, &rec, poly[..], src, BuildNoCell, mut branches, DefaultStepBudget)
    _ = try ReprRunPlain(a, mut branches, DefaultStepBudget)
    result := try LowRun2(a, &branches, word.BoxInt32(0), word.BoxInt32(-1))
    Assert(result.kind == OutcomeKind.Returned && result.value == word.Box(-0.0))
}
