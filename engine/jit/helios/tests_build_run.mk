// Why: Built IR graphs must execute identically to Ray across normal returns, arithmetic overflow/tag deopts, unreached blocks, inlined frames, and try/catch/TERM unwinding.
// What: Six end-to-end execution tests (BldIntHook, BldThrowyHook, and boundary/frame/exception checks) running built graphs in the IR interpreter.
// How: Lowers hand-built bytecode into Helios IR, drives the IR interpreter across boundary inputs and forced call outcomes, and compares returns, exit kinds, resume offsets, and frame stacks.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word

// ---- A lowering whose results are known ----

// Int32 arithmetic over guards: `LdInt` is its constant; `AddImm` and `Lt` speculate that their register
// operands are int32 (`CheckTag`, kind `Int32`), the add that it does not overflow (`Int32AddChecked`, kind
// `NoOverflow`); every other bytecode, and a speculation the ledger forbids, is the stub's.
struct BldIntHook {
    unused: u8
}

impl BuildLowering for BldIntHook {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        return match ins.op {
            ops.Op.LdInt { try BldRunLdInt(b, g, ins) }
            ops.Op.AddImm { try BldRunAddImm(b, g, cells, ins) }
            ops.Op.Lt { try BldRunLt(b, g, cells, ins) }
            _ { try BldLowerGeneric(b, g, ins) }
        }
    }
}

// `LdInt d, imm`: the int32's value word.
BldRunLdInt(b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
    c := try g.AddImm(b.Block(), helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(Trunc[i32](ins.operands[1].val)), helios_ir.NoInputs)
    try b.SetReg(int(ins.operands[0].val), c)
    return helios_ir.NoNode
}

// The int32 in register `r` behind a `CheckTag` of kind `Int32`, or none when the ledger holds `Int32` here.
BldRunInt32[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, r: i64): layout.CompileError!?helios_ir.NodeId {
    v := try b.Reg(int(r))
    s := SpecGuard(helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, v, u64(u8(helios_ir.TagKind.Int32)))
    res := try b.Speculate(g, cells, &s)
    if res.outcome == SpecOutcome.Generic {
        return none
    }
    return some(try g.Add(b.Block(), helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [v][..]))
}

// `AddImm d, s, imm`: an int32 add that exits on overflow, boxed.
BldRunAddImm[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
    x := try BldRunInt32(b, g, cells, ins.operands[1].val) else { return try BldLowerGeneric(b, g, ins) }
    k := try g.AddImm(b.Block(), helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(Trunc[u32](ins.operands[2].val)), helios_ir.NoInputs)
    s := Speculation(kind: helios_ir.CheckKind.NoOverflow, op: helios_ir.Op.Int32AddChecked, ins: [x, k], nins: 2, imm: 0, cell: Assumption(cluster: false, cell: BuildNoCell))
    res := try b.Speculate(g, cells, &s)
    if res.outcome != SpecOutcome.Guarded {
        // With `NoOverflow` in the ledger the add is the generic one.
        return try BldLowerGeneric(b, g, ins)
    }
    boxed := try g.Add(b.Block(), helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [res.node][..])
    try b.SetReg(int(ins.operands[0].val), boxed)
    return helios_ir.NoNode
}

// `Lt d, a, c`: an int32 compare, boxed as a boolean.
BldRunLt[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
    x := try BldRunInt32(b, g, cells, ins.operands[1].val) else { return try BldLowerGeneric(b, g, ins) }
    y := try BldRunInt32(b, g, cells, ins.operands[2].val) else { return try BldLowerGeneric(b, g, ins) }
    lt := try g.Add(b.Block(), helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [x, y][..])
    boxed := try g.Add(b.Block(), helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [lt][..])
    try b.SetReg(int(ins.operands[0].val), boxed)
    return helios_ir.NoNode
}

// ---- Building and running ----

// Builds `rec` with hook `hook` and profiles `profs` into a fresh graph, in steps of `budget`.
BldRunBuild[L: BuildLowering + Plain](a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, hook: L, budget: int): layout.CompileError!helios_ir.Graph from a, rec, profs {
    var g := helios_ir.Graph.New(a)
    _ = try BldBuildBy(a, rec, profs, hook, BuildNoCell, mut g, budget)
    return g
}

// The closure a run passes (an object reference word).
BldRunClosure(): u64 {
    return (u64(word.TagObject) << 48) | 9
}

// A call result a run forces: call number `k` (from 1) returns `w`.
struct BldForced {
    k: u32
    w: u64
}

// No forced call.
const BldNoForced: []BldForced = []

// Runs `g` as a one-argument call with argument `x` (closure, new_target, argc, this, x: `Param`'s slots), over a
// model of seed `seed` and a fuel of 10,000.
BldRunOn(a: &Arena, g: &helios_ir.Graph, x: u64, seed: u64): layout.CompileError!Outcome from a {
    return try BldRunForced(a, g, x, seed, BldNoForced)
}

// `BldRunOn` with the calls of `forced` returning their words.
BldRunForced(a: &Arena, g: &helios_ir.Graph, x: u64, seed: u64, forced: []BldForced): layout.CompileError!Outcome from a {
    var m := try Model.New(a, seed, 10000)
    for f in forced {
        try m.ForceCall(f.k, f.w)
    }
    ins: [5]u64 = [BldRunClosure(), word.Undefined, 1, word.Undefined, x]
    return try Run(a, g, ins[..], mut m)
}

// Boundary inputs as value words: int32 0, -1, 1, 3, 2^31 - 1 and -2^31; -0, NaN, +Infinity, -Infinity,
// 2^31 and 2^53 as doubles; undefined, null, true, a string and an object.
BldBoundary(): [17]u64 {
    return [
        word.BoxInt32(0),
        word.BoxInt32(-1),
        word.BoxInt32(1),
        word.BoxInt32(3),
        word.BoxInt32(2147483647),
        word.BoxInt32(-2147483647 - 1),
        0x8000_0000_0000_0000,
        word.CanonicalNaN,
        0x7FF0_0000_0000_0000,
        0xFFF0_0000_0000_0000,
        0x41E0_0000_0000_0000,
        0x4340_0000_0000_0000,
        word.Undefined,
        word.Null,
        word.True,
        (u64(word.TagString) << 48) | 5,
        (u64(word.TagObject) << 48) | 7,
    ]
}

// True when `o` returned `v`.
BldReturned(o: &Outcome, v: u64): bool {
    return o.kind == OutcomeKind.Returned && o.value == v
}

// True when `o` is one frame exiting with `kind` at `offset` (code 0, nothing pending), whose header is the run's
// (closure, argc 1, new_target and this undefined) and whose registers 1.. are `regs` (`word.OptimizedOut` for dead).
BldExitedAt(o: &Outcome, kind: helios_ir.CheckKind, offset: u32, regs: []u64): bool {
    if o.kind != OutcomeKind.Exited || o.check != kind || o.frames.Len() != 1 {
        return false
    }
    f := &o.frames[0]
    return f.code == 0 && f.offset == offset && f.pending == helios_ir.NoReg && BldFrameIs(f, 1, regs)
}

// True when frame `f`'s header is the run's, with argc `argc`, and its registers 1.. are `regs`.
BldFrameIs(f: &ExitFrame, argc: u64, regs: []u64): bool {
    if f.values.Len() != helios_ir.FsRegs + regs.Len() {
        return false
    }
    if f.values[helios_ir.FsCallee] != BldRunClosure() || f.values[helios_ir.FsArgc] != argc || f.values[helios_ir.FsNewTarget] != word.Undefined || f.values[helios_ir.FsThis] != word.Undefined {
        return false
    }
    for i, v in regs {
        if f.values[BuildFsSlot(i + 1)] != v {
            return false
        }
    }
    return true
}

// True when `g1` and `g2` give the same outcome, never a malformed one, on every boundary input under `seed`.
BldSameOnBoundary(a: &Arena, g1: &helios_ir.Graph, g2: &helios_ir.Graph, seed: u64): layout.CompileError!bool {
    return try BldSameForced(a, g1, g2, seed, BldNoForced)
}

// `BldSameOnBoundary` with the calls of `forced` returning their words.
BldSameForced(a: &Arena, g1: &helios_ir.Graph, g2: &helios_ir.Graph, seed: u64, forced: []BldForced): layout.CompileError!bool {
    for x in BldBoundary() {
        o1 := try BldRunForced(a, g1, x, seed, forced)
        o2 := try BldRunForced(a, g2, x, seed, forced)
        if o1.kind == OutcomeKind.Malformed || !o1.Same(&o2) {
            return false
        }
    }
    return true
}

// ---- The tests ----

test "L5-04 run: a counting loop returns what Ray does; a non-int32 bound exits at Lt with Ray's registers" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    pcs := try BldEmitLoop(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 3, true)
    g := try BldRunBuild(&arena, &rec, profs[..], BldIntHook(unused: 0), DefaultStepBudget)
    stepped := try BldRunBuild(&arena, &rec, profs[..], BldIntHook(unused: 0), 1)
    Assert(try BldSameOnBoundary(&arena, &g, &stepped, 7))
    out := word.OptimizedOut
    for x in BldBoundary() {
        o := try BldRunOn(&arena, &g, x, 7)
        if !word.IsInt32(x) {
            // The bound fails Lt's guard on the first iteration: resume at Lt (the header) with i = 0, r3 and r4 dead.
            Assert(BldExitedAt(&o, helios_ir.CheckKind.Int32, pcs[0], [x, word.BoxInt32(0), out, out][..]))
            continue
        }
        n := word.UnboxInt32(x)
        if n > 100 {
            Assert(o.kind == OutcomeKind.OutOfFuel)
        } else {
            Assert(BldReturned(&o, word.BoxInt32(if n < 0 { 0 } else { n })))
        }
    }
}

test "L5-05 run: a guarded add returns x + 1, exits NoOverflow at 2^31 - 1 and Int32 for a non-int32, at its bytecode" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitAdd(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 1, true)
    g := try BldRunBuild(&arena, &rec, profs[..], BldIntHook(unused: 0), DefaultStepBudget)
    stepped := try BldRunBuild(&arena, &rec, profs[..], BldIntHook(unused: 0), 1)
    Assert(try BldSameOnBoundary(&arena, &g, &stepped, 7))
    // The checked add is an Int32 value (the op table's result), so the box reads an Int32.
    add := BldFirst(&g, helios_ir.Op.Int32AddChecked)
    Assert(add != helios_ir.NoNode && g.RepOf(add) == helios_ir.Rep.Int32 && g.NodeAt(add).check == helios_ir.CheckKind.NoOverflow)
    out := word.OptimizedOut
    for x in BldBoundary() {
        o := try BldRunOn(&arena, &g, x, 7)
        if !word.IsInt32(x) {
            Assert(BldExitedAt(&o, helios_ir.CheckKind.Int32, 0, [x, out][..]))
        } else if x == word.BoxInt32(2147483647) {
            Assert(BldExitedAt(&o, helios_ir.CheckKind.NoOverflow, 0, [x, out][..]))
        } else {
            Assert(BldReturned(&o, word.BoxInt32(word.UnboxInt32(x) + 1)))
        }
    }
    // With NoOverflow in the ledger the add is generic: no checked add, and the stub's call instead.
    var held := try BldProfiles(&arena, 1, true)
    held[0].ledger = BuildLedgerBit(helios_ir.CheckKind.NoOverflow)
    g2 := try BldRunBuild(&arena, &rec, held[..], BldIntHook(unused: 0), DefaultStepBudget)
    Assert(BldFirst(&g2, helios_ir.Op.Int32AddChecked) == helios_ir.NoNode && BldCallOf(&g2, ops.Op.AddImm) != helios_ir.NoNode)
}

test "L5-04 run: a never-run block exits Unreached at its start with Ray's registers; with the ledger bit it runs" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    pcs := try BldEmitCold(mut cb)
    rec := try cb.Build()
    var profs := try BldProfiles(&arena, 2, true)
    profs[1] = BuildEmptyProfile()
    g := try BldRunBuild(&arena, &rec, profs[..], BldIntHook(unused: 0), DefaultStepBudget)
    stepped := try BldRunBuild(&arena, &rec, profs[..], BldIntHook(unused: 0), 1)
    Assert(try BldSameOnBoundary(&arena, &g, &stepped, 7))
    out := word.OptimizedOut
    for x in BldBoundary() {
        o := try BldRunOn(&arena, &g, x, 7)
        if !word.IsInt32(x) {
            Assert(BldExitedAt(&o, helios_ir.CheckKind.Int32, 0, [x, out, out][..]))
        } else {
            // x < x is false, so the cold add runs: it exits before it, with r1 live and r2, r3 dead.
            Assert(BldExitedAt(&o, helios_ir.CheckKind.Unreached, pcs[0], [x, out, out][..]))
        }
    }
    // The ledger holding Unreached at the add's site compiles the block: x + 1, or the add's own overflow exit.
    profs[1].ledger = BuildLedgerBit(helios_ir.CheckKind.Unreached)
    g2 := try BldRunBuild(&arena, &rec, profs[..], BldIntHook(unused: 0), DefaultStepBudget)
    for x in BldBoundary() {
        if !word.IsInt32(x) {
            continue
        }
        o := try BldRunOn(&arena, &g2, x, 7)
        if x == word.BoxInt32(2147483647) {
            Assert(BldExitedAt(&o, helios_ir.CheckKind.NoOverflow, pcs[0], [x, out, out][..]))
        } else {
            Assert(BldReturned(&o, word.BoxInt32(word.UnboxInt32(x) + 1)))
        }
    }
}

test "L5-04 run: an exit in an inlined frame reports its frames innermost first, the caller's with its pending register" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    pcs := try BldEmitCold(mut cb)
    callee := try cb.Build()
    var profs := try BldProfiles(&arena, 2, true)
    profs[1] = BuildEmptyProfile()
    // The caller: one argument, register r2 pending for the call's result at offset 40; the callee is code 1.
    var g := helios_ir.Graph.New(&arena)
    entry := try g.AddBlock()
    clo := try g.AddImm(entry, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    nt := try g.AddImm(entry, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    argc := try g.AddImm(entry, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    this := try g.AddImm(entry, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    x := try g.AddImm(entry, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    caller := try g.InternFrameState(0, 40, helios_ir.NoFrameState, 2, [clo, argc, nt, this, x, helios_ir.NoNode][..])
    ret := try g.AddBlock()
    phi := try g.AddPhi(ret, helios_ir.Rep.Tagged)
    _ = try g.SetReturn(ret, phi)
    frame := BuildFrame(code: 1, parent: caller, pending: 2, ret_block: ret, ret_phi: phi, exc_block: helios_ir.NoBlock, term_block: helios_ir.NoBlock)
    var b := Builder.New(&arena, CompileInput(rec: &callee, profiles: profs[..]), frame)
    try b.Enter(entry)
    undef := try g.AddImm(entry, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    one := try g.AddImm(entry, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    try b.InitReg(0, this)
    try b.InitReg(1, x)
    try b.InitReg(2, undef)
    try b.InitReg(3, undef)
    b.SetHeader(clo, one, nt)
    var p := BuildPass.New(&arena, b, BldIntHook(unused: 0), BldCells(held: BuildNoCell), 0)
    _ = try RunStepped(mut p, mut g, DefaultStepBudget)
    out := word.OptimizedOut
    for v in BldBoundary() {
        if !word.IsInt32(v) {
            continue
        }
        o := try BldRunOn(&arena, &g, v, 7)
        Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.Unreached && o.frames.Len() == 2)
        inner := &o.frames[0]
        Assert(inner.code == 1 && inner.offset == pcs[0] && inner.pending == helios_ir.NoReg && BldFrameIs(inner, 1, [v, out, out][..]))
        outer := &o.frames[1]
        Assert(outer.code == 0 && outer.offset == 40 && outer.pending == 2 && BldFrameIs(outer, 1, [v, out][..]))
    }
}

/// Nested `try`s around three calls, A = 1, registers r2 to r4:
/// `[outer: AddImm r2, r1, 1 (call 1); [inner: AddImm r3, r2, 2 (call 2)] Return r3; Hi: AddImm r4, r2, 3 (call 3);
/// Return r4] Ho: Return r1`. The inner handler's code is in the outer range.
BldEmitNested(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(3, 3)
    s0 := try cb.AllocSlot(sem.SlotKind.Arith)
    s1 := try cb.AllocSlot(sem.SlotKind.Arith)
    s2 := try cb.AllocSlot(sem.SlotKind.Arith)
    t0o := try cb.NewLabel()
    t1o := try cb.NewLabel()
    ho := try cb.NewLabel()
    t0i := try cb.NewLabel()
    t1i := try cb.NewLabel()
    hi := try cb.NewLabel()
    try cb.AddHandler(t0i, t1i, hi, lumen.HandlerKind.Catch)
    try cb.AddHandler(t0o, t1o, ho, lumen.HandlerKind.Catch)
    try cb.BindLabel(t0o)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(s0)][..])
    try cb.BindLabel(t0i)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(2), lumen.OpImm(2), lumen.OpSlot(s1)][..])
    try cb.BindLabel(t1i)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    try cb.BindLabel(hi)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(4), lumen.OpReg(2), lumen.OpImm(3), lumen.OpSlot(s2)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(4)][..])
    try cb.BindLabel(t1o)
    try cb.BindLabel(ho)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
}

test "L5-04 run: EXC takes the innermost handler, TERM no handler from inside two trys (CT11.3)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitNested(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 3, true)
    g := try BldRunBuild(&arena, &rec, profs[..], BuildGeneric(unused: 0), DefaultStepBudget)
    stepped := try BldRunBuild(&arena, &rec, profs[..], BuildGeneric(unused: 0), 1)
    one := word.BoxInt32(11)
    // Call 1 throws: the outer handler returns the argument. Call 1 terminates: TERM, no handler.
    exc1 := [BldForced(k: 1, w: word.Exc)]
    Assert(try BldSameForced(&arena, &g, &stepped, 7, exc1[..]))
    for x in BldBoundary() {
        o := try BldRunForced(&arena, &g, x, 7, exc1[..])
        Assert(BldReturned(&o, x))
    }
    term1 := [BldForced(k: 1, w: word.Term)]
    Assert(try BldSameForced(&arena, &g, &stepped, 7, term1[..]))
    o := try BldRunForced(&arena, &g, word.BoxInt32(1), 7, term1[..])
    Assert(o.kind == OutcomeKind.Sentinel && o.value == helios_ir.SentinelTerm)
    // Call 2 throws: the inner handler runs call 3 and returns its result. Call 2 terminates: TERM past both handlers.
    r3 := word.BoxInt32(33)
    exc2 := [BldForced(k: 1, w: one), BldForced(k: 2, w: word.Exc), BldForced(k: 3, w: r3)]
    Assert(try BldSameForced(&arena, &g, &stepped, 7, exc2[..]))
    o2 := try BldRunForced(&arena, &g, word.BoxInt32(1), 7, exc2[..])
    Assert(BldReturned(&o2, r3))
    term2 := [BldForced(k: 1, w: one), BldForced(k: 2, w: word.Term)]
    Assert(try BldSameForced(&arena, &g, &stepped, 7, term2[..]))
    o3 := try BldRunForced(&arena, &g, word.BoxInt32(1), 7, term2[..])
    Assert(o3.kind == OutcomeKind.Sentinel && o3.value == helios_ir.SentinelTerm)
    // No sentinel: call 2's result is returned.
    r2 := word.BoxInt32(22)
    plain := [BldForced(k: 1, w: one), BldForced(k: 2, w: r2)]
    o4 := try BldRunForced(&arena, &g, word.BoxInt32(1), 7, plain[..])
    Assert(BldReturned(&o4, r2))
}

// The stub, but `LdInt` is a call that may throw (`CallAll`), which its row says it cannot: a lowering that breaks
// the rule that only a `can_throw` bytecode's call may throw (the prepass makes a handler's registers live only at
// those).
struct BldThrowyHook {
    unused: u8
}

impl BuildLowering for BldThrowyHook {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        if ins.op != ops.Op.LdInt {
            return try BldLowerGeneric(b, g, ins)
        }
        dest := Trunc[u32](ins.operands[0].val)
        c := try b.Call(g, helios_ir.Op.CallGeneric, u64(ops.OpCode(ins.op)), helios_ir.NoInputs, helios_ir.CallAll, dest)
        try b.SetReg(int(dest), c)
        return helios_ir.NoNode
    }
}

// True when building `rec` with `BldThrowyHook` fails.
BldThrowyRefused(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile): bool {
    var g := helios_ir.Graph.New(a)
    _ = BldBuildBy(a, rec, profs, BldThrowyHook(unused: 0), BuildNoCell, mut g, DefaultStepBudget) else { return true }
    return false
}

test "L5-04 run: a may-throw call in a bytecode that cannot throw is refused or right, never a wrong graph" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    profs := try BldProfiles(&arena, 2, true)
    // `[try: LdInt r3, 1; AddImm r2, r3, 5] Return r2; H: Return r3`: r3 is not live into the try (the constant
    // overwrites it before anything that can throw), so the constant's throwing call finds no value for H's r3.
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    cb.SetRegisters(2, 2)
    s0 := try cb.AllocSlot(sem.SlotKind.Arith)
    t0 := try cb.NewLabel()
    t1 := try cb.NewLabel()
    h := try cb.NewLabel()
    try cb.AddHandler(t0, t1, h, lumen.HandlerKind.Catch)
    try cb.BindLabel(t0)
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(1)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(3), lumen.OpImm(5), lumen.OpSlot(s0)][..])
    try cb.BindLabel(t1)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    try cb.BindLabel(h)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    dead := try cb.Build()
    Assert(BldThrowyRefused(&arena, &dead, profs[..]))
    // `LdInt r3, 1; [try: AddImm r4, r3, 0; LdInt r3, 2; AddImm r2, r3, 5] Return r2; H: Return r3`: r3 is live into
    // the try (the first add reads it), so the second constant's call (call 3) that throws hands H the first
    // constant's value (call 1), and the last add's (call 4) the second's (call 3).
    var cb2 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    cb2.SetRegisters(3, 3)
    u0 := try cb2.AllocSlot(sem.SlotKind.Arith)
    u1 := try cb2.AllocSlot(sem.SlotKind.Arith)
    v0 := try cb2.NewLabel()
    v1 := try cb2.NewLabel()
    vh := try cb2.NewLabel()
    try cb2.AddHandler(v0, v1, vh, lumen.HandlerKind.Catch)
    _ = try cb2.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(1)][..])
    try cb2.BindLabel(v0)
    _ = try cb2.Emit(ops.Op.AddImm, [lumen.OpReg(4), lumen.OpReg(3), lumen.OpImm(0), lumen.OpSlot(u0)][..])
    _ = try cb2.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(2)][..])
    _ = try cb2.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(3), lumen.OpImm(5), lumen.OpSlot(u1)][..])
    try cb2.BindLabel(v1)
    _ = try cb2.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    try cb2.BindLabel(vh)
    _ = try cb2.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    live := try cb2.Build()
    g2 := try BldRunBuild(&arena, &live, profs[..], BldThrowyHook(unused: 0), DefaultStepBudget)
    c1 := word.BoxInt32(11)
    c2 := word.BoxInt32(12)
    c3 := word.BoxInt32(13)
    exc3 := [BldForced(k: 1, w: c1), BldForced(k: 2, w: c2), BldForced(k: 3, w: word.Exc)]
    o3 := try BldRunForced(&arena, &g2, word.BoxInt32(1), 7, exc3[..])
    Assert(BldReturned(&o3, c1))
    exc4 := [BldForced(k: 1, w: c1), BldForced(k: 2, w: c2), BldForced(k: 3, w: c3), BldForced(k: 4, w: word.Exc)]
    o4 := try BldRunForced(&arena, &g2, word.BoxInt32(1), 7, exc4[..])
    Assert(BldReturned(&o4, c3))
}
