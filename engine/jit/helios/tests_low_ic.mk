// Why: IC-chain transpiling and host fast-call lowering must emit bounded shape dispatches, `BrandSlot` range checks, write-barriered field stores, and direct scalar/value host calls while rejecting unsafe shapes.
// What: `LowRecordIc`, `LowStub`, `LowChain`, `LowBuildIc`, `LowIcSource`, `LowRunObj`, `LowRunRecv`, `LowRunBrand`, `LowEmitCallSite`, `LowBuildHost`, and 8 `test` blocks.
// How: Exercises 1-to-5-stub IC chains, `IcMiss` ledger fallbacks, exotic shapes, `BrandSlot` guards, and `CallFast` fast-entry descriptors against IR interpreter outcomes.

import helios_ir
import layout
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word

/// Hand-recorded IC definition on `GetKeyed` (own data slot and native BrandSlot cases): case 0 guards
/// the receiver's shape and loads the slot at its offset; case 1 guards the brand range and the prototype chain's
/// cell and loads the member at its struct offset.
LowRecordIc(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.GetKeyed)))
    o := s.Operand(1)
    _ = s.Slot(sem.SlotKind.KeyedProp)
    c := s.IcCase("own-slot", sem.FbMono)
    obj := s.GuardObject(c, o)
    shape := s.Param(c, s.Attach(c, sem.AttachOp.ShapeOf, [obj][..]))
    off := s.Param(c, s.Attach(c, sem.AttachOp.SlotOffset, [obj][..]))
    _ = s.GuardShape(c, obj, shape)
    s.Return(c, s.LoadSlot(c, obj, off))
    cb := s.IcCase("brand-slot", sem.FbMono)
    bobj := s.GuardObject(cb, o)
    bshape := s.LoadShape(cb, bobj)
    lo := s.Param(cb, s.Attach(cb, sem.AttachOp.ShapeOf, [bobj][..]))
    hi := s.Param(cb, s.Attach(cb, sem.AttachOp.ShapeOf, [bobj][..]))
    cell := s.Param(cb, s.Attach(cb, sem.AttachOp.ShapeOf, [bobj][..]))
    moff := s.Param(cb, s.Attach(cb, sem.AttachOp.SlotOffset, [bobj][..]))
    _ = s.GuardBrandRange(cb, bshape, lo, hi)
    s.GuardValid(cb, sem.RealmSel.OfShape, cell)
    s.Return(cb, s.LoadMember(cb, bobj, moff))
    s.Otherwise("GenericGetKeyed")
}

// A stub record of case `case` with params `p`, linked to `next`, `len` stubs from it to the chain's end.
LowStub(case: u16, p: [4]u64, np: u8, next: u32, len: u8): ic.StubRecord {
    var r := LowGenericRecord(ic.StubKindGet)
    r.case_id = case
    r.next = next
    r.chain_len = len
    r.param_count = np
    for i in 0..int(np) {
        r.params[i] = p[i]
    }
    return r
}

// A table of `n` own-slot stubs at records 2 to n + 1, chained from record 2: stub k guards shape 100 + k and loads
// the slot at byte 16 + 8 k. The head's count is `n`.
LowChain(a: &Arena, n: int): layout.CompileError!mut []ic.StubRecord from a {
    var t := a.Slice[ic.StubRecord](n + 2) else { fail layout.CompileError.Internal() }
    t[0] = LowGenericRecord(ic.StubKindGet)
    t[1] = LowGenericRecord(ic.StubKindGet)
    for k in 0..n {
        next: u32 = if k == n - 1 { ic.GenericStub } else { Trunc[u32](k + 3) }
        t[k + 2] = LowStub(0, [100 + Cast[u64](k), 16 + 8 * Cast[u64](k), 0, 0], 2, next, Trunc[u8](n - k))
    }
    return t
}

// Builds `GetKeyed r3, r1, r2` over source `src` whose site's chain head is `head` and ledger word `ledger`, cell
// `held` holding, into `g`;
// returns the build's `deps`, copied into `a`.
LowBuildIc(a: &Arena, src: LowFake, head: u32, held: u32, ledger: u32, g: mut helios_ir.Graph): layout.CompileError![]Assumption from a {
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    LowEmitBinary(mut cb, ops.Op.GetKeyed, sem.SlotKind.KeyedProp) else { fail layout.CompileError.Internal() }
    rec := cb.Build() else { fail layout.CompileError.Internal() }
    profs := try LowProfile(a, sem.FbMono, ledger)
    profs[0].ic_head = head
    p := try LowBuild(a, &rec, profs[..], src, held, g, DefaultStepBudget)
    deps := p.Builder().Deps()
    var out := a.Slice[Assumption](deps.Len()) else { fail layout.CompileError.Internal() }
    for i, d in deps {
        out[i] = d
    }
    return out[..]
}

// The source of the IC definition `s` with chain table `t` and exotic shape `exotic`.
LowIcSource(s: &sem.Sem, t: []ic.StubRecord, exotic: u32): LowFake from s, t {
    return LowFake(rows: LowRowsOf(ops.Op.GetKeyed, s, ic.StubKindGet), records: t, exotic: exotic, host_target: 0xFFFF_FFFF, host: none)
}

// Runs `g` on receiver object `obj`, after setting its shape word (as `LoadField` and `CheckShape` read it) to `shape`
// and its field at byte `off` to `v`.
LowRunObj(a: &Arena, g: &helios_ir.Graph, obj: u32, shape: u64, off: u64, v: u64): layout.CompileError!Outcome from a {
    var m := try Model.New(a, 7, 10000)
    any := helios_ir.LocSet.Unknown()
    try m.Write(ModelClass.Field, u64(obj), 0, any, shape)
    try m.Write(ModelClass.Header, u64(obj), HeaderShape, any, shape)
    try m.Write(ModelClass.Field, u64(obj), off, any, v)
    ins := [word.Undefined, word.Undefined, 2, word.Undefined, word.EncodeObjectUnchecked(obj), word.BoxInt32(0)]
    return try Run(a, g, ins[..], mut m)
}

// Runs `g` on receiver word `recv`.
LowRunRecv(a: &Arena, g: &helios_ir.Graph, recv: u64): layout.CompileError!Outcome from a {
    var m := try Model.New(a, 7, 10000)
    ins := [word.Undefined, word.Undefined, 2, word.Undefined, recv, word.BoxInt32(0)]
    return try Run(a, g, ins[..], mut m)
}

// The live `LoadField`s of byte offset `off`.
LowFieldLoads(g: &helios_ir.Graph, off: u64): int {
    var n := 0
    for i in 0..g.NodeCount() {
        x := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, x) && g.Op(x) == helios_ir.Op.LoadField && g.NodeAt(x).imm == off {
            n += 1
        }
    }
    return n
}

test "L5-07 IC chains: four stubs dispatch on the shape with IcMiss; a fifth, or a megamorphic site, is CT7.3's probe call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    LowRecordIc(mut s)
    t4 := try LowChain(a, 4)
    var g := helios_ir.Graph.New(a)
    _ = try LowBuildIc(a, LowIcSource(&s, t4[..], 0), 2, BuildNoCell, 0, mut g)
    // One dispatch on the receiver's shape: the receiver's tag test, unbox, and shape load run once,
    // then one compare per stub (stub fields as constants), each stub's slot load inline, and IcMiss after.
    Assert(BldCount(&g, helios_ir.Op.TagTest) == 1 && BldCount(&g, helios_ir.Op.UnboxIndex) == 1 && LowFieldLoads(&g, 0) == 1)
    Assert(BldCount(&g, helios_ir.Op.Int32Eq) == 4 && BldCount(&g, helios_ir.Op.CheckShape) == 0)
    Assert(BldCount(&g, helios_ir.Op.LoadField) == 5 && BldCount(&g, helios_ir.Op.Branch) == 5)
    Assert(LowExitOf(&g, helios_ir.CheckKind.IcMiss) != helios_ir.NoNode && BldCount(&g, helios_ir.Op.CallStub) == 0)
    Assert(BldCount(&g, helios_ir.Op.Phi) == 1 && BldCount(&g, helios_ir.Op.CallGeneric) == 0)
    // The first and third stubs' shapes return their slots; an unknown shape, and a receiver that is no object, miss.
    o0 := try LowRunObj(a, &g, 9, 100, 16, word.BoxInt32(55))
    Assert(o0.kind == OutcomeKind.Returned && o0.value == word.BoxInt32(55))
    o1 := try LowRunObj(a, &g, 9, 102, 32, word.BoxInt32(77))
    Assert(o1.kind == OutcomeKind.Returned && o1.value == word.BoxInt32(77))
    o2 := try LowRunObj(a, &g, 9, 555, 32, word.BoxInt32(77))
    Assert(o2.kind == OutcomeKind.Exited && o2.check == helios_ir.CheckKind.IcMiss)
    o3 := try LowRunRecv(a, &g, word.BoxInt32(5))
    Assert(o3.kind == OutcomeKind.Exited && o3.check == helios_ir.CheckKind.IcMiss && o3.frames[0].offset == 0)
    // A fifth stub: the probe, a call of the kind's megamorphic record, no dispatch.
    t5 := try LowChain(a, 5)
    var g5 := helios_ir.Graph.New(a)
    _ = try LowBuildIc(a, LowIcSource(&s, t5[..], 0), 2, BuildNoCell, 0, mut g5)
    probe := BldFirst(&g5, helios_ir.Op.CallStub)
    Assert(probe != helios_ir.NoNode && g5.NodeAt(probe).imm == LowProbeImm(ic.StubKindGet))
    Assert(BldCount(&g5, helios_ir.Op.Int32Eq) == 0 && LowExitOf(&g5, helios_ir.CheckKind.IcMiss) == helios_ir.NoNode)
    var gm := helios_ir.Graph.New(a)
    _ = try LowBuildIc(a, LowIcSource(&s, t4[..], 0), ic.MegamorphicStub, BuildNoCell, 0, mut gm)
    Assert(BldCount(&gm, helios_ir.Op.CallStub) == 1 && BldCount(&gm, helios_ir.Op.Int32Eq) == 0)
}

test "L5-07 IC chains: one stub is checks; the ledger's IcMiss takes the generic call; an exotic shape is never shape-checked (PR4)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    LowRecordIc(mut s)
    t1 := try LowChain(a, 1)
    var g := helios_ir.Graph.New(a)
    _ = try LowBuildIc(a, LowIcSource(&s, t1[..], 0), 2, BuildNoCell, 0, mut g)
    shape := BldFirst(&g, helios_ir.Op.CheckShape)
    Assert(shape != helios_ir.NoNode && g.NodeAt(shape).check == helios_ir.CheckKind.Shape)
    Assert(g.ExtraRun(g.NodeAt(shape).imm).Len() == 1 && g.ExtraRun(g.NodeAt(shape).imm)[0] == 100)
    Assert(BldCount(&g, helios_ir.Op.Branch) == 0 && BldCount(&g, helios_ir.Op.Int32Eq) == 0)
    ld := BldFirst(&g, helios_ir.Op.LoadField)
    Assert(ld != helios_ir.NoNode && g.NodeAt(ld).imm == 16 && g.NodeAt(ld).effect == helios_ir.Effect.Read)
    o1 := try LowRunObj(a, &g, 9, 100, 16, word.True)
    Assert(o1.kind == OutcomeKind.Returned && o1.value == word.True)
    o2 := try LowRunObj(a, &g, 9, 101, 16, word.True)
    Assert(o2.kind == OutcomeKind.Exited && o2.check == helios_ir.CheckKind.Shape)
    // The ledger holds IcMiss: the stub's guards branch to the generic call; no check, no miss exit.
    var gl := helios_ir.Graph.New(a)
    _ = try LowBuildIc(a, LowIcSource(&s, t1[..], 0), 2, BuildNoCell, BuildLedgerBit(helios_ir.CheckKind.IcMiss), mut gl)
    Assert(BldCount(&gl, helios_ir.Op.CheckShape) == 0 && BldCount(&gl, helios_ir.Op.Int32Eq) == 1)
    Assert(LowExitOf(&gl, helios_ir.CheckKind.IcMiss) == helios_ir.NoNode && BldCount(&gl, helios_ir.Op.CallGeneric) == 1)
    // The shape is exotic (a WindowProxy's, PR4): no shape check at all, the generic call.
    var gx := helios_ir.Graph.New(a)
    _ = try LowBuildIc(a, LowIcSource(&s, t1[..], 100), 2, BuildNoCell, 0, mut gx)
    Assert(BldCount(&gx, helios_ir.Op.CheckShape) == 0 && BldCount(&gx, helios_ir.Op.Int32Eq) == 0)
    Assert(BldCount(&gx, helios_ir.Op.CallGeneric) == 1)
    // A record holding fewer params than its case expects would read 0 for the slot offset (the cell header):
    // treat the site as generic.
    t1[2].param_count = 1
    var gp := helios_ir.Graph.New(a)
    _ = try LowBuildIc(a, LowIcSource(&s, t1[..], 0), 2, BuildNoCell, 0, mut gp)
    Assert(BldCount(&gp, helios_ir.Op.LoadField) == 0 && BldCount(&gp, helios_ir.Op.CallGeneric) == 1)
}

test "L5-07 IC chains: a BrandSlot stub is CheckBrandRange and the inline member load, no call (06 B11)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    LowRecordIc(mut s)
    var t := a.Slice[ic.StubRecord](3) else { fail layout.CompileError.Internal() }
    t[0] = LowGenericRecord(ic.StubKindGet)
    t[1] = LowGenericRecord(ic.StubKindGet)
    // Brands [40, 47], the prototype chain's cell 5, the member at byte 24.
    t[2] = LowStub(1, [40, 47, 5, 24], 4, ic.GenericStub, 1)
    var g := helios_ir.Graph.New(a)
    deps := try LowBuildIc(a, LowIcSource(&s, t[..], 0), 2, 5, 0, mut g)
    br := BldFirst(&g, helios_ir.Op.CheckBrandRange)
    Assert(br != helios_ir.NoNode && g.NodeAt(br).imm == (u64(40) << 32 | 47) && g.NodeAt(br).check == helios_ir.CheckKind.BrandRange)
    ld := BldFirst(&g, helios_ir.Op.LoadRaw)
    Assert(ld != helios_ir.NoNode && g.NodeAt(ld).imm == 24 && g.Op(g.Input(ld, 0)) == helios_ir.Op.DecodeIndex)
    // The guard of the chain cell is an assumption; the shape is never loaded and nothing is called.
    Assert(deps.Len() == 1 && deps[0].cell == 5 && !deps[0].cluster)
    Assert(BldCount(&g, helios_ir.Op.LoadField) == 0 && BldCount(&g, helios_ir.Op.CallGeneric) == 0)
    Assert(BldCount(&g, helios_ir.Op.CallRuntime) == 0 && BldCount(&g, helios_ir.Op.CallStub) == 0)
    // The check reads the brand id: a wrapper of brand 44 loads its member, one of brand 48 exits BrandRange.
    o1 := try LowRunBrand(a, &g, 44, word.BoxInt32(8))
    Assert(o1.kind == OutcomeKind.Returned && o1.value == word.BoxInt32(8))
    o2 := try LowRunBrand(a, &g, 48, word.BoxInt32(8))
    Assert(o2.kind == OutcomeKind.Exited && o2.check == helios_ir.CheckKind.BrandRange)
    // A broken cell: the stub can never match, so the site is generic.
    var g2 := helios_ir.Graph.New(a)
    _ = try LowBuildIc(a, LowIcSource(&s, t[..], 0), 2, BuildNoCell, 0, mut g2)
    Assert(BldCount(&g2, helios_ir.Op.CheckBrandRange) == 0 && BldCount(&g2, helios_ir.Op.CallGeneric) == 1)
    // A brand range has no branch form (comparing the shape id would let an object of another layout reach
    // the raw member load): with the ledger holding BrandRange, or in a dispatch, the site is generic.
    var gl := helios_ir.Graph.New(a)
    _ = try LowBuildIc(a, LowIcSource(&s, t[..], 0), 2, 5, BuildLedgerBit(helios_ir.CheckKind.BrandRange), mut gl)
    Assert(BldCount(&gl, helios_ir.Op.LoadRaw) == 0 && BldCount(&gl, helios_ir.Op.Uint32Le) == 0 && BldCount(&gl, helios_ir.Op.CallGeneric) == 1)
    var t2 := a.Slice[ic.StubRecord](4) else { fail layout.CompileError.Internal() }
    t2[0] = t[0]
    t2[1] = t[1]
    t2[2] = LowStub(1, [40, 47, 5, 24], 4, 3, 2)
    t2[3] = LowStub(0, [100, 16, 0, 0], 2, ic.GenericStub, 1)
    var gd := helios_ir.Graph.New(a)
    _ = try LowBuildIc(a, LowIcSource(&s, t2[..], 0), 2, 5, 0, mut gd)
    Assert(BldCount(&gd, helios_ir.Op.LoadRaw) == 0 && BldCount(&gd, helios_ir.Op.Int32Eq) == 0 && BldCount(&gd, helios_ir.Op.CallGeneric) == 1)
}

// Runs `g` on native wrapper 9 of brand id `brand`, its member word at byte 24 `v`.
LowRunBrand(a: &Arena, g: &helios_ir.Graph, brand: u64, v: u64): layout.CompileError!Outcome from a {
    var m := try Model.New(a, 7, 10000)
    any := helios_ir.LocSet.Unknown()
    try m.Write(ModelClass.Header, 9, HeaderBrand, any, brand)
    try m.Write(ModelClass.Raw, InterpCageBase +% 9 * 8 +% 24, 0, any, v)
    ins := [word.Undefined, word.Undefined, 2, word.Undefined, word.EncodeObjectUnchecked(9), word.BoxInt32(0)]
    return try Run(a, g, ins[..], mut m)
}

test "L5-07 IC chains: a BrandSlot store stub is CheckBrandRange and the barriered inline member store, no call (06 B11)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // SetKeyed's native BrandSlot case: the brand range, the prototype chain's cell, and `StoreMember` at p3.
    var s := sem.Sem.New(a)
    s.Begin(Cast[int](ops.OpCode(ops.Op.SetKeyed)))
    o := s.Operand(0)
    v := s.Operand(2)
    _ = s.Slot(sem.SlotKind.KeyedProp)
    c := s.IcCase("brand-slot-set", sem.FbMono)
    obj := s.GuardObject(c, o)
    shape := s.LoadShape(c, obj)
    lo := s.Param(c, s.Attach(c, sem.AttachOp.ShapeOf, [obj][..]))
    hi := s.Param(c, s.Attach(c, sem.AttachOp.ShapeOf, [obj][..]))
    cell := s.Param(c, s.Attach(c, sem.AttachOp.ShapeOf, [obj][..]))
    off := s.Param(c, s.Attach(c, sem.AttachOp.SlotOffset, [obj][..]))
    _ = s.GuardBrandRange(c, shape, lo, hi)
    s.GuardValid(c, sem.RealmSel.OfShape, cell)
    s.Return(c, s.StoreMember(c, obj, off, v))
    s.Otherwise("GenericSetKeyed")
    var t := a.Slice[ic.StubRecord](3) else { fail layout.CompileError.Internal() }
    t[0] = LowGenericRecord(ic.StubKindSet)
    t[1] = LowGenericRecord(ic.StubKindSet)
    t[2] = LowStub(0, [40, 47, 5, 24], 4, ic.GenericStub, 1)
    t[2].kind = ic.StubKindSet
    src := LowFake(rows: LowRowsOf(ops.Op.SetKeyed, &s, ic.StubKindSet), records: t[..], exotic: 0xFFFF_FFFF, host_target: 0xFFFF_FFFF, host: none)
    // A = 3: `SetKeyed r1, r2, r3, s0; Return r3`.
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 3)
    cb.SetRegisters(0, 0)
    s0 := cb.AllocSlot(sem.SlotKind.KeyedProp) else { fail layout.CompileError.Internal() }
    _ = cb.Emit(ops.Op.SetKeyed, [lumen.OpReg(1), lumen.OpReg(2), lumen.OpReg(3), lumen.OpSlot(s0)][..]) else { fail layout.CompileError.Internal() }
    _ = cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..]) else { fail layout.CompileError.Internal() }
    rec := cb.Build() else { fail layout.CompileError.Internal() }
    profs := try LowProfile(a, sem.FbMono, 0)
    profs[0].ic_head = 2
    var g := helios_ir.Graph.New(a)
    _ = try LowBuild(a, &rec, profs[..], src, 5, mut g, DefaultStepBudget)
    st := BldFirst(&g, helios_ir.Op.StoreRaw)
    Assert(st != helios_ir.NoNode && g.NodeAt(st).imm == 24 && g.Op(g.Input(st, 0)) == helios_ir.Op.DecodeIndex)
    Assert(g.NodeAt(st).effect == helios_ir.Effect.Write && g.NodeAt(st).flags == helios_ir.StoreBarrier)
    Assert(BldFirst(&g, helios_ir.Op.CheckBrandRange) != helios_ir.NoNode && BldCount(&g, helios_ir.Op.LoadField) == 0)
    Assert(BldCount(&g, helios_ir.Op.CallGeneric) == 0 && BldCount(&g, helios_ir.Op.CallRuntime) == 0)
    // A wrapper of brand 44 takes the store; one of brand 48 exits before it.
    var m := try Model.New(a, 7, 10000)
    any := helios_ir.LocSet.Unknown()
    try m.Write(ModelClass.Header, 9, HeaderBrand, any, 44)
    ins := [word.Undefined, word.Undefined, 3, word.Undefined, word.EncodeObjectUnchecked(9), word.BoxInt32(1), word.BoxInt32(42)]
    out := try Run(a, &g, ins[..], mut m)
    Assert(out.kind == OutcomeKind.Returned && out.value == word.BoxInt32(42))
    Assert(m.Read(ModelClass.Raw, InterpCageBase +% 9 * 8 +% 24, 0, helios_ir.LocSet.Empty()) == word.BoxInt32(42))
    var m2 := try Model.New(a, 7, 10000)
    try m2.Write(ModelClass.Header, 9, HeaderBrand, any, 48)
    out2 := try Run(a, &g, ins[..], mut m2)
    Assert(out2.kind == OutcomeKind.Exited && out2.check == helios_ir.CheckKind.BrandRange)
}

/// A = 2, three registers: `Call r3, r1, r2, (r4, r5), s0; Return r3`: `r1` called with `this` `r2` and two arguments.
LowEmitCallSite(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(3, 3)
    s0 := try cb.AllocSlot(sem.SlotKind.Call)
    _ = try cb.Emit(ops.Op.Call, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpRegRun(4, 2), lumen.OpSlot(s0)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
}

// Builds the call with a site whose feedback names function 77, a host `Add` of fast entry 5, arity `arity`,
// descriptor flags `flags` and value-word parameters when `values`, into `g`.
LowBuildHost(a: &Arena, arity: u8, flags: u8, values: bool, g: mut helios_ir.Graph): layout.CompileError!void {
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    LowEmitCallSite(mut cb) else { fail layout.CompileError.Internal() }
    rec := cb.Build() else { fail layout.CompileError.Internal() }
    profs := try LowProfile(a, sem.FbNone, 0)
    profs[0].ntargets = 1
    profs[0].targets[0] = 77
    var s := sem.Sem.New(a)
    var src := try LowFakeOf(a, LowRowsOf(ops.Op.Add, &s, LowNoIcKind))
    src.host_target = 77
    src.host = some(LowHostFast(entry: 5, arity: arity, flags: flags, values: values))
    _ = try LowBuild(a, &rec, profs[..], src, BuildNoCell, g, DefaultStepBudget)
}

test "L5-07 host calls: a bound Add calls its fast entry, no argument array, no handle scope, no safepoint (06 B1, B3)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // `Add(a: octavian.Value, b: octavian.Value): octavian.Value`: an entry that takes and returns value words.
    var g := helios_ir.Graph.New(a)
    try LowBuildHost(a, 2, 0, true, mut g)
    c := BldFirst(&g, helios_ir.Op.CallFast)
    Assert(c != helios_ir.NoNode && g.NodeAt(c).imm == LowHostEntryBit | 5 && LowIsHostEntry(g.NodeAt(c).imm))
    // The closure, `this` and the two arguments in place: no array, no generic call, no JS call.
    Assert(g.InputCount(c) == 4 && g.Op(g.Input(c, 0)) == helios_ir.Op.Param && g.NodeAt(g.Input(c, 0)).imm == helios_ir.ParamArg0)
    Assert(BldCount(&g, helios_ir.Op.AllocArray) == 0 && BldCount(&g, helios_ir.Op.AllocArguments) == 0)
    Assert(BldCount(&g, helios_ir.Op.CallGeneric) == 0 && BldCount(&g, helios_ir.Op.CallJs) == 0)
    // B3: the descriptor says it cannot collect or run script: no safepoint, and it cannot fail: no sentinel test.
    Assert(!g.IsSafepoint(c) && BldCount(&g, helios_ir.Op.ReturnSentinel) == 0)
    // Function (the feedback's function index) and SameRealm guard the closure.
    f := BldFirst(&g, helios_ir.Op.CheckFunction)
    Assert(f != helios_ir.NoNode && g.NodeAt(f).imm == 77 && BldFirst(&g, helios_ir.Op.CheckSameRealm) != helios_ir.NoNode)
    // B4: a descriptor that may fail keeps the sentinel test (TERM first, then EXC).
    var g2 := helios_ir.Graph.New(a)
    try LowBuildHost(a, 2, helios_ir.CallMayThrow, true, mut g2)
    Assert(BldCount(&g2, helios_ir.Op.ReturnSentinel) == 2 && !g2.IsSafepoint(BldFirst(&g2, helios_ir.Op.CallFast)))
    // A call with another argument count than the fast entry's arity is the generic call.
    var g3 := helios_ir.Graph.New(a)
    try LowBuildHost(a, 3, 0, true, mut g3)
    Assert(BldCount(&g3, helios_ir.Op.CallFast) == 0 && BldCount(&g3, helios_ir.Op.CallGeneric) == 1)
}

test "L5-07 host calls: an entry of unboxed scalars, or a descriptor that may collect, stays the generic call (06 B1)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // Host `Add(a: f64, b: f64): f64` takes unboxed doubles: tagged operands would add NaN-box bits,
    // and `CallFast`'s operands are value words.
    var g := helios_ir.Graph.New(a)
    try LowBuildHost(a, 2, 0, false, mut g)
    Assert(BldCount(&g, helios_ir.Op.CallFast) == 0 && BldCount(&g, helios_ir.Op.CheckFunction) == 0)
    Assert(BldCount(&g, helios_ir.Op.CallGeneric) == 1)
    // A function that may collect or run script is not `fast_ok` and has no fast entry.
    for flags in [helios_ir.CallMayCollect, helios_ir.CallMayRunScript] {
        var g2 := helios_ir.Graph.New(a)
        try LowBuildHost(a, 2, flags, true, mut g2)
        Assert(BldCount(&g2, helios_ir.Op.CallFast) == 0 && BldCount(&g2, helios_ir.Op.CallGeneric) == 1)
    }
}

test "L5-07 IC chains: a store stub is a Write StoreField with the barrier and its field's class; the op writes no register" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // SetKeyed's own data slot case: `GuardObject o`, the shape guard, and `StoreSlot` at p1.
    var s := sem.Sem.New(a)
    s.Begin(Cast[int](ops.OpCode(ops.Op.SetKeyed)))
    o := s.Operand(0)
    v := s.Operand(2)
    _ = s.Slot(sem.SlotKind.KeyedProp)
    c := s.IcCase("own-slot-set", sem.FbMono)
    obj := s.GuardObject(c, o)
    shape := s.Param(c, s.Attach(c, sem.AttachOp.ShapeOf, [obj][..]))
    off := s.Param(c, s.Attach(c, sem.AttachOp.SlotOffset, [obj][..]))
    _ = s.GuardShape(c, obj, shape)
    s.Return(c, s.StoreSlot(c, obj, off, v))
    s.Otherwise("GenericSetKeyed")
    var t := a.Slice[ic.StubRecord](3) else { fail layout.CompileError.Internal() }
    t[0] = LowGenericRecord(ic.StubKindSet)
    t[1] = LowGenericRecord(ic.StubKindSet)
    t[2] = LowStub(0, [300, 40, 0, 0], 2, ic.GenericStub, 1)
    t[2].kind = ic.StubKindSet
    src := LowFake(rows: LowRowsOf(ops.Op.SetKeyed, &s, ic.StubKindSet), records: t[..], exotic: 0xFFFF_FFFF, host_target: 0xFFFF_FFFF, host: none)
    // A = 3: `SetKeyed r1, r2, r3, s0; Return r3`.
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 3)
    cb.SetRegisters(0, 0)
    s0 := cb.AllocSlot(sem.SlotKind.KeyedProp) else { fail layout.CompileError.Internal() }
    _ = cb.Emit(ops.Op.SetKeyed, [lumen.OpReg(1), lumen.OpReg(2), lumen.OpReg(3), lumen.OpSlot(s0)][..]) else { fail layout.CompileError.Internal() }
    _ = cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..]) else { fail layout.CompileError.Internal() }
    rec := cb.Build() else { fail layout.CompileError.Internal() }
    profs := try LowProfile(a, sem.FbMono, 0)
    profs[0].ic_head = 2
    var g := helios_ir.Graph.New(a)
    _ = try LowBuild(a, &rec, profs[..], src, BuildNoCell, mut g, DefaultStepBudget)
    st := BldFirst(&g, helios_ir.Op.StoreField)
    Assert(st != helios_ir.NoNode && g.NodeAt(st).effect == helios_ir.Effect.Write && g.NodeAt(st).imm == 40)
    Assert(g.NodeAt(st).flags == helios_ir.StoreBarrier && g.NodeAt(st).locs.bits == helios_ir.LocSet.Field(0, 40).bits)
    Assert(BldCount(&g, helios_ir.Op.Phi) == 0 && BldCount(&g, helios_ir.Op.CallGeneric) == 0)
    // The run writes the slot: the model's cell holds the stored value.
    var m := try Model.New(a, 7, 10000)
    try m.Write(ModelClass.Header, 9, HeaderShape, helios_ir.LocSet.Unknown(), 300)
    ins := [word.Undefined, word.Undefined, 3, word.Undefined, word.EncodeObjectUnchecked(9), word.BoxInt32(1), word.BoxInt32(42)]
    out := try Run(a, &g, ins[..], mut m)
    Assert(out.kind == OutcomeKind.Returned && out.value == word.BoxInt32(42))
    Assert(m.Read(ModelClass.Field, 9, 40, helios_ir.LocSet.Empty()) == word.BoxInt32(42))
}

test "HI1 IC lowering: feedback and every inlined record must have the opcode's kind" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    LowRecordIc(mut s)
    t := try LowChain(a, 2)
    t[3].kind = ic.StubKindSet
    var g := helios_ir.Graph.New(a)
    _ = try LowBuildIc(a, LowIcSource(&s, t[..], 0), 2, BuildNoCell, 0, mut g)
    Assert(BldCount(&g, helios_ir.Op.CallGeneric) == 1 && BldCount(&g, helios_ir.Op.LoadField) == 0)
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    try LowEmitBinary(mut cb, ops.Op.GetKeyed, sem.SlotKind.Prop)
    rec := try cb.Build()
    profs := try LowProfile(a, sem.FbMono, 0)
    profs[0].ic_head = 2
    var bad := helios_ir.Graph.New(a)
    match LowBuild(a, &rec, profs[..], LowIcSource(&s, t[..], 0), BuildNoCell, mut bad, DefaultStepBudget) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Internal) }
    }
}
