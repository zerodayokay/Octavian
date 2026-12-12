// Why: Spectrum lowering verifier rows must validate constants, Fallback confinement, and host-call safepoints.
//
// What: 6 unit tests covering CheckLowConsts, CheckLowHostCalls, and full lowered graphs including IC chains.
//
// How: checks admitted primitive/canonical-NaN/public-cell constants, rejects private/unlisted/non-canonical
// constants and leaked Fallback words, and verifies host-call safepoint flags match descriptor flags.

import helios
import helios_ir
import layout
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word

// Public cells: exactly `public` is public.
struct LowPublic {
    public: u32
}

impl LowPublicCells for LowPublic {
    IsPublic(&self, index: u32): bool {
        return index == self.public
    }
}

// One block returning `undefined` after a constant `op` of immediate `imm`; returns the constant.
LowConstGraph(g: mut helios_ir.Graph, op: helios_ir.Op, rep: helios_ir.Rep, imm: u64): layout.CompileError!helios_ir.NodeId {
    b := try g.AddBlock()
    c := try g.AddImm(b, op, rep, imm, helios_ir.NoInputs)
    u := try g.AddImm(b, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    _ = try g.SetReturn(b, u)
    return c
}

// True when J5's row fires, on the constant, over a one-constant graph; `refs` the constant-reference list, cell 7
// public. (The graph's other constant, `undefined`, is always admitted.)
LowConstFires(a: &Arena, op: helios_ir.Op, rep: helios_ir.Rep, imm: u64, refs: []u32): layout.CompileError!bool {
    var g := helios_ir.Graph.New(a)
    c := try LowConstGraph(mut g, op, rep, imm)
    f := CheckLowConsts(&g, refs, &LowPublic(public: 7)) else { return false }
    return f.row == LowRow.Consts && f.node == c
}

test "L5-07 J5 row: constants of J5's kinds pass; a reference word, a stray NaN and an unlisted or private cage index fail" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    refs: [1]u32 = [7]
    // The kinds J5 admits: int32 and double words, specials, raw words, a listed public cage index.
    Assert(!(try LowConstFires(a, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(-5), &refs)))
    Assert(!(try LowConstFires(a, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Box(2.5), &refs)))
    Assert(!(try LowConstFires(a, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.CanonicalNaN, &refs)))
    Assert(!(try LowConstFires(a, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Hole, &refs)))
    Assert(!(try LowConstFires(a, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0xDEAD_BEEF, &refs)))
    Assert(!(try LowConstFires(a, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, word.CanonicalNaN, &refs)))
    // V1's other canonical NaN, which the constant folder makes (review R7), and the Fallback word a runtime call's
    // result is compared with (review R1).
    Assert(!(try LowConstFires(a, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, word.CanonicalPosNaN, &refs)))
    Assert(!(try LowConstFires(a, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, helios.LowFallbackWord, &refs)))
    Assert(!(try LowConstFires(a, helios_ir.Op.ConstIndex32, helios_ir.Rep.Index32, 7, &refs)))
    // Seeded violations: an object reference word, a sentinel, a non-canonical NaN (as a tagged and a raw double),
    // a cage index not listed, a listed index whose cell is private.
    Assert(try LowConstFires(a, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.EncodeObjectUnchecked(7), &refs))
    Assert(try LowConstFires(a, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Exc, &refs))
    Assert(try LowConstFires(a, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, 0x7FF0_0000_0000_0001, &refs))
    Assert(try LowConstFires(a, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, 0x7FF8_0000_0000_0001, &refs))
    Assert(try LowConstFires(a, helios_ir.Op.ConstIndex32, helios_ir.Rep.Index32, 8, &refs))
    private: [1]u32 = [9]
    Assert(try LowConstFires(a, helios_ir.Op.ConstIndex32, helios_ir.Rep.Index32, 9, &private))
}

test "L5-07 J5 row: the Fallback word is only ever compared; returned, or named by a frame state, it fails" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    no_refs: [1]u32 = [0]
    pub := LowPublic(public: 0)
    // Compared with a value by `TaggedEq`, as a runtime call's result is: admitted.
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    fb := try g.AddImm(b, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, helios.LowFallbackWord, helios_ir.NoInputs)
    u := try g.AddImm(b, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    _ = try g.Add(b, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, &[u, fb])
    r := try g.SetReturn(b, u)
    Assert(CheckLowConsts(&g, no_refs[0..0], &pub).IsNone())
    // Seeded: the word returned as the function's value.
    try g.SetInput(r, 0, fb)
    f1 := CheckLowConsts(&g, no_refs[0..0], &pub) else { fail layout.CompileError.Internal() }
    Assert(f1.row == LowRow.Consts && f1.node == r)
    // Seeded: the word named by a frame state, which an exit would write into a Lumen register.
    try g.SetInput(r, 0, u)
    // The four header values, then register 1.
    vals := [u, u, u, u, fb]
    _ = try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, &vals)
    f2 := CheckLowConsts(&g, no_refs[0..0], &pub) else { fail layout.CompileError.Internal() }
    Assert(f2.row == LowRow.Consts && f2.node == fb)
}

// A source of one operation's rows, an IC chain's records by index, and one host function, target 77, fast entry
// 5, of value-word parameters and descriptor flags `flags`.
plain view struct LowHostSrc {
    rows: helios.LowRows
    records: []ic.StubRecord
    flags: u8
}

impl helios.LowSource for LowHostSrc {
    Rows(&self, op: ops.Op): ?helios.LowRows {
        return if op == self.rows.op { some(self.rows) } else { none }
    }

    Record(&self, kind: u8, index: u32): ic.StubRecord {
        return if int(index) < self.records.Len() { self.records[int(index)] } else { helios.LowGenericRecord(kind) }
    }

    Exotic(&self, shape: u32): bool {
        return false
    }

    NativeBase(&self): u32 {
        return helios.LowNoOrdinal
    }

    HostFast(&self, target: u32): ?helios.LowHostFast {
        return if target == 77 { some(helios.LowHostFast(entry: 5, arity: 2, flags: self.flags, values: true, arg_guards: 0)) } else { none }
    }

    HostEntry(&self, entry: u32): ?helios.LowHostFast {
        return if entry == 5 { some(helios.LowHostFast(entry: 5, arity: 2, flags: self.flags, values: true, arg_guards: 0)) } else { none }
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

    GlobalInfo(&self, fn_index: u32, pc: u32, key_atom: u32): ?helios.LowGlobalInfo {
        _ = fn_index
        _ = pc
        _ = key_atom
        return none
    }

    ShapeKind(&self, shape_id: u32): helios.LowShapeKind {
        _ = shape_id
        return helios.LowShapeKind.Ordinary
    }

    ObjectBoilerplateShape(&self, blueprint_shape: u32): ?u32 {
        _ = blueprint_shape
        return none
    }

    ViewLength(&self, key_atom: u32, entry: &ic.PropIcEntry): ?helios.LowViewLength {
        _ = key_atom
        _ = entry
        return none
    }

    BrandAccessor(&self, fn_index: u32, pc: u32): ?helios.LowBrandAccessor {
        _ = fn_index
        _ = pc
        return none
    }

    JsFastTarget(&self, target: u32): ?helios.LowJsFast {
        _ = target
        return none
    }

    AtomicsFeedback(&self, fn_index: u32, pc: u32): ?helios.LowAtomicsInfo {
        _ = fn_index
        _ = pc
        return none
    }

    PublicAtom(&self, atom_id: u32): ?u32 {
        _ = atom_id
        return none
    }

    DataBufferFeedback(&self, fn_index: u32, pc: u32): ?helios.LowDataBufferInfo {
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

    ClosureDesc(&self, child_fn_index: u32): ?helios.LowClosureDesc from self {
        _ = child_fn_index
        return none
    }

    AddInlineProtoCell(&self, shape_id: u32, key_atom: u32): u32 {
        _ = shape_id
        _ = key_atom
        return helios.BuildNoCell
    }

    WasmInlineSite(&self, fn_index: u32, pc: u32): ?helios.LowWasmInlineBody {
        _ = fn_index
        _ = pc
        return none
    }
}

// Validity cells that hold none.
struct LowNoHeld {
    unused: u8
}

impl helios.ValidityCells for LowNoHeld {
    Holds(&self, cell: helios.Assumption): bool {
        return false
    }
}

// An empty record table in `a`.
LowNoRecords(a: &Arena): layout.CompileError![]ic.StubRecord from a {
    t := a.Slice[ic.StubRecord](0) else { fail layout.CompileError.Internal() }
    return t[..]
}

/// `Add`'s int32, double and BigInt cases, recorded by hand (03 3.4).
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

/// A = 2, three registers: `Add r3, r1, r2, s0; Call r4, r1, r2, (r3, r5), s1; Return r4`, the add's profile of
/// `types`, the call's naming target 77.
LowEmitAddCall(a: &Arena, cb: mut lumen.CodeBuilder, types: u32): layout.CompileError!mut []helios.SiteProfile from a {
    cb.SetRegisters(3, 3)
    s0 := cb.AllocSlot(sem.SlotKind.Arith) else { fail layout.CompileError.Internal() }
    s1 := cb.AllocSlot(sem.SlotKind.Call) else { fail layout.CompileError.Internal() }
    _ = cb.Emit(ops.Op.Add, &[lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(s0)]) else { fail layout.CompileError.Internal() }
    _ = cb.Emit(ops.Op.Call, &[lumen.OpReg(4), lumen.OpReg(1), lumen.OpReg(2), lumen.OpRegRun(3, 2), lumen.OpSlot(s1)]) else { fail layout.CompileError.Internal() }
    _ = cb.Emit(ops.Op.Return, &[lumen.OpReg(4)]) else { fail layout.CompileError.Internal() }
    var p := a.Slice[helios.SiteProfile](2) else { fail layout.CompileError.Internal() }
    p[0] = helios.BuildEmptyProfile()
    p[0].types = types
    p[1] = helios.BuildEmptyProfile()
    p[1].ntargets = 1
    p[1].targets[0] = 77
    return p
}

test "L5-07 rows: a lowered graph passes the SSA rows, CT4.1, CT11.3, J23, J24, J5 and B3" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    LowRecordAdd(mut s)
    src := LowHostSrc(rows: helios.LowRowsOf(ops.Op.Add, &s, helios.LowNoIcKind), records: try LowNoRecords(a), flags: helios_ir.CallMayThrow)
    // The BigInt case's runtime call and its Fallback test to the generic call pass too.
    for types in [sem.FbInt32, sem.FbInt32 | sem.FbDouble, sem.FbBigInt, sem.FbDouble | sem.FbBigInt] {
        var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
        profs := try LowEmitAddCall(a, mut cb, types)
        rec := cb.Build() else { fail layout.CompileError.Internal() }
        var g := helios_ir.Graph.New(a)
        var b := helios.Builder.New(a, helios.CompileInput(rec: &rec, profiles: profs[..]), helios.BuildFrame.Outer())
        try b.EnterDefault(mut g)
        var p := helios.BuildPass.New(a, b, helios.LowSpectrum.New(a, src), LowNoHeld(unused: 0), 0)
        _ = try helios.RunStepped(mut p, mut g, helios.DefaultStepBudget)
        bb := p.Builder()
        // Only the runtime call's Fallback answer reaches the generic call.
        bigint := (types & sem.FbBigInt) != 0
        Assert(BldFirstOp(&g, helios_ir.Op.CallFast) != helios_ir.NoNode && (BldFirstOp(&g, helios_ir.Op.CallGeneric) != helios_ir.NoNode) == bigint)
        Assert((BldFirstOp(&g, helios_ir.Op.CallRuntime) != helios_ir.NoNode) == bigint)
        Assert((try FirstFinding(&g, a)).IsNone())
        Assert((try CheckBuildFrameStates(&g, bb, a)).IsNone())
        Assert((try CheckBuildTerm(&g, bb.HandlerBlocks(), a)).IsNone())
        Assert(CheckBuildLedger(&g, bb.Ledger()).IsNone())
        Assert((try CheckBuildEager(&g, bb.Marks(), a)).IsNone())
        no_refs: [1]u32 = [0]
        Assert(CheckLowConsts(&g, no_refs[0..0], &LowPublic(public: 0)).IsNone())
        Assert(CheckLowHostCalls(&g, &src).IsNone())
    }
}

test "L5-07 B3 row: a host fast call is a safepoint exactly when its descriptor may collect or run script" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    LowRecordAdd(mut s)
    rows := helios.LowRowsOf(ops.Op.Add, &s, helios.LowNoIcKind)
    for flags in [u8(0), helios_ir.CallMayThrow] {
        src := LowHostSrc(rows: rows, records: try LowNoRecords(a), flags: flags)
        var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
        profs := try LowEmitAddCall(a, mut cb, sem.FbInt32)
        rec := cb.Build() else { fail layout.CompileError.Internal() }
        var g := helios_ir.Graph.New(a)
        var b := helios.Builder.New(a, helios.CompileInput(rec: &rec, profiles: profs[..]), helios.BuildFrame.Outer())
        try b.EnterDefault(mut g)
        var p := helios.BuildPass.New(a, b, helios.LowSpectrum.New(a, src), LowNoHeld(unused: 0), 0)
        _ = try helios.RunStepped(mut p, mut g, helios.DefaultStepBudget)
        c := BldFirstOp(&g, helios_ir.Op.CallFast)
        Assert(c != helios_ir.NoNode && !g.IsSafepoint(c) && CheckLowHostCalls(&g, &src).IsNone())
        // Seed: a descriptor that may collect against the call lowered as none (a collection inside it would find
        // no stack map).
        collecting := LowHostSrc(rows: rows, records: src.records, flags: flags | helios_ir.CallMayCollect)
        Assert(CheckLowHostCalls(&g, &collecting).IsSome())
        // Seed: the call made a safepoint against its descriptor (a stack map where B3 forbids one).
        try g.SetFlags(c, g.NodeAt(c).flags ^ helios_ir.CallMayCollect)
        f := CheckLowHostCalls(&g, &src)
        Assert(f.IsSome())
        found := f else { continue }
        Assert(found.row == LowRow.HostCalls && found.node == c)
        // A host entry with no descriptor is found too.
        try g.SetFlags(c, g.NodeAt(c).flags ^ helios_ir.CallMayCollect)
        try g.SetImm(c, helios.LowHostEntryBit | 9)
        Assert(CheckLowHostCalls(&g, &src).IsSome())
    }
}
/// An IC definition on `GetKeyed`: case 0 the own data slot (03 3.7), case 1 the native BrandSlot member.
LowRecordIc(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.GetKeyed)))
    o := s.Operand(1)
    _ = s.Slot(sem.SlotKind.KeyedProp)
    c := s.IcCase("own-slot", sem.FbMono)
    obj := s.GuardObject(c, o)
    shape := s.Param(c, s.Attach(c, sem.AttachOp.ShapeOf, &[obj]))
    off := s.Param(c, s.Attach(c, sem.AttachOp.SlotOffset, &[obj]))
    _ = s.GuardShape(c, obj, shape)
    s.Return(c, s.LoadSlot(c, obj, off))
    cb := s.IcCase("brand-slot", sem.FbMono)
    bobj := s.GuardObject(cb, o)
    bshape := s.LoadShape(cb, bobj)
    lo := s.Param(cb, s.Attach(cb, sem.AttachOp.ShapeOf, &[bobj]))
    hi := s.Param(cb, s.Attach(cb, sem.AttachOp.ShapeOf, &[bobj]))
    moff := s.Param(cb, s.Attach(cb, sem.AttachOp.SlotOffset, &[bobj]))
    _ = s.GuardBrandRange(cb, bshape, lo, hi)
    s.Return(cb, s.LoadMember(cb, bobj, moff))
    s.Otherwise("GenericGetKeyed")
}

test "L5-07 rows: a transpiled chain (three shape stubs behind one receiver test, a lone BrandSlot stub) passes the SSA rows, J24 and J5" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    LowRecordIc(mut s)
    // Records 2 to 4: three own-slot stubs (one case, so one value table: a stub must not reuse a node an earlier
    // stub made after its first guard, which does not dominate it; the prelude's do); record 5 alone, one BrandSlot
    // stub (checks: a brand range has no branch form).
    var t := a.Slice[ic.StubRecord](6) else { fail layout.CompileError.Internal() }
    for i in 0..6 {
        t[i] = helios.LowGenericRecord(ic.StubKindGet)
    }
    for k in 0..3 {
        t[2 + k].case_id = 0
        t[2 + k].next = if k == 2 { ic.GenericStub } else { Trunc[u32](3 + k) }
        t[2 + k].chain_len = Trunc[u8](3 - k)
        t[2 + k].param_count = 2
        t[2 + k].params[0] = 100 + Cast[u64](k)
        t[2 + k].params[1] = 16 + 8 * Cast[u64](k)
    }
    t[5].case_id = 1
    t[5].chain_len = 1
    t[5].param_count = 3
    t[5].params[0] = 40
    t[5].params[1] = 47
    t[5].params[2] = 24
    src := LowHostSrc(rows: helios.LowRowsOf(ops.Op.GetKeyed, &s, ic.StubKindGet), records: t[..], flags: 0)
    for head in [u32(2), u32(5)] {
        var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
        cb.SetRegisters(1, 1)
        s0 := cb.AllocSlot(sem.SlotKind.KeyedProp) else { fail layout.CompileError.Internal() }
        _ = cb.Emit(ops.Op.GetKeyed, &[lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(s0)]) else { fail layout.CompileError.Internal() }
        _ = cb.Emit(ops.Op.Return, &[lumen.OpReg(3)]) else { fail layout.CompileError.Internal() }
        rec := cb.Build() else { fail layout.CompileError.Internal() }
        var profs := a.Slice[helios.SiteProfile](1) else { fail layout.CompileError.Internal() }
        profs[0] = helios.BuildEmptyProfile()
        profs[0].ic_head = head
        var g := helios_ir.Graph.New(a)
        var b := helios.Builder.New(a, helios.CompileInput(rec: &rec, profiles: profs[..]), helios.BuildFrame.Outer())
        try b.EnterDefault(mut g)
        var p := helios.BuildPass.New(a, b, helios.LowSpectrum.New(a, src), LowNoHeld(unused: 0), 0)
        _ = try helios.RunStepped(mut p, mut g, helios.DefaultStepBudget)
        bb := p.Builder()
        member := if head == 5 { helios_ir.Op.LoadRaw } else { helios_ir.Op.Int32Eq }
        Assert(BldFirstOp(&g, member) != helios_ir.NoNode && BldFirstOp(&g, helios_ir.Op.CallGeneric) == helios_ir.NoNode)
        Assert((try FirstFinding(&g, a)).IsNone())
        Assert((try CheckBuildFrameStates(&g, bb, a)).IsNone())
        Assert(CheckBuildLedger(&g, bb.Ledger()).IsNone())
        Assert((try CheckBuildEager(&g, bb.Marks(), a)).IsNone())
        no_refs: [1]u32 = [0]
        Assert(CheckLowConsts(&g, no_refs[0..0], &LowPublic(public: 0)).IsNone())
    }
}

test "L5-07 rows: a lowered conditional jump passes the SSA rows, CT4.1, J23 and J24" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // JmpTrue as spectrum/defs/control defines it.
    var s := sem.Sem.New(a)
    s.Begin(Cast[int](ops.OpCode(ops.Op.JmpTrue)))
    cond := s.Operand(0)
    ct := s.Case("taken", sem.FbNone)
    s.GuardTrue(ct, s.ToBool(ct, cond))
    s.Jump(ct, 1)
    cf := s.Case("not-taken", sem.FbNone)
    s.GuardFalse(cf, s.ToBool(cf, cond))
    s.Return(cf, cond)
    s.Otherwise("GenericJmpTrue")
    src := LowHostSrc(rows: helios.LowRowsOf(ops.Op.JmpTrue, &s, helios.LowNoIcKind), records: try LowNoRecords(a), flags: 0)
    // A = 2: `JmpTrue r1, L; Return r2; L: Return r1`.
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetRegisters(0, 0)
    l := cb.NewLabel() else { fail layout.CompileError.Internal() }
    _ = cb.EmitCondJump(ops.Op.JmpTrue, 1, l) else { fail layout.CompileError.Internal() }
    _ = cb.Emit(ops.Op.Return, &[lumen.OpReg(2)]) else { fail layout.CompileError.Internal() }
    cb.BindLabel(l) else { fail layout.CompileError.Internal() }
    _ = cb.Emit(ops.Op.Return, &[lumen.OpReg(1)]) else { fail layout.CompileError.Internal() }
    rec := cb.Build() else { fail layout.CompileError.Internal() }
    var profs := a.Slice[helios.SiteProfile](0) else { fail layout.CompileError.Internal() }
    var g := helios_ir.Graph.New(a)
    var b := helios.Builder.New(a, helios.CompileInput(rec: &rec, profiles: profs[..]), helios.BuildFrame.Outer())
    try b.EnterDefault(mut g)
    var p := helios.BuildPass.New(a, b, helios.LowSpectrum.New(a, src), LowNoHeld(unused: 0), 0)
    _ = try helios.RunStepped(mut p, mut g, helios.DefaultStepBudget)
    bb := p.Builder()
    // Check that no phi of case bits is introduced.
    Assert(BldFirstOp(&g, helios_ir.Op.ToBoolean) != helios_ir.NoNode && BldFirstOp(&g, helios_ir.Op.Phi) == helios_ir.NoNode)
    Assert((try FirstFinding(&g, a)).IsNone())
    Assert((try CheckBuildFrameStates(&g, bb, a)).IsNone())
    Assert(CheckBuildLedger(&g, bb.Ledger()).IsNone())
    Assert((try CheckBuildEager(&g, bb.Marks(), a)).IsNone())
}
