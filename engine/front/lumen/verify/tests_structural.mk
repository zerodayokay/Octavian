// Why: verify structural verifier rules LV1 through LV9, LV11, LV12, LV15, and LV16 with positive and
// negative fixtures.
//
// What: reusable structural test builders (NoKids, BaseRecord, VerifyRule) and 22 unit tests.
//
// How: mutates valid baseline records one fault at a time and checks that Verify returns the expected
// Rule and offset.

import lumen
import spectrum.ops
import spectrum.sem

const TestLimits: Limits = Limits(intrinsics: 4, runtime_fns: 4, messages: 4, module_vars: 4)

// A record whose nested functions have no record.
struct NoKids {
    unused: u8
}

impl ChildCaptures for NoKids {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        return none
    }
}

// The children of a record that creates no function.
const Alone: NoKids = NoKids(unused: 0)

// A record whose every nested function captures `caps`.
view struct Kids {
    caps: []lumen.CaptureDesc
}

impl ChildCaptures for Kids {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        return some(self.caps)
    }
}

// The rule `rec` breaks, or none when it passes.
RuleOf[C: ChildCaptures](v: mut Verifier, rec: &lumen.CodeRecord, kids: &C): ?Rule {
    Verify(v, rec, &TestLimits, kids) else {
        return some(v.LastRejection().rule)
    }
    return none
}

// Whether `got` is a rejection under `want`.
Is(got: ?Rule, want: Rule): bool {
    if r := got {
        return r == want
    }
    return false
}

// A builder for a function of `kind` and `flags`, A = 1, R = 4.
Fresh(a: &Arena, kind: lumen.FunctionKind, flags: u16): lumen.CodeBuilder {
    var cb := lumen.CodeBuilder.New(a, kind, 1)
    cb.SetRegisters(4, 4)
    cb.SetFlags(flags)
    return cb
}

// A strict normal function's builder.
Strict(a: &Arena): lumen.CodeBuilder {
    return Fresh(a, lumen.FunctionKind.Normal, lumen.FlagStrict)
}

R(r: u32): lumen.Operand {
    return lumen.OpReg(r)
}

E0(cb: mut lumen.CodeBuilder, op: ops.Op): lumen.LumenError!void {
    var none_ops: [0]lumen.Operand = []
    _ = try cb.Emit(op, none_ops[..])
}

E1(cb: mut lumen.CodeBuilder, op: ops.Op, x: lumen.Operand): lumen.LumenError!void {
    arr := [x]
    _ = try cb.Emit(op, arr[..])
}

E2(cb: mut lumen.CodeBuilder, op: ops.Op, x: lumen.Operand, y: lumen.Operand): lumen.LumenError!void {
    arr := [x, y]
    _ = try cb.Emit(op, arr[..])
}

E3(cb: mut lumen.CodeBuilder, op: ops.Op, x: lumen.Operand, y: lumen.Operand, z: lumen.Operand): lumen.LumenError!void {
    arr := [x, y, z]
    _ = try cb.Emit(op, arr[..])
}

E4(cb: mut lumen.CodeBuilder, op: ops.Op, x: lumen.Operand, y: lumen.Operand, z: lumen.Operand, w: lumen.Operand): lumen.LumenError!void {
    arr := [x, y, z, w]
    _ = try cb.Emit(op, arr[..])
}

// Add r3, r2, r1 with a fresh Arith slot.
EmitAdd(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    s := try cb.AllocSlot(sem.SlotKind.Arith)
    try E4(cb, ops.Op.Add, R(3), R(2), R(1), lumen.OpSlot(s))
}

// The shape most tests mutate: LdInt r2, 5; JmpFalse r2, L; LdInt r3, 1; L: Return r2. Its bytes:
// pc 0 LdInt (3), pc 3 JmpFalse (3, offset byte at 5), pc 6 LdInt (3), pc 9 Return (2).
EmitBranchy(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    l := try cb.NewLabel()
    try E2(cb, ops.Op.LdInt, R(2), lumen.OpImm(5))
    _ = try cb.EmitCondJump(ops.Op.JmpFalse, 2, l)
    try E2(cb, ops.Op.LdInt, R(3), lumen.OpImm(1))
    try cb.BindLabel(l)
    try E1(cb, ops.Op.Return, R(2))
}

ArgsRule(v: mut Verifier, a: &Arena, kind: lumen.FunctionKind, flags: u16, mode: i32, run: lumen.Operand): lumen.LumenError!?Rule {
    var cb := Fresh(a, kind, flags)
    try E3(mut cb, ops.Op.CreateArgs, R(2), lumen.OpImm(mode), run)
    try E1(mut cb, ops.Op.Return, R(2))
    rec := try cb.Build()
    return RuleOf(v, &rec, &Alone)
}

test "CreateArgs verifies its mode and exact disjoint cell run" (sys: &System) {
    a := sys.arena
    var v := Verifier.New(a)
    fn_kind := lumen.FunctionKind.Normal
    mapped := lumen.FlagArgsMapped | lumen.FlagSimpleParams
    unmapped := lumen.FlagArgsUnmapped
    cells := lumen.OpRegRun(3, 1)
    empty := lumen.OpRegRun(3, 0)
    Assert((try ArgsRule(mut v, a, fn_kind, mapped, lumen.ArgsMapped, cells)).IsNone())
    Assert((try ArgsRule(mut v, a, fn_kind, unmapped, lumen.ArgsUnmapped, empty)).IsNone())
    Assert((try ArgsRule(mut v, a, fn_kind, unmapped | lumen.FlagStrict | lumen.FlagSimpleParams, lumen.ArgsUnmapped, empty)).IsNone())
    Assert(Is(try ArgsRule(mut v, a, fn_kind, mapped, 2, cells), Rule.FunctionKind))
    Assert(Is(try ArgsRule(mut v, a, fn_kind, mapped | lumen.FlagStrict, lumen.ArgsMapped, cells), Rule.FunctionKind))
    Assert(Is(try ArgsRule(mut v, a, fn_kind, lumen.FlagArgsMapped, lumen.ArgsMapped, cells), Rule.FunctionKind))
    Assert(Is(try ArgsRule(mut v, a, fn_kind, mapped | unmapped, lumen.ArgsMapped, cells), Rule.FunctionKind))
    Assert(Is(try ArgsRule(mut v, a, fn_kind, unmapped | lumen.FlagSimpleParams, lumen.ArgsUnmapped, empty), Rule.FunctionKind))
    Assert(Is(try ArgsRule(mut v, a, lumen.FunctionKind.Arrow, mapped, lumen.ArgsMapped, cells), Rule.FunctionKind))
    Assert(Is(try ArgsRule(mut v, a, fn_kind, mapped, lumen.ArgsMapped, empty), Rule.OperandTypes))
    Assert(Is(try ArgsRule(mut v, a, fn_kind, mapped, lumen.ArgsMapped, lumen.OpRegRun(1, 1)), Rule.OperandTypes))
    Assert(Is(try ArgsRule(mut v, a, fn_kind, mapped, lumen.ArgsMapped, lumen.OpRegRun(2, 1)), Rule.OperandTypes))
    Assert(Is(try ArgsRule(mut v, a, fn_kind, mapped, lumen.ArgsMapped, lumen.OpRegRun(6, 1)), Rule.Registers))
    Assert(Is(try ArgsRule(mut v, a, fn_kind, unmapped, lumen.ArgsUnmapped, cells), Rule.OperandTypes))
}

test "a well-formed record passes and the verifier is reusable" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    EmitAdd(mut cb).Must()
    EmitBranchy(mut cb).Must()
    rec := cb.Build().Must()
    for _ in 0..3 {
        Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    }
    Assert(RuleId(Rule.HeaderBounds) == "LV1" && RuleId(Rule.SideTables) == "LV15")
}

test "LV1 rejects a frame over the cap, a TDZ bitmap of the wrong size and a constant outside the blob" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    _ = cb.consts.AddString("x").Must()
    EmitBranchy(mut cb).Must()
    var rec := cb.Build().Must()
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())

    // A frame of 8 + A + R cells at the cap and one below it; A changes, so R's TDZ bitmap stays right.
    rec.param_count = Trunc[u16](lumen.MaxFrameCells - 8 - 4)
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.HeaderBounds))
    rec.param_count -= 1
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    rec.param_count = 1
    rec.local_count = 5
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.HeaderBounds))
    rec.local_count = 4
    rec.tdz_bitmap.Push(0).Must()
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.HeaderBounds))
    _ = rec.tdz_bitmap.Pop()
    rec.tdz_bitmap.ItemsMut()[0] = 0x10
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.HeaderBounds))
    rec.tdz_bitmap.ItemsMut()[0] = 0
    rec.consts.entries.ItemsMut()[0].blob_len = 99
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.HeaderBounds))
}

test "LV1 rejects a suspend bitmap outside its table and more captures than the u16 count holds" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Fresh(sys.arena, lumen.FunctionKind.Generator, lumen.FlagStrict)
    E3(mut cb, ops.Op.Yield, R(2), R(2), lumen.OpIndex(0)).Must()
    E2(mut cb, ops.Op.GenResumeMode, R(3), R(4)).Must()
    E1(mut cb, ops.Op.Return, R(2)).Must()
    var rec := cb.Build().Must()
    // A 4-bit live bitmap needs one byte at its offset.
    rec.suspends.Push(lumen.SuspendEntry(suspend_pc: 0, resume_pc: 4, live_bitmap_off: 0, live_bitmap_bits: 4)).Must()
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.HeaderBounds))
    rec.suspend_bitmaps.Push(0).Must()
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    rec.suspends.ItemsMut()[0].live_bitmap_off = 1
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.HeaderBounds))

    var cap_cb := Strict(sys.arena)
    EmitBranchy(mut cap_cb).Must()
    var cap_rec := cap_cb.Build().Must()
    for _ in 0..0xFFFF {
        cap_rec.captures.Push(lumen.CaptureDesc(kind: lumen.CaptureKind.Value, src_kind: lumen.CaptureSrc.ParentReg, index: 0)).Must()
    }
    Assert(RuleOf(mut v, &cap_rec, &Alone).IsNone())
    cap_rec.captures.Push(lumen.CaptureDesc(kind: lumen.CaptureKind.Value, src_kind: lumen.CaptureSrc.ParentReg, index: 0)).Must()
    Assert(Is(RuleOf(mut v, &cap_rec, &Alone), Rule.HeaderBounds))
}

test "LV2 rejects truncation, unknown opcodes, double prefixes, Break and a final fall-through" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    EmitBranchy(mut cb).Must()
    var rec := cb.Build().Must()

    rec.code.ItemsMut()[6] = 0xBF
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.Decoding))
    rec.code.ItemsMut()[6] = lumen.PrefixWide
    rec.code.ItemsMut()[7] = lumen.PrefixWide
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.Decoding))
    rec.code.ItemsMut()[6] = ops.OpCode(ops.Op.Break)
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.Decoding))
    rec.code.ItemsMut()[6] = ops.OpCode(ops.Op.LdInt)
    rec.code.ItemsMut()[7] = 3
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    // Return r2 becomes LdUndef r2: the last instruction falls through.
    rec.code.ItemsMut()[9] = ops.OpCode(ops.Op.LdUndef)
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.Decoding))
    rec.code.ItemsMut()[9] = ops.OpCode(ops.Op.Return)
    _ = rec.code.Pop()
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.Decoding))
}

test "LV3 rejects a jump into an instruction or out of the code" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    EmitBranchy(mut cb).Must()
    var rec := cb.Build().Must()
    Assert(rec.code.Items()[5] == 6)
    rec.code.ItemsMut()[5] = 3
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    rec.code.ItemsMut()[5] = 4
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.JumpTargets))
    rec.code.ItemsMut()[5] = 100
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.JumpTargets))
}

test "LV3 rejects a switch-table target inside an instruction or out of the code" (sys: &System) {
    var v := Verifier.New(sys.arena)
    // Bytes: 0 LdInt r2 (3), 3 SwitchInt r2, k (3), 6 Return r2 (2); every target is 6.
    var cb := Strict(sys.arena)
    end := cb.NewLabel().Must()
    E2(mut cb, ops.Op.LdInt, R(2), lumen.OpImm(0)).Must()
    cases := [lumen.PendingSwitchCase(is_str: false, int_key: 1, str_atom: 0, target_label: end)]
    k := cb.EmitSwitchTable(end, cases[..]).Must()
    E2(mut cb, ops.Op.SwitchInt, R(2), lumen.OpConst(k)).Must()
    cb.BindLabel(end).Must()
    E1(mut cb, ops.Op.Return, R(2)).Must()
    var rec := cb.Build().Must()
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    // Case 0's target pc is the u32 at byte 5 of its 9-byte row.
    at := int(rec.consts.entries.Items()[int(k)].blob_off) + 5
    Assert(rec.consts.blob.Items()[at] == 6)
    rec.consts.blob.ItemsMut()[at] = 7
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.JumpTargets))
    rec.consts.blob.ItemsMut()[at] = 6
    rec.consts.entries.ItemsMut()[int(k)].u32_a = 8
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.JumpTargets))
}

test "LV4 rejects registers outside the frame and writes to register 0" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var ok := Strict(sys.arena)
    E2(mut ok, ops.Op.Mov, R(5), R(1)).Must()
    s := ok.AllocSlot(sem.SlotKind.Call).Must()
    E4(mut ok, ops.Op.CallUndefThis, R(2), R(1), lumen.OpRegRun(3, 3), lumen.OpSlot(s)).Must()
    E1(mut ok, ops.Op.Return, R(2)).Must()
    good := ok.Build().Must()
    Assert(RuleOf(mut v, &good, &Alone).IsNone())

    var reg := Strict(sys.arena)
    E2(mut reg, ops.Op.Mov, R(6), R(1)).Must()
    E1(mut reg, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &reg.Build().Must(), &Alone), Rule.Registers))

    var run := Strict(sys.arena)
    s2 := run.AllocSlot(sem.SlotKind.Call).Must()
    E4(mut run, ops.Op.CallUndefThis, R(2), R(1), lumen.OpRegRun(4, 3), lumen.OpSlot(s2)).Must()
    E1(mut run, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &run.Build().Must(), &Alone), Rule.Registers))

    var this_w := Strict(sys.arena)
    E1(mut this_w, ops.Op.LdUndef, R(0)).Must()
    E1(mut this_w, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &this_w.Build().Must(), &Alone), Rule.Registers))

    var bind := Fresh(sys.arena, lumen.FunctionKind.DerivedCtor, lumen.FlagStrict)
    E2(mut bind, ops.Op.BindThis, R(0), R(2)).Must()
    E1(mut bind, ops.Op.Return, R(0)).Must()
    Assert(RuleOf(mut v, &bind.Build().Must(), &Alone).IsNone())
}

test "LV5 rejects a constant outside the pool or of the wrong kind" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    atom := cb.consts.AddAtom(1, "p").Must()
    num := cb.consts.AddInt32(7).Must()
    s := cb.AllocSlot(sem.SlotKind.Prop).Must()
    E4(mut cb, ops.Op.GetNamed, R(2), R(1), lumen.OpConst(atom), lumen.OpSlot(s)).Must()
    E1(mut cb, ops.Op.Return, R(2)).Must()
    var rec := cb.Build().Must()
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    // GetNamed is 5 bytes: opcode, d, o, k, f; k at byte 3.
    rec.code.ItemsMut()[3] = Trunc[u8](num)
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.Constants))
    rec.code.ItemsMut()[3] = 9
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.Constants))
}

test "LV6 rejects a shared slot, a slot of the wrong kind and one outside the array" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    a0 := cb.AllocSlot(sem.SlotKind.Arith).Must()
    a1 := cb.AllocSlot(sem.SlotKind.Arith).Must()
    E4(mut cb, ops.Op.Add, R(3), R(2), R(1), lumen.OpSlot(a0)).Must()
    E4(mut cb, ops.Op.Sub, R(4), R(2), R(1), lumen.OpSlot(a1)).Must()
    E1(mut cb, ops.Op.Return, R(2)).Must()
    var rec := cb.Build().Must()
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    // Sub's slot byte is at 9 (each instruction is 5 bytes).
    rec.code.ItemsMut()[9] = Trunc[u8](a0)
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.Slots))
    rec.code.ItemsMut()[9] = Trunc[u8](a1)
    rec.slots.ItemsMut()[1] = sem.SlotKind.Compare
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.Slots))
    rec.slots.ItemsMut()[1] = sem.SlotKind.Arith
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    rec.code.ItemsMut()[9] = 2
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.Slots))
}

test "LV7 rejects capture, intrinsic, runtime and message indexes outside their tables" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    _ = cb.AddCapture(lumen.CaptureKind.Value, lumen.CaptureSrc.ParentReg, 1).Must()
    _ = cb.AddCapture(lumen.CaptureKind.Cell, lumen.CaptureSrc.ParentCell, 2).Must()
    E2(mut cb, ops.Op.LdCapture, R(2), lumen.OpCapture(0)).Must()
    E2(mut cb, ops.Op.LdCell, R(3), lumen.OpCapture(1)).Must()
    E3(mut cb, ops.Op.CallIntrinsic, R(4), lumen.OpIntrinsic(3), lumen.OpRegRun(2, 1)).Must()
    E3(mut cb, ops.Op.CallRuntime, R(4), lumen.OpIndex(3), lumen.OpRegRun(2, 1)).Must()
    E1(mut cb, ops.Op.ThrowTypeError, lumen.OpIndex(3)).Must()
    E1(mut cb, ops.Op.Return, R(2)).Must()
    var rec := cb.Build().Must()
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    // Bytes: LdCapture 0..2, LdCell 3..5, CallIntrinsic 6..10, CallRuntime 11..15, ThrowTypeError 16..17.
    rec.code.ItemsMut()[2] = 1
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.TableIndexes))
    rec.code.ItemsMut()[2] = 2
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.TableIndexes))
    rec.code.ItemsMut()[2] = 0
    // LdCell naming the value capture.
    rec.code.ItemsMut()[5] = 0
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.TableIndexes))
    rec.code.ItemsMut()[5] = 1
    rec.code.ItemsMut()[8] = 4
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.TableIndexes))
    rec.code.ItemsMut()[8] = 3
    rec.code.ItemsMut()[13] = 4
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.TableIndexes))
    rec.code.ItemsMut()[13] = 3
    rec.code.ItemsMut()[17] = 4
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.TableIndexes))
}

test "LV8 rejects opcodes outside their function kinds and flags" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var gen_fn := Fresh(sys.arena, lumen.FunctionKind.Normal, lumen.FlagStrict)
    E3(mut gen_fn, ops.Op.Yield, R(2), R(2), lumen.OpIndex(0)).Must()
    E1(mut gen_fn, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &gen_fn.Build().Must(), &Alone), Rule.FunctionKind))

    var sloppy := Fresh(sys.arena, lumen.FunctionKind.Normal, lumen.FlagUsesThis)
    E0(mut sloppy, ops.Op.CoerceThis).Must()
    E1(mut sloppy, ops.Op.Return, R(0)).Must()
    var coerce := sloppy.Build().Must()
    Assert(RuleOf(mut v, &coerce, &Alone).IsNone())
    coerce.flags = coerce.flags | lumen.FlagStrict
    Assert(Is(RuleOf(mut v, &coerce, &Alone), Rule.FunctionKind))

    var late := Fresh(sys.arena, lumen.FunctionKind.Normal, lumen.FlagUsesThis)
    E0(mut late, ops.Op.Nop).Must()
    E0(mut late, ops.Op.CoerceThis).Must()
    E1(mut late, ops.Op.Return, R(0)).Must()
    Assert(Is(RuleOf(mut v, &late.Build().Must(), &Alone), Rule.FunctionKind))

    var dyn := Fresh(sys.arena, lumen.FunctionKind.Normal, lumen.FlagUsesDynEnv)
    atom := dyn.consts.AddAtom(1, "x").Must()
    s := dyn.AllocSlot(sem.SlotKind.Prop).Must()
    E4(mut dyn, ops.Op.LdName, R(2), R(3), lumen.OpConst(atom), lumen.OpSlot(s)).Must()
    E1(mut dyn, ops.Op.Return, R(2)).Must()
    var name := dyn.Build().Must()
    Assert(RuleOf(mut v, &name, &Alone).IsNone())
    name.flags = 0
    Assert(Is(RuleOf(mut v, &name, &Alone), Rule.FunctionKind))

    var sup := Fresh(sys.arena, lumen.FunctionKind.Method, lumen.FlagStrict)
    k := sup.consts.AddAtom(1, "m").Must()
    s2 := sup.AllocSlot(sem.SlotKind.Prop).Must()
    E3(mut sup, ops.Op.GetSuper, R(2), lumen.OpConst(k), lumen.OpSlot(s2)).Must()
    E1(mut sup, ops.Op.Return, R(2)).Must()
    var home := sup.Build().Must()
    Assert(Is(RuleOf(mut v, &home, &Alone), Rule.FunctionKind))
    home.flags = home.flags | lumen.FlagNeedsHomeObject
    Assert(RuleOf(mut v, &home, &Alone).IsNone())
}

test "LV9 rejects an iteration record run that leaves the frame" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    s := cb.AllocSlot(sem.SlotKind.Iter).Must()
    E3(mut cb, ops.Op.GetIterator, R(3), R(1), lumen.OpSlot(s)).Must()
    E1(mut cb, ops.Op.Return, R(2)).Must()
    var rec := cb.Build().Must()
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    rec.code.ItemsMut()[1] = 4
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.OperandTypes))
}

test "LV12 rejects child captures that name no place of the parent" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    _ = cb.AddCapture(lumen.CaptureKind.Cell, lumen.CaptureSrc.ParentCell, 4).Must()
    f := cb.consts.AddFunction(7).Must()
    s := cb.AllocSlot(sem.SlotKind.Alloc).Must()
    E3(mut cb, ops.Op.CreateClosure, R(2), lumen.OpConst(f), lumen.OpSlot(s)).Must()
    E1(mut cb, ops.Op.Return, R(2)).Must()
    rec := cb.Build().Must()
    good := [
        lumen.CaptureDesc(kind: lumen.CaptureKind.Value, src_kind: lumen.CaptureSrc.ParentReg, index: 5),
        lumen.CaptureDesc(kind: lumen.CaptureKind.Cell, src_kind: lumen.CaptureSrc.ParentCapture, index: 0),
    ]
    Assert(RuleOf(mut v, &rec, &Kids(caps: good[..])).IsNone())
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.Captures))
    out := [lumen.CaptureDesc(kind: lumen.CaptureKind.Value, src_kind: lumen.CaptureSrc.ParentReg, index: 6)]
    Assert(Is(RuleOf(mut v, &rec, &Kids(caps: out[..])), Rule.Captures))
    kind := [lumen.CaptureDesc(kind: lumen.CaptureKind.Value, src_kind: lumen.CaptureSrc.ParentCapture, index: 0)]
    Assert(Is(RuleOf(mut v, &rec, &Kids(caps: kind[..])), Rule.Captures))
    missing := [lumen.CaptureDesc(kind: lumen.CaptureKind.Cell, src_kind: lumen.CaptureSrc.ParentCapture, index: 1)]
    Assert(Is(RuleOf(mut v, &rec, &Kids(caps: missing[..])), Rule.Captures))
}

test "LV15 rejects positions off instruction starts and names of undeclared places" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    cb.MarkSource(10, true).Must()
    E2(mut cb, ops.Op.LdInt, R(2), lumen.OpImm(1)).Must()
    cb.MarkSource(20, true).Must()
    E1(mut cb, ops.Op.Return, R(2)).Must()
    cb.AddName(1, lumen.NamePlace.Reg, 5).Must()
    var rec := cb.Build().Must()
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    rec.positions.ItemsMut()[1].pc = 2
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.SideTables))
    rec.positions.ItemsMut()[1].pc = 3
    rec.names.ItemsMut()[0].index = 6
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.SideTables))
    rec.names.ItemsMut()[0].index = 5
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    // The encoded table's count (its first u32) disagrees with the decoded table's two entries.
    Assert(rec.positions_encoded.Items()[0] == 2)
    rec.positions_encoded.ItemsMut()[0] = 3
    Assert(Is(RuleOf(mut v, &rec, &Alone), Rule.SideTables))
}

test "G1: every single-byte mutation and truncation of a record is decided without a panic" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    EmitAdd(mut cb).Must()
    EmitBranchy(mut cb).Must()
    var rec := cb.Build().Must()
    n := rec.code.Len()
    probes := [u8(0), 1, 2, 0x7F, 0x80, 0xBF, 0xC0, 0xFD, lumen.PrefixWide, lumen.PrefixExtraWide]
    var rejected := 0
    for i in 0..n {
        orig := rec.code.Items()[i]
        for p in probes {
            rec.code.ItemsMut()[i] = p
            if RuleOf(mut v, &rec, &Alone).IsSome() {
                rejected += 1
            }
        }
        rec.code.ItemsMut()[i] = orig
    }
    Assert(rejected > 0)
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())
    for _ in 0..n {
        _ = rec.code.Pop()
        Assert(RuleOf(mut v, &rec, &Alone).IsSome())
    }
}

test "LV5 rejects a function or switch-table constant named by two instructions" (sys: &System) {
    var v := Verifier.New(sys.arena)
    var cb := Strict(sys.arena)
    f := cb.consts.AddFunction(3).Must()
    s0 := cb.AllocSlot(sem.SlotKind.Alloc).Must()
    s1 := cb.AllocSlot(sem.SlotKind.Alloc).Must()
    E3(mut cb, ops.Op.CreateClosure, R(2), lumen.OpConst(f), lumen.OpSlot(s0)).Must()
    E3(mut cb, ops.Op.CreateClosure, R(3), lumen.OpConst(f), lumen.OpSlot(s1)).Must()
    E1(mut cb, ops.Op.Return, R(2)).Must()
    caps: [0]lumen.CaptureDesc = []
    Assert(Is(RuleOf(mut v, &cb.Build().Must(), &Kids(caps: caps[..])), Rule.Constants))

    // Two SwitchInts over one table, every target past both: the first passes, the second is LV5's.
    var sw := Strict(sys.arena)
    end := sw.NewLabel().Must()
    E2(mut sw, ops.Op.LdInt, R(2), lumen.OpImm(0)).Must()
    cases := [lumen.PendingSwitchCase(is_str: false, int_key: 1, str_atom: 0, target_label: end)]
    k := sw.EmitSwitchTable(end, cases[..]).Must()
    E2(mut sw, ops.Op.SwitchInt, R(2), lumen.OpConst(k)).Must()
    E2(mut sw, ops.Op.SwitchInt, R(2), lumen.OpConst(k)).Must()
    sw.BindLabel(end).Must()
    E1(mut sw, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &sw.Build().Must(), &Alone), Rule.Constants))
}

test "LV7 rejects module-variable and suspend indexes outside their tables" (sys: &System) {
    var v := Verifier.New(sys.arena)
    // LdModuleVar r2, n: n is byte 2; TestLimits gives 4 module variables.
    var md := Fresh(sys.arena, lumen.FunctionKind.Module, lumen.FlagStrict)
    E2(mut md, ops.Op.LdModuleVar, R(2), lumen.OpIndex(3)).Must()
    E1(mut md, ops.Op.Return, R(2)).Must()
    var mrec := md.Build().Must()
    Assert(RuleOf(mut v, &mrec, &Alone).IsNone())
    mrec.code.ItemsMut()[2] = 4
    Assert(Is(RuleOf(mut v, &mrec, &Alone), Rule.TableIndexes))

    // Yield r2, r2, i: i is byte 3 and names a row of the suspend table, which has one.
    var gn := Fresh(sys.arena, lumen.FunctionKind.Generator, lumen.FlagStrict)
    E3(mut gn, ops.Op.Yield, R(2), R(2), lumen.OpIndex(0)).Must()
    E2(mut gn, ops.Op.GenResumeMode, R(3), R(4)).Must()
    E1(mut gn, ops.Op.Return, R(2)).Must()
    var gen_rec := gn.Build().Must()
    gen_rec.suspends.Push(lumen.SuspendEntry(suspend_pc: 0, resume_pc: 4, live_bitmap_off: 0, live_bitmap_bits: 4)).Must()
    gen_rec.suspend_bitmaps.Push(0x01).Must()
    Assert(RuleOf(mut v, &gen_rec, &Alone).IsNone())
    gen_rec.code.ItemsMut()[3] = 1
    Assert(Is(RuleOf(mut v, &gen_rec, &Alone), Rule.TableIndexes))
}

test "L6-27 LV: Verifier accepts legal CreateSharedStruct and NewSharedStruct and rejects every malformed operand" (sys: &System) {
    a := sys.arena
    var v := Verifier.New(a)

    // 1. Legal CreateSharedStruct (d Reg, k Const(CStruct)) and NewSharedStruct (d Reg, s Reg, args RegRun, f Slot(SAlloc)).
    var ok := Strict(a)
    bp := ok.consts.AddStructBlueprint(1, b"\x01\x00\x00\x00\x00\x00\x02\x00\x00\x00").Must()
    alloc_s := ok.AllocSlot(sem.SlotKind.Alloc).Must()
    E2(mut ok, ops.Op.CreateSharedStruct, R(2), lumen.OpConst(bp)).Must()
    E2(mut ok, ops.Op.LdInt, R(3), lumen.OpImm(10)).Must()
    E4(mut ok, ops.Op.NewSharedStruct, R(4), R(2), lumen.OpRegRun(3, 1), lumen.OpSlot(alloc_s)).Must()
    E1(mut ok, ops.Op.Return, R(4)).Must()
    Assert(RuleOf(mut v, &ok.Build().Must(), &Alone).IsNone())

    // 2. CreateSharedStruct write to r0 (this) -> Rule.Registers (LV4).
    var bad_r0 := Strict(a)
    bp0 := bad_r0.consts.AddStructBlueprint(0, b"\x01\x00\x00\x00\x00").Must()
    E2(mut bad_r0, ops.Op.CreateSharedStruct, R(0), lumen.OpConst(bp0)).Must()
    E1(mut bad_r0, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &bad_r0.Build().Must(), &Alone), Rule.Registers))

    // 3. CreateSharedStruct out-of-range destination register -> Rule.Registers (LV4).
    var bad_d := Strict(a)
    bpd := bad_d.consts.AddStructBlueprint(0, b"\x01\x00\x00\x00\x00").Must()
    E2(mut bad_d, ops.Op.CreateSharedStruct, R(6), lumen.OpConst(bpd)).Must()
    E1(mut bad_d, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &bad_d.Build().Must(), &Alone), Rule.Registers))

    // 4. CreateSharedStruct wrong constant kind (Int32 / ClassBlueprint) and out-of-range constant -> Rule.Constants (LV5).
    var bad_k_int := Strict(a)
    ki := bad_k_int.consts.AddInt32(42).Must()
    E2(mut bad_k_int, ops.Op.CreateSharedStruct, R(2), lumen.OpConst(ki)).Must()
    E1(mut bad_k_int, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &bad_k_int.Build().Must(), &Alone), Rule.Constants))

    var bad_k_cls := Strict(a)
    kc := bad_k_cls.consts.AddClassBlueprint(0, b"").Must()
    E2(mut bad_k_cls, ops.Op.CreateSharedStruct, R(2), lumen.OpConst(kc)).Must()
    E1(mut bad_k_cls, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &bad_k_cls.Build().Must(), &Alone), Rule.Constants))

    var bad_k_oob := Strict(a)
    bpo := bad_k_oob.consts.AddStructBlueprint(0, b"\x01\x00\x00\x00\x00").Must()
    E2(mut bad_k_oob, ops.Op.CreateSharedStruct, R(2), lumen.OpConst(bpo + 1)).Must()
    E1(mut bad_k_oob, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &bad_k_oob.Build().Must(), &Alone), Rule.Constants))

    // 5. NewSharedStruct write to r0 -> Rule.Registers (LV4).
    var n_r0 := Strict(a)
    ns0 := n_r0.AllocSlot(sem.SlotKind.Alloc).Must()
    E4(mut n_r0, ops.Op.NewSharedStruct, R(0), R(1), lumen.OpRegRun(2, 0), lumen.OpSlot(ns0)).Must()
    E1(mut n_r0, ops.Op.Return, R(1)).Must()
    Assert(Is(RuleOf(mut v, &n_r0.Build().Must(), &Alone), Rule.Registers))

    // 6. NewSharedStruct out-of-range source register -> Rule.Registers (LV4).
    var n_bad_s := Strict(a)
    nss := n_bad_s.AllocSlot(sem.SlotKind.Alloc).Must()
    E4(mut n_bad_s, ops.Op.NewSharedStruct, R(2), R(6), lumen.OpRegRun(3, 0), lumen.OpSlot(nss)).Must()
    E1(mut n_bad_s, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &n_bad_s.Build().Must(), &Alone), Rule.Registers))

    // 7. NewSharedStruct RegRun exceeding frame bound -> Rule.Registers (LV4).
    var n_bad_run := Strict(a)
    nsr := n_bad_run.AllocSlot(sem.SlotKind.Alloc).Must()
    E4(mut n_bad_run, ops.Op.NewSharedStruct, R(2), R(1), lumen.OpRegRun(4, 3), lumen.OpSlot(nsr)).Must()
    E1(mut n_bad_run, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &n_bad_run.Build().Must(), &Alone), Rule.Registers))

    // 8. NewSharedStruct wrong slot kind, out-of-range slot, and reused Alloc slot -> Rule.Slots (LV6).
    var n_bad_sk := Strict(a)
    call_s := n_bad_sk.AllocSlot(sem.SlotKind.Call).Must()
    E4(mut n_bad_sk, ops.Op.NewSharedStruct, R(2), R(1), lumen.OpRegRun(3, 0), lumen.OpSlot(call_s)).Must()
    E1(mut n_bad_sk, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &n_bad_sk.Build().Must(), &Alone), Rule.Slots))

    var n_bad_soob := Strict(a)
    _ = n_bad_soob.AllocSlot(sem.SlotKind.Alloc).Must()
    E4(mut n_bad_soob, ops.Op.NewSharedStruct, R(2), R(1), lumen.OpRegRun(3, 0), lumen.OpSlot(1)).Must()
    E1(mut n_bad_soob, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &n_bad_soob.Build().Must(), &Alone), Rule.Slots))

    var n_reuse := Strict(a)
    re_s := n_reuse.AllocSlot(sem.SlotKind.Alloc).Must()
    E4(mut n_reuse, ops.Op.NewSharedStruct, R(2), R(1), lumen.OpRegRun(3, 0), lumen.OpSlot(re_s)).Must()
    E4(mut n_reuse, ops.Op.NewSharedStruct, R(2), R(1), lumen.OpRegRun(3, 0), lumen.OpSlot(re_s)).Must()
    E1(mut n_reuse, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &n_reuse.Build().Must(), &Alone), Rule.Slots))

    // 9. NewSharedStruct reading a TDZ register holding the hole -> Rule.Tdz (LV14).
    var n_tdz := Strict(a)
    n_tdz.MarkTdzReg(0).Must() // local r2 (1 + param_count 1 + 0)
    tdz_s := n_tdz.AllocSlot(sem.SlotKind.Alloc).Must()
    E1(mut n_tdz, ops.Op.LdHole, R(2)).Must()
    E4(mut n_tdz, ops.Op.NewSharedStruct, R(3), R(2), lumen.OpRegRun(4, 0), lumen.OpSlot(tdz_s)).Must()
    E1(mut n_tdz, ops.Op.Return, R(3)).Must()
    Assert(Is(RuleOf(mut v, &n_tdz.Build().Must(), &Alone), Rule.Tdz))
}

test "O05B LV8: strict body nested in sloppy with allows LdName/StName when FlagUsesDynEnv is set, rejects PushWith" (sys: &System) {
    a := sys.arena
    var v := Verifier.New(a)

    // Strict function with FlagUsesDynEnv reading/writing via LdName/StName -> ACCEPTED.
    var ok := Fresh(a, lumen.FunctionKind.Normal, lumen.FlagStrict | lumen.FlagUsesDynEnv)
    k := ok.consts.AddAtom(1, "x").Must()
    s0 := ok.AllocSlot(sem.SlotKind.Prop).Must()
    s1 := ok.AllocSlot(sem.SlotKind.Prop).Must()
    E4(mut ok, ops.Op.LdName, R(2), R(3), lumen.OpConst(k), lumen.OpSlot(s0)).Must()
    E4(mut ok, ops.Op.StName, R(3), lumen.OpConst(k), R(2), lumen.OpSlot(s1)).Must()
    E1(mut ok, ops.Op.Return, R(2)).Must()
    Assert(RuleOf(mut v, &ok.Build().Must(), &Alone).IsNone())

    // Strict function with FlagUsesDynEnv still CANNOT emit PushWith -> REJECTED (LV8).
    var bad_with := Fresh(a, lumen.FunctionKind.Normal, lumen.FlagStrict | lumen.FlagUsesDynEnv)
    E3(mut bad_with, ops.Op.PushWith, R(2), R(1), R(3)).Must()
    E1(mut bad_with, ops.Op.Return, R(2)).Must()
    Assert(Is(RuleOf(mut v, &bad_with.Build().Must(), &Alone), Rule.FunctionKind))

    // Nested module function with FlagInModule allows LdModuleVar/StModuleVar/ImportMeta; without FlagInModule rejected.
    var mod_fn := Fresh(a, lumen.FunctionKind.Normal, lumen.FlagStrict | lumen.FlagInModule)
    E2(mut mod_fn, ops.Op.LdModuleVar, R(2), lumen.OpIndex(0)).Must()
    E1(mut mod_fn, ops.Op.ImportMeta, R(3)).Must()
    E2(mut mod_fn, ops.Op.StModuleVar, R(2), lumen.OpIndex(1)).Must()
    E1(mut mod_fn, ops.Op.Return, R(3)).Must()
    var mrec := mod_fn.Build().Must()
    Assert(RuleOf(mut v, &mrec, &Alone).IsNone())
    mrec.flags = lumen.FlagStrict
    Assert(Is(RuleOf(mut v, &mrec, &Alone), Rule.FunctionKind))
}

test "O05B LV11: suspend table accepts valid Yield/Await rows and rejects every fault" (sys: &System) {
    a := sys.arena
    var v := Verifier.New(a)
    Assert(RuleId(Rule.SuspendTable) == "LV11")

    // 1. Valid generator with Yield -> GenResumeMode + Await (in AsyncGenerator) with R-bit bitmaps.
    var ok := Fresh(a, lumen.FunctionKind.AsyncGenerator, lumen.FlagStrict)
    y_idx := ok.Emit(ops.Op.Yield, [R(2), R(1), lumen.OpIndex(0)][..]).Must()
    E2(mut ok, ops.Op.GenResumeMode, R(3), R(4)).Must()
    a_idx := ok.Emit(ops.Op.Await, [R(2), R(4), lumen.OpIndex(1)][..]).Must()
    E1(mut ok, ops.Op.AsyncReturn, R(2)).Must()
    _ = ok.AddSuspend(y_idx, [u16(0), u16(1)][..]).Must()
    _ = ok.AddSuspend(a_idx, [u16(0)][..]).Must()
    var rec := ok.Build().Must()
    Assert(RuleOf(mut v, &rec, &Alone).IsNone())

    // 2. Non-generator/non-async function with a suspend row -> LV11.
    var plain := Strict(a)
    EmitBranchy(mut plain).Must()
    var prec := plain.Build().Must()
    prec.suspends.Push(lumen.SuspendEntry(suspend_pc: 0, resume_pc: 3, live_bitmap_off: 0, live_bitmap_bits: 4)).Must()
    prec.suspend_bitmaps.Push(0).Must()
    Assert(Is(RuleOf(mut v, &prec, &Alone), Rule.SuspendTable))

    // 3. Yield NOT followed by GenResumeMode -> LV11.
    var no_rm := Fresh(a, lumen.FunctionKind.Generator, lumen.FlagStrict)
    yi := no_rm.Emit(ops.Op.Yield, [R(2), R(1), lumen.OpIndex(0)][..]).Must()
    E1(mut no_rm, ops.Op.Return, R(2)).Must()
    _ = no_rm.AddSuspend(yi, [u16(0)][..]).Must()
    Assert(Is(RuleOf(mut v, &no_rm.Build().Must(), &Alone), Rule.SuspendTable))

    // 4. Wrong resume_pc (points past GenResumeMode) -> LV11.
    var bad_rpc := rec.Encode(a).Must()
    var r2 := lumen.DecodeCodeRecord(a, bad_rpc.Items()).Must()
    r2.suspends.ItemsMut()[0].resume_pc += 1
    Assert(Is(RuleOf(mut v, &r2, &Alone), Rule.SuspendTable))

    // 5. Wrong live_bitmap_bits (!= R) -> LV11.
    var r3 := lumen.DecodeCodeRecord(a, bad_rpc.Items()).Must()
    r3.suspends.ItemsMut()[0].live_bitmap_bits = 3
    Assert(Is(RuleOf(mut v, &r3, &Alone), Rule.SuspendTable))

    // 6. Non-zero padding bits above R in suspend bitmap byte -> LV11.
    var r4 := lumen.DecodeCodeRecord(a, bad_rpc.Items()).Must()
    r4.suspend_bitmaps.ItemsMut()[0] = 0x11
    Assert(Is(RuleOf(mut v, &r4, &Alone), Rule.SuspendTable))

    // 7. Out-of-order suspend index on instructions -> LV11.
    var ooo := Fresh(a, lumen.FunctionKind.Async, lumen.FlagStrict)
    ai0 := ooo.Emit(ops.Op.Await, [R(2), R(1), lumen.OpIndex(1)][..]).Must()
    ai1 := ooo.Emit(ops.Op.Await, [R(3), R(2), lumen.OpIndex(0)][..]).Must()
    E1(mut ooo, ops.Op.AsyncReturn, R(3)).Must()
    _ = ooo.AddSuspend(ai0, [u16(0)][..]).Must()
    _ = ooo.AddSuspend(ai1, [u16(0)][..]).Must()
    Assert(Is(RuleOf(mut v, &ooo.Build().Must(), &Alone), Rule.SuspendTable))

    // 8. Extra trailing suspend row with no matching instruction -> LV11.
    var r5 := lumen.DecodeCodeRecord(a, bad_rpc.Items()).Must()
    r5.suspends.Push(lumen.SuspendEntry(suspend_pc: 0, resume_pc: 4, live_bitmap_off: 0, live_bitmap_bits: 4)).Must()
    Assert(Is(RuleOf(mut v, &r5, &Alone), Rule.SuspendTable))
}

test "O05B LV16: debug and quickened copy verifier accepts valid copies and rejects mutations" (sys: &System) {
    a := sys.arena
    var v := Verifier.New(a)
    Assert(RuleId(Rule.DebugCopy) == "LV16")

    // Build a record containing both a narrow instruction (pc 0: LdInt) and a Wide-prefixed instruction.
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb.SetFlags(lumen.FlagStrict)
    cb.SetRegisters(4, 300)
    E2(mut cb, ops.Op.LdInt, R(2), lumen.OpImm(7)).Must() // pc 0, len 3 (op at 0)
    E2(mut cb, ops.Op.Mov, R(260), R(2)).Must()           // pc 3, Wide prefix 0xFE at 3, op at 4
    E1(mut cb, ops.Op.Return, R(2)).Must()
    base := cb.Build().Must()
    Assert(RuleOf(mut v, &base, &Alone).IsNone())
    bcode := base.code.Items()
    Assert(bcode[3] == lumen.PrefixWide)

    // 1. Identical copy with empty breaks passes LV16.
    no_breaks: [0]BreakSite = []
    VerifyDebugCopy(mut v, &base, bcode, no_breaks[..]).Must()

    // 2. Valid debug copy patching BOTH a narrow opcode (pc 0) and a Wide-prefixed opcode (pc 3, op_off 4).
    copy := a.Slice[u8](bcode.Len()).Must()
    for i in 0..bcode.Len() {
        copy[i] = bcode[i]
    }
    orig0 := bcode[0]
    orig3 := bcode[4]
    copy[0] = ops.OpCode(ops.Op.Break)
    copy[4] = ops.OpCode(ops.Op.Break)
    sites := [
        BreakSite(pc: 0, opcode_off: 0, orig_opcode: orig0),
        BreakSite(pc: 3, opcode_off: 4, orig_opcode: orig3),
    ]
    VerifyDebugCopy(mut v, &base, copy[..], sites[..]).Must()

    // 3. Valid quickened copy (opcode in 0xC0..0xFD) passes VerifyQuickenedCopy, rejected if allow_quicken=false.
    qcopy := a.Slice[u8](bcode.Len()).Must()
    for i in 0..bcode.Len() {
        qcopy[i] = bcode[i]
    }
    qcopy[0] = lumen.QuickenOpcodeMin
    VerifyQuickenedCopy(mut v, &base, qcopy[..]).Must()
    Assert(Is(CopyRuleOf(mut v, &base, qcopy[..], no_breaks[..], false), Rule.DebugCopy))

    // 4. Mutating an operand byte -> LV16 rejection.
    bad_opr := a.Slice[u8](bcode.Len()).Must()
    for i in 0..bcode.Len() {
        bad_opr[i] = bcode[i]
    }
    bad_opr[2] = 99
    Assert(Is(CopyRuleOf(mut v, &base, bad_opr[..], no_breaks[..], true), Rule.DebugCopy))

    // 5. Replacing the Wide prefix byte itself with Break instead of the opcode byte after prefix -> LV16 rejection.
    bad_pref := a.Slice[u8](bcode.Len()).Must()
    for i in 0..bcode.Len() {
        bad_pref[i] = bcode[i]
    }
    bad_pref[3] = ops.OpCode(ops.Op.Break)
    bad_sites := [BreakSite(pc: 3, opcode_off: 3, orig_opcode: lumen.PrefixWide)]
    Assert(Is(CopyRuleOf(mut v, &base, bad_pref[..], bad_sites[..], true), Rule.DebugCopy))

    // 6. Missing BreakSite for a Break byte -> LV16 rejection.
    Assert(Is(CopyRuleOf(mut v, &base, copy[..], no_breaks[..], true), Rule.DebugCopy))

    // 7. Stray BreakSite on an unmodified instruction -> LV16 rejection.
    Assert(Is(CopyRuleOf(mut v, &base, bcode, sites[..], true), Rule.DebugCopy))

    // 8. Length mismatch -> LV16 rejection.
    Assert(Is(CopyRuleOf(mut v, &base, bcode[0..bcode.Len() - 1], no_breaks[..], true), Rule.DebugCopy))
}

CopyRuleOf(v: mut Verifier, base: &lumen.CodeRecord, copy_code: []u8, breaks: []BreakSite, allow_quicken: bool): ?Rule {
    VerifyCodeCopy(v, base, copy_code, breaks, allow_quicken) else {
        return some(v.LastRejection().rule)
    }
    return none
}
