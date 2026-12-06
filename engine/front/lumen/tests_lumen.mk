// Why: verify instruction encoding/decoding, constant-pool deduplication, jump relaxation, CodeRecord
// serialization, and malformed-input handling.
//
// What: unit tests covering narrow/wide/extra-wide instruction round-trips, all 159 opcodes, jump
// boundary convergence, and CodeRecord/ConstPool/SourceMap decoding.
//
// How: exercises CodeBuilder, EncodeInstruction, DecodeInstruction, and DecodeCodeRecord on valid edge
// cases and crafted malformed byte sequences.

import spectrum.ops
import spectrum.sem

test "lumen layer and function kind masks match spectrum.sem" {
    Assert(Layer() >= 1)
    Assert(FunctionKindBit(FunctionKind.Normal) == sem.FnNormal)
    Assert(FunctionKindBit(FunctionKind.Arrow) == sem.FnArrow)
    Assert(FunctionKindBit(FunctionKind.DerivedCtor) == sem.FnDerivedCtor)
    Assert(FunctionKindBit(FunctionKind.Generator) == sem.FnGenerator)
    Assert(FunctionKindBit(FunctionKind.Async) == sem.FnAsync)
    Assert(FunctionKindBit(FunctionKind.Module) == sem.FnModule)
    Assert(FunctionKindBit(FunctionKind.Eval) == sem.FnEval)
    for k_u8 in 0..16 {
        k := FunctionKindFromU8(Trunc[u8](k_u8)).Must()
        Assert(FunctionKindToU8(k) == Trunc[u8](k_u8))
    }
    Assert(FunctionKindFromU8(16).IsNone())
}

test "instruction encode and decode round-trip across narrow wide and extra-wide operands" (sys: &System) {
    var buf := List[u8].New(sys.arena)

    // 1. Narrow 0-operand and signed Imm boundary (-128..127)
    nop_ops := [OpImm(0)]
    _ = nop_ops
    var empty_ops: [0]Operand = []
    w_nop := EncodeInstruction(ops.Op.Nop, empty_ops[..], mut buf).Must()
    Assert(w_nop == OperandWidth.Narrow)
    Assert(buf.Len() == 1)

    ld_min8 := [OpReg(1), OpImm(-128)]
    w1 := EncodeInstruction(ops.Op.LdInt, ld_min8[..], mut buf).Must()
    Assert(w1 == OperandWidth.Narrow)

    ld_max8 := [OpReg(255), OpImm(127)]
    w2 := EncodeInstruction(ops.Op.LdInt, ld_max8[..], mut buf).Must()
    Assert(w2 == OperandWidth.Narrow)

    // 2. Wide via Imm = -129 and RegRun = (300, 5)
    ld_wide := [OpReg(2), OpImm(-129)]
    w3 := EncodeInstruction(ops.Op.LdInt, ld_wide[..], mut buf).Must()
    Assert(w3 == OperandWidth.Wide)

    call_wide := [OpReg(10), OpReg(11), OpReg(12), OpRegRun(300, 5), OpSlot(2)]
    w4 := EncodeInstruction(ops.Op.Call, call_wide[..], mut buf).Must()
    Assert(w4 == OperandWidth.Wide)

    // 3. ExtraWide via RegRun count > 65535 and negative i32 min Imm
    ld_xw := [OpReg(3), OpImm(-2_147_483_648)]
    w5 := EncodeInstruction(ops.Op.LdInt, ld_xw[..], mut buf).Must()
    Assert(w5 == OperandWidth.ExtraWide)

    call_xw := [OpReg(70_000), OpReg(1), OpReg(2), OpRegRun(3, 65_536), OpSlot(99)]
    w6 := EncodeInstruction(ops.Op.Call, call_xw[..], mut buf).Must()
    Assert(w6 == OperandWidth.ExtraWide)

    // Decode sequentially and verify every field and byte length.
    bytes := buf.Items()
    var pc: u32 = 0

    d0 := DecodeInstruction(bytes, pc).Must()
    Assert(d0.op == ops.Op.Nop && d0.width == OperandWidth.Narrow && d0.len == 1 && d0.operand_count == 0)
    pc += d0.len

    d1 := DecodeInstruction(bytes, pc).Must()
    Assert(d1.op == ops.Op.LdInt && d1.width == OperandWidth.Narrow && d1.len == 3)
    Assert(d1.operands[0].val == 1 && d1.operands[1].val == -128)
    pc += d1.len

    d2 := DecodeInstruction(bytes, pc).Must()
    Assert(d2.op == ops.Op.LdInt && d2.width == OperandWidth.Narrow && d2.len == 3)
    Assert(d2.operands[0].val == 255 && d2.operands[1].val == 127)
    pc += d2.len

    d3 := DecodeInstruction(bytes, pc).Must()
    Assert(d3.op == ops.Op.LdInt && d3.width == OperandWidth.Wide && d3.len == 6)
    Assert(bytes[Cast[int](pc)] == PrefixWide)
    Assert(d3.operands[0].val == 2 && d3.operands[1].val == -129)
    pc += d3.len

    d4 := DecodeInstruction(bytes, pc).Must()
    Assert(d4.op == ops.Op.Call && d4.width == OperandWidth.Wide && d4.len == 14)
    Assert(d4.operands[3].kind == sem.OperandKind.RegRun)
    Assert(d4.operands[3].val == 300 && d4.operands[3].count == 5)
    Assert(d4.operands[4].val == 2)
    pc += d4.len

    d5 := DecodeInstruction(bytes, pc).Must()
    Assert(d5.op == ops.Op.LdInt && d5.width == OperandWidth.ExtraWide && d5.len == 10)
    Assert(bytes[Cast[int](pc)] == PrefixExtraWide)
    Assert(d5.operands[0].val == 3 && d5.operands[1].val == -2_147_483_648)
    pc += d5.len

    d6 := DecodeInstruction(bytes, pc).Must()
    Assert(d6.op == ops.Op.Call && d6.width == OperandWidth.ExtraWide && d6.len == 26)
    Assert(d6.operands[0].val == 70_000 && d6.operands[3].val == 3 && d6.operands[3].count == 65_536 && d6.operands[4].val == 99)
    pc += d6.len
    Assert(Cast[int](pc) == bytes.Len())
}

test "DecodeInstruction rejects double prefixes, unknown opcodes, and truncated inputs without panic" {
    bad_double1 := [PrefixWide, PrefixWide, ops.OpCode(ops.Op.Nop)]
    var e1 := false
    _ = DecodeInstruction(bad_double1[..], 0) else { e1 = true }
    Assert(e1)

    bad_double2 := [PrefixExtraWide, PrefixWide, ops.OpCode(ops.Op.Nop)]
    var e2 := false
    _ = DecodeInstruction(bad_double2[..], 0) else { e2 = true }
    Assert(e2)

    bad_op := [u8(0xC0)]
    var e3 := false
    _ = DecodeInstruction(bad_op[..], 0) else { e3 = true }
    Assert(e3)

    trailing_prefix := [PrefixWide]
    var e4 := false
    _ = DecodeInstruction(trailing_prefix[..], 0) else { e4 = true }
    Assert(e4)

    trunc_wide := [PrefixWide, ops.OpCode(ops.Op.LdInt), 1, 0, 2]
    var e5 := false
    _ = DecodeInstruction(trunc_wide[..], 0) else { e5 = true }
    Assert(e5)

    var empty: [0]u8 = []
    var e6 := false
    _ = DecodeInstruction(empty[..], 0) else { e6 = true }
    Assert(e6)
}

test "constant pool deduplication preserves float bit patterns and distinct entry kinds" (sys: &System) {
    var cp := ConstPool.New(sys.arena)

    // +0.0 vs -0.0 must not deduplicate together; identical doubles must deduplicate.
    pos_z := cp.AddFloat(0.0).Must()
    neg_z := cp.AddDouble(0x8000_0000_0000_0000).Must()
    pos_z2 := cp.AddDouble(0).Must()
    Assert(pos_z == 0 && neg_z == 1 && pos_z2 == pos_z)

    // Int32 deduplication
    i0 := cp.AddInt32(42).Must()
    i1 := cp.AddInt32(-42).Must()
    i0_dup := cp.AddInt32(42).Must()
    Assert(i0 != i1 && i0_dup == i0)

    // Strings & atoms deduplication
    s0 := cp.AddString("hello").Must()
    s1 := cp.AddString("world").Must()
    s0_dup := cp.AddAtom(0, "hello").Must()
    a0 := cp.AddAtom(7, "hello").Must()
    Assert(s0 != s1 && s0_dup == s0 && a0 != s0)
    Assert(cp.AtomStr(s0).Must() == "hello")
    Assert(cp.AtomStr(a0).Must() == "hello")

    // BigInt, RegExp, Template, Object/Array blueprints, Sub-function
    b0 := cp.AddBigInt("900719925474099312345").Must()
    b0_dup := cp.AddBigInt("900719925474099312345").Must()
    Assert(b0_dup == b0)
    Assert(cp.BigIntDigits(b0).Must() == "900719925474099312345")

    rx0 := cp.AddRegExp(3, "^[a-z]+$").Must()
    rx1 := cp.AddRegExp(1, "^[a-z]+$").Must()
    rx0_dup := cp.AddRegExp(3, "^[a-z]+$").Must()
    Assert(rx0 != rx1 && rx0_dup == rx0)

    tpl0 := cp.AddTemplate(1, b"raw\x00cooked").Must()
    tpl0_dup := cp.AddTemplate(1, b"raw\x00cooked").Must()
    Assert(tpl0_dup == tpl0)

    obj0 := cp.AddObjectBlueprint(12, 2, b"\x01\x02").Must()
    obj0_dup := cp.AddObjectBlueprint(12, 2, b"\x01\x02").Must()
    arr0 := cp.AddArrayBlueprint(1, 4, b"").Must()
    fn0 := cp.AddFunction(5).Must()
    fn0_dup := cp.AddFunction(5).Must()
    Assert(obj0_dup == obj0 && obj0 != arr0 && fn0_dup == fn0)

    // Verify ConstTagMatches against Spectrum's ConstKind
    Assert(ConstTagMatches(ConstTag.Double, sem.ConstKind.Any))
    Assert(ConstTagMatches(ConstTag.Int32, sem.ConstKind.Any))
    Assert(ConstTagMatches(ConstTag.Atom, sem.ConstKind.Atom))
    Assert(ConstTagMatches(ConstTag.ObjectBlueprint, sem.ConstKind.Boilerplate))
    Assert(ConstTagMatches(ConstTag.ArrayBlueprint, sem.ConstKind.Boilerplate))
    Assert(ConstTagMatches(ConstTag.Function, sem.ConstKind.Function))
    Assert(!ConstTagMatches(ConstTag.Function, sem.ConstKind.Any))
}

test "multi-pass jump relaxation cascades narrow to wide and converges monotonically" (sys: &System) {
    var cb := CodeBuilder.New(sys.arena, FunctionKind.Normal, 1)
    cb.SetRegisters(1, 4)

    outer_target := cb.NewLabel().Must()
    inner_target := cb.NewLabel().Must()

    // Instruction 0: outer Jmp (Narrow = 2 bytes).
    // Place inner_target carefully so initial distance from instr 0 to outer_target is exactly 127 bytes:
    //   instr 0: Jmp outer_target (initially 2 bytes) -> pc 0
    //   instr 1: inner Jmp inner_target (initially 2 bytes) -> pc 2, initially 128 bytes to inner_target!
    //   123 Nop bytes -> pc 4..127 -> wait: inner_target at 2 + 2 + 126 = 130 (distance 128 from instr 1 -> widens to Wide = 4 bytes!)
    //   If outer_target is placed BEFORE inner_target? Wait: put 123 Nops, outer_target at 127, then 1 more Nop, then inner_target!
    //   Let's check:
    //     pc=0: instr 0 (Jmp outer_target, 2 bytes)
    //     pc=2: instr 1 (Jmp inner_target, 2 bytes)
    //     pc=4..126: 123 Nop instructions (123 bytes)
    //     pc=127: outer_target (distance from instr 0 = 127 - 0 = 127 -> fits in Narrow i8!)
    //     pc=127..129: 3 Nop instructions (3 bytes)
    //     pc=130: inner_target (distance from instr 1 = 130 - 2 = 128 -> overflows Narrow i8 -> widens instr 1 to Wide = 4 bytes!)
    //   Pass 1: instr 1 widens (+2 bytes), pushing outer_target from 127 to 129!
    //   Pass 2: instr 0 now has distance 129 -> overflows Narrow i8 -> widens instr 0 to Wide (4 bytes)!
    //   Pass 3: no jump grows -> fixed point reached!
    _ = cb.EmitJump(outer_target).Must()
    _ = cb.EmitJump(inner_target).Must()
    var empty_ops: [0]Operand = []
    for _ in 0..123 {
        _ = cb.Emit(ops.Op.Nop, empty_ops[..]).Must()
    }
    cb.BindLabel(outer_target).Must()
    for _ in 0..3 {
        _ = cb.Emit(ops.Op.Nop, empty_ops[..]).Must()
    }
    cb.BindLabel(inner_target).Must()
    ret_ops := [OpReg(0)]
    _ = cb.Emit(ops.Op.Return, ret_ops[..]).Must()

    rec := cb.Build().Must()
    bytes := rec.code.Items()
    d0 := DecodeInstruction(bytes, 0).Must()
    Assert(d0.op == ops.Op.Jmp && d0.width == OperandWidth.Wide && d0.len == 4)
    d1 := DecodeInstruction(bytes, 4).Must()
    Assert(d1.op == ops.Op.Jmp && d1.width == OperandWidth.Wide && d1.len == 4)

    // Verify exact decoded target pcs land on Nop / Return instructions.
    outer_pc := Trunc[u32](i64(d0.pc) + d0.operands[0].val)
    inner_pc := Trunc[u32](i64(d1.pc) + d1.operands[0].val)
    Assert(outer_pc == 4 + 4 + 123)
    Assert(inner_pc == outer_pc + 3)
    Assert(DecodeInstruction(bytes, outer_pc).Must().op == ops.Op.Nop)
    Assert(DecodeInstruction(bytes, inner_pc).Must().op == ops.Op.Return)
    // Must take 3 passes: pass 1 widens inner, pass 2 widens outer, pass 3 confirms fixed point.
    Assert(cb.last_relax_passes == 3)
}

test "backward Loop and forward branches widen to ExtraWide cleanly and terminate" (sys: &System) {
    var cb := CodeBuilder.New(sys.arena, FunctionKind.Normal, 0)
    cb.SetRegisters(0, 2)

    loop_hdr := cb.NewLabel().Must()
    exit_lbl := cb.NewLabel().Must()
    slot := cb.AllocSlot(sem.SlotKind.Loop).Must()

    // Outer forward conditional jump spanning > 32767 bytes (requires ExtraWide).
    _ = cb.EmitCondJump(ops.Op.JmpFalse, 1, exit_lbl).Must()
    cb.BindLabel(loop_hdr).Must()
    var empty_ops: [0]Operand = []
    for _ in 0..33_000 {
        _ = cb.Emit(ops.Op.Nop, empty_ops[..]).Must()
    }
    _ = cb.EmitLoop(loop_hdr, slot).Must()
    cb.BindLabel(exit_lbl).Must()
    ret_ops := [OpReg(1)]
    _ = cb.Emit(ops.Op.Return, ret_ops[..]).Must()

    rec := cb.Build().Must()
    bytes := rec.code.Items()
    d_fwd := DecodeInstruction(bytes, 0).Must()
    Assert(d_fwd.op == ops.Op.JmpFalse && d_fwd.width == OperandWidth.ExtraWide)
    exit_pc := Trunc[u32](i64(d_fwd.pc) + d_fwd.operands[1].val)
    Assert(DecodeInstruction(bytes, exit_pc).Must().op == ops.Op.Return)

    // Verify Loop backward jump lands exactly on loop_hdr (after d_fwd).
    loop_pc := d_fwd.len + 33_000
    d_loop := DecodeInstruction(bytes, loop_pc).Must()
    Assert(d_loop.op == ops.Op.Loop && d_loop.width == OperandWidth.ExtraWide)
    hdr_pc := Trunc[u32](i64(d_loop.pc) + d_loop.operands[0].val)
    Assert(hdr_pc == d_fwd.len)
    Assert(cb.last_relax_passes >= 2 && cb.last_relax_passes <= 4)
}

test "CodeRecord round-trip preserves handlers, suspends, captures, TDZ, names, switches, and >130 source map entries" (sys: &System) {
    var cb := CodeBuilder.New(sys.arena, FunctionKind.Generator, 2)
    cb.SetFlags(FlagStrict | FlagUsesThis | FlagSimpleParams)
    cb.SetRegisters(3, 6)
    cb.SetLength(1)

    fn_name := cb.consts.AddAtom(42, "genFn").Must()
    cb.SetMetadata(fn_name, 100, 250)

    k_dbl := cb.consts.AddFloat(3.5).Must()
    _ = cb.consts.AddBigInt("12345678901234567890").Must()
    _ = cb.consts.AddFunction(9).Must()

    cb.MarkTdzReg(2).Must()
    cb.MarkTdzReg(5).Must()
    _ = cb.AddCapture(CaptureKind.Value, CaptureSrc.ParentReg, 1).Must()
    _ = cb.AddCapture(CaptureKind.Cell, CaptureSrc.ParentCell, 3).Must()
    cb.AddName(101, NamePlace.Reg, 2).Must()
    cb.AddName(102, NamePlace.Capture, 1).Must()

    try_start := cb.NewLabel().Must()
    try_end := cb.NewLabel().Must()
    catch_lbl := cb.NewLabel().Must()
    sw_c1 := cb.NewLabel().Must()
    sw_def := cb.NewLabel().Must()
    cb.AddHandler(try_start, try_end, catch_lbl, HandlerKind.Catch).Must()

    sw_cases := [
        PendingSwitchCase(is_str: false, int_key: 1, str_atom: 0, target_label: sw_c1),
    ]
    k_sw := cb.EmitSwitchTable(sw_def, sw_cases[..]).Must()

    // Emit 140 instructions with source map marks to exercise 3 checkpoint blocks (0, 64, 128).
    cb.BindLabel(try_start).Must()
    cb.MarkSource(100, true).Must()
    ld_ops := [OpReg(3), OpConst(k_dbl)]
    _ = cb.Emit(ops.Op.LdConst, ld_ops[..]).Must()

    for i in 1..135 {
        src_p := if i == 70 { u32(50) } else { 100 + Trunc[u32](i * 2) }
        cb.MarkSource(src_p, (i % 5) == 0).Must()
        var nop_empty: [0]Operand = []
        _ = cb.Emit(ops.Op.Nop, nop_empty[..]).Must()
    }

    // Suspend point at Yield
    cb.MarkSource(400, true).Must()
    yield_idx := cb.Emit(ops.Op.Yield, [OpReg(3), OpReg(4), OpIndex(0)][..]).Must()
    live_regs := [u16(1), u16(4)]
    _ = cb.AddSuspend(yield_idx, live_regs[..]).Must()
    _ = cb.Emit(ops.Op.GenResumeMode, [OpReg(3), OpReg(4)][..]).Must()
    _ = cb.Emit(ops.Op.SwitchInt, [OpReg(3), OpConst(k_sw)][..]).Must()

    cb.BindLabel(try_end).Must()
    cb.BindLabel(sw_c1).Must()
    cb.BindLabel(sw_def).Must()
    _ = cb.Emit(ops.Op.Return, [OpReg(3)][..]).Must()

    cb.BindLabel(catch_lbl).Must()
    _ = cb.Emit(ops.Op.GetPending, [OpReg(4), OpReg(5)][..]).Must()
    _ = cb.Emit(ops.Op.ReThrow, [OpReg(5)][..]).Must()

    rec := cb.Build().Must()
    encoded := rec.Encode(sys.arena).Must()
    decoded := DecodeCodeRecord(sys.arena, encoded.Items()).Must()

    Assert(decoded.kind == FunctionKind.Generator)
    Assert(decoded.flags == (FlagStrict | FlagUsesThis | FlagSimpleParams))
    Assert(decoded.param_count == 2 && decoded.local_count == 3 && decoded.reg_count == 6 && decoded.length == 1)
    Assert(decoded.FrameCells() == 16)
    Assert(decoded.name_atom == fn_name && decoded.source_start == 100 && decoded.source_len == 250)
    Assert(decoded.code.Len() == rec.code.Len())
    for i in 0..rec.code.Len() {
        Assert(decoded.code.Items()[i] == rec.code.Items()[i])
    }
    Assert(decoded.consts.Len() == rec.consts.Len())
    Assert(decoded.handlers.Len() == 1)
    Assert(decoded.handlers.Items()[0].kind == HandlerKind.Catch)
    Assert(decoded.handlers.Items()[0].start_pc < decoded.handlers.Items()[0].end_pc)
    Assert(decoded.handlers.Items()[0].handler_pc >= decoded.handlers.Items()[0].end_pc)
    Assert(decoded.suspends.Len() == 1)
    Assert(decoded.suspends.Items()[0].resume_pc > decoded.suspends.Items()[0].suspend_pc)
    Assert(decoded.captures.Len() == 2)
    Assert(decoded.captures.Items()[0].kind == CaptureKind.Value)
    Assert(decoded.captures.Items()[1].kind == CaptureKind.Cell)
    Assert(decoded.IsTdzReg(2) && decoded.IsTdzReg(5) && !decoded.IsTdzReg(0) && !decoded.IsTdzReg(3))
    Assert(decoded.names.Len() == 2)
    Assert(decoded.names.Items()[0].atom == 101 && decoded.names.Items()[0].place == NamePlace.Reg)
    Assert(decoded.positions.Len() == 136)

    // Verify patched SwitchTable resolves to valid instruction start.
    sw_dec := decoded.consts.DecodeSwitchTable(sys.arena, k_sw).Must()
    Assert(sw_dec.cases.Len() == 1)
    Assert(DecodeInstruction(decoded.code.Items(), sw_dec.cases.Items()[0].target_pc).Must().op == ops.Op.Return)
    Assert(DecodeInstruction(decoded.code.Items(), sw_dec.default_pc).Must().op == ops.Op.Return)

    // Verify checkpointed encoded LookupSourcePosEncoded agrees with LookupSourcePos at every entry and between entries.
    for ent in decoded.positions.Items() {
        got_dec := LookupSourcePos(decoded.positions.Items(), ent.pc).Must()
        got_enc := LookupSourcePosEncoded(decoded.positions_encoded.Items(), ent.pc).Must().Must()
        Assert(got_enc.pc == got_dec.pc && got_enc.source_pos == got_dec.source_pos && got_enc.is_stmt == got_dec.is_stmt)
    }
    // Check an intermediate pc inside checkpoint block 2 (after entry 64).
    mid_pc := decoded.positions.Items()[100].pc
    mid_hit := LookupSourcePosEncoded(decoded.positions_encoded.Items(), mid_pc).Must().Must()
    Assert(mid_hit.pc == mid_pc && mid_hit.source_pos == decoded.positions.Items()[100].source_pos)
}

test "CodeBuilder and DecodeCodeRecord reject malformed inputs without panic" (sys: &System) {
    // Unbound label rejected
    var cb1 := CodeBuilder.New(sys.arena, FunctionKind.Normal, 0)
    lbl := cb1.NewLabel().Must()
    _ = cb1.EmitJump(lbl).Must()
    var fail1 := false
    _ = cb1.Build() else { fail1 = true }
    Assert(fail1)

    // Duplicate BindLabel rejected
    cb1.BindLabel(lbl).Must()
    var fail2 := false
    cb1.BindLabel(lbl) else { fail2 = true }
    Assert(fail2)

    // Frame limit exceeded rejected (LV1)
    var cb2 := CodeBuilder.New(sys.arena, FunctionKind.Normal, 65_000)
    cb2.SetRegisters(0, 1000)
    var fail3 := false
    _ = cb2.Build() else { fail3 = true }
    Assert(fail3)

    // Truncated / bad magic / corrupted CodeRecord buffers never panic
    var fail4 := false
    _ = DecodeCodeRecord(sys.arena, b"") else { fail4 = true }
    Assert(fail4)
    var fail5 := false
    _ = DecodeCodeRecord(sys.arena, b"BADMAGIC00000000000000000000000") else { fail5 = true }
    Assert(fail5)

    var valid_cb := CodeBuilder.New(sys.arena, FunctionKind.Script, 0)
    _ = valid_cb.Emit(ops.Op.LdUndef, [OpReg(1)][..]).Must()
    _ = valid_cb.Emit(ops.Op.Return, [OpReg(1)][..]).Must()
    valid_rec := valid_cb.Build().Must()
    valid_bytes := valid_rec.Encode(sys.arena).Must()
    // Truncate at every prefix length
    for cut in 0..valid_bytes.Len() {
        var cut_fail := false
        _ = DecodeCodeRecord(sys.arena, valid_bytes.Items()[0..cut]) else { cut_fail = true }
        Assert(cut_fail)
    }
}

SampleOperandForKind(k: sem.OperandKind, idx: int, scale: u32): Operand {
    s := Trunc[u32](idx) + scale
    return match k {
        sem.OperandKind.None { Operand(kind: sem.OperandKind.None, val: 0, count: 0) }
        sem.OperandKind.Reg { OpReg(s) }
        sem.OperandKind.RegRun { OpRegRun(s, 3 + scale) }
        sem.OperandKind.Imm { OpImm(-Trunc[i32](s)) }
        sem.OperandKind.Const { OpConst(s) }
        sem.OperandKind.Slot { OpSlot(s) }
        sem.OperandKind.Jump { OpJump(-Trunc[i32](s)) }
        sem.OperandKind.Intrinsic { OpIntrinsic(s) }
        sem.OperandKind.Capture { OpCapture(s) }
        sem.OperandKind.Index { OpIndex(s) }
    }
}

test "all 159 spectrum.ops.Op shapes encode, decode, and validate operand errors without panic" (sys: &System) {
    widths := [OperandWidth.Narrow, OperandWidth.Wide, OperandWidth.ExtraWide]
    scales: [3]u32 = [1, 300, 70_000]
    for w_idx in 0..3 {
        w := widths[w_idx]
        scale := scales[w_idx]
        for op in ops.AllOps {
            meta := ops.OpMetaOf(op)
            cnt := Cast[int](meta.operand_count)
            var ops_arr: [5]Operand = [
                SampleOperandForKind(meta.operands[0], 0, scale),
                SampleOperandForKind(meta.operands[1], 1, scale),
                SampleOperandForKind(meta.operands[2], 2, scale),
                SampleOperandForKind(meta.operands[3], 3, scale),
                SampleOperandForKind(meta.operands[4], 4, scale),
            ]
            var buf := List[u8].New(sys.arena)
            written := EncodeInstructionWithWidth(op, ops_arr[0..cnt], w, mut buf).Must()
            Assert(written == InstructionSize(op, w))
            Assert(Cast[int](written) == buf.Len())

            dec := DecodeInstruction(buf.Items(), 0).Must()
            Assert(dec.op == op && dec.width == w && dec.len == written && dec.operand_count == meta.operand_count)
            for i in 0..cnt {
                Assert(dec.operands[i].kind == ops_arr[i].kind)
                Assert(dec.operands[i].val == ops_arr[i].val)
                Assert(dec.operands[i].count == ops_arr[i].count)
            }
        }
    }

    // Reject wrong operand count, wrong kind, narrower width than required, and out-of-range scalars.
    var tmp := List[u8].New(sys.arena)
    var err_cnt := false
    _ = EncodeInstruction(ops.Op.LdInt, [OpReg(1)][..], mut tmp) else { err_cnt = true }
    Assert(err_cnt)

    var err_kind := false
    _ = EncodeInstruction(ops.Op.LdInt, [OpReg(1), OpReg(2)][..], mut tmp) else { err_kind = true }
    Assert(err_kind)

    var err_narrow := false
    _ = EncodeInstructionWithWidth(ops.Op.LdInt, [OpReg(1), OpImm(128)][..], OperandWidth.Narrow, mut tmp) else { err_narrow = true }
    Assert(err_narrow)

    var err_range := false
    _ = MinWidthUnsigned(0x1_0000_0000) else { err_range = true }
    Assert(err_range)

    var err_srange := false
    _ = MinWidthSigned(2_147_483_648) else { err_srange = true }
    Assert(err_srange)
}

test "jump relaxation exact signed i8/i16 boundaries, backward Loop widening, and side-table PCs" (sys: &System) {
    // 1. Exact forward +127 (Narrow) vs +128 (Wide) boundary.
    // Jmp(2 bytes) + 125 Nops = 127 bytes -> target at pc=127 fits in Narrow i8.
    var cb_fwd127 := CodeBuilder.New(sys.arena, FunctionKind.Normal, 0)
    t127 := cb_fwd127.NewLabel().Must()
    _ = cb_fwd127.EmitJump(t127).Must()
    var empty_ops: [0]Operand = []
    for _ in 0..125 {
        _ = cb_fwd127.Emit(ops.Op.Nop, empty_ops[..]).Must()
    }
    cb_fwd127.BindLabel(t127).Must()
    _ = cb_fwd127.Emit(ops.Op.Return, [OpReg(0)][..]).Must()
    rec127 := cb_fwd127.Build().Must()
    d127 := DecodeInstruction(rec127.code.Items(), 0).Must()
    Assert(d127.width == OperandWidth.Narrow && d127.operands[0].val == 127)

    // Jmp(2 bytes) + 126 Nops = 128 bytes -> overflows +127 and widens to Wide (4 bytes, rel=130).
    var cb_fwd128 := CodeBuilder.New(sys.arena, FunctionKind.Normal, 0)
    t128 := cb_fwd128.NewLabel().Must()
    _ = cb_fwd128.EmitJump(t128).Must()
    for _ in 0..126 {
        _ = cb_fwd128.Emit(ops.Op.Nop, empty_ops[..]).Must()
    }
    cb_fwd128.BindLabel(t128).Must()
    _ = cb_fwd128.Emit(ops.Op.Return, [OpReg(0)][..]).Must()
    rec128 := cb_fwd128.Build().Must()
    d128 := DecodeInstruction(rec128.code.Items(), 0).Must()
    Assert(d128.width == OperandWidth.Wide && d128.operands[0].val == 130)

    // 2. Exact backward Loop -128 (Narrow) vs -129 (Wide) and inner jump forcing Loop to widen,
    //    while verifying ExceptionHandler, SuspendEntry, SwitchTable, and SourceMapEntry PCs track relaxation.
    var cb := CodeBuilder.New(sys.arena, FunctionKind.Generator, 0)
    cb.SetRegisters(0, 4)
    hdr := cb.NewLabel().Must()
    inner_tgt := cb.NewLabel().Must()
    try_start := cb.NewLabel().Must()
    try_end := cb.NewLabel().Must()
    catch_lbl := cb.NewLabel().Must()
    sw_def := cb.NewLabel().Must()
    loop_slot := cb.AllocSlot(sem.SlotKind.Loop).Must()

    cb.BindLabel(hdr).Must()
    cb.BindLabel(try_start).Must()
    // Inner Jmp spanning 128 bytes when Narrow (2 + 126 Nops = 128 -> widens to 4 bytes!).
    _ = cb.EmitJump(inner_tgt).Must()
    // Place 126 Nops so initially loop_pc = 0 + 2 + 126 = 128 (rel = -128, fits Narrow!),
    // then inner Jmp widens (+2 bytes), pushing loop_pc to 130 (rel = -130, MUST widen Loop to Wide!).
    for _ in 0..126 {
        _ = cb.Emit(ops.Op.Nop, empty_ops[..]).Must()
    }
    cb.BindLabel(inner_tgt).Must()
    cb.MarkSource(55, true).Must()
    y_idx := cb.Emit(ops.Op.Yield, [OpReg(1), OpReg(2), OpIndex(0)][..]).Must()
    _ = cb.AddSuspend(y_idx, [u16(1)][..]).Must()
    _ = cb.Emit(ops.Op.GenResumeMode, [OpReg(1), OpReg(2)][..]).Must()
    _ = cb.EmitLoop(hdr, loop_slot).Must()
    cb.BindLabel(try_end).Must()
    cb.BindLabel(sw_def).Must()
    k_sw := cb.EmitSwitchTable(sw_def, [PendingSwitchCase(is_str: false, int_key: 7, str_atom: 0, target_label: catch_lbl)][..]).Must()
    _ = cb.Emit(ops.Op.SwitchInt, [OpReg(1), OpConst(k_sw)][..]).Must()
    _ = cb.Emit(ops.Op.Return, [OpReg(1)][..]).Must()
    cb.BindLabel(catch_lbl).Must()
    cb.MarkSource(99, true).Must()
    _ = cb.Emit(ops.Op.GetPending, [OpReg(2), OpReg(3)][..]).Must()
    _ = cb.Emit(ops.Op.ReThrow, [OpReg(3)][..]).Must()
    cb.AddHandler(try_start, try_end, catch_lbl, HandlerKind.Catch).Must()

    rec := cb.Build().Must()
    code := rec.code.Items()
    // Verify inner_tgt shifted by +2 (inner Jmp became Wide = 4 bytes) -> Yield is at pc = 4 + 126 = 130.
    Assert(rec.suspends.Items()[0].suspend_pc == 130)
    Assert(DecodeInstruction(code, rec.suspends.Items()[0].suspend_pc).Must().op == ops.Op.Yield)
    Assert(DecodeInstruction(code, rec.suspends.Items()[0].resume_pc).Must().op == ops.Op.GenResumeMode)

    // Verify Loop widened to Wide or ExtraWide and jumps back to pc 0.
    // Yield(4 bytes at 130..134) + GenResumeMode(3 bytes at 134..137) -> Loop at pc = 137 -> rel = -137 (Wide!).
    d_loop := DecodeInstruction(code, 137).Must()
    Assert(d_loop.op == ops.Op.Loop && d_loop.width == OperandWidth.Wide && d_loop.operands[0].val == -137)

    // Verify handler, switch table, and source map entries all point to exact instruction starts.
    h0 := rec.handlers.Items()[0]
    Assert(h0.start_pc == 0 && h0.end_pc == 137 + d_loop.len)
    Assert(DecodeInstruction(code, h0.handler_pc).Must().op == ops.Op.GetPending)
    sw := rec.consts.DecodeSwitchTable(sys.arena, k_sw).Must()
    Assert(sw.default_pc == h0.end_pc)
    Assert(sw.cases.Items()[0].target_pc == h0.handler_pc)
    Assert(rec.positions.Items()[0].pc == 130 && rec.positions.Items()[1].pc == h0.handler_pc)
}

test "DecodeConstPool and DecodeSourceMap reject crafted overflow/wraparound/bad-tag inputs without panic" (sys: &System) {
    // 1. ConstPool: count > 1_000_000, huge blob_len, invalid tag 99, out-of-bounds blob_off.
    bad_cnt := [u8(0x01), 0x42, 0x0F, 0x00, 0x00, 0x00, 0x00, 0x00]
    var p0 := 0
    var e_cnt := false
    _ = DecodeConstPool(sys.arena, bad_cnt[..], mut p0) else { e_cnt = true }
    Assert(e_cnt)

    huge_blob := [u8(0x00), 0x00, 0x00, 0x00, 0xFF, 0xFF, 0xFF, 0xFF]
    var p1 := 0
    var e_blob := false
    _ = DecodeConstPool(sys.arena, huge_blob[..], mut p1) else { e_blob = true }
    Assert(e_blob)

    // 1 entry with invalid tag 99 (8 + 29 = 37 bytes)
    var bad_tag: [37]u8 = [0; 37]
    bad_tag[0] = 1
    bad_tag[8] = 99
    var p2 := 0
    var e_tag := false
    _ = DecodeConstPool(sys.arena, bad_tag[..], mut p2) else { e_tag = true }
    Assert(e_tag)

    // 1 entry with valid tag 0 (Double) but blob_off=5, blob_len=1 while total blob_len=2
    var bad_boff: [39]u8 = [0; 39]
    bad_boff[0] = 1
    bad_boff[4] = 2
    bad_boff[8] = 0
    bad_boff[8 + 21] = 5
    bad_boff[8 + 25] = 1
    var p3 := 0
    var e_boff := false
    _ = DecodeConstPool(sys.arena, bad_boff[..], mut p3) else { e_boff = true }
    Assert(e_boff)

    // 2. SourceMap: crafted u64::MAX pc_delta wraparound after pc=100 must fail BadSourceMap!
    // Header: count=2, cp_count=1, cp0=(off=4, pc=100, src=0, stmt=0)
    // Entry 0: pc_delta=100 (0x64), packed_src=0 (0x00)
    // Entry 1: pc_delta=u64::MAX (9x0xFF, 0x01), packed_src=0 (0x00)
    var sm_wrap := List[u8].New(sys.arena)
    // count = 2, cp_count = 1
    for b in [u8(2), 0, 0, 0, 1, 0, 0, 0] {
        sm_wrap.Push(b).Must()
    }
    // checkpoint 0: stream_off=2, pc=100, src=0, stmt=0
    for b in [u8(2), 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] {
        sm_wrap.Push(b).Must()
    }
    // entry 0: pc_delta=100, packed=0
    sm_wrap.Push(100).Must()
    sm_wrap.Push(0).Must()
    // entry 1: pc_delta=u64::MAX (10-byte varint), packed=0
    for _ in 0..9 {
        sm_wrap.Push(0xFF).Must()
    }
    sm_wrap.Push(0x01).Must()
    sm_wrap.Push(0).Must()

    var e_sm_dec := false
    _ = DecodeSourceMap(sys.arena, sm_wrap.Items()) else { e_sm_dec = true }
    Assert(e_sm_dec)

    var e_sm_lkp := false
    _ = LookupSourcePosEncoded(sm_wrap.Items(), 200) else { e_sm_lkp = true }
    Assert(e_sm_lkp)
}
