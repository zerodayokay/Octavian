// Why: Tests basic `ray.Run` execution, verified code pointers in `cx.code`, jump/loop execution, caller returns, and unverified frame rejection.
// What: One `test` block verifying `Run`, `cx.code` at entry and return, jumps, caller returns, and sentinel unwinding at base.
// How: Publishes hand-built `CodeBuilder` functions via `verify.VerifyAndPublish` and inspects `cx.code`, `cx.lumen_fp`, and `cx.realm` around `Run` calls.

import oct_base.bits
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cx
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import ray_gen
import rt
import runtime

// A record that creates no nested function.
struct NoKids {
    unused: u8
}

impl verify.ChildCaptures for NoKids {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        return none
    }
}

const Kids: NoKids = NoKids(unused: 0)
const Limits: verify.Limits = verify.Limits(intrinsics: 4, runtime_fns: 4, messages: 4, module_vars: 4)

// Makes `cb`'s function in `ct` and verifies and publishes its image with `ct`'s VerifyCap:
Publish(
    ct: mut trusted.CodeTable,
    cap: &trusted.VerifyCap,
    cta: &trusted.ClusterTrustedAlloc,
    a: &Arena,
    cb: mut lumen.CodeBuilder,
): PublishError!u32 {
    rec := try cb.Build()
    idx := try lumen.MakeFunction(ct, cta, a, &rec)
    var v := verify.Verifier.New(a)
    try verify.VerifyAndPublish(mut v, a, cap, ct.States(), idx, &Limits, &Kids)
    return idx
}

// What Publish can fail with: building or making the record, or its verification.
type PublishError = lumen.LumenError | verify.VerifyError

// Pushes function `idx`'s frame with no arguments, as a default-form caller does, entering a realm other
// than the caller's, and returns its base; none when `idx` has no entry or the push throws.
Push(h: mut roots.Heap, vs: mut stack.VmStack, ct: &trusted.CodeTable, idx: u32, return_state: u64): ?u64 {
    e := ct.GetFunction(idx) else {
        return none
    }
    fp := h.Cx().vm_sp
    f := runtime.CallFrame(
        fn_index: idx,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: 0,
        return_state: return_state,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: h.Cx().realm +% 0x100,
    )
    if runtime.PushFrame(h, vs, &f) != word.Undefined {
        return none
    }
    runtime.Prologue(vs, fp, e.Arity(), e.Regs(), 0)
    return some(fp)
}

// A strict function of no parameters and `regs` registers.
Fn(a: &Arena, regs: u16): lumen.CodeBuilder from a {
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb.SetFlags(lumen.FlagStrict)
    cb.SetRegisters(regs, regs)
    return cb
}

// The state compared on unwind: what a frame's push changed, and `cx.code`, which Run gives back on every exit.
struct Saved {
    vm_sp: u64
    lumen_fp: u64
    realm: uint
    depth: u32
    code: uint
}

SaveOf(c: &cx.Cx): Saved {
    return Saved(vm_sp: c.vm_sp, lumen_fp: c.lumen_fp, realm: c.realm, depth: c.js_depth, code: c.code)
}

Same(c: &cx.Cx, s: Saved): bool {
    return c.vm_sp == s.vm_sp && c.lumen_fp == s.lumen_fp && c.realm == s.realm && c.js_depth == s.depth && c.code == s.code
}

// The register the probed functions' code never touches: the test plants there the frame's own code address
// (CodeWord), which CodeProbe compares `cx.code` with.
const CodeReg: u32 = 3

// `addr`'s low 32 bits as an int32 value word, what the test plants in CodeReg: one test's images lie in one small
// trusted space, so the low bits tell them apart.
CodeWord(addr: uint): word.Value {
    return word.BoxInt32(bits.U32AsI32(Trunc[u32](addr)))
}

// What Run stores in `cx.code` for function `idx`'s frame: its verified image's address plus
// ImageCodeOffset; none for a function with no verified code.
CodeAddr(ct: &trusted.CodeTable, idx: u32): ?uint {
    img := ct.States().Verified(idx) else {
        return none
    }
    return some(img.Ref().Addr() + Cast[uint](lumen.ImageCodeOffset))
}

// A frame loop that checks, on every frame entry and every return into a caller, that `cx.code` names the running
// frame's own code (Run stores it at both), as the test planted it in CodeReg; then runs ray_gen's arms.
CodeProbe(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc: u32, thrown: mut u32): word.Value {
    if CodeWord(h.Cx().code) != vs.ReadReg(fp, CodeReg) {
        *thrown = pc
        return rt.Fallback
    }
    return ray_gen.RunFrame(h, vs, fp, consts, code, pc, thrown)
}

// The layout of the jumps function the Run test builds: a Wide Jmp at 0 over 150 one-byte Nops to the head, then
// head: LdInt r1, 2; LdTrue r2; JmpTrue r2, out; Loop head; out: Return r1. All narrow but the first Jmp.
const JHead: u32 = 154
const JCond: u32 = 159
const JLoop: u32 = 162
const JOut: u32 = 165
const JEnd: u32 = 167

// True iff `code`, the code array the loop runs (it goes on past the code section to the image's end), gives the
// jumps function's targets as its layout says: the backward Loop and JmpTrue's jump (operand 1, its operand 0 being
// a register), and nothing for an operand that is no Jump; and, cut at the code's end, nothing at the end and
// ReadCodeByte's 0xFF there while it reads the last byte.
TargetsRead(code: []u8): bool {
    if code.Len() < Cast[int](JEnd) {
        return false
    }
    back := runtime.RayRt.JumpTarget(code, JLoop, 0) else {
        return false
    }
    taken := runtime.RayRt.JumpTarget(code, JCond, 1) else {
        return false
    }
    refused := runtime.RayRt.JumpTarget(code, JCond, 0).IsNone() && runtime.RayRt.JumpTarget(code, 0, 1).IsNone()
    cut := code[0..Cast[int](JEnd)]
    ends := runtime.RayRt.JumpTarget(cut, JEnd, 0).IsNone() && rt.Rt.ReadCodeByte(cut, JEnd - 1) == code[Cast[int](JEnd) - 1] && rt.Rt.ReadCodeByte(cut, JEnd) == 0xFF
    return back == JHead && taken == JOut && refused && ends
}

// A frame loop for the jumps function: checks that its code is the layout above (the bytes the loop runs), the
// targets (TargetsRead), and that Jmp's generated slow path hands its frame-form fallback the slice it is given,
// which decodes the Wide Jmp at 0 and answers its target, the next pc the fallback-only loop continues at, with
// `cx.code` zeroed around the call: the frame form never reads it; then runs CodeProbe.
JumpProbe(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc: u32, thrown: mut u32): word.Value {
    laid := code[0] == lumen.PrefixWide && code[1] == ops.OpCode(ops.Op.Jmp) && code[Cast[int](JCond)] == ops.OpCode(ops.Op.JmpTrue) && code[Cast[int](JLoop)] == ops.OpCode(ops.Op.Loop)
    if !laid || !TargetsRead(code) {
        return rt.Fallback
    }
    stored := h.Cx().code
    h.CxMut().code = 0
    next := ray_gen.SlowJmp(h, vs, fp, 0, code)
    h.CxMut().code = stored
    if next != u64(JHead) {
        return rt.Fallback
    }
    return CodeProbe(h, vs, fp, consts, code, pc, thrown)
}

test "Run: a Lumen function made with L1-45's builder runs in one agent; cx.code at entry and return; RY5 at base" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    c.CxMut().realm = 0x5000

    // Moves and constants: LdConst r1, 2.5; Mov r2, r1; Return r2.
    var mv := Fn(&a, 2)
    k := mv.consts.AddFloat(2.5).Must()
    _ = mv.Emit(ops.Op.LdConst, [lumen.OpReg(1), lumen.OpConst(k)][..]).Must()
    _ = mv.Emit(ops.Op.Mov, [lumen.OpReg(2), lumen.OpReg(1)][..]).Must()
    _ = mv.Emit(ops.Op.Return, [lumen.OpReg(2)][..]).Must()
    moves := Publish(mut ct, &cap, &cta, &a, mut mv).Must()

    // Throw r1 after LdInt r1, 7.
    var th := Fn(&a, 1)
    _ = th.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(7)][..]).Must()
    _ = th.Emit(ops.Op.Throw, [lumen.OpReg(1)][..]).Must()
    thrower := Publish(mut ct, &cap, &cta, &a, mut th).Must()

    // A callee returning 42, and a caller whose Call at pc 0 receives it into r1, then returns r1; neither touches
    // CodeReg.
    var ce := Fn(&a, 3)
    _ = ce.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(42)][..]).Must()
    _ = ce.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    callee := Publish(mut ct, &cap, &cta, &a, mut ce).Must()
    var cr := Fn(&a, 3)
    slot := cr.AllocSlot(sem.SlotKind.Call).Must()
    _ = cr.Emit(ops.Op.Call, [lumen.OpReg(1), lumen.OpReg(2), lumen.OpReg(0), lumen.OpRegRun(3, 0), lumen.OpSlot(slot)][..]).Must()
    _ = cr.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    caller := Publish(mut ct, &cap, &cta, &a, mut cr).Must()

    // The jumps function (JHead's layout): a Wide forward Jmp, a forward JmpTrue and a backward Loop; it returns 2.
    var jf := Fn(&a, 3)
    head := jf.NewLabel().Must()
    out := jf.NewLabel().Must()
    loop_slot := jf.AllocSlot(sem.SlotKind.Loop).Must()
    _ = jf.EmitJump(head).Must()
    var no_ops: [0]lumen.Operand = []
    for _ in 0..150 {
        _ = jf.Emit(ops.Op.Nop, no_ops[..]).Must()
    }
    jf.BindLabel(head).Must()
    _ = jf.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(2)][..]).Must()
    _ = jf.Emit(ops.Op.LdTrue, [lumen.OpReg(2)][..]).Must()
    _ = jf.EmitCondJump(ops.Op.JmpTrue, 2, out).Must()
    _ = jf.EmitLoop(head, loop_slot).Must()
    jf.BindLabel(out).Must()
    _ = jf.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    jumps := Publish(mut ct, &cap, &cta, &a, mut jf).Must()

    // An unverified function: Run refuses it and still pops its frame.
    var uv := Fn(&a, 1)
    _ = uv.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(1)][..]).Must()
    _ = uv.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    uv_rec := uv.Build().Must()
    unverified := lumen.MakeFunction(mut ct, &cta, &a, &uv_rec).Must()

    var h := roots.Heap.Of(mut c)
    before := SaveOf(h.Cx())
    fp := Push(mut h, mut vs, &ct, moves, 0).Must()
    Assert(h.Cx().js_depth == before.depth + 1 && h.Cx().vm_sp > fp)
    Assert(Run(mut h, mut vs, &ct, fp, 0) == word.Box(2.5))
    // Same compares cx.code too: Run gave back the 0 it found.
    Assert(Same(h.Cx(), before))

    // Jmp's frame-form fallback decodes the slice the loop holds, never cx.code, and Run stores the frame's own code
    // address in cx.code at entry: JumpProbe checks both from inside the frame loop. Run gives back the cx.code it
    // found, here the one a Run nested in a slow path finds: the calling frame's code.
    caller_code := CodeAddr(&ct, moves).Must()
    h.CxMut().code = caller_code
    fpj := Push(mut h, mut vs, &ct, jumps, 0).Must()
    vs.WriteReg(fpj, CodeReg, CodeWord(CodeAddr(&ct, jumps).Must()))
    Assert(RunWith(JumpProbe, mut h, mut vs, &ct, fpj, fpj, 0) == word.BoxInt32(2))
    Assert(h.Cx().code == caller_code)
    h.CxMut().code = 0
    Assert(Same(h.Cx(), before))

    // Sentinel at base: EXC with the thrown value pending, and the push undone.
    fp2 := Push(mut h, mut vs, &ct, thrower, 0).Must()
    Assert(Run(mut h, mut vs, &ct, fp2, 0) == word.Exc)
    Assert(h.Cx().pending == word.BoxInt32(7))
    Assert(Same(h.Cx(), before))

    // Return into a caller: the callee's value reaches the caller's Call destination, and cx.code names
    // the callee's code at its entry and the caller's after the return (CodeProbe).
    base := Push(mut h, mut vs, &ct, caller, 0).Must()
    inner := Push(mut h, mut vs, &ct, callee, 0).Must()
    vs.WriteReg(base, CodeReg, CodeWord(CodeAddr(&ct, caller).Must()))
    vs.WriteReg(inner, CodeReg, CodeWord(CodeAddr(&ct, callee).Must()))
    Assert(RunWith(CodeProbe, mut h, mut vs, &ct, base, inner, 0) == word.BoxInt32(42))
    Assert(Same(h.Cx(), before))

    // Unwinding through Abort's pops: a thrower started above a caller, each pushed into another realm, ends Run with EXC
    // and its value pending, and every frame down to and including `base` popped, each restoring its realm.
    h.CxMut().pending = word.Undefined
    outer := Push(mut h, mut vs, &ct, caller, 0).Must()
    thrown := Push(mut h, mut vs, &ct, thrower, 0).Must()
    Assert(h.Cx().js_depth == before.depth + 2)
    Assert(RunWith(ray_gen.RunFrame, mut h, mut vs, &ct, outer, thrown, 0) == word.Exc)
    Assert(h.Cx().pending == word.BoxInt32(7))
    Assert(Same(h.Cx(), before))

    // An unverified function and an index with no record are internal errors, with the push undone.
    fp3 := Push(mut h, mut vs, &ct, unverified, 0).Must()
    Assert(Run(mut h, mut vs, &ct, fp3, 0) == word.Exc)
    Assert(runtime.PlaceholderKind(h.Cx().pending).Must() == runtime.ErrorKind.Internal)
    Assert(Same(h.Cx(), before))
    h.CxMut().pending = word.Undefined
    fp4 := Push(mut h, mut vs, &ct, moves, 0).Must()
    vs.WriteFrameCell(fp4, stack.CellCodeRecord, stack.EncodeLumenCodeCell(15, false))
    Assert(Run(mut h, mut vs, &ct, fp4, 0) == word.Exc)
    Assert(runtime.PlaceholderKind(h.Cx().pending).Must() == runtime.ErrorKind.Internal)
    Assert(Same(h.Cx(), before))

    vs.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}
