// Why: fallback-only Ray arms and coverage tables must match default Ray execution on basic fixtures.
// What: test comparing default Ray, RunFrameFallbackOnly, and cov coverage execution across constant/move, add, jump, and catch fixtures.
// How: verifies and publishes small Lumen functions and runs them through each loop.

import cov
import oct_exec.ray
import oct_exec.ray_gen
import oct_exec.runtime
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm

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

// The registers the fixture compares, r0 (`this`) to r4.
const Regs: int = 5

// A strict function of no parameters and four registers.
Fn(a: &Arena): lumen.CodeBuilder from a {
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb.SetFlags(lumen.FlagStrict)
    cb.SetRegisters(4, 4)
    return cb
}

// Makes `cb`'s function in `ct` and verifies and publishes its image with `ct`'s VerifyCap, as 's
// generator does.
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

// What one run of a function left: Run's result and the frame's registers, read after the pop (the cells stay).
struct Outcome {
    res: word.Value
    regs: [Regs]word.Value
}

// Pushes function `idx`'s frame with no arguments, as a default-form caller does, and runs it with `run`;
// none when `idx` has no entry or the push throws.
RunIn(run: ray.FrameLoop, h: mut roots.Heap, vs: mut stack.VmStack, ct: &trusted.CodeTable, idx: u32): ?Outcome {
    e := ct.GetFunction(idx) else {
        return none
    }
    fp := h.Cx().vm_sp
    f := runtime.CallFrame(
        fn_index: idx,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: 0,
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: 0,
    )
    if runtime.PushFrame(h, vs, &f) != word.Undefined {
        return none
    }
    runtime.Prologue(vs, fp, e.Arity(), e.Regs(), 0)
    res := ray.RunWith(run, h, vs, ct, fp, fp, 0)
    var regs: [Regs]word.Value = [word.Undefined; Regs]
    for r in 0..Regs {
        regs[r] = vs.ReadReg(fp, Cast[u32](r))
    }
    return some(Outcome(res: res, regs: regs))
}

// The thrown value of the self-catching function, and what its handler's GetPending (an `rt` stub until its row,
// which LV10 puts first in every handler) answers in the probes below: the handler's own offset, when the value is
// still pending for it.
const SelfThrown: i32 = 7

HandlerProbe(h: &roots.Heap, code: []u8, pc: u32): ?word.Value {
    if code[Cast[int](pc)] != ops.OpCode(ops.Op.GetPending) || h.Cx().pending != word.BoxInt32(SelfThrown) {
        return none
    }
    return some(word.BoxInt32(Cast[i32](pc)))
}

// The default arms behind HandlerProbe.
DefaultProbe(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc: u32, thrown: mut u32): word.Value {
    return HandlerProbe(&*h, code, pc) else { ray_gen.RunFrame(h, vs, fp, consts, code, pc, thrown) }
}

// The fallback-only arms behind HandlerProbe.
FallbackProbe(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc: u32, thrown: mut u32): word.Value {
    return HandlerProbe(&*h, code, pc) else { RunFrameFallbackOnly(h, vs, fp, consts, code, pc, thrown) }
}

// The coverage Ray table behind HandlerProbe.
CovProbe(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc: u32, thrown: mut u32): word.Value {
    return HandlerProbe(&*h, code, pc) else { cov.RunFrameCov(h, vs, fp, consts, code, pc, thrown) }
}

// Jmp L; `nops` Nops; LdInt r1, 1; Return r1; L: LdInt r1, 2; Return r1: a function returning 2 when its jump is
// taken to the right target.
JumpOver(a: &Arena, nops: int): lumen.LumenError!lumen.CodeBuilder from a {
    var cb := Fn(a)
    over := try cb.NewLabel()
    _ = try cb.EmitJump(over)
    var no_ops: [0]lumen.Operand = []
    for _ in 0..nops {
        _ = try cb.Emit(ops.Op.Nop, no_ops[..])
    }
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(1)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    try cb.BindLabel(over)
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(2)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    return cb
}

// The functions the dispatch tests run in every loop: moves, constants and Return; an int32 Add whose
// inline case answers; a narrow and a Wide forward Jmp; a throw its own function catches.
struct Fixtures {
    moves: u32
    add: u32
    jump: u32
    wide_jump: u32
    self_catch: u32
}

// The self-catching function's Throw offset: after LdInt r1, 7 (three bytes).
const SelfThrowPc: u32 = 3

// Makes and publishes the Fixtures in `ct`; the tests unwrap its error, a broken fixture.
MakeFixtures(ct: mut trusted.CodeTable, cap: &trusted.VerifyCap, cta: &trusted.ClusterTrustedAlloc, a: &Arena): PublishError!Fixtures {
    // Moves, constants and Return: LdConst r1, 1.25; LdInt r2, -7; Mov r3, r1; LdTrue r4; Mov r4, r3; Return r4.
    var mv := Fn(a)
    k := try mv.consts.AddFloat(1.25)
    _ = try mv.Emit(ops.Op.LdConst, [lumen.OpReg(1), lumen.OpConst(k)][..])
    _ = try mv.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(-7)][..])
    _ = try mv.Emit(ops.Op.Mov, [lumen.OpReg(3), lumen.OpReg(1)][..])
    _ = try mv.Emit(ops.Op.LdTrue, [lumen.OpReg(4)][..])
    _ = try mv.Emit(ops.Op.Mov, [lumen.OpReg(4), lumen.OpReg(3)][..])
    _ = try mv.Emit(ops.Op.Return, [lumen.OpReg(4)][..])
    moves := try Publish(ct, cap, cta, a, mut mv)

    // An int32 Add whose inline case answers 42 while its fallback uses the stub.
    var ad := Fn(a)
    slot := try ad.AllocSlot(sem.SlotKind.Arith)
    _ = try ad.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(19)][..])
    _ = try ad.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(23)][..])
    _ = try ad.Emit(ops.Op.Add, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(slot)][..])
    _ = try ad.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    add := try Publish(ct, cap, cta, a, mut ad)

    // A forward Jmp over a Return: Jmp L; LdInt r1, 1; Return r1; L: LdInt r1, 2; Return r1. The fallback-only arm
    // has no case, so its frame-form fallback, GenericJmp, decodes the jump from the code slice the loop hands it
    // and answers the target, where the loop continues.
    var jm := try JumpOver(a, 0)
    jump := try Publish(ct, cap, cta, a, mut jm)
    // The same over 150 Nops, which needs a Wide offset: the wide arm, its own call and next pc. A wrong next pc
    // lands in the Nops, whose fallback is still an internal error.
    var wj := try JumpOver(a, 150)
    wide_jump := try Publish(ct, cap, cta, a, mut wj)

    // A throw its own function catches (innermost frame): [try:] LdInt r1, 7; Throw r1; [end:] handler:
    // GetPending r2, r3; Return r3. The default arms throw in Throw's case, the fallback-only arms in GenericThrow;
    // every loop hands Run the Throw's offset, so the handler runs (the probes answer its offset) with 7 pending.
    var tc := Fn(a)
    t_start := try tc.NewLabel()
    t_end := try tc.NewLabel()
    t_handler := try tc.NewLabel()
    try tc.BindLabel(t_start)
    _ = try tc.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(SelfThrown)][..])
    _ = try tc.Emit(ops.Op.Throw, [lumen.OpReg(1)][..])
    try tc.BindLabel(t_end)
    try tc.BindLabel(t_handler)
    _ = try tc.Emit(ops.Op.GetPending, [lumen.OpReg(2), lumen.OpReg(3)][..])
    _ = try tc.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    try tc.AddHandler(t_start, t_end, t_handler, lumen.HandlerKind.Catch)
    self_catch := try Publish(ct, cap, cta, a, mut tc)
    return Fixtures(moves: moves, add: add, jump: jump, wide_jump: wide_jump, self_catch: self_catch)
}

test "X9 fixture: a Lumen function runs in the default arms and in the fallback-only arms, which run no case" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 33, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(8, 8).Must()
    var ct := table

    fx := MakeFixtures(mut ct, &cap, &cta, &a).Must()
    moves := fx.moves
    add := fx.add
    jump := fx.jump
    wide_jump := fx.wide_jump
    self_catch := fx.self_catch
    handler_pc := Cast[i32](lumen.ReadImage(&a, ct.States().Verified(self_catch).Must().Bytes()).Must().handlers.Items()[0].handler_pc)
    Assert(ct.States().Verified(wide_jump).Must().Bytes()[lumen.ImageCodeOffset] == lumen.PrefixWide)
    Assert(ct.States().Verified(jump).Must().Bytes()[lumen.ImageCodeOffset] == ops.OpCode(ops.Op.Jmp))

    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    var h := roots.Heap.Of(mut c)

    // X9 for moves, constants and Return: the same result and the same registers in both loops.
    dm := RunIn(ray_gen.RunFrame, mut h, mut vs, &ct, moves).Must()
    fm := RunIn(RunFrameFallbackOnly, mut h, mut vs, &ct, moves).Must()
    Assert(dm.res == word.Box(1.25) && fm.res == dm.res)
    for r in 0..Regs {
        Assert(fm.regs[r] == dm.regs[r])
    }
    Assert(dm.regs[2] == word.BoxInt32(-7) && dm.regs[4] == word.Box(1.25))

    // X9 for a jump: both loops take it, the fallback-only one through its fallback's next pc (rt-convention).
    dj := RunIn(ray_gen.RunFrame, mut h, mut vs, &ct, jump).Must()
    fj := RunIn(RunFrameFallbackOnly, mut h, mut vs, &ct, jump).Must()
    Assert(dj.res == word.BoxInt32(2) && fj.res == dj.res)
    dw := RunIn(ray_gen.RunFrame, mut h, mut vs, &ct, wide_jump).Must()
    fw := RunIn(RunFrameFallbackOnly, mut h, mut vs, &ct, wide_jump).Must()
    Assert(dw.res == word.BoxInt32(2) && fw.res == dw.res)

    // The fallback-only arms run the op's fallback alone: Add's case answers in the default arms, and its fallback,
    // GenericAdd stub fails as an internal error.
    da := RunIn(ray_gen.RunFrame, mut h, mut vs, &ct, add).Must()
    Assert(da.res == word.BoxInt32(42))
    h.CxMut().pending = word.Undefined
    fa := RunIn(RunFrameFallbackOnly, mut h, mut vs, &ct, add).Must()
    Assert(fa.res == word.Exc && runtime.PlaceholderKind(h.Cx().pending).Must() == runtime.ErrorKind.Internal)
    Assert(h.Cx().vm_sp == 0 && h.Cx().js_depth == 0)

    // X9 for the innermost frame's catch: both loops resume the function's own handler.
    // The coverage Ray table (oct_checking.cov) runs every function as the default arms do: only its marks
    // differ, so the same result and registers.
    for f in [moves, jump, wide_jump, add] {
        d := RunIn(ray_gen.RunFrame, mut h, mut vs, &ct, f).Must()
        v := RunIn(cov.RunFrameCov, mut h, mut vs, &ct, f).Must()
        Assert(v.res == d.res)
        for r in 0..Regs {
            Assert(v.regs[r] == d.regs[r])
        }
    }

    for run in [DefaultProbe, FallbackProbe, CovProbe] {
        h.CxMut().pending = word.Undefined
        o := RunIn(run, mut h, mut vs, &ct, self_catch).Must()
        Assert(o.res == word.BoxInt32(handler_pc) && h.Cx().pending == word.BoxInt32(SelfThrown))
        Assert(h.Cx().vm_sp == 0 && h.Cx().js_depth == 0)
    }

    vs.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    _ = cta.Release()
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}
