// Why: Verifies `cx.lumen_pc` tracking across nested JS calls, native getter calls, stack walks, throws, and base exits.
// What: One `test` block exercising `A -> getter G -> V` throwing, resumptions, builtin stack walks, and `Run` entry/exit PC restoration.
// How: Uses a simulated environment loop (`Env3`) that never writes `cx.lumen_pc` directly, proving all walked PCs come from Ray arms, `Step`, and `PushFrame`.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import ray_gen
import rt
import runtime

// Frame-PC tracking scenarios over the generated frame loop, Step and PushFrame:
// the test plays the environment. Step leaves every op it cannot perform to its caller, as drive.mk's RunIn does;
// here the caller is Env3, which performs a Call by pushing the callee with the call's offset (CallAt's EnterRay) and
// a GetKeyed by what the function's Act says: a getter's native call (a push from Mk with return state 0 and a nested
// run, as CallRay's), a walk and a throw (`new Error()`), a builtin that walks, or nothing. Env3 never stores
// `cx.lumen_pc`: every pc a walk reports comes from the generated arms, Step and PushFrame.

// What Env3 does at a GetKeyed in a function: nothing (`undefined`, a stale store), call function `f` from Mk at
// bytecode offset `at` (a getter, or a generator's resumption), walk and throw, or call a builtin that walks.
enum Act {
    Undef
    Native(f: u32, at: u32)
    WalkThrow
    Builtin(f: u32)
}

// The test's environment: each function's Act, by function index, and the walks it recorded, in order.
struct Env3 {
    acts: [16]Act
    walks: [6][4]runtime.FramePc
    counts: [6]int
    n: int
}

// Records a walk of the current stack (at most 4 frames).
Env3.Walk(mut self, h: &roots.Heap, vs: &stack.VmStack) {
    if self.n >= 6 {
        return
    }
    i := self.n
    self.counts[i] = runtime.WalkFrames(h.Cx(), vs, runtime.NoSkip, mut self.walks[i][..])
    self.n = i + 1
}

// True iff walk `i` is exactly `want`.
Env3.WalkWas(&self, i: int, want: []runtime.FramePc): bool {
    if i >= self.n || self.counts[i] != want.Len() {
        return false
    }
    for k in 0..want.Len() {
        if self.walks[i][k].fn_index != want[k].fn_index || self.walks[i][k].pc != want[k].pc {
            return false
        }
    }
    return true
}

// Runs the frame pushed at `base` from `pc` through Step, performing each op Step leaves (as RunIn does).
Drive(t: mut Env3, h: mut roots.Heap, vs: mut stack.VmStack, ct: &trusted.CodeTable, base: u64, pc: u32): word.Value {
    var exit := runtime.EnvExit(fp: base, pc: pc)
    var fp := base
    var at := pc
    var raise := word.Undefined
    for {
        res := Step(ray_gen.RunFrame, h, vs, ct, &trusted.NoInterruptHooks, base, fp, at, raise, mut exit)
        if res != rt.Fallback {
            return res
        }
        fp = exit.fp
        at = exit.pc
        raise = word.Undefined
        img := runtime.FrameImage(ct, &*vs, fp) else {
            return word.Exc
        }
        ins := lumen.DecodeInstruction(runtime.CodeOf(img.Bytes()), at) else {
            return word.Exc
        }
        if ins.op == ops.Op.Call {
            // A Ray-to-Ray call (CallAt's EnterRay): the callee's index is a boxed int32 in operand 1's register.
            callee := Cast[u32](word.UnboxInt32(vs.ReadReg(fp, Trunc[u32](ins.operands[1].val))))
            // INVARIANT TEST-tests_frame_pc: the fixture's VM stack holds every frame these tests push, so the push succeeds.
            fp = Push(h, vs, ct, callee, u64(at)).Must()
            at = 0
            continue
        }
        dest := Trunc[u32](ins.operands[0].val)
        v := Perform(t, h, vs, ct, fp)
        if word.IsSentinel(v) {
            raise = v
            continue
        }
        vs.WriteReg(fp, dest, v)
        at = at +% ins.len
    }
}

// Performs the GetKeyed of the frame at `fp` by its function's Act: its value, or EXC.
Perform(t: mut Env3, h: mut roots.Heap, vs: mut stack.VmStack, ct: &trusted.CodeTable, fp: u64): word.Value {
    fi := stack.DecodeFrameFnIndex(vs.ReadFrameCell(fp, stack.CellCodeRecord))
    match t.acts[Cast[int](fi)] {
        Act.Native(f, at) {
            // INVARIANT TEST-tests_frame_pc: the fixture's VM stack holds every frame these tests push, so the push succeeds.
            base := Push(h, vs, ct, f, 0).Must()
            res := Drive(t, h, vs, ct, base, at)
            if word.IsSentinel(res) {
                // After the callee's abort: the walk sees this frame again, at its GetKeyed.
                t.Walk(&*h, &*vs)
            }
            return res
        }
        Act.WalkThrow {
            t.Walk(&*h, &*vs)
            h.CxMut().pending = word.BoxInt32(7)
            return word.Exc
        }
        Act.Builtin(f) {
            // INVARIANT TEST-tests_frame_pc: the fixture's VM stack holds every frame these tests push, so the push succeeds.
            base := PushNative(h, vs, f).Must()
            t.Walk(&*h, &*vs)
            _ = runtime.PopFrame(h.CxMut(), &*vs, base)
            return word.Undefined
        }
        _ {
            return word.Undefined
        }
    }
}

// Pushes builtin `f`'s frame from Mk, args-only for its whole life as a native-kind frame is; its base.
PushNative(h: mut roots.Heap, vs: mut stack.VmStack, f: u32): ?u64 {
    fp := h.Cx().vm_sp
    frame := runtime.CallFrame(
        fn_index: f,
        arity: 0,
        regs: 0,
        argc: 0,
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: h.Cx().realm,
    )
    if runtime.PushFrame(h, vs, &frame) != word.Undefined {
        return none
    }
    return some(fp)
}

// The layout of a test function: `LdInt r2, callee` and `Call r1, r2, r0, (3, 0)` when it calls one first (the stale
// store), Nops to `at`, `GetKeyed r1, r2, r2` there, `Return r1`.
struct Laid {
    idx: u32
    at: u32
}

// Builds and publishes a function of 4 registers that calls `callee` first when `calls`, then runs GetKeyed at the
// offset `pad` bytes after the call (or after offset 0); `at` is that GetKeyed's offset.
Lay(ct: mut trusted.CodeTable, cap: &trusted.VerifyCap, cta: &trusted.ClusterTrustedAlloc, a: &Arena, calls: bool, callee: u32, pad: u32): ?Laid {
    var cb := Fn(a, 4)
    var at: u32 = 0
    if calls {
        // INVARIANT TEST-tests_frame_pc: the builder takes these fixed operands, so the emit and its slot succeed.
        call_slot := cb.AllocSlot(sem.SlotKind.Call).Must()
        // INVARIANT TEST-tests_frame_pc: the builder takes these fixed operands, so the emit and its slot succeed.
        _ = cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(Cast[i32](callee))][..]).Must()
        // INVARIANT TEST-tests_frame_pc: the builder takes these fixed operands, so the emit and its slot succeed.
        _ = cb.Emit(ops.Op.Call, [lumen.OpReg(1), lumen.OpReg(2), lumen.OpReg(0), lumen.OpRegRun(3, 0), lumen.OpSlot(call_slot)][..]).Must()
        at = lumen.InstructionSize(ops.Op.LdInt, lumen.OperandWidth.Narrow) + lumen.InstructionSize(ops.Op.Call, lumen.OperandWidth.Narrow)
    }
    var no_ops: [0]lumen.Operand = []
    for _ in 0..pad {
        // INVARIANT TEST-tests_frame_pc: the builder takes these fixed operands, so the emit and its slot succeed.
        _ = cb.Emit(ops.Op.Nop, no_ops[..]).Must()
    }
    at += pad
    // INVARIANT TEST-tests_frame_pc: the builder takes these fixed operands, so the emit and its slot succeed.
    slot := cb.AllocSlot(sem.SlotKind.KeyedProp).Must()
    // INVARIANT TEST-tests_frame_pc: the builder takes these fixed operands, so the emit and its slot succeed.
    _ = cb.Emit(ops.Op.GetKeyed, [lumen.OpReg(1), lumen.OpReg(2), lumen.OpReg(2), lumen.OpSlot(slot)][..]).Must()
    // INVARIANT TEST-tests_frame_pc: the builder takes these fixed operands, so the emit and its slot succeed.
    _ = cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    idx := Publish(ct, cap, cta, a, mut cb) else {
        return none
    }
    return some(Laid(idx: idx, at: at))
}

// One walked frame.
At(f: u32, pc: u32): runtime.FramePc {
    return runtime.FramePc(fn_index: f, pc: pc)
}

// A frame loop that answers, as the frame's value, the `cx.lumen_pc` it was entered with: Run's entry store.
EntryPc(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc: u32, thrown: mut u32): word.Value {
    _ = vs
    _ = fp
    _ = consts
    _ = code
    _ = pc
    _ = thrown
    return word.BoxInt32(Cast[i32](h.Cx().lumen_pc))
}

test "RQ1: the chain A -> getter G -> V throwing, a resumption, a builtin walking, Run's entry store and base-exit restore" (sys: &System) {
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

    // H stores a stale pc, 40, at its own GetKeyed; A, G and V each call H first, so `cx.lumen_pc` is H's 40 when
    // each reaches its own GetKeyed (VERIFY's stale stores in between).
    hh := Lay(mut ct, &cap, &cta, &a, false, 0, 40).Must()
    v := Lay(mut ct, &cap, &cta, &a, true, hh.idx, 3).Must()
    g := Lay(mut ct, &cap, &cta, &a, true, hh.idx, 5).Must()
    fa := Lay(mut ct, &cap, &cta, &a, true, hh.idx, 10).Must()
    // A resumption: Gen resumes at its GetKeyed, 12 bytes in, from R's GetKeyed at 30.
    resumed := Lay(mut ct, &cap, &cta, &a, false, 0, 12).Must()
    r := Lay(mut ct, &cap, &cta, &a, false, 0, 30).Must()
    // A builtin called from B's GetKeyed at 9.
    nat := ct.AllocNativeFunction().Must()
    b := Lay(mut ct, &cap, &cta, &a, false, 0, 9).Must()
    Assert(hh.at == 40 && resumed.at == 12 && r.at == 30 && b.at == 9)

    var t := Env3(acts: [Act.Undef; 16], walks: [[runtime.FramePc(fn_index: 0, pc: 0); 4]; 6], counts: [0; 6], n: 0)
    t.acts[Cast[int](fa.idx)] = Act.Native(f: g.idx, at: 0)
    t.acts[Cast[int](g.idx)] = Act.Native(f: v.idx, at: 0)
    t.acts[Cast[int](v.idx)] = Act.WalkThrow
    t.acts[Cast[int](r.idx)] = Act.Native(f: resumed.idx, at: resumed.at)
    t.acts[Cast[int](resumed.idx)] = Act.WalkThrow
    t.acts[Cast[int](b.idx)] = Act.Builtin(f: nat)

    var h := roots.Heap.Of(mut c)
    // The task chain: [V, G, A] at V's throw, [G, A] after V's abort, [A] after G's.
    base := Push(mut h, mut vs, &ct, fa.idx, 0).Must()
    Assert(Drive(mut t, mut h, mut vs, &ct, base, 0) == word.Exc)
    Assert(t.WalkWas(0, [At(v.idx, v.at), At(g.idx, g.at), At(fa.idx, fa.at)][..]))
    Assert(t.WalkWas(1, [At(g.idx, g.at), At(fa.idx, fa.at)][..]))
    Assert(t.WalkWas(2, [At(fa.idx, fa.at)][..]))
    Assert(v.at != hh.at && g.at != hh.at && fa.at != hh.at)

    // A resumption: Run entered at Gen's pc 12 from Mk below R at 30; the walk gives [Gen@12, R@30].
    base2 := Push(mut h, mut vs, &ct, r.idx, 0).Must()
    Assert(Drive(mut t, mut h, mut vs, &ct, base2, 0) == word.Exc)
    Assert(t.WalkWas(3, [At(resumed.idx, 12), At(r.idx, 30)][..]))
    Assert(t.WalkWas(4, [At(r.idx, 30)][..]))

    // A builtin walking while Ray's B called it: the builtin with no pc, then B at its call's pc.
    t.n = 0
    h.CxMut().lumen_pc = 999
    base3 := Push(mut h, mut vs, &ct, b.idx, 0).Must()
    Assert(Drive(mut t, mut h, mut vs, &ct, base3, 0) == word.Undefined)
    Assert(t.WalkWas(0, [At(nat, runtime.NoPc), At(b.idx, 9)][..]))
    // Run's base exit gave back the lumen_pc B's push found (the frame below B's pc).
    Assert(h.Cx().lumen_pc == 999)

    // Run's entry stores its start pc whatever it finds, and its exit restores the caller's.
    h.CxMut().lumen_pc = 555
    base4 := Push(mut h, mut vs, &ct, b.idx, 0).Must()
    Assert(RunWith(EntryPc, mut h, mut vs, &ct, base4, base4, 7) == word.BoxInt32(7))
    Assert(h.Cx().lumen_pc == 555)

    vs.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}
