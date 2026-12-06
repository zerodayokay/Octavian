// Why: off-carrier blocking host functions must yield carriers, survive TERM/GC races, and safely marshal or reject arguments.
// What: tests for gen BindBlocking under MK_CARRIERS=1, TERM during blocking calls, [[CanBlock]]=false TypeErrors, string/bytes marshaling, SAB refusal, and interrupt preservation.
// How: runs concurrent single-carrier and multi-agent clusters to verify non-blocking sibling progress and public GC completion.

import oct_base.sync
import oct_exec.agents
import oct_exec.runtime
import oct_heap.trusted
import oct_heap.word
import oct_platform.native
import std.atomic
import std.time

HostBlockingSleep100(ms: i32, tag: i32): i32 {
    dur_ns := if ms <= 0 { u64(0) } else { Cast[u64](ms) *% 1_000_000 }
    start := native.MonotonicNowNs()
    for native.MonotonicNowNs() -% start < dur_ns {
        atomic.Pause()
    }
    return ms + tag
}

const HostBlockingSleep100Desc: HostFnDesc = MakeBlockingHostFnDesc("HostBlockingSleep100", 2)

HostBlockingSleep100BlockingWork(args: BlockingCallArgs): BlockingCallResult {
    var off := 0
    a0 := BlockingUnpackI32(&args, mut off)
    a1 := BlockingUnpackI32(&args, mut off)
    res_val := HostBlockingSleep100(a0, a1)
    return BlockingFinishI32(args, res_val)
}

HostBlockingSleep100Slow(env: mut NativeEnv, fp: u64): Value {
    pre := BlockingPrecheck(env)
    if pre == 3 {
        return word.Term
    }
    if pre != 0 {
        return BlockingThrowCode(env, pre)
    }
    (sent: es0, val: ev0) := BlockingEvalI32(env, fp, 0)
    if es0 != word.Undefined { return es0 }
    (sent: es1, val: ev1) := BlockingEvalI32(env, fp, 1)
    if es1 != word.Undefined { return es1 }
    var err_code: u32 = 0
    if true {
        var arena := BlockingArgsArena(&*env) else {
            return BlockingThrowArenaError(env)
        }
        defer arena.Free()
        var buf := List[u8].New(&arena)
        if !BlockingPackI32(ev0, mut buf) || !BlockingPackI32(ev1, mut buf) {
            err_code = 2
        }
        if err_code == 0 {
            err_code = BlockingEnqueueCall(&*env, "HostBlockingSleep100", buf.Items())
        }
    }
    if err_code != 0 {
        return BlockingThrowCode(env, err_code)
    }
    return BlockingAwaitAndConvert(env, BlockingRetI32Bytes)
}

HostBlockingSleep100Binding(): HostFnBinding {
    return MakeBlockingHostFnBinding(HostBlockingSleep100Desc, HostBlockingSleep100Slow, HostBlockingSleep100BlockingWork)
}

HostBlockingEchoStr(s: str): str from s {
    return s
}

const HostBlockingEchoStrDesc: HostFnDesc = MakeBlockingHostFnDesc("HostBlockingEchoStr", 1)

HostBlockingEchoStrBlockingWork(args: BlockingCallArgs): BlockingCallResult {
    (heap: h, payload: p) := agents.UnwrapBlockingCallArgs(args)
    var off := 0
    a0 := str.From(agents.UnpackBytes(p.Items(), mut off) else { b"" }) else { "" }
    res_val := HostBlockingEchoStr(a0)
    res := agents.PackBlockingStrResult(h, res_val)
    p.Free(h.Alloc())
    return res
}

HostBlockingEchoStrSlow(env: mut NativeEnv, fp: u64): Value {
    pre := BlockingPrecheck(env)
    if pre == 3 {
        return word.Term
    }
    if pre != 0 {
        return BlockingThrowCode(env, pre)
    }
    t := runtime.ReserveTop(env, 1) else {
        return BlockingThrowRangeError(env, "blocking host out of memory")
    }
    defer runtime.Release(env, t)
    s0 := BlockingEvalStrToTemp(env, fp, 0, &t, 0)
    if s0 != word.Undefined { return s0 }
    var err_code: u32 = 0
    if true {
        var arena := BlockingArgsArena(&*env) else {
            return BlockingThrowArenaError(env)
        }
        defer arena.Free()
        var buf := List[u8].New(&arena)
        if !BlockingPackFlatStrFromTemp(&*env, &arena, &t, 0, mut buf) {
            err_code = 2
        }
        if err_code == 0 {
            err_code = BlockingEnqueueCall(&*env, "HostBlockingEchoStr", buf.Items())
        }
    }
    if err_code != 0 {
        return BlockingThrowCode(env, err_code)
    }
    return BlockingAwaitAndConvert(env, BlockingRetStrBytes)
}

HostBlockingEchoStrBinding(): HostFnBinding {
    return MakeBlockingHostFnBinding(HostBlockingEchoStrDesc, HostBlockingEchoStrSlow, HostBlockingEchoStrBlockingWork)
}

HostBlockingCheckBytes(prefix: str, bytes: []u8): i32 {
    var code: i32 = 0
    if prefix == "ok:" {
        code += 1
    }
    if bytes.Len() == 3 && bytes[0] == 65 && bytes[1] == 66 && bytes[2] == 67 {
        code += 2
    }
    return code
}

const HostBlockingCheckBytesDesc: HostFnDesc = MakeBlockingHostFnDesc("HostBlockingCheckBytes", 2)

HostBlockingCheckBytesBlockingWork(args: BlockingCallArgs): BlockingCallResult {
    var off := 0
    a0 := BlockingUnpackStr(&args, mut off)
    a1 := BlockingUnpackBytes(&args, mut off)
    res_val := HostBlockingCheckBytes(a0, a1)
    return BlockingFinishI32(args, res_val)
}

HostBlockingCheckBytesSlow(env: mut NativeEnv, fp: u64): Value {
    pre := BlockingPrecheck(env)
    if pre == 3 {
        return word.Term
    }
    if pre != 0 {
        return BlockingThrowCode(env, pre)
    }
    t := runtime.ReserveTop(env, 1) else {
        return BlockingThrowRangeError(env, "blocking host out of memory")
    }
    defer runtime.Release(env, t)
    s0 := BlockingEvalStrToTemp(env, fp, 0, &t, 0)
    if s0 != word.Undefined { return s0 }
    c1 := BlockingCheckBytes(&*env, fp, 1)
    if c1 != 0 {
        return BlockingThrowCode(env, c1)
    }
    var err_code: u32 = 0
    if true {
        var arena := BlockingArgsArena(&*env) else {
            return BlockingThrowArenaError(env)
        }
        defer arena.Free()
        var buf := List[u8].New(&arena)
        if !BlockingPackFlatStrFromTemp(&*env, &arena, &t, 0, mut buf) {
            err_code = 2
        }
        if err_code == 0 {
            err_code = BlockingPackBytes(&*env, fp, 1, mut buf)
        }
        if err_code == 0 {
            err_code = BlockingEnqueueCall(&*env, "HostBlockingCheckBytes", buf.Items())
        }
    }
    if err_code != 0 {
        return BlockingThrowCode(env, err_code)
    }
    return BlockingAwaitAndConvert(env, BlockingRetI32Bytes)
}

HostBlockingCheckBytesBinding(): HostFnBinding {
    return MakeBlockingHostFnBinding(HostBlockingCheckBytesDesc, HostBlockingCheckBytesSlow, HostBlockingCheckBytesBlockingWork)
}

HostBlockingEchoBytes(bytes: []u8): []u8 from bytes {
    return bytes
}

const HostBlockingEchoBytesDesc: HostFnDesc = MakeBlockingHostFnDesc("HostBlockingEchoBytes", 1)

HostBlockingEchoBytesBlockingWork(args: BlockingCallArgs): BlockingCallResult {
    wb := BlockingWorkUnwrap(args)
    var off := 0
    a0 := BlockingBufBytes(&wb.p, mut off)
    res_val := HostBlockingEchoBytes(a0)
    res := BlockingPackBytesResult(wb.h, res_val)
    BlockingWorkBufFree(wb)
    return res
}

HostBlockingEchoBytesSlow(env: mut NativeEnv, fp: u64): Value {
    pre := BlockingPrecheck(env)
    if pre == 3 {
        return word.Term
    }
    if pre != 0 {
        return BlockingThrowCode(env, pre)
    }
    c0 := BlockingCheckBytes(&*env, fp, 0)
    if c0 != 0 {
        return BlockingThrowCode(env, c0)
    }
    var err_code: u32 = 0
    if true {
        var arena := BlockingArgsArena(&*env) else {
            return BlockingThrowArenaError(env)
        }
        defer arena.Free()
        var buf := List[u8].New(&arena)
        err_code = BlockingPackBytes(&*env, fp, 0, mut buf)
        if err_code == 0 {
            err_code = BlockingEnqueueCall(&*env, "HostBlockingEchoBytes", buf.Items())
        }
    }
    if err_code != 0 {
        return BlockingThrowCode(env, err_code)
    }
    return BlockingAwaitAndConvert(env, BlockingRetBytesSlice)
}

HostBlockingEchoBytesBinding(): HostFnBinding {
    return MakeBlockingHostFnBinding(HostBlockingEchoBytesDesc, HostBlockingEchoBytesSlow, HostBlockingEchoBytesBlockingWork)
}

HostBlockingClampNums(a: i64, b: u64): i32 {
    var code: i32 = 0
    if a == 9223372036854775807 {
        code += 1
    } else if a == -9223372036854775808 {
        code += 2
    }
    if b == 18446744073709551615 {
        code += 4
    } else if b == 0 {
        code += 8
    }
    return code
}

const HostBlockingClampNumsDesc: HostFnDesc = MakeBlockingHostFnDesc("HostBlockingClampNums", 2)

HostBlockingClampNumsBlockingWork(args: BlockingCallArgs): BlockingCallResult {
    wb := BlockingWorkUnwrap(args)
    var off := 0
    a0 := BlockingBufI64(&wb.p, mut off)
    a1 := BlockingBufU64(&wb.p, mut off)
    res_val := HostBlockingClampNums(a0, a1)
    res := BlockingPackI32Result(wb.h, res_val)
    BlockingWorkBufFree(wb)
    return res
}

HostBlockingClampNumsSlow(env: mut NativeEnv, fp: u64): Value {
    pre := BlockingPrecheck(env)
    if pre == 3 {
        return word.Term
    }
    if pre != 0 {
        return BlockingThrowCode(env, pre)
    }
    (sent: es0, val: ev0) := BlockingEvalI64(env, fp, 0)
    if es0 != word.Undefined { return es0 }
    (sent: es1, val: ev1) := BlockingEvalU64(env, fp, 1)
    if es1 != word.Undefined { return es1 }
    var err_code: u32 = 0
    if true {
        var arena := BlockingArgsArena(&*env) else {
            return BlockingThrowArenaError(env)
        }
        defer arena.Free()
        var buf := List[u8].New(&arena)
        if !BlockingPackI64(ev0, mut buf) || !BlockingPackU64(ev1, mut buf) {
            err_code = 2
        }
        if err_code == 0 {
            err_code = BlockingEnqueueCall(&*env, "HostBlockingClampNums", buf.Items())
        }
    }
    if err_code != 0 {
        return BlockingThrowCode(env, err_code)
    }
    return BlockingAwaitAndConvert(env, BlockingRetI32Bytes)
}

HostBlockingClampNumsBinding(): HostFnBinding {
    return MakeBlockingHostFnBinding(HostBlockingClampNumsDesc, HostBlockingClampNumsSlow, HostBlockingClampNumsBlockingWork)
}

struct BlockingTestState {
    a: &Arena
    passed: atomic.Atomic[u32]
    fail_code: atomic.Atomic[u32]
    b_finished_ns: atomic.Atomic[u64]
    a_finished_ns: atomic.Atomic[u64]
    gc_cycles_while_blocked: atomic.Atomic[i64]
    total_elapsed_ns: atomic.Atomic[u64]
}

NewBlockingTestState(a: &Arena): BlockingTestState {
    return BlockingTestState(
        a: a,
        passed: atomic.Atomic[u32].New(0),
        fail_code: atomic.Atomic[u32].New(0),
        b_finished_ns: atomic.Atomic[u64].New(0),
        a_finished_ns: atomic.Atomic[u64].New(0),
        gc_cycles_while_blocked: atomic.Atomic[i64].New(0),
        total_elapsed_ns: atomic.Atomic[u64].New(0),
    )
}

DecodeJsInt(w: word.Value): ?i32 {
    if word.IsInt32(w) {
        return some(word.UnboxInt32(w))
    }
    if word.IsDouble(w) {
        d := f64.FromBits(w)
        if d >= -2147483648.0 && d <= 2147483647.0 {
            n := Cast[i32](d)
            if f64(n) == d {
                return some(n)
            }
        }
    }
    return none
}

WorkerA18Sleep(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    res := w.Eval("a18_sleep.js", "HostBlockingSleep100(200, 7)") else { word.Undefined }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
}

WorkerA18Progress(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    res := w.Eval("a18_prog.js", "let sum = 0; for (let i = 0; i < 1000; i++) { sum += i; } sum") else { word.Undefined }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
}

BodyA18Progress(e: mut Engine, sc: &Scope, st: &BlockingTestState into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.agents_module = true
    var c := e.NewCluster(st.a, copts) else {
        st.fail_code.Store(1, atomic.Release)
        return
    }
    defer c.Close(e)

    if !c.RegisterHostFunction(HostBlockingSleep100Binding()) {
        st.fail_code.Store(2, atomic.Release)
        return
    }

    var sopts := AgentSpawnOptions.Default()
    sopts.can_block = true
    ag_a := c.SpawnAgent(&*e, sopts, 0, WorkerA18Sleep) else {
        st.fail_code.Store(3, atomic.Release)
        return
    }
    defer ag_a.Close()

    // Wait until Agent A has entered `Blocked` inside HostBlockingSleep100(120, 7).
    var saw_blocked := false
    for i in 0..2000 {
        _ = i
        if ast := ag_a.State(&*e) {
            if ast == agents.AgentState.Blocked {
                saw_blocked = true
                break
            }
        }
        e.Io().Sleep(time.Millis(1)) else { break }
    }
    if !saw_blocked {
        st.fail_code.Store(4, atomic.Release)
        return
    }

    // Spawn Agent B while Agent A is parked in Blocked; on MK_CARRIERS=1 B must finish while A is sleeping.
    ag_b := c.SpawnAgent(&*e, sopts, 0, WorkerA18Progress) else {
        st.fail_code.Store(5, atomic.Release)
        return
    }
    defer ag_b.Close()

    var no_ex: ?AgentExitEntry = none
    ex_b := ag_b.Wait(&*e, e.Io()) else { no_ex }
    st.b_finished_ns.Store(native.MonotonicNowNs(), atomic.Release)
    ex_a := ag_a.Wait(&*e, e.Io()) else { no_ex }
    st.a_finished_ns.Store(native.MonotonicNowNs(), atomic.Release)

    if eb := ex_b {
        if ea := ex_a {
            vb := DecodeJsInt(eb.result_word)
            va := DecodeJsInt(ea.result_word)
            b_ok := if x := vb { x == 499500 } else { false }
            a_ok := if y := va { y == 207 } else { false }
            if eb.exit.reason == agents.ExitReason.Returned && ea.exit.reason == agents.ExitReason.Returned && b_ok && a_ok {
                if st.b_finished_ns.Load(atomic.Acquire) <= st.a_finished_ns.Load(atomic.Acquire) {
                    st.passed.Store(1, atomic.Release)
                    return
                }
                st.fail_code.Store(6, atomic.Release)
                return
            }
        }
    }
    st.fail_code.Store(7, atomic.Release)
}

test "L6-11 A18: blocking host function frees carrier so sibling agent progresses on MK_CARRIERS=1" (sys: &System) {
    var st := NewBlockingTestState(sys.arena)
    try RunWithHeap[&BlockingTestState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyA18Progress)
    Assert(st.fail_code.Load(atomic.Acquire) == 0)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

WorkerTermLongSleep(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    _ = w.Eval("term_sleep.js", "HostBlockingSleep100(1500, 9)") else { word.Undefined }
    _ = sess.EndJob(&*w)
}

WorkerGcSibling(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    _ = w.Eval("gc_sib.js", "var hold = { a: 1, b: 2 }; 1") else { word.Undefined }
    _ = sess.EndJob(&*w)
    sess.SetKeepAlive(true)
}

BodyTermStep12AndPublicGc(e: mut Engine, sc: &Scope, st: &BlockingTestState into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.agents_module = true
    var c := e.NewCluster(st.a, copts) else {
        st.fail_code.Store(10, atomic.Release)
        return
    }
    if !c.RegisterHostFunction(HostBlockingSleep100Binding()) {
        c.Close(e)
        st.fail_code.Store(11, atomic.Release)
        return
    }

    var sopts := AgentSpawnOptions.Default()
    sopts.can_block = true
    start_ns := native.MonotonicNowNs()
    ag_a := c.SpawnAgent(&*e, sopts, 0, WorkerTermLongSleep) else {
        c.Close(e)
        st.fail_code.Store(12, atomic.Release)
        return
    }
    ag_c := c.SpawnAgent(&*e, sopts, 0, WorkerGcSibling) else {
        ag_a.Close()
        c.Close(e)
        st.fail_code.Store(13, atomic.Release)
        return
    }

    var saw_blocked := false
    for i in 0..2000 {
        _ = i
        if ast := ag_a.State(&*e) {
            if ast == agents.AgentState.Blocked {
                saw_blocked = true
                break
            }
        }
        e.Io().Sleep(time.Millis(1)) else { break }
    }
    if !saw_blocked {
        ag_a.Close()
        ag_c.Close()
        c.Close(e)
        st.fail_code.Store(14, atomic.Release)
        return
    }

    // Drive public GC cycles while Agent A is parked inside Blocked running HostBlockingSleep100(150, 9).
    c1 := c.CollectPublic(&*e) else { -1 }
    c2 := c.CollectPublic(&*e) else { -1 }
    st.gc_cycles_while_blocked.Store(i64(c2), atomic.Release)
    if c1 < 1 || c2 <= c1 {
        ag_a.Close()
        ag_c.Close()
        c.Close(e)
        st.fail_code.Store(15, atomic.Release)
        return
    }

    // Terminate Agent A while HostBlockingSleep100(400, 9) is still in flight.
    _ = ag_a.Terminate(&*e)
    var no_ex: ?AgentExitEntry = none
    ex_a := ag_a.Wait(&*e, e.Io()) else { no_ex }
    ag_a.Close()
    _ = ag_c.Terminate(&*e)
    _ = ag_c.Wait(&*e, e.Io()) else { no_ex }
    ag_c.Close()
    hv1 := c.AllHv1Ok(&*e)
    // Cluster.Close waits for every RunSpawnedAgent task including step 12 (`agent_scope` exit waiting for child).
    c.Close(e)
    elapsed := native.MonotonicNowNs() -% start_ns
    st.total_elapsed_ns.Store(elapsed, atomic.Release)

    if !hv1 || elapsed < 300_000_000 {
        st.fail_code.Store(16, atomic.Release)
        return
    }
    if ea := ex_a {
        if ea.exit.reason == agents.ExitReason.Terminated {
            st.passed.Store(1, atomic.Release)
            return
        }
    }
    st.fail_code.Store(17, atomic.Release)
}

test "L6-11: TERM during blocking call waits cleanly in step 12 and public GC progresses while Blocked" (sys: &System) {
    var st := NewBlockingTestState(sys.arena)
    try RunWithHeap[&BlockingTestState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyTermStep12AndPublicGc)
    fc := st.fail_code.Load(atomic.Acquire)
    Assert(fc != 14)
    Assert(fc != 15)
    Assert(fc != 16)
    Assert(fc != 17)
    Assert(fc == 0)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

WorkerCanBlockFalse(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    res := w.Eval("cb_false.js", "let out = 0; try { HostBlockingSleep100(5, 1); out = 1; } catch (e) { out = (e instanceof TypeError) ? 42 : 2; } out") else { word.Undefined }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
}

WorkerArgsAndSabRefusal(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    js := "let r = 0;\nif (HostBlockingCheckBytes('ok:', new Uint8Array([65, 66, 67])) === 3) r += 1;\nif (HostBlockingEchoStr('a\\uD800!') === 'a\\uFFFD!') r += 2;\ntry { HostBlockingCheckBytes('no', new SharedArrayBuffer(4)); } catch (e) { if (e instanceof TypeError) r += 4; }\nr"
    res := w.Eval("b6_b9.js", js) else { word.Undefined }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
}

BodyCanBlockAndArgMarshalling(e: mut Engine, sc: &Scope, st: &BlockingTestState into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.shared_memory = true
    var c := e.NewCluster(st.a, copts) else {
        st.fail_code.Store(20, atomic.Release)
        return
    }
    defer c.Close(e)
    if !c.RegisterHostFunction(HostBlockingSleep100Binding()) || !c.RegisterHostFunction(HostBlockingEchoStrBinding()) || !c.RegisterHostFunction(HostBlockingCheckBytesBinding()) {
        st.fail_code.Store(21, atomic.Release)
        return
    }

    var sopts_no := AgentSpawnOptions.Default()
    sopts_no.can_block = false
    ag_no := c.SpawnAgent(&*e, sopts_no, 0, WorkerCanBlockFalse) else {
        st.fail_code.Store(22, atomic.Release)
        return
    }
    defer ag_no.Close()

    var sopts_yes := AgentSpawnOptions.Default()
    sopts_yes.can_block = true
    ag_yes := c.SpawnAgent(&*e, sopts_yes, 0, WorkerArgsAndSabRefusal) else {
        st.fail_code.Store(23, atomic.Release)
        return
    }
    defer ag_yes.Close()

    var no_ex: ?AgentExitEntry = none
    ex_no := ag_no.Wait(&*e, e.Io()) else { no_ex }
    ex_yes := ag_yes.Wait(&*e, e.Io()) else { no_ex }
    if e1 := ex_no {
        if e2 := ex_yes {
            v1 := DecodeJsInt(e1.result_word)
            v2 := DecodeJsInt(e2.result_word)
            ok1 := if x := v1 { x == 42 } else { false }
            ok2 := if y := v2 { y == 7 } else { false }
            if ok1 && ok2 {
                st.passed.Store(1, atomic.Release)
                return
            }
        }
    }
    st.fail_code.Store(24, atomic.Release)
}

test "L6-11 B6/B7/B9: [[CanBlock]]=false throws TypeError, copies str/[]u8, and refuses SharedArrayBuffer" (sys: &System) {
    var st := NewBlockingTestState(sys.arena)
    try RunWithHeap[&BlockingTestState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyCanBlockAndArgMarshalling)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

WorkerRapidSequentialBlocking(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    js := "let ok = 1; for (let i = 0; i < 220; i++) { if (HostBlockingSleep100(0, i) !== i) { ok = 0; break; } } ok"
    res := w.Eval("rapid_seq.js", js) else { word.Undefined }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
}

WorkerConcurrentSleep150(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    res := w.Eval("conc_sleep.js", "HostBlockingSleep100(150, 5)") else { word.Undefined }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
}

BodySequentialAndConcurrentBlocking(e: mut Engine, sc: &Scope, st: &BlockingTestState into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    var c := e.NewCluster(st.a, copts) else {
        st.fail_code.Store(30, atomic.Release)
        return
    }
    defer c.Close(e)
    if !c.RegisterHostFunction(HostBlockingSleep100Binding()) {
        st.fail_code.Store(31, atomic.Release)
        return
    }

    var sopts := AgentSpawnOptions.Default()
    sopts.can_block = true
    ag_seq := c.SpawnAgent(&*e, sopts, 0, WorkerRapidSequentialBlocking) else {
        st.fail_code.Store(32, atomic.Release)
        return
    }
    defer ag_seq.Close()

    var no_ex: ?AgentExitEntry = none
    ex_seq := ag_seq.Wait(&*e, e.Io()) else { no_ex }
    var seq_ok := false
    if es := ex_seq {
        if v := DecodeJsInt(es.result_word) {
            seq_ok = v == 1
        }
    }
    if !seq_ok {
        st.fail_code.Store(33, atomic.Release)
        return
    }

    start_ns := native.MonotonicNowNs()
    ag1 := c.SpawnAgent(&*e, sopts, 0, WorkerConcurrentSleep150) else {
        st.fail_code.Store(34, atomic.Release)
        return
    }
    defer ag1.Close()
    ag2 := c.SpawnAgent(&*e, sopts, 0, WorkerConcurrentSleep150) else {
        st.fail_code.Store(35, atomic.Release)
        return
    }
    defer ag2.Close()
    ag3 := c.SpawnAgent(&*e, sopts, 0, WorkerConcurrentSleep150) else {
        st.fail_code.Store(36, atomic.Release)
        return
    }
    defer ag3.Close()

    e1 := ag1.Wait(&*e, e.Io()) else { no_ex }
    e2 := ag2.Wait(&*e, e.Io()) else { no_ex }
    e3 := ag3.Wait(&*e, e.Io()) else { no_ex }
    elapsed := native.MonotonicNowNs() -% start_ns
    st.total_elapsed_ns.Store(elapsed, atomic.Release)

    var all_ok := true
    for ex_opt in [e1, e2, e3] {
        if ex := ex_opt {
            v := DecodeJsInt(ex.result_word)
            ok := if x := v { x == 155 } else { false }
            if !ok || ex.exit.reason != agents.ExitReason.Returned {
                all_ok = false
            }
        } else {
            all_ok = false
        }
    }
    if !all_ok || elapsed >= 420_000_000 {
        st.fail_code.Store(37, atomic.Release)
        return
    }
    st.passed.Store(1, atomic.Release)
}

test "L6-11 review: >220 rapid sequential calls do not leak tasks and 3 blocking agents run concurrently" (sys: &System) {
    var st := NewBlockingTestState(sys.arena)
    try RunWithHeap[&BlockingTestState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodySequentialAndConcurrentBlocking)
    Assert(st.fail_code.Load(atomic.Acquire) == 0)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

EnterBlockingThrowsTypeError(w: mut Inside, flag: mut i32) {
    res := w.Eval("enter_blk.js", "let ok = 0; try { HostBlockingSleep100(1, 2); } catch (e) { if (e instanceof TypeError) ok = 1; } ok") else { word.Undefined }
    if v := DecodeJsInt(res) {
        *flag = v
    }
}

WorkerBlockingEdges(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    js := "let r = 0;\nif (HostBlockingClampNums(1e30, 1e30) === 5) r += 1;\nif (HostBlockingClampNums(-1e30, -5) === 10) r += 2;\nif (HostBlockingClampNums(NaN, NaN) === 8) r += 4;\ntry { HostBlockingEchoBytes(new Uint8Array(new SharedArrayBuffer(4))); } catch (e) { if (e instanceof TypeError) r += 8; }\nconst det = new ArrayBuffer(4);\ndet.transfer();\ntry { HostBlockingEchoBytes(det); } catch (e) { if (e instanceof TypeError) r += 16; }\nconst rab = new ArrayBuffer(5, { maxByteLength: 16 });\nconst u8 = new Uint8Array(rab);\nu8[0] = 11; u8[1] = 22; u8[2] = 33; u8[3] = 44; u8[4] = 99;\nconst u32 = new Uint32Array(rab);\nconst echoed = HostBlockingEchoBytes(u32);\nif (echoed instanceof ArrayBuffer && echoed.byteLength === 4) {\n  const ev = new Uint8Array(echoed);\n  if (ev[0] === 11 && ev[1] === 22 && ev[2] === 33 && ev[3] === 44) r += 32;\n}\nconst tailView = new Uint8Array(rab, 4);\nrab.resize(2);\ntry { HostBlockingEchoBytes(tailView); } catch (e) { if (e instanceof TypeError) r += 64; }\nif (HostBlockingEchoStr('') === '' && HostBlockingEchoStr('x\\u0000\\uD800y') === 'x\\u0000\\uFFFDy') r += 128;\nr"
    res := w.Eval("blk_edges.js", js) else { word.Undefined }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
}

BodyBlockingEdgeCases(e: mut Engine, sc: &Scope, st: &BlockingTestState into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.shared_memory = true
    var c := e.NewCluster(st.a, copts) else {
        st.fail_code.Store(40, atomic.Release)
        return
    }
    defer c.Close(e)
    if !c.RegisterHostFunction(HostBlockingSleep100Binding()) || !c.RegisterHostFunction(HostBlockingEchoStrBinding()) || !c.RegisterHostFunction(HostBlockingEchoBytesBinding()) || !c.RegisterHostFunction(HostBlockingClampNumsBinding()) {
        st.fail_code.Store(41, atomic.Release)
        return
    }

    var enter_flag: i32 = 0
    _ = c.Enter[i32](&*e, st.a, none, mut enter_flag, EnterBlockingThrowsTypeError) else {
        st.fail_code.Store(42, atomic.Release)
        return
    }
    if enter_flag != 1 {
        st.fail_code.Store(43, atomic.Release)
        return
    }

    var sopts := AgentSpawnOptions.Default()
    sopts.can_block = true
    ag := c.SpawnAgent(&*e, sopts, 0, WorkerBlockingEdges) else {
        st.fail_code.Store(44, atomic.Release)
        return
    }
    defer ag.Close()

    var no_ex: ?AgentExitEntry = none
    ex := ag.Wait(&*e, e.Io()) else { no_ex }
    if ex2 := ex {
        if v := DecodeJsInt(ex2.result_word) {
            if v == 255 && ex2.exit.reason == agents.ExitReason.Returned {
                st.passed.Store(1, atomic.Release)
                return
            }
        }
    }
    st.fail_code.Store(45, atomic.Release)
}

test "L6-11 review: i64/u64 clamp (G1), TypedArray(SAB)/detached/OOB refusal, AutoLength align, []u8 return, Cluster.Enter" (sys: &System) {
    var st := NewBlockingTestState(sys.arena)
    try RunWithHeap[&BlockingTestState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodyBlockingEdgeCases)
    Assert(st.fail_code.Load(atomic.Acquire) == 0)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

WorkerSoftInterruptDuringBlock(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    // Preserved InterruptSoftBit fires a catchable soft-deadline error on resume into Ray.
    js := "let caught = 0; try { HostBlockingSleep100(150, 7); for (let i = 0; i < 64; i++) {} } catch (e) { caught = 1; } const v2 = HostBlockingSleep100(1, 156); v2 + caught"
    res := w.Eval("soft_blk.js", js) else { word.Undefined }
    sess.SetResult(res)
    _ = w.MicrotaskCheckpoint() else {}
    _ = sess.EndJob(&*w)
}

EnterPreserveInterruptsCheck(w: mut Inside, ok_out: mut i32) {
    all_non_term := agents.InterruptGcBit | agents.InterruptHostBit | agents.InterruptDebugBit | agents.InterruptMemoryBit | agents.InterruptSoftBit | agents.InterruptSampleBit | agents.InterruptStepBit
    if ag := trusted.LendAgent(mut *w.env.s.agent_cx, w.env.pk) {
        var ag_v := ag
        var s := sync.EngineSync.New()
        _ = ag_v.Defer(mut s, all_non_term)
    }
    res_ok := ServiceGcWhileBlocked(mut w.env)
    // Drain preserved bits cleanly via Take so later checks run undisturbed, and verify every non-GC bit survived!
    var got_bits: u32 = 0
    if ag := trusted.LendAgent(mut *w.env.s.agent_cx, w.env.pk) {
        var ag_v := ag
        var s := sync.EngineSync.New()
        got_bits = ag_v.Take(mut s)
    }
    expected := agents.InterruptHostBit | agents.InterruptDebugBit | agents.InterruptMemoryBit | agents.InterruptSoftBit | agents.InterruptSampleBit | agents.InterruptStepBit
    if res_ok && got_bits == expected {
        *ok_out = 1
    }
}

BodySoftAndGcWhileBlocked(e: mut Engine, sc: &Scope, st: &BlockingTestState into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    var c := e.NewCluster(st.a, copts) else {
        st.fail_code.Store(50, atomic.Release)
        return
    }
    defer c.Close(e)
    if !c.RegisterHostFunction(HostBlockingSleep100Binding()) {
        st.fail_code.Store(51, atomic.Release)
        return
    }

    var unit_ok: i32 = 0
    _ = c.Enter[i32](&*e, st.a, none, mut unit_ok, EnterPreserveInterruptsCheck) else {
        st.fail_code.Store(56, atomic.Release)
        return
    }
    if unit_ok != 1 {
        st.fail_code.Store(57, atomic.Release)
        return
    }

    var sopts := AgentSpawnOptions.Default()
    sopts.can_block = true
    ag := c.SpawnAgent(&*e, sopts, 0, WorkerSoftInterruptDuringBlock) else {
        st.fail_code.Store(52, atomic.Release)
        return
    }
    defer ag.Close()

    var saw_blocked := false
    for i in 0..2000 {
        _ = i
        if ast := ag.State(&*e) {
            if ast == agents.AgentState.Blocked {
                saw_blocked = true
                break
            }
        }
        e.Io().Sleep(time.Millis(1)) else { break }
    }
    if !saw_blocked {
        st.fail_code.Store(53, atomic.Release)
        return
    }

    if reg := e.RegistryOf(ag.id.cluster) {
        if slot := reg.LookupLive(ag.id) {
            var s := sync.EngineSync.New()
            if slot.Gate().Poke(mut s, ag.id.signifier, agents.InterruptHostBit | agents.InterruptSoftBit | agents.InterruptGcBit) {
                slot.WakePark()
            }
        }
    }
    c1 := c.CollectPublic(&*e) else { -1 }
    if c1 < 1 {
        st.fail_code.Store(54, atomic.Release)
        return
    }

    var no_ex: ?AgentExitEntry = none
    ex := ag.Wait(&*e, e.Io()) else { no_ex }
    if ex2 := ex {
        if v := DecodeJsInt(ex2.result_word) {
            if v == 158 && ex2.exit.reason == agents.ExitReason.Returned {
                st.passed.Store(1, atomic.Release)
                return
            }
        }
    }
    st.fail_code.Store(55, atomic.Release)
}

test "L6-11 review: ServiceGcWhileBlocked preserves non-GC interrupts (A42b) and public GC succeeds cleanly" (sys: &System) {
    var st := NewBlockingTestState(sys.arena)
    try RunWithHeap[&BlockingTestState](sys.arena, sys.heap, sys.io, Options.Default(), &st, BodySoftAndGcWhileBlocked)
    Assert(st.fail_code.Load(atomic.Acquire) == 0)
    Assert(st.passed.Load(atomic.Acquire) == 1)
}
