// Why: embedders need to evaluate arbitrarily large scripts or drive a spawned agent interactively from a !Send host frame.
// What: SpawnEvalInclude, SpawnEvalRequest, SpawnEvalOutcome, BridgeEvalStatus, AgentBridge, Cluster.SpawnEvalFull, and Cluster.RunAgentWith.
// How: drives a spawned agent inside ClusterSupervisorMain over lock-free BridgePipe request/reply channels with zero unsafe.

import oct_exec.agents
import oct_heap.word

/// One harness include script passed to `Cluster.SpawnEvalFull`.
export struct SpawnEvalInclude {
    export name: str
    export source: str
}

/// Input bundle for `Cluster.SpawnEvalFull`.
export struct SpawnEvalRequest {
    export source_name: str
    export source: str
    export includes: []SpawnEvalInclude
    export is_async: bool
    export is_module: bool
    export capture_output: bool
}

/// Typed multi-field result returned by `Cluster.SpawnEvalFull`.
export struct SpawnEvalOutcome {
    export pass: bool
    export phase: str
    export error_type: str
    export message: str
    export async_done: bool
    export harness_failed: bool
    export can_block: bool
    export output: str
    export exit_reason: agents.ExitReason
}

const BridgeOpCanBlock: u8 = 1
const BridgeOpCapturePrint: u8 = 2
const BridgeOpClearOutput: u8 = 3
const BridgeOpEval: u8 = 4
const BridgeOpMicrotask: u8 = 5
const BridgeOpTest262Comp: u8 = 6
const BridgeOpOutput: u8 = 7
const BridgeOpClose: u8 = 8
const BridgeOpIsolateStats: u8 = 9
const BridgeOpPostStats: u8 = 10
const BridgeOpPumpAsync: u8 = 11
const BridgeOpExposeOctAgents: u8 = 12
const BridgeOpSetSabLimit: u8 = 13

WriteU8Buf(alloc: &Alloc, b: mut HeapList[u8], v: u8): bool {
    b.Push(alloc, v) else { return false }
    return true
}

WriteU32Buf(alloc: &Alloc, b: mut HeapList[u8], v: u32): bool {
    if !WriteU8Buf(alloc, b, Trunc[u8](v & 0xFF)) { return false }
    if !WriteU8Buf(alloc, b, Trunc[u8]((v >> 8) & 0xFF)) { return false }
    if !WriteU8Buf(alloc, b, Trunc[u8]((v >> 16) & 0xFF)) { return false }
    return WriteU8Buf(alloc, b, Trunc[u8]((v >> 24) & 0xFF))
}

WriteU64Buf(alloc: &Alloc, b: mut HeapList[u8], v: u64): bool {
    if !WriteU32Buf(alloc, b, Trunc[u32](v & 0xFFFF_FFFF)) { return false }
    return WriteU32Buf(alloc, b, Trunc[u32](v >> 32))
}

WriteStrBuf(alloc: &Alloc, b: mut HeapList[u8], s: str): bool {
    bytes := s.AsBytes()
    if !WriteU32Buf(alloc, b, Trunc[u32](bytes.Len())) {
        return false
    }
    b.Extend(alloc, bytes) else { return false }
    return true
}

ReadU8Buf(bytes: []u8, off: mut int): ?u8 {
    cur := *off
    if cur >= bytes.Len() {
        return none
    }
    v := bytes[cur]
    *off = cur + 1
    return some(v)
}

ReadU32Buf(bytes: []u8, off: mut int): ?u32 {
    cur := *off
    if cur + 4 > bytes.Len() {
        return none
    }
    b0 := u32(bytes[cur])
    b1 := u32(bytes[cur + 1]) << 8
    b2 := u32(bytes[cur + 2]) << 16
    b3 := u32(bytes[cur + 3]) << 24
    *off = cur + 4
    return some(b0 | b1 | b2 | b3)
}

ReadU64Buf(bytes: []u8, off: mut int): ?u64 {
    lo := ReadU32Buf(bytes, off) else { return none }
    hi := ReadU32Buf(bytes, off) else { return none }
    return some(u64(lo) | (u64(hi) << 32))
}

ReadStrBuf(a: &Arena, bytes: []u8, off: mut int): ?str from a {
    n := ReadU32Buf(bytes, off) else { return none }
    ni := Cast[int](n)
    cur := *off
    if ni < 0 || cur + ni > bytes.Len() {
        return none
    }
    if ni == 0 {
        return some("")
    }
    var buf := a.Slice[u8](ni) else { return none }
    for i in 0..ni {
        buf[i] = bytes[cur + i]
    }
    *off = cur + ni
    s := str.From(buf[..]) else { return some("") }
    return some(s)
}

EvalErrorDetails(w: mut Inside, a: &Arena, err: EvalError): (phase: str, error_type: str, message: str) from a {
    return EvalErrorReport(w, a, err, false)
}

EvalErrorReport(w: mut Inside, a: &Arena, err: EvalError, by_constructor: bool): (phase: str, error_type: str, message: str) from a {
    f := FailureOf(err)
    if f == Failure.ThrewParse || f == Failure.ThrewResolution || f == Failure.ThrewRuntime {
        info := w.DescribeException(a, w.TakeException(), by_constructor) else { ExceptionInfo(error_type: "InternalError", message: "") }
        ph := match f {
            .ThrewParse { "parse" }
            .ThrewResolution { "resolution" }
            _ { "runtime" }
        }
        return (phase: ph, error_type: info.error_type, message: info.message)
    }
    et := match f {
        .Terminated { "Terminated" }
        .Refused { "Unsupported" }
        _ { "RangeError" }
    }
    return (phase: "", error_type: et, message: "")
}

PackEvalFullReq(alloc: &Alloc, req: &SpawnEvalRequest, by_constructor: bool): ?HeapList[u8] from alloc, req {
    var b := HeapList[u8].New(alloc)
    if !WriteU8Buf(alloc, mut b, if req.is_async { 1 } else { 0 }) {
        b.Free(alloc)
        return none
    }
    if !WriteU8Buf(alloc, mut b, if req.is_module { 1 } else { 0 }) {
        b.Free(alloc)
        return none
    }
    if !WriteU8Buf(alloc, mut b, if req.capture_output { 1 } else { 0 }) {
        b.Free(alloc)
        return none
    }
    if !WriteU8Buf(alloc, mut b, if by_constructor { 1 } else { 0 }) {
        b.Free(alloc)
        return none
    }
    if !WriteStrBuf(alloc, mut b, req.source_name) {
        b.Free(alloc)
        return none
    }
    if !WriteStrBuf(alloc, mut b, req.source) {
        b.Free(alloc)
        return none
    }
    if !WriteU32Buf(alloc, mut b, Trunc[u32](req.includes.Len())) {
        b.Free(alloc)
        return none
    }
    for inc in req.includes {
        if !WriteStrBuf(alloc, mut b, inc.name) {
            b.Free(alloc)
            return none
        }
        if !WriteStrBuf(alloc, mut b, inc.source) {
            b.Free(alloc)
            return none
        }
    }
    return some(b)
}

PackEvalFullRep(alloc: &Alloc, o: &SpawnEvalOutcome): ?HeapList[u8] from alloc, o {
    var b := HeapList[u8].New(alloc)
    if !WriteU8Buf(alloc, mut b, if o.pass { 1 } else { 0 }) {
        b.Free(alloc)
        return none
    }
    if !WriteU8Buf(alloc, mut b, if o.async_done { 1 } else { 0 }) {
        b.Free(alloc)
        return none
    }
    if !WriteU8Buf(alloc, mut b, if o.harness_failed { 1 } else { 0 }) {
        b.Free(alloc)
        return none
    }
    if !WriteU8Buf(alloc, mut b, if o.can_block { 1 } else { 0 }) {
        b.Free(alloc)
        return none
    }
    if !WriteStrBuf(alloc, mut b, o.phase) {
        b.Free(alloc)
        return none
    }
    if !WriteStrBuf(alloc, mut b, o.error_type) {
        b.Free(alloc)
        return none
    }
    if !WriteStrBuf(alloc, mut b, o.message) {
        b.Free(alloc)
        return none
    }
    if !WriteStrBuf(alloc, mut b, o.output) {
        b.Free(alloc)
        return none
    }
    return some(b)
}

UnpackEvalFullRep(a: &Arena, bytes: []u8, exit_reason: agents.ExitReason): SpawnEvalOutcome from a {
    var off := 0
    p := (ReadU8Buf(bytes, mut off) else { 0 }) != 0
    ad := (ReadU8Buf(bytes, mut off) else { 0 }) != 0
    hf := (ReadU8Buf(bytes, mut off) else { 0 }) != 0
    cb := (ReadU8Buf(bytes, mut off) else { 0 }) != 0
    ph := ReadStrBuf(a, bytes, mut off) else { "" }
    et := ReadStrBuf(a, bytes, mut off) else { "" }
    msg := ReadStrBuf(a, bytes, mut off) else { "" }
    out := ReadStrBuf(a, bytes, mut off) else { "" }
    return SpawnEvalOutcome(
        pass: p,
        phase: ph,
        error_type: et,
        message: msg,
        async_done: ad,
        harness_failed: hf,
        can_block: cb,
        output: out,
        exit_reason: exit_reason,
    )
}

ExecuteEvalFullPayload(w: mut Inside, sess: mut SpawnAgentSession, fs_mod: &FsModuleHost, bytes: []u8): SpawnEvalOutcome from w.a {
    var off := 0
    can_blk := sess.CanBlock()
    is_async := (ReadU8Buf(bytes, mut off) else { 0 }) != 0
    is_module := (ReadU8Buf(bytes, mut off) else { 0 }) != 0
    cap_out := (ReadU8Buf(bytes, mut off) else { 0 }) != 0
    by_constructor := (ReadU8Buf(bytes, mut off) else { 0 }) != 0
    src_name := ReadStrBuf(w.a, bytes, mut off) else { "spawn.js" }
    src := ReadStrBuf(w.a, bytes, mut off) else { "" }
    inc_n := Cast[int](ReadU32Buf(bytes, mut off) else { 0 })

    var o := SpawnEvalOutcome(
        pass: false,
        phase: "",
        error_type: "",
        message: "",
        async_done: false,
        harness_failed: false,
        can_block: can_blk,
        output: "",
        exit_reason: agents.ExitReason.Returned,
    )

    if !fs_mod.ResetRoot(w.a, sess.io, src_name) {
        o.error_type = "InternalError"
        o.message = "cannot register module entry"
        return o
    }
    if !sess.BeginJob() {
        o.error_type = "Terminated"
        return o
    }
    if is_async || cap_out {
        w.CaptureTest262Print() else {
            _ = sess.EndJob(&*w)
            o.error_type = "InternalError"
            o.message = "cannot install test262 print function"
            return o
        }
    }
    if is_async {
        InstallTest262Timers(mut w.env) else {
            _ = sess.EndJob(&*w)
            o.error_type = "InternalError"
            o.message = "cannot install test262 timers"
            return o
        }
    }
    defer CancelTest262Timers(mut w.env)
    for _ in 0..inc_n {
        inc_name := ReadStrBuf(w.a, bytes, mut off) else { "" }
        inc_src := ReadStrBuf(w.a, bytes, mut off) else { "" }
        _ = w.Eval(inc_name, inc_src) else err {
            d := EvalErrorReport(w, w.a, err, by_constructor)
            msg := w.a.Fmt("harness {n}: {m}", (n: inc_name, m: d.message)) else { d.message }
            _ = sess.EndJob(&*w)
            o.harness_failed = true
            o.error_type = d.error_type
            o.message = msg
            return o
        }
    }
    if is_async {
        w.ClearOutput()
    }
    ev := (if is_module {
        w.EvalModule(src_name, src, FsEntryId)
    } else {
        w.Eval(src_name, src)
    }) else err {
        d := EvalErrorReport(w, w.a, err, by_constructor)
        _ = sess.EndJob(&*w)
        o.phase = d.phase
        o.error_type = d.error_type
        o.message = d.message
        return o
    }
    sess.SetResult(ev)
    w.MicrotaskCheckpoint() else err {
        d := EvalErrorReport(w, w.a, err, by_constructor)
        _ = sess.EndJob(&*w)
        o.phase = d.phase
        o.error_type = d.error_type
        o.message = d.message
        return o
    }
    _ = sess.EndJob(&*w)
    hooks_ef := agents.SchedulerHooks.Default()
    for !sess.terminated && !AgentTermObserved(w) && !w.HeapLost() && HasEvalWork(&*w) {
        _ = sess.DrainInbox(w)
        if sess.BeginJob() {
            RunEvalTurn(w) else err {
                d := EvalErrorReport(w, w.a, err, by_constructor)
                _ = sess.EndJob(&*w)
                o.phase = d.phase
                o.error_type = d.error_type
                o.message = d.message
                return o
            }
            _ = sess.EndJob(&*w)
        }
        if !HasEvalWork(&*w) || sess.terminated || AgentTermObserved(w) || w.HeapLost() {
            break
        }
        if ib := sess.sup.inboxes {
            if inb := ib.InboxAt(sess.id.slot) {
                if inb.PendingCount() > 0 {
                    continue
                }
            }
        }
        deadline := NextEvalDeadline(&*w)
        if due := deadline {
            if due <= hooks_ef.now_fn(hooks_ef.ctx) {
                continue
            }
        }
        _ = sess.slot.SetIdle()
        pres := hooks_ef.park_fn(hooks_ef.ctx, sess.slot.ParkWaker(), deadline)
        if pres == agents.ParkResult.Cancelled || AgentTermObserved(w) {
            sess.terminated = true
            break
        }
    }
    if cap_out {
        o.output = CopyOutputText(w.a, w.Output()) else { "" }
    }
    if is_async {
        comp := w.Test262Completion(w.a) else {
            o.error_type = "InternalError"
            o.message = "out of memory reading async completion"
            return o
        }
        o.async_done = comp.done
        if msg := comp.failure {
            o.message = msg
            return o
        }
        if !comp.done {
            o.message = "async test completed without $DONE"
            return o
        }
    }
    o.pass = true
    return o
}

RunEvalFullWorker(w: mut Inside, sess: mut SpawnAgentSession, bridge_slot: int, fs_mod: &FsModuleHost) {
    alloc := sess.sup.heap.Alloc()
    pipe := sess.sup.reg_host.BridgePipeAt(sess.sup.c_id, bridge_slot) else { return }
    defer pipe.SignalClose()
    req_bytes := pipe.RecvReq(sess.io) else { return }
    o := ExecuteEvalFullPayload(w, sess, fs_mod, req_bytes.Items())
    req_bytes.Free(alloc)
    if packed := PackEvalFullRep(alloc, &o) {
        if !pipe.SendRep(packed) {}
    }
}

/// Runs arbitrary-size JS `req.source` + `req.includes` + optional async `$DONE` capture inside a fresh
/// spawned agent of `self` (`06 2`), with zero `unsafe`, and returns `SpawnEvalOutcome`.
export Cluster.SpawnEvalFull(
    mut self,
    e: &Engine,
    a: &Arena,
    opts: AgentSpawnOptions,
    req: SpawnEvalRequest,
): EngineError!SpawnEvalOutcome from a {
    return try self.SpawnEvalReported(e, a, opts, req, false)
}

/// Run a conformance job using constructor names for negative.type.
/// Keep ordinary host exception display independent of the test protocol.
export Cluster.SpawnTest262(mut self, e: &Engine, a: &Arena, opts: AgentSpawnOptions, req: SpawnEvalRequest): EngineError!SpawnEvalOutcome from a {
    return try self.SpawnEvalReported(e, a, opts, req, true)
}

Cluster.SpawnEvalReported(mut self, e: &Engine, a: &Arena, opts: AgentSpawnOptions, req: SpawnEvalRequest, by_constructor: bool): EngineError!SpawnEvalOutcome from a {
    h := e.ProcessHeap() else { fail Unsupported }
    alloc := h.Alloc()
    try self.EnsureSupervisor(e)
    mb := e.MailboxOf(self.c_id) else { fail Unsupported }

    bslot := mb.AcquireBridgeSlot(e.Io())
    if bslot < 0 {
        fail Unsupported
    }
    defer mb.ReleaseBridgeSlot(bslot)

    pipe := e.BridgePipeAt(self.c_id, bslot) else { fail Unsupported }
    pipe.Reset(alloc)

    pkt := PackEvalFullReq(alloc, &req, by_constructor) else { fail OutOfMemory }
    if !pipe.SendReq(pkt) {
        pipe.Reset(alloc)
        fail Unsupported
    }

    var spawn_opts := opts
    spawn_opts.keep_alive = false
    sreq := SupervisorSpawnReq(
        req_id: 0,
        opts: spawn_opts,
        arg: 0,
        body: none,
        eval_off: 0,
        eval_len: 0,
        use_eval: false,
        bridge_slot: bslot,
        eval_mode: SpawnModeEvalFull,
        snap_id: 0,
    )
    id := mb.SendSpawnAndWait(e.Io(), sreq) else {
        pipe.Reset(alloc)
        fail Unsupported
    }
    ag := Agent(id: id, marker: Cell.New(0))
    rep_bytes := pipe.RecvRep(e.Io()) else {
        pipe.SignalClose()
        _ = ag.Terminate(e)
        _ = ag.Wait(e, e.Io().NoCancel()) else { none }
        ag.Close()
        pipe.Reset(alloc)
        fail Unsupported
    }
    ex_opt := ag.Wait(e, e.Io()) else {
        pipe.SignalClose()
        _ = ag.Terminate(e)
        ag.Wait(e, e.Io().NoCancel()) else { none }
    }
    ag.Close()
    pipe.Reset(alloc)
    reason := if ex := ex_opt { ex.exit.reason } else { agents.ExitReason.Returned }
    out := UnpackEvalFullRep(a, rep_bytes.Items(), reason)
    rep_bytes.Free(alloc)
    return out
}

/// Result of an interactive `AgentBridge.Eval` or `AgentBridge.MicrotaskCheckpoint` call.
export struct BridgeEvalStatus {
    export ok: bool
    export phase: str
    export error_type: str
    export message: str
}

/// Interactive channelized bridge to a running spawned agent (`06 2`).
/// Allows callers with arbitrary non-`Send` state `C` on their own stack to drive JS execution inside a spawned agent.
export mut view struct AgentBridge {
    e: &Engine
    a: &Arena
    c_id: u32
    mb: &SupervisorMailbox
    pipe: &BridgePipe
    alloc: &Alloc
    bslot: int
    closed: bool
}

AgentBridge.Transact(&self, pkt: HeapList[u8]): ?HeapList[u8] from self, pkt {
    if self.closed {
        pkt.Free(self.alloc)
        return none
    }
    if !self.pipe.SendReq(pkt) {
        return none
    }
    return self.pipe.RecvRep(self.e.Io())
}

/// Reports whether the spawned agent's `[[CanBlock]]` flag is true (`04 11`, `06 2`).
export AgentBridge.CanBlock(mut self): bool {
    var pkt := HeapList[u8].New(self.alloc)
    if !WriteU8Buf(self.alloc, mut pkt, BridgeOpCanBlock) {
        pkt.Free(self.alloc)
        return false
    }
    rep := self.Transact(pkt) else { return false }
    var off := 0
    v := (ReadU8Buf(rep.Items(), mut off) else { 0 }) != 0
    rep.Free(self.alloc)
    return v
}

/// Installs the Test262 `$DONE` / `print` capture wrapper inside the spawned agent.
export AgentBridge.CaptureTest262Print(mut self): bool {
    var pkt := HeapList[u8].New(self.alloc)
    if !WriteU8Buf(self.alloc, mut pkt, BridgeOpCapturePrint) {
        pkt.Free(self.alloc)
        return false
    }
    rep := self.Transact(pkt) else { return false }
    var off := 0
    v := (ReadU8Buf(rep.Items(), mut off) else { 0 }) != 0
    rep.Free(self.alloc)
    return v
}

/// Clears captured agent output buffer.
export AgentBridge.ClearOutput(mut self) {
    var pkt := HeapList[u8].New(self.alloc)
    if !WriteU8Buf(self.alloc, mut pkt, BridgeOpClearOutput) {
        pkt.Free(self.alloc)
        return
    }
    if rep := self.Transact(pkt) {
        rep.Free(self.alloc)
    }
}

/// Evaluates `source` named `name` inside the spawned agent.
export AgentBridge.Eval(mut self, name: str, source: str): BridgeEvalStatus from self {
    var pkt := HeapList[u8].New(self.alloc)
    if !WriteU8Buf(self.alloc, mut pkt, BridgeOpEval) || !WriteStrBuf(self.alloc, mut pkt, name) || !WriteStrBuf(self.alloc, mut pkt, source) {
        pkt.Free(self.alloc)
        return BridgeEvalStatus(ok: false, phase: "", error_type: "OutOfMemory", message: "")
    }
    rep := self.Transact(pkt) else {
        return BridgeEvalStatus(ok: false, phase: "", error_type: "Terminated", message: "")
    }
    var off := 0
    ok := (ReadU8Buf(rep.Items(), mut off) else { 0 }) != 0
    ph := ReadStrBuf(self.a, rep.Items(), mut off) else { "" }
    et := ReadStrBuf(self.a, rep.Items(), mut off) else { "" }
    msg := ReadStrBuf(self.a, rep.Items(), mut off) else { "" }
    rep.Free(self.alloc)
    return BridgeEvalStatus(ok: ok, phase: ph, error_type: et, message: msg)
}

/// Drains the spawned agent's microtask checkpoint.
export AgentBridge.MicrotaskCheckpoint(mut self): BridgeEvalStatus from self {
    var pkt := HeapList[u8].New(self.alloc)
    if !WriteU8Buf(self.alloc, mut pkt, BridgeOpMicrotask) {
        pkt.Free(self.alloc)
        return BridgeEvalStatus(ok: false, phase: "", error_type: "OutOfMemory", message: "")
    }
    rep := self.Transact(pkt) else {
        return BridgeEvalStatus(ok: false, phase: "", error_type: "Terminated", message: "")
    }
    var off := 0
    ok := (ReadU8Buf(rep.Items(), mut off) else { 0 }) != 0
    ph := ReadStrBuf(self.a, rep.Items(), mut off) else { "" }
    et := ReadStrBuf(self.a, rep.Items(), mut off) else { "" }
    msg := ReadStrBuf(self.a, rep.Items(), mut off) else { "" }
    rep.Free(self.alloc)
    return BridgeEvalStatus(ok: ok, phase: ph, error_type: et, message: msg)
}

/// Reads `$DONE` async completion status from the spawned agent.
export AgentBridge.Test262Completion(mut self): (done: bool, failure: ?str) from self {
    var pkt := HeapList[u8].New(self.alloc)
    if !WriteU8Buf(self.alloc, mut pkt, BridgeOpTest262Comp) {
        pkt.Free(self.alloc)
        return (done: false, failure: none)
    }
    rep := self.Transact(pkt) else {
        return (done: false, failure: none)
    }
    var off := 0
    done := (ReadU8Buf(rep.Items(), mut off) else { 0 }) != 0
    has_fail := (ReadU8Buf(rep.Items(), mut off) else { 0 }) != 0
    msg := ReadStrBuf(self.a, rep.Items(), mut off) else { "" }
    rep.Free(self.alloc)
    return (done: done, failure: if has_fail { some(msg) } else { none })
}

/// Reads captured output text from the spawned agent.
export AgentBridge.Output(mut self): str from self {
    var pkt := HeapList[u8].New(self.alloc)
    if !WriteU8Buf(self.alloc, mut pkt, BridgeOpOutput) {
        pkt.Free(self.alloc)
        return ""
    }
    rep := self.Transact(pkt) else {
        return ""
    }
    var off := 0
    out := ReadStrBuf(self.a, rep.Items(), mut off) else { "" }
    rep.Free(self.alloc)
    return out
}

/// Returns `(hits, misses)` of the spawned agent's `isolated(f)` identity cache.
export AgentBridge.IsolatedCacheStats(mut self): (hits: u64, misses: u64) {
    var pkt := HeapList[u8].New(self.alloc)
    if !WriteU8Buf(self.alloc, mut pkt, BridgeOpIsolateStats) {
        pkt.Free(self.alloc)
        return (hits: 0, misses: 0)
    }
    rep := self.Transact(pkt) else { return (hits: 0, misses: 0) }
    var off := 0
    hits := ReadU64Buf(rep.Items(), mut off) else { 0 }
    misses := ReadU64Buf(rep.Items(), mut off) else { 0 }
    rep.Free(self.alloc)
    return (hits: hits, misses: misses)
}

/// Returns `(copied_string_bytes, public_refs)` recorded by `octavian:agents` `post` serialization.
export AgentBridge.PostSerializeStats(mut self): (copied_string_bytes: u64, public_refs: u64) {
    var pkt := HeapList[u8].New(self.alloc)
    if !WriteU8Buf(self.alloc, mut pkt, BridgeOpPostStats) {
        pkt.Free(self.alloc)
        return (copied_string_bytes: 0, public_refs: 0)
    }
    rep := self.Transact(pkt) else { return (copied_string_bytes: 0, public_refs: 0) }
    var off := 0
    cb := ReadU64Buf(rep.Items(), mut off) else { 0 }
    pr := ReadU64Buf(rep.Items(), mut off) else { 0 }
    rep.Free(self.alloc)
    return (copied_string_bytes: cb, public_refs: pr)
}

/// Pumps pending `octavian:agents` inbox messages and Promise microtasks until all outgoing calls, spawns, and scopes settle.
export AgentBridge.PumpAsync(mut self): bool {
    var pkt := HeapList[u8].New(self.alloc)
    if !WriteU8Buf(self.alloc, mut pkt, BridgeOpPumpAsync) {
        pkt.Free(self.alloc)
        return false
    }
    rep := self.Transact(pkt) else { return false }
    var off := 0
    ok := (ReadU8Buf(rep.Items(), mut off) else { 0 }) != 0
    rep.Free(self.alloc)
    return ok
}

/// Resolves `"octavian:agents"` via `Inside.ResolveModuleNamespace` and binds it onto global `name`.
export AgentBridge.ExposeOctAgents(mut self, global_name: str): bool {
    var pkt := HeapList[u8].New(self.alloc)
    if !WriteU8Buf(self.alloc, mut pkt, BridgeOpExposeOctAgents) || !WriteStrBuf(self.alloc, mut pkt, global_name) {
        pkt.Free(self.alloc)
        return false
    }
    rep := self.Transact(pkt) else { return false }
    var off := 0
    ok := (ReadU8Buf(rep.Items(), mut off) else { 0 }) != 0
    rep.Free(self.alloc)
    return ok
}

/// Sets this spawned agent's `SharedArrayBuffer` reservation byte budget.
export AgentBridge.SetSabBudgetLimit(mut self, lim: ?u64): bool {
    var pkt := HeapList[u8].New(self.alloc)
    has_l: u8 = if lim.IsSome() { 1 } else { 0 }
    val_l: u64 = if v := lim { v } else { 0 }
    if !WriteU8Buf(self.alloc, mut pkt, BridgeOpSetSabLimit) || !WriteU8Buf(self.alloc, mut pkt, has_l) || !WriteU64Buf(self.alloc, mut pkt, val_l) {
        pkt.Free(self.alloc)
        return false
    }
    rep := self.Transact(pkt) else { return false }
    var off := 0
    ok := (ReadU8Buf(rep.Items(), mut off) else { 0 }) != 0
    rep.Free(self.alloc)
    return ok
}

AgentBridge.Finish(mut self) {
    if !self.closed {
        var pkt := HeapList[u8].New(self.alloc)
        if WriteU8Buf(self.alloc, mut pkt, BridgeOpClose) {
            if rep := self.Transact(pkt) {
                rep.Free(self.alloc)
            }
        } else {
            pkt.Free(self.alloc)
        }
        self.closed = true
    }
    self.pipe.SignalClose()
}

RunBridgeWorker(w: mut Inside, sess: mut SpawnAgentSession, bridge_slot: int) {
    alloc := sess.sup.heap.Alloc()
    pipe := sess.sup.reg_host.BridgePipeAt(sess.sup.c_id, bridge_slot) else { return }
    defer {
        sess.SetKeepAlive(false)
        pipe.SignalClose()
    }

    for !sess.terminated && !AgentTermObserved(w) && !w.HeapLost() {
        pkt := pipe.RecvReq(sess.io) else { break }
        bytes := pkt.Items()
        var off := 0
        op := ReadU8Buf(bytes, mut off) else { 0 }

        var rep := HeapList[u8].New(alloc)
        if op == BridgeOpCanBlock {
            _ = WriteU8Buf(alloc, mut rep, if sess.CanBlock() { 1 } else { 0 })
        } else if op == BridgeOpCapturePrint {
            var ok: u8 = 1
            w.CaptureTest262Print() else { ok = 0 }
            _ = WriteU8Buf(alloc, mut rep, ok)
        } else if op == BridgeOpClearOutput {
            w.ClearOutput()
            _ = WriteU8Buf(alloc, mut rep, 1)
        } else if op == BridgeOpEval {
            name := ReadStrBuf(w.a, bytes, mut off) else { "eval.js" }
            src := ReadStrBuf(w.a, bytes, mut off) else { "" }
            if sess.BeginJob() {
                res := w.Eval(name, src) else err {
                    d := EvalErrorDetails(w, w.a, err)
                    _ = WriteU8Buf(alloc, mut rep, 0)
                    _ = WriteStrBuf(alloc, mut rep, d.phase)
                    _ = WriteStrBuf(alloc, mut rep, d.error_type)
                    _ = WriteStrBuf(alloc, mut rep, d.message)
                    _ = sess.EndJob(&*w)
                    pkt.Free(alloc)
                    _ = pipe.SendRep(rep)
                    continue
                }
                sess.SetResult(res)
                _ = sess.EndJob(&*w)
                _ = WriteU8Buf(alloc, mut rep, 1)
                _ = WriteStrBuf(alloc, mut rep, "")
                _ = WriteStrBuf(alloc, mut rep, "")
                _ = WriteStrBuf(alloc, mut rep, "")
            } else {
                _ = WriteU8Buf(alloc, mut rep, 0)
                _ = WriteStrBuf(alloc, mut rep, "")
                _ = WriteStrBuf(alloc, mut rep, "Terminated")
                _ = WriteStrBuf(alloc, mut rep, "")
            }
        } else if op == BridgeOpMicrotask {
            if sess.BeginJob() {
                w.MicrotaskCheckpoint() else err {
                    d := EvalErrorDetails(w, w.a, err)
                    _ = WriteU8Buf(alloc, mut rep, 0)
                    _ = WriteStrBuf(alloc, mut rep, d.phase)
                    _ = WriteStrBuf(alloc, mut rep, d.error_type)
                    _ = WriteStrBuf(alloc, mut rep, d.message)
                    _ = sess.EndJob(&*w)
                    pkt.Free(alloc)
                    _ = pipe.SendRep(rep)
                    continue
                }
                _ = sess.EndJob(&*w)
                _ = WriteU8Buf(alloc, mut rep, 1)
                _ = WriteStrBuf(alloc, mut rep, "")
                _ = WriteStrBuf(alloc, mut rep, "")
                _ = WriteStrBuf(alloc, mut rep, "")
            } else {
                _ = WriteU8Buf(alloc, mut rep, 0)
                _ = WriteStrBuf(alloc, mut rep, "")
                _ = WriteStrBuf(alloc, mut rep, "Terminated")
                _ = WriteStrBuf(alloc, mut rep, "")
            }
        } else if op == BridgeOpTest262Comp {
            comp := w.Test262Completion(w.a) else { (done: false, failure: none) }
            _ = WriteU8Buf(alloc, mut rep, if comp.done { 1 } else { 0 })
            if f := comp.failure {
                _ = WriteU8Buf(alloc, mut rep, 1)
                _ = WriteStrBuf(alloc, mut rep, f)
            } else {
                _ = WriteU8Buf(alloc, mut rep, 0)
                _ = WriteStrBuf(alloc, mut rep, "")
            }
        } else if op == BridgeOpOutput {
            out_s := w.OutputText(w.a) else { "" }
            _ = WriteStrBuf(alloc, mut rep, out_s)
        } else if op == BridgeOpIsolateStats {
            st := w.IsolatedCacheStats()
            _ = WriteU64Buf(alloc, mut rep, st.hits)
            _ = WriteU64Buf(alloc, mut rep, st.misses)
        } else if op == BridgeOpPostStats {
            st := w.PostSerializeStats()
            _ = WriteU64Buf(alloc, mut rep, st.copied_string_bytes)
            _ = WriteU64Buf(alloc, mut rep, st.public_refs)
        } else if op == BridgeOpPumpAsync {
            hooks_br := agents.SchedulerHooks.Default()
            for !sess.terminated && !AgentTermObserved(w) && !w.HeapLost() {
                _ = sess.DrainInbox(w)
                if sess.BeginJob() {
                    w.MicrotaskCheckpoint() else {}
                    _ = sess.EndJob(&*w)
                }
                if !w.env.jobs.HasPendingAsyncWork() || sess.terminated || AgentTermObserved(w) || w.HeapLost() {
                    break
                }
                if ib := sess.sup.inboxes {
                    if inb := ib.InboxAt(sess.id.slot) {
                        if inb.PendingCount() > 0 {
                            continue
                        }
                    }
                }
                _ = sess.slot.SetIdle()
                pres := hooks_br.park_fn(hooks_br.ctx, sess.slot.ParkWaker(), none)
                if pres == agents.ParkResult.Cancelled || AgentTermObserved(w) {
                    sess.terminated = true
                    break
                }
            }
            _ = WriteU8Buf(alloc, mut rep, if sess.terminated { 0 } else { 1 })
        } else if op == BridgeOpExposeOctAgents {
            gname := ReadStrBuf(w.a, bytes, mut off) else { "OctAgents" }
            var ok: u8 = 0
            if sess.BeginJob() {
                ns := w.ImportModule("octavian:agents") else { word.Exc }
                if !word.IsSentinel(ns) {
                    w.DefineGlobalValue(gname, ns) else {}
                    ok = 1
                }
                _ = sess.EndJob(&*w)
            }
            _ = WriteU8Buf(alloc, mut rep, ok)
        } else if op == BridgeOpSetSabLimit {
            has_l := (ReadU8Buf(bytes, mut off) else { 0 }) != 0
            val_l := ReadU64Buf(bytes, mut off) else { 0 }
            w.SetSabBudgetLimit(if has_l { some(val_l) } else { none })
            _ = WriteU8Buf(alloc, mut rep, 1)
        } else if op == BridgeOpClose {
            _ = WriteU8Buf(alloc, mut rep, 1)
            pkt.Free(alloc)
            _ = pipe.SendRep(rep)
            sess.terminated = true
            break
        }
        pkt.Free(alloc)
        if !pipe.SendRep(rep) {
            break
        }
        _ = sess.DrainInbox(w)
    }
}

/// Runs `body(mut bridge, mut ctx)` with typed caller context `C` (need not be `Send`, matching `Cluster.Enter[C]`)
/// backed by a live spawned agent inside `ClusterSupervisorMain` (`06 2`).
export Cluster.RunAgentWith[C](
    mut self,
    e: &Engine,
    a: &Arena,
    opts: AgentSpawnOptions,
    ctx: mut C,
    body: fn(mut AgentBridge, mut C): void,
): EngineError!?AgentExitEntry {
    h := e.ProcessHeap() else { fail Unsupported }
    alloc := h.Alloc()
    try self.EnsureSupervisor(e)
    mb := e.MailboxOf(self.c_id) else { fail Unsupported }

    bslot := mb.AcquireBridgeSlot(e.Io())
    if bslot < 0 {
        fail Unsupported
    }
    defer mb.ReleaseBridgeSlot(bslot)

    pipe := e.BridgePipeAt(self.c_id, bslot) else { fail Unsupported }
    pipe.Reset(alloc)

    var spawn_opts := opts
    spawn_opts.keep_alive = true
    sreq := SupervisorSpawnReq(
        req_id: 0,
        opts: spawn_opts,
        arg: 0,
        body: none,
        eval_off: 0,
        eval_len: 0,
        use_eval: false,
        bridge_slot: bslot,
        eval_mode: SpawnModeBridge,
        snap_id: 0,
    )
    id := mb.SendSpawnAndWait(e.Io(), sreq) else { fail Unsupported }
    ag := Agent(id: id, marker: Cell.New(0))

    var bridge := AgentBridge(
        e: e,
        a: a,
        c_id: self.c_id,
        mb: mb,
        pipe: pipe,
        alloc: alloc,
        bslot: bslot,
        closed: false,
    )
    body(mut bridge, ctx)
    bridge.Finish()

    // Ensure worker exits promptly if body closed, panicked out of protocol, or ignored close.
    pipe.SignalClose()
    _ = ag.Terminate(e)
    ex := ag.Wait(e, e.Io()) else {
        ag.Wait(e, e.Io().NoCancel()) else { none }
    }
    ag.Close()
    pipe.Reset(alloc)
    return ex
}
