// Why: agents executing blocking host functions must offload work off-carrier while remaining responsive to GC safepoints and TERM interrupts.
// What: SvcOpRunBlocking/End, BlockingStatus* codes, BlockingCallArgs, BlockingCallResult, HostFnDesc, HostFnBinding, BlockingRequest, BlockingOutcome, BlockingWorkItem, BlockingCallStatus, BlockingPipe, and AgentLoop.RunBlockingCall.
// How: communicates over lock-free Io-free MPSC request/reply queues while parking the agent in AgentState.Blocked on its slot Waker with a ticket wait word.

import exec_rt = runtime
import oct_base.sync
import oct_platform.mpsc
import std.atomic

/// Service opcode for `blocking` bound host function execution over `SvcPipe`.
export const SvcOpRunBlocking: u32 = 20
/// Service opcode ending the `Blocked` park-waker bridge after `TERM`.
export const SvcOpRunBlockingEnd: u32 = 21

/// Blocking call status: completed normally.
export const BlockingStatusOk: u32 = 0
/// Blocking call status: host function reported an error (`TypeError`).
export const BlockingStatusError: u32 = 1
/// Blocking call status: host function or transport hit a `RangeError` / allocation failure.
export const BlockingStatusRangeError: u32 = 2
/// Blocking call status: cancelled before execution (`TERM` / scope cancel).
export const BlockingStatusCanceled: u32 = 3
/// Blocking call status: requested blocking host function is not registered.
export const BlockingStatusUnsupported: u32 = 4

/// Owned argument payload passed to a `blocking` host function running on `runtime.Blocking` (`04 7.1`).
/// Only copied plain scalars, strings, and byte slices cross into the blocking child (`06 B6`).
export linear view struct BlockingCallArgs {
    export heap: &Heap
    export payload: HeapList[u8]
}

/// Constructs empty `BlockingCallArgs` backed by `h`.
export BlockingCallArgs.New(h: &Heap): BlockingCallArgs {
    return BlockingCallArgs(heap: h, payload: HeapList[u8].New(h.Alloc()))
}

/// Wraps an owned byte payload `payload` into `BlockingCallArgs`.
export BlockingCallArgs.FromList(h: &Heap, payload: HeapList[u8]): BlockingCallArgs from h, payload {
    return BlockingCallArgs(heap: h, payload: payload)
}

/// Releases the owned payload buffer in `self`.
export BlockingCallArgs.Free(self) {
    BlockingCallArgs(heap, payload) := self
    payload.Free(heap.Alloc())
}

/// Returns the allocator backing `self`'s payload buffer.
export BlockingCallArgs.Alloc(&self): &Alloc from self {
    return self.heap.Alloc()
}

/// Releases `self` when converted back cleanly via `UnwrapArgs` (`heap: &Heap, payload: HeapList[u8]`).
export UnwrapBlockingCallArgs(args: BlockingCallArgs): (heap: &Heap, payload: HeapList[u8]) from args {
    BlockingCallArgs(heap, payload) := args
    return (heap: heap, payload: payload)
}

/// Wraps a raw `SvcPipe` process heap into empty `BlockingCallArgs`.
export NewBlockingCallArgsFromPipe(pipe_heap: &Heap): BlockingCallArgs from pipe_heap {
    return BlockingCallArgs.New(pipe_heap)
}

/// Appends one byte to `self`'s payload buffer.
export BlockingCallArgs.PushU8(mut self, v: u8): bool {
    alloc := self.heap.Alloc()
    return PackU8(mut self.payload, alloc, v)
}

/// Appends a little-endian `u32` to `self`'s payload buffer.
export BlockingCallArgs.PushU32(mut self, v: u32): bool {
    alloc := self.heap.Alloc()
    return PackU32(mut self.payload, alloc, v)
}

/// Appends a little-endian `u64` to `self`'s payload buffer.
export BlockingCallArgs.PushU64(mut self, v: u64): bool {
    alloc := self.heap.Alloc()
    return PackU64(mut self.payload, alloc, v)
}

/// Appends a length-prefixed byte slice to `self`'s payload buffer.
export BlockingCallArgs.PushBytes(mut self, data: []u8): bool {
    alloc := self.heap.Alloc()
    return PackBytes(mut self.payload, alloc, data)
}

/// Allocates a `BlockingCallResult` copying `v` into `h`'s process heap without retaining a loan on `v`.
export PackBlockingStrResult(h: &Heap, v: str): BlockingCallResult from h {
    var out := HeapList[u8].New(h.Alloc())
    if !PackBytes(mut out, h.Alloc(), v.AsBytes()) {
        out.Free(h.Alloc())
        return BlockingCallResult.Fail(h, BlockingStatusRangeError, HeapList[u8].New(h.Alloc()))
    }
    return BlockingCallResult.Ok(h, out)
}

/// Allocates a `BlockingCallResult` copying `v` into `h`'s process heap without retaining a loan on `v`.
export PackBlockingBytesResult(h: &Heap, v: []u8): BlockingCallResult from h {
    var out := HeapList[u8].New(h.Alloc())
    if !PackBytes(mut out, h.Alloc(), v) {
        out.Free(h.Alloc())
        return BlockingCallResult.Fail(h, BlockingStatusRangeError, HeapList[u8].New(h.Alloc()))
    }
    return BlockingCallResult.Ok(h, out)
}

/// Process-heap pointer type used by `BlockingCallArgs` / `BlockingCallResult`.
export type BlockingHeapPtr = &Heap

/// Owned result produced by a `blocking` host function executing inside `runtime.Blocking` (`04 7.1`).
export linear view struct BlockingCallResult {
    export heap: &Heap
    export ok: bool
    export status: u32
    export payload: HeapList[u8]
}

/// Constructs a successful `BlockingCallResult` carrying encoded return bytes `payload`.
export BlockingCallResult.Ok(h: &Heap, payload: HeapList[u8]): BlockingCallResult from h, payload {
    return BlockingCallResult(heap: h, ok: true, status: BlockingStatusOk, payload: payload)
}

/// Constructs a successful `BlockingCallResult` with an empty payload (e.g., `void` return).
export BlockingCallResult.OkEmpty(h: &Heap): BlockingCallResult {
    return BlockingCallResult(heap: h, ok: true, status: BlockingStatusOk, payload: HeapList[u8].New(h.Alloc()))
}

/// Constructs a failed `BlockingCallResult` carrying `status` and optional error message bytes.
export BlockingCallResult.Fail(h: &Heap, status: u32, payload: HeapList[u8]): BlockingCallResult from h, payload {
    return BlockingCallResult(heap: h, ok: false, status: status, payload: payload)
}

/// Releases the owned payload buffer in `self`.
export BlockingCallResult.Free(self) {
    BlockingCallResult(heap, ok: _, status: _, payload) := self
    payload.Free(heap.Alloc())
}

/// Plain `Send` function pointer executed off-carrier inside `runtime.Blocking`.
export type BlockingWorkFn = fn(BlockingCallArgs): BlockingCallResult
/// Re-exported `runtime.Env` for `gen octavian.BindBlocking(...)` wrappers.
export type BlockingNativeEnv = exec_rt.Env
/// Re-exported zero-`VmStack` fast host trampoline.
export type HostFastFn = exec_rt.HostFastFn

/// Descriptor emitted for a bound Mk host function.
export struct HostFnDesc {
    export name: str
    export arity: u32
    export may_throw: bool
    export may_collect: bool
    export may_run_script: bool
    export fast_ok: bool
    export blocking: bool
}

/// Registered host function entry pairing its descriptor metadata, JS slow native wrapper, optional direct
/// Helios fast-call trampoline, and optional blocking worker.
/// Fixed-width inline name bytes keep `HostFnBinding` plain `Send + Share` with zero external loans.
export struct HostFnBinding {
    export name_bytes: [64]u8
    export name_len: u8
    export arity: u32
    export blocking: bool
    export may_throw: bool
    export may_collect: bool
    export may_run_script: bool
    export fast_ok: bool
    export arg_guards: u64
    export slow: exec_rt.NativeFn
    export fast_call: ?HostFastFn
    export blocking_work: ?BlockingWorkFn
}

/// Constructs a `HostFnDesc` for a `blocking` bound host function (`06 B6`).
export MakeBlockingHostFnDesc(name: str, arity: u32): HostFnDesc {
    return HostFnDesc(
        name: name,
        arity: arity,
        may_throw: false,
        may_collect: true,
        may_run_script: false,
        fast_ok: false,
        blocking: true,
    )
}

/// Constructs a `HostFnBinding` pairing `desc`, `slow`, and `work`.
export MakeBlockingHostFnBinding(desc: HostFnDesc, slow: exec_rt.NativeFn, work: BlockingWorkFn): HostFnBinding {
    var name_bytes: [64]u8 = [0; 64]
    nb := desc.name.AsBytes()
    n := if nb.Len() > 64 { 64 } else { nb.Len() }
    for i in 0..n {
        name_bytes[i] = nb[i]
    }
    return HostFnBinding(
        name_bytes: name_bytes,
        name_len: Trunc[u8](n),
        arity: desc.arity,
        blocking: desc.blocking,
        may_throw: desc.may_throw,
        may_collect: desc.may_collect,
        may_run_script: desc.may_run_script,
        fast_ok: false,
        arg_guards: 0,
        slow: slow,
        fast_call: none,
        blocking_work: some(work),
    )
}

/// Synchronous host function binding pairing its descriptor (`fast_ok`, `may_throw`, `may_collect`,
/// `may_run_script`), its JS slow native entry, and optional Helios fast-call metadata (`06 B6`, `O13`).
export struct SyncHostFnBinding {
    export desc: HostFnDesc
    export slow: exec_rt.NativeFn
    export has_fast: bool
    export arg_guards: u64
    export fast_call: ?HostFastFn
}

/// Converts `self` to a `HostFnBinding` suitable for `Cluster.RegisterHostFunction` or `Inside.DefineHostFunction`.
export SyncHostFnBinding.ToBinding(&self): HostFnBinding {
    return MakeSyncHostFnBindingFast(self.desc, self.slow, self.fast_call, self.arg_guards)
}

/// Constructs a plain `HostFnBinding` for a synchronous host function carrying an optional direct Helios fast-call
/// trampoline and per-argument tag guard mask.
export MakeSyncHostFnBindingFast(
    desc: HostFnDesc,
    slow: exec_rt.NativeFn,
    fast_call: ?HostFastFn,
    arg_guards: u64,
): HostFnBinding {
    var name_bytes: [64]u8 = [0; 64]
    nb := desc.name.AsBytes()
    n := if nb.Len() > 64 { 64 } else { nb.Len() }
    for i in 0..n {
        name_bytes[i] = nb[i]
    }
    has_fast_call := if fc := fast_call {
        _ = fc
        true
    } else {
        false
    }
    return HostFnBinding(
        name_bytes: name_bytes,
        name_len: Trunc[u8](n),
        arity: desc.arity,
        blocking: false,
        may_throw: desc.may_throw,
        may_collect: desc.may_collect,
        may_run_script: desc.may_run_script,
        fast_ok: desc.fast_ok || has_fast_call,
        arg_guards: arg_guards,
        slow: slow,
        fast_call: fast_call,
        blocking_work: none,
    )
}

/// Constructs a plain `HostFnBinding` for a synchronous host function (`blocking: false`, `blocking_work: none`).
export MakeSyncHostFnBindingRaw(desc: HostFnDesc, slow: exec_rt.NativeFn): HostFnBinding {
    return MakeSyncHostFnBindingFast(desc, slow, none, 0)
}

/// Optional GC safepoint callback invoked while parked in `AgentState.Blocked`.
export type BlockingParkGcHook = fn(uint): bool

/// Linear request packet enqueued to the agent's blocking dispatcher task inside `agent_scope` (`04 7.1`).
export linear struct BlockingRequest {
    export heap: &Heap
    export ticket: u32
    export work: BlockingWorkFn
    export args: BlockingCallArgs
}

/// Releases a `BlockingRequest` without running it (e.g. on queue shutdown or `Canceled` before start).
export BlockingRequest.Free(self) {
    BlockingRequest(heap: _, ticket: _, work: _, args) := self
    args.Free()
}

DropBlockingRequest(req: BlockingRequest) {
    req.Free()
}

/// Linear completion packet returned from the `runtime.Blocking` child back to the agent (`04 7.1`).
export linear struct BlockingOutcome {
    export heap: &Heap
    export ticket: u32
    export res: BlockingCallResult
}

/// Releases a `BlockingOutcome`.
export BlockingOutcome.Free(self) {
    BlockingOutcome(heap: _, ticket: _, res) := self
    res.Free()
}

DropBlockingOutcome(out: BlockingOutcome) {
    out.Free()
}

/// Executes `req.work(req.args)` inside `runtime.Blocking` and packs the `BlockingOutcome`.
export ExecuteBlockingRequest(req: BlockingRequest): BlockingOutcome {
    BlockingRequest(heap, ticket, work, args) := req
    res := work(args)
    return BlockingOutcome(heap: heap, ticket: ticket, res: res)
}

/// Same-type wrapper consumed and returned by `std.runtime.Blocking[BlockingWorkItem]`.
export linear struct BlockingWorkItem {
    export req: ?BlockingRequest
    export out: ?BlockingOutcome
}

/// Wraps a `BlockingRequest` for `std.runtime.Blocking`.
export BlockingWorkItem.FromRequest(req: BlockingRequest): BlockingWorkItem {
    return BlockingWorkItem(req: some(req), out: none)
}

/// Releases any unconsumed request or outcome stored inside `self`.
export BlockingWorkItem.Free(self) {
    BlockingWorkItem(req, out) := self
    if r := req {
        r.Free()
    }
    if o := out {
        o.Free()
    }
}

/// Runs `req` on the `runtime.Blocking` pool thread and stores its `BlockingOutcome`.
export RunBlockingWorkItem(item: BlockingWorkItem): BlockingWorkItem {
    BlockingWorkItem(req, out) := item
    if o := out {
        o.Free()
    }
    if r := req {
        res := ExecuteBlockingRequest(r)
        return BlockingWorkItem(req: none, out: some(res))
    }
    return BlockingWorkItem(req: none, out: none)
}

/// Overall disposition of `AgentLoop.RunBlockingCall`.
export enum BlockingCallStatus {
    /// Blocking work completed and `outcome` holds its reply.
    Ok
    /// Agent has `[[CanBlock]]` false; refused before launching child work.
    RefusedCanBlock
    /// Pipe closed or park scope cancelled before completion.
    Cancelled
    /// `TERM` interrupt observed while parked; child runs to completion in teardown step 12.
    Terminated
}

/// Lock-free Io-free channel pair connecting an agent's blocking park loop to its `agent_scope` `runtime.Blocking`
/// dispatcher.
export linear view struct BlockingPipe {
    heap: &Heap
    export req_q: mpsc.Queue[BlockingRequest]
    export rep_q: mpsc.Queue[BlockingOutcome]
    export req_seq: atomic.Atomic[u32]
    export rep_seq: atomic.Atomic[u32]
    export closed: atomic.Atomic[u32]
    next_ticket: atomic.Atomic[u32]
    export started_count: atomic.Atomic[u64]
    export completed_count: atomic.Atomic[u64]
}

/// Allocates a `BlockingPipe` backed by process heap `h`.
export BlockingPipe.New(h: &Heap): OutOfMemory!BlockingPipe {
    var rq := try mpsc.Queue[BlockingRequest].New(h)
    onerr rq.CloseEach(DropBlockingRequest)
    var pq := try mpsc.Queue[BlockingOutcome].New(h)
    return BlockingPipe(
        heap: h,
        req_q: rq,
        rep_q: pq,
        req_seq: atomic.Atomic[u32].New(0),
        rep_seq: atomic.Atomic[u32].New(0),
        closed: atomic.Atomic[u32].New(0),
        next_ticket: atomic.Atomic[u32].New(1),
        started_count: atomic.Atomic[u64].New(0),
        completed_count: atomic.Atomic[u64].New(0),
    )
}

/// Allocates a unique nonzero wait sequence ticket for an in-flight blocking call.
export BlockingPipe.AllocTicket(&self): u32 {
    for {
        // acq_rel; pairs with FetchAdd in BlockingPipe.AllocTicket across callers
        v := self.next_ticket.FetchAdd(1, atomic.AcqRel)
        if v != 0 {
            return v
        }
    }
}

/// Borrows the process `Heap` backing `self`.
export BlockingPipe.HeapPtr(&self): &Heap from self {
    return self.heap
}

/// Enqueues `req` for execution by the `agent_scope` blocking dispatcher and wakes `req_seq`.
export BlockingPipe.PushReq(&self, req: BlockingRequest): bool {
    // acquire; pairs with RequestClose's Release store
    if self.closed.Load(atomic.Acquire) != 0 {
        req.Free()
        return false
    }
    self.req_q.Push(req) else {
        req.Free()
        return false
    }
    // acq_rel; pairs with Acquire load in blocking dispatcher
    _ = self.req_seq.FetchAdd(1, atomic.AcqRel)
    self.req_seq.Wake(true)
    return true
}

/// Enqueues `rep` for the waiting agent and wakes `rep_seq`.
export BlockingPipe.PushRep(&self, rep: BlockingOutcome): bool {
    self.rep_q.Push(rep) else {
        rep.Free()
        return false
    }
    // acq_rel; pairs with Acquire load in waiting agent
    _ = self.rep_seq.FetchAdd(1, atomic.AcqRel)
    self.rep_seq.Wake(true)
    return true
}

/// Marks the blocking pipe closed and wakes both request and reply waiters.
export BlockingPipe.RequestClose(&self) {
    // release; pairs with Acquire loads on closed
    self.closed.Store(1, atomic.Release)
    // acq_rel; pairs with Acquire req_seq loads in blocking dispatcher before Wait
    _ = self.req_seq.FetchAdd(1, atomic.AcqRel)
    self.req_seq.Wake(true)
    // acq_rel; pairs with Acquire rep_seq loads in waiting agent before Wait
    _ = self.rep_seq.FetchAdd(1, atomic.AcqRel)
    self.rep_seq.Wake(true)
}

/// Drains and closes `self` after both `agent_scope` and agent teardown have finished (`04 17 step 12`).
export BlockingPipe.Close(self) {
    self.RequestClose()
    BlockingPipe(heap: _, req_q, rep_q, req_seq: _, rep_seq: _, closed: _, next_ticket: _, started_count: _, completed_count: _) := self
    req_q.CloseEach(DropBlockingRequest)
    rep_q.CloseEach(DropBlockingOutcome)
}

/// Appends one byte to `buf`.
export PackU8(buf: mut HeapList[u8], alloc: &Alloc, v: u8): bool {
    buf.Push(alloc, v) else { return false }
    return true
}

/// Appends `v` in little-endian 32-bit order to `buf`.
export PackU32(buf: mut HeapList[u8], alloc: &Alloc, v: u32): bool {
    if !PackU8(buf, alloc, Trunc[u8](v & 0xFF)) { return false }
    if !PackU8(buf, alloc, Trunc[u8]((v >> 8) & 0xFF)) { return false }
    if !PackU8(buf, alloc, Trunc[u8]((v >> 16) & 0xFF)) { return false }
    return PackU8(buf, alloc, Trunc[u8]((v >> 24) & 0xFF))
}

/// Appends `v` in little-endian 64-bit order to `buf`.
export PackU64(buf: mut HeapList[u8], alloc: &Alloc, v: u64): bool {
    if !PackU32(buf, alloc, Trunc[u32](v & 0xFFFF_FFFF)) { return false }
    return PackU32(buf, alloc, Trunc[u32](v >> 32))
}

/// Appends a length-prefixed slice of bytes to `buf`.
export PackBytes(buf: mut HeapList[u8], alloc: &Alloc, data: []u8): bool {
    if Cast[u64](data.Len()) > 0xFFFF_FFFF {
        return false
    }
    if !PackU32(buf, alloc, Trunc[u32](data.Len())) {
        return false
    }
    for b in data {
        buf.Push(alloc, b) else { return false }
    }
    return true
}

/// Reads one byte from `data` advancing `*off`.
export UnpackU8(data: []u8, off: mut int): ?u8 {
    cur := *off
    if cur < 0 || cur >= data.Len() {
        return none
    }
    v := data[cur]
    *off = cur + 1
    return some(v)
}

/// Reads a little-endian `u32` from `data` advancing `*off`.
export UnpackU32(data: []u8, off: mut int): ?u32 {
    cur := *off
    if cur < 0 || data.Len() - cur < 4 {
        return none
    }
    b0 := u32(data[cur])
    b1 := u32(data[cur + 1]) << 8
    b2 := u32(data[cur + 2]) << 16
    b3 := u32(data[cur + 3]) << 24
    *off = cur + 4
    return some(b0 | b1 | b2 | b3)
}

/// Reads a little-endian `u64` from `data` advancing `*off`.
export UnpackU64(data: []u8, off: mut int): ?u64 {
    lo := UnpackU32(data, off) else { return none }
    hi := UnpackU32(data, off) else { return none }
    return some(u64(lo) | (u64(hi) << 32))
}

/// Reads a length-prefixed byte slice view into `data` advancing `*off`.
export UnpackBytes(data: []u8, off: mut int): ?[]u8 from data {
    n := UnpackU32(data, off) else { return none }
    cur := *off
    n_int := Cast[int](n)
    if cur < 0 || n_int > data.Len() - cur {
        return none
    }
    end := cur + n_int
    *off = end
    return some(data[cur..end])
}

// Handles interrupt bits while an agent is parked in `AgentState.Blocked` (`04 7.1`, `15.3` step 4, `16.1`).
// Acts on `GC` without permanently leaving `Blocked`, and breaks immediately on `TERM` (`03 4.1.6`).
AgentLoop.HandleBlockingParkInterrupts(mut self, gc_hook: ?BlockingParkGcHook, gc_ctx: uint): JobStatus {
    self.rec.poll_count += 1
    if (self.ag.Cx().stress & StressAgentsA21) != 0 {
        self.YieldTurn()
    }
    if self.Terminated() {
        self.MarkTerminated()
        return JobStatus.Term
    }
    if !self.AnyPending() {
        return JobStatus.Continue
    }
    var s := sync.EngineSync.New()
    d := Dispose(self.ag.Take(mut s), PollSite.Idle, self.rec.c_frame_depth > 0)
    if d.term || self.Terminated() {
        self.MarkTerminated()
        return JobStatus.Term
    }
    if (d.act & InterruptGcBit) != 0 {
        if hook := gc_hook {
            _ = hook(gc_ctx)
        }
    }
    if d.deferred != 0 {
        _ = self.ag.Defer(mut s, d.deferred)
    }
    return JobStatus.Continue
}

// Pops the matching `BlockingOutcome` for `ticket` from `pipe.rep_q` after `CompleteWait` succeeded.
AgentLoop.TakeMatchingOutcome(mut self, pipe: &BlockingPipe, ticket: u32): ?BlockingOutcome from pipe {
    var in_prog_spins := 0
    for {
        match pipe.rep_q.Pop() {
            .Item(val: out) {
                in_prog_spins = 0
                if out.ticket == ticket {
                    return some(out)
                }
                out.Free()
            }
            .InProgress {
                in_prog_spins += 1
                if in_prog_spins < 64 {
                    atomic.Pause()
                } else {
                    in_prog_spins = 0
                    self.YieldTurn()
                }
            }
            .Empty {
                // acquire; pairs with RequestClose's Release store
                if pipe.closed.Load(atomic.Acquire) != 0 {
                    return none
                }
                atomic.Pause()
            }
        }
    }
}

/// Runs one `blocking` host call through `pipe`:
/// checks `[[CanBlock]]`, opens `slot.wait`, moves `Running -> Blocked`, dispatches to `pipe`, invokes
/// `hooks.run_blocking_fn` if present, and parks on `slot.ParkWaker()` while answering `TERM` and `GC` (`A22`, `A25`).
export AgentLoop.RunBlockingCall(
    mut self,
    pipe: &BlockingPipe,
    work: BlockingWorkFn,
    args: BlockingCallArgs,
    gc_hook: ?BlockingParkGcHook,
    gc_ctx: uint,
): (status: BlockingCallStatus, outcome: ?BlockingOutcome) from pipe {
    if !self.rec.can_block {
        args.Free()
        return (status: BlockingCallStatus.RefusedCanBlock, outcome: none)
    }
    ticket := pipe.AllocTicket()
    self.slot.OpenWait(ticket)
    _ = self.slot.SetBlocked()
    self.rec.state = AgentState.Blocked

    req := BlockingRequest(heap: pipe.HeapPtr(), ticket: ticket, work: work, args: args)
    if !pipe.PushReq(req) {
        _ = self.TransitionToRunning()
        return (status: BlockingCallStatus.Cancelled, outcome: none)
    }
    rb := self.rec.hooks.run_blocking_fn
    _ = rb(self.rec.hooks.ctx, uint(ticket))

    var final_status := BlockingCallStatus.Ok
    var wait_ok := false
    for {
        if self.HandleBlockingParkInterrupts(gc_hook, gc_ctx) == JobStatus.Term {
            final_status = BlockingCallStatus.Terminated
            break
        }
        w := self.slot.ReadWait()
        if w.seq == ticket && w.status != WaitStatus.Waiting {
            wait_ok = w.status == WaitStatus.Ok
            if !wait_ok {
                final_status = BlockingCallStatus.Cancelled
            }
            break
        }
        pres := self.Park(none)
        if self.HandleBlockingParkInterrupts(gc_hook, gc_ctx) == JobStatus.Term {
            final_status = BlockingCallStatus.Terminated
            break
        }
        w2 := self.slot.ReadWait()
        if w2.seq == ticket && w2.status != WaitStatus.Waiting {
            wait_ok = w2.status == WaitStatus.Ok
            if !wait_ok {
                final_status = BlockingCallStatus.Cancelled
            }
            break
        }
        if pres == ParkResult.Cancelled {
            final_status = BlockingCallStatus.Cancelled
            break
        }
    }

    if final_status == BlockingCallStatus.Terminated {
        // 04 7.1 step 3: leave child running to completion inside `agent_scope`; teardown step 12 waits for it.
        return (status: BlockingCallStatus.Terminated, outcome: none)
    }
    _ = self.TransitionToRunning()
    if !wait_ok {
        return (status: final_status, outcome: none)
    }
    out := self.TakeMatchingOutcome(pipe, ticket)
    return (status: BlockingCallStatus.Ok, outcome: out)
}
