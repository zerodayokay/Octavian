// Why: multi-agent execution needs shared lifecycle enums, agent identity handles, trace sinks, stress flags, and per-agent record state.
// What: ProcessHeap, Layer, AgentTrace* constants, AgentTraceEntry, AgentTraceSink, EmitAgentTraceEvent, DefaultQueueLimit, StressAgents* flags, AgentRecordPoisonMagic, AgentState, WaitStatus, ParkResult, JobStatus, ExitReason, ExitRecord, AgentId, and AgentRecord.
// How: keeps all agent state Io-free via SchedulerHooks and backs AgentTraceSink with a spin-guarded lazily grown TrustedTable.

import exec_rt = runtime
import oct_base.sync
import oct_heap.cx
import oct_heap.shared_mem
import oct_heap.trace
import oct_platform.mpsc
import oct_platform.native
import oct_platform.vm
import std.atomic

/// Re-export of prelude process `Heap` for layers that alias `Heap` (`octavian.Heap`).
export type ProcessHeap = Heap

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + exec_rt.Layer() + sync.Layer() + shared_mem.Layer() + mpsc.Layer() + cx.Layer() + native.Layer() + trace.Layer()
}

/// Trace event kinds for the `agent` trace category.
export const AgentTraceSpawn: u32 = 1
/// Agent teardown/end trace event kind.
export const AgentTraceEnd: u32 = 2
/// Agent park trace event kind.
export const AgentTracePark: u32 = 3
/// Agent wake trace event kind.
export const AgentTraceWake: u32 = 4

/// In-memory cluster-observable `agent` trace event.
export struct AgentTraceEntry {
    export slot: u32
    export signifier: u64
    export kind: u32
    export detail: u32
}

const EmptyTraceEntry: AgentTraceEntry = AgentTraceEntry(slot: 0, signifier: 0, kind: 0, detail: 0)
const TraceSinkInitCapacity: u32 = 256
const TraceSinkMaxCapacity: u32 = 65536

linear struct TraceRing {
    trace_tbl: ?vm.TrustedTable[AgentTraceEntry]
    ready: bool
    len: u32
}

/// Thread-safe `Share` trace sink capturing `agent` trace events (`spawn`, `end`, ...) alongside `oct_heap.trace`.
/// Backed by a lazily committed, dynamically growable `vm.TrustedTable` (`256 .. 65,536`).
export linear mut view struct AgentTraceSink {
    // lock AgentTraceSink ring lock
    ring: atomic.Spin[TraceRing]
}

/// Constructs an empty `AgentTraceSink` (`0` allocations until first `Record`, `Send + Share`).
export AgentTraceSink.New(a: &Arena): AgentTraceSink {
    _ = a
    return AgentTraceSink(
        ring: atomic.Spin[TraceRing].New(TraceRing(trace_tbl: none, ready: false, len: 0)),
    )
}

/// Releases the underlying dynamic trace table if allocated.
export AgentTraceSink.Close(self) {
    AgentTraceSink(ring) := self
    TraceRing(trace_tbl, ready: _, len: _) := ring.Into()
    if tbl := trace_tbl {
        tbl.Release()
    }
}

/// Records an `agent` trace event in `self`, growing the backing table dynamically past `256` entries.
export AgentTraceSink.Record(&self, entry: AgentTraceEntry) {
    var g := self.ring.Lock()
    if !g.Ref().ready {
        tbl := vm.TrustedTable[AgentTraceEntry].New(TraceSinkMaxCapacity, TraceSinkInitCapacity, EmptyTraceEntry) else {
            g.Unlock()
            return
        }
        var fresh: ?vm.TrustedTable[AgentTraceEntry] = some(tbl)
        Swap(mut g.Mut().trace_tbl, mut fresh)
        g.Mut().ready = true
        if prev := fresh {
            prev.Release()
        }
    }
    idx := g.Ref().len
    if tbl := &g.Ref().trace_tbl {
        cap_n := tbl.CommittedLen()
        if idx >= cap_n {
            _ = tbl.GrowZeroed() else {
                g.Unlock()
                return
            }
        }
        if tbl.Set(idx, entry) {
            g.Mut().len = idx +% 1
        }
    }
    g.Unlock()
}

/// Copies all recorded trace events into a caller-supplied list.
export AgentTraceSink.CopyTo(&self, out: mut List[AgentTraceEntry]): OutOfMemory!void {
    var g := self.ring.Lock()
    n := g.Ref().len
    if tbl := &g.Ref().trace_tbl {
        var i: u32 = 0
        for i < n {
            out.Push(tbl.Get(i)) else err {
                g.Unlock()
                fail err
            }
            i = i +% 1
        }
    }
    g.Unlock()
}

/// Returns total number of recorded `agent` trace events in `self`.
export AgentTraceSink.Len(&self): int {
    var g := self.ring.Lock()
    n := Cast[int](g.Ref().len)
    g.Unlock()
    return n
}

/// Encodes `ExitReason` into a `u32` detail code for `AgentTraceEnd`.
export ExitReasonCode(r: ExitReason): u32 {
    return match r {
        .Returned { 0 }
        .Terminated { 1 }
        .Deadline { 2 }
        .Memory { 3 }
        .Host { 4 }
    }
}

/// Emits an `agent` trace event to both `oct_heap.trace` (`--crash-record` ring) and optional cluster `sink`.
export EmitAgentTraceEvent(sink: ?&AgentTraceSink, id: AgentId, kind: u32, detail: u32) {
    trace.RecordAgentTraceEvent(id.slot, kind, detail)
    if s := sink {
        s.Record(AgentTraceEntry(slot: id.slot, signifier: id.signifier, kind: kind, detail: detail))
    }
}

/// Default per-agent inbox queue limit in bytes (64 MiB).
export const DefaultQueueLimit: u64 = 67_108_864

/// Stress bit in Cx.stress: yield at every interrupt poll.
export const StressAgentsA21: u32 = 1 << 2

/// Stress bit in Cx.stress: store a spurious wake permit before every park.
export const StressAgentsA22: u32 = 1 << 3

/// Stress bit in Cx.stress: inject cross-thread handle/users/exchange delays and poison freed agent records.
export const StressAgentsA24: u32 = 1 << 22

/// Stress bit in Cx.stress: yield between wait preparation and parking in `Atomics.wait`.
export const StressAgentsA40: u32 = 1 << 23

/// Poison sentinel written into freed `AgentRecord`s under `StressAgentsA24`.
export const AgentRecordPoisonMagic: u64 = 0xDEAD_A240_5015_0400

/// Single-agent lifecycle state stored in the low 8 bits of AgentSlot.state.
export enum AgentState {
    /// Slot unused and available for reuse.
    Free
    /// Spawned: initializing realm and root module.
    Starting
    /// Event loop parked waiting for a job or interrupt (scannable by helper).
    Idle
    /// Actively executing a job or runnable after a yield.
    Running
    /// Parked inside a job (Atomics.wait, Mutex, Condition, debugger pause; scannable by helper).
    Blocked
    /// TERM observed; teardown in progress.
    Terminating
    /// Teardown finished; exit record published.
    Dead
    /// Waiting for two watchdog scans before returning to Free.
    Reaped
}

/// Wait ticket status stored in the low 32 bits of AgentSlot.wait.
export enum WaitStatus {
    /// No active wait.
    None
    /// Agent is parked waiting for notification or timeout.
    Waiting
    /// Notified by Atomics.notify / condition signal.
    Ok
    /// Notified before park (`not-equal` or cancelled).
    Retry
}

/// Result of AgentLoop.Park.
export enum ParkResult {
    /// Waker was signalled before the deadline.
    Woken
    /// Earliest timer deadline expired.
    TimedOut
    /// Enclosing Io scope was cancelled.
    Cancelled
}

/// Result of running one job or interrupt poll in the event loop.
export enum JobStatus {
    /// Job completed normally; continue event loop.
    Continue
    /// Soft error or catchable exception left pending on the job.
    Exc
    /// TERM interrupt observed; unwind immediately and enter teardown.
    Term
}

/// Reason an agent finished execution.
export enum ExitReason {
    /// All queues, timers, and pending work drained naturally.
    Returned
    /// Terminated via InterruptTermBit / Agent.terminate.
    Terminated
    /// Hard deadline expired on the watchdog.
    Deadline
    /// Memory limit exhausted.
    Memory
    /// Host closed or cancelled the agent.
    Host
}

/// Immutable exit summary returned by AgentLoop.Run at teardown completion.
export struct ExitRecord {
    /// Final termination reason.
    export reason: ExitReason
    /// True if teardown step 5 released any held Atomics.Mutex locks.
    export held_locks: bool
    /// Total tasks executed before exit.
    export tasks_run: u64
    /// Total microtasks executed before exit.
    export microtasks_run: u64
    /// Total timer firings before exit.
    export timers_fired: u64
}

/// Stable 16-byte agent handle identity (`{cluster, slot, signifier}`).
export struct AgentId {
    /// Owning cluster id.
    export cluster: u32
    /// Registry slot index in `[0, 65536)`.
    export slot: u32
    /// `(generation << 16) | slot`, strictly below `2^53`.
    export signifier: u64
}

/// Constructs an AgentId from cluster id, slot index, and signifier.
export NewAgentId(cluster: u32, slot: u32, signifier: u64): AgentId {
    return AgentId(cluster: cluster, slot: slot, signifier: signifier)
}

/// Per-agent record fields for ECMA-262 9.6 Table 25 and the agent event loop.
export view struct AgentRecord {
    /// Agent identity `{cluster, slot, signifier}`.
    export id: AgentId
    /// Current lifecycle state mirrored locally by the owning agent task.
    export state: AgentState
    /// True until teardown marks the agent Dead.
    export active: bool
    /// Keeps event loop alive while empty if true (worker / C ABI / explicit keepAlive).
    export keep_alive: bool
    /// True while global `onmessage` handler keeps agent alive.
    export has_onmessage: bool
    /// ECMA-262 Table 25 `[[LittleEndian]]` (true on x86-64).
    export little_endian: bool
    /// ECMA-262 Table 25 `[[CanBlock]]`.
    export can_block: bool
    /// ECMA-262 Table 25 `[[IsLockFree1]]` (true on x86-64).
    export is_lock_free_1: bool
    /// ECMA-262 Table 25 `[[IsLockFree2]]` (true on x86-64).
    export is_lock_free_2: bool
    /// ECMA-262 Table 25 `[[IsLockFree8]]` (true on x86-64).
    export is_lock_free_8: bool
    /// ECMA-262 Table 25 `[[ModuleAsyncEvaluationCount]]`.
    export module_async_eval_count: u32
    /// Pending `Atomics.waitAsync` count keeping the agent alive.
    export pending_wait_async: u32
    /// Pending outbound `agent.call` replies keeping the agent alive.
    export pending_calls: u32
    /// Monotonic wait sequence counter for `AgentSlot.wait`.
    export wait_seq: u32
    /// Per-agent inbox queue limit in bytes (default 64 MiB).
    export queue_limit: u64
    /// Live C-frame depth guarding `YIELD` / `DEBUG` deferral.
    export c_frame_depth: u32
    /// Live caller-thread forwarding nesting depth.
    export forward_depth: u32
    /// Live restricted-hook (drop / trace) depth guarding `oct_*` calls.
    export restricted_hook_depth: u32
    /// Set by teardown when releasing held Atomics.Mutex locks.
    export held_locks: bool
    /// Io-free scheduler hooks supplied by embedder or test harness.
    export hooks: SchedulerHooks
    /// Recorded exit reason for the ExitRecord.
    export exit_reason: ExitReason
    /// Diagnostic counters for tests and stress checks.
    export poll_count: u64
    /// Total parks entered by the event loop.
    export park_count: u64
    /// Total spurious wakes injected under `StressAgentsA22`.
    export spurious_wake_count: u64
    /// Host/test scratch counter field.
    export user_data: u64
}

/// Creates an AgentRecord initialized with ECMA-262 Table 25 x86-64 defaults and `SchedulerHooks.Default()`.
export NewAgentRecord(id: AgentId): AgentRecord {
    return NewAgentRecordWithOptions(id, true, false, SchedulerHooks.Default())
}

/// Creates an AgentRecord with explicit `can_block`, `keep_alive`, and `SchedulerHooks`.
export NewAgentRecordWithOptions(
    id: AgentId,
    can_block: bool,
    keep_alive: bool,
    hooks: SchedulerHooks,
): AgentRecord {
    return AgentRecord(
        id: id,
        state: AgentState.Starting,
        active: true,
        keep_alive: keep_alive,
        has_onmessage: false,
        little_endian: true,
        can_block: can_block,
        is_lock_free_1: true,
        is_lock_free_2: true,
        is_lock_free_8: true,
        module_async_eval_count: 0,
        pending_wait_async: 0,
        pending_calls: 0,
        wait_seq: 0,
        queue_limit: DefaultQueueLimit,
        c_frame_depth: 0,
        forward_depth: 0,
        restricted_hook_depth: 0,
        held_locks: false,
        hooks: hooks,
        exit_reason: ExitReason.Returned,
        poll_count: 0,
        park_count: 0,
        spurious_wake_count: 0,
        user_data: 0,
    )
}

/// Marks the agent record as ended.
export AgentRecord.End(mut self) {
    self.active = false
    self.state = AgentState.Dead
}

/// Poisons a freed `AgentRecord` after teardown drains `users`.
/// Any later dereference of a poisoned record is caught by `IsPoisoned()`.
export AgentRecord.Poison(mut self) {
    self.active = false
    self.state = AgentState.Dead
    self.id = NewAgentId(0xFFFF_FFFF, 0xFFFF_FFFF, AgentRecordPoisonMagic)
    self.queue_limit = 0
    self.user_data = AgentRecordPoisonMagic
}

/// Returns `true` if `self` has been poisoned after agent teardown.
export AgentRecord.IsPoisoned(&self): bool {
    return self.id.signifier == AgentRecordPoisonMagic || self.user_data == AgentRecordPoisonMagic
}

/// Updates whether `keepAlive` keeps this agent running when queues are empty.
export AgentRecord.SetKeepAlive(mut self, keep_alive: bool) {
    self.keep_alive = keep_alive
}

/// Updates whether `self.onmessage` is installed on this agent.
export AgentRecord.SetHasOnMessage(mut self, has_onmessage: bool) {
    self.has_onmessage = has_onmessage
}
