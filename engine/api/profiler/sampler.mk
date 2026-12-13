// Why: CPU profiling requires both preemptive thread sampling on Windows and cooperative safepoint sampling across platforms.
// What: MaxSampleFrames, SampleStackCopyBytes, RawFrameKind, RawFrame, RawSample, SampleTarget, SamplerCollector, SamplerStats, SamplerControl, WalkCopiedStackFrames, SamplePreemptiveOnce, PollCooperativeSample, RecordCooperativeSample, RunSamplerLoop, and BuildProfileFromCollector.
// How: leases SampleTarget atomically during thread suspension so SampleSuspendedThread never allocates or takes locks, and validates stack bounds against carrier migration.

import oct_base.bits
import oct_base.sync
import oct_exec.agents
import oct_exec.runtime
import oct_heap.trusted
import oct_object.string
import oct_platform.native
import oct_platform.vm
import std.atomic
import stdrt = std.runtime
import std.time

// Thread-suspension invariant:
// While the target carrier thread is suspended (`SuspendSampleThread` -> `ResumeSampleThread`), ONLY
// `native.SampleSuspendedThread` executes:
// - Zero heap/arena allocations;
// - Zero locks acquired;
// - Zero JS-cage reads (only register `CONTEXT` and the bounded pre-mapped live stack slice `[rsp, stack_hi)`).
// Frame walking (`vm.CodeMapLookup` + copied-slice RBP walk) and collector recording happen strictly AFTER
// `ResumeSampleThread` completes.
//
// SampleTarget lease & carrier-migration invariant:
// `SampleTarget.state` packs `(StateBound | StateSampling | gen << 2)`. `SamplePreemptiveOnce` acquires
// `StateSampling` before reading `tid`/`bounds` and holds it until `SampleSuspendedThread` has resumed the target
// thread; `Unbind` and `RefreshCurrentThread` clear `StateBound` and drain `StateSampling == 0` before leaving the
// task frame or overwriting `tid`/`bounds`, eliminating the `Unbind` TOCTOU UAF race completely while remaining
// deadlock-free (the sampler holds no lock across `SuspendThread` and always resumes before releasing `StateSampling`).

/// Maximum frames recorded per sample.
export const MaxSampleFrames: int = 48

/// Pre-allocated stack copy buffer size per sample (16 KiB).
export const SampleStackCopyBytes: int = 16384

/// Ring capacity in `SamplerCollector` (bounded memory even under 10 kHz TL4 soak runs).
const SampleRingCap: int = 128

// Packed atomic state bits on `SampleTarget.state`.
const StateBound: u64 = 1
const StateSampling: u64 = 2
const StateGenStep: u64 = 4
const StateGenMask: u64 = ~u64(3)

/// Kind of frame recorded in a `RawSample`.
export enum RawFrameKind: u8 {
    Lumen
    Jit
    Native
}

/// Compact raw frame captured during sampling before symbol/source resolution.
export struct RawFrame {
    export kind: RawFrameKind
    /// `fn_index` (Lumen) or `code_index` (Jit).
    export id: u32
    /// Bytecode offset (Lumen) or code-object PC offset (Jit).
    export pc: u32
}

const EmptyRawFrame: RawFrame = RawFrame(kind: RawFrameKind.Native, id: 0, pc: 0)

/// One captured stack sample (timestamp + up to `MaxSampleFrames` frames, innermost first).
export struct RawSample {
    export timestamp_ns: u64
    export is_preemptive: bool
    export len: int
    export frames: [48]RawFrame
}

EmptyRawSample(): RawSample {
    return RawSample(
        timestamp_ns: 0,
        is_preemptive: false,
        len: 0,
        frames: [EmptyRawFrame; 48],
    )
}

/// Active preemptive lease returned by `SampleTarget.TryAcquireSampleLease`.
struct SampleLease {
    tid: u32
    bounds: native.TaskStackBounds
    epoch: u64
}

/// Shared registration record linking one running JS agent/carrier thread to the sampler (`Share`).
/// Uses an atomic lease protocol (`state`: `StateBound | StateSampling | gen`) so `Unbind` never races an in-flight
/// preemptive suspension (zero TOCTOU) and `RefreshCurrentThread` tracks OS carrier migrations.
export mut view struct SampleTarget {
    state: atomic.Atomic[u64]
    tid: atomic.Atomic[u32]
    sample_requested: atomic.Atomic[u32]
    // Never acquired while a target thread is suspended.
    // lock The SampleTarget stack-bounds lock
    bounds: atomic.Spin[native.TaskStackBounds]
    preemptive_hits: atomic.Atomic[u64]
    cooperative_hits: atomic.Atomic[u64]
    self_thread_skips: atomic.Atomic[u64]
    migration_skips: atomic.Atomic[u64]
    migrations: atomic.Atomic[u64]
}

/// Creates an unbound `SampleTarget`.
export SampleTarget.New(): SampleTarget {
    return SampleTarget(
        state: atomic.Atomic[u64].New(0),
        tid: atomic.Atomic[u32].New(0),
        sample_requested: atomic.Atomic[u32].New(0),
        bounds: atomic.Spin[native.TaskStackBounds].New(native.TaskStackBounds.Empty()),
        preemptive_hits: atomic.Atomic[u64].New(0),
        cooperative_hits: atomic.Atomic[u64].New(0),
        self_thread_skips: atomic.Atomic[u64].New(0),
        migration_skips: atomic.Atomic[u64].New(0),
        migrations: atomic.Atomic[u64].New(0),
    )
}

// Atomically clears `StateBound`, bumps generation, and waits for any active preemptive sample lease (`StateSampling`)
// to complete before returning. Deadlock-free: sampler holds no lock across `SuspendThread` and always resumes before
// clearing `StateSampling`.
SampleTarget.ClearBoundAndDrain(&self) {
    // acquire; pairs with PublishBound and ReleaseSampleLease acq_rel CAS
    var cur := self.state.Load(atomic.Acquire)
    for {
        next := ((cur & StateGenMask) +% StateGenStep) | (cur & StateSampling)
        // acq_rel; pairs with TryAcquireSampleLease and PublishBound acq_rel CAS
        res := self.state.CompareExchange(cur, next, atomic.AcqRel, atomic.Acquire)
        if res.ok {
            break
        }
        cur = res.value
    }
    // acquire; pairs with ReleaseSampleLease acq_rel CAS
    for (self.state.Load(atomic.Acquire) & StateSampling) != 0 {
        atomic.Pause()
    }
}

// Publishes `tid` and `bounds` while `StateBound == 0` and `StateSampling == 0`, then atomically sets `StateBound`.
SampleTarget.PublishBound(&self, tid: u32, b: native.TaskStackBounds) {
    {
        var g := self.bounds.Lock()
        defer g.Unlock()
        *g.Mut() = b
    }
    // release; pairs with acquire loads in TryAcquireSampleLease and Tid
    self.tid.Store(tid, atomic.Release)
    // acquire; pairs with ClearBoundAndDrain and ReleaseSampleLease acq_rel CAS
    var cur := self.state.Load(atomic.Acquire)
    for {
        // Wait if another binder/sampler raced; set Bound with bumped generation.
        if (cur & StateSampling) != 0 {
            atomic.Pause()
            // acquire; pairs with ReleaseSampleLease acq_rel CAS
            cur = self.state.Load(atomic.Acquire)
            continue
        }
        next := ((cur & StateGenMask) +% StateGenStep) | StateBound
        // acq_rel; pairs with TryAcquireSampleLease and ClearBoundAndDrain acq_rel CAS
        res := self.state.CompareExchange(cur, next, atomic.AcqRel, atomic.Acquire)
        if res.ok {
            break
        }
        cur = res.value
    }
}

/// Records the current carrier OS TID (`CurrentThreadIdTeb`, `gs:[0x48]`) and task stack bounds when a job starts.
/// Safe to call repeatedly (drains any in-flight preemptive sample before rebinding).
export SampleTarget.BindCurrentThread(&self) {
    self.ClearBoundAndDrain()
    tid := native.CurrentThreadIdTeb()
    b := native.CaptureTaskStackBounds()
    self.PublishBound(tid, b)
}

/// Detects OS carrier migration for a bound task in O(1) (1 TEB read on the fast path, zero locks).
/// When the task has resumed on a different OS carrier thread, drains any in-flight sample on the old carrier,
/// re-captures `CurrentThreadIdTeb` and `CaptureTaskStackBounds`, updates `self`, and returns `true`.
export SampleTarget.RefreshCurrentThread(&self): bool {
    // acquire; pairs with PublishBound and ClearBoundAndDrain acq_rel CAS
    if (self.state.Load(atomic.Acquire) & StateBound) == 0 {
        return false
    }
    cur_tid := native.CurrentThreadIdTeb()
    // acquire; pairs with PublishBound and Unbind release stores
    prev_tid := self.tid.Load(atomic.Acquire)
    if cur_tid == prev_tid {
        return false
    }
    self.ClearBoundAndDrain()
    fresh_tid := native.CurrentThreadIdTeb()
    fresh_bounds := native.CaptureTaskStackBounds()
    self.PublishBound(fresh_tid, fresh_bounds)
    // acq_rel; pairs with Migrations acquire load
    _ = self.migrations.FetchAdd(1, atomic.AcqRel)
    return true
}

/// Unbinds the target carrier before the task exits its job frame, draining any in-flight preemptive sample
/// (`StateSampling == 0`) BEFORE returning so the sampler can never suspend or read a dead/exited task stack.
export SampleTarget.Unbind(&self) {
    self.ClearBoundAndDrain()
    // release; pairs with acquire load in SampleTarget.Tid
    self.tid.Store(0, atomic.Release)
    var g := self.bounds.Lock()
    *g.Mut() = native.TaskStackBounds.Empty()
    g.Unlock()
}

// Acquires an exclusive preemptive sample lease (`StateSampling`) iff currently bound and not already sampling.
// Returns `none` if unbound, busy, `tid == 0`, or targeting the caller's own OS thread.
SampleTarget.TryAcquireSampleLease(&self): ?SampleLease {
    // acquire; pairs with PublishBound and ClearBoundAndDrain acq_rel CAS
    var cur := self.state.Load(atomic.Acquire)
    for {
        if (cur & StateBound) == 0 || (cur & StateSampling) != 0 {
            return none
        }
        // acq_rel; pairs with ClearBoundAndDrain and ReleaseSampleLease acq_rel CAS
        res := self.state.CompareExchange(cur, cur | StateSampling, atomic.AcqRel, atomic.Acquire)
        if res.ok {
            break
        }
        cur = res.value
    }
    // StateSampling is now held: Unbind/RefreshCurrentThread cannot mutate tid/bounds until ReleaseSampleLease.
    // acquire; pairs with PublishBound release store
    tid := self.tid.Load(atomic.Acquire)
    if tid == 0 {
        self.ReleaseSampleLease()
        return none
    }
    if tid == native.CurrentThreadIdTeb() {
        // acq_rel; pairs with SelfThreadSkips acquire load
        _ = self.self_thread_skips.FetchAdd(1, atomic.AcqRel)
        self.ReleaseSampleLease()
        return none
    }
    bounds := self.Bounds()
    return some(SampleLease(tid: tid, bounds: bounds, epoch: cur & StateGenMask))
}

SampleTarget.ReleaseSampleLease(&self) {
    // acquire; pairs with TryAcquireSampleLease and ClearBoundAndDrain acq_rel CAS
    var cur := self.state.Load(atomic.Acquire)
    for {
        next := cur & ~StateSampling
        // acq_rel; pairs with ClearBoundAndDrain and PublishBound acquire loads
        res := self.state.CompareExchange(cur, next, atomic.AcqRel, atomic.Acquire)
        if res.ok {
            return
        }
        cur = res.value
    }
}

/// Returns the bound OS TID (`0` if unbound or Linux).
export SampleTarget.Tid(&self): u32 {
    // acquire; pairs with BindCurrentThread/Unbind release stores
    if (self.state.Load(atomic.Acquire) & StateBound) == 0 {
        return 0
    }
    // acquire; pairs with BindCurrentThread/Unbind release stores
    return self.tid.Load(atomic.Acquire)
}

/// Returns the monotonic bind/unbind/refresh generation counter.
export SampleTarget.Generation(&self): u64 {
    // acquire; pairs with ClearBoundAndDrain and PublishBound acq_rel CAS
    return self.state.Load(atomic.Acquire) >> 2
}

/// Returns a copy of the target's `TaskStackBounds` (MUST be called BEFORE `SuspendThread`, never while suspended).
export SampleTarget.Bounds(&self): native.TaskStackBounds {
    var g := self.bounds.Lock()
    b := *g.Ref()
    g.Unlock()
    return b
}

/// Marks a pending cooperative sample request.
export SampleTarget.RequestCooperativeSample(&self) {
    // release; pairs with TakeCooperativeSampleRequest
    self.sample_requested.Store(1, atomic.Release)
}

/// Atomically consumes a pending cooperative sample request.
export SampleTarget.TakeCooperativeSampleRequest(&self): bool {
    // acq_rel; pairs with RequestCooperativeSample
    return self.sample_requested.Swap(0, atomic.AcqRel) != 0
}

/// Total preemptive samples recorded against this target.
export SampleTarget.PreemptiveHits(&self): u64 {
    // acquire; pairs with SamplePreemptiveOnce AcqRel FetchAdd
    return self.preemptive_hits.Load(atomic.Acquire)
}

/// Total cooperative samples recorded against this target.
export SampleTarget.CooperativeHits(&self): u64 {
    // acquire; pairs with RecordCooperativeSample AcqRel FetchAdd
    return self.cooperative_hits.Load(atomic.Acquire)
}

/// Total preemptive skips because the sampler was on the same OS thread as the target.
export SampleTarget.SelfThreadSkips(&self): u64 {
    // acquire; pairs with TryAcquireSampleLease acq_rel FetchAdd
    return self.self_thread_skips.Load(atomic.Acquire)
}

/// Total preemptive samples discarded because the carrier thread had switched away from the target task stack.
export SampleTarget.MigrationSkips(&self): u64 {
    // acquire; pairs with SamplePreemptiveOnce acq_rel FetchAdd
    return self.migration_skips.Load(atomic.Acquire)
}

/// Total carrier TID migrations detected and refreshed by `RefreshCurrentThread`.
export SampleTarget.Migrations(&self): u64 {
    // acquire; pairs with RefreshCurrentThread acq_rel FetchAdd
    return self.migrations.Load(atomic.Acquire)
}

struct SampleRingState {
    items: [128]RawSample
    head: int
    count: int
    total_samples: u64
    dropped_samples: u64
    preemptive_samples: u64
    cooperative_samples: u64
    start_ns: u64
    end_ns: u64
}

/// Thread-safe `Share` collector storing bounded raw samples without allocating.
export mut view struct SamplerCollector {
    // lock The SamplerCollector ring lock
    ring: atomic.Spin[SampleRingState]
}

/// Creates an empty `SamplerCollector`.
export SamplerCollector.New(): SamplerCollector {
    now := native.MonotonicNowNs()
    return SamplerCollector(
        ring: atomic.Spin[SampleRingState].New(SampleRingState(
            items: [EmptyRawSample(); 128],
            head: 0,
            count: 0,
            total_samples: 0,
            dropped_samples: 0,
            preemptive_samples: 0,
            cooperative_samples: 0,
            start_ns: now,
            end_ns: now,
        )),
    )
}

/// Resets `self` for a new profiling session.
export SamplerCollector.Reset(&self) {
    now := native.MonotonicNowNs()
    var g := self.ring.Lock()
    st := g.Mut()
    st.head = 0
    st.count = 0
    st.total_samples = 0
    st.dropped_samples = 0
    st.preemptive_samples = 0
    st.cooperative_samples = 0
    st.start_ns = now
    st.end_ns = now
    g.Unlock()
}

/// Appends one raw sample (must only be called when NO target thread is suspended).
export SamplerCollector.Push(&self, sample: &RawSample) {
    var g := self.ring.Lock()
    st := g.Mut()
    idx := (st.head + st.count) % SampleRingCap
    if st.count < SampleRingCap {
        st.items[idx] = *sample
        st.count += 1
    } else {
        st.items[st.head] = *sample
        st.head = (st.head + 1) % SampleRingCap
        st.dropped_samples = st.dropped_samples +% 1
    }
    st.total_samples = st.total_samples +% 1
    if sample.is_preemptive {
        st.preemptive_samples = st.preemptive_samples +% 1
    } else {
        st.cooperative_samples = st.cooperative_samples +% 1
    }
    if sample.timestamp_ns > st.end_ns {
        st.end_ns = sample.timestamp_ns
    }
    g.Unlock()
}

/// Snapshot summary counters of collected samples.
export struct SamplerStats {
    export total_samples: u64
    export retained_samples: int
    export dropped_samples: u64
    export preemptive_samples: u64
    export cooperative_samples: u64
    export start_ns: u64
    export end_ns: u64
}

/// Reads current collection statistics.
export SamplerCollector.Stats(&self): SamplerStats {
    var g := self.ring.Lock()
    st := g.Ref()
    out := SamplerStats(
        total_samples: st.total_samples,
        retained_samples: st.count,
        dropped_samples: st.dropped_samples,
        preemptive_samples: st.preemptive_samples,
        cooperative_samples: st.cooperative_samples,
        start_ns: st.start_ns,
        end_ns: st.end_ns,
    )
    g.Unlock()
    return out
}

/// Copies retained samples in chronological order into `out`.
export SamplerCollector.CopySamples(&self, out: mut List[RawSample]): OutOfMemory!void {
    var local: [128]RawSample = [EmptyRawSample(); 128]
    var n := 0
    {
        var g := self.ring.Lock()
        defer g.Unlock()
        st := g.Ref()
        n = st.count
        for i in 0..n {
            local[i] = st.items[(st.head + i) % SampleRingCap]
        }
    }
    for i in 0..n {
        try out.Push(local[i])
    }
}

/// Lifecycle control handle (`Share`) for waking and stopping the background sampler task cleanly.
export mut view struct SamplerControl {
    stop: atomic.Atomic[u32]
    wake: stdrt.Waker
    done_wake: stdrt.Waker
    running: atomic.Atomic[u32]
    turns: atomic.Atomic[u64]
}

/// Creates a new `SamplerControl`.
export SamplerControl.New(): SamplerControl {
    return SamplerControl(
        stop: atomic.Atomic[u32].New(0),
        wake: stdrt.Waker.New(),
        done_wake: stdrt.Waker.New(),
        running: atomic.Atomic[u32].New(0),
        turns: atomic.Atomic[u64].New(0),
    )
}

/// Resets stop/turns flags for reuse after `RunSamplerLoop` has exited.
export SamplerControl.Reset(&self) {
    // release; pairs with ShouldStop acquire loads
    self.stop.Store(0, atomic.Release)
    // release; pairs with Turns acquire load
    self.turns.Store(0, atomic.Release)
}

/// Wakes a sleeping `RunSamplerLoop` immediately without stopping it (e.g., on state, target change).
export SamplerControl.Wake(&self) {
    self.wake.Wake()
}

/// Signals the sampler loop to stop and wakes any sleeper immediately via `ctl.wake`.
export SamplerControl.RequestStop(&self) {
    // release; pairs with ShouldStop Acquire load
    self.stop.Store(1, atomic.Release)
    self.wake.Wake()
}

/// Waits until `RunSamplerLoop` has exited (`!IsRunning`).
export SamplerControl.WaitStopped(&self, io: Io) {
    for self.IsRunning() {
        self.done_wake.Wait(io) else {
            return
        }
    }
}

/// True once `RequestStop` has been called.
export SamplerControl.ShouldStop(&self): bool {
    // acquire; pairs with RequestStop Release store
    return self.stop.Load(atomic.Acquire) != 0
}

/// True while `RunSamplerLoop` is active.
export SamplerControl.IsRunning(&self): bool {
    // acquire; pairs with RunSamplerLoop Release stores
    return self.running.Load(atomic.Acquire) != 0
}

/// Number of sampling intervals executed.
export SamplerControl.Turns(&self): u64 {
    // acquire; pairs with RunSamplerLoop AcqRel FetchAdd
    return self.turns.Load(atomic.Acquire)
}

/// Walks generated JIT frames strictly from the copied register context (`ctx`) and copied stack slice
/// (`stack_bytes` starting at virtual address `stack_base`), using lock-free `vm.CodeMapLookup`.
/// Never reads uncopied target stack memory and terminates in bounded steps even on corrupted `rbp` chains (G1).
export WalkCopiedStackFrames(
    ctx: &native.ThreadContextSnap,
    stack_base: u64,
    stack_bytes: []u8,
    out: mut []RawFrame,
): int {
    if !ctx.ok || out.Len() == 0 {
        return 0
    }
    var n := 0
    if ctx.rip != 0 {
        if r := vm.CodeMapLookup(ctx.rip) {
            out[n] = RawFrame(
                kind: RawFrameKind.Jit,
                id: r.code_index,
                pc: Trunc[u32](ctx.rip -% r.start),
            )
            n += 1
        }
    }
    if stack_base == 0 || (stack_base & 7) != 0 || stack_bytes.Len() < 24 {
        return n
    }
    stack_end := stack_base +% Trunc[u64](Cast[uint](stack_bytes.Len()))
    var rbp := ctx.rbp
    var steps := 0
    for n < out.Len() && steps < MaxSampleFrames {
        if (rbp & 7) != 0 || rbp < stack_base +% 8 || stack_end < 16 || rbp > stack_end -% 16 {
            break
        }
        off := Cast[int](rbp -% stack_base)
        desc := bits.ReadU64LE(stack_bytes, off - 8) else { break }
        caller_rbp := bits.ReadU64LE(stack_bytes, off) else { break }
        ret_pc := bits.ReadU64LE(stack_bytes, off + 8) else { break }

        if ret_pc != 0 {
            if r := vm.CodeMapLookup(ret_pc) {
                out[n] = RawFrame(
                    kind: RawFrameKind.Jit,
                    id: r.code_index,
                    pc: Trunc[u32](ret_pc -% r.start),
                )
                n += 1
            } else {
                // Check for CT1.4 frame descriptor tags (`FrameKindGlint = 1`, `FrameKindHelios = 2`, `FrameKindEntryStub = 3`).
                kind := (desc >> 28) & 7
                if (desc >> 32) == 0 && (kind == 1 || kind == 2) {
                    out[n] = RawFrame(
                        kind: RawFrameKind.Jit,
                        id: Trunc[u32](desc & 0x0FFF_FFFF),
                        pc: 0,
                    )
                    n += 1
                } else if (desc >> 32) == 0 && kind == 3 {
                    // Reached CT2 route-3 entry stub boundary.
                    break
                }
            }
        }
        if caller_rbp <= rbp {
            break
        }
        rbp = caller_rbp
        steps += 1
    }
    return n
}

/// Takes one preemptive sample of `target` under its atomic `StateSampling` lease, copying only register
/// context and pre-mapped stack slice while suspended, resuming immediately, rejecting samples
/// whose `rsp` fell outside the target task's stack bounds (carrier migration guard), then walking & recording.
/// Never suspends the caller's own OS thread or races `SampleTarget.Unbind`.
export SamplePreemptiveOnce(
    target: &SampleTarget,
    collector: &SamplerCollector,
    cached_tid: mut u32,
    cached_handle: mut u64,
    stack_buf: mut []u8,
): bool {
    lease := target.TryAcquireSampleLease() else {
        // Close cached thread handle if target became unbound so OS handles do not outlive dead carriers.
        if target.Tid() == 0 && *cached_handle != 0 {
            _ = native.CloseSampleThread(*cached_handle)
            *cached_handle = 0
            *cached_tid = 0
        }
        return false
    }
    defer target.ReleaseSampleLease()

    if *cached_tid != lease.tid || *cached_handle == 0 {
        if *cached_handle != 0 {
            _ = native.CloseSampleThread(*cached_handle)
            *cached_handle = 0
            *cached_tid = 0
        }
        opened := native.OpenSampleThread(lease.tid)
        if !opened.ok || opened.handle == 0 {
            return false
        }
        *cached_tid = lease.tid
        *cached_handle = opened.handle
    }
    snap := native.SampleSuspendedThread(*cached_handle, &lease.bounds, stack_buf)
    if !snap.ok {
        return false
    }
    // Carrier-migration / task-switch guard: if the OS carrier was running a different task stack when
    // suspended, reject the sample instead of attributing another task's PC to this JS agent.
    if lease.bounds.IsValid() && !lease.bounds.Contains(snap.ctx.rsp) {
        // acq_rel; pairs with SampleTarget.MigrationSkips acquire load
        _ = target.migration_skips.FetchAdd(1, atomic.AcqRel)
        return false
    }
    // Target carrier thread is already resumed; now walk copied snapshot & record sample.
    var sample := EmptyRawSample()
    sample.timestamp_ns = native.MonotonicNowNs()
    sample.is_preemptive = true
    sample.len = WalkCopiedStackFrames(&snap.ctx, snap.stack_base, stack_buf[0..snap.stack_copied], mut sample.frames)
    collector.Push(&sample)
    // acq_rel; pairs with SampleTarget.PreemptiveHits Acquire load
    _ = target.preemptive_hits.FetchAdd(1, atomic.AcqRel)
    return true
}

/// Cooperative poll-site sampler helper: refreshes carrier TID tracking in O(1) and, if
/// `target` has a pending sample request, walks `env`'s Lumen frames via `runtime.WalkStack` and records a sample.
export PollCooperativeSample(env: &runtime.Env, target: &SampleTarget, collector: &SamplerCollector): bool {
    _ = target.RefreshCurrentThread()
    if !target.TakeCooperativeSampleRequest() {
        return false
    }
    return RecordCooperativeSample(env, some(target), collector)
}

/// Unconditionally captures a cooperative Lumen stack sample from `env` into `collector`.
export RecordCooperativeSample(env: &runtime.Env, target: ?&SampleTarget, collector: &SamplerCollector): bool {
    var lumen_buf: [MaxSampleFrames]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: 0); MaxSampleFrames]
    n := runtime.WalkStack(env, mut lumen_buf)
    var sample := EmptyRawSample()
    sample.timestamp_ns = native.MonotonicNowNs()
    sample.is_preemptive = false
    sample.len = n
    for i in 0..n {
        sample.frames[i] = RawFrame(
            kind: RawFrameKind.Lumen,
            id: lumen_buf[i].fn_index,
            pc: lumen_buf[i].pc,
        )
    }
    collector.Push(&sample)
    if t := target {
        // acq_rel; pairs with SampleTarget.CooperativeHits Acquire load
        _ = t.cooperative_hits.FetchAdd(1, atomic.AcqRel)
    }
    return true
}

/// Dedicated sampler task loop: runs on `io` (dedicated carrier or watchdog Io)
/// at `interval_us` until `ctl.RequestStop`, performing preemptive sampling (Windows when `tid != 0`)
/// or cooperative requests (`InterruptSampleBit`, `SampleTarget.RequestCooperativeSample`).
/// Sleeps on `ctl.wake` with a bounded `CancelAfter` scope so `ctl.RequestStop` wakes immediately with zero hang.
export RunSamplerLoop(
    io: Io,
    ctl: &SamplerControl,
    target: &SampleTarget,
    collector: &SamplerCollector,
    mode: SamplerMode,
    interval_us: u64,
    poke_gate: ?&trusted.AgentGate,
    poke_sig: u64,
) {
    // release; pairs with SamplerControl.IsRunning Acquire load
    ctl.running.Store(1, atomic.Release)
    defer {
        // release; pairs with SamplerControl.IsRunning Acquire load
        ctl.running.Store(0, atomic.Release)
        ctl.done_wake.Wake()
    }

    var stack_buf: [SampleStackCopyBytes]u8 = [0; SampleStackCopyBytes]
    var cached_tid: u32 = 0
    var cached_handle: u64 = 0
    defer {
        if cached_handle != 0 {
            _ = native.CloseSampleThread(cached_handle)
            cached_handle = 0
        }
    }

    eff_us := if interval_us == 0 { u64(1000) } else { interval_us }
    use_preemptive := (mode == SamplerMode.Preemptive || mode == SamplerMode.Auto) && Target.os == Os.Windows

    for !ctl.ShouldStop() {
        // acq_rel; pairs with SamplerControl.Turns Acquire load
        _ = ctl.turns.FetchAdd(1, atomic.AcqRel)
        var did_preemptive := false
        if use_preemptive {
            did_preemptive = SamplePreemptiveOnce(target, collector, mut cached_tid, mut cached_handle, mut stack_buf)
        }
        if !did_preemptive && mode != SamplerMode.Preemptive {
            target.RequestCooperativeSample()
            if gate := poke_gate {
                if poke_sig != 0 {
                    var sy := sync.EngineSync.New()
                    _ = gate.Poke(mut sy, poke_sig, agents.InterruptSampleBit)
                }
            }
        }
        if ctl.ShouldStop() {
            break
        }
        var canceled := false
        scope ws := io.Scope() {
            ws.CancelAfter(time.Micros(Trunc[i64](eff_us)))
            ctl.wake.Wait(io) else {
                if !ws.Expired() {
                    canceled = true
                }
            }
        }
        if canceled {
            break
        }
    }
}

/// Materializes all collected `RawSample`s from `collector` into a resolved DevTools `Profile`,
/// caching `prism.LineTable` per script span for `O(log L)` PC-to-line resolution.
export BuildProfileFromCollector(
    a: &Arena,
    collector: &SamplerCollector,
    code: ?&trusted.CodeTable,
    cells: ?&string.Cells,
    jobs: ?&runtime.JobQueue,
    symbols: ?&CodeSymbolTable,
): OutOfMemory!Profile from a {
    stats := collector.Stats()
    var raw := List[RawSample].New(a)
    try collector.CopySamples(mut raw)

    start_us := stats.start_ns / 1000
    var builder := try ProfileBuilder.New(a, start_us)
    var lt_cache := runtime.LineTableCache.New(a)
    var frame_buf := List[CallFrameInfo].New(a)
    for s in raw.Items() {
        frame_buf.Clear()
        for i in 0..s.len {
            rf := s.frames[i]
            cf := match rf.kind {
                .Lumen { try ResolveLumenFrameInfoCached(a, code, cells, jobs, symbols, mut lt_cache, rf.id, rf.pc) }
                .Jit { try ResolveJitFrameInfoCached(a, code, cells, jobs, symbols, mut lt_cache, rf.id, rf.pc) }
                .Native {
                    CallFrameInfo(
                        fn_name: "<native>",
                        script_id: "0",
                        url: "",
                        line: 0,
                        col: 0,
                        fn_index: 0xFFFF_FFFF,
                        pc: rf.pc,
                        code_index: 0,
                        is_native: true,
                    )
                }
            }
            try frame_buf.Push(cf)
        }
        ts_us := s.timestamp_ns / 1000
        try builder.AddSample(ts_us, frame_buf.Items())
    }
    end_us := stats.end_ns / 1000
    return builder.Finish(end_us)
}
