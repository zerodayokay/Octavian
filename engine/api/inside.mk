// Why: entered host code needs a scoped capability to evaluate scripts, drain microtasks, clone values, and manage heap/realm state.
// What: Phase, EvalError, EnterError, InsideBody, SecretOf, Inside (EnvMut, Eval, MicrotaskCheckpoint, EnqueueJob, TakeException, VerifyHeap, Describe, Output, StructuredSerialize*, StructuredDeserialize*, etc.), ExceptionInfo, TakeExceptionReport, Failure, and FailureOf.
// How: wraps a mutable runtime.Env inside a single-agent Inside view whose methods root temporaries and surface parse/runtime/termination errors.

import oct_base.hash
import oct_exec.agents
import oct_exec.builtins.errors
import oct_exec.runtime
import oct_exec.serialize
import oct_heap.cage
import oct_heap.cx
import oct_heap.trusted
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object.string
import oct_platform.vm

// OCT: single-agent entry runs on the caller task; spawned agents run on their own tasks.

/// The phase of a script's throw: parse or runtime.
export type Phase = runtime.Phase

/// What Eval and MicrotaskCheckpoint fail with: a throw with its phase (the exception pending, `TakeException`),
/// a termination, a script the engine refused to compile, or memory.
export type EvalError = runtime.ScriptError

/// What entering an agent fails with: a reservation or table the agent's heap could not make.
export type EnterError = vm.Error | string.StrError

/// The body run inside an agent with the caller's context.
/// Note: to install `dyn.SharedRef`-backed event-loop, module/CSP, promise-rejection, or external-buffer host handles
/// cleanly without `E0608` flow conflicts, use `Cluster.EnterWithHooks` (`EnterHooks`, TD).
export type InsideBody[C] = fn(w: mut Inside, ctx: mut C): void

// The agent id inside its cluster (never 0).
const InsideAgent: u32 = 1

// The realm the agent's first realm is: realm 1, shape subspace 0.
const FirstRealm: u32 = 1

// Default table sizes for the agent shape space, code table, and trusted bytes.
// Matches `SpawnShapesMax` (131,072 virtual cap, 64 committed on demand) so multi-realm browser hosts
// with full ES + WebAssembly intrinsics do not exhaust the shape cap on a 3rd realm (`BW235`).
const ShapesMax: u32 = 131_072
const ShapesInit: u32 = 64
const CodeEntriesMax: u32 = 1 << 20
const CodeEntriesInit: u32 = 128
const RuntimeLargeCommittedCacheMaxBytes: u64 = 8 * 1024 * 1024
const AgentTrustedBytes: u64 = 1 << 20

// The key S1's checksum and HS1 derive the cluster secret from when no seed is given.
// OCT: the cluster secret comes from `--seed` (or this default) when no entropy hook is configured.
const DefaultSecretKey: u64 = 0x4F43_5441_565F_4B31

/// The cluster secret (HS1) of seed `seed`: two SplitMix64 steps, so nearby seeds give unrelated keys.
export SecretOf(seed: ?u64): hash.Secret {
    s := seed else { DefaultSecretKey }
    return hash.Secret(k0: SplitMix(s), k1: SplitMix(s +% 0x9E37_79B9_7F4A_7C15))
}

SplitMix(x: u64): u64 {
    var z := x +% 0x9E37_79B9_7F4A_7C15
    z = (z ^ (z >> 30)) *% 0xBF58_476D_1CE4_E5B9
    z = (z ^ (z >> 27)) *% 0x94D0_49BB_1331_11EB
    return z ^ (z >> 31)
}

/// One agent's inside world (06 section 1's inside face): what a host function, the shell's run mode and the test262
/// worker reach scripts through. Only the task that entered the agent holds it.
/// The environment owns the agent's VM stack, the cluster's code table and Ray's entry (runtime.Env); `code` is what
/// a compile needs beside the table. Linear so `Inside.Close` releases every adopted external buffer on teardown.
export linear view struct Inside {
    env: runtime.Env
    code: runtime.ScriptCode
    a: &Arena
    hv: VerifyView
    snapshot: ?SnapshotSource
    classes: NativeClassRegistry
    ext_buffers: ExternalBufferTable
    replay_hooks: ?runtime.ReplayHooks
    cluster_replay_hooks: ?runtime.ClusterReplayHooks
}

/// Consumes `Inside`, unpinning any deferred replay Promise roots (`[B-5]`) and finalizing/freeing all remaining
/// adopted external `ArrayBuffer` backing stores.
Inside.Close(self) {
    Inside(env: e, code: _, a: _, hv: _, snapshot: _, classes: _, ext_buffers: eb, replay_hooks: _, cluster_replay_hooks: _) := self
    var e_v := e
    for e_v.jobs.DeferredPromiseCount() > 0 {
        removed := e_v.jobs.RemoveDeferredPromise(0)
        _ = runtime.UnpinJobRootGen(mut e_v, removed.fn_pin)
        _ = runtime.UnpinJobRootGen(mut e_v, removed.val_pin)
    }
    eb.Close(mut *e_v.jobs)
}

// What HV1-lite reads besides the agent's heap (HV1): the cage, the instance-type table and S1's side table.
view struct VerifyView {
    c: &cage.Cage
    types: &trusted.InstanceTypeTable
    sums: &verify.ShapeChecksums
}

/// Borrows the underlying `runtime.Env` mutably for inspector / debugger integration.
export Inside.EnvMut(mut self): mut runtime.Env from self {
    return mut self.env
}

/// Evaluates `src` (named `name`) as a classic script in the agent's current realm (`oct_eval`): its
/// completion value, or a throw with phase parse (an early error, nothing ran) or runtime (uncaught).
export Inside.Eval(mut self, name: str, src: str): EvalError!word.Value {
    runtime.NotePublicMutatorActivity(&self.env)
    runtime.SyncShapeSweepEpoch(mut self.env)
    return runtime.ScriptEvaluation(mut self.env, &self.code, self.a, name, src) else err {
        match err {
            runtime.ScriptTerminated { self.env.s.agent_cx.pending = word.Undefined }
            _ {}
        }
        fail err
    }
}

/// Runs the agent's microtask queue until it is empty (`oct_microtask_checkpoint`): the jobs in the order
/// they were enqueued, a job's own jobs after it. The first job to throw stops the checkpoint with phase runtime,
/// the later jobs kept queued.
export Inside.MicrotaskCheckpoint(mut self): EvalError!void {
    runtime.NotePublicMutatorActivity(&self.env)
    runtime.SyncShapeSweepEpoch(mut self.env)
    try runtime.DrainJobs(mut self.env)
    _ = self.PollBufferFinalizers()
}

/// Enqueues a call of `job` with no arguments on the agent's microtask queue (HostEnqueuePromiseJob's queue),
/// capturing any active host AsyncContext token and notifying `HostEventLoopHooks`.
export Inside.EnqueueJob(mut self, job: word.Value): OutOfMemory!void {
    var tok: u64 = 0
    if hel := self.env.host_event_loop {
        tok = hel.SnapshotAsyncContext()
    }
    try runtime.EnqueueJob(mut self.env, job)
    if tok != 0 {
        self.env.jobs.SetLastJobAsyncContext(tok)
    }
    if hel := self.env.host_event_loop {
        hel.OnEnqueueMicrotask()
        hel.Wake()
    }
}

/// The exception pending on the agent, cleared (K3's `oct_take_exception`); undefined when none is.
export Inside.TakeException(mut self): word.Value {
    c := mut *self.env.s.agent_cx
    v := c.pending
    c.pending = word.Undefined
    return v
}

/// Runs HV1-lite over the agent's heap through the cluster's verifier hooks (HV1): the report's fault
/// count, 0 for a clean heap.
export Inside.VerifyHeap(&self): OutOfMemory!u32 {
    v := self.HeapView()
    // The hooks' context is a VerifyContext over the walked heap, live across the walk.
    vctx := trusted.VerifyContext.New(v.c, v.bt, v.shapes)
    hooks := ClusterVerifyHooks(vctx.Ctx())
    report := try verify.VerifyHeap(self.a, &v, &hooks, self.hv.sums)
    return report.failures
}

Inside.HeapView(&self): walk.HeapView from self {
    // The open block is the nursery's: under a stress clamp `alloc_limit` sits at the cursor, not at the block's end.
    n := &*self.env.s.nursery
    return walk.HeapView(
        c: self.hv.c,
        bt: &*self.env.s.bt,
        shapes: self.env.ss.Table(),
        types: self.hv.types,
        open_top: n.OpenTop(&*self.env.s.agent_cx),
        open_block: n.OpenBlock(),
    )
}

/// The nursery collections the agent has run (a stressed run reports it, so a pass is known to have collected).
export Inside.CollectionCount(&self): u32 {
    return runtime.CollectionCount(&self.env)
}

/// Monotonic counter incremented whenever quiescent cluster shape reclamation frees cluster shapes (`0` when unattached).
export Inside.ShapeSweepEpoch(&self): u64 {
    pgc := self.env.cycle.PublicGC() else {
        return 0
    }
    return pgc.ShapeSweepEpoch()
}

/// Old-space blocks that were held back from evacuation by prototype pins.
export Inside.PrototypePinnedBlocks(&self): u32 {
    return self.env.cycle.EvacStats().prototype_pinned
}

/// True when the agent's heap failed a check: the checking bins' verifier after a collection, or a collection that
/// found the heap broken (the agent's integrity flag, 02 HV1, BR2 (d)), or hard Halo `memory_limit` OOM.
export Inside.HeapLost(&self): bool {
    return (self.env.s.agent_cx.flags & cx.FlagIntegrity) != 0
}

/// Arms a hard coupled private Halo + Data-Cage/Wasm byte limit (`0` = unlimited,, `[B-6]`).
export Inside.SetHaloMemoryLimit(mut self, limit_bytes: u64) {
    self.env.s.chunks.SetMemoryLimit(limit_bytes, self.env.s.large.LivePageBytes())
    self.env.s.chunks.SetExternalReservedBytes(self.env.realm.SabReserved())
    self.env.realm.SetSabBudgetLimit(if limit_bytes > 0 { some(limit_bytes) } else { none })
}

/// Returns total combined budgeted bytes (`HaloCommittedSinceBaseline + ExternalReserved`; `[B-6]`).
export Inside.TotalBudgetedBytes(&self): u64 {
    return self.env.s.chunks.TotalBudgetedBytes()
}

/// Returns the active hard private Halo byte limit (`0` = unlimited).
export Inside.HaloMemoryLimit(&self): u64 {
    return self.env.s.chunks.MemoryLimit()
}

/// Returns private Halo bytes committed since `SetHaloMemoryLimit` was armed.
export Inside.HaloCommittedBytes(&self): u64 {
    return self.env.s.chunks.CommittedSinceBaseline()
}

/// True iff this agent hit its hard Halo `memory_limit`.
export Inside.HaloOomTriggered(&self): bool {
    return self.env.s.chunks.OomTriggered()
}

/// Returns this agent's current nursery block capacity (32 KiB blocks).
export Inside.NurseryCapacityBlocks(&self): u32 {
    return self.env.s.nursery.CapacityBlocks()
}

/// Reports whether this agent's nursery capacity is fixed rather than adaptive.
export Inside.NurseryFixed(&self): bool {
    return self.env.s.nursery.IsFixed()
}

/// Freezes core primordial prototypes, constructors, and global namespaces in O(1) per object.
export Inside.FreezeIntrinsics(mut self): bool {
    return runtime.FreezeIntrinsics(mut self.env)
}

/// Returns this agent's active RegExp step limit (`0` = unlimited).
export Inside.RegexStepLimit(&self): u64 {
    return self.env.jobs.RegexStepLimit()
}

/// Updates this agent's active RegExp step limit (`0` = unlimited).
export Inside.SetRegexStepLimit(mut self, limit: u64) {
    self.env.jobs.SetRegexStepLimit(limit)
}

/// Returns cumulative cache hits on this agent's per-agent `regex.ProgramCache`.
export Inside.RegexCacheHits(&self): u64 {
    return self.env.jobs.RegexCacheHits()
}

/// Returns cumulative cache misses on this agent's per-agent `regex.ProgramCache`.
export Inside.RegexCacheMisses(&self): u64 {
    return self.env.jobs.RegexCacheMisses()
}

/// Returns cumulative LRU/byte-budget evictions on this agent's `regex.ProgramCache` (`[B-3]`).
export Inside.RegexCacheEvictions(&self): u64 {
    return self.env.jobs.RegexCacheEvictions()
}

/// Returns current resident bytes held by this agent's `regex.ProgramCache` (`[B-3]`).
export Inside.RegexCacheResidentBytes(&self): u64 {
    return self.env.jobs.RegexCacheResidentBytes()
}

/// Installs or clears per-agent deterministic replay hooks (`dyn.SharedRef`-backed host state).
/// When clearing all replay hooks, aborts and unpins any still-deferred `PromiseHandle` settlements (`[B-5]`).
export Inside.SetReplayHooks(mut self, hooks: ?runtime.ReplayHooks into self) {
    self.replay_hooks = hooks
    if !self.HasReplayHooks() && self.env.jobs.DeferredPromiseCount() > 0 {
        _ = self.AbortDeferredReplay()
    }
}

/// Installs or clears cluster-style stateless deterministic replay hooks on this `Inside` handle.
/// When clearing all replay hooks, aborts and unpins any still-deferred `PromiseHandle` settlements (`[B-5]`).
export Inside.SetClusterReplayHooks(mut self, hooks: ?runtime.ClusterReplayHooks) {
    self.cluster_replay_hooks = hooks
    if !self.HasReplayHooks() && self.env.jobs.DeferredPromiseCount() > 0 {
        _ = self.AbortDeferredReplay()
    }
}

/// Returns the number of deferred `PromiseHandle` settlements currently held by a replay barrier.
export Inside.DeferredPromiseCount(&self): int {
    return self.env.jobs.DeferredPromiseCount()
}

/// Keep a value reachable across allocations, calls and collections.
/// The returned handle belongs to this agent. Release it once when done.
export Inside.PinValue(mut self, value: word.Value): ?u64 {
    return runtime.PinJobRootGen(mut self.env, value)
}

/// Read the current value after a possible move. A stale handle reads
/// as undefined. The returned word itself is not a permanent root.
export Inside.PinnedValue(&self, handle: u64): word.Value {
    return runtime.GetPinnedJobRootGen(&self.env, handle)
}

/// Update a live root without changing its handle. Reject a stale handle.
export Inside.ReplacePinnedValue(mut self, handle: u64, value: word.Value): bool {
    return runtime.SetPinnedJobRootGen(mut self.env, handle, value)
}

/// Release a strong root or a pinned weak reference. Releasing an
/// expired generation fails without disturbing a newer occupant.
export Inside.ReleasePin(mut self, handle: u64): bool {
    return runtime.UnpinJobRootGen(mut self.env, handle)
}

/// Returns the number of active strong pinned job-root slots currently held in `JobQueue` (`[B-5]`).
export Inside.ActivePinnedRootCount(&self): int {
    return self.env.jobs.ActivePinnedRootCount()
}

/// Records and/or gates a host-driven `TimerFire` event through installed replay hooks.
/// Zero overhead (returns `ReplayDecision.Proceed` immediately) when no replay hook is installed.
export Inside.NotifyTimerFire(mut self, timer_id: u64, payload_hash: u64): runtime.ReplayDecision {
    if !self.HasReplayHooks() {
        return runtime.ReplayDecision.Proceed
    }
    var ev := runtime.ReplayEvent(
        seq: 0,
        agent_id: self.env.s.agent_cx.agent_id,
        kind: runtime.ReplayEventKind.TimerFire,
        logical_id: timer_id,
        payload_hash: payload_hash,
    )
    dec := self.ReplayBeforeDeliver(ev)
    if dec == runtime.ReplayDecision.Proceed {
        ev.seq = self.env.jobs.NextReplaySeq()
        self.ReplayOnEvent(ev)
    }
    return dec
}

/// Asks for a full old-space collection at this agent's next safepoint.
/// Safely ignored when the nursery is unattached or the agent's integrity flag is set.
export Inside.RequestFullCollection(mut self) {
    runtime.RequestFullCollection(&self.env)
}

/// Notifies the entered agent of external memory pressure, requesting a full collection at its next safepoint.
/// Safely ignored when the nursery is unattached or the agent's integrity flag is set.
export Inside.NotifyMemoryPressure(mut self) {
    runtime.NotifyMemoryPressure(&self.env)
}

/// What a host reports of a thrown value ('s `error_type` and `message`): for an object, its `name` (a String,
/// else "Error") and its `message`; for a primitive, no type and the value's String (ECMA-262 7.1.17).
export struct ExceptionInfo {
    export error_type: str
    export message: str
}

/// Describes thrown value `v` (ExceptionInfo), its text copied into `a`. Reading `name` or `message` may throw (a
/// getter); its exception is dropped and that part is the default. The thrown value stays pending as it was.
// OCT: an internal error placeholder (runtime.PlaceholderError) is described as an `InternalError`.
export Inside.Describe(mut self, a: &Arena, v: word.Value): OutOfMemory!ExceptionInfo from a {
    return try self.DescribeException(a, v, false)
}

// Test262 INTERPRETING.md, negative.type, requires the thrown exception's
// constructor name. Normal embedders report error.name instead. Neither the
// getter for constructor nor the one for its name can be assumed pure.
Inside.Test262ErrorName(mut self, a: &Arena, t: &runtime.Temps): OutOfMemory!str from a {
    ctor := runtime.GenericGetNamed(mut self.env, t.Load(&*self.env.vs, 1), self.env.names.constructor)
    if !word.IsObject(ctor) {
        return ""
    }
    t.Store(mut *self.env.vs, 2, ctor)
    if !runtime.IsCallable(mut self.env, t.Load(&*self.env.vs, 2)) {
        return ""
    }
    name := runtime.GenericGetNamed(mut self.env, t.Load(&*self.env.vs, 2), self.env.names.name)
    return try self.StringText(a, name)
}

Inside.DescribeException(mut self, a: &Arena, v: word.Value, by_constructor: bool): OutOfMemory!ExceptionInfo from a {
    saved := self.env.s.agent_cx.pending
    t := runtime.ReserveTopWith(mut self.env, &[saved, v, word.Undefined]) else {
        self.env.s.agent_cx.pending = saved
        fail OutOfMemory
    }
    defer {
        self.env.s.agent_cx.pending = t.Load(&*self.env.vs, 0)
        runtime.Release(mut self.env, t)
    }
    rooted := t.Load(&*self.env.vs, 1)
    if !word.IsObject(rooted) {
        if k := runtime.PlaceholderKind(rooted) {
            if k == runtime.ErrorKind.Internal {
                return ExceptionInfo(error_type: "InternalError", message: "")
            }
        }
        // A primitive's String runs no script; a Symbol's throws, and is described by its type alone.
        text := runtime.ToString(mut self.env, rooted)
        if word.IsSentinel(text) {
            return ExceptionInfo(error_type: "Symbol", message: "")
        }
        return ExceptionInfo(error_type: "", message: try self.StringText(a, text))
    }
    // Either getter can call script and collect (CS38). Reload the described object before each lookup.
    if by_constructor {
        kind := try self.Test262ErrorName(a, &t)
        // A throwing constructor getter is not the original exception.
        self.env.s.agent_cx.pending = word.Undefined
        message := runtime.GenericGetNamed(mut self.env, t.Load(&*self.env.vs, 1), self.env.names.message)
        return ExceptionInfo(error_type: kind, message: try self.StringText(a, message))
    }
    name := runtime.GenericGetNamed(mut self.env, t.Load(&*self.env.vs, 1), self.env.names.name)
    if word.IsSentinel(name) {
        return ExceptionInfo(error_type: "Error", message: "")
    }
    named := word.IsString(name)
    var error_type := try self.StringText(a, name)
    if !named {
        error_type = "Error"
    }
    m := runtime.GenericGetNamed(mut self.env, t.Load(&*self.env.vs, 1), self.env.names.message)
    return ExceptionInfo(error_type: error_type, message: try self.StringText(a, m))
}

/// Consume the pending throw and format it for an uncaught diagnostic.
/// Take PCs straight from the internal Error data before any name or
/// message accessor runs. Never read a user-supplied stack property.
export Inside.TakeExceptionReport(mut self, a: &Arena): OutOfMemory!str from a {
    var frames: [runtime.MaxStackFrames]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: 0); runtime.MaxStackFrames]
    var n := 0
    if word.IsObject(self.env.s.agent_cx.pending) {
        idx := word.RefIndex(self.env.s.agent_cx.pending)
        data := runtime.ReadErrorFrames(mut self.env, idx, mut frames)
        if word.IsString(data.cached) {
            text := self.StringText(a, data.cached) else { "" }
            if text.Len() > 0 {
                _ = self.TakeException()
                return try a.Fmt("Uncaught {text}\n", (text: text))
            }
        }
        n = data.count
    }
    info := try self.Describe(a, self.TakeException())
    if n == 0 {
        return try FormatException(a, &info, "")
    }
    var scratch := try a.Sub()
    defer scratch.Free()
    var trace := List[u8].New(&scratch)
    errors.FormatFrames(&self.env, &scratch, frames[0..n], mut trace) else {
        return try FormatException(a, &info, "")
    }
    tail := str.From(trace.Items()) else { "" }
    return try FormatException(a, &info, tail)
}

// Join name and message as Error.prototype.toString does (20.5.3.4).
FormatException(a: &Arena, info: &ExceptionInfo, tail: str): OutOfMemory!str from a {
    if info.error_type.Len() == 0 {
        return try a.Fmt("Uncaught {m}{s}\n", (m: info.message, s: tail))
    }
    if info.message.Len() == 0 {
        return try a.Fmt("Uncaught {t}{s}\n", (t: info.error_type, s: tail))
    }
    return try a.Fmt("Uncaught {t}: {m}{s}\n", (t: info.error_type, m: info.message, s: tail))
}

/// Standard output since ClearOutput, as WTF-8 bytes. This includes any console log lines.
export Inside.Output(&self): []u8 from self {
    return self.env.out.Items()
}

/// UTF-8 for text hosts. Valid output borrows the buffer directly. If a
/// lone surrogate occurs, only the display copy substitutes U+FFFD.
export Inside.OutputText(&self, a: &Arena): OutOfMemory!str from self, a {
    bytes := self.Output()
    text := str.From(bytes) else { return try CopyOutputText(a, bytes) }
    return text
}

CopyOutputText(a: &Arena, bytes: []u8): OutOfMemory!str from a {
    buf := try a.Slice[u8](bytes.Len())
    (mut buf[..]).CopyFrom(bytes)
    string.ReplaceLoneSurrogates(mut buf[..])
    // INVARIANT T9: canonical WTF-8 output is valid UTF-8 once each lone surrogate has been replaced.
    return str.From(buf[..]).Must()
}

/// Clear standard output and diagnostics after the host has read both.
export Inside.ClearOutput(mut self) {
    self.env.out.Clear()
    self.env.jobs.console_errors.Clear()
}

/// Returns the per-agent embedder byte buffer, separate from `Output` (`print`).
export Inside.EmbedBuf(&self): []u8 from self {
    return self.env.embed_buf.Items()
}

/// Clears the per-agent embedder byte buffer while keeping its backing capacity.
export Inside.ClearEmbedBuf(mut self) {
    self.env.embed_buf.Clear()
}

/// Ensures the per-agent embedder byte buffer holds capacity for at least `cap` total bytes.
export Inside.ReserveEmbedBuf(mut self, cap: int): bool {
    if cap < 0 {
        return false
    }
    if cap <= self.env.embed_buf.Cap() {
        return true
    }
    need := cap - self.env.embed_buf.Len()
    self.env.embed_buf.Reserve(need) else {
        return false
    }
    return true
}

/// Reports whether this agent's `[[CanBlock]]` flag is true (`04 11`, `06 2`).
export Inside.CanBlock(&self): bool {
    return self.env.jobs.CanBlock()
}

/// Reports whether the synthetic `"octavian:agents"` module is enabled on this agent's cluster.
export Inside.AgentsModule(&self): bool {
    return self.env.jobs.AgentsModule()
}

/// Reports whether `experimental_structs` is enabled on this agent's cluster.
export Inside.ExperimentalStructs(&self): bool {
    return self.env.jobs.ExperimentalStructs()
}

/// Returns the proposal flags bitmask configured on this agent's cluster.
export Inside.Proposals(&self): u32 {
    return self.env.jobs.Proposals()
}

/// Returns `(hits, misses)` of this agent's `isolated(f)` identity cache.
export Inside.IsolatedCacheStats(&self): (hits: u64, misses: u64) {
    return (hits: self.env.jobs.IsolatedCacheHits(), misses: self.env.jobs.IsolatedCacheMisses())
}

/// Returns `(copied_string_bytes, public_refs)` recorded by `octavian:agents` `post` serialization.
export Inside.PostSerializeStats(&self): (copied_string_bytes: u64, public_refs: u64) {
    return (copied_string_bytes: self.env.jobs.PostStringBytesCopied(), public_refs: self.env.jobs.PostPublicRefCount())
}

// Do not lose a whole error name or message over one unpaired code unit.
Inside.StringText(&self, a: &Arena, v: word.Value): OutOfMemory!str from a {
    if !word.IsString(v) { return "" }
    return try string.CopyText(word.RefIndex(v), self.env.s.Cells(), a)
}

/// Sets the optional SharedArrayBuffer reservation cap (bytes) on this agent's primary realm.
export Inside.SetSabBudgetLimit(mut self, limit: ?u64) {
    self.env.realm.SetSabBudgetLimit(limit)
}

/// Sets the HTML cross-origin-isolation state on this agent's primary realm.
export Inside.SetCrossOriginIsolated(mut self, isolated: bool) {
    self.env.realm.SetCrossOriginIsolated(isolated)
}

/// Sets the HTML agent cluster key on this agent's primary realm (`06 10`).
export Inside.SetHtmlClusterKey(mut self, key: u64) {
    self.env.realm.SetHtmlClusterKey(key)
}

/// Re-exported structured serialization record from `oct_exec.serialize` (`06 10`).
export type SerializedRecord = serialize.SerializedRecord

/// Re-exported cluster/embedder structured serialization context.
export type SerializeContext = serialize.SerializeContext

/// Safe upward publish wrapper wired by `octavian` for `SZ8` `TagPublicRef`.
ClusterPublishValue(env: mut runtime.Env, x: word.Value): ?u32 {
    pr := agents.PublishToPublicRef(env, x) else {
        return none
    }
    return some(pr.Index())
}

/// Builds a `SerializeContext` wired with `agents.PublishToPublicRef` for this cluster.
export Inside.ClusterSerializeContext(
    &self,
    allow_shared: bool,
    allow_public_refs: bool,
    target_html_cluster_key: ?u64,
    target_oct_cluster_id: u64,
): serialize.SerializeContext {
    return serialize.SerializeContext(
        allow_shared: allow_shared,
        allow_public_refs: allow_public_refs,
        cross_origin_isolated: none,
        html_cluster_key: self.env.realm.HtmlClusterKey(),
        target_html_cluster_key: target_html_cluster_key,
        target_oct_cluster_id: target_oct_cluster_id,
        publish_fn: some(ClusterPublishValue),
    )
}

/// Serializes `value` in this agent's realm using `ClusterSerializeContext` (`SZ8`).
export Inside.StructuredSerialize(
    mut self,
    a: &Arena,
    value: word.Value,
    for_storage: bool,
): ?serialize.SerializedRecord from a {
    ctx := self.ClusterSerializeContext(!for_storage, !for_storage, none, u64(self.env.s.c.ClusterId()))
    return serialize.StructuredSerializeForCluster(mut self.env, a, value, word.Undefined, for_storage, &ctx)
}

/// Serializes `value` with an explicit transfer list and `SerializeContext`.
export Inside.StructuredSerializeWith(
    mut self,
    a: &Arena,
    value: word.Value,
    transfer_list: word.Value,
    for_storage: bool,
    ctx: &serialize.SerializeContext,
): ?serialize.SerializedRecord from a {
    return serialize.StructuredSerializeForCluster(mut self.env, a, value, transfer_list, for_storage, ctx)
}

/// Deserializes `rec` in this agent's realm using cluster-wired checks.
export Inside.StructuredDeserialize(mut self, rec: &serialize.SerializedRecord): word.Value {
    ctx := self.ClusterSerializeContext(true, true, none, 0)
    return serialize.StructuredDeserializeForCluster(mut self.env, rec, &ctx)
}

/// Deserializes `rec` with an explicit `SerializeContext`.
export Inside.StructuredDeserializeWith(
    mut self,
    rec: &serialize.SerializedRecord,
    ctx: &serialize.SerializeContext,
): word.Value {
    return serialize.StructuredDeserializeForCluster(mut self.env, rec, ctx)
}

/// Deserializes raw untrusted wire bytes in this agent's realm.
export Inside.StructuredDeserializeBytes(mut self, bytes: []u8, for_storage: bool): word.Value {
    return serialize.StructuredDeserializeBytes(mut self.env, bytes, for_storage)
}

/// Releases retained `SharedArrayBuffer` backing-store refs held by `rec`.
export Inside.ReleaseSerializedSharedRefs(mut self, rec: mut serialize.SerializedRecord) {
    rec.ReleaseSharedRefs(mut self.env)
}

/// What an EvalError was, for a host that reports it (1.5).
export enum Failure {
    /// A throw in phase parse: an early error, nothing ran.
    ThrewParse
    /// A throw in phase resolution: ES module linking/resolution error.
    ThrewResolution
    /// A throw in phase runtime: an uncaught exception.
    ThrewRuntime
    /// A termination.
    Terminated
    /// A script the engine refused to compile.
    Refused
    /// Memory ran out.
    OutOfMemory
}

/// Classifies `err` (Failure).
export FailureOf(err: EvalError): Failure {
    return match err {
        runtime.ScriptThrow(phase) {
            match phase {
                runtime.Phase.Parse { Failure.ThrewParse }
                runtime.Phase.Resolution { Failure.ThrewResolution }
                runtime.Phase.Runtime { Failure.ThrewRuntime }
            }
        }
        runtime.ScriptTerminated { Failure.Terminated }
        runtime.ScriptRefused(why: _) { Failure.Refused }
        OutOfMemory { Failure.OutOfMemory }
    }
}
