// Why: oct_exec cannot import Io or embedder layers directly, so host clock, event-loop,
// and ES module loader callbacks cross the runtime boundary as typed hook structs.
// What: ClockHooks, HostEventLoopHooks, HostModuleStatus, HostModuleSource,
// and HostModuleHooks with their wrapper methods.
// How: pairs optional type-erased dyn.SharedRef host state and opaque context words with
// zero-unsafe function pointers installed by the host.

import oct_heap.word
import std.dyn

/// Host wall-clock and local time-zone hooks provided by `octavian` from its `Io` (`std.time`),
/// keeping `Io` strictly out of `oct_exec` with zero `unsafe`.
export plain view struct ClockHooks {
    /// Type-erased shared host clock state (`&HostClock` in `octavian`; `none` for stateless or C ABI hooks).
    export host: ?dyn.SharedRef
    /// Opaque host context word passed alongside `host`.
    export ctx: u64
    /// Returns current wall-clock time in nanoseconds since the Unix epoch (`1970-01-01T00:00:00Z`).
    export now_epoch_ns: ?fn(?dyn.SharedRef, u64): i64
    /// Returns the local time-zone offset from UTC in seconds at `utc_epoch_sec` (east positive).
    export local_offset_sec: ?fn(?dyn.SharedRef, u64, i64): i32
    /// Writes the host's local IANA time-zone identifier (e.g. `"America/New_York"`, `"UTC"`) into `dst`,
    /// returning the byte length written (`0` when unavailable).
    export local_tz_id: ?fn(?dyn.SharedRef, u64, mut []u8): int
}

/// Returns current wall-clock epoch nanoseconds, or `none` if `now_epoch_ns` is unset.
export ClockHooks.NowEpochNs(&self): ?i64 {
    if f := self.now_epoch_ns {
        return some(f(self.host, self.ctx))
    }
    return none
}

/// Returns the local time-zone offset in seconds at `utc_epoch_sec` (`0` / UTC when unset).
export ClockHooks.LocalOffsetSec(&self, utc_epoch_sec: i64): i32 {
    if f := self.local_offset_sec {
        return f(self.host, self.ctx, utc_epoch_sec)
    }
    return 0
}

/// Writes the local IANA time-zone identifier into `dst` and returns the bytes written (`0` when unset).
export ClockHooks.WriteLocalTzId(&self, dst: mut []u8): int {
    if f := self.local_tz_id {
        return f(self.host, self.ctx, dst)
    }
    return 0
}

/// Host event-loop integration and AsyncContext snapshot/restore hooks.
export plain view struct HostEventLoopHooks {
    /// Type-erased shared host state (`none` for pure C ABI or test hooks).
    export host: ?dyn.SharedRef
    /// Opaque host context word passed to callbacks.
    export ctx: u64
    /// Wakes the embedder's external event loop (IOCP / io_uring / kqueue / epoll) when async work arrives.
    export wake: ?fn(?dyn.SharedRef, u64): void
    /// Notifies the host that a microtask was enqueued onto the agent's job queue.
    export on_enqueue_microtask: ?fn(?dyn.SharedRef, u64): void
    /// Optional host-controlled microtask drain hook; returns `true` if the host handled draining itself.
    export drain_microtasks: ?fn(?dyn.SharedRef, u64, mut Env): bool
    /// Captures an opaque host AsyncContext token when an async reaction or timer is scheduled.
    export async_context_snapshot: ?fn(?dyn.SharedRef, u64): u64
    /// Enters a previously captured AsyncContext token before running a reaction; returns the prior token.
    export async_context_enter: ?fn(?dyn.SharedRef, u64, u64): u64
    /// Restores the prior AsyncContext token after running a reaction.
    export async_context_leave: ?fn(?dyn.SharedRef, u64, u64): void
}

/// Wakes the external host event loop if a `wake` hook is installed.
export HostEventLoopHooks.Wake(&self) {
    if f := self.wake {
        f(self.host, self.ctx)
    }
}

/// Notifies the host that a microtask was enqueued if `on_enqueue_microtask` is installed.
export HostEventLoopHooks.OnEnqueueMicrotask(&self) {
    if f := self.on_enqueue_microtask {
        f(self.host, self.ctx)
    }
}

/// Captures the current AsyncContext token (`0` when unset).
export HostEventLoopHooks.SnapshotAsyncContext(&self): u64 {
    if f := self.async_context_snapshot {
        return f(self.host, self.ctx)
    }
    return 0
}

/// Enters `token` and returns the prior AsyncContext token (`0` when unset).
export HostEventLoopHooks.EnterAsyncContext(&self, token: u64): u64 {
    if f := self.async_context_enter {
        return f(self.host, self.ctx, token)
    }
    return 0
}

/// Restores `prior_token` after a reaction completes (no-op when unset).
export HostEventLoopHooks.LeaveAsyncContext(&self, prior_token: u64) {
    if f := self.async_context_leave {
        f(self.host, self.ctx, prior_token)
    }
}

/// Status returned by `HostModuleHooks` callbacks.
export enum HostModuleStatus: u8 {
    /// Hook succeeded and wrote any output parameters.
    Ok
    /// Host has no handler or declined; engine should apply default error behavior.
    Unsupported
    /// Hook threw a JS exception into `cx.pending` (`word.Exc` semantics).
    Throw
    /// Hook observed termination (`word.Term` semantics).
    Terminate
}

/// Payload formats understood by the module loader. JavaScript,
/// TypeScript, TSX and JSON are UTF-8. LUMA carries verified bytecode.
export enum HostModuleKind: u8 {
    Js
    Ts
    Tsx
    Json
    Luma
}

/// One load result, backed by the caller's temporary arena. The optional
/// UTF-8 display name never participates in resolution or module identity.
export view struct HostModuleSource {
    export bytes: List[u8]
    export name: List[u8]
    export kind: HostModuleKind
}

HostModuleSource.New(a: &Arena): HostModuleSource from a {
    return HostModuleSource(bytes: List[u8].New(a), name: List[u8].New(a), kind: HostModuleKind.Js)
}

HostModuleSource.DisplayName(&self): str from self {
    label := str.From(self.name.Items()) else { return "<module>" }
    return if label.Len() == 0 { "<module>" } else { DisplaySourceName(label) }
}

/// Host ES module resolution, loading, `import.meta`, dynamic `import()`, and CSP hooks.
export plain view struct HostModuleHooks {
    /// Type-erased shared host state (`none` for pure C ABI or test hooks).
    export host: ?dyn.SharedRef
    /// Opaque host context word passed to callbacks.
    export ctx: u64
    /// Resolves `(referrer_id, specifier_word, attributes_word)` to a canonical module id (`out_module_id`).
    /// Attributes are undefined when empty, else an own string-to-string map with null prototype.
    /// Treat the map as unordered. Hosts decide which keys and values their loaders support.
    export resolve_module: ?fn(?dyn.SharedRef, u64, mut Env, u32, word.Value, word.Value, mut u32): HostModuleStatus
    /// Fill bytes, kind and optionally a display name for the resolved module.
    export load_module: ?fn(?dyn.SharedRef, u64, mut Env, u32, mut HostModuleSource): HostModuleStatus
    /// Populates host-defined properties on the `import.meta` object word for `module_id` (`ECMA-262 16.2.1.12`).
    export init_import_meta: ?fn(?dyn.SharedRef, u64, mut Env, u32, word.Value): HostModuleStatus
    /// Performs `HostLoadImportedModule` / dynamic `import(specifier, options)`, returning a Promise word or sentinel.
    export import_dynamic: ?fn(?dyn.SharedRef, u64, mut Env, u32, word.Value, word.Value): word.Value
    /// Enforces CSP `HostEnsureCanCompileStrings` (`ECMA-262 19.2.1.2`); returns `Ok` to allow or `Throw` to reject.
    export ensure_can_compile_strings: ?fn(?dyn.SharedRef, u64, mut Env, word.Value, bool): HostModuleStatus
}

/// FNV-1a 64-bit offset basis for deterministic replay payload hashing.
const ReplayFnvOffset: u64 = 14695981039346656037

/// FNV-1a 64-bit prime for deterministic replay payload hashing.
const ReplayFnvPrime: u64 = 1099511628211

/// Domain tag mixed into replay hash for rejected Promise settlements.
const ReplayRejectTag: u64 = 0x5245_4A45_4354_0001

/// Domain tag mixed into replay hash for fulfilled Promise settlements.
const ReplayResolveTag: u64 = 0x5245_534F_4C56_0001

/// Byte count of a 64-bit word mixed into FNV-1a replay hashing.
const ReplayU64Bytes: int = 8

/// Deterministic replay event kind recorded/verified across JS-visible async delivery boundaries.
export enum ReplayEventKind: u8 {
    /// An `AgentInbox` message was delivered to a JS agent.
    InboxDeliver
    /// A runtime timer fired into an agent's task queue or host timer boundary.
    TimerFire
    /// A host `PromiseHandle` resolved or rejected into JS microtasks.
    PromiseSettle
}

/// One deterministic replay event emitted at a JS-visible async delivery boundary.
export struct ReplayEvent {
    export seq: u64
    export agent_id: u32
    export kind: ReplayEventKind
    export logical_id: u64
    export payload_hash: u64
}

/// Replay barrier decision returned by `before_deliver`.
export enum ReplayDecision: u8 {
    /// Deliver immediately now and record via `on_event` if installed.
    Proceed
    /// Hold in the deferral queue until an earlier recorded event delivers first.
    Defer
    /// Drop this event cleanly without delivering it to JS.
    Abort
}

/// `Send + Share` cluster-wide deterministic replay hook bundle installed via `ClusterOptions.replay_hooks`.
/// Zero overhead when `none`. Safe across spawned agent tasks.
export struct ClusterReplayHooks {
    export ctx: u64
    /// Record-mode callback invoked when an event delivers in JS-visible order.
    export on_event: ?fn(u64, ReplayEvent): void
    /// Replay-mode barrier invoked BEFORE delivery; returns `Proceed`, `Defer`, or `Abort`.
    export before_deliver: ?fn(u64, ReplayEvent): ReplayDecision
}

/// Evaluates `before_deliver` on `ClusterReplayHooks`, defaulting to `ReplayDecision.Proceed` when unset.
export ClusterReplayHooks.BeforeDeliver(&self, ev: ReplayEvent): ReplayDecision {
    if f := self.before_deliver {
        return f(self.ctx, ev)
    }
    return ReplayDecision.Proceed
}

/// Invokes `on_event` on `ClusterReplayHooks` if installed.
export ClusterReplayHooks.OnEvent(&self, ev: ReplayEvent) {
    if f := self.on_event {
        f(self.ctx, ev)
    }
}

/// Per-agent deterministic replay hook bundle supporting safe `dyn.SharedRef` host state.
export plain view struct ReplayHooks {
    export host: ?dyn.SharedRef
    export ctx: u64
    /// Record-mode callback invoked when an event delivers in JS-visible order.
    export on_event: ?fn(?dyn.SharedRef, u64, ReplayEvent): void
    /// Replay-mode barrier invoked BEFORE delivery; returns `Proceed`, `Defer`, or `Abort`.
    export before_deliver: ?fn(?dyn.SharedRef, u64, ReplayEvent): ReplayDecision
}

/// Empty `ReplayHooks`.
export const NoReplayHooks: ReplayHooks = ReplayHooks(
    host: none,
    ctx: 0,
    on_event: none,
    before_deliver: none,
)

/// Evaluates `before_deliver` on `ReplayHooks`, defaulting to `ReplayDecision.Proceed` when unset.
export ReplayHooks.BeforeDeliver(&self, ev: ReplayEvent): ReplayDecision {
    if f := self.before_deliver {
        return f(self.host, self.ctx, ev)
    }
    return ReplayDecision.Proceed
}

/// Invokes `on_event` on `ReplayHooks` if installed.
export ReplayHooks.OnEvent(&self, ev: ReplayEvent) {
    if f := self.on_event {
        f(self.host, self.ctx, ev)
    }
}

/// Computes a deterministic 64-bit FNV-1a hash of `bytes` for replay payload logging.
export HashReplayBytes(bytes: []u8): u64 {
    var h := ReplayFnvOffset
    for b in bytes {
        h = (h ^ u64(b)) *% ReplayFnvPrime
    }
    return h
}

/// Deterministically mixes `seed` and `val` into a 64-bit FNV-1a replay hash.
export HashReplayU64(seed: u64, val: u64): u64 {
    var h := if seed == 0 { ReplayFnvOffset } else { seed }
    var x := val
    for _ in 0..ReplayU64Bytes {
        h = (h ^ (x & 0xFF)) *% ReplayFnvPrime
        x = x >> 8
    }
    return h
}

/// Computes a deterministic replay payload hash for a JS settlement value (`word.Value`) and outcome flag.
export HashReplayValue(env: &Env, v: word.Value, is_reject: bool): u64 {
    seed := if is_reject { ReplayRejectTag } else { ReplayResolveTag }
    if word.IsString(v) {
        cl := env.s.Cells()
        res := cl.Resolve(word.RefIndex(v))
        if span := cl.SpanIn(res) {
            if bytes := cl.SpanBytes(span) {
                return HashReplayU64(seed, HashReplayBytes(bytes))
            }
        }
    }
    return HashReplayU64(seed, u64(v))
}
