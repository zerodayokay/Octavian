// Why: oct_exec cannot import Io or embedder layers directly, so host clock, event-loop,
// and ES module loader callbacks cross the runtime boundary as typed hook structs.
// What: ClockHooks, HostEventLoopHooks, HostModuleStatus, HostModuleKind* constants,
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

/// Module payload kind: standard ECMAScript JavaScript source (`HostModuleHooks.load_module`).
export const HostModuleKindJs: u8 = 0

/// Module payload kind: TypeScript source (`HostModuleHooks.load_module`).
export const HostModuleKindTs: u8 = 1

/// Module payload kind: JSON module source (`HostModuleHooks.load_module`).
export const HostModuleKindJson: u8 = 2

/// Module payload kind: host-provided synthetic module (`HostModuleHooks.load_module`).
export const HostModuleKindSynthetic: u8 = 3

/// Host ES module resolution, loading, `import.meta`, dynamic `import()`, and CSP hooks.
export plain view struct HostModuleHooks {
    /// Type-erased shared host state (`none` for pure C ABI or test hooks).
    export host: ?dyn.SharedRef
    /// Opaque host context word passed to callbacks.
    export ctx: u64
    /// Resolves `(referrer_id, specifier_word, attributes_word)` to a canonical module id (`out_module_id`).
    export resolve_module: ?fn(?dyn.SharedRef, u64, mut Env, u32, word.Value, word.Value, mut u32): HostModuleStatus
    /// Loads source bytes for `module_id` into `out_source` and sets `out_kind` (`HostModuleKind*`).
    export load_module: ?fn(?dyn.SharedRef, u64, mut Env, u32, mut List[u8], mut u8): HostModuleStatus
    /// Populates host-defined properties on the `import.meta` object word for `module_id` (`ECMA-262 16.2.1.12`).
    export init_import_meta: ?fn(?dyn.SharedRef, u64, mut Env, u32, word.Value): HostModuleStatus
    /// Performs `HostLoadImportedModule` / dynamic `import(specifier, options)`, returning a Promise word or sentinel.
    export import_dynamic: ?fn(?dyn.SharedRef, u64, mut Env, u32, word.Value, word.Value): word.Value
    /// Enforces CSP `HostEnsureCanCompileStrings` (`ECMA-262 19.2.1.2`); returns `Ok` to allow or `Throw` to reject.
    export ensure_can_compile_strings: ?fn(?dyn.SharedRef, u64, mut Env, word.Value, bool): HostModuleStatus
}
