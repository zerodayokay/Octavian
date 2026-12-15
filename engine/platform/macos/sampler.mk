// Why: Provides macOS target-parity stubs for Windows preemptive thread-sampling and TEB thread-ID primitives alongside portable stack-bounds capture.
// What: `ThreadHandleResult`, `ThreadSuspendResult`, `ThreadContextSnap`, `EmptyThreadContextSnap`, `TaskStackBounds`, `ThreadSampleSnap`, `CaptureTaskStackBounds`, `CurrentThreadIdTeb`, `OpenSampleThread`, `SuspendSampleThread`, `GetSampleThreadContext`, `ResumeSampleThread`, `CloseSampleThread`, and `SampleSuspendedThread`.
// How: Captures live task stack bounds via `std.runtime.StackBounds()` and returns `ENOSYS` (`78`) stubs for suspended-thread sampling.

import stdrt = std.runtime

const ErrUnsupported: i64 = 78

/// Result of opening an OS thread handle for preemptive sampling.
export struct ThreadHandleResult {
    export ok: bool
    export handle: u64
    export os_err: i64
}

/// Result of suspending or resuming a sampled OS thread.
export struct ThreadSuspendResult {
    export ok: bool
    export prev_count: u32
    export os_err: i64
}

/// Register context snapshot captured from a suspended carrier thread.
export struct ThreadContextSnap {
    export ok: bool
    export os_err: i64
    export rip: u64
    export rsp: u64
    export rbp: u64
    export rax: u64
    export rbx: u64
    export rcx: u64
    export rdx: u64
    export rsi: u64
    export rdi: u64
    export r8: u64
    export r9: u64
    export r10: u64
    export r11: u64
    export r12: u64
    export r13: u64
    export r14: u64
    export r15: u64
    export eflags: u32
}

/// Empty `ThreadContextSnap`.
export EmptyThreadContextSnap(os_err: i64): ThreadContextSnap {
    return ThreadContextSnap(
        ok: false,
        os_err: os_err,
        rip: 0,
        rsp: 0,
        rbp: 0,
        rax: 0,
        rbx: 0,
        rcx: 0,
        rdx: 0,
        rsi: 0,
        rdi: 0,
        r8: 0,
        r9: 0,
        r10: 0,
        r11: 0,
        r12: 0,
        r13: 0,
        r14: 0,
        r15: 0,
        eflags: 0,
    )
}

/// Opaque stack bounds token captured on a running task via `CaptureTaskStackBounds()`.
export struct TaskStackBounds {
    lo: u64
    hi: u64
    valid: bool
}

/// Returns an invalid empty `TaskStackBounds`.
export TaskStackBounds.Empty(): TaskStackBounds {
    return TaskStackBounds(lo: 0, hi: 0, valid: false)
}

/// True iff this token carries a valid non-empty stack range.
export TaskStackBounds.IsValid(&self): bool {
    return self.valid && self.lo != 0 && self.hi > self.lo
}

/// Low stack address bound.
export TaskStackBounds.Lo(&self): u64 {
    return self.lo
}

/// High stack address bound.
export TaskStackBounds.Hi(&self): u64 {
    return self.hi
}

/// True iff `addr` lies in `[lo, hi)`.
export TaskStackBounds.Contains(&self, addr: u64): bool {
    return self.valid && addr >= self.lo && addr < self.hi
}

/// Combined register context and copied stack slice captured while the target carrier thread was suspended.
export struct ThreadSampleSnap {
    export ok: bool
    export os_err: i64
    export ctx: ThreadContextSnap
    export stack_base: u64
    export stack_copied: int
}

/// Captures the current task's live stack bounds (`std.runtime.StackBounds()`).
export CaptureTaskStackBounds(): TaskStackBounds {
    (lo, hi) := stdrt.StackBounds()
    lo_u64 := u64(lo)
    hi_u64 := u64(hi)
    if lo_u64 == 0 || hi_u64 <= lo_u64 {
        return TaskStackBounds.Empty()
    }
    return TaskStackBounds(lo: lo_u64, hi: hi_u64, valid: true)
}

/// Fallback stub on macOS.
export CurrentThreadIdTeb(): u32 {
    return 0
}

/// macOS no-op stub for `OpenThread`.
export OpenSampleThread(tid: u32): ThreadHandleResult {
    _ = tid
    return ThreadHandleResult(ok: false, handle: 0, os_err: ErrUnsupported)
}

/// macOS no-op stub for `SuspendThread`.
export SuspendSampleThread(handle: u64): ThreadSuspendResult {
    _ = handle
    return ThreadSuspendResult(ok: false, prev_count: 0, os_err: ErrUnsupported)
}

/// macOS no-op stub for `GetThreadContext`.
export GetSampleThreadContext(handle: u64): ThreadContextSnap {
    _ = handle
    return EmptyThreadContextSnap(ErrUnsupported)
}

/// macOS no-op stub for `ResumeThread`.
export ResumeSampleThread(handle: u64): ThreadSuspendResult {
    _ = handle
    return ThreadSuspendResult(ok: false, prev_count: 0, os_err: ErrUnsupported)
}

/// macOS no-op stub for `CloseHandle` on thread sampler handles.
export CloseSampleThread(handle: u64): bool {
    _ = handle
    return false
}

/// macOS no-op stub for `SampleSuspendedThread`.
export SampleSuspendedThread(handle: u64, bounds: &TaskStackBounds, stack_dst: mut []u8): ThreadSampleSnap {
    _ = handle
    _ = bounds
    _ = stack_dst
    return ThreadSampleSnap(
        ok: false,
        os_err: ErrUnsupported,
        ctx: EmptyThreadContextSnap(ErrUnsupported),
        stack_base: 0,
        stack_copied: 0,
    )
}
