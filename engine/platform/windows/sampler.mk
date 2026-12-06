// Why: Implements Win32 carrier-thread suspension, `CONTEXT` register capture, bounded stack copying, and TEB thread-ID lookup for preemptive profiling.
// What: `ThreadHandleResult`, `ThreadSuspendResult`, `ThreadContextSnap`, `EmptyThreadContextSnap`, `TaskStackBounds`, `ThreadSampleSnap`, `CaptureTaskStackBounds`, `CurrentThreadIdTeb`, `OpenSampleThread`, `SuspendSampleThread`, `GetSampleThreadContext`, `ResumeSampleThread`, `CloseSampleThread`, and `SampleSuspendedThread`.
// How: Reads the current thread ID from `gs:[0x48]`, validates target stack ranges via opaque `TaskStackBounds`, and suspends/copies `[rsp_aligned, bounds.hi)` with zero allocations or locks before immediately resuming.

import std.raw
import stdrt = std.runtime

extern OpenThread(desired_access: u32, inherit_handle: i32, thread_id: u32): uint
extern SuspendThread(h_thread: uint): u32
extern GetThreadContext(h_thread: uint, lp_context: *u8): i32
extern ResumeThread(h_thread: uint): u32

const ThreadSuspendResume: u32 = 0x0002
const ThreadGetContext: u32 = 0x0008
const ThreadQueryInformation: u32 = 0x0040
const ThreadSampleAccess: u32 = ThreadSuspendResume | ThreadGetContext | ThreadQueryInformation
const SuspendFailed: u32 = 0xFFFF_FFFF

// AMD64 Win32 CONTEXT_CONTROL | CONTEXT_INTEGER = 0x0010_0000 | 0x0001 | 0x0002.
const ContextAmd64ControlInteger: u32 = 0x0010_0003
const ContextU64Words: int = 154
const ContextBufWords: int = 156

// Win64 CONTEXT u64 word offsets (from winnt.h _CONTEXT on _M_AMD64).
const CtxOffFlags: int = 6
const CtxOffSegSsEFlags: int = 8
const CtxOffRax: int = 15
const CtxOffRcx: int = 16
const CtxOffRdx: int = 17
const CtxOffRbx: int = 18
const CtxOffRsp: int = 19
const CtxOffRbp: int = 20
const CtxOffRsi: int = 21
const CtxOffRdi: int = 22
const CtxOffR8: int = 23
const CtxOffR9: int = 24
const CtxOffR10: int = 25
const CtxOffR11: int = 26
const CtxOffR12: int = 27
const CtxOffR13: int = 28
const CtxOffR14: int = 29
const CtxOffR15: int = 30
const CtxOffRip: int = 31

/// Result of opening an OS thread handle for preemptive sampling.
export struct ThreadHandleResult {
    /// True iff a valid OS thread handle was opened.
    export ok: bool
    /// OS thread handle (`HANDLE` on Windows, `0` on Linux/failure).
    export handle: u64
    /// OS error code (`GetLastError` on Windows) on failure, or `0`.
    export os_err: i64
}

/// Result of suspending or resuming a sampled OS thread.
export struct ThreadSuspendResult {
    /// True iff the suspend/resume call succeeded.
    export ok: bool
    /// Previous suspend count returned by the OS (`0` on Linux/failure).
    export prev_count: u32
    /// OS error code on failure, or `0`.
    export os_err: i64
}

/// Register context snapshot captured from a suspended x86-64 carrier thread.
export struct ThreadContextSnap {
    /// True iff `GetThreadContext` succeeded.
    export ok: bool
    /// OS error code on failure, or `0`.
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

/// Opaque stack bounds token captured on a running task via `CaptureTaskStackBounds()`,
/// preventing safe code from forging arbitrary read ranges.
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

/// Low stack address bound (reservation bottom).
export TaskStackBounds.Lo(&self): u64 {
    return self.lo
}

/// High stack address bound (stack top).
export TaskStackBounds.Hi(&self): u64 {
    return self.hi
}

/// True iff `addr` lies in `[lo, hi)`.
export TaskStackBounds.Contains(&self, addr: u64): bool {
    return self.valid && addr >= self.lo && addr < self.hi
}

/// Combined register context and copied stack slice captured while the target carrier thread was suspended.
export struct ThreadSampleSnap {
    /// True iff suspend, context read, and resume all succeeded.
    export ok: bool
    /// OS error code on failure, or `0`.
    export os_err: i64
    /// Captured register context.
    export ctx: ThreadContextSnap
    /// Virtual address corresponding to byte 0 of `stack_dst[0..stack_copied]`.
    export stack_base: u64
    /// Number of bytes copied into `stack_dst`.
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

/// Reads the current Win64 thread's OS Thread ID directly from TEB `gs:[0x48]` (`ClientId.UniqueThread`)
/// without an OS call.
export CurrentThreadIdTeb(): u32 {
    if Target.arch != Arch.X64 {
        return 0
    }
    var tid: u32 = 0
    unsafe "invariant: on Win64 x86-64, gs:[0x48] is TEB.ClientId.UniqueThread (DWORD), a live readable per-thread slot; established by: Target.arch == Arch.X64 guard and Win64 TEB ABI" {
        asm("mov {tid:e}, dword ptr gs:[0x48]", tid: out(reg) tid, options(readonly, nostack, preserves_flags))
    }
    return tid
}

enum WinThreadOpKind {
    Open
    Suspend
    Resume
    Close
}

// Single audited Win32 thread handle lifecycle boundary (`OpenThread`, `SuspendThread`, `ResumeThread`, `CloseHandle`).
WinThreadOp(kind: WinThreadOpKind, tid: u32, handle: u64): (ok: bool, val: u64, err: u32) {
    var ok := false
    var val: u64 = 0
    var err: u32 = 0
    unsafe "invariant: Open receives tid != 0; Suspend/Resume/Close receive a live Windows thread HANDLE opened by OpenSampleThread (closed at most once); GetLastError is read before any suspension (CS44); established by: caller guards and Win32 kernel32 ABI" {
        match kind {
            .Open {
                h := OpenThread(ThreadSampleAccess, 0, tid)
                if h == 0 {
                    err = GetLastError()
                } else {
                    ok = true
                    val = u64(h)
                }
            }
            .Suspend {
                prev := SuspendThread(Trunc[uint](handle))
                if prev == SuspendFailed {
                    err = GetLastError()
                } else {
                    ok = true
                    val = u64(prev)
                }
            }
            .Resume {
                prev := ResumeThread(Trunc[uint](handle))
                if prev == SuspendFailed {
                    err = GetLastError()
                } else {
                    ok = true
                    val = u64(prev)
                }
            }
            .Close {
                closed := CloseHandle(Trunc[uint](handle))
                ok = closed != 0
            }
        }
    }
    return (ok: ok, val: val, err: err)
}

/// Opens a thread handle for preemptive sampling with `THREAD_SUSPEND_RESUME | THREAD_GET_CONTEXT | THREAD_QUERY_INFORMATION`.
/// Caller must close a successful handle via `CloseSampleThread`.
export OpenSampleThread(tid: u32): ThreadHandleResult {
    if tid == 0 {
        return ThreadHandleResult(ok: false, handle: 0, os_err: ErrInvalidParam)
    }
    res := WinThreadOp(WinThreadOpKind.Open, tid, 0)
    if !res.ok {
        return ThreadHandleResult(ok: false, handle: 0, os_err: i64(res.err))
    }
    return ThreadHandleResult(ok: true, handle: res.val, os_err: 0)
}

/// Suspends the target thread opened by `OpenSampleThread`.
export SuspendSampleThread(handle: u64): ThreadSuspendResult {
    if handle == 0 {
        return ThreadSuspendResult(ok: false, prev_count: 0, os_err: ErrInvalidParam)
    }
    res := WinThreadOp(WinThreadOpKind.Suspend, 0, handle)
    if !res.ok {
        return ThreadSuspendResult(ok: false, prev_count: 0, os_err: i64(res.err))
    }
    return ThreadSuspendResult(ok: true, prev_count: Trunc[u32](res.val), os_err: 0)
}

/// Resumes a thread previously suspended by `SuspendSampleThread`.
export ResumeSampleThread(handle: u64): ThreadSuspendResult {
    if handle == 0 {
        return ThreadSuspendResult(ok: false, prev_count: 0, os_err: ErrInvalidParam)
    }
    res := WinThreadOp(WinThreadOpKind.Resume, 0, handle)
    if !res.ok {
        return ThreadSuspendResult(ok: false, prev_count: 0, os_err: i64(res.err))
    }
    return ThreadSuspendResult(ok: true, prev_count: Trunc[u32](res.val), os_err: 0)
}

/// Closes a thread handle opened by `OpenSampleThread`.
export CloseSampleThread(handle: u64): bool {
    if handle == 0 {
        return false
    }
    return WinThreadOp(WinThreadOpKind.Close, 0, handle).ok
}

// Single audited Win32 suspended context-read and bounded stack-copy helper.
// Allocates nothing, takes no lock, and reads no cage word.
WinSampleCaptureOp(
    handle: u64,
    copy_stack: bool,
    bounds: &TaskStackBounds,
    stack_dst: mut []u8,
): (ctx: ThreadContextSnap, stack_base: u64, stack_copied: int) {
    var buf: [ContextBufWords]u64 = [0; ContextBufWords]
    var start: int = 0
    var ok_i: i32 = 0
    var err: u32 = 0
    var copied: int = 0
    var copy_base: u64 = 0
    unsafe "invariant: buf holds 156 u64s (1248 bytes >= 8-aligned), so advancing by 1 u64 when (addr & 15) != 0 yields a 16-byte aligned 1232-byte Win64 CONTEXT buffer live across GetThreadContext; when copy_stack is true the target thread is suspended above with live task stack [bounds.lo, bounds.hi), aligned_rsp lies inside [bounds.lo, bounds.hi), and want <= stack_dst.Len(); GetLastError is read before any suspension (CS44); established by: stack array capacity, SuspendSampleThread, bounds.valid from CaptureTaskStackBounds, and min(avail, stack_dst.Len())" {
        addr := raw.Addr(raw.Of(&buf[0]))
        if (addr & 15) != 0 {
            start = 1
        }
        buf[start + CtxOffFlags] = u64(ContextAmd64ControlInteger)
        ok_i = GetThreadContext(Trunc[uint](handle), raw.PtrCast[u64, u8](raw.OfMut(mut buf[start])))
        if ok_i == 0 {
            err = GetLastError()
        } else if copy_stack && bounds.valid && bounds.hi > bounds.lo && stack_dst.Len() > 0 {
            rsp := buf[start + CtxOffRsp]
            aligned_rsp := (rsp +% 7) & 0xFFFF_FFFF_FFFF_FFF8
            if aligned_rsp >= bounds.lo && aligned_rsp < bounds.hi {
                avail := bounds.hi -% aligned_rsp
                cap_u64 := Trunc[u64](Cast[uint](stack_dst.Len()))
                want_u64 := if avail < cap_u64 { avail } else { cap_u64 }
                want := Cast[int](want_u64)
                if want > 0 && want <= stack_dst.Len() {
                    copy_base = aligned_rsp
                    copied = want
                    raw.Copy(raw.DataMut(stack_dst), raw.FromAddr[u8](Trunc[uint](copy_base)), want)
                }
            }
        }
    }
    if ok_i == 0 {
        return (ctx: EmptyThreadContextSnap(i64(err)), stack_base: 0, stack_copied: 0)
    }
    ctx := ThreadContextSnap(
        ok: true,
        os_err: 0,
        rip: buf[start + CtxOffRip],
        rsp: buf[start + CtxOffRsp],
        rbp: buf[start + CtxOffRbp],
        rax: buf[start + CtxOffRax],
        rbx: buf[start + CtxOffRbx],
        rcx: buf[start + CtxOffRcx],
        rdx: buf[start + CtxOffRdx],
        rsi: buf[start + CtxOffRsi],
        rdi: buf[start + CtxOffRdi],
        r8: buf[start + CtxOffR8],
        r9: buf[start + CtxOffR9],
        r10: buf[start + CtxOffR10],
        r11: buf[start + CtxOffR11],
        r12: buf[start + CtxOffR12],
        r13: buf[start + CtxOffR13],
        r14: buf[start + CtxOffR14],
        r15: buf[start + CtxOffR15],
        eflags: Trunc[u32](buf[start + CtxOffSegSsEFlags] >> 32),
    )
    return (ctx: ctx, stack_base: copy_base, stack_copied: copied)
}

/// Reads control and integer registers from a suspended thread.
/// Allocates nothing and takes no lock.
export GetSampleThreadContext(handle: u64): ThreadContextSnap {
    if handle == 0 {
        return EmptyThreadContextSnap(ErrInvalidParam)
    }
    empty_bounds := TaskStackBounds.Empty()
    var empty_dst: [0]u8 = []
    return WinSampleCaptureOp(handle, false, &empty_bounds, mut empty_dst[..]).ctx
}

/// Atomically performs the suspended sample capture:
/// suspends `handle`, reads `CONTEXT`, copies only `[rsp_aligned, min(bounds.hi, rsp_aligned + stack_dst.Len()))`
/// into `stack_dst` while suspended (zero allocations, zero locks, zero cage reads), and immediately resumes `handle`.
/// Precondition: the target task whose `bounds` was captured via `CaptureTaskStackBounds()` remains live on that stack
/// across this call (guarded by `SampleTarget`'s atomic lease protocol in `engine/api/profiler/sampler.mk`).
export SampleSuspendedThread(handle: u64, bounds: &TaskStackBounds, stack_dst: mut []u8): ThreadSampleSnap {
    if handle == 0 {
        return ThreadSampleSnap(
            ok: false,
            os_err: ErrInvalidParam,
            ctx: EmptyThreadContextSnap(ErrInvalidParam),
            stack_base: 0,
            stack_copied: 0,
        )
    }
    susp := SuspendSampleThread(handle)
    if !susp.ok {
        return ThreadSampleSnap(
            ok: false,
            os_err: susp.os_err,
            ctx: EmptyThreadContextSnap(susp.os_err),
            stack_base: 0,
            stack_copied: 0,
        )
    }
    // Suspended window: allocate NOTHING, take NO lock, read NO cage word.
    cap := WinSampleCaptureOp(handle, true, bounds, stack_dst)
    res := ResumeSampleThread(handle)
    if !cap.ctx.ok {
        return ThreadSampleSnap(ok: false, os_err: cap.ctx.os_err, ctx: cap.ctx, stack_base: 0, stack_copied: 0)
    }
    if !res.ok {
        return ThreadSampleSnap(ok: false, os_err: res.os_err, ctx: cap.ctx, stack_base: cap.stack_base, stack_copied: cap.stack_copied)
    }
    return ThreadSampleSnap(ok: true, os_err: 0, ctx: cap.ctx, stack_base: cap.stack_base, stack_copied: cap.stack_copied)
}
