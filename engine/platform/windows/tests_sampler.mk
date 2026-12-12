// Why: Verifies Win32 TEB thread-ID lookup, handle lifecycle guards, and live suspended stack/context capture.
// What: Three `test` blocks checking `CurrentThreadIdTeb()` against `GetCurrentThreadId()`, `OpenSampleThread`/`SuspendSampleThread`/`GetSampleThreadContext`/`ResumeSampleThread`, and `SampleSuspendedThread` on a dedicated carrier.
// How: Runs a foreign worker thread and a dedicated carrier task in a scope to validate captured `rip`/`rsp` and bounded stack bytes.

import std.atomic
import stdrt = std.runtime

// Test-only Win32 reference oracle for verifying CurrentThreadIdTeb() (gs:[0x48]) matches GetCurrentThreadId().
extern GetCurrentThreadId(): u32

struct TebCheckState {
    teb_tid: atomic.Atomic[u32]
    win_tid: atomic.Atomic[u32]
    ready: atomic.Atomic[u32]
    stop: atomic.Atomic[u32]
}

ForeignTebWorker(sh: &TebCheckState) {
    t_teb := CurrentThreadIdTeb()
    var t_win: u32 = 0
    unsafe "invariant: GetCurrentThreadId takes no arguments and reads the current Win32 thread ID; established by: Win32 kernel32 ABI" {
        t_win = GetCurrentThreadId()
    }
    // release; pairs with Acquire loads in main test
    sh.teb_tid.Store(t_teb, atomic.Release)
    sh.win_tid.Store(t_win, atomic.Release)
    sh.ready.Store(1, atomic.Release)
    for sh.stop.Load(atomic.Acquire) == 0 {
        atomic.Pause()
    }
}

SamplerDriverCheck(sh: &TebCheckState, out_ok: &atomic.Atomic[u32]) {
    for sh.ready.Load(atomic.Acquire) == 0 {
        atomic.Pause()
    }
    tid := sh.teb_tid.Load(atomic.Acquire)
    h := OpenSampleThread(tid)
    if !h.ok || h.handle == 0 {
        sh.stop.Store(1, atomic.Release)
        out_ok.Store(2, atomic.Release)
        return
    }
    s := SuspendSampleThread(h.handle)
    if !s.ok {
        _ = CloseSampleThread(h.handle)
        sh.stop.Store(1, atomic.Release)
        out_ok.Store(3, atomic.Release)
        return
    }
    ctx := GetSampleThreadContext(h.handle)
    r := ResumeSampleThread(h.handle)
    closed := CloseSampleThread(h.handle)
    sh.stop.Store(1, atomic.Release)
    if ctx.ok && ctx.rip != 0 && ctx.rsp != 0 && r.ok && closed {
        out_ok.Store(1, atomic.Release)
    } else {
        out_ok.Store(4, atomic.Release)
    }
}

test "windows native CurrentThreadIdTeb matches GetCurrentThreadId and sampler guards" {
    t_teb := CurrentThreadIdTeb()
    var t_win: u32 = 0
    unsafe "invariant: GetCurrentThreadId takes no arguments and reads the current Win32 thread ID; established by: Win32 kernel32 ABI" {
        t_win = GetCurrentThreadId()
    }
    Assert(t_teb != 0 && t_teb == t_win)

    bounds := CaptureTaskStackBounds()
    Assert(bounds.IsValid() && bounds.Hi() > bounds.Lo())
    Assert(!TaskStackBounds.Empty().IsValid())

    // G1 zero-handle and zero-tid guards.
    Assert(!OpenSampleThread(0).ok)
    Assert(!SuspendSampleThread(0).ok)
    Assert(!GetSampleThreadContext(0).ok)
    Assert(!ResumeSampleThread(0).ok)
    Assert(!CloseSampleThread(0))
    var scratch: [64]u8 = [0; 64]
    Assert(!SampleSuspendedThread(0, &bounds, mut scratch).ok)
}

test "windows native OpenThread SuspendThread GetThreadContext ResumeThread CloseHandle on foreign thread" {
    sh := TebCheckState(
        teb_tid: atomic.Atomic[u32].New(0),
        win_tid: atomic.Atomic[u32].New(0),
        ready: atomic.Atomic[u32].New(0),
        stop: atomic.Atomic[u32].New(0),
    )
    out_ok := atomic.Atomic[u32].New(0)
    Assert(WithForeignThread(&sh, &out_ok, ForeignTebWorker, SamplerDriverCheck))
    Assert(out_ok.Load(atomic.Acquire) == 1)
    teb_tid := sh.teb_tid.Load(atomic.Acquire)
    win_tid := sh.win_tid.Load(atomic.Acquire)
    Assert(teb_tid != 0 && teb_tid == win_tid && teb_tid != CurrentThreadIdTeb())
}

struct DedSamplerShared {
    tid: atomic.Atomic[u32]
    bounds_ready: atomic.Atomic[u32]
    stop: atomic.Atomic[u32]
    bounds: atomic.Spin[TaskStackBounds]
    spin_sum: atomic.Atomic[u64]
}

DedTargetTask(sh: &DedSamplerShared) {
    tid := CurrentThreadIdTeb()
    b := CaptureTaskStackBounds()
    {
        var g := sh.bounds.Lock()
        defer g.Unlock()
        *g.Mut() = b
    }
    sh.tid.Store(tid, atomic.Release)
    sh.bounds_ready.Store(1, atomic.Release)

    var acc: u64 = 1
    for sh.stop.Load(atomic.Acquire) == 0 {
        acc = (acc *% 6364136223846793005) +% 1
        atomic.Pause()
    }
    sh.spin_sum.Store(acc, atomic.Release)
}

test "windows native SampleSuspendedThread copies live stack slice and context on dedicated carrier" (sys: &System) {
    ded := stdrt.Dedicated(sys.io)
    sh := DedSamplerShared(
        tid: atomic.Atomic[u32].New(0),
        bounds_ready: atomic.Atomic[u32].New(0),
        stop: atomic.Atomic[u32].New(0),
        bounds: atomic.Spin[TaskStackBounds].New(TaskStackBounds.Empty()),
        spin_sum: atomic.Atomic[u64].New(0),
    )
    scope sc := ded.Scope() {
        sc.go DedTargetTask(&sh)
        for sh.bounds_ready.Load(atomic.Acquire) == 0 {
            atomic.Pause()
        }
        tid := sh.tid.Load(atomic.Acquire)
        Assert(tid != 0 && tid != CurrentThreadIdTeb())
        var g := sh.bounds.Lock()
        b := *g.Ref()
        g.Unlock()
        Assert(b.IsValid())

        h := OpenSampleThread(tid)
        Assert(h.ok && h.handle != 0)
        var stack_buf: [4096]u8 = [0; 4096]
        snap := SampleSuspendedThread(h.handle, &b, mut stack_buf)
        closed := CloseSampleThread(h.handle)
        sh.stop.Store(1, atomic.Release)

        Assert(closed)
        Assert(snap.ok && snap.ctx.ok && snap.ctx.rip != 0)
        Assert(b.Contains(snap.ctx.rsp))
        Assert(snap.stack_copied > 0 && snap.stack_copied <= 4096)
        Assert(snap.stack_base >= snap.ctx.rsp && snap.stack_base < b.Hi())
    }
    Assert(sh.spin_sum.Load(atomic.Acquire) != 0)
}
