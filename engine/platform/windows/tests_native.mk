// Why: Verifies Win32 virtual-memory lifecycle calls, foreign OS thread spawn/join, crash-record mappings, monotonic timestamps, and dual-view W^X page assertions.
// What: Five `test` blocks covering `VmReserve`/`VmCommit`/`VmProtect`/`VmDecommit`/`VmRelease`, `WithForeignThread`, `CrashMapOpen`/`CrashMapClose`, `MonotonicNanos`, and `VmCodePageMatches`.
// How: Uses `VmQuery` after each memory transition and `WithForeignThread` with release/acquire atomics to verify foreign OS thread synchronization.

import oct_base.bits
import std.atomic
import std.fs
import std.raw

test "windows native vm reserve commit protect decommit release" {
    Assert(Layer() == 2)

    // Reserve 128 KiB (2 x 64 KiB).
    res := VmReserve(131072)
    Assert(res.ok && res.addr != 0)
    Assert((res.addr & 65535) == 0)

    q0 := VmQuery(res.addr)
    Assert(q0.ok && q0.is_reserved && !q0.is_committed && q0.prot == ProtNone)

    // Commit first 32 KiB.
    c := VmCommit(res.addr, 32768)
    Assert(c.ok)
    q1 := VmQuery(res.addr)
    Assert(q1.ok && !q1.is_reserved && q1.is_committed && q1.prot == ProtReadWrite)

    // Protect Read -> None -> ReadWrite.
    p1 := VmProtect(res.addr, 32768, ProtRead)
    Assert(p1.ok)
    q2 := VmQuery(res.addr)
    Assert(q2.ok && q2.is_committed && q2.prot == ProtRead)

    p2 := VmProtect(res.addr, 32768, ProtNone)
    Assert(p2.ok)
    q3 := VmQuery(res.addr)
    Assert(q3.ok && q3.is_committed && q3.prot == ProtNone)

    p3 := VmProtect(res.addr, 32768, ProtReadWrite)
    Assert(p3.ok)
    q4 := VmQuery(res.addr)
    Assert(q4.ok && q4.is_committed && q4.prot == ProtReadWrite)

    // Guard tail at +64 KiB stays MEM_RESERVE / PAGE_NOACCESS.
    qg := VmQuery(res.addr +% 65536)
    Assert(qg.ok && qg.is_reserved && !qg.is_committed && qg.prot == ProtNone)

    // Decommit and verify back to MEM_RESERVE.
    d := VmDecommit(res.addr, 32768)
    Assert(d.ok)
    q5 := VmQuery(res.addr)
    Assert(q5.ok && q5.is_reserved && !q5.is_committed && q5.prot == ProtNone)

    // Release entire reservation.
    rel := VmRelease(res.addr, 131072)
    Assert(rel.ok)

    // Invalid zero-size calls fail cleanly without panic.
    Assert(VmQuerySupported)
    Assert(NativeProtFromWin(0x40) == ProtOther) // PAGE_EXECUTE_READWRITE must never alias ProtNone
    Assert(NativeProtFromWin(0) == ProtOther)
    Assert(!VmReserve(0).ok)
    Assert(!VmCommit(0, 4096).ok)
    Assert(!VmDecommit(0, 4096).ok)
    Assert(!VmProtect(0, 4096, ProtRead).ok)
    Assert(!VmRelease(0, 4096).ok)
    Assert(!VmRelease(4096, 0).ok)
}

ForeignCounterWorker(arg: u64) {
    unsafe "invariant: arg is the address of a live atomic.Atomic[u32] kept alive until JoinForeignThread; established by: test caller" {
        p := raw.FromAddr[atomic.Atomic[u32]](Trunc[uint](arg))
        // release; pairs with acquire load after JoinForeignThread
        (*p).Store(42, atomic.Release)
    }
}

test "windows native SpawnForeignThread and JoinForeignThread" {
    var flag := atomic.Atomic[u32].New(0)
    var addr: u64 = 0
    unsafe "invariant: flag lives in this test frame until JoinForeignThread returns; established by: local variable lifetime" {
        addr = u64(raw.Addr(raw.Of(&flag)))
    }
    ft := SpawnForeignThread(ForeignCounterWorker, addr)
    Assert(ft.ok && ft.handle != 0 && ft.os_err == 0)
    Assert(JoinForeignThread(ft))
    // acquire; pairs with release store in ForeignCounterWorker
    Assert(flag.Load(atomic.Acquire) == 42)
    Assert(!JoinForeignThread(ForeignThread(ok: false, handle: 0, os_err: 0)))
}

struct WithForeignShared {
    ping: atomic.Atomic[u32]
    pong: atomic.Atomic[u32]
}

WithForeignRemote(sh: &WithForeignShared) {
    // acquire; pairs with Release store in WithForeignLocal
    for sh.ping.Load(atomic.Acquire) == 0 {
        atomic.Pause()
    }
    // release; pairs with Acquire load in WithForeignShared check
    sh.pong.Store(77, atomic.Release)
}

WithForeignLocal(sh: &WithForeignShared, val: u32) {
    // release; pairs with Acquire load in WithForeignRemote
    sh.ping.Store(val, atomic.Release)
}

test "windows native WithForeignThread joins foreign thread before returning" {
    sh := WithForeignShared(
        ping: atomic.Atomic[u32].New(0),
        pong: atomic.Atomic[u32].New(0),
    )
    Assert(WithForeignThread(&sh, Cast[u32](13), WithForeignRemote, WithForeignLocal))
    // acquire; pairs with Release store in WithForeignRemote
    Assert(sh.pong.Load(atomic.Acquire) == 77)
}

test "windows native CrashMapOpen CrashMapClose and MonotonicNanos" (sys: &System) {
    t1 := MonotonicNanos()
    t2 := MonotonicNowNs()
    t3 := MonotonicNowNs()
    Assert(t1 > 0 && t2 >= t1 && t3 >= t2)

    Assert(!CrashMapOpen("", 4096).ok)
    Assert(!CrashMapOpen("bad\x00path", 4096).ok)
    Assert(!CrashMapOpen("unused.bin", 0).ok)
    Assert(!CrashMapClose(CrashMapResult(ok: false, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: 0)))

    (file: f, path: tmp_path) := fs.CreateTemp(sys.arena, sys.io, "", "oct_natmap_") else {
        Assert(false)
        return
    }
    f.Close(sys.io) else {
        f.Abandon()
        Assert(false)
        return
    }
    defer fs.Remove(sys.io, tmp_path) else {}

    m := CrashMapOpen(tmp_path, 4096)
    Assert(m.ok && m.addr != 0 && m.size == 4096)
    unsafe "invariant: m.addr points to 4096 mapped bytes valid until CrashMapClose; established by: CrashMapOpen" {
        p := raw.FromAddr[u64](Trunc[uint](m.addr))
        raw.Write[u64](p, 0xCAFE_BABE_1234_5678)
    }
    Assert(CrashMapClose(m))

    data := fs.ReadBytes(sys.arena, sys.io, tmp_path) else {
        Assert(false)
        return
    }
    Assert(data.Len() == 4096)
    Assert(bits.ReadU64LE(data, 0).Must() == 0xCAFE_BABE_1234_5678)
}

test "native: CT8.3 code pages require exact committed RX and RW protections on their two views" {
    Assert(WinCodePageMatches(MemCommit, PageExecuteRead, true))
    Assert(WinCodePageMatches(MemCommit, PageReadWrite, false))
    Assert(!WinCodePageMatches(MemReserve, PageExecuteRead, true))
    Assert(!WinCodePageMatches(MemReserve, PageReadWrite, false))
    // PAGE_EXECUTE, PAGE_EXECUTE_READWRITE, PAGE_EXECUTE_WRITECOPY, guarded RX, R and RW: the executable view is
    // never writable and never anything but RX.
    for prot in [u32(0x10), 0x40, 0x80, 0x120, PageReadOnly, PageReadWrite] {
        Assert(!WinCodePageMatches(MemCommit, prot, true))
    }
    // PAGE_WRITECOPY, PAGE_EXECUTE_READWRITE, RX, R and guarded RW: the writable alias is never executable.
    for prot in [u32(0x08), 0x40, PageExecuteRead, PageReadOnly, 0x104] {
        Assert(!WinCodePageMatches(MemCommit, prot, false))
    }
}
