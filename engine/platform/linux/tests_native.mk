// Why: Verifies Linux virtual-memory operations, `/proc/self/maps` page queries, foreign OS threads, crash-record mappings, monotonic clocks, and ETW stubs.
// What: `TestFixedUnwindLookup` helper and six `test` blocks covering VM lifecycle, foreign thread spawn/join, crash-map round-trips, `/proc/self/maps` verification, and ETW no-ops.
// How: Exercises live `mmap`/`mprotect`/`madvise`/`clone` calls and checks `/proc/self/maps` permissions after each state transition.

import oct_base.bits
import std.atomic
import std.fs
import std.raw

LinuxForeignCounterWorker(arg: u64) {
    unsafe "invariant: arg is the address of a live atomic.Atomic[u32] kept alive until JoinForeignThread; established by: test caller" {
        p := raw.FromAddr[atomic.Atomic[u32]](Trunc[uint](arg))
        // release; pairs with acquire load after JoinForeignThread
        (*p).Store(42, atomic.Release)
    }
}

test "linux native vm layer and error guards" {
    Assert(Layer() == 2)
    Assert(VmQuerySupported)
    Assert(!VmReserve(0).ok)
    Assert(!VmReserve(123).ok)
    Assert(!VmCommit(0, 4096).ok)
    Assert(!VmDecommit(0, 4096).ok)
    Assert(!VmProtect(0, 4096, ProtRead).ok)
    Assert(!VmRelease(0, 4096).ok)
    Assert(!VmRelease(4096, 0).ok)
    Assert(!JoinForeignThread(ForeignThread(ok: false, handle: 0, os_err: 0)))
    Assert(!CrashMapOpen("", 4096).ok)
    Assert(!CrashMapOpen("x", 0).ok)
    Assert(!CrashMapClose(CrashMapResult(ok: false, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: 0)))
}

test "linux native SpawnForeignThread and JoinForeignThread" {
    var flag := atomic.Atomic[u32].New(0)
    var addr: u64 = 0
    unsafe "invariant: flag lives in this test frame until JoinForeignThread returns; established by: local variable lifetime" {
        addr = u64(raw.Addr(raw.Of(&flag)))
    }
    ft := SpawnForeignThread(LinuxForeignCounterWorker, addr)
    Assert(ft.ok && ft.handle != 0 && ft.os_err == 0)
    Assert(JoinForeignThread(ft))
    // acquire; pairs with release store in LinuxForeignCounterWorker
    Assert(flag.Load(atomic.Acquire) == 42)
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

test "linux native WithForeignThread joins foreign thread before returning" {
    sh := WithForeignShared(
        ping: atomic.Atomic[u32].New(0),
        pong: atomic.Atomic[u32].New(0),
    )
    Assert(WithForeignThread(&sh, Cast[u32](13), WithForeignRemote, WithForeignLocal))
    // acquire; pairs with Release store in WithForeignRemote
    Assert(sh.pong.Load(atomic.Acquire) == 77)
}

test "linux native CrashMapOpen CrashMapClose and MonotonicNanos" (sys: &System) {
    t1 := MonotonicNanos()
    t2 := MonotonicNowNs()
    t3 := MonotonicNowNs()
    Assert(t1 > 0 && t2 >= t1 && t3 >= t2)

    (file: f, path: tmp_path) := fs.CreateTemp(sys.arena, sys.io, "", "oct_linmap_") else {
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

test "linux /proc/self/maps parser and VmQuery / VmCodePageMatches (O10)" {
    rw := ParseProcMapsLine("7f1234000000-7f1234010000 rw-p 00000000 00:00 0".AsBytes()).Must()
    Assert(rw.start == 0x7f12_3400_0000 && rw.end == 0x7f12_3401_0000 && rw.read && rw.write && !rw.exec)
    rx := ParseProcMapsLine("00400000-00410000 r-xp 00001000 08:01 12345 /usr/bin/octavian".AsBytes()).Must()
    Assert(rx.start == 0x400000 && rx.end == 0x410000 && rx.read && !rx.write && rx.exec)
    none_p := ParseProcMapsLine("7f0000000000-7f0000010000 ---p 00000000 00:00 0".AsBytes()).Must()
    Assert(!none_p.read && !none_p.write && !none_p.exec)
    Assert(ParseProcMapsLine("".AsBytes()).IsNone())
    Assert(ParseProcMapsLine("nothex-1000 rw-p".AsBytes()).IsNone())
    Assert(ParseProcMapsLine("2000-1000 rw-p 0".AsBytes()).IsNone())
    Assert(ParseProcMapsLine("1000-2000 ???p 0".AsBytes()).IsNone())

    // Live VmReserve -> VmCommit -> VmProtect -> VmDecommit -> VmRelease verified via /proc/self/maps.
    res := VmReserve(65536)
    Assert(res.ok && res.addr != 0)
    q0 := VmQuery(res.addr)
    Assert(q0.ok && q0.is_reserved && !q0.is_committed && q0.prot == ProtNone)
    Assert(VmCommit(res.addr, 4096).ok)
    q1 := VmQuery(res.addr)
    Assert(q1.ok && !q1.is_reserved && q1.is_committed && q1.prot == ProtReadWrite)
    Assert(VmCodePageMatches(res.addr, false) && !VmCodePageMatches(res.addr, true))
    Assert(VmProtect(res.addr, 4096, ProtRead).ok)
    q2 := VmQuery(res.addr)
    Assert(q2.ok && q2.is_committed && q2.prot == ProtRead)
    Assert(VmDecommit(res.addr, 4096).ok)
    q3 := VmQuery(res.addr)
    Assert(q3.ok && q3.is_reserved && !q3.is_committed && q3.prot == ProtNone)
    Assert(VmRelease(res.addr, 65536).ok)
}

/// The fixed Win64 table has no native lookup on Linux.
export TestFixedUnwindLookup(pc: u64, base: u64, row: u64): bool {
    _ = pc
    _ = base
    _ = row
    return false
}

test "L8-18 linux ETW stubs are safe no-ops" {
    Assert(EtwProviderGuidStr == "{4F435441-5649-414E-974A-495445545731}")
    reg := EtwRegister(0)
    Assert(reg.ok && reg.handle == 0 && reg.os_err == 0)
    Assert(EtwWriteMethod(0, true, 0x1000_0000, 64, 1, "fold36") == 0)
    Assert(EtwWriteMethod(123, false, 0x1000_0000, 64, 1, "fold36") == 0)
    Assert(EtwUnregister(0))
}
