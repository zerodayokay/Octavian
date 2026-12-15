// Why: Verifies macOS virtual-memory operations (including 4 KiB requests on 16 KiB Apple Silicon pages), foreign pthreads, crash-record mappings, monotonic clocks, and ETW/sampler stubs.
// What: `TestFixedUnwindLookup` helper and unit tests covering VM lifecycle, foreign thread spawn/join, crash-map round-trips, clock monotonicity, and ETW/sampler parity.
// How: Exercises live libSystem `mmap`/`mprotect`/`munmap`/`pthread_create`/`clock_gettime` calls cleanly on macOS.

import std.atomic
import std.fs
import std.raw

MacosForeignCounterWorker(arg: u64) {
    unsafe "invariant: arg is the address of a live stack Atomic[u32] held until JoinForeignThread completes; established by: test caller" {
        p := raw.FromAddr[atomic.Atomic[u32]](Trunc[uint](arg))
        _ = (*p).FetchAdd(41, atomic.AcqRel)
    }
}

test "macos native VM reserve commit protect decommit release" {
    Assert(Layer() == 2)
    r := VmReserve(131072)
    Assert(r.ok && r.addr != 0 && (r.addr & 65535) == 0)

    Assert(VmCommit(r.addr, 32768).ok)
    unsafe "invariant: [r.addr, r.addr + 32768) was committed read-write above; established by: VmCommit above" {
        raw.Write[u8](raw.FromAddr[u8](Trunc[uint](r.addr)), 0x5A)
    }
    Assert(VmProtect(r.addr, 32768, ProtRead).ok)
    var b: u8 = 0
    unsafe "invariant: [r.addr, r.addr + 32768) is committed read-only; established by: VmProtect above" {
        b = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](r.addr)))
    }
    Assert(b == 0x5A)
    Assert(VmDecommit(r.addr, 32768).ok)
    Assert(VmCommit(r.addr, 32768).ok)
    unsafe "invariant: [r.addr, r.addr + 32768) was recommitted and zero-filled; established by: VmDecommit and VmCommit above" {
        b = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](r.addr)))
    }
    Assert(b == 0)

    // Sub-OS-page (4 KiB) commit/decommit on 16 KiB arm64 pages must not wipe live neighbor bytes.
    Assert(VmCommit(r.addr +% 65536, 8192).ok)
    unsafe "invariant: [r.addr + 65536, r.addr + 73728) was committed RW; established by: VmCommit above" {
        raw.Write[u8](raw.FromAddr[u8](Trunc[uint](r.addr +% 65536)), 0x11)
        raw.Write[u8](raw.FromAddr[u8](Trunc[uint](r.addr +% 69632)), 0x22)
    }
    Assert(VmDecommit(r.addr +% 65536, 4096).ok)
    var b0: u8 = 1
    var b1: u8 = 0
    unsafe "invariant: neighbor page at +69632 stayed live and first 4 KiB was zeroed; established by: VmDecommit above" {
        b0 = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](r.addr +% 65536)))
        b1 = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](r.addr +% 69632)))
    }
    Assert(b0 == 0 && b1 == 0x22)
    Assert(VmRelease(r.addr, 131072).ok)
}

test "macos foreign pthread spawn and join" {
    var cnt := atomic.Atomic[u32].New(1)
    ft := SpawnForeignThread(MacosForeignCounterWorker, u64(raw.Addr(raw.Of(&cnt))))
    Assert(ft.ok)
    Assert(JoinForeignThread(ft))
    Assert(cnt.Load(atomic.Acquire) == 42)
}

test "macos crash map open write close round-trip" (sys: &System) {
    a := sys.arena
    io := sys.io
    base := fs.TempDir(a, io) else { "/tmp" }
    path := a.Fmt("{b}/oct_macos_crash_test.bin", (b: base)).Must()
    defer { fs.Remove(io, path) else {} }
    m := CrashMapOpen(path, 4096)
    Assert(m.ok && m.addr != 0 && m.size == 4096)
    unsafe "invariant: [m.addr, m.addr + 4096) is mapped read-write; established by: CrashMapOpen above" {
        raw.Write[u64](raw.FromAddr[u64](Trunc[uint](m.addr)), 0xCAFE_BABE_1234_5678)
    }
    Assert(CrashMapClose(m))
    raw_bytes := fs.ReadBytes(a, io, path).Must()
    Assert(raw_bytes.Len() == 4096 && raw_bytes[0] == 0x78 && raw_bytes[7] == 0xCA)
}

test "macos monotonic clock advances non-decreasingly" {
    t1 := MonotonicNowNs()
    t2 := MonotonicNanos()
    Assert(t1 > 0 && t2 >= t1)
}

/// The fixed Win64 table has no native lookup on macOS.
export TestFixedUnwindLookup(pc: u64, base: u64, row: u64): bool {
    _ = pc
    _ = base
    _ = row
    return false
}

test "macos ETW and sampler stubs are safe no-ops" {
    Assert(EtwProviderGuidStr == "{4F435441-5649-414E-974A-495445545731}")
    reg := EtwRegister(0)
    Assert(reg.ok && reg.handle == 0 && reg.os_err == 0)
    Assert(EtwWriteMethod(reg.handle, true, 0x1000, 64, 1, "fn") == 0)
    Assert(EtwUnregister(reg.handle))
    b := CaptureTaskStackBounds()
    Assert(b.IsValid())
    Assert(!OpenSampleThread(0).ok)
}
