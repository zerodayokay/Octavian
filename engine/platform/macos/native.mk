// Why: Encapsulates macOS virtual-memory, crash-record mapping, monotonic clock, and test-only foreign-thread libSystem calls behind one audited boundary.
// What: `ProtNone`, `ProtRead`, `ProtReadWrite`, `ProtOther`, `VmQuerySupported`, `VmResult`, `VmQueryInfo`, `Layer`, `VmReserve`, `VmCommit`, `VmDecommit`, `VmProtect`, `VmRelease`, `VmQuery`, `VmCodePageMatches`, `ForeignThread`, `CrashMapResult`, `SpawnForeignThread`, `JoinForeignThread`, `CrashMapOpen`, `CrashMapClose`, `MonotonicNowNs`, `MonotonicNanos`, and `WithForeignThread`.
// How: Routes VM, crash-map, clock, and pthread calls through Darwin libSystem externs, aligning sub-OS-page 4 KiB requests cleanly on 16 KiB Apple Silicon pages.

import oct_base.bits
import std.raw

extern __error(): *i32
extern mmap(addr: *u8, len: uint, prot: i32, flags: i32, fd: i32, off: i64): *u8
extern mprotect(addr: *u8, len: uint, prot: i32): i32
extern munmap(addr: *u8, len: uint): i32
extern open(path: *u8, flags: i32, ...): i32
extern close(fd: i32): i32
extern ftruncate(fd: i32, len: i64): i32
extern clock_gettime(clock: u32, ts: *i64): i32
extern pthread_create(t: *u64, attr: *u8, start: fn(*u8): *u8, arg: *u8): i32
extern pthread_join(t: u64, ret: *u8): i32

const MacProtNone: i32 = 0
const MacProtRead: i32 = 1
const MacProtWrite: i32 = 2
const MacProtRW: i32 = 3

const MacMapShared: i32 = 0x0001
const MacMapPrivate: i32 = 0x0002
const MacMapFixed: i32 = 0x0010
const MacMapNoReserve: i32 = 0x0040
const MacMapAnon: i32 = 0x1000
const MacMapFailed: uint = 0xFFFF_FFFF_FFFF_FFFF

const MacORdWrCreatTruncCloExec: i32 = 0x0002 | 0x0200 | 0x0400 | 0x0100_0000
const MacErrIntr: i32 = 4
const MacClockUptimeRaw: u32 = 8

const PageAlign: u64 = 4096
const GranuleAlign: u64 = 65536
const OsPageAlign: u64 = if Target.arch == Arch.Arm64 { 16384 } else { 4096 }
const MaxMacReserve: u64 = 0x3FFF_FFFF_FFFF_0000

/// Page protection constant: no access.
export const ProtNone: u32 = 0

/// Page protection constant: read-only.
export const ProtRead: u32 = 1

/// Page protection constant: read-write.
export const ProtReadWrite: u32 = 2

/// Page protection constant: any unexpected/other OS protection.
export const ProtOther: u32 = 3

/// False on macOS (VmQuery is not implemented via `/proc/self/maps` or `VirtualQuery`).
export const VmQuerySupported: bool = false

/// Result of a native OS virtual-memory call.
export struct VmResult {
    /// True iff the OS call succeeded.
    export ok: bool
    /// Base address returned by reserve/commit, or 0.
    export addr: u64
    /// OS error code (errno) on failure, or 0.
    export os_err: i64
}

/// Snapshot of a single virtual-memory page's reservation/commit state and protection (tests only).
export struct VmQueryInfo {
    /// True iff the OS query succeeded.
    export ok: bool
    /// True iff the page is reserved but not committed.
    export is_reserved: bool
    /// True iff the page is committed.
    export is_committed: bool
    /// Normalized protection constant.
    export prot: u32
}

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer()
}

MacProtFromNative(prot: u32): i32 {
    if prot == ProtRead {
        return MacProtRead
    }
    if prot == ProtReadWrite {
        return MacProtRW
    }
    return MacProtNone
}

enum MacVmKind {
    Reserve
    Commit
    Decommit
    Protect
    Release
}

MacVmOp(kind: MacVmKind, addr: u64, len: u64, mprot: i32): VmResult {
    var out_addr: u64 = addr
    var err: i32 = 0
    unsafe "invariant: Reserve maps PROT_NONE private anonymous memory trimmed to 64 KiB alignment; Commit/Decommit/Protect/Release operate only on live reservations validated by oct_platform.vm callers and align sub-OS-page edges cleanly on 16 KiB arm64 pages; established by: caller bounds checks and Darwin libSystem ABI" {
        match kind {
            .Reserve {
                total := len +% GranuleAlign
                p := mmap(raw.Null[u8](), Trunc[uint](total), MacProtNone, MacMapPrivate | MacMapAnon | MacMapNoReserve, -1, 0)
                if raw.Addr(p) == MacMapFailed {
                    err = raw.Read[i32](__error())
                } else {
                    raw_addr := u64(raw.Addr(p))
                    mask := GranuleAlign -% 1
                    aligned := (raw_addr +% mask) & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                    head := aligned -% raw_addr
                    tail := GranuleAlign -% head
                    if head > 0 {
                        _ = munmap(raw.FromAddr[u8](Trunc[uint](raw_addr)), Trunc[uint](head))
                    }
                    if tail > 0 {
                        _ = munmap(raw.FromAddr[u8](Trunc[uint](aligned +% len)), Trunc[uint](tail))
                    }
                    out_addr = aligned
                }
            }
            .Commit {
                mask := OsPageAlign -% 1
                lo := addr & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                hi := (addr +% len +% mask) & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                if mprotect(raw.FromAddr[u8](Trunc[uint](lo)), Trunc[uint](hi -% lo), MacProtRW) != 0 {
                    err = raw.Read[i32](__error())
                }
            }
            .Decommit {
                mask := OsPageAlign -% 1
                lo := (addr +% mask) & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                hi := (addr +% len) & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                if addr < lo || hi < addr +% len {
                    head_end := if lo < addr +% len { lo } else { addr +% len }
                    if addr < head_end {
                        raw.Fill(raw.FromAddr[u8](Trunc[uint](addr)), 0, Trunc[int](head_end -% addr))
                    }
                    if hi >= head_end && hi < addr +% len {
                        raw.Fill(raw.FromAddr[u8](Trunc[uint](hi)), 0, Trunc[int](addr +% len -% hi))
                    }
                }
                if lo < hi {
                    p := mmap(
                        raw.FromAddr[u8](Trunc[uint](lo)),
                        Trunc[uint](hi -% lo),
                        MacProtNone,
                        MacMapPrivate | MacMapAnon | MacMapFixed | MacMapNoReserve,
                        -1,
                        0,
                    )
                    if raw.Addr(p) == MacMapFailed {
                        err = raw.Read[i32](__error())
                    }
                }
            }
            .Protect {
                mask := OsPageAlign -% 1
                lo := addr & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                hi := (addr +% len +% mask) & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                if mprotect(raw.FromAddr[u8](Trunc[uint](lo)), Trunc[uint](hi -% lo), mprot) != 0 {
                    err = raw.Read[i32](__error())
                }
            }
            .Release {
                if munmap(raw.FromAddr[u8](Trunc[uint](addr)), Trunc[uint](len)) != 0 {
                    err = raw.Read[i32](__error())
                }
                out_addr = 0
            }
        }
    }
    if err != 0 {
        return VmResult(ok: false, addr: 0, os_err: i64(err))
    }
    return VmResult(ok: true, addr: out_addr, os_err: 0)
}

/// Reserves `size` bytes of 64 KiB-aligned uncommitted virtual address space.
export VmReserve(size: u64): VmResult {
    if size == 0 || (size & (PageAlign -% 1)) != 0 || size > MaxMacReserve {
        return VmResult(ok: false, addr: 0, os_err: 22)
    }
    return MacVmOp(MacVmKind.Reserve, 0, size, MacProtNone)
}

/// Commits `[addr, addr + len)` as read-write memory.
export VmCommit(addr: u64, len: u64): VmResult {
    if addr == 0 || len == 0 {
        return VmResult(ok: false, addr: 0, os_err: 22)
    }
    return MacVmOp(MacVmKind.Commit, addr, len, MacProtRW)
}

/// Decommits `[addr, addr + len)`, dropping contents and commit charge back to PROT_NONE.
export VmDecommit(addr: u64, len: u64): VmResult {
    if addr == 0 || len == 0 {
        return VmResult(ok: false, addr: 0, os_err: 22)
    }
    return MacVmOp(MacVmKind.Decommit, addr, len, MacProtNone)
}

/// Changes the page protection of `[addr, addr + len)`.
export VmProtect(addr: u64, len: u64, prot: u32): VmResult {
    if addr == 0 || len == 0 {
        return VmResult(ok: false, addr: 0, os_err: 22)
    }
    return MacVmOp(MacVmKind.Protect, addr, len, MacProtFromNative(prot))
}

/// Releases an entire virtual-memory reservation via munmap.
export VmRelease(addr: u64, len: u64): VmResult {
    if addr == 0 || len == 0 {
        return VmResult(ok: false, addr: 0, os_err: 22)
    }
    return MacVmOp(MacVmKind.Release, addr, len, MacProtNone)
}

/// Unsupported on macOS (`VmQuerySupported == false`).
export VmQuery(addr: u64): VmQueryInfo {
    _ = addr
    return VmQueryInfo(ok: false, is_reserved: false, is_committed: false, prot: ProtNone)
}

/// Unsupported on macOS (`VmQuerySupported == false`).
export VmCodePageMatches(addr: u64, executable: bool): bool {
    _ = addr
    _ = executable
    return false
}

/// Handle to a test-only foreign OS thread outside the Mk runtime.
export struct ForeignThread {
    /// True iff the OS thread was created successfully.
    export ok: bool
    /// Pointer to heap/mmap'd MacosThreadRec.
    export handle: u64
    /// OS error code on failure, or 0.
    export os_err: i64
}

/// Result of opening a writable shared file mapping for `--crash-record`.
export struct CrashMapResult {
    /// True iff the file was created/opened and mapped read-write.
    export ok: bool
    /// Mapped base virtual address, or 0.
    export addr: u64
    /// Mapped length in bytes, or 0.
    export size: u64
    /// Underlying OS file descriptor, or 0.
    export file_handle: u64
    /// Unused on macOS (`0`).
    export map_handle: u64
    /// OS error code on failure, or 0.
    export os_err: i64
}

struct MacosThreadRec {
    tid: u64
    entry: fn(u64)
    arg: u64
}

MacosForeignTrampoline(p: *u8): *u8 {
    unsafe "invariant: p points to a live MacosThreadRec mapped by SpawnForeignThread and unmapped only after pthread_join returns; established by: SpawnForeignThread and JoinForeignThread" {
        rec := raw.PtrCast[u8, MacosThreadRec](p)
        f := (*rec).entry
        arg := (*rec).arg
        f(arg)
    }
    return raw.Null[u8]()
}

MacosForeignThreadOp(spawn: bool, entry: ?fn(u64), arg: u64, join_handle: u64): ForeignThread {
    unsafe "invariant: on spawn, mmap allocates one OS page holding MacosThreadRec passed to pthread_create; on join, join_handle is a live MacosThreadRec whose pthread_t is joined before munmap; established by: Darwin pthread ABI and ForeignThread ownership" {
        if !spawn {
            rec := raw.FromAddr[MacosThreadRec](Trunc[uint](join_handle))
            rc := pthread_join((*rec).tid, raw.Null[u8]())
            _ = munmap(raw.FromAddr[u8](Trunc[uint](join_handle)), Trunc[uint](OsPageAlign))
            return ForeignThread(ok: rc == 0, handle: 0, os_err: i64(rc))
        }
        fn_entry := entry else {
            return ForeignThread(ok: false, handle: 0, os_err: 22)
        }
        p := mmap(raw.Null[u8](), Trunc[uint](OsPageAlign), MacProtRW, MacMapPrivate | MacMapAnon, -1, 0)
        if raw.Addr(p) == MacMapFailed {
            return ForeignThread(ok: false, handle: 0, os_err: i64(raw.Read[i32](__error())))
        }
        rec := raw.PtrCast[u8, MacosThreadRec](p)
        raw.Write[MacosThreadRec](rec, MacosThreadRec(tid: 0, entry: fn_entry, arg: arg))
        rc := pthread_create(raw.OfMut(mut (*rec).tid), raw.Null[u8](), MacosForeignTrampoline, p)
        if rc != 0 {
            _ = munmap(p, Trunc[uint](OsPageAlign))
            return ForeignThread(ok: false, handle: 0, os_err: i64(rc))
        }
        return ForeignThread(ok: true, handle: u64(raw.Addr(p)), os_err: 0)
    }
}

/// Starts a foreign OS thread outside the Mk runtime calling `entry(arg)` via `pthread_create` (tests only).
export SpawnForeignThread(entry: fn(u64), arg: u64): ForeignThread {
    return MacosForeignThreadOp(true, some(entry), arg, 0)
}

/// Waits for a foreign OS thread started by SpawnForeignThread to exit via `pthread_join` (tests only).
export JoinForeignThread(t: ForeignThread): bool {
    if !t.ok || t.handle == 0 {
        return false
    }
    return MacosForeignThreadOp(false, none, 0, t.handle).ok
}

CopyCPath(path: str, buf: mut []u8): bool {
    bs := path.AsBytes()
    if bs.Len() == 0 || bs.Len() + 1 > buf.Len() {
        return false
    }
    for i in 0..bs.Len() {
        if bs[i] == 0 {
            return false
        }
        buf[i] = bs[i]
    }
    buf[bs.Len()] = 0
    return true
}

MacosCrashMapOp(open_mode: bool, cpath: []u8, size: u64, closing: CrashMapResult): CrashMapResult {
    var fd: i32 = -1
    var map_addr: u64 = 0
    var err: i32 = 0
    unsafe "invariant: on open, cpath is NUL-terminated and size > 0; on close, closing holds a live mmap/fd returned by CrashMapOpen closed at most once; established by: CopyCPath, size checks, and closing.ok" {
        if !open_mode {
            var err1: i32 = 0
            if closing.addr != 0 && closing.size > 0 {
                if munmap(raw.FromAddr[u8](Trunc[uint](closing.addr)), Trunc[uint](closing.size)) != 0 {
                    err1 = raw.Read[i32](__error())
                }
            }
            var err2: i32 = 0
            if close(Trunc[i32](closing.file_handle)) != 0 {
                err2 = raw.Read[i32](__error())
            }
            ok := err1 == 0 && err2 == 0
            return CrashMapResult(ok: ok, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: if err1 != 0 { i64(err1) } else { i64(err2) })
        }
        for {
            fd = open(raw.Data(cpath), MacORdWrCreatTruncCloExec, i32(0o600))
            if fd >= 0 {
                break
            }
            err = raw.Read[i32](__error())
            if err != MacErrIntr {
                break
            }
        }
        if fd >= 0 {
            err = 0
            for {
                if ftruncate(fd, Cast[i64](size)) == 0 {
                    break
                }
                err = raw.Read[i32](__error())
                if err != MacErrIntr {
                    break
                }
            }
            if err != 0 {
                _ = close(fd)
            } else {
                p := mmap(raw.Null[u8](), Trunc[uint](size), MacProtRW, MacMapShared, fd, 0)
                if raw.Addr(p) == MacMapFailed {
                    err = raw.Read[i32](__error())
                    _ = close(fd)
                } else {
                    map_addr = u64(raw.Addr(p))
                }
            }
        }
    }
    if err != 0 {
        return CrashMapResult(ok: false, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: i64(err))
    }
    return CrashMapResult(
        ok: true,
        addr: map_addr,
        size: size,
        file_handle: Cast[u64](fd),
        map_handle: 0,
        os_err: 0,
    )
}

/// Creates or truncates `path` to `size` bytes and maps it read-write shared for `--crash-record`.
export CrashMapOpen(path: str, size: u64): CrashMapResult {
    if size == 0 || size > 0x7FFF_FFFF_FFFF_FFFF || path.Len() == 0 {
        return CrashMapResult(ok: false, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: 22)
    }
    var cpath: [4096]u8 = [0; 4096]
    if !CopyCPath(path, mut cpath) {
        return CrashMapResult(ok: false, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: 63)
    }
    empty := CrashMapResult(ok: false, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: 0)
    return MacosCrashMapOp(true, &cpath, size, empty)
}

/// Unmaps and closes a crash-record file mapping opened by CrashMapOpen.
export CrashMapClose(m: CrashMapResult): bool {
    if !m.ok {
        return false
    }
    empty: [0]u8 = []
    return MacosCrashMapOp(false, &empty, 0, m).ok
}

/// Returns a monotonic timestamp in nanoseconds without needing an Io (`CLOCK_UPTIME_RAW`).
export MonotonicNowNs(): u64 {
    var ts: [2]i64 = [0; 2]
    var rc: i32 = -1
    unsafe "invariant: ts is a local 16-byte struct timespec passed to clock_gettime(CLOCK_UPTIME_RAW); established by: local declaration above" {
        rc = clock_gettime(MacClockUptimeRaw, raw.DataMut(mut ts[..]))
    }
    if rc != 0 || ts[0] < 0 || ts[1] < 0 {
        return 0
    }
    return (Trunc[u64](ts[0]) *% 1_000_000_000) +% Trunc[u64](ts[1])
}

/// Returns a monotonic timestamp in nanoseconds without needing an Io.
export MonotonicNanos(): u64 {
    return MonotonicNowNs()
}

struct ForeignRefBox[T: Share] {
    entry: fn(&T)
    arg_ptr: *T
}

ForeignRefTrampoline[T: Share](box_addr: u64) {
    unsafe "invariant: box_addr points to a live ForeignRefBox[T] on WithForeignThread's stack frame until JoinForeignThread returns; established by: WithForeignThread" {
        b := raw.FromAddr[ForeignRefBox[T]](Trunc[uint](box_addr))
        f := (*b).entry
        p := (*b).arg_ptr
        f(&*p)
    }
}

/// Runs `foreign_entry(arg)` on a foreign OS thread outside the Mk runtime concurrently with
/// `local_body(arg, ctx)` on the calling task, joining the foreign thread before returning (tests only).
export WithForeignThread[T: Share, C: Plain](
    arg: &T,
    ctx: C,
    foreign_entry: fn(&T),
    local_body: fn(&T, C),
): bool {
    box := ForeignRefBox[T](entry: foreign_entry, arg_ptr: raw.Of(arg))
    box_addr := u64(raw.Addr(raw.Of(&box)))
    ft := SpawnForeignThread(ForeignRefTrampoline[T], box_addr)
    if !ft.ok {
        _ = ctx
        return false
    }
    local_body(arg, ctx)
    return JoinForeignThread(ft)
}
