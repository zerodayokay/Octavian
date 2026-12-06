// Why: Encapsulates Linux x86-64 virtual-memory, `/proc/self/maps` query, crash-record mapping, monotonic clock, and test-only foreign-thread syscalls behind one audited boundary.
// What: `ProtNone`, `ProtRead`, `ProtReadWrite`, `ProtOther`, `VmQuerySupported`, `VmResult`, `VmQueryInfo`, `Layer`, `VmReserve`, `VmCommit`, `VmDecommit`, `VmProtect`, `VmRelease`, `VmQuery`, `VmCodePageMatches`, `ForeignThread`, `CrashMapResult`, `SpawnForeignThread`, `JoinForeignThread`, `CrashMapOpen`, `CrashMapClose`, `MonotonicNowNs`, `MonotonicNanos`, and `WithForeignThread`.
// How: Routes VM, crash-map, and `clone`/`futex` calls through minimal `std.linux` syscall helpers and isolates test-only `VmQuery` and `SpawnForeignThread` for dead-code elimination in shipping binaries.

import oct_base.bits
import std.atomic
import std.linux
import std.raw

// Linux x86_64 syscall numbers.
const SysRead: uint = 0
const SysOpen: uint = 2
const SysClose: uint = 3
const SysMmap: uint = 9
const SysMprotect: uint = 10
const SysMunmap: uint = 11
const SysMadvise: uint = 28
const SysFtruncate: uint = 77
const SysFutex: uint = 202
const SysClockGettime: uint = 228

const LinuxProtNone: uint = 0
const LinuxProtRead: uint = 1
const LinuxProtWrite: uint = 2

const MapShared: uint = 0x01
const MapPrivate: uint = 0x02
const MapAnonymous: uint = 0x20
const MapNoreserve: uint = 0x4000
const MadvDontneed: uint = 4
const ErrIntr: int = 4

const ORdOnly: uint = 0
const ORdWrCreateTrunc: uint = 0o2 | 0o100 | 0o1000
const OCloExec: uint = 0o2000000
const FutexWait: uint = 0
const ClockMonotonic: uint = 1
const CloneThreadFlags: uint = 0x100 | 0x200 | 0x400 | 0x800 | 0x10000 | 0x40000 | 0x100000 | 0x200000
const ForeignThreadTotalBytes: uint = 1_048_576 + 4096

const PageAlign: u64 = 4096
const GranuleAlign: u64 = 65536
const MaxLinuxReserve: u64 = 0x3FFF_FFFF_FFFF_0000

/// Page protection constant: no access.
export const ProtNone: u32 = 0

/// Page protection constant: read-only.
export const ProtRead: u32 = 1

/// Page protection constant: read-write.
export const ProtReadWrite: u32 = 2

/// Page protection constant: any unexpected/other OS protection (including executable or guard bits).
export const ProtOther: u32 = 3

/// True on targets where VmQuery is implemented (Windows VirtualQuery; Linux `/proc/self/maps`).
export const VmQuerySupported: bool = true

/// Result of a native OS virtual-memory call.
export struct VmResult {
    /// True iff the OS call succeeded.
    export ok: bool
    /// Base address returned by reserve/commit, or 0.
    export addr: u64
    /// OS error code (GetLastError on Windows, errno on Linux) on failure, or 0.
    export os_err: i64
}

/// Snapshot of a single virtual-memory page's reservation/commit state and protection (tests only).
export struct VmQueryInfo {
    /// True iff the OS query succeeded.
    export ok: bool
    /// True iff the page is reserved but not committed (MEM_RESERVE / PROT_NONE).
    export is_reserved: bool
    /// True iff the page is committed (MEM_COMMIT / non-PROT_NONE).
    export is_committed: bool
    /// Normalized protection constant (ProtNone, ProtRead, or ProtReadWrite).
    export prot: u32
}

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer()
}

LinuxProtFromNative(prot: u32): uint {
    if prot == ProtRead {
        return LinuxProtRead
    }
    if prot == ProtReadWrite {
        return LinuxProtRead | LinuxProtWrite
    }
    return LinuxProtNone
}

enum LinuxVmKind {
    Reserve
    Commit
    Decommit
    Protect
    Release
}

// Audited single-point Linux virtual-memory syscall boundary.
LinuxVmOp(kind: LinuxVmKind, addr: u64, len: u64, lprot: uint): VmResult {
    var out_addr: u64 = addr
    var err: int = 0
    unsafe "invariant: Reserve calls mmap(PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE) and trims unaligned head/tail; Commit/Decommit/Protect/Release operate only on live reservations validated by oct_platform.vm callers; established by: caller bounds checks and Linux x86_64 syscall ABI" {
        match kind {
            .Reserve {
                flags := MapPrivate | MapAnonymous | MapNoreserve
                neg_one: uint = 0xFFFF_FFFF_FFFF_FFFF
                total := len +% GranuleAlign
                res := linux.Syscall(SysMmap, 0, Trunc[uint](total), LinuxProtNone, flags, neg_one, 0)
                err = res.errno
                if err == 0 {
                    raw_addr := u64(res.r)
                    mask := GranuleAlign -% 1
                    aligned := (raw_addr +% mask) & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                    head := aligned -% raw_addr
                    tail := GranuleAlign -% head
                    if head > 0 {
                        _ = linux.Syscall(SysMunmap, Trunc[uint](raw_addr), Trunc[uint](head), 0, 0, 0, 0)
                    }
                    if tail > 0 {
                        _ = linux.Syscall(SysMunmap, Trunc[uint](aligned +% len), Trunc[uint](tail), 0, 0, 0, 0)
                    }
                    out_addr = aligned
                }
            }
            .Commit {
                res := linux.Syscall(SysMprotect, Trunc[uint](addr), Trunc[uint](len), LinuxProtRead | LinuxProtWrite, 0, 0, 0)
                err = res.errno
            }
            .Decommit {
                for {
                    r1 := linux.Syscall(SysMadvise, Trunc[uint](addr), Trunc[uint](len), MadvDontneed, 0, 0, 0)
                    err = r1.errno
                    if err != ErrIntr {
                        break
                    }
                }
                if err == 0 {
                    r2 := linux.Syscall(SysMprotect, Trunc[uint](addr), Trunc[uint](len), LinuxProtNone, 0, 0, 0)
                    err = r2.errno
                }
            }
            .Protect {
                res := linux.Syscall(SysMprotect, Trunc[uint](addr), Trunc[uint](len), lprot, 0, 0, 0)
                err = res.errno
            }
            .Release {
                res := linux.Syscall(SysMunmap, Trunc[uint](addr), Trunc[uint](len), 0, 0, 0, 0)
                err = res.errno
                out_addr = 0
            }
        }
    }
    if err != 0 {
        return VmResult(ok: false, addr: 0, os_err: i64(err))
    }
    return VmResult(ok: true, addr: out_addr, os_err: 0)
}

/// Reserves `size` bytes of 64 KiB-aligned uncommitted virtual address space via
/// mmap(PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE), trimming unaligned head/tail.
export VmReserve(size: u64): VmResult {
    if size == 0 || (size & (PageAlign -% 1)) != 0 || size > MaxLinuxReserve {
        return VmResult(ok: false, addr: 0, os_err: 22)
    }
    return LinuxVmOp(LinuxVmKind.Reserve, 0, size, LinuxProtNone)
}

/// Commits `[addr, addr + len)` as read-write memory via mprotect(PROT_READ | PROT_WRITE).
export VmCommit(addr: u64, len: u64): VmResult {
    if addr == 0 || len == 0 {
        return VmResult(ok: false, addr: 0, os_err: 22)
    }
    return LinuxVmOp(LinuxVmKind.Commit, addr, len, LinuxProtRead | LinuxProtWrite)
}

/// Decommits `[addr, addr + len)` via madvise(MADV_DONTNEED) followed by mprotect(PROT_NONE).
export VmDecommit(addr: u64, len: u64): VmResult {
    if addr == 0 || len == 0 {
        return VmResult(ok: false, addr: 0, os_err: 22)
    }
    return LinuxVmOp(LinuxVmKind.Decommit, addr, len, LinuxProtNone)
}

/// Changes the page protection of `[addr, addr + len)` via mprotect.
export VmProtect(addr: u64, len: u64, prot: u32): VmResult {
    if addr == 0 || len == 0 {
        return VmResult(ok: false, addr: 0, os_err: 22)
    }
    return LinuxVmOp(LinuxVmKind.Protect, addr, len, LinuxProtFromNative(prot))
}

/// Releases an entire virtual-memory reservation via munmap.
export VmRelease(addr: u64, len: u64): VmResult {
    if addr == 0 || len == 0 {
        return VmResult(ok: false, addr: 0, os_err: 22)
    }
    return LinuxVmOp(LinuxVmKind.Release, addr, len, LinuxProtNone)
}

struct ProcMapsEntry {
    start: u64
    end: u64
    read: bool
    write: bool
    exec: bool
}

HexNibble(b: u8): int {
    if b >= 48 && b <= 57 {
        return Cast[int](b - 48)
    }
    if b >= 97 && b <= 102 {
        return Cast[int](b - 87)
    }
    if b >= 65 && b <= 70 {
        return Cast[int](b - 55)
    }
    return -1
}

// Parses the prefix `<start_hex>-<end_hex> <r|-><w|-><x|-><p|s>` of one `/proc/self/maps` line.
// Pure safe Mk; accepts lines truncated after the permission column.
ParseProcMapsLine(line: []u8): ?ProcMapsEntry {
    n := line.Len()
    var i := 0
    var start: u64 = 0
    var start_digits := 0
    for i < n {
        d := HexNibble(line[i])
        if d < 0 {
            break
        }
        if start_digits >= 16 {
            return none
        }
        start = (start << 4) | Cast[u64](d)
        start_digits += 1
        i += 1
    }
    if start_digits == 0 || i >= n || line[i] != 45 {
        return none
    }
    i += 1
    var end: u64 = 0
    var end_digits := 0
    for i < n {
        d := HexNibble(line[i])
        if d < 0 {
            break
        }
        if end_digits >= 16 {
            return none
        }
        end = (end << 4) | Cast[u64](d)
        end_digits += 1
        i += 1
    }
    if end_digits == 0 || end < start || i + 4 >= n || line[i] != 32 {
        return none
    }
    i += 1
    pr := line[i]
    pw := line[i + 1]
    px := line[i + 2]
    pp := line[i + 3]
    if (pr != 114 && pr != 45) || (pw != 119 && pw != 45) || (px != 120 && px != 45) || (pp != 112 && pp != 115) {
        return none
    }
    return some(ProcMapsEntry(
        start: start,
        end: end,
        read: pr == 114,
        write: pw == 119,
        exec: px == 120,
    ))
}

// Streaming zero-allocation query over `/proc/self/maps` for the mapping containing `addr`.
LinuxQueryProcMaps(addr: u64): ?ProcMapsEntry {
    // "/proc/self/maps\0"
    path: [16]u8 = [47, 112, 114, 111, 99, 47, 115, 101, 108, 102, 47, 109, 97, 112, 115, 0]
    var buf: [4096]u8 = [0; 4096]
    var line: [64]u8 = [0; 64]
    var line_len := 0
    var found: ?ProcMapsEntry = none
    var done := false
    unsafe "invariant: path is a NUL-terminated local byte array, buf is a live 4096-byte stack buffer, and fd opened via SysOpen is always closed before return; established by: local declarations and close on exit" {
        var ores := linux.Syscall(SysOpen, raw.Addr(raw.Data(path[..])), ORdOnly | OCloExec, 0, 0, 0, 0)
        for ores.errno == ErrIntr {
            ores = linux.Syscall(SysOpen, raw.Addr(raw.Data(path[..])), ORdOnly | OCloExec, 0, 0, 0, 0)
        }
        if ores.errno != 0 {
            return none
        }
        fd := ores.r
        for !done {
            var rres := linux.Syscall(SysRead, fd, raw.Addr(raw.DataMut(mut buf[..])), Trunc[uint](buf.Len()), 0, 0, 0)
            for rres.errno == ErrIntr {
                rres = linux.Syscall(SysRead, fd, raw.Addr(raw.DataMut(mut buf[..])), Trunc[uint](buf.Len()), 0, 0, 0)
            }
            if rres.errno != 0 || rres.r == 0 {
                break
            }
            got := Cast[int](rres.r)
            for bi in 0..got {
                ch := buf[bi]
                if ch == 10 {
                    if ent := ParseProcMapsLine(line[..line_len]) {
                        if addr >= ent.start && addr < ent.end {
                            found = some(ent)
                            done = true
                            break
                        }
                        if ent.start > addr {
                            done = true
                            break
                        }
                    }
                    line_len = 0
                } else if line_len < line.Len() {
                    line[line_len] = ch
                    line_len += 1
                }
            }
        }
        _ = linux.Syscall(SysClose, fd, 0, 0, 0, 0, 0)
    }
    if found.IsNone() && line_len > 0 {
        if ent := ParseProcMapsLine(line[..line_len]) {
            if addr >= ent.start && addr < ent.end {
                found = some(ent)
            }
        }
    }
    return found
}

/// Queries OS page state at `addr` by parsing `/proc/self/maps`.
/// For tests and checking bins only; never called from shipping binaries.
export VmQuery(addr: u64): VmQueryInfo {
    ent := LinuxQueryProcMaps(addr) else {
        return VmQueryInfo(ok: false, is_reserved: false, is_committed: false, prot: ProtNone)
    }
    if !ent.read && !ent.write && !ent.exec {
        return VmQueryInfo(ok: true, is_reserved: true, is_committed: false, prot: ProtNone)
    }
    if ent.read && ent.write && !ent.exec {
        return VmQueryInfo(ok: true, is_reserved: false, is_committed: true, prot: ProtReadWrite)
    }
    if ent.read && !ent.write && !ent.exec {
        return VmQueryInfo(ok: true, is_reserved: false, is_committed: true, prot: ProtRead)
    }
    return VmQueryInfo(ok: true, is_reserved: false, is_committed: true, prot: ProtOther)
}

/// Confirms a committed code-view page on Linux is exactly `r-x` (executable view, never writable) or `rw-` (writable
/// alias, never executable) via `/proc/self/maps`.
export VmCodePageMatches(addr: u64, executable: bool): bool {
    ent := LinuxQueryProcMaps(addr) else {
        return false
    }
    if executable {
        return ent.read && !ent.write && ent.exec
    }
    return ent.read && ent.write && !ent.exec
}

/// Handle to a test-only foreign OS thread outside the Mk runtime.
export struct ForeignThread {
    /// True iff the OS thread was created successfully.
    export ok: bool
    /// OS thread handle (Windows HANDLE or Linux stack record address).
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
    /// Underlying OS file handle or descriptor, or 0.
    export file_handle: u64
    /// Underlying OS mapping handle (Windows), or 0.
    export map_handle: u64
    /// OS error code on failure, or 0.
    export os_err: i64
}

struct LinuxThreadRec {
    entry: fn(u64)
    arg: u64
    tid: u32
    ctid: atomic.Atomic[u32]
    base: u64
    total: u64
}

LinuxForeignTrampoline(p: *u8) {
    unsafe "invariant: p is the LinuxThreadRec written at top of the mapped child stack by SpawnForeignThread and kept alive until JoinForeignThread; established by: SpawnForeignThread" {
        rec := raw.PtrCast[u8, LinuxThreadRec](p)
        f := (*rec).entry
        arg := (*rec).arg
        f(arg)
    }
}

// Unified foreign-thread spawn/join syscall helper (tests only).
LinuxForeignThreadOp(spawn: bool, entry: ?fn(u64), arg: u64, join_handle: u64): ForeignThread {
    unsafe "invariant: on spawn, mmap allocates stack with 4 KiB guard page, mprotect commits the usable stack, LinuxThreadRec and trampoline frame sit at top, and clone starts LinuxForeignTrampoline on child_stack with CLONE_CHILD_CLEARTID; on join, join_handle is a live LinuxThreadRec returned by spawn whose ctid is cleared by kernel on exit before munmap; established by: Linux x86_64 syscall ABI and ForeignThread ownership" {
        if !spawn {
            rec := raw.FromAddr[LinuxThreadRec](Trunc[uint](join_handle))
            ctid_addr := raw.Addr(raw.Of(&(*rec).ctid))
            for {
                // acquire; pairs with the kernel's CLONE_CHILD_CLEARTID clear on thread exit
                v := (*rec).ctid.Load(atomic.Acquire)
                if v == 0 {
                    break
                }
                _ = linux.Syscall(SysFutex, ctid_addr, FutexWait, uint(v), 0, 0, 0)
            }
            base := (*rec).base
            total := (*rec).total
            _ = linux.Syscall(SysMunmap, Trunc[uint](base), Trunc[uint](total), 0, 0, 0, 0)
            return ForeignThread(ok: true, handle: 0, os_err: 0)
        }
        fn_entry := entry else {
            return ForeignThread(ok: false, handle: 0, os_err: 22)
        }
        neg_one: uint = 0xFFFF_FFFF_FFFF_FFFF
        flags := MapPrivate | MapAnonymous
        mres := linux.Syscall(SysMmap, 0, ForeignThreadTotalBytes, LinuxProtNone, flags, neg_one, 0)
        if mres.errno != 0 {
            return ForeignThread(ok: false, handle: 0, os_err: i64(mres.errno))
        }
        base := u64(mres.r)
        pres := linux.Syscall(
            SysMprotect,
            Trunc[uint](base +% 4096),
            ForeignThreadTotalBytes - 4096,
            LinuxProtRead | LinuxProtWrite,
            0,
            0,
            0,
        )
        if pres.errno != 0 {
            _ = linux.Syscall(SysMunmap, Trunc[uint](base), ForeignThreadTotalBytes, 0, 0, 0, 0)
            return ForeignThread(ok: false, handle: 0, os_err: i64(pres.errno))
        }
        top_addr := base +% u64(ForeignThreadTotalBytes) -% 64
        top := raw.FromAddr[u8](Trunc[uint](top_addr))
        rec := raw.PtrCast[u8, LinuxThreadRec](top)
        raw.Write[LinuxThreadRec](
            rec,
            LinuxThreadRec(
                entry: fn_entry,
                arg: arg,
                tid: 0,
                ctid: atomic.Atomic[u32].New(1),
                base: base,
                total: u64(ForeignThreadTotalBytes),
            ),
        )
        child_stack_addr := top_addr -% 16
        raw.Write[fn(*u8)](raw.FromAddr[fn(*u8)](Trunc[uint](child_stack_addr)), LinuxForeignTrampoline)
        raw.Write[*u8](raw.FromAddr[*u8](Trunc[uint](child_stack_addr +% 8)), top)
        ptid_addr := u64(raw.Addr(raw.Of(&(*rec).tid)))
        ctid_addr := u64(raw.Addr(raw.Of(&(*rec).ctid)))
        tls_zero: u64 = 0
        var clone_ret: i64 = 0
        asm(
            "mov eax, 56\nsyscall\ntest rax, rax\njnz 1f\nxor ebp, ebp\npop rax\npop rdi\ncall rax\nxor edi, edi\nmov eax, 60\nsyscall\nud2\n1:",
            in("rdi") u64(CloneThreadFlags),
            in("rsi") child_stack_addr,
            in("rdx") ptid_addr,
            in("r10") ctid_addr,
            in("r8") tls_zero,
            lateout("rax") clone_ret,
            out("rcx") _,
            out("r11") _,
        )
        if clone_ret < 0 {
            err := int(-clone_ret)
            _ = linux.Syscall(SysMunmap, Trunc[uint](base), ForeignThreadTotalBytes, 0, 0, 0, 0)
            return ForeignThread(ok: false, handle: 0, os_err: i64(err))
        }
        return ForeignThread(ok: true, handle: top_addr, os_err: 0)
    }
}

/// Starts a foreign OS thread outside the Mk runtime calling `entry(arg)` via `clone` (tests only).
/// Never called from shipping binaries.
export SpawnForeignThread(entry: fn(u64), arg: u64): ForeignThread {
    if Target.arch != Arch.X64 {
        return ForeignThread(ok: false, handle: 0, os_err: 38)
    }
    return LinuxForeignThreadOp(true, some(entry), arg, 0)
}

/// Waits for a foreign OS thread started by SpawnForeignThread to exit via futex on CLONE_CHILD_CLEARTID and unmaps its stack (tests only).
export JoinForeignThread(t: ForeignThread): bool {
    if !t.ok || t.handle == 0 {
        return false
    }
    return LinuxForeignThreadOp(false, none, 0, t.handle).ok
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

// Unified crash-record file mapping open/close syscall boundary.
LinuxCrashMapOp(open: bool, cpath: []u8, size: u64, closing: CrashMapResult): CrashMapResult {
    var fd: uint = 0
    var map_addr: u64 = 0
    var err: int = 0
    unsafe "invariant: on open, cpath is NUL-terminated and size > 0; on close, closing holds a live mmap/fd returned by CrashMapOpen closed at most once; established by: CopyCPath, size checks, and closing.ok" {
        if !open {
            var err1: int = 0
            if closing.addr != 0 && closing.size > 0 {
                r1 := linux.Syscall(SysMunmap, Trunc[uint](closing.addr), Trunc[uint](closing.size), 0, 0, 0, 0)
                err1 = r1.errno
            }
            r2 := linux.Syscall(SysClose, Trunc[uint](closing.file_handle), 0, 0, 0, 0, 0)
            ok := err1 == 0 && r2.errno == 0
            return CrashMapResult(ok: ok, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: if err1 != 0 { i64(err1) } else { i64(r2.errno) })
        }
        var ores := linux.Syscall(SysOpen, raw.Addr(raw.Data(cpath)), ORdWrCreateTrunc | OCloExec, 0o600, 0, 0, 0)
        for ores.errno == ErrIntr {
            ores = linux.Syscall(SysOpen, raw.Addr(raw.Data(cpath)), ORdWrCreateTrunc | OCloExec, 0o600, 0, 0, 0)
        }
        if ores.errno != 0 {
            err = ores.errno
        } else {
            fd = ores.r
            var tres := linux.Syscall(SysFtruncate, fd, Trunc[uint](size), 0, 0, 0, 0)
            for tres.errno == ErrIntr {
                tres = linux.Syscall(SysFtruncate, fd, Trunc[uint](size), 0, 0, 0, 0)
            }
            if tres.errno != 0 {
                err = tres.errno
                _ = linux.Syscall(SysClose, fd, 0, 0, 0, 0, 0)
            } else {
                mres := linux.Syscall(SysMmap, 0, Trunc[uint](size), LinuxProtRead | LinuxProtWrite, MapShared, fd, 0)
                if mres.errno != 0 {
                    err = mres.errno
                    _ = linux.Syscall(SysClose, fd, 0, 0, 0, 0, 0)
                } else {
                    map_addr = u64(mres.r)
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
        file_handle: u64(fd),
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
    if !CopyCPath(path, mut cpath[..]) {
        return CrashMapResult(ok: false, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: 36)
    }
    empty := CrashMapResult(ok: false, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: 0)
    return LinuxCrashMapOp(true, cpath[..], size, empty)
}

/// Unmaps and closes a crash-record file mapping opened by CrashMapOpen.
export CrashMapClose(m: CrashMapResult): bool {
    if !m.ok {
        return false
    }
    empty: [0]u8 = []
    return LinuxCrashMapOp(false, empty[..], 0, m).ok
}

/// Returns a monotonic timestamp in nanoseconds without needing an Io.
/// Reads CLOCK_MONOTONIC via Linux clock_gettime system call (nr 228).
export MonotonicNowNs(): u64 {
    var ts: [2]i64 = [0; 2]
    var err: int = 0
    unsafe "invariant: ts is a local 16-byte struct timespec buffer passed to clock_gettime(CLOCK_MONOTONIC); established by: local declaration above" {
        res := linux.Syscall(SysClockGettime, ClockMonotonic, raw.Addr(raw.DataMut(mut ts[..])), 0, 0, 0, 0)
        err = res.errno
    }
    if err != 0 || ts[0] < 0 || ts[1] < 0 {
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
/// Never called from shipping binaries so dead-code elimination omits clone from octavian.exe and liboctavianjs.so.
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
