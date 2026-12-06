// Why: Encapsulates Win32 virtual-memory, crash-record file mapping, QPC monotonic clock, and test-only query/foreign-thread calls behind one audited `kernel32` boundary.
// What: `ProtNone`, `ProtRead`, `ProtReadWrite`, `ProtOther`, `VmQuerySupported`, `VmResult`, `VmQueryInfo`, `Layer`, `VmReserve`, `VmCommit`, `VmDecommit`, `VmProtect`, `VmRelease`, `VmQuery`, `VmCodePageMatches`, `ForeignThread`, `CrashMapResult`, `SpawnForeignThread`, `JoinForeignThread`, `CrashMapOpen`, `CrashMapClose`, `MonotonicNowNs`, `MonotonicNanos`, and `WithForeignThread`.
// How: Keeps `VirtualQuery` and `CreateThread` isolated in test-only functions for dead-code elimination in shipping binaries and converts QPC ticks to nanoseconds with 128-bit `MulWide`/`DivWide`.

import oct_base.bits
import std.math
import std.raw

extern VirtualAlloc(addr: *u8, size: uint, alloc_type: u32, protect: u32): *u8
extern VirtualFree(addr: *u8, size: uint, free_type: u32): i32
extern VirtualProtect(addr: *u8, size: uint, new_protect: u32, old_protect: *u32): i32
extern VirtualQuery(addr: *u8, buf: *u8, len: uint): uint
extern CreateThread(sa: *u8, stack: uint, start: fn(*u8): u32, arg: *u8, flags: u32, tid: *u32): uint
extern WaitForSingleObject(h: uint, ms: u32): u32
extern CloseHandle(h: uint): i32
extern CreateFileW(name: *u16, access: u32, share: u32, sa: *u8, disposition: u32, flags: u32, template: uint): uint
extern CreateFileMappingW(h: uint, sa: *u8, protect: u32, high: u32, low: u32, name: *u16): uint
extern MapViewOfFile(m: uint, access: u32, high: u32, low: u32, size: uint): *u8
extern UnmapViewOfFile(base: *u8): i32
extern QueryPerformanceCounter(count: *i64): i32
extern QueryPerformanceFrequency(freq: *i64): i32
extern GetLastError(): u32
extern GetStdHandle(which: u32): uint
extern WriteFile(h: uint, buf: *u8, len: u32, written: *u32, overlapped: *u8): i32
extern TerminateProcess(h: uint, code: u32): i32

const MemCommit: u32 = 0x1000
const MemReserve: u32 = 0x2000
const MemDecommit: u32 = 0x4000
const MemRelease: u32 = 0x8000

const PageNoAccess: u32 = 0x01
const PageReadOnly: u32 = 0x02
const PageReadWrite: u32 = 0x04
const PageExecuteRead: u32 = 0x20

const StackReservation: u32 = 0x10000
const WaitInfinite: u32 = 0xFFFF_FFFF
const ForeignThreadStackBytes: uint = 1_048_576

const GenericRead: u32 = 0x8000_0000
const GenericWrite: u32 = 0x4000_0000
const FileShareAll: u32 = 0x07
const CreateAlways: u32 = 2
const FileAttributeNormal: u32 = 0x80
const FileMapAllWrite: u32 = 0x0006
const InvalidHandleValue: uint = 0xFFFF_FFFF_FFFF_FFFF
const ErrInvalidParam: i64 = 87
const ErrPathTooLong: i64 = 206
// STD_ERROR_HANDLE, (DWORD)-12.
const StdErrorHandle: u32 = 0xFFFF_FFF4
// GetCurrentProcess()'s pseudo-handle, (HANDLE)-1: a constant, so the fault path calls nothing to obtain it.
const CurrentProcess: uint = 0xFFFF_FFFF_FFFF_FFFF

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
    /// True iff the page is committed (MEM_COMMIT).
    export is_committed: bool
    /// Normalized protection constant (ProtNone, ProtRead, or ProtReadWrite).
    export prot: u32
}

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer()
}

WinProtFromNative(prot: u32): u32 {
    if prot == ProtRead {
        return PageReadOnly
    }
    if prot == ProtReadWrite {
        return PageReadWrite
    }
    return PageNoAccess
}

NativeProtFromWin(win_prot: u32): u32 {
    if win_prot == PageNoAccess {
        return ProtNone
    }
    if win_prot == PageReadOnly {
        return ProtRead
    }
    if win_prot == PageReadWrite {
        return ProtReadWrite
    }
    return ProtOther
}

enum WinVmKind {
    Reserve
    Commit
    Decommit
    Protect
    Release
}

// Audited single-point Win32 virtual-memory boundary (shipping-safe; keeps VirtualQuery/CreateThread separate for DCE).
WinVmOp(kind: WinVmKind, addr: u64, len: u64, win_prot: u32): VmResult {
    var out_addr: u64 = addr
    var ok := false
    var err: u32 = 0
    unsafe "invariant: Reserve allocates uncommitted VA via VirtualAlloc(NULL, len, MEM_RESERVE, PAGE_NOACCESS); Commit/Decommit/Protect/Release operate only on live reservations validated by oct_platform.vm callers; GetLastError is read before any suspension (CS44); established by: caller bounds validation and Win32 kernel32 ABI" {
        match kind {
            .Reserve {
                p := VirtualAlloc(raw.Null[u8](), Trunc[uint](len), MemReserve, PageNoAccess)
                if raw.IsNull(p) {
                    err = GetLastError()
                } else {
                    ok = true
                    out_addr = u64(raw.Addr(p))
                }
            }
            .Commit {
                p := VirtualAlloc(raw.FromAddr[u8](Trunc[uint](addr)), Trunc[uint](len), MemCommit, PageReadWrite)
                if raw.IsNull(p) {
                    err = GetLastError()
                } else {
                    ok = true
                    out_addr = u64(raw.Addr(p))
                }
            }
            .Decommit {
                r := VirtualFree(raw.FromAddr[u8](Trunc[uint](addr)), Trunc[uint](len), MemDecommit)
                if r == 0 {
                    err = GetLastError()
                } else {
                    ok = true
                }
            }
            .Protect {
                var old_prot: u32 = 0
                r := VirtualProtect(raw.FromAddr[u8](Trunc[uint](addr)), Trunc[uint](len), win_prot, raw.OfMut(mut old_prot))
                if r == 0 {
                    err = GetLastError()
                } else {
                    ok = true
                }
            }
            .Release {
                r := VirtualFree(raw.FromAddr[u8](Trunc[uint](addr)), 0, MemRelease)
                if r == 0 {
                    err = GetLastError()
                } else {
                    ok = true
                    out_addr = 0
                }
            }
        }
    }
    if !ok {
        return VmResult(ok: false, addr: 0, os_err: i64(err))
    }
    return VmResult(ok: true, addr: out_addr, os_err: 0)
}

/// Reserves `size` bytes of uncommitted virtual address space with no access (MEM_RESERVE, PAGE_NOACCESS).
export VmReserve(size: u64): VmResult {
    if size == 0 {
        return VmResult(ok: false, addr: 0, os_err: 87)
    }
    return WinVmOp(WinVmKind.Reserve, 0, size, PageNoAccess)
}

/// Commits `[addr, addr + len)` as read-write memory inside an existing reservation.
export VmCommit(addr: u64, len: u64): VmResult {
    if addr == 0 || len == 0 {
        return VmResult(ok: false, addr: 0, os_err: 87)
    }
    return WinVmOp(WinVmKind.Commit, addr, len, PageReadWrite)
}

/// Decommits `[addr, addr + len)` inside an existing reservation, returning pages to MEM_RESERVE.
export VmDecommit(addr: u64, len: u64): VmResult {
    if addr == 0 || len == 0 {
        return VmResult(ok: false, addr: 0, os_err: 87)
    }
    return WinVmOp(WinVmKind.Decommit, addr, len, PageNoAccess)
}

/// Changes the page protection of committed pages `[addr, addr + len)` to ProtNone, ProtRead, or ProtReadWrite.
export VmProtect(addr: u64, len: u64, prot: u32): VmResult {
    if addr == 0 || len == 0 {
        return VmResult(ok: false, addr: 0, os_err: 87)
    }
    return WinVmOp(WinVmKind.Protect, addr, len, WinProtFromNative(prot))
}

/// Releases an entire virtual-memory reservation previously obtained from VmReserve.
export VmRelease(addr: u64, len: u64): VmResult {
    if addr == 0 || len == 0 {
        return VmResult(ok: false, addr: 0, os_err: 87)
    }
    return WinVmOp(WinVmKind.Release, addr, len, PageNoAccess)
}

/// Queries OS page reservation/commit state and protection at `addr` via VirtualQuery.
/// For tests and checking bins only; never called from shipping binaries.
export VmQuery(addr: u64): VmQueryInfo {
    page := WinVmQuery(addr) else {
        return VmQueryInfo(ok: false, is_reserved: false, is_committed: false, prot: ProtNone)
    }
    is_res := page.state == MemReserve
    is_com := page.state == MemCommit
    eff_prot := NativeProtFromWin(if is_com { page.prot } else { page.alloc_prot })
    return VmQueryInfo(ok: true, is_reserved: is_res, is_committed: is_com, prot: eff_prot)
}

/// Confirms a committed code-view page is exactly read/execute (the executable view, never writable) or, for the
/// writable alias, exactly read/write (never executable): Mk 0.9 maps a `std.vm.CodeRegion` twice and keeps the two
/// views apart instead of toggling protections per write window.
/// For tests and checking bins only.
export VmCodePageMatches(addr: u64, executable: bool): bool {
    page := WinVmQuery(addr) else {
        return false
    }
    return WinCodePageMatches(page.state, page.prot, executable)
}

WinCodePageMatches(state: u32, prot: u32, executable: bool): bool {
    expected := if executable { PageExecuteRead } else { PageReadWrite }
    // Exact equality excludes write-copy, writable and guarded pages.
    return state == MemCommit && prot == expected
}

WinVmQuery(addr: u64): ?(state: u32, prot: u32, alloc_prot: u32) {
    var mbi: [6]u64 = [0, 0, 0, 0, 0, 0]
    var n: uint = 0
    unsafe "invariant: mbi is a writable 48-byte x64 MEMORY_BASIC_INFORMATION buffer aligned for its 64-bit fields; established by: local [6]u64 array literal above" {
        n = VirtualQuery(raw.FromAddr[u8](Trunc[uint](addr)), raw.PtrCast[u64, u8](raw.OfMut(mut mbi[0])), 48)
    }
    if n < 48 {
        return none
    }
    // MEMORY_BASIC_INFORMATION (x64): offset 16 (mbi[2] low u32) = AllocationProtect;
    // offset 32 (mbi[4] low u32) = State; offset 36 (mbi[4] high u32) = Protect.
    alloc_prot := Trunc[u32](mbi[2] & 0xFFFF_FFFF)
    state := Trunc[u32](mbi[4] & 0xFFFF_FFFF)
    prot := Trunc[u32](mbi[4] >> 32)
    return some((state: state, prot: prot, alloc_prot: alloc_prot))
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

struct ForeignThreadRec {
    entry: fn(u64)
    arg: u64
}

ForeignThreadTrampoline(p: *u8): u32 {
    unsafe "invariant: p is the 4 KiB page allocated in SpawnForeignThread holding ForeignThreadRec and freed here before entry runs; established by: SpawnForeignThread" {
        rec := raw.Read[ForeignThreadRec](raw.PtrCast[u8, ForeignThreadRec](p))
        _ = VirtualFree(p, 0, MemRelease)
        f := rec.entry
        f(rec.arg)
    }
    return 0
}

// Unified foreign-thread spawn/join Win32 helper (tests only; dead-code-eliminated from shipping binaries).
WinForeignThreadOp(spawn: bool, entry: ?fn(u64), arg: u64, join_handle: u64): ForeignThread {
    unsafe "invariant: on spawn, VirtualAlloc allocates one committed page for ForeignThreadRec, CreateThread passes it to ForeignThreadTrampoline, and GetLastError is read before any suspension (CS44); on join, join_handle is a live Windows thread HANDLE joined and closed once; established by: ForeignThread ownership and Win32 kernel32 ABI" {
        if !spawn {
            w := WaitForSingleObject(Trunc[uint](join_handle), WaitInfinite)
            closed := CloseHandle(Trunc[uint](join_handle))
            return ForeignThread(ok: w == 0 && closed != 0, handle: 0, os_err: 0)
        }
        fn_entry := entry else {
            return ForeignThread(ok: false, handle: 0, os_err: ErrInvalidParam)
        }
        rec := raw.PtrCast[u8, ForeignThreadRec](VirtualAlloc(raw.Null[u8](), 4096, MemCommit | MemReserve, PageReadWrite))
        if raw.IsNull(rec) {
            return ForeignThread(ok: false, handle: 0, os_err: i64(GetLastError()))
        }
        raw.Write[ForeignThreadRec](rec, ForeignThreadRec(entry: fn_entry, arg: arg))
        var tid: u32 = 0
        h := CreateThread(
            raw.Null[u8](),
            ForeignThreadStackBytes,
            ForeignThreadTrampoline,
            raw.PtrCast[ForeignThreadRec, u8](rec),
            StackReservation,
            raw.OfMut(mut tid),
        )
        if h == 0 {
            err := GetLastError()
            _ = VirtualFree(raw.PtrCast[ForeignThreadRec, u8](rec), 0, MemRelease)
            return ForeignThread(ok: false, handle: 0, os_err: i64(err))
        }
        return ForeignThread(ok: true, handle: u64(h), os_err: 0)
    }
}

/// Starts a foreign OS thread outside the Mk runtime calling `entry(arg)` (tests only).
/// Never called from shipping binaries so dead-code elimination omits CreateThread from octavian.exe and octavianjs.dll.
export SpawnForeignThread(entry: fn(u64), arg: u64): ForeignThread {
    return WinForeignThreadOp(true, some(entry), arg, 0)
}

/// Waits for a foreign OS thread started by SpawnForeignThread to exit and closes its OS handle (tests only).
export JoinForeignThread(t: ForeignThread): bool {
    if !t.ok || t.handle == 0 {
        return false
    }
    return WinForeignThreadOp(false, none, 0, t.handle).ok
}

EncodeUtf16Nul(path: str, buf: mut []u16): bool {
    bs := path.AsBytes()
    if bs.Len() == 0 || buf.Len() < 2 {
        return false
    }
    max_units := buf.Len() - 1
    var i := 0
    var out := 0
    for i < bs.Len() {
        b0 := bs[i]
        if b0 == 0 {
            return false
        }
        if b0 < 0x80 {
            if out >= max_units {
                return false
            }
            buf[out] = u16(b0)
            out += 1
            i += 1
        } else if (b0 & 0xE0) == 0xC0 {
            if i + 1 >= bs.Len() || out >= max_units {
                return false
            }
            b1 := bs[i + 1]
            if (b1 & 0xC0) != 0x80 {
                return false
            }
            cp := ((u32(b0) & 0x1F) << 6) | (u32(b1) & 0x3F)
            if cp < 0x80 {
                return false
            }
            buf[out] = Trunc[u16](cp)
            out += 1
            i += 2
        } else if (b0 & 0xF0) == 0xE0 {
            if i + 2 >= bs.Len() || out >= max_units {
                return false
            }
            b1 := bs[i + 1]
            b2 := bs[i + 2]
            if (b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80 {
                return false
            }
            cp := ((u32(b0) & 0x0F) << 12) | ((u32(b1) & 0x3F) << 6) | (u32(b2) & 0x3F)
            if cp < 0x800 || (cp >= 0xD800 && cp <= 0xDFFF) {
                return false
            }
            buf[out] = Trunc[u16](cp)
            out += 1
            i += 3
        } else if (b0 & 0xF8) == 0xF0 {
            if i + 3 >= bs.Len() || out + 1 >= max_units {
                return false
            }
            b1 := bs[i + 1]
            b2 := bs[i + 2]
            b3 := bs[i + 3]
            if (b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80 || (b3 & 0xC0) != 0x80 {
                return false
            }
            cp := ((u32(b0) & 0x07) << 18) | ((u32(b1) & 0x3F) << 12) | ((u32(b2) & 0x3F) << 6) | (u32(b3) & 0x3F)
            if cp < 0x1_0000 || cp > 0x10_FFFF {
                return false
            }
            adj := cp -% 0x1_0000
            buf[out] = Trunc[u16](0xD800 | (adj >> 10))
            buf[out + 1] = Trunc[u16](0xDC00 | (adj & 0x3FF))
            out += 2
            i += 4
        } else {
            return false
        }
    }
    buf[out] = 0
    return true
}

// Unified crash-record file mapping open/close Win32 boundary.
WinCrashMapOp(open: bool, wide: []u16, size: u64, closing: CrashMapResult): CrashMapResult {
    var fh: uint = InvalidHandleValue
    var mh: uint = 0
    var map_view := raw.Null[u8]()
    var err: u32 = 0
    high := Trunc[u32](size >> 32)
    low := Trunc[u32](size & 0xFFFF_FFFF)
    unsafe "invariant: on open, wide is a NUL-terminated UTF-16 path, size > 0, and GetLastError is read before any suspension (CS44); on close, closing holds live view/handles returned by CrashMapOpen closed at most once; established by: EncodeUtf16Nul, size checks, and closing.ok" {
        if !open {
            var ok_unmap: i32 = 1
            var ok_map: i32 = 1
            var ok_file: i32 = 1
            if closing.addr != 0 {
                ok_unmap = UnmapViewOfFile(raw.FromAddr[u8](Trunc[uint](closing.addr)))
            }
            if closing.map_handle != 0 {
                ok_map = CloseHandle(Trunc[uint](closing.map_handle))
            }
            if closing.file_handle != 0 && Trunc[uint](closing.file_handle) != InvalidHandleValue {
                ok_file = CloseHandle(Trunc[uint](closing.file_handle))
            }
            return CrashMapResult(
                ok: ok_unmap != 0 && ok_map != 0 && ok_file != 0,
                addr: 0,
                size: 0,
                file_handle: 0,
                map_handle: 0,
                os_err: 0,
            )
        }
        fh = CreateFileW(
            raw.Data(wide),
            GenericRead | GenericWrite,
            FileShareAll,
            raw.Null[u8](),
            CreateAlways,
            FileAttributeNormal,
            0,
        )
        if fh == InvalidHandleValue {
            err = GetLastError()
        } else {
            mh = CreateFileMappingW(fh, raw.Null[u8](), PageReadWrite, high, low, raw.Null[u16]())
            if mh == 0 {
                err = GetLastError()
                _ = CloseHandle(fh)
                fh = InvalidHandleValue
            } else {
                map_view = MapViewOfFile(mh, FileMapAllWrite, 0, 0, Trunc[uint](size))
                if raw.IsNull(map_view) {
                    err = GetLastError()
                    _ = CloseHandle(mh)
                    _ = CloseHandle(fh)
                    mh = 0
                    fh = InvalidHandleValue
                }
            }
        }
    }
    if raw.IsNull(map_view) {
        return CrashMapResult(ok: false, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: i64(err))
    }
    return CrashMapResult(
        ok: true,
        addr: u64(raw.Addr(map_view)),
        size: size,
        file_handle: u64(fh),
        map_handle: u64(mh),
        os_err: 0,
    )
}

/// Creates or truncates `path` to `size` bytes and maps it read-write shared for `--crash-record`.
export CrashMapOpen(path: str, size: u64): CrashMapResult {
    if size == 0 || size > 0x7FFF_FFFF_FFFF_FFFF || path.Len() == 0 {
        return CrashMapResult(ok: false, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: ErrInvalidParam)
    }
    var wide: [1024]u16 = [0; 1024]
    if !EncodeUtf16Nul(path, mut wide[..]) {
        return CrashMapResult(ok: false, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: ErrPathTooLong)
    }
    empty := CrashMapResult(ok: false, addr: 0, size: 0, file_handle: 0, map_handle: 0, os_err: 0)
    return WinCrashMapOp(true, wide[..], size, empty)
}

/// Unmaps and closes a crash-record file mapping opened by CrashMapOpen.
export CrashMapClose(m: CrashMapResult): bool {
    if !m.ok {
        return false
    }
    empty: [0]u16 = []
    return WinCrashMapOp(false, empty[..], 0, m).ok
}

/// Returns a monotonic timestamp in nanoseconds without needing an Io.
/// Uses QueryPerformanceFrequency + QueryPerformanceCounter with 128-bit MulWide/DivWide conversion
/// so sub-second remainders never overflow u64 regardless of counter frequency.
export MonotonicNowNs(): u64 {
    var freq: i64 = 0
    var cnt: i64 = 0
    var ok_f: i32 = 0
    var ok_c: i32 = 0
    unsafe "invariant: freq and cnt are local i64 stack variables passed to QueryPerformanceFrequency and QueryPerformanceCounter; established by: local declarations above" {
        ok_f = QueryPerformanceFrequency(raw.OfMut(mut freq))
        ok_c = QueryPerformanceCounter(raw.OfMut(mut cnt))
    }
    if ok_f == 0 || ok_c == 0 || freq <= 0 || cnt <= 0 {
        return 0
    }
    f := Trunc[u64](freq)
    c := Trunc[u64](cnt)
    secs := c / f
    rem := c % f
    w := math.MulWide(rem, 1_000_000_000)
    // INVARIANT mono-divwide: f > 0 and rem < f, so rem * 1e9 < f * 2^64 and w.hi < f.
    d := math.DivWide(w.hi, w.lo, f)
    return (secs *% 1_000_000_000) +% d.q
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
/// Never called from shipping binaries so dead-code elimination omits CreateThread from octavian.exe and octavianjs.dll.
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
