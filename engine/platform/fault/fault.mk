// Why: Manages the process-wide shared memory mapping used to persist crash records across panics and fatal faults.
// What: `Layer`, `OpenCrashRecord`, `CloseCrashRecord`, `CrashRecordBase`, `CrashRecordSize`, `CrashRecordActiveAccessors`, and bounded read/write helpers (`WriteCrashU32`, `WriteCrashU64`, `WriteCrashBytes`, `ZeroCrashRange`, `ReadCrashU32`, `ReadCrashU64`, `ReadCrashBytes`).
// How: Publishes the mapped base and size via release stores and guards lock-free panic-hook accessors with an active-accessor refcount drained by `CloseCrashRecord` before unmapping.

import native
import std.atomic
import std.raw
import vm

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + native.Layer() + vm.Layer()
}

const CrashAccessOpenBit: u32 = 0x8000_0000
const CrashAccessCountMask: u32 = 0x7FFF_FFFF

// Process-wide crash record mapping registry.
// Initialized at most once on `--crash-record` startup and cleared on clean shutdown;
// read lock-free in MkPanicHook / WriteCrashReport with an active-accessor refcount preventing UAF
// during concurrent `CloseCrashRecord` teardown.
struct CrashRecordReg {
    base: atomic.Atomic[u64]
    size: atomic.Atomic[u64]
    file_handle: atomic.Atomic[u64]
    map_handle: atomic.Atomic[u64]
    active: atomic.Atomic[u32]
    access_state: atomic.Atomic[u32]
}

var CrashRecord: CrashRecordReg = CrashRecordReg(
    base: atomic.Atomic[u64].New(0),
    size: atomic.Atomic[u64].New(0),
    file_handle: atomic.Atomic[u64].New(0),
    map_handle: atomic.Atomic[u64].New(0),
    active: atomic.Atomic[u32].New(0),
    access_state: atomic.Atomic[u32].New(0),
)

// Acquires a refcount guard on the mapped crash record; fails with `none` if unmapped or closing.
AcquireCrashAccess(): ?(base: u64, size: u64) {
    for {
        // acquire; pairs with release in OpenCrashRecord and CloseCrashRecord
        st := CrashRecord.access_state.Load(atomic.Acquire)
        if (st & CrashAccessOpenBit) == 0 {
            return none
        }
        cnt := st & CrashAccessCountMask
        if cnt >= CrashAccessCountMask -% 1 {
            return none
        }
        // acq_rel; pairs with the release in OpenCrashRecord and acquire in CloseCrashRecord
        r := CrashRecord.access_state.CompareExchange(st, st +% 1, atomic.AcqRel, atomic.Acquire)
        if r.ok {
            // acquire; pairs with release stores in OpenCrashRecord
            base := CrashRecord.base.Load(atomic.Acquire)
            // acquire; pairs with release stores in OpenCrashRecord
            sz := CrashRecord.size.Load(atomic.Acquire)
            if base == 0 || sz == 0 {
                ReleaseCrashAccess()
                return none
            }
            return some((base: base, size: sz))
        }
        atomic.Pause()
    }
}

ReleaseCrashAccess() {
    // release; pairs with acquire wait loop in CloseCrashRecord before CrashMapClose
    _ = CrashRecord.access_state.FetchSub(1, atomic.Release)
}

CopyIntoCrash(base: u64, offset: u64, src: []u8, n: int) {
    unsafe "invariant: caller holds an active CrashRecord access refcount via AcquireCrashAccess, base != 0, and offset + n <= sz, so [base + offset, base + offset + n) lies inside the live mapped crash record; established by: AcquireCrashAccess and caller bounds check" {
        raw.Copy[u8](raw.FromAddr[u8](Trunc[uint](base +% offset)), raw.Data(src), n)
    }
}

CopyFromCrash(dst: mut []u8, base: u64, offset: u64, n: int) {
    unsafe "invariant: caller holds an active CrashRecord access refcount via AcquireCrashAccess, base != 0, and offset + n <= sz, so [base + offset, base + offset + n) lies inside the live mapped crash record; established by: AcquireCrashAccess and caller bounds check" {
        raw.Copy[u8](raw.DataMut(dst), raw.FromAddr[u8](Trunc[uint](base +% offset)), n)
    }
}

ZeroCrashAt(base: u64, offset: u64, n: int) {
    unsafe "invariant: caller holds an active CrashRecord access refcount via AcquireCrashAccess, base != 0, and offset + n <= sz, so [base + offset, base + offset + n) lies inside the live mapped crash record; established by: AcquireCrashAccess and caller bounds check" {
        raw.Fill(raw.FromAddr[u8](Trunc[uint](base +% offset)), 0, n)
    }
}

/// Opens and maps `path` of `size` bytes as the process-wide writable crash record (`--crash-record`).
/// Returns false if already open or if the OS mapping fails.
export OpenCrashRecord(path: str, size: u64): bool {
    // acq_rel on success, acquire on failure; pairs with release in CloseCrashRecord
    claim := CrashRecord.active.CompareExchange(0, 1, atomic.AcqRel, atomic.Acquire)
    if !claim.ok {
        return false
    }
    res := native.CrashMapOpen(path, size)
    if !res.ok || res.addr == 0 || res.size == 0 {
        // release; pairs with acquire in OpenCrashRecord
        CrashRecord.active.Store(0, atomic.Release)
        return false
    }
    // release; pairs with acquire loads in CrashRecordSize and AcquireCrashAccess
    CrashRecord.size.Store(res.size, atomic.Release)
    // release; pairs with acquire load in CloseCrashRecord
    CrashRecord.file_handle.Store(res.file_handle, atomic.Release)
    // release; pairs with acquire load in CloseCrashRecord
    CrashRecord.map_handle.Store(res.map_handle, atomic.Release)
    // release; publishes non-zero base after size/handles (pairs with acquire in CrashRecordBase and AcquireCrashAccess)
    CrashRecord.base.Store(res.addr, atomic.Release)
    // release; pairs with the acquire in AcquireCrashAccess and CloseCrashRecord
    CrashRecord.access_state.Store(CrashAccessOpenBit, atomic.Release)
    return true
}

/// Unmaps and closes the active process-wide crash record if one is mapped, waiting for all active accessors to finish.
export CloseCrashRecord(): bool {
    // Clear CrashAccessOpenBit atomically so no new accessors enter; return false if already closed/closing.
    for {
        // acquire; pairs with release in OpenCrashRecord and ReleaseCrashAccess
        st := CrashRecord.access_state.Load(atomic.Acquire)
        if (st & CrashAccessOpenBit) == 0 {
            return false
        }
        // acq_rel; pairs with the release in OpenCrashRecord and acquire in AcquireCrashAccess
        r := CrashRecord.access_state.CompareExchange(st, st & CrashAccessCountMask, atomic.AcqRel, atomic.Acquire)
        if r.ok {
            break
        }
        atomic.Pause()
    }
    // acq_rel; pairs with release in OpenCrashRecord and acquire in CrashRecordBase
    base := CrashRecord.base.Swap(0, atomic.AcqRel)
    // acquire; pairs with release stores in OpenCrashRecord
    sz := CrashRecord.size.Load(atomic.Acquire)
    // acquire; pairs with release store in OpenCrashRecord
    fh := CrashRecord.file_handle.Load(atomic.Acquire)
    // acquire; pairs with release store in OpenCrashRecord
    mh := CrashRecord.map_handle.Load(atomic.Acquire)
    // release; pairs with acquire loads in CrashRecordSize
    CrashRecord.size.Store(0, atomic.Release)
    // release; pairs with acquire load of file_handle in CloseCrashRecord
    CrashRecord.file_handle.Store(0, atomic.Release)
    // release; pairs with acquire load of map_handle in CloseCrashRecord
    CrashRecord.map_handle.Store(0, atomic.Release)
    // Drain all in-flight accessors holding a refcount before unmapping the OS memory.
    // acquire; pairs with release FetchSub(1) in ReleaseCrashAccess
    for (CrashRecord.access_state.Load(atomic.Acquire) & CrashAccessCountMask) != 0 {
        atomic.Pause()
    }
    ok := if base != 0 {
        native.CrashMapClose(native.CrashMapResult(
            ok: true,
            addr: base,
            size: sz,
            file_handle: fh,
            map_handle: mh,
            os_err: 0,
        ))
    } else {
        false
    }
    // release; pairs with acquire/acq_rel in OpenCrashRecord
    CrashRecord.active.Store(0, atomic.Release)
    return ok
}

/// Returns the mapped crash-record base address, or 0 if unmapped.
export CrashRecordBase(): u64 {
    // acquire; pairs with release store in OpenCrashRecord
    return CrashRecord.base.Load(atomic.Acquire)
}

/// Returns the mapped crash-record byte size, or 0 if unmapped.
export CrashRecordSize(): u64 {
    // acquire; pairs with release store in OpenCrashRecord
    return CrashRecord.size.Load(atomic.Acquire)
}

/// Returns the count of in-flight crash-record accessors (diagnostic/test helper).
export CrashRecordActiveAccessors(): u32 {
    // acquire; pairs with acq_rel/release updates in AcquireCrashAccess and ReleaseCrashAccess
    return CrashRecord.access_state.Load(atomic.Acquire) & CrashAccessCountMask
}

/// Writes a little-endian `u32` at `offset` inside the mapped crash record; returns false if unmapped or out of bounds.
export WriteCrashU32(offset: u64, v: u32): bool {
    acc := AcquireCrashAccess() else {
        return false
    }
    defer ReleaseCrashAccess()
    if acc.size < 4 || offset > (acc.size -% 4) {
        return false
    }
    var buf: [4]u8 = [
        Trunc[u8](v & 0xFF),
        Trunc[u8]((v >> 8) & 0xFF),
        Trunc[u8]((v >> 16) & 0xFF),
        Trunc[u8]((v >> 24) & 0xFF),
    ]
    CopyIntoCrash(acc.base, offset, buf[..], 4)
    return true
}

/// Writes a little-endian `u64` at `offset` inside the mapped crash record; returns false if unmapped or out of bounds.
export WriteCrashU64(offset: u64, v: u64): bool {
    acc := AcquireCrashAccess() else {
        return false
    }
    defer ReleaseCrashAccess()
    if acc.size < 8 || offset > (acc.size -% 8) {
        return false
    }
    var buf: [8]u8 = [
        Trunc[u8](v & 0xFF),
        Trunc[u8]((v >> 8) & 0xFF),
        Trunc[u8]((v >> 16) & 0xFF),
        Trunc[u8]((v >> 24) & 0xFF),
        Trunc[u8]((v >> 32) & 0xFF),
        Trunc[u8]((v >> 40) & 0xFF),
        Trunc[u8]((v >> 48) & 0xFF),
        Trunc[u8]((v >> 56) & 0xFF),
    ]
    CopyIntoCrash(acc.base, offset, buf[..], 8)
    return true
}

/// Copies up to `src.Len()` bytes into the mapped crash record starting at `offset`; returns the byte count written.
export WriteCrashBytes(offset: u64, src: []u8): int {
    if src.Len() <= 0 {
        return 0
    }
    acc := AcquireCrashAccess() else {
        return 0
    }
    defer ReleaseCrashAccess()
    if offset >= acc.size {
        return 0
    }
    avail := acc.size -% offset
    n := if Trunc[u64](src.Len()) < avail { src.Len() } else { Trunc[int](avail) }
    if n <= 0 {
        return 0
    }
    CopyIntoCrash(acc.base, offset, src, n)
    return n
}

/// Zeroes `[offset, offset + len)` inside the mapped crash record; returns false if unmapped or out of bounds.
export ZeroCrashRange(offset: u64, len: u64): bool {
    acc := AcquireCrashAccess() else {
        return false
    }
    defer ReleaseCrashAccess()
    if offset > acc.size || len > (acc.size -% offset) || len > 0x7FFF_FFFF {
        return false
    }
    if len == 0 {
        return true
    }
    ZeroCrashAt(acc.base, offset, Trunc[int](len))
    return true
}

/// Reads a little-endian `u32` from `offset` inside the mapped crash record; returns none if unmapped or out of bounds.
export ReadCrashU32(offset: u64): ?u32 {
    acc := AcquireCrashAccess() else {
        return none
    }
    defer ReleaseCrashAccess()
    if acc.size < 4 || offset > (acc.size -% 4) {
        return none
    }
    var buf: [4]u8 = [0; 4]
    CopyFromCrash(mut buf[..], acc.base, offset, 4)
    v := u32(buf[0]) | (u32(buf[1]) << 8) | (u32(buf[2]) << 16) | (u32(buf[3]) << 24)
    return some(v)
}

/// Reads a little-endian `u64` from `offset` inside the mapped crash record; returns none if unmapped or out of bounds.
export ReadCrashU64(offset: u64): ?u64 {
    acc := AcquireCrashAccess() else {
        return none
    }
    defer ReleaseCrashAccess()
    if acc.size < 8 || offset > (acc.size -% 8) {
        return none
    }
    var buf: [8]u8 = [0; 8]
    CopyFromCrash(mut buf[..], acc.base, offset, 8)
    v := u64(buf[0]) | (u64(buf[1]) << 8) | (u64(buf[2]) << 16) | (u64(buf[3]) << 24) | (u64(buf[4]) << 32) | (u64(buf[5]) << 40) | (u64(buf[6]) << 48) | (u64(buf[7]) << 56)
    return some(v)
}

/// Reads up to `dst.Len()` bytes from `offset` inside the mapped crash record; returns the byte count read.
export ReadCrashBytes(offset: u64, dst: mut []u8): int {
    if dst.Len() <= 0 {
        return 0
    }
    acc := AcquireCrashAccess() else {
        return 0
    }
    defer ReleaseCrashAccess()
    if offset >= acc.size {
        return 0
    }
    avail := acc.size -% offset
    n := if Trunc[u64](dst.Len()) < avail { dst.Len() } else { Trunc[int](avail) }
    if n <= 0 {
        return 0
    }
    CopyFromCrash(dst, acc.base, offset, n)
    return n
}
