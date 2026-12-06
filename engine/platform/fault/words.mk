// Why: Provides the single static word array backing the claim table and preallocated per-cluster fault sinks with bounds-isolated row slices.
// What: `ClaimStride`, `DiagWords`, `SinkStride`, `TableWords`, and table/row/diagnostic-word accessors (`ClaimRangeWord`, `ClaimOwnerWord`, `SinkClusterWord`, `SinkHandleWord`, `SinkDiagWord`, `SinkDiagWords`).
// How: Slices the subtable first and then the row so any out-of-bounds index traps on that slice rather than aliasing adjacent slots or sinks.

import std.atomic
import std.mem
import std.raw

/// Words per claim slot: the packed range, then the owner.
const ClaimStride: int = 2

/// Words of a fault sink's preallocated diagnostic buffer.
const DiagWords: int = 24

/// Words per fault sink: the cluster id, the diagnostic handle, then the diagnostic buffer.
const SinkStride: int = 2 + DiagWords

// The sinks' words follow the claim table's.
const SinkBase: int = ClaimSlots * ClaimStride

/// Words of TableWords: the claim table's, then the sinks'.
const TableLen: int = SinkBase + SinkSlots * SinkStride

var TableWords: [TableLen]atomic.Atomic[u64] = mem.Zeroed[[TableLen]atomic.Atomic[u64]]()

// The two tables TableWords holds.
enum FaultTable {
    Claims
    Sinks
}

// Slice the table first and then the row, so an out-of-bounds row can never reach another table.
Row(t: FaultTable, row: int): []atomic.Atomic[u64] {
    words := match t {
        .Claims { TableWords[0..SinkBase] }
        .Sinks { TableWords[SinkBase..TableLen] }
    }
    stride := match t {
        .Claims { ClaimStride }
        .Sinks { SinkStride }
    }
    return words[row * stride..row * stride + stride]
}

ClaimRange(i: int): &atomic.Atomic[u64] {
    return &Row(FaultTable.Claims, i)[0]
}

ClaimOwner(i: int): &atomic.Atomic[u64] {
    return &Row(FaultTable.Claims, i)[1]
}

SinkCluster(i: int): &atomic.Atomic[u64] {
    return &Row(FaultTable.Sinks, i)[0]
}

SinkHandle(i: int): &atomic.Atomic[u64] {
    return &Row(FaultTable.Sinks, i)[1]
}

// Word `k` of sink i's diagnostic buffer; a `k` past the buffer's end is past the row, a `bounds` panic (DiagWriter's
// `k` is never negative).
SinkDiagWord(i: int, k: int): &atomic.Atomic[u64] {
    return &Row(FaultTable.Sinks, i)[2 + k]
}

// Sink i's diagnostic buffer as the plain words the OS write reads; the dying filter alone fills them, through
// SinkDiagWord on this thread, before it hands them over (EndClaimedFault).
SinkDiag(i: int): []u64 {
    words := Row(FaultTable.Sinks, i)[2..]
    unsafe "invariant: atomic.Atomic[u64] wraps one raw.Atomic[u64] field wrapping one u64, so these DiagWords consecutive static words have u64 size and alignment (std/atomic/atomic_t.mk:46, std/raw/raw.mk:105, doc/reference.md:2717 at e27ea977); the first dying filter alone touches its sink's buffer and finishes its atomic stores on this thread before the plain read, as does the diagnostic test; established by: Row's checked slice and EndClaimedFault's one-shot Dying claim" {
        return raw.Slice[u64](raw.PtrCast[atomic.Atomic[u64], u64](raw.Data(words)), words.Len())
    }
}
