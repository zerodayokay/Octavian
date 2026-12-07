import std.atomic
import std.mem
import std.raw

// The fault filter's static claim slots and fault sinks. The filter reads the tables without a lock (SX30).

/// Words per claim slot: the packed range, then the owner.
const ClaimStride: int = 2

/// Words of a fault sink's preallocated diagnostic buffer (07-security.md 14.2 rule 2; L-131).
const DiagWords: int = 24

/// Words per fault sink: the cluster id, the diagnostic handle, then the diagnostic buffer.
const SinkStride: int = 2 + DiagWords

/// Maximum number of hardware-trap redirect sites held in each double-buffered bank (`plan/W1.md`, `L-677`).
export const TrapTableCap: int = 8192

// Number of double-buffered trap-table banks (active bank + writer scratch bank).
const TrapBanks: int = 2

// Words per trap-site slot: `fault_pc`, `handler_pc`, and `kind`.
const TrapStride: int = 3

// Words in one trap-table bank.
const TrapBankWords: int = TrapTableCap * TrapStride

// The sinks' words follow the claim table's; the trap-table banks follow the sinks'.
const SinkBase: int = ClaimSlots * ClaimStride
const TrapBase: int = SinkBase + SinkSlots * SinkStride

/// Words of TableWords: the claim table's, the sinks', then the two trap-table banks.
const TableLen: int = TrapBase + TrapBanks * TrapBankWords

var TableWords: [TableLen]atomic.Atomic[u64] = mem.Zeroed[[TableLen]atomic.Atomic[u64]]()

// The four tables TableWords holds.
enum FaultTable {
    Claims
    Sinks
    Traps0
    Traps1
}

// Slice the table first and then the row, so an out-of-bounds row can never reach another table.
Row(t: FaultTable, row: int): []atomic.Atomic[u64] {
    words := match t {
        .Claims { TableWords[0..SinkBase] }
        .Sinks { TableWords[SinkBase..TrapBase] }
        .Traps0 { TableWords[TrapBase..TrapBase + TrapBankWords] }
        .Traps1 { TableWords[TrapBase + TrapBankWords..TableLen] }
    }
    stride := match t {
        .Claims { ClaimStride }
        .Sinks { SinkStride }
        .Traps0 { TrapStride }
        .Traps1 { TrapStride }
    }
    return words[row * stride..row * stride + stride]
}

TrapBankTable(bank: int): FaultTable {
    return if bank == 0 { FaultTable.Traps0 } else { FaultTable.Traps1 }
}

TrapSiteFaultPc(bank: int, i: int): &atomic.Atomic[u64] {
    return &Row(TrapBankTable(bank), i)[0]
}

TrapSiteHandlerPc(bank: int, i: int): &atomic.Atomic[u64] {
    return &Row(TrapBankTable(bank), i)[1]
}

TrapSiteKind(bank: int, i: int): &atomic.Atomic[u64] {
    return &Row(TrapBankTable(bank), i)[2]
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
