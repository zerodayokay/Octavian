// Why: Tracks heap cage and VM-stack address ranges so the process fault filter can distinguish engine memory faults from unrelated host faults without taking locks.
// What: `ClaimSlots`, `NoAgent`, `ClaimKind`, `ClaimHit`, `Claim`, `Unclaim`, `Reown`, and `Lookup`.
// How: Packs each 64 KiB-aligned range (`base >> 16` | `size >> 16` | `kind + 1`) into one atomic word beside its owner word; writers serialize under a leaf spinlock while `Lookup` scans lock-free with acquire loads.

import std.atomic
import std.runtime

/// Slots of the claim table: two cage ranges per cluster and one VM stack per agent.
export const ClaimSlots: int = 4096

/// The agent field of a claim no agent owns (the cage's ranges, or a VM stack before `Reown`).
export const NoAgent: u32 = 0xFFFF_FFFF

const GranuleShift: u64 = 16
const GranuleMask: u64 = 0xFFFF
const BaseBits: u64 = 31
const SizeBits: u64 = 25
const SizeShift: u64 = 31
const KindShift: u64 = 56

/// What a claimed range is: a cluster's object cage or data cage, or an agent's VM stack.
export enum ClaimKind {
    CageObject
    CageData
    VmStack
}

/// A claim the filter found for a faulting address.
export struct ClaimHit {
    /// What the claimed range is.
    export kind: ClaimKind
    /// The owning cluster's id, 0 when no cluster registered it (a test's bare cage or VM stack).
    export cluster: u32
    /// The owning agent's id, or `NoAgent`.
    export agent: u32
}

// One past the highest slot ever used, so the filter scans only the used prefix; it only grows.
var ClaimsUsed: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

struct ClaimWriterState {
    filter_refs: u32
    filter_id: ?runtime.FilterId
}

// The claim table's writer lock: a leaf lock, never taken by the fault filter. Also guards
// InstallFilter / ReleaseFilter / UninstallFilter registration transitions (same module, never called under Claim).
// lock claim table's writer lock
var ClaimLock: atomic.Spin[ClaimWriterState] = atomic.Spin[ClaimWriterState].New(
    ClaimWriterState(filter_refs: 0, filter_id: none),
)

KindCode(k: ClaimKind): u64 {
    return match k {
        .CageObject { 1 }
        .CageData { 2 }
        .VmStack { 3 }
    }
}

KindOfCode(code: u64): ClaimKind {
    return match code {
        1 { ClaimKind.CageObject }
        2 { ClaimKind.CageData }
        _ { ClaimKind.VmStack }
    }
}

// Packs a range into one nonzero word, or 0 when it does not fit the encoding.
PackRange(base: u64, size: u64, kind: ClaimKind): u64 {
    if size == 0 || (base & GranuleMask) != 0 || (size & GranuleMask) != 0 {
        return 0
    }
    b := base >> GranuleShift
    s := size >> GranuleShift
    if (b >> BaseBits) != 0 || (s >> SizeBits) != 0 {
        return 0
    }
    return b | (s << SizeShift) | (KindCode(kind) << KindShift)
}

RangeBase(w: u64): u64 {
    return (w & ((1 << BaseBits) -% 1)) << GranuleShift
}

RangeSize(w: u64): u64 {
    return ((w >> SizeShift) & ((1 << SizeBits) -% 1)) << GranuleShift
}

/// Registers `[base, base + size)` as claimed by `cluster` and `agent`; false when the range is not 64 KiB aligned or
/// the table is full. Takes the writer lock; O(used slots).
export Claim(base: u64, size: u64, kind: ClaimKind, cluster: u32, agent: u32): bool {
    w := PackRange(base, size, kind)
    if w == 0 {
        return false
    }
    var g := ClaimLock.Lock()
    defer g.Unlock()
    // relaxed: ClaimsUsed changes only under ClaimLock, which this task holds
    used := ClaimsUsed.Load(atomic.Relaxed)
    var i: u32 = 0
    // relaxed: ranges change only under ClaimLock, which this task holds
    for i < used && ClaimRange(Cast[int](i)).Load(atomic.Relaxed) != 0 {
        i += 1
    }
    if Cast[int](i) >= ClaimSlots {
        return false
    }
    // relaxed; published by the release store of range below
    ClaimOwner(Cast[int](i)).Store((u64(cluster) << 32) | u64(agent), atomic.Relaxed)
    // release; pairs with the filter's acquire load of range in Lookup, so it sees the owner written above
    ClaimRange(Cast[int](i)).Store(w, atomic.Release)
    if i == used {
        // release; pairs with Lookup's acquire load, after the range's store, so a scanned slot is a written one
        ClaimsUsed.Store(used + 1, atomic.Release)
    }
    return true
}

// The slot holding the range that starts at `base`, under ClaimLock.
SlotAt(base: u64): ?int {
    // relaxed: ClaimsUsed and ranges change only under ClaimLock, which the caller holds
    used := Cast[int](ClaimsUsed.Load(atomic.Relaxed))
    for i in 0..used {
        // relaxed; pairs with nothing: Claim's and Unclaim's stores of range run under ClaimLock, as this load does
        w := ClaimRange(i).Load(atomic.Relaxed)
        if w != 0 && RangeBase(w) == base {
            return some(i)
        }
    }
    return none
}

/// Removes the claim on the range starting at `base`; false when none is registered. A range is unclaimed before its
/// reservation is released, so a reused address is never claimed for its old owner.
export Unclaim(base: u64): bool {
    var g := ClaimLock.Lock()
    defer g.Unlock()
    i := SlotAt(base) else {
        return false
    }
    // release; pairs with the filter's acquire load of range in Lookup
    ClaimRange(i).Store(0, atomic.Release)
    return true
}

/// Sets the owner of the claim on the range starting at `base` (a VM stack once its agent is known); false when none
/// is registered.
export Reown(base: u64, cluster: u32, agent: u32): bool {
    var g := ClaimLock.Lock()
    defer g.Unlock()
    i := SlotAt(base) else {
        return false
    }
    // release; pairs with the filter's acquire load of owner in Lookup
    ClaimOwner(i).Store((u64(cluster) << 32) | u64(agent), atomic.Release)
    return true
}

/// Finds the claim naming `addr`, without a lock, allocation, or cage read, for the fault filter.
/// of the table. O(used slots). A range unclaimed and reused between its two loads may report the newer owner; both
/// end the process with status 71.
export Lookup(addr: u64): ?ClaimHit {
    // acquire; pairs with Claim's release store of ClaimsUsed
    used := Cast[int](ClaimsUsed.Load(atomic.Acquire))
    for i in 0..used {
        // acquire; pairs with Claim's release store of range, after the owner's store
        w := ClaimRange(i).Load(atomic.Acquire)
        if w != 0 && addr -% RangeBase(w) < RangeSize(w) {
            // acquire; pairs with Claim's and Reown's stores of owner
            o := ClaimOwner(i).Load(atomic.Acquire)
            return some(ClaimHit(kind: KindOfCode(w >> KindShift), cluster: Trunc[u32](o >> 32), agent: Trunc[u32](o)))
        }
    }
    return none
}
