// Why: Halo needs a top-level layer witness, stress-mode flags, safe bump allocation wrapper, and cell-start/block-transition HV4 verification hooks.
// What: Layer, StressPublishAll, StressPrivateIntoPublic, InvalidSize, AllocError, BumpAlloc, Hv4HaloStatus, Hv4FailHook, CheckHv4CellStart, AssertHv4CellStart, and AssertHv4BlockTransition.
// How: BumpAlloc converts Cx bump failures into a typed error union without panicking, and the HV4 helpers validate cell start bits and block-state transitions in non-Release builds.

import barrier
import cage
import cx
import data
import oct_base.sync
import roots
import std.build
import trusted
import tuning

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + barrier.Layer() + cage.Layer() + data.Layer() + sync.Layer() + roots.Layer() + trusted.Layer() + tuning.Layer()
}

/// `publish-all` stress mode bit: triggers back-to-back public collection cycles.
export const StressPublishAll: u32 = 1 << 20

/// `private-into-public` stress mode bit: enables visibility backstop and injects
/// a private reference write into a public cell.
export const StressPrivateIntoPublic: u32 = 1 << 21

/// Allocation size is below CellHeaderBytes (8) or not a multiple of 8 bytes (O1).
export error InvalidSize

/// Error union for Halo bump allocation (never panics on exhaustion).
export type AllocError = OutOfMemory | InvalidSize

/// AL1's fast path: bump-allocates size_bytes (multiple of 8, >= 8) in the open nursery block via Cx.alloc_top and
/// Cx.alloc_limit. Returns OutOfMemory when the block lacks room or the cursors are unset or outside the cage, without
/// panicking (AL3, ML3, V2); `Nursery.AllocCell` takes a fresh block then.
export BumpAlloc(agent_cx: mut cx.Cx, size_bytes: u64): AllocError!u32 {
    if size_bytes < cage.CellHeaderBytes || (size_bytes & 7) != 0 {
        fail InvalidSize
    }
    idx := BumpChecked(mut *agent_cx, size_bytes) else {
        fail OutOfMemory
    }
    return idx
}

/// AL1's bump of a size its caller has already checked (a multiple of 8, at least 8), bounded by `usable_size`
/// (the active cage's `ObjUsableSize()`, `[B-1]`): returns the cell's index, or none when the open
/// block lacks room or the cursors are unset or outside the cage (V2: never index 0).
BumpCheckedBounded(agent_cx: mut cx.Cx, size_bytes: u64, usable_size: u64): ?u32 {
    base := agent_cx.cage_base
    top := u64(agent_cx.alloc_top)
    limit := u64(agent_cx.alloc_limit)
    if base == 0 || top == 0 || top > limit || size_bytes > (limit -% top) {
        // The open block is full or none is open: the caller's slow path takes a fresh block (AL3, ML3).
        return none
    }
    off := top -% base
    if (off & 7) != 0 || off < cage.NullRegionSize || off >= usable_size || size_bytes > (usable_size -% off) {
        return none
    }
    agent_cx.alloc_top = Trunc[uint](top +% size_bytes)
    return some(Trunc[u32](off >> 3))
}

BumpChecked(agent_cx: mut cx.Cx, size_bytes: u64): ?u32 {
    return BumpCheckedBounded(mut *agent_cx, size_bytes, cage.UsableCageSize)
}

/// Result of Halo HV4 cell-start and block-state verification checks.
export enum Hv4HaloStatus {
    /// Target cell start or block-state transition obeys HV4 / IM2 / IM4 invariants.
    Ok
    /// Cage index is null, unallocated, or lacks an IM4 cell start bit.
    BadCellStart
    /// Block state transition violates IM2's valid state machine.
    BadBlockStateTransition
    /// Block owner invariant violated for the target IM2 state.
    BadOwner
    /// Block index lies outside the committed BlockTable descriptor table.
    UncommittedBlock
}

/// Hook callback invoked on HV4 failure in unit tests instead of aborting via Assert.
export type Hv4FailHook = fn(u32, Hv4HaloStatus): void

/// Checks HV4 / IM4 invariants for `cage_idx`: nonzero past null region, committed non-free block, and IM4 start bit set.
export CheckHv4CellStart(bt: &trusted.BlockTable, cage_idx: u32): Hv4HaloStatus {
    if cage_idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return Hv4HaloStatus.BadCellStart
    }
    block_idx := cage_idx >> 12
    if block_idx >= bt.CommittedLen() {
        return Hv4HaloStatus.UncommittedBlock
    }
    desc := bt.GetDesc(block_idx)
    if desc.state == trusted.BlockStateFree {
        return Hv4HaloStatus.BadCellStart
    }
    if !bt.HasStartBit(cage_idx) {
        return Hv4HaloStatus.BadCellStart
    }
    return Hv4HaloStatus.Ok
}

/// Enforces HV4 cell-start checking in non-Release builds.
/// If `hook` is provided, invokes `hook(cage_idx, status)` on failure and returns `status`; otherwise asserts `Ok`.
export AssertHv4CellStart(bt: &trusted.BlockTable, cage_idx: u32, hook: ?Hv4FailHook): Hv4HaloStatus {
    if build.Profile == build.ProfileKind.Release {
        return Hv4HaloStatus.Ok
    }
    st := CheckHv4CellStart(bt, cage_idx)
    if st != Hv4HaloStatus.Ok {
        if cb := hook {
            cb(cage_idx, st)
            return st
        }
        // INVARIANT HV4: cage_idx passed to Halo cell access must have a live non-free block and IM4 start bit.
        Assert(st == Hv4HaloStatus.Ok)
    }
    return st
}

/// Validates and applies an IM2 block-state transition on `block_idx`, enforcing HV4 in non-Release builds (IM2, HV4).
/// If `hook` is provided, invokes `hook(block_idx, status)` on violation without panicking.
export AssertHv4BlockTransition(
    bt: mut trusted.BlockTable,
    block_idx: u32,
    new_state: u8,
    new_owner: u32,
    new_flags: u8,
    hook: ?Hv4FailHook,
): Hv4HaloStatus {
    var st := Hv4HaloStatus.Ok
    if block_idx >= bt.CommittedLen() {
        st = Hv4HaloStatus.UncommittedBlock
    } else {
        cur := bt.GetDesc(block_idx)
        if !trusted.IsValidBlockTransition(cur.state, new_state) {
            st = Hv4HaloStatus.BadBlockStateTransition
        } else {
            needs_owner := new_state == trusted.BlockStateNursery || new_state == trusted.BlockStateOldPrivate || new_state == trusted.BlockStateMixed
            if (needs_owner && new_owner == 0) || (!needs_owner && new_owner != 0) || (cur.owner != 0 && needs_owner && cur.owner != new_owner) {
                st = Hv4HaloStatus.BadOwner
            }
        }
    }
    if st != Hv4HaloStatus.Ok {
        if build.Profile != build.ProfileKind.Release {
            if cb := hook {
                cb(block_idx, st)
                return st
            }
            // INVARIANT HV4: block state transitions and owner fields must obey IM2 and IM3 state-machine rules.
            Assert(st == Hv4HaloStatus.Ok)
        }
        return st
    }
    if !bt.TryTransitionState(block_idx, new_state, new_owner, new_flags) {
        return Hv4HaloStatus.BadBlockStateTransition
    }
    return Hv4HaloStatus.Ok
}
