// Why: allocations invoked from Mk runtime and builtin code cannot collect mid-call because live Value words exist on Mk stacks, so they must defer collection to the frame loop.
// What: Nursery.Attach, Nursery.Attached, CollectionDue, Nursery.OverflowCapBlocks, Nursery.Request, and Nursery.RunDue.
// How: when attached, slow-path requests open fresh blocks up to the overflow cap, raise Cx.collect_due when reaching nursery capacity, and fall back to old space past the overflow cap; Nursery.RunDue executes the collection at the frame-loop safepoint.

import cage
import cx
import oct_platform.vm
import trusted
import tuning

// Deferred collection request path for Mk callers: an allocation reached from Mk code (the runtime, natives,
// `oct_object`, Ray's `Rt` functions) only requests a collection, and the frame loop runs it at its
// `RunIn`'s loop (oct_exec.runtime's drive.mk), where no value word is live outside the VM stack and `cx.pending`.
// The slow path here never collects: under the capacity it takes a fresh block; at the capacity it still takes one
// and sets the collection-due flag; past the overflow cap (`tuning.NurseryOverflowFactor` times the capacity) it
// tells a caller that can place the cell in old space to do so. The fast path, a bump and a compare in the caller,
// is untouched: `gc-every-alloc` and `gc-every-n` reach this slow path through H3's `alloc_limit` clamp.

/// Attaches the nursery to its agent's frame loop: from now on its slow path requests collections, holds to
/// the overflow cap, and clamps the cursor under the allocation stress modes. An unattached nursery
/// bumps strings through the open block and takes fresh blocks, spills spillable cells to old space, and
/// never requests or moves cells (used by standalone test heaps and initial realm setup). Under
/// `nursery-every-safepoint` the flag starts set, and the safepoint keeps it set.
export Nursery.Attach(mut self, c: &cage.Cage, agent_cx: mut cx.Cx) {
    self.attached = true
    agent_cx.collect_due = DueAfterCollection(agent_cx.stress)
    self.RestoreCursorLimit(c, mut *agent_cx)
    self.SyncSampleCursor(c, mut *agent_cx)
    ClampForStress(mut *agent_cx)
}

/// Changes stress modes on a live agent without waiting for its open
/// allocation block to fill. Preserve requests already raised for a
/// collection, including those raised by normal nursery pressure.
export Nursery.SetStress(mut self, c: &cage.Cage, agent_cx: mut cx.Cx, stress: u32) {
    changed := (agent_cx.stress ^ stress) & StressAllocBits
    agent_cx.stress = stress
    if changed != 0 {
        self.since_forced = 0
    }
    if !self.attached {
        return
    }
    if changed != 0 {
        self.RestoreCursorLimit(c, mut *agent_cx)
        ClampForStress(mut *agent_cx)
    }
    if (stress & StressNurseryEverySafepoint) != 0 {
        agent_cx.collect_due = 1
    }
}

/// True once `Attach` ran.
export Nursery.Attached(&self): bool {
    return self.attached
}

/// Collection-due flag (`Cx.collect_due`): the frame loop's safepoint tests the word itself, one
/// load and one branch, and generated code's polls may test the same word.
export CollectionDue(agent_cx: &cx.Cx): bool {
    return agent_cx.collect_due != 0
}

/// The due word a collection leaves: set again under `nursery-every-safepoint`, so every safepoint collects.
DueAfterCollection(stress: u32): u64 {
    return if (stress & StressNurseryEverySafepoint) != 0 { 1 } else { 0 }
}

/// The blocks an allocation reached from Mk code may hold before small and medium cells go to old space.
export Nursery.OverflowCapBlocks(&self): u32 {
    return self.capacity *% tuning.NurseryOverflowFactor
}

/// Slow path for an allocation reached from Mk code after its caller's bump failed: the cell's
/// index, bumped in the open block or in a fresh one; or none, past the overflow cap when `may_spill` (a caller that
/// can allocate the cell in old space and initializes it through the old-space barriers), so the caller allocates it
/// there. Never collects. Passing false lets the caller keep taking fresh blocks past the cap. Strings pass false
/// only before attachment, to preserve the standalone heap's allocation behaviour. Exhaustion is OutOfMemory
/// (ML3). `size_bytes` is a checked small or medium size.
// At 80% of the agent's memory limit this path requests an old-space cycle.
// frame loop reads), at 100% it serves the cell from ML2's headroom and requests the full collection, and only past
// the headroom does it fail, which its callers throw as the RangeError (ML3).
export Nursery.Request(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    agent_cx: mut cx.Cx,
    size_bytes: u64,
    may_spill: bool,
): AllocError!?u32 {
    // A flagged agent is never collected again, so it ends at this allocation.
    if Flagged(&*agent_cx) {
        fail OutOfMemory
    }
    bumped := self.FastPathBumped(c, &*agent_cx)
    self.sampling.has_cursor = false
    // The limit may be held at the cursor (`Clamp`): the open block may still have room.
    self.RestoreCursorLimit(c, mut *agent_cx)
    if !self.attached {
        // Unattached nursery: a spillable cell goes to old space without a request; others take a fresh block.
        // The limit stays open for string bumps. Spillable object allocations test attachment before bumping.
        if may_spill {
            self.FinishSlowPathSample(c, mut *agent_cx, bumped, size_bytes, 0, 0)
            self.Clamp(mut *agent_cx)
            return none
        }
    } else {
        stress := agent_cx.stress & StressAllocBits
        if stress != 0 && self.StressDue(stress) {
            agent_cx.collect_due = 1
        }
    }
    if idx := BumpCheckedBounded(mut *agent_cx, size_bytes, c.ObjUsableSize()) {
        self.FinishSlowPathSample(c, mut *agent_cx, bumped, size_bytes, 0, idx)
        self.Clamp(mut *agent_cx)
        return some(idx)
    }
    if self.attached {
        held := Trunc[u32](self.blocks.Len())
        // NU1 and AL3: a nursery that holds its capacity asks for a collection, and still grows to the overflow cap.
        if held >= self.capacity {
            agent_cx.collect_due = 1
            if may_spill && held >= self.OverflowCapBlocks() {
                self.FinishSlowPathSample(c, mut *agent_cx, bumped, size_bytes, 0, 0)
                self.Clamp(mut *agent_cx)
                return none
            }
        }
    }
    self.TakeBlock(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx) else err {
        self.RecoverSampleCursor(c, mut *agent_cx, bumped)
        self.Clamp(mut *agent_cx)
        fail err
    }
    idx := BumpedBounded(mut *agent_cx, size_bytes, c.ObjUsableSize()) else err {
        self.RecoverSampleCursor(c, mut *agent_cx, bumped)
        self.Clamp(mut *agent_cx)
        fail err
    }
    self.FinishSlowPathSample(c, mut *agent_cx, bumped, size_bytes, 0, idx)
    self.Clamp(mut *agent_cx)
    return some(idx)
}

/// After a request: an attached nursery holds the limit at the cursor under the allocation stress modes, so the next
/// allocation takes this slow path again; an unattached one never does, since nothing would collect.
Nursery.Clamp(&self, agent_cx: mut cx.Cx) {
    if self.attached {
        ClampForStress(mut *agent_cx)
    }
}

/// AL2 and AL3: closes the open block with its tail filler and opens a fresh one. With no block open the cursors are
/// overwritten unread (`Cx`'s fields are exported, so a forged pair never bounds a filler: L1-tail P1).
Nursery.TakeBlock(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    agent_cx: mut cx.Cx,
): AllocError!void {
    try self.Refill(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, none)
}

/// The bump in a block just opened, which fits since a small or medium cell is at most a block.
BumpedBounded(agent_cx: mut cx.Cx, size_bytes: u64, usable_size: u64): AllocError!u32 {
    idx := BumpCheckedBounded(mut *agent_cx, size_bytes, usable_size) else {
        fail OutOfMemory
    }
    return idx
}

/// The frame loop's safepoint collection: when the collection-due flag is set, clears it and runs a nursery
/// collection with the agent's parts and roots. Its stats, or none when nothing was due or the collection could not run
/// here (CT6.3, or while marking), in which case the flag stays set for the next safepoint; a flagged agent's flag is
/// cleared instead, since none runs again. Under
/// `nursery-every-safepoint` the flag is set again, so every safepoint collects and the frame loop's check stays one
/// load and one branch.
export Nursery.RunDue[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S]): ?CollectStats {
    if p.agent_cx.collect_due == 0 {
        return none
    }
    stats := self.Collect(a, mut *p, mut *r) else {
        if Flagged(&*p.agent_cx) {
            // No collection runs again: the safepoint stops asking, and the agent ends at its next
            // allocation.
            p.agent_cx.collect_due = 0
        }
        return none
    }
    return some(stats)
}
