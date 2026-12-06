// Why: parallel scavenge helpers that reach the same nursery cell must agree on a single winning copy without duplicating objects.
// What: ClaimHeap, Claim, NewClaim, StressScavengeDelay, StressNoHelpers, and Word0Forwarded.
// How: generic over oct_base.sync so production atomics and deterministic scheduler tests interleave the exact same single-operation steps over cell header word 0, claiming with shape id 0 and publishing the forwarding index and forwarded bit in one release store.

import cage
import oct_base.sync
import std.atomic

// Parallel scavenge claim protocol: how concurrent scavenge helpers that reach the same nursery
// cell agree on one copy, written as a state machine generic over `oct_base.sync`, so the engine runs it over Mk's
// atomics and oct_heap.verify's scheduler interleaves the same steps. Every step does at most one shared-memory
// operation, on the cell's header word 0 (the shape id in bits 0..31, the gc byte in bits 40..47).
//
// 1. A helper loads word 0 (acquire). With `forwarded` set, the shape-id field is the new index: done. A shape
//    id of 0 means "being copied" (0 is neither a shape nor a valid cell index): it spins. Otherwise it claims the cell by
//    a compare-and-swap of word 0 from what it read to the same word with shape id 0 (acq_rel; acquire on failure).
// 2. The winner copies the cell with the shape id it read, then stores word 0 with the new index and `forwarded` in
//    one release store, so no helper can see the new index without `forwarded`.
// 3. A loser, or a helper that read 0, spins on word 0 (acquire) until `forwarded` is set, then takes the index.
//
// OCT: step 2 publishes the forwarding index and `forwarded` in one release store of word 0 rather than two
// separate operations (index store followed by fetch-or of `forwarded`), closing the race window where a helper
// reads the new index as a shape id with `forwarded` clear and copies the cell a second time.
// OCT: only simulation exercises this state machine directly until `oct_heap.trusted` exposes atomic word-0
// accessors on nursery cells.

/// HV2's `scavenge-delay`: parallel scavenges wait between the claim and the index store (bit 15 of
/// oct_checking.stress's table; a claim's `delay`).
export const StressScavengeDelay: u32 = 1 << 15

/// HV2's `no-helpers`: Halo never asks for helper tasks, so every cycle ends through the agent's assists and OS13's
/// retries (bit 16).
export const StressNoHelpers: u32 = 1 << 16

/// The gc byte's position in word 0 (byte offset 5).
const GcShift: u64 = 40

/// `forwarded` in word 0.
export const Word0Forwarded: u64 = u64(cage.GcForwarded) << GcShift

/// Word 0's shape-id field.
const ShapeMask: u64 = 0xFFFF_FFFF

/// The cells a claim races on: word 0 of each, one atomic each.
export interface ClaimHeap {
    /// Word 0 of cell `idx`.
    Word0(&self, idx: u32): &atomic.Atomic[u64]
}

/// Where a claim is (one step each).
const ClaimRead: u8 = 0
const ClaimCas: u8 = 1
const ClaimCopy: u8 = 2
const ClaimPublish: u8 = 3
const ClaimSpin: u8 = 4
const ClaimDone: u8 = 5

/// One helper's claim of one cell (NU5): its steps, what it read, and how it ended.
export struct Claim {
    idx: u32
    pc: u8
    seen: u64
    /// The new index this helper would give the cell, in its own to-space block.
    to: u32
    /// Steps the winner waits between the claim and the index store (`scavenge-delay`, HV2), standing for the copy.
    delay: u32
    /// The cell's new index once done.
    export index: u32
    /// True when this helper copied the cell.
    export won: bool
}

/// A claim of cell `idx` whose copy would go to `to`, the winner waiting `delay` steps before publishing.
export NewClaim(idx: u32, to: u32, delay: u32): Claim {
    return Claim(idx: idx, pc: ClaimRead, seen: 0, to: to, delay: delay, index: 0, won: false)
}

/// True once the claim has its index.
export Claim.Done(&self): bool {
    return self.pc == ClaimDone
}

/// One step of the claim, at most one shared operation; true when it is done.
export Claim.Step[S: sync.Sync, H: ClaimHeap](mut self, s: mut S, h: &H): bool {
    pc := self.pc
    if pc == ClaimRead || pc == ClaimSpin {
        // acquire; pairs with the winner's release store in ClaimPublish: a helper that sees `forwarded` sees the index.
        w := sync.Load(mut *s, h.Word0(self.idx), atomic.Acquire)
        if (w & Word0Forwarded) != 0 {
            self.index = Trunc[u32](w & ShapeMask)
            self.pc = ClaimDone
        } else if pc == ClaimRead && (w & ShapeMask) != 0 {
            self.seen = w
            self.pc = ClaimCas
        } else {
            // Shape id 0: another helper is copying the cell.
            self.pc = ClaimSpin
        }
        return self.pc == ClaimDone
    }
    if pc == ClaimCas {
        // acq_rel on success, so the winner's later copy reads the cell after the claim; acquire on failure, as the
        // spin's loads. Pairs with the other helpers' compare-and-swaps on the same word.
        r := sync.CompareExchange(mut *s, h.Word0(self.idx), self.seen, self.seen & (0xFFFF_FFFF_FFFF_FFFF ^ ShapeMask), atomic.AcqRel, atomic.Acquire)
        if r.ok {
            self.won = true
            self.pc = if self.delay == 0 { ClaimPublish } else { ClaimCopy }
        } else {
            self.pc = ClaimSpin
        }
        return false
    }
    if pc == ClaimCopy {
        // The winner's private copy (no shared operation), stretched by `scavenge-delay`.
        self.delay = self.delay -% 1
        if self.delay == 0 {
            self.pc = ClaimPublish
        }
        return false
    }
    if pc == ClaimPublish {
        // release; pairs with every helper's acquire load of word 0 above.
        sync.Store(mut *s, h.Word0(self.idx), (self.seen & (0xFFFF_FFFF_FFFF_FFFF ^ ShapeMask)) | Word0Forwarded | u64(self.to), atomic.Release)
        self.index = self.to
        self.pc = ClaimDone
        return true
    }
    return true
}
