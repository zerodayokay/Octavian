// Why: verifies that parallel nursery scavenge claiming copies each live cell exactly once under all interleavings, while catching non-atomic two-step claims.
// What: protocol simulation tests for `halo.Claim` across 10^4 seeded runs and exhaustive depth-12 exploration (with/without `scavenge-delay`), plus a negative `LiteralClaim` witness.
// How: models three scavenger tasks racing on two nursery cells through `SimSync` and `sched`.

import halo
import oct_base.sync
import std.atomic

const Scavengers: int = 3
const ClaimCells: int = 2
/// The cells' shape id before the scavenge.
const ShapeS: u64 = 7
/// `forwarded` in the literal sequence's separate gc word.
const GcForwarded32: u32 = 1 << 6

/// The simulated heap: word 0 of each cell (halo's claim), or its shape-id and gc words apart (the literal NU5).
view struct SimClaimHeap {
    words: [2]atomic.Atomic[u64]
}

impl halo.ClaimHeap for SimClaimHeap {
    Word0(&self, idx: u32): &atomic.Atomic[u64] {
        return &self.words[Cast[int](idx & 1)]
    }
}

/// 02 NU5's literal sequence for one helper and cell, the planted fault: one shared operation per step.
struct LiteralClaim {
    pc: u8
    seen: u32
    to: u32
    index: u32
    won: bool
}

/// Deterministic simulation of three helpers claiming two nursery cells.
export view struct ScavengeRace {
    heap: SimClaimHeap
    claims: [3][2]halo.Claim
    // The literal sequence's words and claims.
    shape32: [2]atomic.Atomic[u32]
    gc32: [2]atomic.Atomic[u32]
    literal: [3][2]LiteralClaim
    at: [3]int
    delay: u32
    use_literal: bool
}

/// Builds the protocol with optional fault injection for negative controls.
export NewScavengeRace(delay: u32, use_literal: bool): ScavengeRace {
    var r := ScavengeRace(
        heap: SimClaimHeap(words: [atomic.Atomic[u64].New(ShapeS), atomic.Atomic[u64].New(ShapeS)]),
        claims: [[halo.NewClaim(0, 0, 0), halo.NewClaim(0, 0, 0)], [halo.NewClaim(0, 0, 0), halo.NewClaim(0, 0, 0)], [halo.NewClaim(0, 0, 0), halo.NewClaim(0, 0, 0)]],
        shape32: [atomic.Atomic[u32].New(7), atomic.Atomic[u32].New(7)],
        gc32: [atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0)],
        literal: [[NoLiteral(), NoLiteral()], [NoLiteral(), NoLiteral()], [NoLiteral(), NoLiteral()]],
        at: [0, 0, 0],
        delay: delay,
        use_literal: use_literal,
    )
    r.Reset()
    return r
}

NoLiteral(): LiteralClaim {
    return LiteralClaim(pc: 0, seen: 0, to: 0, index: 0, won: false)
}

/// Helper `h`'s new index for cell `c`: its own to-space block.
ToIndex(h: int, c: int): u32 {
    return Cast[u32](1000 * (h + 1) + c)
}

/// One step of the literal NU5 claim of cell `c` by helper `h`; true when done.
ScavengeRace.LiteralStep(mut self, s: mut SimSync, h: int, c: int): bool {
    var lc := self.literal[h][c]
    pc := lc.pc
    if pc == 0 {
        // acquire, pairs with the claim CAS, but cannot distinguish a published index from a shape
        lc.seen = sync.Load32(mut *s, &self.shape32[c], atomic.Acquire)
        lc.pc = 1
    } else if pc == 1 {
        // acquire, pairs with the release fetch-or of the forward flag
        g := sync.Load32(mut *s, &self.gc32[c], atomic.Acquire)
        lc.pc = if (g & GcForwarded32) != 0 { 6 } else if lc.seen == 0 { 5 } else { 2 }
    } else if pc == 2 {
        // acq_rel/acquire, pairs with the competing claim on the shape word
        r := sync.CompareExchange32(mut *s, &self.shape32[c], lc.seen, 0, atomic.AcqRel, atomic.Acquire)
        lc.won = r.ok
        lc.pc = if r.ok { 3 } else { 5 }
    } else if pc == 3 {
        // relaxed, the later flag is supposed to publish this index
        sync.Store32(mut *s, &self.shape32[c], lc.to, atomic.Relaxed)
        lc.pc = 4
    } else if pc == 4 {
        // release, pairs with the acquire reads of the separate forward flag
        _ = sync.FetchOr32(mut *s, &self.gc32[c], GcForwarded32, atomic.Release)
        lc.index = lc.to
        lc.pc = 7
    } else if pc == 5 {
        // acquire, pairs with the release fetch-or after copying
        g := sync.Load32(mut *s, &self.gc32[c], atomic.Acquire)
        if (g & GcForwarded32) != 0 {
            lc.pc = 6
        }
    } else if pc == 6 {
        // relaxed, the preceding acquire saw the forward flag
        lc.index = sync.Load32(mut *s, &self.shape32[c], atomic.Relaxed)
        lc.pc = 7
    }
    self.literal[h][c] = lc
    return lc.pc == 7
}

impl Protocol for ScavengeRace {
    Tasks(&self): u32 {
        return Cast[u32](Scavengers)
    }

    Reset(mut self) {
        for c in 0..ClaimCells {
            // relaxed, reset runs before all helpers
            self.heap.words[c].Store(ShapeS, atomic.Relaxed)
            // relaxed, initialize the split shape before the first task
            self.shape32[c].Store(Trunc[u32](ShapeS), atomic.Relaxed)
            // relaxed, reset the separate flag before the first task
            self.gc32[c].Store(0, atomic.Relaxed)
        }
        for h in 0..Scavengers {
            self.at[h] = 0
            for c in 0..ClaimCells {
                self.claims[h][c] = halo.NewClaim(Cast[u32](c), ToIndex(h, c), self.delay)
                self.literal[h][c] = LiteralClaim(pc: 0, seen: 0, to: ToIndex(h, c), index: 0, won: false)
            }
        }
    }

    // Helper `task` claims the cells starting at its own, so the helpers meet on every cell.
    Step(mut self, s: mut SimSync, task: u32): bool {
        h := Cast[int](task)
        c := (h + self.at[h]) % ClaimCells
        done := if self.use_literal { self.LiteralStep(mut *s, h, c) } else { self.claims[h][c].Step(mut *s, &self.heap) }
        if done {
            self.at[h] = self.at[h] + 1
        }
        return self.at[h] == ClaimCells
    }

    // 1: a cell copied more or less than once; 2: a helper ended with another index than the winner's; 3: word 0 does
    // not hold the winner's index with `forwarded`.
    Check(&self): u32 {
        for c in 0..ClaimCells {
            var wins := 0
            var winner_to: u32 = 0
            for h in 0..Scavengers {
                won := if self.use_literal { self.literal[h][c].won } else { self.claims[h][c].won }
                if won {
                    wins += 1
                    winner_to = ToIndex(h, c)
                }
            }
            if wins != 1 {
                return 1
            }
            for h in 0..Scavengers {
                index := if self.use_literal { self.literal[h][c].index } else { self.claims[h][c].index }
                if index != winner_to {
                    return 2
                }
            }
            if !self.use_literal {
                // relaxed, verification runs after all helpers finish
                w := self.heap.words[c].Load(atomic.Relaxed)
                if (w & halo.Word0Forwarded) == 0 || Trunc[u32](w) != winner_to {
                    return 3
                }
            }
        }
        return 0
    }
}
