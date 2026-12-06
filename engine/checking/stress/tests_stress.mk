// Why: every stress mode and hook must own a unique single bit and distinct flag name.
// What: tests for DefaultCheckingHooks, CoarseCheckSentinel, StressBits uniqueness, and StressOf lookups.
// How: scans StressBits to assert non-zero power-of-two bits, unique names, and none for unknown names.

import oct_exec.agents
import oct_heap.barrier
import oct_object.shape

test "checking stress exports non-zero coarse checks slot and sentinel" {
    Assert(Layer() > 0)
    hooks := DefaultCheckingHooks()
    Assert(hooks.checks_slot == CoarseChecksSlot)
    Assert(hooks.checks_slot != 0)
    Assert(CoarseCheckTag(&hooks) == CoarseCheckSentinel)
    Assert(hooks.stress_mask == StressVerifyHeap)
}

test "the cx.stress table gives every mode and hook its own single bit" {
    var seen: u32 = 0
    for row in StressBits {
        // One bit per row, and no bit, or name, twice.
        Assert(row.bit != 0 && (row.bit & (row.bit -% 1)) == 0 && (seen & row.bit) == 0)
        seen = seen | row.bit
        var same_name := 0
        for other in StressBits {
            if other.name == row.name {
                same_name += 1
            }
        }
        Assert(same_name == 1)
    }
    Assert((seen & shape.StressShapes) != 0 && (seen & agents.StressPokeCount) != 0)
}

// All supported stress modes and hooks for heap, parser, and multi-agent stress testing.
const DueNames: [21]str = [
    "gc-every-alloc", "gc-every-n", "evacuate-all", "nursery-every-safepoint", "marking-always", "barrier-slow",
    "tiny-reserve", "narrow-all", "fail-alloc-n", "shapes", "ropes", "scavenge-delay", "no-helpers", "agents-a21",
    "agents-a22", "agents-a24", "agents-a40", "poke-count", "verify-heap", "publish-all", "private-into-public",
]

test "every mode due at L2 has its row, and StressOf gives each name its bit and no bit to an unknown name (VT3)" {
    Assert(StressBits.Len() == DueNames.Len())
    for name in DueNames {
        bit := StressOf(name) else {
            Assert(false)
            return
        }
        var found := false
        for row in StressBits {
            if row.name == name {
                found = row.bit == bit
            }
        }
        Assert(found)
    }
    Assert(StressOf("no-such-mode").IsSome() == false && StressOf("").IsSome() == false)
    // The branches built here read their bits from their own modules.
    slow := StressOf("barrier-slow") else { 0 }
    tiny := StressOf("tiny-reserve") else { 0 }
    Assert(slow == barrier.StressBarrierSlow && tiny == barrier.StressTinyReserve)
}
