// Why: verifies that old-space cycle phase transitions and marking helpers synchronize without late marks after the final pause.
// What: protocol simulation tests for `halo.CyclePhases` across 10^4 seeds and exhaustive depth-12 search, plus a negative racy-helper test.
// How: models one collector task and two helper tasks stepping through `SimSync` and `sched`.

import halo
import oct_base.sync
import std.atomic

const Helpers: u32 = 2
const PacketsPerHelper: u32 = 2
const MaxRetries: u32 = 4

view struct PhaseRace {
    ph: halo.CyclePhases
    /// The helpers' marking work: one shared fetch-add per packet.
    marks: atomic.Atomic[u64]
    agent_pc: u32
    retries: u32
    /// Bookkeeping, not shared memory: the final pause saw no helper busy and marking is over.
    decided: bool
    started: bool
    helper_pc: [2]u32
    helper_saw_marking: [2]bool
    packets: [2]u32
    violations: u32
    /// The planted fault: helpers read the phase before announcing themselves (Dekker's order broken).
    broken: bool
}

NewPhaseRace(broken: bool): PhaseRace {
    return PhaseRace(
        ph: halo.CyclePhases.New(),
        marks: atomic.Atomic[u64].New(0),
        agent_pc: 0,
        retries: 0,
        decided: false,
        started: false,
        helper_pc: [0, 0],
        helper_saw_marking: [false, false],
        packets: [0, 0],
        violations: 0,
        broken: broken,
    )
}

/// The agent: one phase operation per step.
PhaseRace.AgentStep(mut self, s: mut SimSync): bool {
    pc := self.agent_pc
    if pc == 0 {
        self.ph.Set(mut *s, halo.PhaseMarking)
        self.started = true
        self.agent_pc = 1
    } else if pc == 1 {
        self.ph.Set(mut *s, halo.PhaseFinal)
        self.agent_pc = 2
    } else if pc == 2 {
        if self.ph.Busy(mut *s) == 0 {
            self.decided = true
            self.agent_pc = 4
        } else if self.retries < MaxRetries {
            self.agent_pc = 3
        }
        // After MaxRetries the pause stays here, reloading the count until the helpers leave (OS13 rule 2).
    } else if pc == 3 {
        self.ph.Set(mut *s, halo.PhaseMarking)
        self.retries = self.retries +% 1
        self.agent_pc = 1
    } else if pc == 4 {
        self.ph.Set(mut *s, halo.PhaseSweeping)
        self.agent_pc = 5
    } else {
        self.ph.Set(mut *s, halo.PhaseIdle)
        return true
    }
    return false
}

/// A helper `h`: announce, read the phase, mark one packet if still marking, leave; done after its packets, or once
/// the cycle is past marking.
PhaseRace.HelperStep(mut self, s: mut SimSync, h: int): bool {
    pc := self.helper_pc[h]
    first_announce := if self.broken { pc == 1 } else { pc == 0 }
    first_read := if self.broken { pc == 0 } else { pc == 1 }
    if first_announce {
        self.ph.Enter(mut *s)
        self.helper_pc[h] = pc +% 1
        return false
    }
    if first_read {
        self.helper_saw_marking[h] = self.ph.Phase(mut *s) == halo.PhaseMarking
        self.helper_pc[h] = pc +% 1
        return false
    }
    if pc == 2 {
        if self.helper_saw_marking[h] {
            if self.decided {
                self.violations = self.violations +% 1
            }
            // relaxed; the work's count orders nothing.
            _ = sync.FetchAdd(mut *s, &self.marks, 1, atomic.Relaxed)
            self.packets[h] = self.packets[h] +% 1
        }
        self.helper_pc[h] = 3
        return false
    }
    self.ph.Exit(mut *s)
    self.helper_pc[h] = 0
    past := self.started && !self.helper_saw_marking[h] && self.agent_pc >= 2
    return self.packets[h] >= PacketsPerHelper || past
}

impl Protocol for PhaseRace {
    Tasks(&self): u32 {
        return 1 + Helpers
    }

    Reset(mut self) {
        self.ph = halo.CyclePhases.New()
        self.marks.Store(0, atomic.Relaxed)
        self.agent_pc = 0
        self.retries = 0
        self.decided = false
        self.started = false
        self.helper_pc = [0, 0]
        self.helper_saw_marking = [false, false]
        self.packets = [0, 0]
        self.violations = 0
    }

    Step(mut self, s: mut SimSync, task: u32): bool {
        if task == 0 {
            return self.AgentStep(mut *s)
        }
        return self.HelperStep(mut *s, Cast[int](task -% 1))
    }

    // 1: a helper marked after the final pause decided marking was over; 2: the cycle did not end idle.
    Check(&self): u32 {
        if self.violations != 0 {
            return 1
        }
        if self.ph.Current() != halo.PhaseIdle || !self.decided {
            return 2
        }
        return 0
    }
}

test "L2-05 OS2: the cycle's phases with two marking helpers pass 10^4 seeds and every interleaving to depth 12" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    var race := NewPhaseRace(false)
    swept := try Sweep(mut race, 1, 10_000, mut trace)
    Assert(swept.Passed())
    ex := try Explore(mut race, ExhaustiveDepth, mut trace)
    Assert(ex.outcome.Passed() && ex.runs > 1)
}

test "L2-05 OS2: the simulation finds helpers that read the phase before announcing themselves" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var trace := List[u8].New(&a)
    var race := NewPhaseRace(true)
    found := try Sweep(mut race, 1, 10_000, mut trace)
    Assert(found.verdict == Verdict.Failed && found.code == 1)
    // The failing seed replays to the same outcome (HV3).
    again := try Run(mut race, found.seed, mut trace)
    Assert(again.verdict == Verdict.Failed && again.steps == found.steps)
}
