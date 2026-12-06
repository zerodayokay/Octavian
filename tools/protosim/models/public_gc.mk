// Why: Simulates the public-collector phase handshake (`PC1`-`PC5`) and cross-collector weak clearing (`WK7`) protocols.
// What: `Pc14Race`, `NewPc14Race`, `Wk7Race`, and `NewWk7Race`.
// How: Models coordinator, agent, and marking-helper steps over `halo.PublicProtocol` and `oct_base.sync` to verify Dekker ordering and ephemeron fixed-point convergence.

import oct_base.sync
import oct_heap.halo
import oct_heap.verify
import std.atomic

// ---------------------------------------------------------------------------
// 1. PC1-PC5 protocol simulation (`"PC1 to PC4"`)
// ---------------------------------------------------------------------------

/// Scheduler-driven PC1-PC5 public-collector handshake model.
export view struct Pc14Race {
    proto: halo.PublicProtocol
    coord_pc: u32
    coord_rnd: u32
    agent_pc: u32
    agent_joined_active: bool
    agent_copied_flag: bool
    agent_reported: bool
    agent_acked: bool
    helper_pc: u32
    helper_saw_marking: bool
    helper_traced: bool
    violations: u32
    broken: bool
}

/// Construct a fresh PC1-PC5 handshake simulation instance.
export NewPc14Race(broken: bool): Pc14Race {
    var p := halo.PublicProtocol.New()
    return Pc14Race(
        proto: p,
        coord_pc: 0,
        coord_rnd: 0,
        agent_pc: 0,
        agent_joined_active: false,
        agent_copied_flag: false,
        agent_reported: false,
        agent_acked: false,
        helper_pc: 0,
        helper_saw_marking: false,
        helper_traced: false,
        violations: 0,
        broken: broken,
    )
}

Pc14Race.CoordStep(mut self, s: mut verify.SimSync): bool {
    pc := self.coord_pc
    if pc == 0 {
        self.proto.StoreCycle(mut *s, 1)
        self.coord_pc = 1
        return false
    }
    if pc == 1 {
        self.proto.StorePhase(mut *s, halo.PubPhaseMarking)
        self.coord_pc = 2
        return false
    }
    if pc == 2 {
        self.proto.StoreFlagWordSeqCst(mut *s, (1 << 1) | 1)
        self.coord_pc = 3
        return false
    }
    if pc == 3 {
        if self.proto.SlotLoadActiveSeqCst(mut *s, 1) == 0 {
            self.coord_pc = 5
        } else {
            self.coord_pc = 4
        }
        return false
    }
    if pc == 4 {
        if self.proto.SlotLoadReported(mut *s, 1) < 1 {
            // Re-check active in case agent left concurrently via PC5.
            self.coord_pc = 3
            return false
        }
        self.coord_pc = 5
        return false
    }
    if pc == 5 {
        self.coord_rnd = self.proto.BumpDrainRound(mut *s)
        self.coord_pc = 6
        return false
    }
    if pc == 6 {
        self.proto.StorePhase(mut *s, halo.PubPhaseDrainRound)
        self.coord_pc = 7
        return false
    }
    if pc == 7 {
        // Dekker partner with HelperAnnounce + Phase: wait for any helper that read PubPhaseMarking to exit.
        if self.proto.BusyHelpers(mut *s) != 0 {
            return false
        }
        self.coord_pc = 8
        return false
    }
    if pc == 8 {
        if self.proto.SlotLoadActiveSeqCst(mut *s, 1) == 0 {
            self.coord_pc = 10
        } else {
            self.coord_pc = 9
        }
        return false
    }
    if pc == 9 {
        want := (u32(1) << 16) | self.coord_rnd
        if self.proto.SlotLoadAck(mut *s, 1) < want {
            self.coord_pc = 8
            return false
        }
        self.coord_pc = 10
        return false
    }
    if pc == 10 {
        self.proto.StoreFlagWordRelease(mut *s, 1 << 1)
        self.coord_pc = 11
        return false
    }
    if pc == 11 {
        self.proto.StorePhase(mut *s, halo.PubPhaseSweeping)
        self.coord_pc = 12
        return false
    }
    self.proto.StorePhase(mut *s, halo.PubPhaseIdle)
    return true
}

Pc14Race.AgentStep(mut self, s: mut verify.SimSync): bool {
    pc := self.agent_pc
    if pc == 0 {
        // Dekker partner with StartCycle: store active=1 (SeqCst) before loading flag_word (SeqCst).
        self.proto.SlotStoreActiveSeqCst(mut *s, 1, 1)
        self.agent_pc = 1
        return false
    }
    if pc == 1 {
        fw := self.proto.FlagWord(mut *s)
        if (fw & 1) != 0 {
            self.agent_copied_flag = true
            self.agent_joined_active = true
            self.agent_pc = 2
        } else if (fw >> 1) != 0 {
            // Cycle 1 already started and finished clearing bit 0; agent can leave cleanly.
            self.agent_pc = 6
        } else {
            self.agent_pc = 10
        }
        return false
    }
    if pc == 10 {
        ph := self.proto.Phase(mut *s)
        if ph == halo.PubPhaseDrainRound {
            self.agent_pc = 4
            return false
        }
        if ph == halo.PubPhaseSweeping {
            self.agent_pc = 6
            return false
        }
        if ph == halo.PubPhaseIdle {
            // Either coordinator has not entered PubPhaseMarking yet (stay at pc=10 -> check fw in pc=1) or cycle finished:
            self.agent_pc = 12
            return false
        }
        self.agent_pc = 11
        return false
    }
    if pc == 12 {
        if self.proto.Cycle(mut *s) != 0 {
            self.agent_pc = 1
        }
        return false
    }
    if pc == 11 {
        fw := self.proto.FlagWord(mut *s)
        if (fw & 1) != 0 {
            self.agent_copied_flag = true
            self.agent_joined_active = true
            self.agent_pc = 2
        } else {
            self.agent_pc = 6
        }
        return false
    }
    if pc == 2 {
        self.proto.SlotStoreReported(mut *s, 1, 1)
        self.agent_reported = true
        self.agent_pc = 3
        return false
    }
    if pc == 3 {
        ph := self.proto.Phase(mut *s)
        if ph == halo.PubPhaseDrainRound {
            self.agent_pc = 4
        } else if ph == halo.PubPhaseSweeping || ph == halo.PubPhaseIdle {
            self.agent_pc = 6
        }
        return false
    }
    if pc == 4 {
        self.proto.SlotStoreAck(mut *s, 1, (u32(1) << 16) | 1)
        self.agent_acked = true
        self.agent_pc = 5
        return false
    }
    if pc == 5 {
        ph := self.proto.Phase(mut *s)
        if ph == halo.PubPhaseSweeping || ph == halo.PubPhaseIdle {
            self.agent_pc = 6
        }
        return false
    }
    // PC5 Leave
    self.proto.SlotStoreActiveRelease(mut *s, 1, 0)
    return true
}

Pc14Race.HelperStep(mut self, s: mut verify.SimSync): bool {
    pc := self.helper_pc
    first_announce := if self.broken { pc == 1 } else { pc == 0 }
    first_read := if self.broken { pc == 0 } else { pc == 1 }
    if first_announce {
        self.proto.HelperAnnounce(mut *s)
        self.helper_pc = pc +% 1
        return false
    }
    if first_read {
        p := self.proto.Phase(mut *s)
        self.helper_saw_marking = p == halo.PubPhaseMarking
        self.helper_pc = pc +% 1
        return false
    }
    if pc == 2 {
        if self.helper_saw_marking {
            p := self.proto.Phase(mut *s)
            if p == halo.PubPhaseSweeping || p == halo.PubPhaseIdle {
                // Helper was still inside marking after coordinator entered sweep/idle!
                self.violations = self.violations +% 1
            }
            self.helper_traced = true
        }
        self.helper_pc = 3
        return false
    }
    self.proto.HelperExit(mut *s)
    return true
}

impl verify.Protocol for Pc14Race {
    Tasks(&self): u32 {
        return 3
    }

    Reset(mut self) {
        self.proto = halo.PublicProtocol.New()
        self.coord_pc = 0
        self.coord_rnd = 0
        self.agent_pc = 0
        self.agent_joined_active = false
        self.agent_copied_flag = false
        self.agent_reported = false
        self.agent_acked = false
        self.helper_pc = 0
        self.helper_saw_marking = false
        self.helper_traced = false
        self.violations = 0
    }

    Step(mut self, s: mut verify.SimSync, task: u32): bool {
        if task == 0 {
            return self.CoordStep(mut *s)
        }
        if task == 1 {
            return self.AgentStep(mut *s)
        }
        return self.HelperStep(mut *s)
    }

    Check(&self): u32 {
        var s := sync.EngineSync.New()
        if self.violations != 0 {
            return 1
        }
        if self.proto.Phase(mut s) != halo.PubPhaseIdle {
            return 2
        }
        if (self.proto.FlagWord(mut s) & 1) != 0 {
            return 3
        }
        if self.proto.BusyHelpers(mut s) != 0 {
            return 4
        }
        if self.agent_joined_active && !self.agent_copied_flag {
            return 5
        }
        return 0
    }
}

// ---------------------------------------------------------------------------
// 2. WK7 cross-collector ephemeron protocol simulation (`"WK7 public weak"`)
// ---------------------------------------------------------------------------

/// Scheduler-driven WK7 cross-collector weak-clearing handshake model.
export view struct Wk7Race {
    proto: halo.PublicProtocol
    k2_pub_marked: atomic.Atomic[u32]
    coord_pc: u32
    coord_wrnd: u32
    coord_mseq: u32
    a1_pc: u32
    a1_last_wrnd: u32
    a1_cur_wrnd: u32
    a1_v_marked: bool
    a1_saw_k2_alive: bool
    a2_pc: u32
    a2_last_wrnd: u32
    a2_cur_wrnd: u32
    a2_v2_marked: bool
    a2_dead_cleared: bool
    broken: bool
}

/// Construct a fresh WK7 cross-collector weak-clearing simulation instance.
export NewWk7Race(broken: bool): Wk7Race {
    var p := halo.PublicProtocol.New()
    return Wk7Race(
        proto: p,
        k2_pub_marked: atomic.Atomic[u32].New(0),
        coord_pc: 0,
        coord_wrnd: 0,
        coord_mseq: 0,
        a1_pc: 0,
        a1_last_wrnd: 0,
        a1_cur_wrnd: 0,
        a1_v_marked: false,
        a1_saw_k2_alive: false,
        a2_pc: 0,
        a2_last_wrnd: 0,
        a2_cur_wrnd: 0,
        a2_v2_marked: false,
        a2_dead_cleared: false,
        broken: broken,
    )
}

Wk7Race.CoordStep(mut self, s: mut verify.SimSync): bool {
    pc := self.coord_pc
    if pc == 0 {
        self.proto.StoreCycle(mut *s, 1)
        self.coord_pc = 1
        return false
    }
    if pc == 1 {
        self.proto.SlotStoreActiveSeqCst(mut *s, 0, 1)
        self.coord_pc = 2
        return false
    }
    if pc == 2 {
        self.proto.SlotStoreActiveSeqCst(mut *s, 1, 1)
        self.coord_pc = 3
        return false
    }
    if pc == 3 {
        self.proto.StoreFlagWordSeqCst(mut *s, (1 << 1) | 1)
        self.coord_pc = 4
        return false
    }
    if pc == 4 {
        self.coord_mseq = self.proto.PubMarkSeq(mut *s)
        self.coord_pc = 5
        return false
    }
    if pc == 5 {
        self.coord_wrnd = self.proto.BumpWeakWakeRound(mut *s)
        self.coord_pc = 6
        return false
    }
    if pc == 6 {
        self.proto.StorePhase(mut *s, halo.PubPhaseWeakWait)
        self.coord_pc = 7
        return false
    }
    if pc == 7 {
        want := (u32(1) << 16) | self.coord_wrnd
        if self.proto.SlotLoadWeakWake(mut *s, 0) < want {
            return false
        }
        self.coord_pc = 8
        return false
    }
    if pc == 8 {
        want := (u32(1) << 16) | self.coord_wrnd
        if self.proto.SlotLoadWeakWake(mut *s, 1) < want {
            return false
        }
        self.coord_pc = 9
        return false
    }
    if pc == 9 {
        m := self.proto.PubMarkSeq(mut *s)
        if !self.broken && m != self.coord_mseq {
            // Fixed-point check: another wake round needed before weak clearing!
            self.coord_pc = 4
            return false
        }
        self.coord_pc = 10
        return false
    }
    if pc == 10 {
        self.proto.StorePhase(mut *s, halo.PubPhaseWeakClear)
        self.coord_pc = 11
        return false
    }
    if pc == 11 {
        if self.proto.SlotLoadWeakCycle(mut *s, 0) < 1 {
            return false
        }
        self.coord_pc = 12
        return false
    }
    if pc == 12 {
        if self.proto.SlotLoadWeakCycle(mut *s, 1) < 1 {
            return false
        }
        self.coord_pc = 13
        return false
    }
    if pc == 13 {
        self.proto.StoreFlagWordRelease(mut *s, 1 << 1)
        self.coord_pc = 14
        return false
    }
    self.proto.StorePhase(mut *s, halo.PubPhaseIdle)
    return true
}

Wk7Race.Agent1Step(mut self, s: mut verify.SimSync): bool {
    pc := self.a1_pc
    if pc == 0 {
        ph := self.proto.Phase(mut *s)
        if ph == halo.PubPhaseWeakClear {
            self.a1_pc = 5
            return false
        }
        if ph == halo.PubPhaseWeakWait {
            self.a1_pc = 1
        }
        return false
    }
    if pc == 1 {
        wrnd := self.proto.WeakWakeRound(mut *s)
        if wrnd > self.a1_last_wrnd {
            self.a1_cur_wrnd = wrnd
            if !self.a1_v_marked {
                self.a1_pc = 2
            } else {
                self.a1_pc = 4
            }
        } else {
            self.a1_pc = 0
        }
        return false
    }
    if pc == 2 {
        // Live public key wakes private value v1_priv, which marks transitive k2_pub!
        self.a1_v_marked = true
        // release; pairs with the acquire in Agent1Step and Agent2Step
        sync.Store32(mut *s, &self.k2_pub_marked, 1, atomic.Release)
        self.a1_pc = 3
        return false
    }
    if pc == 3 {
        self.proto.NotePubMark(mut *s)
        self.a1_pc = 4
        return false
    }
    if pc == 4 {
        // Ack the observed wake round.
        self.proto.SlotStoreWeakWake(mut *s, 0, (u32(1) << 16) | (self.a1_cur_wrnd & 0xFFFF))
        self.a1_last_wrnd = self.a1_cur_wrnd
        self.a1_pc = 0
        return false
    }
    if pc == 5 {
        // acquire; pairs with the release in Agent1Step
        self.a1_saw_k2_alive = sync.Load32(mut *s, &self.k2_pub_marked, atomic.Acquire) == 1
        self.a1_pc = 6
        return false
    }
    self.proto.SlotStoreWeakCycle(mut *s, 0, 1)
    return true
}

Wk7Race.Agent2Step(mut self, s: mut verify.SimSync): bool {
    pc := self.a2_pc
    if pc == 0 {
        ph := self.proto.Phase(mut *s)
        if ph == halo.PubPhaseWeakClear {
            self.a2_pc = 4
            return false
        }
        if ph == halo.PubPhaseWeakWait {
            self.a2_pc = 1
        }
        return false
    }
    if pc == 1 {
        wrnd := self.proto.WeakWakeRound(mut *s)
        if wrnd > self.a2_last_wrnd {
            self.a2_cur_wrnd = wrnd
            self.a2_pc = 2
        } else {
            self.a2_pc = 0
        }
        return false
    }
    if pc == 2 {
        // Ephemeron WeakMap2(k2_pub -> v2_priv): wakes v2_priv only once k2_pub is marked live.
        // acquire; pairs with the release in Agent1Step
        if sync.Load32(mut *s, &self.k2_pub_marked, atomic.Acquire) != 0 {
            self.a2_v2_marked = true
        }
        self.a2_pc = 3
        return false
    }
    if pc == 3 {
        // Ack the observed wake round (leaving room for a second round if Agent1 marked k2_pub after us).
        self.proto.SlotStoreWeakWake(mut *s, 1, (u32(1) << 16) | (self.a2_cur_wrnd & 0xFFFF))
        self.a2_last_wrnd = self.a2_cur_wrnd
        self.a2_pc = 0
        return false
    }
    // Unreachable dead WeakRef cleared in PubPhaseWeakClear.
    self.a2_dead_cleared = true
    self.proto.SlotStoreWeakCycle(mut *s, 1, 1)
    return true
}

impl verify.Protocol for Wk7Race {
    Tasks(&self): u32 {
        return 3
    }

    Reset(mut self) {
        self.proto = halo.PublicProtocol.New()
        // relaxed; Reset runs single-threaded between simulation seeds
        self.k2_pub_marked.Store(0, atomic.Relaxed)
        self.coord_pc = 0
        self.coord_wrnd = 0
        self.coord_mseq = 0
        self.a1_pc = 0
        self.a1_last_wrnd = 0
        self.a1_cur_wrnd = 0
        self.a1_v_marked = false
        self.a1_saw_k2_alive = false
        self.a2_pc = 0
        self.a2_last_wrnd = 0
        self.a2_cur_wrnd = 0
        self.a2_v2_marked = false
        self.a2_dead_cleared = false
    }

    Step(mut self, s: mut verify.SimSync, task: u32): bool {
        if task == 0 {
            return self.CoordStep(mut *s)
        }
        if task == 1 {
            return self.Agent1Step(mut *s)
        }
        return self.Agent2Step(mut *s)
    }

    Check(&self): u32 {
        var s := sync.EngineSync.New()
        if !self.a1_v_marked || !self.a1_saw_k2_alive {
            return 1
        }
        if !self.a2_dead_cleared {
            return 2
        }
        if !self.a2_v2_marked {
            return 3
        }
        if self.proto.Phase(mut s) != halo.PubPhaseIdle {
            return 4
        }
        return 0
    }
}
