// Why: callers holding a mutable Cx apart from an Agent view still need a verified, non-Send capability to poll interrupts, set stack limits, or lend Agent views.
// What: AgentPoke (Pairs, Pending, Has, RaiseForTest), StartStackLimit, and LendAgent.
// How: AgentPoke holds private references to Poke and PokeCounts and validates by address comparison against Cx (which sits immediately after Poke) before mutating or lending views.

import cx
import oct_base.sync
import std.atomic
import std.raw

// The agent's poke token. An environment's string heap holds the
// agent's Cx `mut` for the environment's life, so a holder of the Cx apart from the agent's views carries this token
// for the poke record instead: minted only from the views (`Agent.AgentPoke`), not Send (the `Poke` is not Share),
// and with no public way to the record's words beyond the polls' reads. Wherever a token meets a `mut Cx` (a Heap's
// mint, the limits' start, a lent `Agent`) `Pairs` checks the two by address, so one agent's token never polls,
// limits or lends another agent's Cx, nor a Cx outside any block (cx.mk's zero one).

/// The agent's poke record and its poke counts, as its own task holds them beside its Cx. Private fields; made only
/// by `Agent.AgentPoke`, so the record is always a live block's.
export plain view struct AgentPoke {
    p: &Poke
    sh: &PokeCounts
}

/// True when `c` is the Cx of this token's block: the one address compare that pairs a Cx with a poke record (CT1: the
/// record is the 16 bytes before its Cx). The record is a live block's, so the Cx right after it is that block's; any
/// other Cx is refused. The Poke is never derived from the Cx: a Cx can live outside every block.
export AgentPoke.Pairs(&self, c: &cx.Cx): bool {
    return raw.Addr(raw.Of(c)) == raw.Addr(raw.Of(self.p)) +% Trunc[uint](BlockCxOffset)
}

/// True after this agent has taken TERM, even if an inner JS poll already
/// cleared the pending word. A shared caller cannot borrow the mutable tail.
export AgentPoke.TermTaken(&self, c: &cx.Cx): bool {
    // relaxed; only this task writes the latch and it never crosses tasks.
    return self.p.term_taken.Load(atomic.Relaxed) != 0 && self.Pairs(c)
}

/// True when an interrupt bit is pending (the polls' fast path, CT11.2, RY4).
export AgentPoke.Pending(&self): bool {
    return self.p.Has(PokeAllBits)
}

/// True when one of `bits` is pending: a poll that acts on some bits only (the builtins' `TERM` poll, 13 1.4 BI3).
export AgentPoke.Has(&self, bits: u32): bool {
    return self.p.Has(bits)
}

/// Test support, as `oct_object.string`'s fuzz.mk is: raises `bits` on the token's own agent by CT11.7's poke protocol
/// and counts them under `poke-count` as a poker's raise is counted, so the handled count never exceeds the
/// raised one. A test drives a poll with it; the engine never calls it (a poker goes through `AgentGate.Poke`, the
/// agent writes back through `Agent.Defer`). Returns the bits raised.
export AgentPoke.RaiseForTest[S: sync.Sync](&self, s: mut S, bits: u32): u32 {
    raised := PokeWords(mut *s, self.p, bits)
    self.sh.Raise(raised)
    return raised
}

/// `Agent.SetStackLimit` (CT1.7) for a holder of the agent's Cx and its token apart (`oct_exec.runtime.
/// StartAgentLimits`): false, with nothing written, when `c` is not the token's block's Cx.
export StartStackLimit(c: mut cx.Cx, ap: AgentPoke, limit: u64): bool {
    if !ap.Pairs(&*c) {
        return false
    }
    StartLimitWords(mut *c, ap.p, limit)
    return true
}

/// The agent's views lent from its Cx and its token, for the hooks block's `?fn(uint, Agent)` entries
/// (`InterruptHooks.handle`, `ExecHooks.run_ray`) where the caller holds the Cx apart from the views (an
/// environment's Heap, Ray's polls). None when `c` is not the token's block's Cx.
export LendAgent(c: mut cx.Cx, ap: AgentPoke): ?Agent from c, ap {
    if !ap.Pairs(&*c) {
        return none
    }
    tail := raw.Addr(raw.Of(ap.p)) +% Trunc[uint](BlockTailOffset)
    unsafe "invariant: c is the Cx of the live block whose record is ap.p (Pairs above), so tail is that block's initialised AgentTail, disjoint from the Cx, the record and the counts; the only other mut path to the tail is the block's views, whose fields are private and which are unique (never copied); AgentBlock.Split is the only place a mut Cx at a block's address is made from raw, so every other mut Cx of a block is a checked reborrow under a mut borrow of the whole views (a reborrow keeps its old target borrowed when c is reassigned), and the views' tail is unreachable while c, and the Agent returned from c, live; established by: InitBlock, Split and Pairs (neg cases agentblk_tail_beside_cx, agentblk_tail_before_cx, agentblk_lend_*, agentblk_copy_views, agentblk_destructure_views)" {
        return some(Agent(c: c, p: ap.p, t: mut *raw.FromAddr[AgentTail](tail), sh: ap.sh, nosend: raw.Null[u8]()))
    }
}
