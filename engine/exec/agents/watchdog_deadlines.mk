// Why: the watchdog must arm, inspect, and clear agent soft and hard deadlines without acquiring any lock an agent could hold.
// What: InboxSender.ArmDeadlines, InboxSender.FireDeadlines, EarlierNs, TakeDeadlineDue, and helper TakeDue.
// How: stores monotonic nanosecond deadlines (0 for none) in slot atomics read and CAS-cleared under the slot's cross-thread users guard.

import std.atomic

// An agent's deadlines as the watchdog sees them: the hard and soft deadline words of its registry slot,
// monotonic nanoseconds with 0 for none, read and cleared by atomics under the slot's users guard so the watchdog
// takes no lock an agent may hold.

/// Arms the agent's hard and soft deadlines (monotonic ns, 0 for none) under the users guard; false when the slot
/// is closed or reused. A host arming a deadline earlier than the watchdog's next wake then signals it
/// (`WatchdogScope.Signal`).
export InboxSender.ArmDeadlines(&self, hard_ns: u64, soft_ns: u64): bool {
    count := self.slot.TryAcquireUser(self.id.signifier) else {
        return false
    }
    defer count.Release()
    self.slot.SetDeadlines(hard_ns, soft_ns)
    return true
}

/// The watchdog's step 1 for this agent at `now_ns` (16.2, 16.3): each deadline that has passed is cleared, so it
/// fires once (A43: one `SOFT` per armed soft deadline), and its bit raised by CT11.7's route, `SOFT` for the soft
/// deadline and `TERM` for the hard one, with the park's wake (16.1). Returns the earliest deadline still armed:
/// none when no deadline is left, or the slot is closed or reused (its agent ended).
export InboxSender.FireDeadlines(&self, now_ns: u64): ?u64 {
    count := self.slot.TryAcquireUser(self.id.signifier) else {
        return none
    }
    defer count.Release()
    soft := TakeDue(&self.slot.soft_deadline, now_ns)
    hard := TakeDue(&self.slot.deadline, now_ns)
    var bits: u32 = 0
    if soft.fired {
        bits |= InterruptSoftBit
    }
    if hard.fired {
        bits |= InterruptTermBit
    }
    if hard.fired {
        // Before the poke, so the take of its TERM sees it and the agent ends with reason Deadline (16.3).
        self.NoteHardDeadline()
    }
    if bits != 0 {
        // The users guard held above keeps the slot live, so the poke's own guard is taken.
        _ = self.PokeInterrupt(bits)
    }
    return EarlierNs(soft.left, hard.left)
}

/// The earlier of two optional deadlines.
export EarlierNs(a: ?u64, b: ?u64): ?u64 {
    x := a else {
        return b
    }
    y := b else {
        return a
    }
    return some(if x < y { x } else { y })
}

/// Atomically clears deadline word `w` if `<= now_ns`, returning `(fired, remaining_deadline)`.
export TakeDeadlineDue(w: &atomic.Atomic[u64], now_ns: u64): (fired: bool, left: ?u64) {
    return TakeDue(w, now_ns)
}

// Takes deadline word `w` when it has passed at `now_ns`: `fired` when this call cleared it, else `left` is the
// deadline still armed, if any.
TakeDue(w: &atomic.Atomic[u64], now_ns: u64): (fired: bool, left: ?u64) {
    // acquire; pairs with SetDeadlines' release stores
    at := w.Load(atomic.Acquire)
    if at == 0 {
        return (fired: false, left: none)
    }
    if at > now_ns {
        return (fired: false, left: some(at))
    }
    // acq_rel; pairs with SetDeadlines' release stores: a host's re-arm between the load and here keeps its new
    // deadline, which the next turn reads.
    cas := w.CompareExchange(at, 0, atomic.AcqRel, atomic.Acquire)
    if cas.ok {
        return (fired: true, left: none)
    }
    return (fired: false, left: if cas.value == 0 { none } else { some(cas.value) })
}
