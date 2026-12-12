// Deterministic replay event-log & delivery-barrier helpers.
// Zero overhead when both `Inside.replay_hooks` and `Inside.cluster_replay_hooks` are `none`.

import oct_exec.agents
import oct_exec.runtime
import oct_heap.word
import std.atomic

/// Returns true iff either per-agent or cluster-wide replay hooks are installed on this `Inside` handle.
Inside.HasReplayHooks(&self): bool {
    return self.replay_hooks.IsSome() || self.cluster_replay_hooks.IsSome()
}

/// Evaluates installed replay `before_deliver` barrier(s); returns `Abort` or `Defer` if either hook blocks delivery.
Inside.ReplayBeforeDeliver(&self, ev: runtime.ReplayEvent): runtime.ReplayDecision {
    if rh := self.replay_hooks {
        dec := rh.BeforeDeliver(ev)
        if dec != runtime.ReplayDecision.Proceed {
            return dec
        }
    }
    if ch := self.cluster_replay_hooks {
        return ch.BeforeDeliver(ev)
    }
    return runtime.ReplayDecision.Proceed
}

/// Emits `ev` to installed replay `on_event` record callback(s).
Inside.ReplayOnEvent(&self, ev: runtime.ReplayEvent) {
    if rh := self.replay_hooks {
        rh.OnEvent(ev)
    }
    if ch := self.cluster_replay_hooks {
        ch.OnEvent(ev)
    }
}

/// Directly settles a promise via its pinned `resolve`/`reject` function word without replay hooks.
Inside.SettlePromiseDirect(mut self, fn_val: word.Value, arg_val: word.Value): EvalError!void {
    if !word.IsObject(fn_val) {
        return
    }
    t := runtime.ReserveTopWith(mut self.env, &[fn_val, arg_val]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    var args: [1]word.Value = [t.Load(&*self.env.vs, 1)]
    res := runtime.CallFunction(mut self.env, t.Load(&*self.env.vs, 0), word.Undefined, &args)
    if res == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if res == word.Term {
        fail runtime.ScriptTerminated
    }
}

/// Settles a host `PromiseHandle` with optional deterministic replay record/barrier gating.
/// Zero overhead when replay hooks are disabled.
Inside.SettlePromiseWithReplay(
    mut self,
    fn_pin: u64,
    val: word.Value,
    logical_id: u64,
    is_reject: bool,
): EvalError!void {
    if self.HeapLost() {
        fail runtime.ScriptTerminated
    }
    if !self.HasReplayHooks() {
        fn_val := runtime.GetPinnedJobRootGen(&self.env, fn_pin)
        try self.SettlePromiseDirect(fn_val, val)
        return
    }
    payload_hash := runtime.HashReplayValue(&self.env, val, is_reject)
    agent_id := self.env.s.agent_cx.agent_id
    var ev := runtime.ReplayEvent(
        seq: 0,
        agent_id: agent_id,
        kind: runtime.ReplayEventKind.PromiseSettle,
        logical_id: logical_id,
        payload_hash: payload_hash,
    )
    dec := self.ReplayBeforeDeliver(ev)
    if dec == runtime.ReplayDecision.Abort {
        return
    }
    if dec == runtime.ReplayDecision.Defer {
        fn_val := runtime.GetPinnedJobRootGen(&self.env, fn_pin)
        if !word.IsObject(fn_val) {
            return
        }
        t := runtime.ReserveTopWith(mut self.env, &[fn_val, val]) else { fail OutOfMemory }
        defer runtime.Release(mut self.env, t)
        defer_fn_pin := PinPromiseTempSlot(mut self.env, &t, 0) else { fail OutOfMemory }
        defer_val_pin := PinPromiseTempSlot(mut self.env, &t, 1) else {
            _ = runtime.UnpinJobRootGen(mut self.env, defer_fn_pin)
            fail OutOfMemory
        }
        entry := runtime.DeferredPromiseSettle(
            fn_pin: defer_fn_pin,
            val_pin: defer_val_pin,
            logical_id: logical_id,
            payload_hash: payload_hash,
            is_reject: is_reject,
        )
        self.env.jobs.PushDeferredPromise(entry) else {
            _ = runtime.UnpinJobRootGen(mut self.env, defer_fn_pin)
            _ = runtime.UnpinJobRootGen(mut self.env, defer_val_pin)
            fail OutOfMemory
        }
        return
    }
    fn_val := runtime.GetPinnedJobRootGen(&self.env, fn_pin)
    try self.SettlePromiseDirect(fn_val, val)
    ev.seq = self.env.jobs.NextReplaySeq()
    self.ReplayOnEvent(ev)
    _ = try self.FlushDeferredReplay()
}

Inside.DeliverDeferredPromise(
    mut self,
    removed: runtime.DeferredPromiseSettle,
    dec: runtime.ReplayDecision,
): EvalError!bool {
    defer {
        _ = runtime.UnpinJobRootGen(mut self.env, removed.fn_pin)
        _ = runtime.UnpinJobRootGen(mut self.env, removed.val_pin)
    }
    if dec == runtime.ReplayDecision.Abort {
        return false
    }
    fn_val := runtime.GetPinnedJobRootGen(&self.env, removed.fn_pin)
    arg_val := runtime.GetPinnedJobRootGen(&self.env, removed.val_pin)
    try self.SettlePromiseDirect(fn_val, arg_val)
    return true
}

/// Aborts and unpins all currently deferred `PromiseHandle` settlements without delivering them.
export Inside.AbortDeferredReplay(mut self): int {
    var dropped := 0
    for self.env.jobs.DeferredPromiseCount() > 0 {
        removed := self.env.jobs.RemoveDeferredPromise(0)
        _ = runtime.UnpinJobRootGen(mut self.env, removed.fn_pin)
        _ = runtime.UnpinJobRootGen(mut self.env, removed.val_pin)
        dropped += 1
    }
    return dropped
}

/// Attempts to deliver any deferred `PromiseHandle` settlements whose `before_deliver` barrier now permits
/// delivery, iterating to a fixed point in FIFO order. Returns the number of settlements delivered.
export Inside.FlushDeferredReplay(mut self): EvalError!int {
    if self.HeapLost() {
        _ = self.AbortDeferredReplay()
        return 0
    }
    if !self.HasReplayHooks() || self.env.jobs.DeferredPromiseCount() == 0 {
        return 0
    }
    var delivered := 0
    agent_id := self.env.s.agent_cx.agent_id
    for {
        if self.HeapLost() {
            _ = self.AbortDeferredReplay()
            break
        }
        var progressed := false
        var i := 0
        for i < self.env.jobs.DeferredPromiseCount() {
            if self.HeapLost() {
                _ = self.AbortDeferredReplay()
                return delivered
            }
            entry := self.env.jobs.DeferredPromiseAt(i)
            var ev := runtime.ReplayEvent(
                seq: 0,
                agent_id: agent_id,
                kind: runtime.ReplayEventKind.PromiseSettle,
                logical_id: entry.logical_id,
                payload_hash: entry.payload_hash,
            )
            dec := self.ReplayBeforeDeliver(ev)
            if dec == runtime.ReplayDecision.Defer {
                i += 1
                continue
            }
            removed := self.env.jobs.RemoveDeferredPromise(i)
            if try self.DeliverDeferredPromise(removed, dec) {
                ev.seq = self.env.jobs.NextReplaySeq()
                self.ReplayOnEvent(ev)
                delivered += 1
            }
            progressed = true
        }
        if !progressed {
            break
        }
    }
    return delivered
}

/// Computes the deterministic replay logical ID for an `InboxRecord` (`call_id`, else `host_ctx`, else `sender.signifier`).
InboxRecordLogicalId(rec: &agents.InboxRecord): u64 {
    if rec.call_id != 0 {
        return rec.call_id
    }
    if rec.host_ctx != 0 {
        return rec.host_ctx
    }
    return rec.sender.signifier
}

/// Computes the deterministic replay payload hash for an `InboxRecord`.
InboxRecordPayloadHash(rec: &agents.InboxRecord): u64 {
    return runtime.HashReplayU64(runtime.HashReplayBytes(rec.bytes.Items()), u64(rec.kind))
}

SpawnAgentSession.HasReplayHooks(&self): bool {
    return self.replay_hooks.IsSome() || self.sup.replay_hooks.IsSome()
}

SpawnAgentSession.NextSessionReplaySeq(&self, w: mut Inside): u64 {
    if self.sup.replay_hooks.IsSome() {
        // acq_rel; pairs with the acq_rel FetchAdd in NextSessionReplaySeq across spawned agents
        return self.sup.replay_seq.FetchAdd(1, atomic.AcqRel) +% 1
    }
    return w.env.jobs.NextReplaySeq()
}

SpawnAgentSession.ReplayBeforeDeliverExtra(&self, extra: ?runtime.ReplayHooks, ev: runtime.ReplayEvent): runtime.ReplayDecision {
    if eh := extra {
        dec := eh.BeforeDeliver(ev)
        if dec != runtime.ReplayDecision.Proceed {
            return dec
        }
    }
    if rh := self.replay_hooks {
        dec := rh.BeforeDeliver(ev)
        if dec != runtime.ReplayDecision.Proceed {
            return dec
        }
    }
    if ch := self.sup.replay_hooks {
        return ch.BeforeDeliver(ev)
    }
    return runtime.ReplayDecision.Proceed
}

SpawnAgentSession.ReplayOnEventExtra(&self, extra: ?runtime.ReplayHooks, ev: runtime.ReplayEvent) {
    if eh := extra {
        eh.OnEvent(ev)
    }
    if rh := self.replay_hooks {
        rh.OnEvent(ev)
    }
    if ch := self.sup.replay_hooks {
        ch.OnEvent(ev)
    }
}

SpawnAgentSession.DeliverInboxRecordNow(
    mut self,
    w: mut Inside,
    ib: &agents.AgentInboxBank,
    rec: agents.InboxRecord,
) {
    b := rec.accounted_bytes
    if rec.kind == agents.InboxRecordKind.RoomAvailable {
        self.room_signals = self.room_signals +% 1
    }
    self.received_count = self.received_count +% 1
    if hf := rec.host_fn {
        hf(rec.host_ctx)
    }
    if oh := self.on_record {
        oh(mut *self, mut *w, &rec, self.on_record_ctx)
    } else {
        HandleOctAgentsSessionRecord(mut *self, mut *w, &rec)
    }
    ib.UnpinRecordPublicRefs(&rec)
    rec.Release(self.sup.heap)
    ib.CompleteConsumed(self.id.slot, b)
}

SpawnAgentSession.DropInboxRecordAborted(
    &self,
    ib: &agents.AgentInboxBank,
    rec: agents.InboxRecord,
) {
    b := rec.accounted_bytes
    ib.UnpinRecordPublicRefs(&rec)
    rec.Release(self.sup.heap)
    ib.CompleteConsumed(self.id.slot, b)
}

/// Re-checks deferred `InboxRecord`s in FIFO order until no further deferred record returns `Proceed`.
/// Never delivers into a terminated or OOM'd (`HeapLost`) agent (`[B-5]`).
SpawnAgentSession.FlushDeferredInbox(mut self, w: mut Inside, ib: &agents.AgentInboxBank, extra: ?runtime.ReplayHooks): int {
    if self.terminated || AgentTermObserved(mut *w) || w.HeapLost() {
        self.terminated = true
        return 0
    }
    agent_id := self.id.slot +% 1
    var delivered := 0
    for self.deferred_inbox.Len() > 0 {
        if self.terminated || AgentTermObserved(mut *w) || w.HeapLost() {
            self.terminated = true
            break
        }
        var progressed := false
        count := self.deferred_inbox.Len()
        for _ in 0..count {
            if self.terminated || AgentTermObserved(mut *w) || w.HeapLost() {
                self.terminated = true
                return delivered
            }
            rec := self.deferred_inbox.Pop() else { break }
            var ev := runtime.ReplayEvent(
                seq: 0,
                agent_id: agent_id,
                kind: runtime.ReplayEventKind.InboxDeliver,
                logical_id: InboxRecordLogicalId(&rec),
                payload_hash: InboxRecordPayloadHash(&rec),
            )
            dec := self.ReplayBeforeDeliverExtra(extra, ev)
            if dec == runtime.ReplayDecision.Defer {
                self.deferred_inbox.Push(rec) else {
                    self.DropInboxRecordAborted(ib, rec)
                }
                continue
            }
            if dec == runtime.ReplayDecision.Abort {
                self.DropInboxRecordAborted(ib, rec)
                progressed = true
                continue
            }
            if self.terminated || AgentTermObserved(mut *w) || w.HeapLost() {
                self.terminated = true
                self.DropInboxRecordAborted(ib, rec)
                return delivered
            }
            self.DeliverInboxRecordNow(mut *w, ib, rec)
            ev.seq = self.NextSessionReplaySeq(mut *w)
            self.ReplayOnEventExtra(extra, ev)
            delivered += 1
            progressed = true
        }
        if !progressed {
            break
        }
    }
    return delivered
}

/// Drains inbox records with a caller-borrowed `ReplayHooks` without escaping the borrow into `self`.
export SpawnAgentSession.DrainInboxWith(mut self, w: mut Inside, replay: ?runtime.ReplayHooks): int {
    ib := self.sup.inboxes else { return 0 }
    return self.DrainInboxWithReplayExtra(mut *w, ib, replay)
}

/// Replay-aware `DrainInbox` implementation invoked only when `HasReplayHooks()` is true.
SpawnAgentSession.DrainInboxWithReplay(mut self, w: mut Inside, ib: &agents.AgentInboxBank): int {
    return self.DrainInboxWithReplayExtra(mut *w, ib, none)
}

SpawnAgentSession.DrainInboxWithReplayExtra(
    mut self,
    w: mut Inside,
    ib: &agents.AgentInboxBank,
    extra: ?runtime.ReplayHooks,
): int {
    if self.terminated || AgentTermObserved(mut *w) || w.HeapLost() {
        self.terminated = true
        return 0
    }
    agent_id := self.id.slot +% 1
    var drained := self.FlushDeferredInbox(mut *w, ib, extra)
    for {
        if self.terminated || AgentTermObserved(mut *w) || w.HeapLost() {
            self.terminated = true
            break
        }
        match ib.PopToReceiver(self.sup.reg, self.id) {
            .Item(env) {
                agents.InboxEnvelope(rec, loop_fn, loop_arg) := env
                _ = loop_fn
                _ = loop_arg
                var ev := runtime.ReplayEvent(
                    seq: 0,
                    agent_id: agent_id,
                    kind: runtime.ReplayEventKind.InboxDeliver,
                    logical_id: InboxRecordLogicalId(&rec),
                    payload_hash: InboxRecordPayloadHash(&rec),
                )
                dec := self.ReplayBeforeDeliverExtra(extra, ev)
                if dec == runtime.ReplayDecision.Defer {
                    self.deferred_inbox.Push(rec) else {
                        self.DropInboxRecordAborted(ib, rec)
                    }
                    continue
                }
                if dec == runtime.ReplayDecision.Abort {
                    self.DropInboxRecordAborted(ib, rec)
                    continue
                }
                if self.terminated || AgentTermObserved(mut *w) || w.HeapLost() {
                    self.terminated = true
                    self.DropInboxRecordAborted(ib, rec)
                    break
                }
                self.DeliverInboxRecordNow(mut *w, ib, rec)
                ev.seq = self.NextSessionReplaySeq(mut *w)
                self.ReplayOnEventExtra(extra, ev)
                drained += 1
                drained += self.FlushDeferredInbox(mut *w, ib, extra)
            }
            .InProgress {
                atomic.Pause()
            }
            .Empty {
                break
            }
        }
    }
    if !self.terminated && !AgentTermObserved(mut *w) && !w.HeapLost() {
        drained += self.FlushDeferredInbox(mut *w, ib, extra)
    }
    return drained
}
