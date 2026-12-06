// Why: an exiting agent must close cross-thread access, reject unsettled calls, unlink waiter/parking entries, release held mutexes, and free its heap in strict teardown order.
// What: IncomingCallRecord, RejectPendingIncomingCalls, AgentLoop.TeardownWith, and AgentLoop.TeardownWithCalls.
// How: executes the 12-step teardown sequence: transitions to Terminating, leaves collector/code epochs, drains inbox/waiters/mutexes, rejects pending calls, drops queues, frees heap, emits trace end, and marks the slot Reaped.

import std.atomic

/// Tracked unsettled incoming `agent.call` waiting on async Promise settlement.
export struct IncomingCallRecord {
    export caller: AgentId
    export call_id: u64
    export active: bool
}

/// Rejects every active incoming `agent.call` with `AgentTerminatedError`.
/// Sends `Reply` records through `caller`'s slot `users` count without blocking; callers already dead are ignored.
export RejectPendingIncomingCalls(
    reg: &AgentRegistry,
    inboxes: &AgentInboxBank,
    self_id: AgentId,
    incoming: mut List[IncomingCallRecord],
) {
    for entry in incoming.Items() {
        if entry.active && entry.caller.signifier != 0 {
            if rep := InboxRecord.TryCallTerminatedReply(inboxes.heap, self_id, entry.call_id) {
                _ = inboxes.PushRecord(reg, entry.caller, rep, false)
            }
        }
    }
    incoming.Clear()
}

/// Executes teardown steps over existing agent structures.
export AgentLoop.TeardownWith(mut self, wt: ?&WaiterTable, sink: ?&AgentTraceSink): ExitRecord {
    return self.TeardownWithCalls(wt, sink, none, none, none)
}

/// Runs teardown steps 1-12 including queued and unsettled `agent.call` rejections and queue/heap cleanup.
export AgentLoop.TeardownWithCalls(
    mut self,
    wt: ?&WaiterTable,
    sink: ?&AgentTraceSink,
    bank: ?&AgentInboxBank,
    reg: ?&AgentRegistry,
    incoming: ?mut List[IncomingCallRecord],
): ExitRecord {
    // Step 1: transition live state to Terminating.
    _ = self.slot.TransitionToTerminating()
    self.rec.state = AgentState.Terminating

    // Step 1b: leave public collector / code epoch (never run script or JIT code from here on).
    if f := self.leave_epoch_fn {
        f(self.leave_epoch_ctx)
    }

    // Step 2: agent scope cancellation runs in the enclosing host scope (step 12 joins children).

    // Step 3 & step 6 (queued calls): close inbox (`users` closed bit), drain & reply to queued `Call` records.
    self.slot.CloseUsers()
    self.inbox.ClearReadySig()
    var waiters := self.inbox.DrainRoomWaiters()
    if b := bank {
        if r := reg {
            w_items := waiters.Items()
            for wi in 0..w_items.Len() {
                sig_rec := InboxRecord.RoomSignal(self.inbox.heap, self.rec.id)
                _ = b.PushRecord(r, w_items[wi], sig_rec, false)
            }
        }
    }
    alloc := self.inbox.heap.Alloc()
    waiters.Free(alloc)
    for {
        match self.inbox.queue.Pop() {
            .Item(val: env) {
                _ = SatSubU64(&self.inbox.pending_count, 1)
                InboxEnvelope(rec, loop_fn: _, loop_arg: _) := env
                if rec.kind == InboxRecordKind.Call && rec.sender.signifier != 0 {
                    if b := bank {
                        if r := reg {
                            if rep := InboxRecord.TryCallTerminatedReply(self.inbox.heap, self.rec.id, rec.call_id) {
                                _ = b.PushRecord(r, rec.sender, rep, false)
                            }
                        }
                    }
                }
                if rec.accounted_bytes > 0 {
                    _ = SatSubU64(&self.inbox.in_queued_bytes, rec.accounted_bytes)
                }
                if b := bank {
                    b.UnpinRecordPublicRefs(&rec)
                }
                rec.Free(alloc)
            }
            .InProgress {
                atomic.Pause()
            }
            .Empty {
                break
            }
        }
    }

    // Step 4: remove every entry this agent has in the cluster WaiterTable & ParkingTable.
    if table := wt {
        _ = table.RemoveAgentEntriesNoClear(self.rec.id.signifier, &self.bucket_list)
    }
    if ptable := self.parking_table {
        _ = ptable.RemoveAgentEntries(self.rec.id.signifier, mut self.bucket_list)
    }
    self.bucket_list.Clear()

    // Step 5: release every held Atomics.Mutex to the next waiter and set `held_locks = true`.
    if self.held_mutexes.Len() > 0 {
        if ptable := self.parking_table {
            if c := self.mutex_cage {
                if r := self.mutex_reg {
                    if ReleaseHeldMutexesOnTeardown(ptable, c, r, self.rec.id.slot, self.mutex_policy, self.Now(), self.held_mutexes.Items()) {
                        self.rec.held_locks = true
                    }
                }
            }
        }
        self.held_mutexes.Clear()
    }

    // Steps 6-7: answer remaining incoming `agent.call` promises with `AgentTerminatedError`,
    // and drop pending tasks, microtasks, timers, and outgoing calls/waitAsync.
    if inc := incoming {
        if b := bank {
            if r := reg {
                RejectPendingIncomingCalls(r, b, self.rec.id, inc)
            }
        }
    }
    for {
        _ = self.tasks.PopFront() else { break }
    }
    for {
        _ = self.microtasks.PopFront() else { break }
    }
    for {
        _ = self.timers.Pop() else { break }
    }

    // Step 8: host handle invalidation (handled by host handle tables).

    // Step 9: release private heap & run heap verification hook.
    if hf := self.release_heap_fn {
        hf(self.release_heap_ctx)
    }

    // Step 10: no-op placeholder (code epoch / collector membership left in step 1b).

    // Step 11: publish exit record, emit `agent` trace end event, and mark slot `Dead`.
    self.rec.End()
    EmitAgentTraceEvent(sink, self.rec.id, AgentTraceEnd, ExitReasonCode(self.rec.exit_reason))
    _ = self.slot.MarkDead()

    // Step 12: task exits enclosing scope; mark slot `Reaped` for watchdog two-scan reclamation.
    _ = self.slot.MarkReaped()
    ex := ExitRecord(
        reason: self.rec.exit_reason,
        held_locks: self.rec.held_locks,
        tasks_run: self.tasks_run,
        microtasks_run: self.microtasks_run,
        timers_fired: self.timers_fired,
    )
    if (self.ag.Cx().stress & StressAgentsA24) != 0 {
        self.rec.Poison()
    }
    return ex
}
