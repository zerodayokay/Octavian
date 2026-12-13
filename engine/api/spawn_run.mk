// Why: A spawned agent's host services must finish before its slot can be reused.
// What: RunSpawnedAgent and the blocking-service and bridge close helpers.
// How: Run child tasks in the agent scope, then publish the exit record and mark the slot reaped.

import oct_exec.agents
import oct_exec.runtime
import oct_heap.trusted

HasClusterBlockingHostFn(sup: &ClusterSupervisorShared): bool {
    n := sup.host_fns.Len()
    var i: u32 = 0
    for i < n {
        if hb := sup.host_fns.Get(i) {
            if w := hb.blocking_work {
                _ = w
                return true
            }
        }
        i = i +% 1
    }
    return false
}

SignalBridgePipeClose(sup: &ClusterSupervisorShared, req: &SupervisorSpawnReq) {
    if req.eval_mode == SpawnModeEvalFull || req.eval_mode == SpawnModeBridge {
        if bp := sup.reg_host.BridgePipeAt(sup.c_id, req.bridge_slot) {
            bp.SignalClose()
        }
    }
}

// Runs one spawned agent inside `agents_scope` (child of `Engine.RootScope()`),
// matching `Cluster.Enter` initialization and running `04-agents.md 17` teardown (`A4`, `A41`, `A46`).
RunSpawnedAgent(io: Io, sup: &ClusterSupervisorShared, claim: trusted.SpawnClaim, req: SupervisorSpawnReq, ts_base: u64) {
    id := sup.reg.IdOf(&claim)
    slot := sup.reg.Slot(id.slot) else {
        _ = claim.Abandon()
        // Signal BridgePipe strictly BEFORE PublishFull so the caller waking from Agent.Wait never races on the slot.
        SignalBridgePipeClose(sup, &req)
        sup.exits.PublishFull(
            id.signifier,
            agents.ExitRecord(reason: agents.ExitReason.Memory, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0),
            true,
            0,
            0,
            0,
            0,
        )
        return
    }
    var svc_pipe := runtime.SvcPipe.NewWithWaker(sup.heap, slot.ParkWaker()) else {
        _ = claim.Abandon()
        _ = slot.TransitionToTerminating()
        slot.CloseUsers()
        if ib := sup.inboxes {
            ib.DrainOnTeardown(id.slot)
        }
        SignalBridgePipeClose(sup, &req)
        _ = slot.MarkDead()
        sup.exits.PublishFull(
            id.signifier,
            agents.ExitRecord(reason: agents.ExitReason.Memory, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0),
            true,
            0,
            0,
            0,
            0,
        )
        _ = slot.MarkReaped()
        sup.reg_host.NotifyReaped()
        return
    }
    defer svc_pipe.Close()
    var blk_pipe := agents.BlockingPipe.New(sup.heap) else {
        _ = claim.Abandon()
        _ = slot.TransitionToTerminating()
        slot.CloseUsers()
        if ib := sup.inboxes {
            ib.DrainOnTeardown(id.slot)
        }
        SignalBridgePipeClose(sup, &req)
        _ = slot.MarkDead()
        sup.exits.PublishFull(
            id.signifier,
            agents.ExitRecord(reason: agents.ExitReason.Memory, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0),
            true,
            0,
            0,
            0,
            0,
        )
        _ = slot.MarkReaped()
        sup.reg_host.NotifyReaped()
        return
    }
    defer blk_pipe.Close()
    scope agent_scope := io.ScopeWith(Limits(tasks: 64, stack: StackSize.Default)) {
        if HasClusterBlockingHostFn(sup) {
            agent_scope.go RunBlockingDispatcher(io, slot, &svc_pipe, &blk_pipe)
        }
        out := RunSpawnedAgentInner(io, sup, id, slot, claim, req, ts_base, &svc_pipe, &agent_scope, &blk_pipe)
        // Signal BridgePipe strictly BEFORE PublishFull so once Agent.Wait returns and caller releases/reuses the
        // bridge slot, this worker never touches the BridgePipe again.
        SignalBridgePipeClose(sup, &req)
        // 04 17 step 11: after `blk.Free()` finished draining users & clearing `gate.block`, emit trace end, mark Dead, publish exit.
        if out.emit_end {
            agents.EmitAgentTraceEvent(some(sup.trace_sink), id, agents.AgentTraceEnd, agents.ExitReasonCode(out.ex.reason))
        }
        _ = slot.MarkDead()
        sup.exits.PublishFull(
            id.signifier,
            out.ex,
            out.hv1_ok,
            out.result_word,
            out.boundaries_len,
            out.carriers_seen,
            out.yields_done,
        )
    }
    // 04 17 step 12: `agent_scope` exited after waiting cleanly for any active `runtime.Blocking` child; mark Reaped.
    blk_pipe.RequestClose()
    _ = slot.MarkReaped()
    sup.reg_host.NotifyReaped()
}
