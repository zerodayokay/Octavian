// Why: A host task can borrow `&Engine`, but cannot send a mutable `Cluster`
// or its arena across tasks; each concurrent job needs its own isolated realm.
// What: `Engine.EnterIsolated`, which opens, enters, and closes one task-local
// cluster per call while sharing the engine's registry, watchdog, and JIT policy.
// How: Creates a stack-local reservation table and temporary `Engine` view,
// delegates cluster creation and cleanup to `NewCluster` and `Cluster.Close`,
// and runs the callback via `Cluster.EnterWithHooksAndTimeout`.

import oct_heap.trusted
import oct_platform.vm

/// Run one callback in a new cluster. Each concurrent caller supplies its
/// own arena and hook state. The cluster closes before the call returns.
/// The process watchdog, cluster registry and JIT policy stay shared.
export Engine.EnterIsolated[C](
    &self,
    a: &Arena,
    opts: ClusterOptions,
    seed: ?u64,
    hooks: EnterHooks into a,
    timeout_ms: u32,
    ctx: mut C,
    body: InsideBody[C],
): EngineError|EnterError!trusted.LeakCensus {
    var reservations := vm.ReservationTable.New(a)
    defer reservations.Close()
    // Only the local reservation table needs an exclusive loan. Reuse
    // NewCluster's policy checks and its cleanup on every error path.
    var local := Engine(
        e_io: self.e_io,
        e_wd_io: self.e_wd_io,
        e_heap: self.e_heap,
        e_options: self.e_options,
        reservations: mut reservations,
        e_root_scope: self.e_root_scope,
        reg_host: self.reg_host,
        next_cluster_id: self.next_cluster_id,
        watchdog_state: self.watchdog_state,
        capi_watch: self.capi_watch,
        code_regions: self.code_regions,
        marking: self.marking,
        features: self.features,
        feature_reads: self.feature_reads,
    )
    defer local.Close()
    var cluster := try local.NewCluster(a, opts)
    defer cluster.Close(mut local)
    return try cluster.EnterWithHooksAndTimeout(&local, a, seed, hooks, timeout_ms, ctx, body)
}
