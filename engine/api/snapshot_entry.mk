// Why: The embedding watchdog must keep control of a restored agent.
// What: Cluster entry from encoded or prepared OCTI data.
// How: Verify the fingerprint and restore into the caller’s block before entering the callback.

import oct_heap.cage
import oct_heap.image
import oct_heap.trusted
import oct_platform.vm

/// Enters the cluster's agent bootstrapped from a verified binary `"OCTI"` snapshot.
/// Verifies magic, version, flags, ABI/feature fingerprint, and BLAKE3 checksum before allocating any realm state.
export Cluster.EnterFromSnapshot[C](
    mut self,
    e: &Engine,
    a: &Arena,
    snap_bytes: []u8,
    seed: ?u64,
    ctx: mut C,
    body: InsideBody[C],
): SnapshotError!trusted.LeakCensus {
    return try self.EnterFromSnapshotWithHooks(e, a, snap_bytes, seed, NoEnterHooks, ctx, body)
}

/// Enters the cluster's agent bootstrapped from a verified binary `"OCTI"` snapshot with pre-installed
/// `EnterHooks` (`event_loop`, `module_hooks`, `promise_rejection`, `buffer_host`).
export Cluster.EnterFromSnapshotWithHooks[C](
    mut self,
    e: &Engine,
    a: &Arena,
    snap_bytes: []u8,
    seed: ?u64,
    hooks: EnterHooks into a,
    ctx: mut C,
    body: InsideBody[C],
): SnapshotError!trusted.LeakCensus {
    var dec_arena := try a.Sub()
    defer dec_arena.Free()
    snap := try self.PrepareSnapshot(&dec_arena, snap_bytes)
    return try self.EnterFromPreparedSnapshotWithHooks(e, a, &snap, seed, hooks, ctx, body)
}

/// Enters the cluster's agent bootstrapped from a pre-verified `PreparedSnapshot` (`IMG5`).
export Cluster.EnterFromPreparedSnapshot[C](
    mut self,
    e: &Engine,
    a: &Arena,
    snap: &image.SnapshotData,
    seed: ?u64,
    ctx: mut C,
    body: InsideBody[C],
): SnapshotError!trusted.LeakCensus {
    return try self.EnterFromPreparedSnapshotWithHooks(e, a, snap, seed, NoEnterHooks, ctx, body)
}

/// Enters the cluster's agent bootstrapped from a pre-verified `PreparedSnapshot` with pre-installed
/// `EnterHooks` (`event_loop`, `module_hooks`, `promise_rejection`, `buffer_host`).
export Cluster.EnterFromPreparedSnapshotWithHooks[C](
    mut self,
    e: &Engine,
    a: &Arena,
    snap: &image.SnapshotData,
    seed: ?u64,
    hooks: EnterHooks into a,
    ctx: mut C,
    body: InsideBody[C],
): SnapshotError!trusted.LeakCensus {
    var blk := try trusted.AgentBlock.NewUnpublished()
    defer {
        _ = blk.Free()
    }
    return try self.EnterSnapshotWithBlock(e, a, snap, seed, hooks, mut blk, ctx, body)
}

Cluster.EnterSnapshotWithBlock[C](
    mut self,
    e: &Engine,
    a: &Arena,
    snap: &image.SnapshotData,
    seed: ?u64,
    hooks: EnterHooks into a,
    blk: mut trusted.AgentBlock,
    ctx: mut C,
    body: InsideBody[C],
): SnapshotError!trusted.LeakCensus {
    app_fp := self.AppSnapshotFingerprint()
    boot_fp := BootSnapshotFingerprintFlags(self.shared_memory, self.experimental_structs, self.proposals)
    var snap_has_host_fns := false
    if snap.abi_fingerprint == app_fp {
        snap_has_host_fns = self.host_fns.Len() > 0
    } else if snap.abi_fingerprint == boot_fp {
        snap_has_host_fns = false
    } else {
        fail image.FingerprintMismatch
    }
    cfg := self.EntryConfig()
    secret := SecretOf(seed)
    if c := &self.cage_val.inner {
        if ts := mut self.trusted_space {
            return try EnterSnapshotWithSpace(c, ts, &*e.reservations, mut self.code_table, &self.verify_cap, &self.gc_requests, &self.host_fns, cfg, e, a, secret, snap, snap_has_host_fns, hooks, blk, ctx, body)
        }
    }
    var local_tbl := vm.ReservationTable.New(a)
    defer local_tbl.Close()
    var local_c := try cage.Cage.Reserve(mut local_tbl, self.c_id, self.c_preset, self.image_region_size)
    defer local_c.Release(mut local_tbl)
    var local_ts := try trusted.TrustedSpace.New(a, mut local_tbl, self.c_id, self.trusted_space_size)
    defer {
        _ = local_ts.Teardown(mut local_tbl)
    }
    return try EnterSnapshotWithSpace(&local_c, mut local_ts, &local_tbl, mut self.code_table, &self.verify_cap, &self.gc_requests, &self.host_fns, cfg, e, a, secret, snap, snap_has_host_fns, hooks, blk, ctx, body)
}
