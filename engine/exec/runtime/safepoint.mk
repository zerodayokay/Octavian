import oct_base.sync
import oct_heap.barrier
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.realm
import oct_object.shape
import oct_platform.vm
import stdrt = std.runtime

// The frame loop's one safepoint ( (2); 02 AL3, NU2, RT1): an allocation reached from Mk code only requests a
// nursery collection (oct_heap.halo's request.mk), and the top of `RunIn`'s loop (drive.mk) runs it. There no value
// word is live outside the VM stack, `cx.pending`, and `Env.root_scope` .
// Ray's loop back-edge polls (C4) and generated code's polls reach it by returning to the frame loop. Evacuation
// slices, marking assists, public-large sweep under coordinator-held `PubPhaseSweeping`, and pause-based adaptive
// nursery sizing (`L2-23`) all run at this same safepoint.

/// The agent's root holders that oct_exec.runtime reaches (RT1), as the collector's one `RootSource`, one range per
/// holder ( (3), ): primary realm intrinsics/globals/script scope, microtask queue, agent-local
/// shape prototypes, WK5 KeptObjects, import cells, primary intrinsics, isolated cache keys, agent-pinned roots,
/// all secondary peer realms' intrinsics/globals/script scopes, `Env.global_object`, and `Env.root_scope` shadow stack.
export view struct AgentRoots {
    realm: mut realm.Realm
    jobs: mut JobQueue
    ss: &shape.ShapeSpace
    agent: ?&shape.AgentShapes
    global_obj: ?mut word.Value
    root_scope_words: ?mut List[u64]
    native_root_words: ?mut List[u64]
}

/// Range 0: the primary realm's intrinsics (`peers[0]`), by `realm.IntrinsicFromIndex`.
export const RangeIntrinsics: u32 = 0
/// Range 1: the microtask queue's jobs, by queue position; its length changes as the queue grows and drains.
export const RangeJobs: u32 = 1
/// Range 2: the primary realm's global object dictionary of property cells, by slot ( (4)).
export const RangeGlobalDict: u32 = 2
/// Range 3: the primary realm's script scope declarative cells, by slot ( (4)).
export const RangeScriptScope: u32 = 3
/// Range 4: agent-local shapes' prototype fields, a full-scope (marking) root only ( (2)).
export const RangeShapeProtos: u32 = 4
/// Range 5: WK5 KeptObjects strong root list, cleared at the end of each job.
export const RangeKeptObjects: u32 = 5
/// Range 6: agent-private import-cell table values (`04-agents.md` 4, `A10`).
export const RangeImportCells: u32 = 6
/// Range 7: primary-realm intrinsics table (`04-agents.md` 3, `A47`).
export const RangePrimaryIntrinsics: u32 = 7
/// Range 8: agent-private `isolated(f)` identity cache keys (`A11`).
export const RangeIsolatedCacheKeys: u32 = 8
/// Range 9: strongly-pinned agent roots (`octavian:agents` namespace, pending `call` promises) (`L6-08`).
export const RangeAgentPinned: u32 = 9
/// Range 10: all secondary peer realms' (`peers[1..]`) intrinsics .
export const RangePeerIntrinsics: u32 = 10
/// Range 11: all secondary peer realms' (`peers[1..]`) global dictionaries .
export const RangePeerGlobalDict: u32 = 11
/// Range 12: all secondary peer realms' (`peers[1..]`) script scopes .
export const RangePeerScriptScope: u32 = 12
/// Range 13: `Env.global_object` JS backing global object word .
export const RangeEnvGlobalObj: u32 = 13
/// Range 14: `Env.root_scope` (`std.runtime.RootScope`) exact shadow-stack handle slots .
export const RangeRootScope: u32 = 14
/// Range 15: snapshotted live native Helios stack-map GC root words across `cx.entry_top` .
export const RangeNativeRoots: u32 = 15
/// Cached ASCII strings, each allocated on the first successful indexed read.
const RangeAscii: u32 = 16
/// The number of ranges.
const AgentRangeCount: u32 = 17

/// Builds an `AgentRoots` over all agent realms (`peers[0..PeerCount]`), job queue, and agent-local shapes.
export AgentRoots.Of(r: mut realm.Realm, jobs: mut JobQueue, ss: &shape.ShapeSpace, agent: ?&shape.AgentShapes): AgentRoots from r, jobs, ss, agent {
    return AgentRoots(
        realm: r,
        jobs: jobs,
        ss: ss,
        agent: agent,
        global_obj: none,
        root_scope_words: none,
        native_root_words: none,
    )
}

/// Builds a complete `AgentRoots` also covering `global_obj` (`Env.global_object`) and `rs_buf` (snapshotted `Env.root_scope`).
export AgentRoots.OfFull(
    r: mut realm.Realm,
    jobs: mut JobQueue,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    global_obj: mut word.Value,
    rs_buf: mut List[u64],
): AgentRoots from r, jobs, ss, agent, global_obj, rs_buf {
    return AgentRoots(
        realm: r,
        jobs: jobs,
        ss: ss,
        agent: agent,
        global_obj: some(global_obj),
        root_scope_words: some(rs_buf),
        native_root_words: none,
    )
}

/// Builds a complete `AgentRoots` covering `global_obj`, `rs_buf` (`Env.root_scope`), and `native_buf` (live native Helios stack roots).
export AgentRoots.OfFullWithNative(
    r: mut realm.Realm,
    jobs: mut JobQueue,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    global_obj: mut word.Value,
    rs_buf: mut List[u64],
    native_buf: mut List[u64],
): AgentRoots from r, jobs, ss, agent, global_obj, rs_buf, native_buf {
    return AgentRoots(
        realm: r,
        jobs: jobs,
        ss: ss,
        agent: agent,
        global_obj: some(global_obj),
        root_scope_words: some(rs_buf),
        native_root_words: some(native_buf),
    )
}

/// Snapshots all live 64-bit `word.Value` slots from `rs_opt` into `buf` in insertion order (`O(Len)`).
/// Returns false on OOM so callers never run moving GC over a truncated shadow-stack snapshot.
export SnapshotRootScope(rs_opt: ?&stdrt.RootScope, buf: mut List[u64]): bool {
    buf.Clear()
    rs := rs_opt else {
        return true
    }
    n := rs.Len()
    if n == 0 {
        return true
    }
    var oom := false
    trusted.VisitWordRootScope(rs, fn(slot: mut u64) {
        buf.Push(*slot) else {
            oom = true
        }
    })
    return !oom && buf.Len() == n
}

/// Writes any relocated `word.Value` slots from `buf` back into `rs_opt` in insertion order (`O(Len)`).
export WriteBackRootScope(rs_opt: ?&stdrt.RootScope, buf: &List[u64]) {
    rs := rs_opt else {
        return
    }
    if buf.Len() == 0 || rs.Len() == 0 {
        return
    }
    var i := 0
    items := buf.Items()
    trusted.VisitWordRootScope(rs, fn(slot: mut u64) {
        if i < items.Len() {
            w := items[i]
            if *slot != w {
                *slot = w
            }
            i += 1
        }
    })
}

impl halo.RootSource for AgentRoots {
    RangeCount(&self): u32 {
        return AgentRangeCount
    }

    RangeLen(&self, r: u32): u32 {
        if r == RangeIntrinsics {
            return realm.IntrinsicCount
        }
        if r == RangeJobs {
            return Trunc[u32](self.jobs.jobs.Len()) *% JobRootStride
        }
        if r == RangeGlobalDict {
            if g := self.realm.PeerGlobalObjectAt(0) {
                return g.Dict().Len()
            }
            return 0
        }
        if r == RangeScriptScope {
            if g := self.realm.PeerGlobalObjectAt(0) {
                return g.ScriptScope().Len()
            }
            return 0
        }
        if r == RangeShapeProtos {
            if agent := self.agent {
                return agent.ObjectProtoCount()
            }
            return 0
        }
        if r == RangeKeptObjects {
            return Trunc[u32](self.jobs.kept_objects.Len())
        }
        if r == RangeImportCells {
            return Trunc[u32](self.jobs.import_cells.Len())
        }
        if r == RangePrimaryIntrinsics {
            return Trunc[u32](self.jobs.primary_intrinsics.Len())
        }
        if r == RangeIsolatedCacheKeys {
            return Trunc[u32](self.jobs.isolated_cache_keys.Len())
        }
        if r == RangeAscii {
            return Trunc[u32](AsciiCount)
        }
        if r == RangeAgentPinned {
            return Trunc[u32](self.jobs.pinned_roots.Len())
        }
        if r == RangePeerIntrinsics {
            pc := self.realm.PeerCount()
            if pc <= 1 {
                return 0
            }
            return Trunc[u32](pc - 1) *% realm.IntrinsicCount
        }
        if r == RangePeerGlobalDict {
            pc := self.realm.PeerCount()
            if pc <= 1 {
                return 0
            }
            var total: u32 = 0
            for p in 1..pc {
                if g := self.realm.PeerGlobalObjectAt(p) {
                    total = total +% g.Dict().Len()
                }
            }
            return total
        }
        if r == RangePeerScriptScope {
            pc := self.realm.PeerCount()
            if pc <= 1 {
                return 0
            }
            var total: u32 = 0
            for p in 1..pc {
                if g := self.realm.PeerGlobalObjectAt(p) {
                    total = total +% g.ScriptScope().Len()
                }
            }
            return total
        }
        if r == RangeEnvGlobalObj {
            return if self.global_obj.IsSome() { 1 } else { 0 }
        }
        if r == RangeRootScope {
            if buf := &self.root_scope_words {
                return Trunc[u32](buf.Len())
            }
            return 0
        }
        if r == RangeNativeRoots {
            if buf := &self.native_root_words {
                return Trunc[u32](buf.Len())
            }
            return 0
        }
        return 0
    }

    RangeKind(&self, r: u32): halo.RootKind {
        if r == RangeShapeProtos {
            return halo.RootKind.MarkingOnly
        }
        if r == RangeIntrinsics {
            return halo.RootKind.Realm
        }
        if r == RangeRootScope || r == RangeNativeRoots {
            return halo.RootKind.Handles
        }
        // Secondary realms & Env.global_object are scanned directly in Nursery, Full, and Evacuation scopes
        // so nursery stores in peer realms or Env.global_object can never be missed by trusted_rem.
        if r == RangePeerIntrinsics || r == RangePeerGlobalDict || r == RangePeerScriptScope || r == RangeEnvGlobalObj {
            return halo.RootKind.Globals
        }
        return halo.RootKind.Trusted
    }

    LoadRoot(&self, n: u32): word.Value {
        r := halo.RootRange(n)
        i := halo.RootIndex(n)
        if r == RangeIntrinsics {
            return self.LoadPeerIntrinsic(0, i)
        }
        if r == RangeJobs {
            return self.LoadJob(i)
        }
        if r == RangeGlobalDict {
            if g := self.realm.PeerGlobalObjectAt(0) {
                return g.Dict().ValueAt(i)
            }
            return word.Undefined
        }
        if r == RangeScriptScope {
            if g := self.realm.PeerGlobalObjectAt(0) {
                return g.ScriptScope().ValueAt(i)
            }
            return word.Undefined
        }
        if r == RangeShapeProtos {
            if agent := self.agent {
                return self.ss.ObjectProtoAt(agent, i)
            }
            return word.Undefined
        }
        if r == RangeKeptObjects {
            return self.LoadKept(i)
        }
        if r == RangeImportCells {
            cells := self.jobs.import_cells.Items()
            at := Cast[int](i)
            return if at < cells.Len() && cells[at].initialized { cells[at].value } else { word.Undefined }
        }
        if r == RangePrimaryIntrinsics {
            intr := self.jobs.primary_intrinsics.Items()
            at := Cast[int](i)
            return if at < intr.Len() { intr[at] } else { word.Undefined }
        }
        if r == RangeIsolatedCacheKeys {
            ks := self.jobs.isolated_cache_keys.Items()
            at := Cast[int](i)
            return if at < ks.Len() { ks[at] } else { word.Undefined }
        }
        if r == RangeAscii {
            return if Cast[int](i) < AsciiCount { self.jobs.ascii_units[Cast[int](i)] } else { word.Undefined }
        }
        if r == RangeAgentPinned {
            ps := self.jobs.pinned_roots.Items()
            at := Cast[int](i)
            return if at < ps.Len() { ps[at] } else { word.Undefined }
        }
        if r == RangePeerIntrinsics {
            peer_idx := 1 + Cast[int](i / realm.IntrinsicCount)
            intr_idx := i % realm.IntrinsicCount
            return self.LoadPeerIntrinsic(peer_idx, intr_idx)
        }
        if r == RangePeerGlobalDict {
            return self.LoadPeerGlobalDict(i)
        }
        if r == RangePeerScriptScope {
            return self.LoadPeerScriptScope(i)
        }
        if r == RangeEnvGlobalObj {
            if i == 0 {
                if g := &self.global_obj {
                    return **g
                }
            }
            return word.Undefined
        }
        if r == RangeRootScope {
            if buf := &self.root_scope_words {
                at := Cast[int](i)
                if at < buf.Len() {
                    return word.Value(buf.Items()[at])
                }
            }
            return word.Undefined
        }
        if r == RangeNativeRoots {
            if buf := &self.native_root_words {
                at := Cast[int](i)
                if at < buf.Len() {
                    return word.Value(buf.Items()[at])
                }
            }
            return word.Undefined
        }
        return word.Undefined
    }

    StoreRoot(mut self, n: u32, w: word.Value) {
        r := halo.RootRange(n)
        i := halo.RootIndex(n)
        if r == RangeIntrinsics {
            self.StorePeerIntrinsic(0, i, w)
        } else if r == RangeJobs {
            self.StoreJob(i, w)
        } else if r == RangeGlobalDict {
            if g := self.realm.PeerGlobalObjectMutAt(0) {
                _ = g.DictMut().RewriteValue(i, w)
            }
        } else if r == RangeScriptScope {
            if g := self.realm.PeerGlobalObjectMutAt(0) {
                _ = g.ScriptScopeMut().RewriteValue(i, w)
            }
        } else if r == RangeKeptObjects {
            self.StoreKept(i, w)
        } else if r == RangeImportCells {
            cells := self.jobs.import_cells.ItemsMut()
            at := Cast[int](i)
            if at < cells.Len() && cells[at].initialized {
                cells[at].value = w
            }
        } else if r == RangePrimaryIntrinsics {
            intr := self.jobs.primary_intrinsics.ItemsMut()
            at := Cast[int](i)
            if at < intr.Len() {
                intr[at] = w
            }
        } else if r == RangeIsolatedCacheKeys {
            ks := self.jobs.isolated_cache_keys.ItemsMut()
            at := Cast[int](i)
            if at < ks.Len() {
                ks[at] = w
            }
        } else if r == RangeAscii {
            if Cast[int](i) < AsciiCount {
                self.jobs.ascii_units[Cast[int](i)] = w
            }
        } else if r == RangeAgentPinned {
            ps := self.jobs.pinned_roots.ItemsMut()
            at := Cast[int](i)
            if at < ps.Len() {
                ps[at] = w
            }
        } else if r == RangePeerIntrinsics {
            peer_idx := 1 + Cast[int](i / realm.IntrinsicCount)
            intr_idx := i % realm.IntrinsicCount
            self.StorePeerIntrinsic(peer_idx, intr_idx, w)
        } else if r == RangePeerGlobalDict {
            self.StorePeerGlobalDict(i, w)
        } else if r == RangePeerScriptScope {
            self.StorePeerScriptScope(i, w)
        } else if r == RangeEnvGlobalObj {
            if i == 0 {
                if g := mut self.global_obj {
                    **g = w
                }
            }
        } else if r == RangeRootScope {
            if buf := mut self.root_scope_words {
                at := Cast[int](i)
                if at < buf.Len() {
                    buf.ItemsMut()[at] = u64(w)
                }
            }
        } else if r == RangeNativeRoots {
            if buf := mut self.native_root_words {
                at := Cast[int](i)
                if at < buf.Len() {
                    buf.ItemsMut()[at] = u64(w)
                }
            }
        }
    }

    RewriteIndexes(mut self, fw: &halo.Forwarding) {
        // The realms, queue, global object, and RootScope keep value words only, which the scan rewrote.
        _ = fw
    }
}

AgentRoots.LoadPeerIntrinsic(&self, peer_idx: int, i: u32): word.Value {
    if id := realm.IntrinsicFromIndex(i) {
        return self.realm.PeerIntrinsicAt(peer_idx, id)
    }
    return word.Undefined
}

AgentRoots.StorePeerIntrinsic(mut self, peer_idx: int, i: u32, w: word.Value) {
    if id := realm.IntrinsicFromIndex(i) {
        self.realm.RewritePeerIntrinsicAt(peer_idx, id, w)
    }
}

AgentRoots.LoadPeerGlobalDict(&self, i: u32): word.Value {
    pc := self.realm.PeerCount()
    var rem := i
    for p in 1..pc {
        if g := self.realm.PeerGlobalObjectAt(p) {
            n := g.Dict().Len()
            if rem < n {
                return g.Dict().ValueAt(rem)
            }
            rem = rem -% n
        }
    }
    return word.Undefined
}

AgentRoots.StorePeerGlobalDict(mut self, i: u32, w: word.Value) {
    pc := self.realm.PeerCount()
    var rem := i
    for p in 1..pc {
        if g := self.realm.PeerGlobalObjectMutAt(p) {
            n := g.Dict().Len()
            if rem < n {
                _ = g.DictMut().RewriteValue(rem, w)
                return
            }
            rem = rem -% n
        }
    }
}

AgentRoots.LoadPeerScriptScope(&self, i: u32): word.Value {
    pc := self.realm.PeerCount()
    var rem := i
    for p in 1..pc {
        if g := self.realm.PeerGlobalObjectAt(p) {
            n := g.ScriptScope().Len()
            if rem < n {
                return g.ScriptScope().ValueAt(rem)
            }
            rem = rem -% n
        }
    }
    return word.Undefined
}

AgentRoots.StorePeerScriptScope(mut self, i: u32, w: word.Value) {
    pc := self.realm.PeerCount()
    var rem := i
    for p in 1..pc {
        if g := self.realm.PeerGlobalObjectMutAt(p) {
            n := g.ScriptScope().Len()
            if rem < n {
                _ = g.ScriptScopeMut().RewriteValue(rem, w)
                return
            }
            rem = rem -% n
        }
    }
}

/// Each position names one of a job's three potentially live words.
AgentRoots.LoadJob(&self, i: u32): word.Value {
    at := Cast[int](i / JobRootStride)
    if at >= self.jobs.jobs.Len() { return word.Undefined }
    which := i % JobRootStride
    if which == JobHandlerRoot { return self.jobs.job_meta.Items()[at].handler }
    if which == JobDerivedRoot { return self.jobs.job_meta.Items()[at].derived }
    return self.jobs.jobs.Items()[at]
}

/// Rewrite the corresponding word after a move.
AgentRoots.StoreJob(mut self, i: u32, w: word.Value) {
    at := Cast[int](i / JobRootStride)
    if at >= self.jobs.jobs.Len() { return }
    which := i % JobRootStride
    if which == JobHandlerRoot {
        self.jobs.job_meta.ItemsMut()[at].handler = w
    } else if which == JobDerivedRoot {
        self.jobs.job_meta.ItemsMut()[at].derived = w
    } else {
        self.jobs.jobs.ItemsMut()[at] = w
    }
}

/// Kept object `i` of the WK5 KeptObjects list.
AgentRoots.LoadKept(&self, i: u32): word.Value {
    kept := self.jobs.kept_objects.Items()
    at := Cast[int](i)
    return if at < kept.Len() { kept[at] } else { word.Undefined }
}

/// Rewrites kept object `i` of the WK5 KeptObjects list.
AgentRoots.StoreKept(mut self, i: u32, w: word.Value) {
    kept := self.jobs.kept_objects.ItemsMut()
    at := Cast[int](i)
    if at < kept.Len() {
        kept[at] = w
    }
}

/// Drains FinalizationRegistry indices queued by Halo during GC pauses onto the microtask queue (WK6).
export DrainPendingCleanups(env: mut Env) {
    if env.cycle.PendingCleanupCount() == 0 {
        return
    }
    var sc := env.scratch.Sub() else {
        return
    }
    defer sc.Free()
    var cleanups := List[u32].New(&sc)
    env.cycle.TakePendingCleanups(mut cleanups)
    for fr_idx in cleanups.Items() {
        EnqueueJob(env, word.EncodeObjectUnchecked(fr_idx)) else {}
    }
}

/// Enqueues `job` on the agent's microtask queue (HostEnqueuePromiseJob's queue), listing its word in the trusted
/// remembered list when it names a nursery cell (RT1), so a nursery collection finds it.
export EnqueueJob(env: mut Env, job: word.Value): OutOfMemory!void {
    try PushJob(env, job, EmptyJobMeta)
}

PushJob(env: mut Env, job: word.Value, meta: JobMeta): OutOfMemory!void {
    n := env.jobs.jobs.Len()
    try env.jobs.Push(job, meta)
    RememberJobRoots(env, Trunc[u32](n))
}

/// The root source covers all owned realms (`peers[0..PeerCount]`) and the owning agent's shape catalogue .
OldSpaceEnabled(env: &Env): bool {
    if !env.s.nursery.Attached() {
        return false
    }
    if agent := env.agent {
        owner := env.s.agent_cx.agent_id
        return owner != 0 && agent.Id() == owner && env.realm.AgentId() == owner
    }
    return false
}

/// The only script-host request writer. The next frame-loop safepoint takes it (OS11).
export RequestFullCollection(env: &Env) {
    if OldSpaceEnabled(env) && env.pk.Pairs(&*env.s.agent_cx) && !halo.Flagged(&*env.s.agent_cx) {
        env.cycle.RequestFull()
    }
}

/// Records an inside memory-pressure collection request; the next frame-loop safepoint takes it (OS11, 06 section 2).
export NotifyMemoryPressure(env: &Env) {
    if OldSpaceEnabled(env) && env.pk.Pairs(&*env.s.agent_cx) && !halo.Flagged(&*env.s.agent_cx) {
        env.cycle.RequestPressure()
    }
}

/// Takes the cheap nursery check first, then checks hard-limit GC pressure and OS1/in-flight old work on attached agents.
SafepointDue(env: &Env): bool {
    return halo.CollectionDue(&*env.s.agent_cx) || env.s.chunks.GcRetryRequested() || (OldSpaceEnabled(env) && barrier.MayCollect(&*env.s.agent_cx) &&
        (env.cycle.FullRequested() || env.cycle.Phase() != halo.PhaseIdle || env.cycle.DueWithLarge(&*env.s.old, some(&*env.s.large), env.s.agent_cx.stress)))
}

/// Records mutator activity on the cluster `PublicGC` if a public cycle is currently active, ensuring
/// quiescent cluster shape reclamation cannot run concurrently with active host-driven JS execution.
export NotePublicMutatorActivity(env: &Env) {
    pgc := env.cycle.PublicGC() else {
        return
    }
    var sy := sync.EngineSync.New()
    if pgc.proto.ActiveCycle(mut sy) != 0 {
        pgc.proto.NoteMutatorActive(mut sy)
    }
}

/// Invalidates agent-local shape caches (`slack_sites`, `ray_ic`, `builtin_shapes`, `record_ctor`, JSON caches,
/// realm `proto_cache`s, and compiled JIT code) whenever quiescent cluster shape reclamation has freed shapes.
export SyncShapeSweepEpoch(env: mut Env) {
    pgc := env.cycle.PublicGC() else {
        return
    }
    ep := pgc.ShapeSweepEpoch()
    if ep == env.jobs.seen_shape_sweep_epoch {
        return
    }
    env.jobs.seen_shape_sweep_epoch = ep
    env.jobs.ClearShapeCaches()
    env.realm.ClearAllProtoCaches()
    if t := env.tier {
        t.OnShapeSweep(env)
    }
}

/// PC6: Sweeps this agent's unmarked public large cells ONLY while the public coordinator holds
/// `PubPhaseSweeping && cycle == sw_c`, at most once per cycle per agent slot, protected by
/// `busy_large_sweepers` Dekker synchronization (`B-1`) so `BeginPublicCycle` cannot wipe mark bits mid-sweep.
SweepPublicLargeIfDue(env: mut Env) {
    pgc := env.cycle.PublicGC() else {
        return
    }
    var sy := sync.EngineSync.New()
    sw_c := pgc.TryClaimLargeSweep(mut sy, env.cycle.PublicSlot())
    if sw_c != 0 {
        defer pgc.FinishLargeSweep(mut sy)
        if pgc.proto.Phase(mut sy) == halo.PubPhaseSweeping && pgc.proto.Cycle(mut sy) == sw_c {
            _ = env.s.public.SweepUnmarkedPublic(env.s.c, env.s.tbl, mut *env.s.bt)
        }
    }
}

/// Snapshots live native Helios stack-map roots across `cx.entry_top` into `out` .
export SnapshotEnvNativeRoots(env: &Env, out: mut List[u64]): bool {
    out.Clear()
    if env.s.agent_cx.entry_top == 0 {
        return true
    }
    if t := env.tier {
        return t.SnapshotNativeRoots(&*env.s.agent_cx, &*env.code, out)
    }
    return true
}

WriteBackEnvNativeRoots(env: &Env, words: []u64): bool {
    if env.s.agent_cx.entry_top == 0 || words.Len() == 0 {
        return true
    }
    if t := env.tier {
        return t.WriteBackNativeRoots(&*env.s.agent_cx, &*env.code, words)
    }
    return true
}

RunPublishStep3Inner(
    sc: &Arena,
    env: mut Env,
    rs_buf: mut List[u64],
    native_buf: mut List[u64],
    entries: mut List[halo.PublishEntry],
    ref_slots: []halo.PublishRefSlot,
): halo.CannotCollect!halo.PublishOutcome {
    var src := AgentRoots.OfFullWithNative(mut *env.realm, mut *env.jobs, env.ss, env.agent, mut env.global_object, mut *rs_buf, mut *native_buf)
    var parts := halo.NurseryParts(
        c: env.s.c,
        tbl: env.s.tbl,
        pool: env.s.pool,
        bt: mut *env.s.bt,
        chunks: mut *env.s.chunks,
        old: mut *env.s.old,
        bctx: mut *env.s.bctx,
        agent_cx: mut *env.s.agent_cx,
        layouts: halo.Layouts(shapes: env.ss.Table(), types: env.types),
        state: some(env.s.state),
        cycle: mut *env.cycle,
        large: mut *env.s.large,
    )
    var r := halo.NurseryRoots[AgentRoots](vs: mut *env.vs, code_table: &*env.code, source: mut src, trusted_rem: mut *env.trusted_rem)
    return try halo.PublishStep3(sc, mut *env.s.nursery, mut parts, mut r, mut *env.s.public, mut *entries, ref_slots)
}

/// Runs H7 `PublishStep3` over `env` with full root coverage (`Env.root_scope`, `Env.global_object`, live native
/// Helios frames, and all peer realms), aborting before collection on OOM/broken native chain and writing back relocated roots (`B-5`).
export RunPublishStep3(
    sc: &Arena,
    env: mut Env,
    entries: mut List[halo.PublishEntry],
    ref_slots: []halo.PublishRefSlot,
): halo.CannotCollect!halo.PublishOutcome {
    var rs_buf := List[u64].New(sc)
    defer {
        _ = rs_buf.Done()
    }
    var native_buf := List[u64].New(sc)
    defer {
        _ = native_buf.Done()
    }
    if !SnapshotRootScope(env.root_scope, mut rs_buf) {
        fail halo.CannotCollect
    }
    if !SnapshotEnvNativeRoots(&*env, mut native_buf) {
        env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
        fail halo.CannotCollect
    }
    out := RunPublishStep3Inner(sc, env, mut rs_buf, mut native_buf, mut *entries, ref_slots) else err {
        WriteBackRootScope(env.root_scope, &rs_buf)
        if !WriteBackEnvNativeRoots(&*env, native_buf.Items()) {
            env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
        }
        fail err
    }
    WriteBackRootScope(env.root_scope, &rs_buf)
    if !WriteBackEnvNativeRoots(&*env, native_buf.Items()) {
        env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
    }
    return out
}

CollectNurseryInner(sc: &Arena, env: mut Env, rs_buf: mut List[u64], native_buf: mut List[u64]): halo.CannotCollect!halo.CollectStats {
    var src := AgentRoots.OfFullWithNative(mut *env.realm, mut *env.jobs, env.ss, env.agent, mut env.global_object, mut *rs_buf, mut *native_buf)
    var p := halo.NurseryParts(
        c: env.s.c,
        tbl: env.s.tbl,
        pool: env.s.pool,
        bt: mut *env.s.bt,
        chunks: mut *env.s.chunks,
        old: mut *env.s.old,
        bctx: mut *env.s.bctx,
        agent_cx: mut *env.s.agent_cx,
        layouts: halo.Layouts(shapes: env.ss.Table(), types: env.types),
        state: some(env.s.state),
        cycle: mut *env.cycle,
        large: mut *env.s.large,
    )
    var r := halo.NurseryRoots[AgentRoots](vs: mut *env.vs, code_table: &*env.code, source: mut src, trusted_rem: mut *env.trusted_rem)
    return try env.s.nursery.Collect(sc, mut p, mut r)
}

/// Runs a moving nursery collection over `env` with full root coverage (`Env.root_scope`, `Env.global_object`,
/// live native Helios frames across `cx.entry_top`, and all peer realms), aborting before collection on snapshot failure
/// and writing back relocated roots (`B-5`).
export CollectNursery(sc: &Arena, env: mut Env): halo.CannotCollect!halo.CollectStats {
    var rs_buf := List[u64].New(sc)
    defer {
        _ = rs_buf.Done()
    }
    var native_buf := List[u64].New(sc)
    defer {
        _ = native_buf.Done()
    }
    if !SnapshotRootScope(env.root_scope, mut rs_buf) {
        fail halo.CannotCollect
    }
    if !SnapshotEnvNativeRoots(&*env, mut native_buf) {
        env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
        fail halo.CannotCollect
    }
    stats := CollectNurseryInner(sc, env, mut rs_buf, mut native_buf) else err {
        WriteBackRootScope(env.root_scope, &rs_buf)
        if !WriteBackEnvNativeRoots(&*env, native_buf.Items()) {
            env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
        }
        fail err
    }
    WriteBackRootScope(env.root_scope, &rs_buf)
    if !WriteBackEnvNativeRoots(&*env, native_buf.Items()) {
        env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
    }
    return stats
}

/// Parameters describing the active Helios/Ray frame ranges for a moving nursery collection (`B-5`).
export struct LiveHeliosCollectSpec {
    export range: vm.CodeRange
    export ray: vm.CodeRange
    export ray_maps: [10]u32
    export entry_return: u64
    export stack_bytes: u64
    export function: u32
}

CollectNurseryWithLiveHeliosInner(
    sc: &Arena,
    env: mut Env,
    rs_buf: mut List[u64],
    spec: &LiveHeliosCollectSpec,
    helios_maps: []u32,
): halo.CannotCollect!halo.CollectStats {
    roots := stack.StageHeliosDefaultRoots(&*env.code, spec.range, helios_maps) else {
        fail halo.CannotCollect
    }
    frames := stack.LiveHeliosFrames(
        roots: roots,
        ray: spec.ray,
        ray_maps: spec.ray_maps,
        entry_return: spec.entry_return,
        stack_bytes: spec.stack_bytes,
        function: spec.function,
    )
    var src := AgentRoots.OfFull(mut *env.realm, mut *env.jobs, env.ss, env.agent, mut env.global_object, mut *rs_buf)
    var p := halo.NurseryParts(
        c: env.s.c,
        tbl: env.s.tbl,
        pool: env.s.pool,
        bt: mut *env.s.bt,
        chunks: mut *env.s.chunks,
        old: mut *env.s.old,
        bctx: mut *env.s.bctx,
        agent_cx: mut *env.s.agent_cx,
        layouts: halo.Layouts(shapes: env.ss.Table(), types: env.types),
        state: some(env.s.state),
        cycle: mut *env.cycle,
        large: mut *env.s.large,
    )
    var r := halo.NurseryRoots[AgentRoots](vs: mut *env.vs, code_table: &*env.code, source: mut src, trusted_rem: mut *env.trusted_rem)
    return try env.s.nursery.CollectWithLiveHelios(sc, mut p, mut r, &frames)
}

/// Runs a moving nursery collection with live Helios frame roots plus full `Env.root_scope`, `Env.global_object`,
/// and peer-realm coverage, aborting before collection on `SnapshotRootScope` OOM and writing back relocated roots (`B-5`).
export CollectNurseryWithLiveHelios(
    sc: &Arena,
    env: mut Env,
    spec: &LiveHeliosCollectSpec,
    helios_maps: []u32,
): halo.CannotCollect!halo.CollectStats {
    var rs_buf := List[u64].New(sc)
    defer {
        _ = rs_buf.Done()
    }
    if !SnapshotRootScope(env.root_scope, mut rs_buf) {
        fail halo.CannotCollect
    }
    stats := CollectNurseryWithLiveHeliosInner(sc, env, mut rs_buf, spec, helios_maps) else err {
        WriteBackRootScope(env.root_scope, &rs_buf)
        fail err
    }
    WriteBackRootScope(env.root_scope, &rs_buf)
    return stats
}

RunSafepointCollect(sc: &Arena, env: mut Env, rs_buf: mut List[u64], native_buf: mut List[u64], old_enabled: bool, phase_before: u32) {
    var src := AgentRoots.OfFullWithNative(mut *env.realm, mut *env.jobs, env.ss, env.agent, mut env.global_object, mut *rs_buf, mut *native_buf)
    var p := halo.NurseryParts(
        c: env.s.c,
        tbl: env.s.tbl,
        pool: env.s.pool,
        bt: mut *env.s.bt,
        chunks: mut *env.s.chunks,
        old: mut *env.s.old,
        bctx: mut *env.s.bctx,
        agent_cx: mut *env.s.agent_cx,
        layouts: halo.Layouts(shapes: env.ss.Table(), types: env.types),
        state: some(env.s.state),
        cycle: mut *env.cycle,
        large: mut *env.s.large,
    )
    var r := halo.NurseryRoots[AgentRoots](vs: mut *env.vs, code_table: &*env.code, source: mut src, trusted_rem: mut *env.trusted_rem)
    if p.chunks.TakeGcRetryRequest() {
        if old_enabled {
            _ = env.s.nursery.FullCollection(sc, mut p, mut r)
        } else {
            _ = env.s.nursery.Collect(sc, mut p, mut r) else {}
        }
        _ = p.large.ReleaseUnused(p.c, p.tbl, mut *p.bt, none)
        p.chunks.NoteGcCompleted(p.large.LivePageBytes())
        return
    }
    if old_enabled && (p.cycle.FullRequested() || phase_before == halo.PhaseEvacuating) {
        _ = env.s.nursery.OldSpaceAtSafepoint(sc, mut p, mut r)
    } else if old_enabled && phase_before == halo.PhaseIdle && p.cycle.DueWithLarge(&*p.old, some(&*p.large), p.agent_cx.stress) {
        // The start pause's promoting collection also services a pending nursery request.
        _ = env.s.nursery.DriveOldSpace(sc, mut p, mut r)
    } else {
        _ = env.s.nursery.RunDue(sc, mut p, mut r)
        if old_enabled {
            _ = env.s.nursery.DriveOldSpace(sc, mut p, mut r)
        }
    }
    if p.chunks.MemoryLimit() != 0 {
        p.chunks.SetLargeBytes(p.large.LivePageBytes())
    }
}

/// Forces a synchronous full collection + large free-run release before hard `memory_limit` OOM.
export ForceFullGcForMemoryLimit(env: mut Env) {
    env.s.chunks.RequestGcRetry()
    Safepoint(env)
}

/// The frame loop's collection safepoint ( (2), (6)). The nursery, OS1, OS11, secondary realms,
/// `Env.global_object`, `Env.root_scope`, and live native Helios stack roots share the agent's roots.
export Safepoint(env: mut Env) {
    if !env.pk.Pairs(&*env.s.agent_cx) {
        return
    }
    if halo.Flagged(&*env.s.agent_cx) {
        env.s.agent_cx.collect_due = 0
        return
    }
    SyncShapeSweepEpoch(env)
    // Sweep unmarked public large cells BEFORE DriveOldSpace acks SlotAckMixedSweep so the coordinator
    // is guaranteed to remain in PubPhaseSweeping for sw_c throughout the sweep.
    SweepPublicLargeIfDue(env)

    old_enabled := OldSpaceEnabled(&*env)
    before := env.s.nursery.CollectionCount()
    phase_before := env.cycle.Phase()
    var sc := env.scratch.Sub() else {
        return
    }
    defer sc.Free()

    var rs_buf := List[u64].New(&sc)
    defer {
        _ = rs_buf.Done()
    }
    var native_buf := List[u64].New(&sc)
    defer {
        _ = native_buf.Done()
    }
    if !SnapshotRootScope(env.root_scope, mut rs_buf) {
        return
    }
    if !SnapshotEnvNativeRoots(&*env, mut native_buf) {
        env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
        env.s.agent_cx.collect_due = 0
        return
    }

    var t0_ns: ?i64 = none
    if clk := env.clock {
        t0_ns = clk.NowEpochNs()
    }

    RunSafepointCollect(&sc, env, mut rs_buf, mut native_buf, old_enabled, phase_before)

    WriteBackRootScope(env.root_scope, &rs_buf)
    if !WriteBackEnvNativeRoots(&*env, native_buf.Items()) {
        env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
    }
    // Also sweep public large cells if coordinator entered PubPhaseSweeping during this safepoint.
    SweepPublicLargeIfDue(env)
    SyncShapeSweepEpoch(env)

    // L2-23 / NU1: feed measured nursery pause duration + survival metrics into pause-based adaptive nursery sizing (< 1 ms p99).
    if env.s.nursery.CollectionCount() != before {
        if t0 := t0_ns {
            if clk := env.clock {
                if t1 := clk.NowEpochNs() {
                    if t1 >= t0 {
                        env.s.nursery.AdaptForPause(
                            Cast[u64](t1 - t0),
                            env.s.nursery.LastSurvivedBytes(),
                            env.s.nursery.LastSurvivalPerMille(),
                        )
                    }
                }
            }
        }
    }

    DrainPendingCleanups(env)
    if check := env.after_collect {
        // A successful OS10 slice includes a nursery collection. A phase change also covers final marking, which
        // can reclaim large cells before the ordinary sweep advances.
        nursery_collected := env.s.nursery.CollectionCount() != before
        if nursery_collected || phase_before != env.cycle.Phase() {
            check(env, nursery_collected)
        }
    }
}

/// The nursery collections the agent has run.
export CollectionCount(env: &Env): u32 {
    return env.s.nursery.CollectionCount()
}
