// Why: multi-agent clusters need shared exit tables, lazy trusted tables, supervisor mailboxes, and bridge pipes.
// What: AgentExitEntry, AgentExitTable, SupervisorMailbox, ClusterInitCfg, BridgePipe, and cluster host registry helpers.
// How: backs per-cluster exit records and MPSC supervisor/bridge channels with lock-free or mutex-guarded growable storage.

import oct_base.hash
import oct_exec.agents
import oct_exec.ray_gen
import oct_heap.cx
import oct_heap.trusted
import oct_platform.cpu
import oct_platform.mpsc
import oct_platform.vm
import std.atomic
import std.simd

/// Maximum number of concurrent clusters tracked per Engine (reused across sequential Close calls).
export const MaxEngineClusters: int = 64

/// Initial maximum slots reserved per cluster `AgentRegistry` (65, 536 max, 32 committed at start).
const DefaultClusterMaxAgentSlots: int = agents.RegistryMaxSlots

/// Published agent exit record keyed by signifier.
export struct AgentExitEntry {
    export signifier: u64
    export exit: agents.ExitRecord
    export hv1_ok: bool
    export result_word: u64
    export boundaries_len: int
    export carriers_seen: int
    export yields_done: u64
}

const EmptyExitEntry: AgentExitEntry = AgentExitEntry(
    signifier: 0,
    exit: agents.ExitRecord(reason: agents.ExitReason.Returned, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0),
    hv1_ok: true,
    result_word: 0,
    boundaries_len: 0,
    carriers_seen: 0,
    yields_done: 0,
)

const InitClusterExitEntries: u32 = 128
const MaxClusterExitEntries: u32 = 65536

linear struct ExitRingBuf {
    exit_tbl: ?vm.TrustedTable[AgentExitEntry]
    ready: bool
    len: u32
    write_pos: u32
    total_count: int
    any_hv1_failed: bool
}

/// Thread-safe `Share` per-cluster exit record table with notification for `Agent.Wait`.
/// Lazily allocates a growable `vm.TrustedTable` (128.. 65, 536) so empty engines perform zero OS commits.
export linear mut view struct AgentExitTable {
    // lock AgentExitTable buffer lock
    buf: atomic.Spin[ExitRingBuf]
    changed_seq: atomic.Atomic[u32]
}

/// Creates an empty `AgentExitTable` (`Send + Share`, zero allocations until first `Publish`).
export AgentExitTable.New(): AgentExitTable {
    return AgentExitTable(
        buf: atomic.Spin[ExitRingBuf].New(ExitRingBuf(
            exit_tbl: none,
            ready: false,
            len: 0,
            write_pos: 0,
            total_count: 0,
            any_hv1_failed: false,
        )),
        changed_seq: atomic.Atomic[u32].New(0),
    )
}

/// Releases the backing dynamic exit table if allocated.
export AgentExitTable.Close(self) {
    AgentExitTable(buf, changed_seq: _) := self
    ExitRingBuf(exit_tbl, ready: _, len: _, write_pos: _, total_count: _, any_hv1_failed: _) := buf.Into()
    if tbl := exit_tbl {
        tbl.Release()
    }
}

/// Clears all recorded entries when recycling a cluster slot.
export AgentExitTable.Reset(&self) {
    var g := self.buf.Lock()
    g.Mut().len = 0
    g.Mut().write_pos = 0
    g.Mut().total_count = 0
    g.Mut().any_hv1_failed = false
    g.Unlock()
}

/// Publishes an ended agent's `ExitRecord` and wakes any task waiting in `Agent.Wait`.
export AgentExitTable.Publish(&self, signifier: u64, exit: agents.ExitRecord, hv1_ok: bool) {
    self.PublishFull(signifier, exit, hv1_ok, 0, 0, 0, 0)
}

NewExitTableOpt(): ?vm.TrustedTable[AgentExitEntry] {
    tbl := vm.TrustedTable[AgentExitEntry].New(MaxClusterExitEntries, InitClusterExitEntries, EmptyExitEntry) else {
        return none
    }
    return some(tbl)
}

/// Publishes an ended agent's full `ExitRecord` plus completion result and boundary telemetry.
export AgentExitTable.PublishFull(
    &self,
    signifier: u64,
    exit: agents.ExitRecord,
    hv1_ok: bool,
    result_word: u64,
    boundaries_len: int,
    carriers_seen: int,
    yields_done: u64,
) {
    {
        var g := self.buf.Lock()
        defer g.Unlock()
        if !g.Ref().ready {
            if tbl_new := NewExitTableOpt() {
                var fresh: ?vm.TrustedTable[AgentExitEntry] = some(tbl_new)
                Swap(mut g.Mut().exit_tbl, mut fresh)
                g.Mut().ready = true
                if prev := fresh {
                    prev.Release()
                }
            }
        }
        entry := AgentExitEntry(
            signifier: signifier,
            exit: exit,
            hv1_ok: hv1_ok,
            result_word: result_word,
            boundaries_len: boundaries_len,
            carriers_seen: carriers_seen,
            yields_done: yields_done,
        )
        if tbl := &g.Ref().exit_tbl {
            pos := g.Ref().write_pos
            cap_n := tbl.CommittedLen()
            if pos >= cap_n {
                if cap_n < MaxClusterExitEntries {
                    _ = tbl.GrowZeroed() else {}
                }
            }
            cur_cap := tbl.CommittedLen()
            if cur_cap > 0 {
                slot_pos := pos % cur_cap
                _ = tbl.Set(slot_pos, entry)
                g.Mut().write_pos = if cur_cap < MaxClusterExitEntries { pos +% 1 } else { (slot_pos +% 1) % MaxClusterExitEntries }
                if g.Ref().len < cur_cap {
                    g.Mut().len = g.Ref().len +% 1
                }
            }
        }
        g.Mut().total_count = g.Ref().total_count + 1
        if !hv1_ok {
            g.Mut().any_hv1_failed = true
        }
    }
    // acq_rel; pairs with Acquire in Agent.Wait before Find so no exit notification wake is lost
    _ = self.changed_seq.FetchAdd(1, atomic.AcqRel)
    self.changed_seq.Wake(true)
}

/// Non-blocking lookup of a published exit record for `signifier`.
export AgentExitTable.Find(&self, signifier: u64): ?AgentExitEntry {
    var g := self.buf.Lock()
    n := g.Ref().len
    if tbl := &g.Ref().exit_tbl {
        var i := n
        for i > 0 {
            i = i -% 1
            e := tbl.Get(i)
            if e.signifier == signifier {
                g.Unlock()
                return some(e)
            }
        }
    }
    g.Unlock()
    return none
}

/// Returns total number of published exits in this cluster.
export AgentExitTable.Len(&self): int {
    var g := self.buf.Lock()
    n := g.Ref().total_count
    g.Unlock()
    return n
}

/// Checks whether every recorded teardown HV1 verification succeeded.
export AgentExitTable.AllHv1Ok(&self): bool {
    ok: bool
    {
        var g := self.buf.Lock()
        defer g.Unlock()
        ok = !g.Ref().any_hv1_failed
    }
    return ok
}

const SupCmdNone: u32 = 0
const SupCmdSpawn: u32 = 1
const SupCmdTraceCount: u32 = 2
const SupCmdWaiterHasAgent: u32 = 3
const SupCmdShutdown: u32 = 4
const SupCmdCollectPublic: u32 = 5
const SupCmdPublicCycles: u32 = 6
const SupCmdPublicFreedBlocks: u32 = 7
const SupCmdPublicShapesFreed: u32 = 8
const SupCmdPublicWk7Cleared: u32 = 9
const SupCmdPublicWk7Woken: u32 = 10
const SupCmdParkingTotal: u32 = 11
const SupCmdShapeLiveSegments: u32 = 12
const SupCmdShapeStoreBlocks: u32 = 13
const SupCmdShapeFeedbackRuns: u32 = 14

const SpawnModeDefault: u32 = 0
const SpawnModeEvalFull: u32 = 1
const SpawnModeBridge: u32 = 2
const SpawnModeChildScript: u32 = 3
const SpawnModeTest262Worker: u32 = 4
const MaxBridgeSlots: int = 32

struct SupervisorSpawnReq {
    req_id: u64
    opts: AgentSpawnOptions
    arg: u64
    body: ?SpawnBodyFn
    eval_off: int
    eval_len: int
    use_eval: bool
    bridge_slot: int
    eval_mode: u32
    snap_id: u32
}

const EmptySpawnReq: SupervisorSpawnReq = SupervisorSpawnReq(
    req_id: 0,
    opts: AgentSpawnOptions.Default(),
    arg: 0,
    body: none,
    eval_off: 0,
    eval_len: 0,
    use_eval: false,
    bridge_slot: -1,
    eval_mode: SpawnModeDefault,
    snap_id: 0,
)

struct SupervisorCmdSlot {
    kind: u32
    req_id: u64
    spawn: SupervisorSpawnReq
    waiter_sig: u64
}

const EmptySupCmdSlot: SupervisorCmdSlot = SupervisorCmdSlot(
    kind: SupCmdNone,
    req_id: 0,
    spawn: EmptySpawnReq,
    waiter_sig: 0,
)

struct SpawnReplySlot {
    req_id: u64
    ok: bool
    id: agents.AgentId
}

struct QueryReplySlot {
    req_id: u64
    i_val: int
    b_val: bool
}

const EmptySpawnReplySlot: SpawnReplySlot = SpawnReplySlot(req_id: 0, ok: false, id: agents.NewAgentId(0, 0, 0))
const EmptyQueryReplySlot: QueryReplySlot = QueryReplySlot(req_id: 0, i_val: 0, b_val: false)

struct InstalledSnapEntry {
    checksum: [32]u8
    off: int
    len: int
    has_host_fns: bool
}

linear struct SupervisorMailboxHeap {
    heap: &agents.ProcessHeap
    queue: HeapList[SupervisorCmdSlot]
    eval_pool: HeapList[u8]
    spawn_replies: HeapList[SpawnReplySlot]
    query_replies: HeapList[QueryReplySlot]
    snap_pool: HeapList[u8]
    snap_entries: HeapList[InstalledSnapEntry]
}

SupervisorMailboxHeap.New(h: &agents.ProcessHeap): SupervisorMailboxHeap {
    alloc := h.Alloc()
    return SupervisorMailboxHeap(
        heap: h,
        queue: HeapList[SupervisorCmdSlot].New(alloc),
        eval_pool: HeapList[u8].New(alloc),
        spawn_replies: HeapList[SpawnReplySlot].New(alloc),
        query_replies: HeapList[QueryReplySlot].New(alloc),
        snap_pool: HeapList[u8].New(alloc),
        snap_entries: HeapList[InstalledSnapEntry].New(alloc),
    )
}

SupervisorMailboxHeap.Free(self) {
    SupervisorMailboxHeap(heap, queue, eval_pool, spawn_replies, query_replies, snap_pool, snap_entries) := self
    alloc := heap.Alloc()
    queue.Free(alloc)
    eval_pool.Free(alloc)
    spawn_replies.Free(alloc)
    query_replies.Free(alloc)
    snap_pool.Free(alloc)
    snap_entries.Free(alloc)
}

linear struct SupervisorMailboxState {
    hs: ?SupervisorMailboxHeap
    head: int
    next_req_id: u64
    ready: bool
    ready_ok: bool
    done: bool
    shutdown: bool
    hooks_addr: u64
    hooks_checks: uint
    hooks_coverage: uint
}

linear mut view struct SupervisorMailbox {
    // lock SupervisorMailbox buffer lock
    buf: atomic.Spin[SupervisorMailboxState]
    cmd_seq: atomic.Atomic[u32]
    reply_seq: atomic.Atomic[u32]
    bridge_used: atomic.Atomic[u32]
    bridge_seq: atomic.Atomic[u32]
}

SupervisorMailbox.New(h_opt: ?&agents.ProcessHeap): SupervisorMailbox {
    hs := if h := h_opt {
        some(SupervisorMailboxHeap.New(h))
    } else {
        none
    }
    return SupervisorMailbox(
        buf: atomic.Spin[SupervisorMailboxState].New(SupervisorMailboxState(
            hs: hs,
            head: 0,
            next_req_id: 1,
            ready: false,
            ready_ok: false,
            done: false,
            shutdown: false,
            hooks_addr: 0,
            hooks_checks: 0,
            hooks_coverage: 0,
        )),
        cmd_seq: atomic.Atomic[u32].New(0),
        reply_seq: atomic.Atomic[u32].New(0),
        bridge_used: atomic.Atomic[u32].New(0),
        bridge_seq: atomic.Atomic[u32].New(0),
    )
}

SupervisorMailbox.Close(self) {
    SupervisorMailbox(buf, cmd_seq: _, reply_seq: _, bridge_used: _, bridge_seq: _) := self
    SupervisorMailboxState(
        hs,
        head: _,
        next_req_id: _,
        ready: _,
        ready_ok: _,
        done: _,
        shutdown: _,
        hooks_addr: _,
        hooks_checks: _,
        hooks_coverage: _,
    ) := buf.Into()
    if s := hs {
        s.Free()
    }
}

SupervisorMailbox.AcquireBridgeSlot(&self, io: Io): int {
    for {
        // acquire; pairs with AcqRel FetchAdd in ReleaseBridgeSlot
        seq := self.bridge_seq.Load(atomic.Acquire)
        // acquire; pairs with AcqRel CompareExchange in AcquireBridgeSlot/ReleaseBridgeSlot
        m := self.bridge_used.Load(atomic.Acquire)
        if m != ~u32(0) {
            var bit: u32 = 1
            for i in 0..MaxBridgeSlots {
                if (m & bit) == 0 {
                    // acq_rel; pairs with Acquire load and ReleaseBridgeSlot
                    if self.bridge_used.CompareExchange(m, m | bit, atomic.AcqRel, atomic.Acquire).ok {
                        return i
                    }
                    break
                }
                bit = bit << 1
            }
            continue
        }
        self.bridge_seq.Wait(io, seq) else { return -1 }
    }
}

SupervisorMailbox.ReleaseBridgeSlot(&self, slot: int) {
    if slot < 0 || slot >= MaxBridgeSlots {
        return
    }
    clear := ~(u32(1) << Trunc[u32](slot))
    for {
        // acquire; pairs with AcqRel CompareExchange on bridge_used
        m := self.bridge_used.Load(atomic.Acquire)
        // acq_rel; pairs with Acquire load in AcquireBridgeSlot
        if self.bridge_used.CompareExchange(m, m & clear, atomic.AcqRel, atomic.Acquire).ok {
            break
        }
    }
    // acq_rel; pairs with Acquire load in AcquireBridgeSlot
    _ = self.bridge_seq.FetchAdd(1, atomic.AcqRel)
    self.bridge_seq.Wake(true)
}

SupervisorMailbox.Reset(&self) {
    {
        var g := self.buf.Lock()
        defer g.Unlock()
        if s := mut g.Mut().hs {
            s.queue.Clear()
            s.eval_pool.Clear()
            s.spawn_replies.Clear()
            s.query_replies.Clear()
            s.snap_pool.Clear()
            s.snap_entries.Clear()
        }
        g.Mut().head = 0
        g.Mut().next_req_id = 1
        g.Mut().ready = false
        g.Mut().ready_ok = false
        g.Mut().done = false
        g.Mut().shutdown = false
        g.Mut().hooks_addr = 0
        g.Mut().hooks_checks = 0
        g.Mut().hooks_coverage = 0
    }
    // release; pairs with Acquire load in AcquireBridgeSlot
    self.bridge_used.Store(0, atomic.Release)
    // acq_rel; pairs with Acquire load in AcquireBridgeSlot
    _ = self.bridge_seq.FetchAdd(1, atomic.AcqRel)
    self.bridge_seq.Wake(true)
}

SupervisorMailbox.BumpCmd(&self) {
    // acq_rel; pairs with Acquire in TryPopCmd
    _ = self.cmd_seq.FetchAdd(1, atomic.AcqRel)
    self.cmd_seq.Wake(true)
}

SupervisorMailbox.BumpReply(&self) {
    // acq_rel; pairs with Acquire in WaitReady/WaitDone/SendSpawnAndWait/QueryInt
    _ = self.reply_seq.FetchAdd(1, atomic.AcqRel)
    self.reply_seq.Wake(true)
}

SupervisorMailbox.SetReady(&self, ok: bool) {
    self.SetReadyWithHooks(ok, 0, 0, 0)
}

SupervisorMailbox.SetReadyWithHooks(&self, ok: bool, hooks_addr: u64, hooks_checks: uint, hooks_coverage: uint) {
    {
        var g := self.buf.Lock()
        defer g.Unlock()
        g.Mut().ready = true
        g.Mut().ready_ok = ok
        g.Mut().hooks_addr = hooks_addr
        g.Mut().hooks_checks = hooks_checks
        g.Mut().hooks_coverage = hooks_coverage
    }
    self.BumpReply()
}

SupervisorMailbox.HooksMeta(&self): (addr: u64, checks: uint, coverage: uint) {
    var g := self.buf.Lock()
    addr := g.Ref().hooks_addr
    checks := g.Ref().hooks_checks
    coverage := g.Ref().hooks_coverage
    g.Unlock()
    return (addr: addr, checks: checks, coverage: coverage)
}

SupervisorMailbox.WaitReady(&self, io: Io): bool {
    for {
        // acquire; pairs with BumpReply
        seq := self.reply_seq.Load(atomic.Acquire)
        var g := self.buf.Lock()
        is_ready := g.Ref().ready
        ok := g.Ref().ready_ok
        g.Unlock()
        if is_ready {
            return ok
        }
        self.reply_seq.Wait(io, seq) else { return false }
    }
}

SupervisorMailbox.SetDone(&self) {
    {
        var g := self.buf.Lock()
        defer g.Unlock()
        g.Mut().done = true
    }
    self.BumpReply()
}

SupervisorMailbox.WaitDone(&self, io: Io) {
    for {
        // acquire; pairs with BumpReply
        seq := self.reply_seq.Load(atomic.Acquire)
        is_done: bool
        {
            var g := self.buf.Lock()
            defer g.Unlock()
            is_done = g.Ref().done
        }
        if is_done {
            return
        }
        self.reply_seq.Wait(io, seq) else { return }
    }
}

SupervisorMailbox.PostShutdown(&self) {
    {
        var g := self.buf.Lock()
        defer g.Unlock()
        g.Mut().shutdown = true
    }
    self.BumpCmd()
}

SupervisorMailbox.CopyEval(&self, off: int, len: int, out: mut List[u8]): OutOfMemory!void {
    if len <= 0 || off < 0 {
        return
    }
    var g := self.buf.Lock()
    if s := &g.Ref().hs {
        items := s.eval_pool.Items()
        if off + len <= items.Len() {
            out.Extend(items[off..(off + len)]) else err {
                g.Unlock()
                fail err
            }
        }
    }
    g.Unlock()
}

// Installs verified `"OCTI"` snapshot bytes into this cluster's mailbox store (deduplicated by BLAKE3
// checksum), returning its 1-based `snap_id`.
SupervisorMailbox.InstallSnapshotBytes(&self, bytes: []u8, checksum: [32]u8, has_host_fns: bool): ?u32 {
    if bytes.Len() == 0 {
        return none
    }
    var g := self.buf.Lock()
    var out_id: ?u32 = none
    if s := mut g.Mut().hs {
        entries := s.snap_entries.Items()
        for i in 0..entries.Len() {
            if simd.Equal(&entries[i].checksum, &checksum) && entries[i].has_host_fns == has_host_fns {
                out_id = some(Trunc[u32](Cast[u64](i + 1)))
                break
            }
        }
        if out_id.IsNone() {
            alloc := s.heap.Alloc()
            off := s.snap_pool.Len()
            var ok := true
            s.snap_pool.Extend(alloc, bytes) else {
                ok = false
            }
            if ok {
                entry := InstalledSnapEntry(
                    checksum: checksum,
                    off: off,
                    len: bytes.Len(),
                    has_host_fns: has_host_fns,
                )
                s.snap_entries.Push(alloc, entry) else {
                    ok = false
                }
            }
            if ok {
                out_id = some(Trunc[u32](Cast[u64](s.snap_entries.Len())))
            }
        }
    }
    g.Unlock()
    return out_id
}

// Copies installed snapshot `snap_id` (1-based) into `out`, returning `some(has_host_fns)` if found.
SupervisorMailbox.CopySnapshot(&self, snap_id: u32, out: mut List[u8]): OutOfMemory!?bool {
    if snap_id == 0 {
        return none
    }
    idx := Cast[int](snap_id -% 1)
    var g := self.buf.Lock()
    var has_hf: ?bool = none
    if s := &g.Ref().hs {
        entries := s.snap_entries.Items()
        if idx >= 0 && idx < entries.Len() {
            e := entries[idx]
            pool := s.snap_pool.Items()
            if e.off >= 0 && e.len > 0 && e.off + e.len <= pool.Len() {
                out.Extend(pool[e.off..(e.off + e.len)]) else err {
                    g.Unlock()
                    fail err
                }
                has_hf = some(e.has_host_fns)
            }
        }
    }
    g.Unlock()
    return has_hf
}

SupervisorMailbox.TryPopCmd(&self, io: Io): ?SupervisorCmdSlot {
    for {
        // acquire; pairs with BumpCmd
        seq := self.cmd_seq.Load(atomic.Acquire)
        var g := self.buf.Lock()
        head := g.Ref().head
        if s := mut g.Mut().hs {
            qlen := s.queue.Len()
            if head < qlen {
                cmd := s.queue.Items()[head]
                next_head := head + 1
                if next_head >= qlen {
                    s.queue.Clear()
                    g.Mut().head = 0
                } else {
                    g.Mut().head = next_head
                }
                g.Unlock()
                return some(cmd)
            }
        }
        if g.Ref().shutdown {
            g.Unlock()
            return some(SupervisorCmdSlot(kind: SupCmdShutdown, req_id: 0, spawn: EmptySpawnReq, waiter_sig: 0))
        }
        g.Unlock()
        self.cmd_seq.Wait(io, seq) else { return none }
    }
}

SupervisorMailbox.SendSpawnWithEvalAndWait(&self, io: Io, req: SupervisorSpawnReq, eval_src: []u8): ?agents.AgentId {
    var g := self.buf.Lock()
    if g.Ref().shutdown {
        g.Unlock()
        return none
    }
    rid := g.Ref().next_req_id
    var full_req := req
    full_req.req_id = rid
    var pushed := false
    if s := mut g.Mut().hs {
        alloc := s.heap.Alloc()
        if eval_src.Len() > 0 {
            off := s.eval_pool.Len()
            s.eval_pool.Extend(alloc, eval_src) else {
                g.Unlock()
                return none
            }
            full_req.eval_off = off
            full_req.eval_len = eval_src.Len()
        }
        s.queue.Push(alloc, SupervisorCmdSlot(kind: SupCmdSpawn, req_id: rid, spawn: full_req, waiter_sig: 0)) else {
            g.Unlock()
            return none
        }
        pushed = true
    }
    if !pushed {
        g.Unlock()
        return none
    }
    g.Mut().next_req_id = rid +% 1
    g.Unlock()
    self.BumpCmd()

    for {
        // acquire; pairs with BumpReply
        seq := self.reply_seq.Load(atomic.Acquire)
        var rg := self.buf.Lock()
        if s := mut rg.Mut().hs {
            items := s.spawn_replies.ItemsMut()
            for k in 0..items.Len() {
                if items[k].req_id == rid {
                    ok := items[k].ok
                    aid := items[k].id
                    items[k] = EmptySpawnReplySlot
                    rg.Unlock()
                    if ok {
                        return some(aid)
                    }
                    return none
                }
            }
        }
        is_done := rg.Ref().done
        rg.Unlock()
        if is_done {
            return none
        }
        self.reply_seq.Wait(io, seq) else { return none }
    }
}

SupervisorMailbox.SendSpawnAndWait(&self, io: Io, req: SupervisorSpawnReq): ?agents.AgentId {
    var empty: [0]u8 = []
    return self.SendSpawnWithEvalAndWait(io, req, &empty)
}

SupervisorMailbox.AckSpawn(&self, req_id: u64, ok: bool, id: agents.AgentId) {
    var g := self.buf.Lock()
    if s := mut g.Mut().hs {
        alloc := s.heap.Alloc()
        items := s.spawn_replies.ItemsMut()
        var placed := false
        for k in 0..items.Len() {
            if items[k].req_id == 0 {
                items[k] = SpawnReplySlot(req_id: req_id, ok: ok, id: id)
                placed = true
                break
            }
        }
        if !placed {
            _ = s.spawn_replies.Push(alloc, SpawnReplySlot(req_id: req_id, ok: ok, id: id)) else {}
        }
    }
    g.Unlock()
    self.BumpReply()
}

SupervisorMailbox.QueryInt(&self, io: Io, kind: u32, sig: u64): ?(i_val: int, b_val: bool) {
    var g := self.buf.Lock()
    if g.Ref().shutdown {
        g.Unlock()
        return none
    }
    rid := g.Ref().next_req_id
    var pushed := false
    if s := mut g.Mut().hs {
        alloc := s.heap.Alloc()
        s.queue.Push(alloc, SupervisorCmdSlot(kind: kind, req_id: rid, spawn: EmptySpawnReq, waiter_sig: sig)) else {
            g.Unlock()
            return none
        }
        pushed = true
    }
    if !pushed {
        g.Unlock()
        return none
    }
    g.Mut().next_req_id = rid +% 1
    g.Unlock()
    self.BumpCmd()

    for {
        // acquire; pairs with BumpReply
        seq := self.reply_seq.Load(atomic.Acquire)
        var rg := self.buf.Lock()
        if s := mut rg.Mut().hs {
            items := s.query_replies.ItemsMut()
            for k in 0..items.Len() {
                if items[k].req_id == rid {
                    iv := items[k].i_val
                    bv := items[k].b_val
                    items[k] = EmptyQueryReplySlot
                    rg.Unlock()
                    return some((i_val: iv, b_val: bv))
                }
            }
        }
        is_done := rg.Ref().done
        rg.Unlock()
        if is_done {
            return none
        }
        self.reply_seq.Wait(io, seq) else { return none }
    }
}

SupervisorMailbox.AckQuery(&self, req_id: u64, i_val: int, b_val: bool) {
    var g := self.buf.Lock()
    if s := mut g.Mut().hs {
        alloc := s.heap.Alloc()
        items := s.query_replies.ItemsMut()
        var placed := false
        for k in 0..items.Len() {
            if items[k].req_id == 0 {
                items[k] = QueryReplySlot(req_id: req_id, i_val: i_val, b_val: b_val)
                placed = true
                break
            }
        }
        if !placed {
            _ = s.query_replies.Push(alloc, QueryReplySlot(req_id: req_id, i_val: i_val, b_val: b_val)) else {}
        }
    }
    g.Unlock()
    self.BumpReply()
}

const MaxStartGates: int = 16
const StartGateFree: u32 = 0
const StartGateArmed: u32 = 1
const StartGateEntered: u32 = 2
const StartGateReleased: u32 = 3

linear struct PendingStartHeap {
    heap: &agents.ProcessHeap
    cfg: HeapList[ClusterInitCfg]
    host_fns: HeapList[HostFnBinding]
}

linear struct PendingStartSlot {
    hs: ?PendingStartHeap
}

NewEmptyPendingStartSpin(h_opt: ?&agents.ProcessHeap): atomic.Spin[PendingStartSlot] {
    hs := if h := h_opt {
        some(PendingStartHeap(
            heap: h,
            cfg: HeapList[ClusterInitCfg].New(h.Alloc()),
            host_fns: HeapList[HostFnBinding].New(h.Alloc()),
        ))
    } else {
        none
    }
    return atomic.Spin[PendingStartSlot].New(PendingStartSlot(hs: hs))
}

FreePendingStartSpin(s: atomic.Spin[PendingStartSlot]) {
    PendingStartSlot(hs) := s.Into()
    if p := hs {
        PendingStartHeap(heap, cfg, host_fns) := p
        cfg.Free(heap.Alloc())
        host_fns.Free(heap.Alloc())
    }
}

const EmptyInitCfg: ClusterInitCfg = ClusterInitCfg(
    c_id: 0,
    preset: ClusterPreset.Compact,
    lockdown: false,
    tier_mode: TierMode.Default,
    spectre_index_mask: false,
    backstop: false,
    frame_loop: ray_gen.RunFrame,
    use_env_ray: true,
    regex_limit: 0,
    features: cpu.FeatureSet.Baseline,
    checks: NoChecks,
    coverage: 0,
    shared_memory: false,
    atomics_hooks: DefaultAtomicsHooks(),
    publish_hooks: cx.NoPublishHooks,
    interrupt_hooks: trusted.NoInterruptHooks,
    agents_module: false,
    experimental_structs: false,
    proposals: 0,
    mutex_policy: MutexPolicy.Barging,
    image_region_size: 0,
    trusted_space_size: 0,
    boot_secret: hash.Secret(k0: 0, k1: 0),
    jsx: EmptyOwnedJsxOptions,
    velox_schema_lowering: false,
    nursery_blocks: 0,
    freeze_intrinsics: false,
    replay_hooks: none,
)

const ClusterSlotPending: u32 = 0xFFFF_FFFE

linear view struct ClusterRegistrySlot {
    cluster_id: atomic.Atomic[u32]
    sweeping: atomic.Atomic[u32]
    reg: agents.AgentRegistry
    inboxes: ?agents.AgentInboxBank
}

ClusterRegistrySlot.Close(self) {
    ClusterRegistrySlot(cluster_id: _, sweeping: _, reg, inboxes) := self
    reg.Close()
    if ib := inboxes {
        ib.Close()
    }
}

/// Heap-backed packet wrapper for `mpsc.Queue` transfer.
linear view struct BridgePacket {
    bytes: HeapList[u8]
    heap: &agents.ProcessHeap
}

DropBridgePacket(p: BridgePacket) {
    BridgePacket(bytes, heap) := p
    bytes.Free(heap.Alloc())
}

/// Lock-free request/reply channel pair for one `SpawnEvalFull` / `AgentBridge` session.
linear view struct BridgePipe {
    heap: &agents.ProcessHeap
    req_q: mpsc.Queue[BridgePacket]
    rep_q: mpsc.Queue[BridgePacket]
    req_seq: atomic.Atomic[u32]
    rep_seq: atomic.Atomic[u32]
    closed: atomic.Atomic[u32]
}

BridgePipe.New(h: &agents.ProcessHeap): OutOfMemory!BridgePipe {
    var rq := try mpsc.Queue[BridgePacket].New(h)
    onerr rq.CloseEach(DropBridgePacket)
    var pq := try mpsc.Queue[BridgePacket].New(h)
    return BridgePipe(
        heap: h,
        req_q: rq,
        rep_q: pq,
        req_seq: atomic.Atomic[u32].New(0),
        rep_seq: atomic.Atomic[u32].New(0),
        closed: atomic.Atomic[u32].New(0),
    )
}

BridgePipe.Reset(&self, alloc: &Alloc) {
    // release; pairs with Acquire loads in RecvReq/RecvRep
    self.closed.Store(0, atomic.Release)
    for {
        match self.req_q.Pop() {
            .Item(val: p) {
                BridgePacket(bytes, heap: _) := p
                bytes.Free(alloc)
            }
            .InProgress { atomic.Pause() }
            .Empty { break }
        }
    }
    for {
        match self.rep_q.Pop() {
            .Item(val: p) {
                BridgePacket(bytes, heap: _) := p
                bytes.Free(alloc)
            }
            .InProgress { atomic.Pause() }
            .Empty { break }
        }
    }
}

BridgePipe.SignalClose(&self) {
    // release; pairs with Acquire loads in SendReq/RecvReq/SendRep/RecvRep
    self.closed.Store(1, atomic.Release)
    // acq_rel; pairs with Acquire load in RecvReq
    _ = self.req_seq.FetchAdd(1, atomic.AcqRel)
    self.req_seq.Wake(true)
    // acq_rel; pairs with Acquire load in RecvRep
    _ = self.rep_seq.FetchAdd(1, atomic.AcqRel)
    self.rep_seq.Wake(true)
}

BridgePipe.SendReq(&self, pkt: HeapList[u8]): bool {
    // acquire; pairs with Release store in SignalClose/Reset
    if self.closed.Load(atomic.Acquire) != 0 {
        pkt.Free(self.heap.Alloc())
        return false
    }
    var p := BridgePacket(bytes: pkt, heap: self.heap)
    self.req_q.Push(p) else {
        DropBridgePacket(p)
        return false
    }
    // acq_rel; pairs with Acquire load in RecvReq
    _ = self.req_seq.FetchAdd(1, atomic.AcqRel)
    self.req_seq.Wake(true)
    return true
}

BridgePipe.RecvReq(&self, io: Io): ?HeapList[u8] {
    for {
        // acquire; pairs with AcqRel FetchAdd in SendReq
        seq := self.req_seq.Load(atomic.Acquire)
        match self.req_q.Pop() {
            .Item(val: p) {
                BridgePacket(bytes, heap: _) := p
                return some(bytes)
            }
            .InProgress {
                atomic.Pause()
                continue
            }
            .Empty {}
        }
        // acquire; pairs with Release store in SignalClose
        if self.closed.Load(atomic.Acquire) != 0 {
            return none
        }
        self.req_seq.Wait(io, seq) else { return none }
    }
}

BridgePipe.SendRep(&self, pkt: HeapList[u8]): bool {
    // acquire; pairs with Release store in SignalClose/Reset
    if self.closed.Load(atomic.Acquire) != 0 {
        pkt.Free(self.heap.Alloc())
        return false
    }
    var p := BridgePacket(bytes: pkt, heap: self.heap)
    self.rep_q.Push(p) else {
        DropBridgePacket(p)
        return false
    }
    // acq_rel; pairs with Acquire load in RecvRep
    _ = self.rep_seq.FetchAdd(1, atomic.AcqRel)
    self.rep_seq.Wake(true)
    return true
}

BridgePipe.RecvRep(&self, io: Io): ?HeapList[u8] {
    for {
        // acquire; pairs with AcqRel FetchAdd in SendRep
        seq := self.rep_seq.Load(atomic.Acquire)
        match self.rep_q.Pop() {
            .Item(val: p) {
                BridgePacket(bytes, heap: _) := p
                return some(bytes)
            }
            .InProgress {
                atomic.Pause()
                continue
            }
            .Empty {}
        }
        // acquire; pairs with Release store in SignalClose
        if self.closed.Load(atomic.Acquire) != 0 {
            return none
        }
        self.rep_seq.Wait(io, seq) else { return none }
    }
}

BridgePipe.Close(self) {
    BridgePipe(heap: _, req_q, rep_q, req_seq: _, rep_seq: _, closed: _) := self
    req_q.CloseEach(DropBridgePacket)
    rep_q.CloseEach(DropBridgePacket)
}

linear view struct BridgePipeBank {
    heap: &agents.ProcessHeap
    pipes: HeapList[BridgePipe]
}

BridgePipeBank.New(h: &agents.ProcessHeap): OutOfMemory!BridgePipeBank from h {
    alloc := h.Alloc()
    var hp_list := HeapList[BridgePipe].New(alloc)
    total := MaxEngineClusters * MaxBridgeSlots
    for _ in 0..total {
        var bp := BridgePipe.New(h) else err {
            ClosePipes(hp_list, alloc)
            fail err
        }
        hp_list.Push(alloc, bp) else err {
            bp.Close()
            ClosePipes(hp_list, alloc)
            fail err
        }
    }
    return BridgePipeBank(heap: h, pipes: hp_list)
}

BridgePipeBank.Close(self) {
    BridgePipeBank(heap, pipes) := self
    ClosePipes(pipes, heap.Alloc())
}
