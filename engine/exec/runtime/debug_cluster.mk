// Why: cluster-wide debugging coordinates per-function DebugCopy patching, quickening
// exclusion, statement stepping, and clean bytecode export across agents.
// What: ClusterDebugState (with breakpoint, flood, and flush methods), ExportCleanImage,
// BuildCleanCacheEntry, and VerifyCacheEntryClean.
// How: keeps a function's DebugCopy active while any agent holds a break, rolls back
// step-flooding on OOM, and exports verified base bytecode without Break or quickened ops.

import oct_front.lumen
import oct_front.lumen.cache
import oct_front.prism
import oct_front.spectrum.ops
import oct_heap.trusted

// Per-function quickened bytecode slot stored alongside cluster debug copies for budget/flush testing.
view struct QuickenedSlot {
    active: bool
    fn_index: u32
    bytes: List[u8]
}

QuickenedSlot.ResetFrom(mut self, fn_index: u32, code: []u8): OutOfMemory!void {
    self.active = true
    self.fn_index = fn_index
    self.bytes.Clear()
    for b in code {
        try self.bytes.Push(b)
    }
}

/// Cluster-wide debug copy registry and tier/flush coordinator.
/// Tracks active `DebugCopy` records, quickened copies, `TierStep` state, and `"no-debug"` assumption validity.
export view struct ClusterDebugState {
    a: &Arena
    copies: List[DebugCopy]
    quickened: List[QuickenedSlot]
    tier_steps: Map[u32, u8]
    debug_epoch: u64
    flush_count: u32
    skipped_flush_count: u32
}

/// Creates an empty `ClusterDebugState` backed by arena `a`.
export ClusterDebugState.New(a: &Arena): ClusterDebugState from a {
    return ClusterDebugState(
        a: a,
        copies: List[DebugCopy].New(a),
        quickened: List[QuickenedSlot].New(a),
        tier_steps: Map[u32, u8].New(a),
        debug_epoch: 0,
        flush_count: 0,
        skipped_flush_count: 0,
    )
}

/// Returns the backing arena of this cluster debug state.
export ClusterDebugState.AllocArena(&self): &Arena from self {
    return self.a
}

TierStepToU8(s: TierStep): u8 {
    return match s {
        TierStep.Cold { 0 }
        TierStep.Counting { 1 }
        TierStep.Table { 2 }
        TierStep.Quickened { 3 }
        TierStep.Debug { 4 }
    }
}

U8ToTierStep(b: u8): TierStep {
    return match b {
        1 { TierStep.Counting }
        2 { TierStep.Table }
        3 { TierStep.Quickened }
        4 { TierStep.Debug }
        _ { TierStep.Cold }
    }
}

// Finds index of active DebugCopy for `fn_index`, or -1.
ClusterDebugState.FindCopyIndex(&self, fn_index: u32): int {
    items := self.copies.Items()
    for i in 0..items.Len() {
        if items[i].active && items[i].fn_index == fn_index {
            return i
        }
    }
    return -1
}

// Finds index of active QuickenedSlot for `fn_index`, or -1.
ClusterDebugState.FindQuickIndex(&self, fn_index: u32): int {
    items := self.quickened.Items()
    for i in 0..items.Len() {
        if items[i].active && items[i].fn_index == fn_index {
            return i
        }
    }
    return -1
}

/// Returns true iff `fn_index` currently has an active published `DebugCopy`.
export ClusterDebugState.HasDebugCopy(&self, fn_index: u32): bool {
    return self.FindCopyIndex(fn_index) >= 0
}

/// Returns true iff `fn_index` currently satisfies the JIT `"no-debug"` assumption.
/// Setting a breakpoint invalidates `"no-debug"`; removing the last breakpoint restores it.
export ClusterDebugState.NoDebugValid(&self, fn_index: u32): bool {
    return !self.HasDebugCopy(fn_index)
}

/// Monotonic invalidation epoch incremented whenever a debug copy is published or retired.
export ClusterDebugState.DebugEpoch(&self): u64 {
    return self.debug_epoch
}

/// Looks up the side-table entry at `(fn_index, pc)` from `fn_index`'s active `DebugCopy`, if any.
export ClusterDebugState.LookupOpcode(&self, fn_index: u32, pc: u32): ?DebugSideEntry {
    idx := self.FindCopyIndex(fn_index)
    if idx < 0 {
        return none
    }
    return self.copies.Items()[idx].LookupOpcode(pc)
}

/// Returns the active bytecode slice for `fn_index` in execution priority:
/// active `DebugCopy` > published quickened copy > `base_code`.
export ClusterDebugState.ActiveCode(&self, fn_index: u32, base_code: []u8): []u8 from self, base_code {
    d_idx := self.FindCopyIndex(fn_index)
    if d_idx >= 0 {
        return self.copies.Items()[d_idx].Bytes()
    }
    q_idx := self.FindQuickIndex(fn_index)
    if q_idx >= 0 {
        return self.quickened.Items()[q_idx].bytes.Items()
    }
    return base_code
}

/// Returns the active patched `DebugCopy` bytecode slice for `fn_index`, or `none` if none is active.
export ClusterDebugState.DebugCopyBytes(&self, fn_index: u32): ?[]u8 from self {
    d_idx := self.FindCopyIndex(fn_index)
    if d_idx < 0 {
        return none
    }
    return some(self.copies.Items()[d_idx].Bytes())
}

/// Publishes a quickened copy for `fn_index` unless `fn_index` currently has an active `DebugCopy`
/// (the quickener leaves functions with a debug copy alone).
/// Returns `true` when published, `false` when skipped due to an active debug copy.
export ClusterDebugState.PublishQuickenedCopy(mut self, fn_index: u32, quick_code: []u8): OutOfMemory!bool {
    if self.HasDebugCopy(fn_index) {
        return false
    }
    q_idx := self.FindQuickIndex(fn_index)
    if q_idx >= 0 {
        try self.quickened.ItemsMut()[q_idx].ResetFrom(fn_index, quick_code)
    } else {
        var placed := false
        items := self.quickened.ItemsMut()
        for i in 0..items.Len() {
            if !items[i].active {
                try items[i].ResetFrom(fn_index, quick_code)
                placed = true
                break
            }
        }
        if !placed {
            var buf := List[u8].New(self.a)
            for b in quick_code {
                try buf.Push(b)
            }
            try self.quickened.Push(QuickenedSlot(active: true, fn_index: fn_index, bytes: buf))
        }
    }
    try self.tier_steps.Set(fn_index, TierStepToU8(TierStep.Quickened))
    return true
}

/// Returns true iff `fn_index` currently holds a published quickened copy.
export ClusterDebugState.HasQuickenedCopy(&self, fn_index: u32): bool {
    return self.FindQuickIndex(fn_index) >= 0
}

// Ensures an active DebugCopy exists for `fn_index`, creating one from the current quickened or base code.
ClusterDebugState.EnsureDebugCopy(mut self, fn_index: u32, base_code: []u8): DebugError!int {
    existing := self.FindCopyIndex(fn_index)
    if existing >= 0 {
        return existing
    }
    q_idx := self.FindQuickIndex(fn_index)
    seed := if q_idx >= 0 { self.quickened.Items()[q_idx].bytes.Items() } else { base_code }
    if seed.Len() == 0 {
        fail BadDebugCopy
    }
    items := self.copies.ItemsMut()
    for i in 0..items.Len() {
        if !items[i].active {
            try items[i].ResetFrom(fn_index, seed)
            self.debug_epoch += 1
            return i
        }
    }
    dc := try DebugCopy.New(self.a, fn_index, seed)
    try self.copies.Push(dc)
    self.debug_epoch += 1
    return self.copies.Len() - 1
}

/// Sets a breakpoint for `agent` at `(fn_index, pc)`, creating and publishing a `DebugCopy` if none is
/// active yet and preserving any quickened opcode in the side table.
/// Idempotent if `agent` already holds a breakpoint at `(fn_index, pc)`.
export ClusterDebugState.SetBreakpoint(
    mut self,
    agent: mut AgentDebugState,
    fn_index: u32,
    base_code: []u8,
    pc: u32,
): DebugError!void {
    if agent.HasBreakpoint(fn_index, pc) {
        return
    }
    had_copy := self.HasDebugCopy(fn_index)
    slot := try self.EnsureDebugCopy(fn_index, base_code)
    self.copies.ItemsMut()[slot].AddBreak(base_code, pc) else err {
        if !had_copy && self.copies.Items()[slot].side_table.Len() == 0 {
            self.copies.ItemsMut()[slot].active = false
            self.debug_epoch += 1
        }
        fail err
    }
    agent.breakpoints.Push(AgentBreakpoint(fn_index: fn_index, pc: pc)) else err {
        if self.copies.ItemsMut()[slot].RemoveBreak(pc) {
            self.debug_epoch += 1
        }
        fail err
    }
}

/// Resolves 1-based `(line, col)` against `rec_positions`, `src`, `lines`, and `base_code` and sets the
/// breakpoint on `agent` + `self`.
export ClusterDebugState.SetBreakpointAtLocation(
    mut self,
    agent: mut AgentDebugState,
    fn_index: u32,
    base_code: []u8,
    rec_positions: []lumen.SourceMapEntry,
    src: &prism.Source,
    lines: &prism.LineTable,
    line: u32,
    col: u32,
): DebugError!BreakLocation {
    active := self.ActiveCode(fn_index, base_code)
    loc := try ResolveBreakLocation(rec_positions, active, src, lines, line, col)
    try self.SetBreakpoint(agent, fn_index, base_code, loc.pc)
    return loc
}

/// Removes `agent`'s breakpoint at `(fn_index, pc)`. If that was the last breakpoint on `fn_index` across
/// all agents, retires the `DebugCopy` so execution returns to the restored original bytecode array.
/// Returns `true` iff removing this breakpoint retired the function's `DebugCopy`.
export ClusterDebugState.RemoveBreakpoint(
    mut self,
    agent: mut AgentDebugState,
    fn_index: u32,
    pc: u32,
): bool {
    bps := agent.breakpoints.ItemsMut()
    var bp_idx := -1
    for i in 0..bps.Len() {
        if bps[i].fn_index == fn_index && bps[i].pc == pc {
            bp_idx = i
            break
        }
    }
    if bp_idx < 0 {
        return false
    }
    last_bp := agent.breakpoints.Len() - 1
    if bp_idx != last_bp {
        agent.breakpoints.ItemsMut()[bp_idx] = agent.breakpoints.Items()[last_bp]
    }
    _ = agent.breakpoints.Pop()
    c_idx := self.FindCopyIndex(fn_index)
    if c_idx < 0 {
        return false
    }
    retired := self.copies.ItemsMut()[c_idx].RemoveBreak(pc)
    if retired {
        self.debug_epoch += 1
    }
    return retired
}

/// Removes every breakpoint owned by `agent`, preserving breakpoints and debug copies held by other agents
/// and restoring original bytecode for functions whose last breakpoint belonged to `agent`.
export ClusterDebugState.ClearAgentBreakpoints(mut self, agent: mut AgentDebugState): u32 {
    var retired_count: u32 = 0
    for agent.breakpoints.Len() > 0 {
        bp := agent.breakpoints.Items()[agent.breakpoints.Len() - 1]
        if self.RemoveBreakpoint(agent, bp.fn_index, bp.pc) {
            retired_count += 1
        }
    }
    return retired_count
}

// Rolls back any one-shot step breaks pushed into `agent.step_breaks[keep_len..]` on mid-flood OOM or decode error,
// retiring any newly created `DebugCopy` that has zero remaining breaks.
ClusterDebugState.RollbackStepBreaks(mut self, agent: mut AgentDebugState, keep_len: int, fn_index: u32, had_copy: bool) {
    for agent.step_breaks.Len() > keep_len {
        sb := agent.step_breaks.Items()[agent.step_breaks.Len() - 1]
        _ = agent.step_breaks.Pop()
        c_idx := self.FindCopyIndex(sb.fn_index)
        if c_idx >= 0 {
            if self.copies.ItemsMut()[c_idx].RemoveBreak(sb.pc) {
                self.debug_epoch += 1
            }
        }
    }
    if !had_copy {
        c_idx := self.FindCopyIndex(fn_index)
        if c_idx >= 0 && self.copies.Items()[c_idx].side_table.Len() == 0 {
            self.copies.ItemsMut()[c_idx].active = false
            self.debug_epoch += 1
        }
    }
}

/// Floods `fn_index`'s debug copy with one-shot `Op.Break`s for `agent` at every statement start
/// (`SourceMapEntry.is_stmt`) with `pc >= min_pc`.
/// Preserves `Wide`/`ExtraWide` prefixes, quickened side-table opcodes, and existing user breakpoints.
/// Rolls back all newly armed step breaks cleanly on OOM or error.
/// Idempotent per `(fn_index, pc)` within `agent.step_breaks`; returns number of newly armed sites.
export ClusterDebugState.FloodStatements(
    mut self,
    agent: mut AgentDebugState,
    fn_index: u32,
    img_bytes: []u8,
    min_pc: u32,
): DebugError!u32 {
    base_code := CodeSectionOf(img_bytes) else {
        fail BadDebugCopy
    }
    pos_sec := PositionsSectionOf(img_bytes) else {
        fail BadDebugCopy
    }
    var sc := self.a.Sub() else {
        fail OutOfMemory
    }
    defer sc.Free()
    entries := try lumen.DecodeSourceMap(&sc, pos_sec)
    keep_len := agent.step_breaks.Len()
    had_copy := self.HasDebugCopy(fn_index)
    var added: u32 = 0
    for e in entries.Items() {
        if !e.is_stmt || e.pc < min_pc {
            continue
        }
        if agent.HasStepBreak(fn_index, e.pc) {
            continue
        }
        slot := self.EnsureDebugCopy(fn_index, base_code) else err {
            self.RollbackStepBreaks(agent, keep_len, fn_index, had_copy)
            fail err
        }
        self.copies.ItemsMut()[slot].AddBreak(base_code, e.pc) else err {
            self.RollbackStepBreaks(agent, keep_len, fn_index, had_copy)
            fail err
        }
        agent.step_breaks.Push(AgentBreakpoint(fn_index: fn_index, pc: e.pc)) else err {
            if self.copies.ItemsMut()[slot].RemoveBreak(e.pc) {
                self.debug_epoch += 1
            }
            self.RollbackStepBreaks(agent, keep_len, fn_index, had_copy)
            fail err
        }
        added += 1
    }
    return added
}

/// Scans `fn_index`'s base bytecode for `Op.Debugger` statements and patches each with `Op.Break`
/// (saving `Op.Debugger` as `orig_opcode` in the side table) so `debugger;` pauses cleanly while a
/// debugger session is active, with zero cost when not debugging.
export ClusterDebugState.PatchDebuggerStatements(
    mut self,
    agent: mut AgentDebugState,
    fn_index: u32,
    img_bytes: []u8,
): u32 {
    base_code := CodeSectionOf(img_bytes) else {
        return 0
    }
    var pc: u32 = 0
    end_pc := Trunc[u32](base_code.Len())
    var patched: u32 = 0
    for pc < end_pc {
        ins := lumen.DecodeInstruction(base_code, pc) else {
            break
        }
        if ins.len == 0 {
            break
        }
        if ins.op == ops.Op.Debugger {
            if !agent.HasBreakpoint(fn_index, pc) {
                self.SetBreakpoint(agent, fn_index, base_code, pc) else {
                    break
                }
                patched = patched +% 1
            }
        }
        pc = pc +% ins.len
    }
    return patched
}

/// Removes all one-shot step `Op.Break`s owned by `agent` and clears its step state, preserving all
/// explicit user breakpoints on the same functions.
/// Returns the number of `DebugCopy` records retired by this cleanup.
export ClusterDebugState.ClearAgentStepBreaks(mut self, agent: mut AgentDebugState): u32 {
    var retired_count: u32 = 0
    for agent.step_breaks.Len() > 0 {
        sb := agent.step_breaks.Items()[agent.step_breaks.Len() - 1]
        _ = agent.step_breaks.Pop()
        c_idx := self.FindCopyIndex(sb.fn_index)
        if c_idx >= 0 {
            if self.copies.ItemsMut()[c_idx].RemoveBreak(sb.pc) {
                self.debug_epoch += 1
                retired_count += 1
            }
        }
    }
    agent.ClearStepState()
    return retired_count
}

/// Returns true iff `fn_index` may be flushed under `flush-all`.
/// A function with an active debug copy is NOT flushed.
export ClusterDebugState.CanFlush(&self, fn_index: u32): bool {
    return !self.HasDebugCopy(fn_index)
}

/// Performs `flush-all` over `fn_indices`: drops quickened copies and resets
/// tier state to `Cold` for functions with no active debug copy, while skipping every function with a `DebugCopy`
/// (preserving its debug copy, breakpoints, and `TierStep.Debug`). Returns number of functions flushed.
export ClusterDebugState.FlushAll(
    mut self,
    fn_indices: []u32,
    flushed_out: mut List[u32],
    skipped_out: mut List[u32],
): OutOfMemory!u32 {
    var flushed: u32 = 0
    for fn_index in fn_indices {
        if !self.CanFlush(fn_index) {
            self.skipped_flush_count += 1
            try skipped_out.Push(fn_index)
            continue
        }
        q_idx := self.FindQuickIndex(fn_index)
        if q_idx >= 0 {
            self.quickened.ItemsMut()[q_idx].active = false
            self.quickened.ItemsMut()[q_idx].bytes.Clear()
        }
        try self.tier_steps.Set(fn_index, TierStepToU8(TierStep.Cold))
        self.flush_count += 1
        flushed += 1
        try flushed_out.Push(fn_index)
    }
    return flushed
}

/// Total flushes performed and skipped under `FlushAll` (observability for `LB12` tests).
export ClusterDebugState.FlushStats(&self): (flushed: u32, skipped: u32) {
    return (flushed: self.flush_count, skipped: self.skipped_flush_count)
}

impl TierRequests for ClusterDebugState {
    StepOf(&self, fn_index: u32): TierStep {
        if self.HasDebugCopy(fn_index) {
            return TierStep.Debug
        }
        if raw := self.tier_steps.Get(&fn_index) {
            return U8ToTierStep(*raw)
        }
        return TierStep.Cold
    }

    Advance(mut self, fn_index: u32, next: TierStep) {
        if self.HasDebugCopy(fn_index) {
            return
        }
        self.tier_steps.Set(fn_index, TierStepToU8(next)) else {}
    }
}

/// Re-exports a verified base image from `ct` for snapshot / bytecode-cache persistence,
/// verifying that neither `Op.Break` nor quickened opcodes appear anywhere in its bytecode
/// stream—even when `fn_index` currently has an active `DebugCopy` or quickened copy.
export ExportCleanImage(a: &Arena, ct: &trusted.CodeTable, fn_index: u32): DebugError![]u8 from a {
    img := ct.States().Verified(fn_index) else {
        fail BadDebugCopy
    }
    bytes := img.Bytes()
    code_sec := CodeSectionOf(bytes) else {
        fail BadDebugCopy
    }
    if !VerifyCleanCode(code_sec) {
        fail BadDebugCopy
    }
    rec := try lumen.ReadImage(a, bytes)
    return try lumen.WriteImage(a, &rec)
}

// RecordSink adapter used to verify loaded `LUMN` cache entries contain zero `Op.Break` / quickened opcodes.
view struct CleanVerifySink {
    next_idx: u32
    saw_dirty: bool
}

impl lumen.RecordSink for CleanVerifySink {
    Make(mut self, rec: &lumen.CodeRecord): lumen.LumenError!u32 {
        if !VerifyCleanCode(rec.code.Items()) {
            self.saw_dirty = true
        }
        idx := self.next_idx
        self.next_idx += 1
        return idx
    }
}

/// Builds a sealed `LUMN` bytecode-cache entry from the verified base images in `ct` for `fn_indices`
/// (children before `root_fn_index`, matching `cache.EntryWriter`).
/// Guarantees no `Op.Break` or quickened opcode is written even while debug/quickened copies are active.
export BuildCleanCacheEntry(
    a: &Arena,
    ct: &trusted.CodeTable,
    fn_indices: []u32,
    root_fn_index: u32,
    key: &cache.Key,
    build: &cache.BuildId,
): DebugError![]u8 from a {
    var sink := CleanVerifySink(next_idx: 0, saw_dirty: false)
    var writer := try cache.EntryWriter[CleanVerifySink].New(a, sink)
    var idx_to_ord := Map[u32, u32].New(a)
    for fn_index in fn_indices {
        img := ct.States().Verified(fn_index) else {
            fail BadDebugCopy
        }
        code_sec := CodeSectionOf(img.Bytes()) else {
            fail BadDebugCopy
        }
        if !VerifyCleanCode(code_sec) {
            fail BadDebugCopy
        }
        var rec := try lumen.ReadImage(a, img.Bytes())
        // Map any parent CodeTable Function constants to this cache entry's clean sink indices.
        var entries := rec.consts.entries.ItemsMut()
        for j in 0..entries.Len() {
            if entries[j].tag == lumen.ConstTag.Function {
                mapped := idx_to_ord.Get(&entries[j].u32_a) else {
                    fail BadDebugCopy
                }
                entries[j].u32_a = *mapped
            }
        }
        sink_idx := try writer.Make(&rec)
        try idx_to_ord.Set(fn_index, sink_idx)
    }
    root_mapped := idx_to_ord.Get(&root_fn_index) else {
        fail BadDebugCopy
    }
    sealed := writer.Seal(*root_mapped, key, build)
    if sealed.inner.saw_dirty {
        fail BadDebugCopy
    }
    entry := sealed.entry else {
        fail BadDebugCopy
    }
    return entry
}

/// Loads and validates a `LUMN` cache entry under `key` and `build`, returning `true` iff the entry
/// is intact and every contained function's bytecode passes `VerifyCleanCode` (zero `Break`/quickened ops).
export VerifyCacheEntryClean(a: &Arena, entry: []u8, key: &cache.Key, build: &cache.BuildId): bool {
    var sink := CleanVerifySink(next_idx: 0, saw_dirty: false)
    loaded := cache.Load[CleanVerifySink](a, entry, key, build, mut sink) else {
        return false
    }
    if loaded.IsNone() || sink.saw_dirty {
        return false
    }
    return true
}
