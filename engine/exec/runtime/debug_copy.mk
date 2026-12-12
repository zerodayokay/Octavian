// Why: debugger breakpoints and stepping patch bytecode without mutating shared base
// images or corrupting Wide/ExtraWide prefix bytes and quickened opcodes.
// What: DebugError, DebugSideEntry, BreakLocation, AgentBreakpoint, BreakHit, DebugCopy,
// StepMode, AgentDebugState, ResolveBreakLocation, OpcodeOffsetAt, and VerifyCleanCode.
// How: replaces target opcode bytes after any prefix with Op.Break while saving original
// opcodes in a side table, and tracks per-agent step modes and C-frame deferred hits.

import oct_front.lumen
import oct_front.prism
import oct_front.spectrum.ops

/// Failure resolving a breakpoint source location into a valid bytecode offset.
export error BadDebugLocation

/// Failure creating, patching, or validating a debug bytecode copy or clean export.
export error BadDebugCopy

/// Unified error type for debug copy and breakpoint operations.
export type DebugError = BadDebugLocation | BadDebugCopy | lumen.LumenError | OutOfMemory

/// One patched instruction site in a function's `DebugCopy` side table.
export struct DebugSideEntry {
    /// Start byte offset of the instruction (prefix byte if Wide/ExtraWide, else opcode byte).
    export pc: u32
    /// Byte offset of the opcode byte itself (`pc + 1` when prefixed, else `pc`).
    export opcode_off: u32
    /// Original opcode byte replaced by `Op.Break` (base 0x00..0xBF or quickened 0xC0..0xFD).
    export orig_opcode: u8
    /// Number of distinct agent breakpoints currently sharing this `(fn_index, pc)` site.
    export ref_count: u32
}

/// Resolved source + bytecode breakpoint location produced from `(line, col)`.
export struct BreakLocation {
    /// Start byte offset of the resolved bytecode instruction.
    export pc: u32
    /// Byte offset in the owning `prism.Source` matched from the source map.
    export source_pos: u32
    /// 1-based line number of the resolved location.
    export line: u32
    /// 1-based UTF-16 column of the resolved location.
    export col: u32
    /// Byte offset of the opcode byte (`pc` or `pc + 1` after Wide/ExtraWide prefix).
    export opcode_off: u32
}

/// Per-agent breakpoint entry (by function entry index and instruction-start bytecode offset).
export struct AgentBreakpoint {
    /// Target function entry index in `CodeTable`.
    export fn_index: u32
    /// Target instruction-start bytecode offset (`pc`).
    export pc: u32
}

/// Recorded hit of a breakpoint or single-step target in an agent.
export struct BreakHit {
    /// Function entry index where `Op.Break` executed.
    export fn_index: u32
    /// Instruction-start bytecode offset where `Op.Break` executed.
    export pc: u32
    /// Original side-table opcode byte replaced by `Op.Break`.
    export orig_opcode: u8
    /// True when the pause was deferred because a C frame was live on the stack.
    export deferred: bool
}

/// Returns the opcode byte offset for an instruction starting at `pc` in `code`,
/// strictly after any `PrefixWide` (`0xFE`) or `PrefixExtraWide` (`0xFF`) prefix.
/// Rejects out-of-range offsets and double prefixes without panicking (G1).
export OpcodeOffsetAt(code: []u8, pc: u32): BadDebugLocation!u32 {
    n := code.Len()
    pos := Cast[int](pc)
    if pos < 0 || pos >= n {
        fail BadDebugLocation
    }
    first := code[pos]
    var op_pos := pos
    if first == lumen.PrefixWide || first == lumen.PrefixExtraWide {
        op_pos = pos + 1
    }
    if op_pos >= n {
        fail BadDebugLocation
    }
    op_byte := code[op_pos]
    if op_byte == lumen.PrefixWide || op_byte == lumen.PrefixExtraWide {
        fail BadDebugLocation
    }
    return Trunc[u32](op_pos)
}

/// Returns true iff `op_byte` is a quickened bytecode opcode (`0xC0..0xFD`).
export IsQuickenedOpcode(op_byte: u8): bool {
    return op_byte >= lumen.QuickenOpcodeMin && op_byte <= lumen.QuickenOpcodeMax
}

/// Converts 1-based `(line, col)` in UTF-16 units into a byte offset inside `src`.
export LineColToSourceOffset(src: &prism.Source, lines: &prism.LineTable, line: u32, col: u32): BadDebugLocation!u32 {
    if line == 0 || col == 0 {
        fail BadDebugLocation
    }
    line0 := Cast[int](line - 1)
    line_count := lines.LineCount()
    if line0 < 0 || line0 >= line_count {
        fail BadDebugLocation
    }
    ent := lines.entries[line0]
    line_start := Cast[int](ent.start)
    line_end := if line0 + 1 < line_count { Cast[int](lines.entries[line0 + 1].start) } else { src.bytes.Len() }
    want_units := col - 1
    if ent.is_ascii {
        var pos := line_start + Cast[int](want_units)
        if pos > line_end {
            pos = line_end
        }
        return Trunc[u32](pos)
    }
    var pos := line_start
    var units: u32 = 0
    for units < want_units && pos < line_end {
        if prism.LineTerminatorLenAt(src.bytes, pos) > 0 {
            break
        }
        dec := prism.DecodeWtf8At(src.bytes, pos)
        if dec.n <= 0 {
            break
        }
        u := if dec.cp >= 0x10000 { u32(2) } else { u32(1) }
        if units + u > want_units {
            break
        }
        units += u
        pos += dec.n
    }
    return Trunc[u32](pos)
}

// Selects the best breakable source-map entry for `(line, target_pos)`:
// prefers statement-start entries (`is_stmt`), matching on `line` at or after `target_pos` first,
// otherwise the earliest entry on `line`, otherwise sliding forward to the next entry >= `target_pos`.
PickSourceMapEntry(
    entries: []lumen.SourceMapEntry,
    src: &prism.Source,
    lines: &prism.LineTable,
    line: u32,
    target_pos: u32,
    only_stmt: bool,
): ?lumen.SourceMapEntry {
    var best_on_line_after: ?lumen.SourceMapEntry = none
    var best_on_line_any: ?lumen.SourceMapEntry = none
    var best_after: ?lumen.SourceMapEntry = none
    for e in entries {
        if only_stmt && !e.is_stmt {
            continue
        }
        lc := lines.Lookup(src.bytes, e.source_pos)
        if lc.line == line {
            if e.source_pos >= target_pos {
                if cur := best_on_line_after {
                    if e.source_pos < cur.source_pos {
                        best_on_line_after = some(e)
                    }
                } else {
                    best_on_line_after = some(e)
                }
            }
            if cur_any := best_on_line_any {
                if e.source_pos < cur_any.source_pos {
                    best_on_line_any = some(e)
                }
            } else {
                best_on_line_any = some(e)
            }
        } else if e.source_pos >= target_pos {
            if cur_after := best_after {
                if e.source_pos < cur_after.source_pos {
                    best_after = some(e)
                }
            } else {
                best_after = some(e)
            }
        }
    }
    if hit := best_on_line_after {
        return some(hit)
    }
    if hit := best_on_line_any {
        return some(hit)
    }
    return best_after
}

/// Resolves 1-based `(line, col)` against `rec_positions` and `code` into a verified instruction-start
/// `BreakLocation`.
export ResolveBreakLocation(
    rec_positions: []lumen.SourceMapEntry,
    code: []u8,
    src: &prism.Source,
    lines: &prism.LineTable,
    line: u32,
    col: u32,
): BadDebugLocation!BreakLocation {
    target_pos := try LineColToSourceOffset(src, lines, line, col)
    picked := PickSourceMapEntry(rec_positions, src, lines, line, target_pos, true) else {
        PickSourceMapEntry(rec_positions, src, lines, line, target_pos, false) else {
            fail BadDebugLocation
        }
    }
    op_off := try OpcodeOffsetAt(code, picked.pc)
    // Verify instruction boundary when the instruction uses a base opcode (quickened ops keep the same pc).
    if !IsQuickenedOpcode(code[Cast[int](op_off)]) {
        _ = lumen.DecodeInstruction(code, picked.pc) else {
            fail BadDebugLocation
        }
    }
    lc := lines.Lookup(src.bytes, picked.source_pos)
    return BreakLocation(
        pc: picked.pc,
        source_pos: picked.source_pos,
        line: lc.line,
        col: lc.col,
        opcode_off: op_off,
    )
}

/// Returns the exact bytecode section slice of a verified `TrustedImage` (`[ImageCodeOffset..+len]`).
/// Unlike `CodeOf` (which runs to the end of the image), this stops at the end of the code section so
/// forward instruction walkers (`VerifyCleanCode`) do not inspect constants/tables after `code`.
export CodeSectionOf(img: []u8): ?[]u8 from img {
    if img.Len() < lumen.ImageCodeOffset {
        return none
    }
    code_off := ReadU32LE(img, lumen.ImageDirOffset) else {
        return none
    }
    code_len := ReadU32LE(img, lumen.ImageDirOffset + 4) else {
        return none
    }
    start := Cast[int](code_off)
    end := start + Cast[int](code_len)
    if start < lumen.ImageCodeOffset || end < start || end > img.Len() {
        return none
    }
    return some(img[start..end])
}

/// Returns the checkpointed varint source-map section (`SecPositions = 9`) of a verified `TrustedImage`.
export PositionsSectionOf(img: []u8): ?[]u8 from img {
    if img.Len() < lumen.ImageCodeOffset {
        return none
    }
    pos_off := ReadU32LE(img, lumen.ImageDirOffset + 8 * 9) else {
        return none
    }
    pos_len := ReadU32LE(img, lumen.ImageDirOffset + 8 * 9 + 4) else {
        return none
    }
    start := Cast[int](pos_off)
    end := start + Cast[int](pos_len)
    if start < lumen.ImageCodeOffset || end < start || end > img.Len() {
        return none
    }
    return some(img[start..end])
}

ReadU32LE(b: []u8, off: int): ?u32 {
    if off < 0 || off + 4 > b.Len() {
        return none
    }
    return some(u32(b[off]) | (u32(b[off + 1]) << 8) | (u32(b[off + 2]) << 16) | (u32(b[off + 3]) << 24))
}

/// Validates that bytecode slice `code` contains only verified base instructions and zero `Op.Break` or
/// quickened opcodes.
export VerifyCleanCode(code: []u8): bool {
    var pc: u32 = 0
    n := Cast[u32](code.Len())
    for pc < n {
        ins := lumen.DecodeInstruction(code, pc) else {
            return false
        }
        if ins.op == ops.Op.Break {
            return false
        }
        pc += ins.len
    }
    return true
}

/// Per-function debug bytecode copy + side table storing replaced opcodes.
export view struct DebugCopy {
    active: bool
    fn_index: u32
    original_code: List[u8]
    bytes: List[u8]
    side_table: List[DebugSideEntry]
}

/// Creates a new inactive/seeded `DebugCopy` for `fn_index` from bytecode slice `src_code`.
export DebugCopy.New(a: &Arena, fn_index: u32, src_code: []u8): OutOfMemory!DebugCopy from a {
    var orig := List[u8].New(a)
    var patched := List[u8].New(a)
    for b in src_code {
        try orig.Push(b)
        try patched.Push(b)
    }
    return DebugCopy(
        active: true,
        fn_index: fn_index,
        original_code: orig,
        bytes: patched,
        side_table: List[DebugSideEntry].New(a),
    )
}

// Re-initializes an existing slot in place without relocating `view` containers.
DebugCopy.ResetFrom(mut self, fn_index: u32, src_code: []u8): OutOfMemory!void {
    self.active = true
    self.fn_index = fn_index
    self.original_code.Clear()
    self.bytes.Clear()
    self.side_table.Clear()
    for b in src_code {
        try self.original_code.Push(b)
        try self.bytes.Push(b)
    }
}

/// Returns the owning function entry index.
export DebugCopy.FnIndex(&self): u32 {
    return self.fn_index
}

/// Returns true iff this debug copy currently has at least one active breakpoint.
export DebugCopy.IsActive(&self): bool {
    return self.active && self.side_table.Len() > 0
}

/// Returns the active patched debug bytecode slice (`Op.Break` at each active breakpoint).
export DebugCopy.Bytes(&self): []u8 from self {
    return self.bytes.Items()
}

/// Returns the saved pre-debug original bytecode slice (base or quickened).
export DebugCopy.OriginalCode(&self): []u8 from self {
    return self.original_code.Items()
}

/// Returns the side-table entries.
export DebugCopy.SideTable(&self): []DebugSideEntry from self {
    return self.side_table.Items()
}

// Validates that `pc` is a legal instruction start on `base_code` (if provided) or `self.original_code`.
ValidateBreakPc(base_code: []u8, orig_code: []u8, pc: u32): BadDebugLocation!u32 {
    op_off := try OpcodeOffsetAt(orig_code, pc)
    if base_code.Len() > 0 {
        if base_code.Len() != orig_code.Len() {
            fail BadDebugLocation
        }
        base_off := try OpcodeOffsetAt(base_code, pc)
        if base_off != op_off {
            fail BadDebugLocation
        }
        ins := lumen.DecodeInstruction(base_code, pc) else {
            fail BadDebugLocation
        }
        if ins.op == ops.Op.Break {
            fail BadDebugLocation
        }
        return op_off
    }
    orig_op := orig_code[Cast[int](op_off)]
    if orig_op == ops.OpCode(ops.Op.Break) {
        fail BadDebugLocation
    }
    if !IsQuickenedOpcode(orig_op) {
        _ = lumen.DecodeInstruction(orig_code, pc) else {
            fail BadDebugLocation
        }
    }
    return op_off
}

/// Patches `Op.Break` into `self` at instruction `pc` (strictly after any Wide/ExtraWide prefix).
/// `base_code`, when non-empty, supplies the unquickened base bytecode for instruction-boundary validation.
export DebugCopy.AddBreak(mut self, base_code: []u8, pc: u32): DebugError!void {
    op_off := try ValidateBreakPc(base_code, self.original_code.Items(), pc)
    entries := self.side_table.ItemsMut()
    for i in 0..entries.Len() {
        if entries[i].pc == pc {
            entries[i].ref_count += 1
            return
        }
    }
    orig_op := self.original_code.Items()[Cast[int](op_off)]
    try self.side_table.Push(DebugSideEntry(pc: pc, opcode_off: op_off, orig_opcode: orig_op, ref_count: 1))
    self.bytes.ItemsMut()[Cast[int](op_off)] = ops.OpCode(ops.Op.Break)
}

/// Decrements the reference count for breakpoint at `pc`, restoring its original opcode when zero.
/// Returns `true` iff this removal left `side_table` empty (the last breakpoint on the function).
export DebugCopy.RemoveBreak(mut self, pc: u32): bool {
    entries := self.side_table.ItemsMut()
    var found := -1
    for i in 0..entries.Len() {
        if entries[i].pc == pc {
            if entries[i].ref_count > 1 {
                entries[i].ref_count -= 1
                return false
            }
            found = i
            break
        }
    }
    if found < 0 {
        return false
    }
    removed := self.side_table.Items()[found]
    self.bytes.ItemsMut()[Cast[int](removed.opcode_off)] = removed.orig_opcode
    last := self.side_table.Len() - 1
    if found != last {
        self.side_table.ItemsMut()[found] = self.side_table.Items()[last]
    }
    _ = self.side_table.Pop()
    if self.side_table.Len() == 0 {
        self.active = false
        return true
    }
    return false
}

/// Looks up the side-table entry (original opcode and prefix-adjusted offset) at instruction-start `pc`.
export DebugCopy.LookupOpcode(&self, pc: u32): ?DebugSideEntry {
    if !self.active {
        return none
    }
    for e in self.side_table.Items() {
        if e.pc == pc {
            return some(e)
        }
    }
    return none
}

/// Verifies every side-table entry stays within bounds, never overwrote a prefix byte (`0xFE`/`0xFF`),
/// and matches `self.original_code[opcode_off]`.
export DebugCopy.Validate(&self): bool {
    n := self.bytes.Len()
    if n != self.original_code.Len() {
        return false
    }
    brk := ops.OpCode(ops.Op.Break)
    for e in self.side_table.Items() {
        if Cast[int](e.pc) >= n || Cast[int](e.opcode_off) >= n || e.ref_count == 0 {
            return false
        }
        first := self.original_code.Items()[Cast[int](e.pc)]
        want_off := if first == lumen.PrefixWide || first == lumen.PrefixExtraWide { e.pc + 1 } else { e.pc }
        if e.opcode_off != want_off {
            return false
        }
        if self.bytes.Items()[Cast[int](e.opcode_off)] != brk {
            return false
        }
        if self.original_code.Items()[Cast[int](e.opcode_off)] != e.orig_opcode {
            return false
        }
        if e.orig_opcode == lumen.PrefixWide || e.orig_opcode == lumen.PrefixExtraWide {
            return false
        }
    }
    return true
}

/// Stepping mode active on an `AgentDebugState`.
export enum StepMode {
    /// No active step request.
    None
    /// Step into callees, stopping at the next statement start in any entered frame or continuation.
    Into
    /// Step over calls, stopping at the next statement start in the origin frame or an enclosing caller.
    Over
    /// Step out of the current frame, stopping at the next statement start in the caller after its call site.
    Out
}

/// Per-agent debugger state holding agent-local breakpoints, step state & one-shot step breaks,
/// C-frame depth, and deferred hits across C frames.
export view struct AgentDebugState {
    agent_id: u32
    breakpoints: List[AgentBreakpoint]
    breakpoints_active: bool
    c_frame_depth: u32
    deferred_hit: ?BreakHit
    deferred_is_step: bool
    deferred_is_breakpoint: bool
    step_active: bool
    step_fn: u32
    step_pc: u32
    step_mode: StepMode
    step_origin_fp: u64
    step_target_fp: u64
    step_out_outermost: bool
    step_needs_bind: bool
    step_breaks: List[AgentBreakpoint]
}

/// Creates per-agent debugger state for `agent_id`.
export AgentDebugState.New(a: &Arena, agent_id: u32): AgentDebugState from a {
    return AgentDebugState(
        agent_id: agent_id,
        breakpoints: List[AgentBreakpoint].New(a),
        breakpoints_active: true,
        c_frame_depth: 0,
        deferred_hit: none,
        deferred_is_step: false,
        deferred_is_breakpoint: false,
        step_active: false,
        step_fn: 0,
        step_pc: 0,
        step_mode: StepMode.None,
        step_origin_fp: 0,
        step_target_fp: 0,
        step_out_outermost: false,
        step_needs_bind: false,
        step_breaks: List[AgentBreakpoint].New(a),
    )
}

/// Returns true iff user breakpoints are active for this agent (`CDP Debugger.setBreakpointsActive`).
export AgentDebugState.BreakpointsActive(&self): bool {
    return self.breakpoints_active
}

/// Enables or disables user breakpoint pauses for this agent (`CDP Debugger.setBreakpointsActive`),
/// without affecting explicit `debugger;` statements or stepping.
export AgentDebugState.SetBreakpointsActive(mut self, active: bool) {
    self.breakpoints_active = active
}

/// Returns this agent's id (`Cx.agent_id`).
export AgentDebugState.AgentId(&self): u32 {
    return self.agent_id
}

/// Returns true iff this agent has a breakpoint registered at `(fn_index, pc)`.
export AgentDebugState.HasBreakpoint(&self, fn_index: u32, pc: u32): bool {
    for bp in self.breakpoints.Items() {
        if bp.fn_index == fn_index && bp.pc == pc {
            return true
        }
    }
    return false
}

/// Returns true iff this agent holds an active one-shot step break at `(fn_index, pc)`.
export AgentDebugState.HasStepBreak(&self, fn_index: u32, pc: u32): bool {
    for sb in self.step_breaks.Items() {
        if sb.fn_index == fn_index && sb.pc == pc {
            return true
        }
    }
    return false
}

/// Returns the number of one-shot step breaks currently armed by this agent.
export AgentDebugState.StepBreakCount(&self): int {
    return self.step_breaks.Len()
}

/// Returns true iff this agent currently has an active single-step or flooded-step request.
export AgentDebugState.IsStepping(&self): bool {
    return self.step_mode != StepMode.None || self.step_active
}

/// Returns the active stepping mode (`StepMode.None` when idle).
export AgentDebugState.StepModeOf(&self): StepMode {
    return self.step_mode
}

/// Returns the frame pointer where the current step began.
export AgentDebugState.StepOriginFp(&self): u64 {
    return self.step_origin_fp
}

/// Returns the maximum frame pointer eligible to pause under `StepMode.Over` / `StepMode.Out`.
export AgentDebugState.StepTargetFp(&self): u64 {
    return self.step_target_fp
}

/// Updates the target frame pointer for `StepMode.Over` / `StepMode.Out` (e.g., on frame pop/unwind).
export AgentDebugState.SetStepTargetFp(mut self, target_fp: u64) {
    self.step_target_fp = target_fp
}

/// Returns true iff `StepMode.Out` was initiated on the outermost frame.
export AgentDebugState.IsStepOutermost(&self): bool {
    return self.step_out_outermost
}

/// Returns true iff this step was started pre-entry and awaits binding to the first entered frame.
export AgentDebugState.StepNeedsBind(&self): bool {
    return self.step_needs_bind
}

/// Clears the pre-entry bind flag once the first frame has bound the step.
export AgentDebugState.ClearStepNeedsBind(mut self) {
    self.step_needs_bind = false
}

/// Returns true iff frame `fp` is eligible to pause for the current stepping mode (`Into` = any frame,
/// `Over`/`Out` = `fp <= step_target_fp` and not stepping out of outermost frame).
export AgentDebugState.AcceptsStepFrame(&self, fp: u64): bool {
    return match self.step_mode {
        StepMode.Into { true }
        StepMode.Over { !self.step_out_outermost && fp <= self.step_target_fp }
        StepMode.Out { !self.step_out_outermost && fp <= self.step_target_fp }
        StepMode.None { false }
    }
}

/// Configures the active step mode and frame bounds on this agent.
export AgentDebugState.StartStepState(
    mut self,
    mode: StepMode,
    origin_fp: u64,
    target_fp: u64,
    out_outermost: bool,
    needs_bind: bool,
) {
    self.step_mode = mode
    self.step_origin_fp = origin_fp
    self.step_target_fp = target_fp
    self.step_out_outermost = out_outermost
    self.step_needs_bind = needs_bind
}

/// Clears all stepping mode state on this agent (does not mutate `ClusterDebugState` copies directly;
/// call `ClusterDebugState.ClearAgentStepBreaks` to retire patched one-shot `Op.Break`s).
export AgentDebugState.ClearStepState(mut self) {
    self.step_mode = StepMode.None
    self.step_origin_fp = 0
    self.step_target_fp = 0
    self.step_out_outermost = false
    self.step_needs_bind = false
    self.step_active = false
    self.step_fn = 0
    self.step_pc = 0
}

/// Returns true iff this agent has an active step target at `(fn_index, pc)`.
export AgentDebugState.HasStepAt(&self, fn_index: u32, pc: u32): bool {
    if self.step_active && self.step_fn == fn_index && self.step_pc == pc {
        return true
    }
    return self.HasStepBreak(fn_index, pc)
}

/// Sets a single-step stop target for this agent at `(fn_index, pc)`.
export AgentDebugState.SetStepTarget(mut self, fn_index: u32, pc: u32) {
    self.step_active = true
    self.step_fn = fn_index
    self.step_pc = pc
}

/// Clears any pending single-step target on this agent.
export AgentDebugState.ClearStepTarget(mut self) {
    self.step_active = false
    self.step_fn = 0
    self.step_pc = 0
}

/// Records whether a C-frame-deferred hit came from a step and/or explicit breakpoint.
export AgentDebugState.RecordDeferredHitKinds(mut self, is_step: bool, is_bp: bool) {
    self.deferred_is_step = is_step
    self.deferred_is_breakpoint = is_bp
}

/// Consumes the recorded deferred hit kind flags (defaults to `(false, true)` for plain `ResolveDebugBreak` hits).
export AgentDebugState.TakeDeferredHitKinds(mut self): (is_step: bool, is_breakpoint: bool) {
    if !self.deferred_is_step && !self.deferred_is_breakpoint {
        return (is_step: false, is_breakpoint: true)
    }
    res := (is_step: self.deferred_is_step, is_breakpoint: self.deferred_is_breakpoint)
    self.deferred_is_step = false
    self.deferred_is_breakpoint = false
    return res
}

/// Returns all breakpoints owned by this agent.
export AgentDebugState.Breakpoints(&self): []AgentBreakpoint from self {
    return self.breakpoints.Items()
}

/// Records entry into a native C-host frame.
export AgentDebugState.EnterCFrame(mut self) {
    self.c_frame_depth += 1
}

/// Records exit from a native C-host frame.
export AgentDebugState.ExitCFrame(mut self) {
    if self.c_frame_depth > 0 {
        self.c_frame_depth -= 1
    }
}

/// Returns the current C-frame nesting depth (`> 0` defers debugger pauses to next clean poll).
export AgentDebugState.CFrameDepth(&self): u32 {
    return self.c_frame_depth
}

/// Returns true iff at least one live C frame is currently on the stack (`K12`).
export AgentDebugState.InCFrame(&self): bool {
    return self.c_frame_depth > 0
}

/// Records a breakpoint hit that occurred under a live C frame for deferral until the next poll
/// with no C frame below it.
export AgentDebugState.RecordDeferredHit(mut self, hit: BreakHit) {
    if self.deferred_hit.IsNone() {
        self.deferred_hit = some(hit)
    }
}

/// Returns whether a deferred hit is waiting for a C-frame-free poll.
export AgentDebugState.HasDeferredHit(&self): bool {
    return self.deferred_hit.IsSome()
}

/// Inspects any pending deferred hit without consuming it.
export AgentDebugState.PeekDeferredHit(&self): ?BreakHit {
    return self.deferred_hit
}

/// Consumes and returns a deferred hit once `c_frame_depth == 0` (`K12`). Returns `none` while a C frame
/// remains live or no hit is pending.
export AgentDebugState.TakeDeferredHitIfReady(mut self): ?BreakHit {
    if self.c_frame_depth > 0 {
        return none
    }
    hit := self.deferred_hit
    if hit.IsSome() {
        self.deferred_hit = none
    }
    return hit
}
