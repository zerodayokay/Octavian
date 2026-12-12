// Why: Registered RegExp programs need native entry points and bounded compiler storage.
// What: Compile and install a pattern under a caller-supplied identifier.
// How: Publish relocated code, retain register counts and release the compilation arena.

import helios_ir
import layout
import oct_exec.regex
import oct_heap.trusted
import oct_platform.vm
import masm_x64
import rx

/// Compiles and installs the registered regex program `pat_id` into the live cluster code space .
export LiveTierRuntime.CompileAndInstallRegex(mut self, table: mut trusted.CodeTable, pat_id: u32): layout.CompileError!void {
    s := self.StateMut() else { fail layout.CompileError.Internal() }
    try s.CompileAndInstallRegex(table, pat_id)
}

LiveTierState.CompileAndInstallRegex(mut self, table: mut trusted.CodeTable, pat_id: u32): layout.CompileError!void {
    if !IsJsJitSupported() {
        fail helios_ir.UnsupportedError()
    }
    var found := -1
    for i in 0..self.rx_entries.Len() {
        e := &self.rx_entries[i]
        if e.pat_id == pat_id {
            if e.registers.IsSome() && e.range.IsSome() {
                return
            }
            found = i
            break
        }
    }
    if found < 0 {
        fail layout.CompileError.Verify()
    }
    try self.EnsureReady(table)
    resv := table.ReserveCodeObject(trusted.CodeKindRegex) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = table.CancelCodeObjectReservation(resv) }
    key := self.NextBlindingKey(resv.Index())
    var cfg := TierRxConfig.ForHost(key)
    cfg.features = self.cfg.features
    cfg.code_index = resv.Index()
    var sc := self.a.Sub() else { fail helios_ir.LimitError() }
    defer sc.Free()
    compiled := try CompileRegexProgram(&sc,
        if p := &self.rx_entries[found].prog { p } else { fail layout.CompileError.Verify() },
        &cfg)
    if compiled.code_len <= 0 || compiled.code_len > compiled.bytes.Len() {
        fail layout.CompileError.Verify()
    }
    try self.InstallCompiledRegex(&sc, table, found, resv, compiled)
}

/// Immediately compiles `&prog` with SX15 blinding and installs it under `pat_id`.
export LiveTierRuntime.CompileAndInstallRegexWith(
    mut self,
    table: mut trusted.CodeTable,
    pat_id: u32,
    prog: &regex.Program,
    sticky: bool,
    step_limit: u64,
    slice_budget: i64,
): layout.CompileError!void {
    s := self.StateMut() else { fail layout.CompileError.Internal() }
    try s.CompileAndInstallRegexWith(table, pat_id, prog, sticky, step_limit, slice_budget)
}

LiveTierState.CompileAndInstallRegexWith(
    mut self,
    table: mut trusted.CodeTable,
    pat_id: u32,
    prog: &regex.Program,
    sticky: bool,
    step_limit: u64,
    slice_budget: i64,
): layout.CompileError!void {
    if !IsJsJitSupported() || slice_budget <= 0 {
        fail helios_ir.UnsupportedError()
    }
    for i in 0..self.rx_entries.Len() {
        e := &self.rx_entries[i]
        if e.pat_id == pat_id {
            if e.registers.IsSome() && e.range.IsSome() {
                return
            }
            fail layout.CompileError.Verify()
        }
    }
    try self.EnsureReady(table)
    resv := table.ReserveCodeObject(trusted.CodeKindRegex) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = table.CancelCodeObjectReservation(resv) }
    key := self.NextBlindingKey(resv.Index())
    var cfg := TierRxConfig.ForHost(key)
    cfg.features = self.cfg.features
    cfg.code_index = resv.Index()
    var sc := self.a.Sub() else { fail helios_ir.LimitError() }
    defer sc.Free()
    compiled := try CompileRegexProgram(&sc, prog, &cfg)
    if compiled.code_len <= 0 || compiled.code_len > compiled.bytes.Len() {
        fail layout.CompileError.Verify()
    }
    self.rx_entries.Push(LiveRxEntry(
        pat_id: pat_id,
        prog: none,
        registers: none,
        range: none,
        code_index: 0,
        step_limit: step_limit,
        slice_budget: slice_budget,
        sticky: sticky,
        fn_name: [0; 64],
        fn_name_len: 0,
    )) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    slot := self.rx_entries.Len() - 1
    self.InstallCompiledRegex(&sc, table, slot, resv, compiled) else err {
        _ = self.rx_entries.Pop()
        fail err
    }
}

LiveTierState.NextBlindingKey(&self, code_index: u32): u64 {
    base := if self.cfg.blinding_seed != 0 { self.cfg.blinding_seed } else { rx.DefaultBlindingKey }
    mixed := trusted.Mix64(base ^ (u64(code_index) *% 0x9E37_79B9_7F4A_7C15 +% 1))
    return if mixed != 0 { mixed } else { rx.DefaultBlindingKey }
}

LiveTierState.Space(&self): ?&LiveCodeSpace from self {
    if self.spaces.Len() == 0 {
        return none
    }
    if sp := &self.spaces.Items()[0] {
        return some(sp)
    }
    return none
}

LiveTierState.SpaceMut(mut self): ?mut LiveCodeSpace from self {
    if self.spaces.Len() == 0 {
        return none
    }
    if sp := mut self.spaces.ItemsMut()[0] {
        return some(sp)
    }
    return none
}

LiveTierState.InstallCompiledRegex(mut self, scratch: &Arena, table: mut trusted.CodeTable, slot: int,
    resv: trusted.CodeObjectReservation, compiled: rx.CompiledRegex): layout.CompileError!void {
    if self.closed || !table.HasCodeObjectReservation(resv, trusted.CodeKindRegex) {
        fail layout.CompileError.Internal()
    }
    page := Cast[int](vm.PageBytes)
    total := compiled.bytes.Len()
    pages := (total + page - 1) / page
    win_len := pages * page
    if win_len > vm.CodeChunkBytes || self.Space().IsNone() {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    var buf := scratch.Slice[u8](win_len) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    var targets := scratch.Slice[u64](compiled.relocs.Len()) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    // Pre-reserve owned_codes capacity before allocating pages or publishing entries.
    self.owned_codes.Push(0) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    _ = self.owned_codes.Pop()

    (chunk, page_off) := try self.AllocPages(table, pages)
    buf.Fill(InstPad)
    (mut buf[..total]).CopyFrom(compiled.bytes)
    start := chunk.Base() +% Trunc[u64](page_off)
    if compiled.relocs.Len() > 0 {
        for i, r in compiled.relocs {
            if r.kind != masm_x64.RelocKind.Imm32CodeObject {
                fail layout.CompileError.Verify()
            }
            targets[i] = u64(resv.Index())
        }
        reach := masm_x64.Reach(chunk: chunk.RegionChunk().Base(), chunk_len: Trunc[u64](vm.CodeRegionBytes), far: false)
        try masm_x64.Relocate(mut buf[..total], start, compiled.relocs, targets[..], &reach)
    }
    try self.WriteChunkLockFree(chunk, page_off, buf[..], 0, compiled.code_len, 0, 0)
    range := vm.CodeRange(
        start: start,
        end: start +% Trunc[u64](compiled.code_len),
        code_index: resv.Index(),
        cluster_id: self.cfg.cluster_id,
    )
    if !table.PublishReservedCodeObject(resv, start) {
        fail layout.CompileError.Internal()
    }
    ranges := [range]
    sp2 := self.Space() else { fail layout.CompileError.Internal() }
    sp2.Inst().PublishRanges(&ranges) else err {
        _ = table.FreeEntry(resv.Index())
        fail err
    }
    self.owned_codes.Push(resv.Index()) else {
        _ = table.FreeEntry(resv.Index())
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    var rx_name_buf: [64]u8 = [0; 64]
    rx_name_len := EtwFormatRxNameBuf(self.rx_entries[slot].pat_id, mut rx_name_buf)
    self.rx_entries[slot].registers = some(LiveRxRegisters(nslots: compiled.nslots, nregs: compiled.nregs))
    self.rx_entries[slot].range = some(range)
    self.rx_entries[slot].code_index = resv.Index()
    self.rx_entries[slot].fn_name = rx_name_buf
    self.rx_entries[slot].fn_name_len = rx_name_len
    rx_name := str.From(rx_name_buf[0..Cast[int](rx_name_len)]) else { "oct:regex" }
    EtwEmitMethodEvent(
        self.etw_sink,
        self.etw_ctx,
        EtwMethodEventKind.Load,
        range.start,
        Trunc[u32](range.end -% range.start),
        range.code_index,
        self.rx_entries[slot].pat_id,
        trusted.CodeKindRegex,
        rx_name,
    )
}
