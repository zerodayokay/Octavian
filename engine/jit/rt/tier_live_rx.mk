import helios_ir
import layout
import oct_exec.regex
import oct_front.prism.regexp
import oct_heap.trusted
import oct_object.string
import oct_platform.vm
import masm_x64
import rx
import std.atomic
import std.mem
import std.raw
import std.simd

/// Compiles and installs the registered regex program `pat_id` into the live cluster code space .
export LiveTierRuntime.CompileAndInstallRegex(mut self, table: mut trusted.CodeTable, pat_id: u32): layout.CompileError!void {
    s := self.StateMut() else { fail layout.CompileError.Internal() }
    try s.CompileAndInstallRegex(table, pat_id)
}

LiveTierState.CompileAndInstallRegex(mut self, table: mut trusted.CodeTable, pat_id: u32): layout.CompileError!void {
    if Target.os != Os.Windows || Target.arch != Arch.X64 {
        fail helios_ir.UnsupportedError()
    }
    var found := -1
    for i in 0..self.rx_entries.Len() {
        e := &self.rx_entries[i]
        if e.pat_id == pat_id {
            if e.compiled.IsSome() && e.range.IsSome() {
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
    compiled := try CompileRegexProgram(self.a,
        if p := &self.rx_entries[found].prog { p } else { fail layout.CompileError.Verify() },
        &cfg)
    if compiled.code_len <= 0 || compiled.code_len > compiled.bytes.Len() {
        fail layout.CompileError.Verify()
    }
    try self.InstallCompiledRegex(table, found, resv, compiled)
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
    if Target.os != Os.Windows || Target.arch != Arch.X64 || slice_budget <= 0 {
        fail helios_ir.UnsupportedError()
    }
    for i in 0..self.rx_entries.Len() {
        e := &self.rx_entries[i]
        if e.pat_id == pat_id {
            if e.compiled.IsSome() && e.range.IsSome() {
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
    compiled := try CompileRegexProgram(self.a, prog, &cfg)
    if compiled.code_len <= 0 || compiled.code_len > compiled.bytes.Len() {
        fail layout.CompileError.Verify()
    }
    self.rx_entries.Push(LiveRxEntry(
        pat_id: pat_id,
        prog: none,
        compiled: none,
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
    self.InstallCompiledRegex(table, slot, resv, compiled) else err {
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

LiveTierState.InstallCompiledRegex(mut self, table: mut trusted.CodeTable, slot: int,
    resv: trusted.CodeObjectReservation, compiled: rx.CompiledRegex into self): layout.CompileError!void {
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
    var buf := self.a.Slice[u8](win_len) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    var targets := self.a.Slice[u64](compiled.relocs.Len()) else {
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
    sp2.inst.PublishRanges(ranges[..]) else err {
        _ = table.FreeEntry(resv.Index())
        fail err
    }
    self.owned_codes.Push(resv.Index()) else {
        _ = table.FreeEntry(resv.Index())
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    var rx_name_buf: [64]u8 = [0; 64]
    rx_name_len := EtwFormatRxNameBuf(self.rx_entries[slot].pat_id, mut rx_name_buf)
    self.rx_entries[slot].compiled = some(compiled)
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

const LiveRxMaxCachedPatterns: int = 256
const LiveRxDefaultSliceBudget: i64 = 4096
/// Bit 8 of `flags_mask`: `out_caps[0]` carries the pre-scanned byte offset of the pattern's first required byte >= `start_byte`.
const ExecFlagHasReqHit: u32 = 1 << 8
/// Bit 9 of `flags_mask` signals the flattened subject string has `string.FlagAscii` (1 byte == 1 UTF-16 code unit).
const ExecFlagSubjectAscii: u32 = 1 << 9
/// Bit 10 of `flags_mask`: bits 11..14 = `nregs`, bits 15..31 = `CodeTable` `code_index` for lock-free O(1) lookup.
const ExecFlagHasCodeHint: u32 = 1 << 10
/// Bit 11 of `flags_mask` (when bit 10 is 0): `out_caps` has 1 trailing slot to receive `(code_index << 4) | nregs`.
const ExecFlagReturnCodeHint: u32 = 1 << 11
/// Compilation-relevant flags only (`i`, `m`, `s`, `u`, `v` — bits 2..6); `d`/`g`/`y` do not alter compiled machine code.
const ExecCompFlagsMask: u32 = 0x7C
/// Bit 3 of `MatchState.sticky` (`StateFlagHasHit` in `jit/rx`): `scan_at` carries a valid pre-scanned required-byte offset.
const LiveRxStateFlagHasHit: u32 = 8
/// Stack-allocated fast-path capacities for `LiveTierExecRegex` (unified 16-frame / 12-val micro tier covers
/// 0..5 capture groups and optional/alternation chains with zero overflow retries).
const LiveRxStackMicroCap: int = 16
const LiveRxValsMicroCap: int = 12
const LiveRxStackTinyCap: int = 16
const LiveRxValsTinyCap: int = 12
const LiveRxStackFastCap: int = 32
const LiveRxValsFastCap: int = 32
/// Backtracker slice poll ceiling when `step_limit == 0` (~131k steps) before falling back to linear-time Pike NFA (`BI11`).
const LiveRxRedosMaxPolls: int = 32

HashRxPattern(pat: []u8, comp_flags: u32): u64 {
    n := pat.Len()
    var h: u64 = trusted.Mix64((u64(comp_flags) << 32) ^ Cast[u64](n) ^ 0xCBF2_9CE4_8422_2325)
    var i := 0
    for i + 8 <= n {
        w := u64(pat[i]) |
            (u64(pat[i + 1]) << 8) |
            (u64(pat[i + 2]) << 16) |
            (u64(pat[i + 3]) << 24) |
            (u64(pat[i + 4]) << 32) |
            (u64(pat[i + 5]) << 40) |
            (u64(pat[i + 6]) << 48) |
            (u64(pat[i + 7]) << 56)
        h = trusted.Mix64(h ^ w)
        i += 8
    }
    if i < n {
        var tail: u64 = 0
        var shift: u64 = 0
        for i < n {
            tail = tail | (u64(pat[i]) << shift)
            shift += 8
            i += 1
        }
        h = trusted.Mix64(h ^ tail)
    }
    return h
}

RxFlagsFromMask(mask: u32): regexp.RegexFlags {
    return regexp.RegexFlags(
        has_indices: (mask & (1 << 0)) != 0,
        global: (mask & (1 << 1)) != 0,
        ignore_case: (mask & (1 << 2)) != 0,
        multiline: (mask & (1 << 3)) != 0,
        dot_all: (mask & (1 << 4)) != 0,
        unicode: (mask & (1 << 5)) != 0,
        unicode_sets: (mask & (1 << 6)) != 0,
        sticky: (mask & (1 << 7)) != 0,
    )
}

/// Immutable snapshot of a compiled regex cache entry copied out under `state_lock` before unlocked native execution.
struct ResolvedRx {
    code_start: u64
    code_index: u32
    nslots: u32
    nregs: u32
    ok: bool
}

view struct LiveRxLookupCall {
    table: mut trusted.CodeTable
    pat_bytes: []u8
    comp_flags: u32
    pat_hash: u64
    out: mut ResolvedRx
}

view struct LiveRxHeapCall {
    resolved: ResolvedRx
    comp_flags: u32
    subj_ascii: bool
    subj_bytes: []u8
    start_byte: u64
    start_odd: bool
    start_unit: u64
    sticky: bool
    step_limit: u64
    out_caps: mut []u32
    status: mut u8
}

LiveTierState.InstallCachedRegex(
    mut self,
    table: mut trusted.CodeTable,
    pat_bytes: []u8,
    comp_flags: u32,
    pat_hash: u64,
): ?int {
    if self.closed || self.rx_cache.Len() >= LiveRxMaxCachedPatterns {
        return none
    }
    var pat_copy := self.a.Slice[u8](pat_bytes.Len()) else { return none }
    if pat_bytes.Len() > 0 {
        pat_copy.CopyFrom(pat_bytes)
    }
    var sc := self.a.Sub() else { return none }
    defer sc.Free()
    flags := RxFlagsFromMask(comp_flags)
    parsed := regexp.ParseBytesWithFlags(&sc, pat_bytes, flags) else {
        _ = self.rx_cache.Push(LiveRxPatternCache(
            hash: pat_hash, flags_mask: comp_flags, pat_bytes: pat_copy[..],
            unsupported: true, compiled: none, range: none, code_index: 0,
        )) else {}
        return none
    }
    // Compile with backtracker bytecode (`OpStar`, `OpString`, `OpLoop`) for native JIT speed.
    prog := regex.CompileBacktrackWithSource(&sc, &parsed, pat_bytes) else {
        _ = self.rx_cache.Push(LiveRxPatternCache(
            hash: pat_hash, flags_mask: comp_flags, pat_bytes: pat_copy[..],
            unsupported: true, compiled: none, range: none, code_index: 0,
        )) else {}
        return none
    }
    chk_opts := rx.RxOptions.WithBlinding(DefaultRxAbi(), self.cfg.features, 0, false, rx.DefaultBlindingKey)
    rx.ValidateProgram(&prog, chk_opts) else {
        _ = self.rx_cache.Push(LiveRxPatternCache(
            hash: pat_hash, flags_mask: comp_flags, pat_bytes: pat_copy[..],
            unsupported: true, compiled: none, range: none, code_index: 0,
        )) else {}
        return none
    }
    self.EnsureReady(table) else { return none }
    resv := table.ReserveCodeObject(trusted.CodeKindRegex) else { return none }
    key := self.NextBlindingKey(resv.Index())
    var cfg := TierRxConfig.ForHost(key)
    cfg.features = self.cfg.features
    cfg.code_index = resv.Index()
    compiled := CompileRegexProgram(self.a, &prog, &cfg) else {
        _ = table.CancelCodeObjectReservation(resv)
        _ = self.rx_cache.Push(LiveRxPatternCache(
            hash: pat_hash, flags_mask: comp_flags, pat_bytes: pat_copy[..],
            unsupported: true, compiled: none, range: none, code_index: 0,
        )) else {}
        return none
    }
    page := Cast[int](vm.PageBytes)
    total := compiled.bytes.Len()
    pages := (total + page - 1) / page
    win_len := pages * page
    if compiled.code_len <= 0 || compiled.code_len > total || win_len > vm.CodeChunkBytes || self.Space().IsNone() {
        _ = table.CancelCodeObjectReservation(resv)
        return none
    }
    var buf := sc.Slice[u8](win_len) else {
        _ = table.CancelCodeObjectReservation(resv)
        return none
    }
    var targets := sc.Slice[u64](compiled.relocs.Len()) else {
        _ = table.CancelCodeObjectReservation(resv)
        return none
    }
    self.owned_codes.Push(0) else {
        _ = table.CancelCodeObjectReservation(resv)
        return none
    }
    _ = self.owned_codes.Pop()
    (chunk, page_off) := self.AllocPages(table, pages) else {
        _ = table.CancelCodeObjectReservation(resv)
        return none
    }
    buf.Fill(InstPad)
    (mut buf[..total]).CopyFrom(compiled.bytes)
    start := chunk.Base() +% Trunc[u64](page_off)
    if compiled.relocs.Len() > 0 {
        for i, r in compiled.relocs {
            if r.kind != masm_x64.RelocKind.Imm32CodeObject {
                _ = table.CancelCodeObjectReservation(resv)
                return none
            }
            targets[i] = u64(resv.Index())
        }
        reach := masm_x64.Reach(chunk: chunk.RegionChunk().Base(), chunk_len: Trunc[u64](vm.CodeRegionBytes), far: false)
        masm_x64.Relocate(mut buf[..total], start, compiled.relocs, targets[..], &reach) else {
            _ = table.CancelCodeObjectReservation(resv)
            return none
        }
    }
    self.WriteChunkLockFree(chunk, page_off, buf[..], 0, compiled.code_len, 0, 0) else {
        _ = table.CancelCodeObjectReservation(resv)
        return none
    }
    range := vm.CodeRange(
        start: start,
        end: start +% Trunc[u64](compiled.code_len),
        code_index: resv.Index(),
        cluster_id: self.cfg.cluster_id,
    )
    if !table.PublishReservedCodeObject(resv, start) {
        return none
    }
    ranges := [range]
    sp2 := self.Space() else {
        _ = table.FreeEntry(resv.Index())
        return none
    }
    sp2.inst.PublishRanges(ranges[..]) else {
        _ = table.FreeEntry(resv.Index())
        return none
    }
    self.owned_codes.Push(resv.Index()) else {
        _ = table.FreeEntry(resv.Index())
        return none
    }
    self.rx_cache.Push(LiveRxPatternCache(
        hash: pat_hash,
        flags_mask: comp_flags,
        pat_bytes: pat_copy[..],
        unsupported: false,
        compiled: some(compiled),
        range: some(range),
        code_index: resv.Index(),
    )) else {
        return none
    }
    EtwEmitMethodEvent(
        self.etw_sink,
        self.etw_ctx,
        EtwMethodEventKind.Load,
        range.start,
        Trunc[u32](range.end -% range.start),
        range.code_index,
        Trunc[u32](self.rx_cache.Len()),
        trusted.CodeKindRegex,
        "oct:regex:jit",
    )
    return some(self.rx_cache.Len() - 1)
}

LiveTierState.LookupOrInstallRx(
    mut self,
    table: mut trusted.CodeTable,
    pat_bytes: []u8,
    comp_flags: u32,
    pat_hash: u64,
): ResolvedRx {
    empty := ResolvedRx(code_start: 0, code_index: 0, nslots: 0, nregs: 0, ok: false)
    if self.closed || self.tier_mode == TierMode.RayOnly || table.IsPrepared() {
        return empty
    }
    var slot := -1
    items := self.rx_cache.Items()
    for i in 0..items.Len() {
        e := &items[i]
        if e.hash == pat_hash && e.flags_mask == comp_flags && simd.Equal(e.pat_bytes, pat_bytes) {
            if e.unsupported {
                return empty
            }
            slot = i
            break
        }
    }
    if slot < 0 {
        slot = self.InstallCachedRegex(table, pat_bytes, comp_flags, pat_hash) else {
            return empty
        }
    }
    entry := &self.rx_cache[slot]
    compiled := if c := &entry.compiled { c } else { return empty }
    range := entry.range else { return empty }
    return ResolvedRx(code_start: range.start, code_index: entry.code_index, nslots: compiled.nslots, nregs: compiled.nregs, ok: true)
}

/// Rare heap-backed execution path (used only when `nslots + nregs > 32` or backtrack stack exceeds 32 frames).
/// Caller holds `state_lock` so `self.a.Sub` is serialized across cluster agents.
LiveTierState.ExecRegexHeapSlow(
    mut self,
    resolved: ResolvedRx,
    comp_flags: u32,
    subj_ascii: bool,
    subj_bytes: []u8,
    start_byte: u64,
    start_odd: bool,
    start_unit: u64,
    sticky: bool,
    step_limit: u64,
    out_caps: mut []u32,
): u8 {
    if self.closed {
        return 2
    }
    var sc := self.a.Sub() else { return 2 }
    defer sc.Free()
    nvals := Cast[int](u64(resolved.nslots) + u64(resolved.nregs))
    var vals := List[u64].New(&sc)
    vals.Resize(nvals, regex.NoLoc) else { return 2 }
    var stack := List[rx.StackEntry].New(&sc)
    stack.Resize(InitialRxStackCap, rx.StackEntry(op: 0, idx: 0, loc: 0)) else { return 2 }

    full_unicode := ((comp_flags & (1 << 5)) != 0) || ((comp_flags & (1 << 6)) != 0)
    start_pos := string.Pos(byte: start_byte, odd: start_odd)
    match_pos := string.Pos(byte: start_byte, odd: if full_unicode { false } else { start_odd })
    start_loc := rx.LocOfPos(match_pos)
    slice_budget := if step_limit > 0 && step_limit < u64(LiveRxDefaultSliceBudget) {
        Cast[i64](step_limit)
    } else {
        LiveRxDefaultSliceBudget
    }
    var dummy: u8 = 0
    b_ptr := if subj_bytes.Len() > 0 { raw.Addr(raw.Of(&subj_bytes[0])) } else { raw.Addr(raw.Of(&dummy)) }
    b_len := Cast[u64](subj_bytes.Len())
    var st := LiveRxNativeState(
        stack_ptr: Trunc[u64](raw.Addr(raw.OfMut[rx.StackEntry](mut stack.ItemsMut()[0]))),
        stack_top: 0,
        stack_cap: Cast[u64](InitialRxStackCap),
        vals_ptr: Trunc[u64](raw.Addr(raw.OfMut[u64](mut vals.ItemsMut()[0]))),
        vals_len: Cast[u64](nvals),
        poll_ptr: 0,
        budget: slice_budget,
        start_loc: start_loc,
        resume_loc: start_loc,
        star_n: 0,
        scan_at: 0,
        resume_pc: 0,
        resume: 0,
        phase: 0,
        star_live: 0,
        sticky: if sticky { u32(1) } else { u32(0) },
        pad: 0,
    )
    var steps_used: u64 = 0
    var polls := 0
    for {
        st.stack_ptr = Trunc[u64](raw.Addr(raw.OfMut[rx.StackEntry](mut stack.ItemsMut()[0])))
        st.stack_cap = Cast[u64](stack.Len())
        st.vals_ptr = Trunc[u64](raw.Addr(raw.OfMut[u64](mut vals.ItemsMut()[0])))
        st.vals_len = Cast[u64](nvals)
        res := CallRxNative(Trunc[uint](resolved.code_start), b_ptr, b_len, start_loc, mut st)
        if slice_budget > st.budget {
            delta := Trunc[u64](slice_budget) -% Trunc[u64](st.budget)
            if steps_used > 0xFFFF_FFFF_FFFF_FFFF -% delta {
                steps_used = 0xFFFF_FFFF_FFFF_FFFF
            } else {
                steps_used += delta
            }
        }
        if step_limit != 0 && steps_used > step_limit {
            return 4
        }
        match res {
            .Match {
                if subj_ascii && !start_odd {
                    rx.ConvertCapturesAscii(b_len, vals.Items(), out_caps)
                } else {
                    rx.ConvertCaptures(&sc, subj_bytes, start_pos, start_unit, full_unicode, vals.Items(), out_caps) else {
                        return 2
                    }
                }
                // relaxed; monotonic telemetry counter read by Stats
                _ = self.rx_jit_runs.FetchAdd(1, atomic.Relaxed)
                return 0
            }
            .NoMatch {
                // relaxed; monotonic telemetry counter read by Stats
                _ = self.rx_jit_runs.FetchAdd(1, atomic.Relaxed)
                return 1
            }
            .StackFull {
                if self.pk.Has(RxTermBit) {
                    return 3
                }
                cur := stack.Len()
                if cur >= MaxRxStackCap {
                    return if step_limit == 0 { u8(2) } else { u8(4) }
                }
                var next := cur * 2
                if next > MaxRxStackCap {
                    next = MaxRxStackCap
                }
                stack.Resize(next, rx.StackEntry(op: 0, idx: 0, loc: 0)) else {
                    return if step_limit == 0 { u8(2) } else { u8(4) }
                }
                st.resume = 1
                st.budget = slice_budget
            }
            .Budget | .Interrupted {
                polls += 1
                if self.pk.Has(RxTermBit) {
                    return 3
                }
                if step_limit == 0 && polls >= LiveRxRedosMaxPolls {
                    return 2
                }
                st.resume = 1
                st.budget = slice_budget
            }
        }
    }
}

/// Non-RMW relaxed telemetry bump for `rx_jit_runs` (avoids ~18-cycle `lock xadd` per regex call while remaining
/// tear-free, race-free, and exact on single-agent workloads).
BumpRxJitRuns(st_ro: &LiveTierState) {
    // relaxed; monotonic telemetry counter read by Stats
    cur := st_ro.rx_jit_runs.Load(atomic.Relaxed)
    // relaxed; monotonic telemetry counter read by Stats
    st_ro.rx_jit_runs.Store(cur +% 1, atomic.Relaxed)
}

/// Core unlocked native regex loop operating over caller-provided stack slices `stack_buf` and `vals_buf`.
/// Returns `0` Match, `1` NoMatch, `2` Fallback, `3` Interrupted, `4` StepLimit, or `5` StackOverflow.
ExecRegexStackSlice(
    st_ro: &LiveTierState,
    resolved: ResolvedRx,
    comp_flags: u32,
    subj_ascii: bool,
    subj_bytes: []u8,
    start_byte: u64,
    start_odd: bool,
    start_unit: u64,
    sticky: bool,
    step_limit: u64,
    has_req_hit: bool,
    req_hit_byte: u64,
    stack_buf: mut []rx.StackEntry,
    vals_buf: mut []u64,
    out_caps: mut []u32,
): u8 {
    nvals := Cast[int](u64(resolved.nslots) + u64(resolved.nregs))
    full_unicode := ((comp_flags & (1 << 5)) != 0) || ((comp_flags & (1 << 6)) != 0)
    start_pos := string.Pos(byte: start_byte, odd: start_odd)
    match_pos := string.Pos(byte: start_byte, odd: if full_unicode { false } else { start_odd })
    start_loc := rx.LocOfPos(match_pos)
    slice_budget := if step_limit > 0 && step_limit < u64(LiveRxDefaultSliceBudget) {
        Cast[i64](step_limit)
    } else {
        LiveRxDefaultSliceBudget
    }
    var dummy: u8 = 0
    b_ptr := if subj_bytes.Len() > 0 { raw.Addr(raw.Of(&subj_bytes[0])) } else { raw.Addr(raw.Of(&dummy)) }
    b_len := Cast[u64](subj_bytes.Len())
    valid_hit := has_req_hit && !start_odd && !sticky && req_hit_byte >= start_byte && req_hit_byte < b_len
    sticky_flags := (if sticky { u32(1) } else { u32(0) }) | (if valid_hit { LiveRxStateFlagHasHit } else { u32(0) })
    var st := LiveRxNativeState(
        stack_ptr: Trunc[u64](raw.Addr(raw.OfMut[rx.StackEntry](mut stack_buf[0]))),
        stack_top: 0,
        stack_cap: Cast[u64](stack_buf.Len()),
        vals_ptr: Trunc[u64](raw.Addr(raw.OfMut[u64](mut vals_buf[0]))),
        vals_len: Cast[u64](nvals),
        poll_ptr: 0,
        budget: slice_budget,
        start_loc: start_loc,
        resume_loc: start_loc,
        star_n: 0,
        scan_at: if valid_hit { req_hit_byte } else { u64(0) },
        resume_pc: 0,
        resume: 0,
        phase: 0,
        star_live: 0,
        sticky: sticky_flags,
        pad: 0,
    )
    var steps_used: u64 = 0
    var polls := 0
    for {
        res := CallRxNative(Trunc[uint](resolved.code_start), b_ptr, b_len, start_loc, mut st)
        if step_limit != 0 {
            if slice_budget > st.budget {
                delta := Trunc[u64](slice_budget) -% Trunc[u64](st.budget)
                if steps_used > 0xFFFF_FFFF_FFFF_FFFF -% delta {
                    steps_used = 0xFFFF_FFFF_FFFF_FFFF
                } else {
                    steps_used += delta
                }
            }
            if steps_used > step_limit {
                return 4
            }
        }
        match res {
            .Match {
                if subj_ascii && !start_odd {
                    rx.ConvertCapturesAscii(b_len, vals_buf[0..Cast[int](resolved.nslots)], out_caps)
                } else if !rx.ConvertCapturesStack(subj_bytes, start_pos, start_unit, full_unicode, vals_buf[0..Cast[int](resolved.nslots)], out_caps) {
                    return 5
                }
                BumpRxJitRuns(st_ro)
                return 0
            }
            .NoMatch {
                BumpRxJitRuns(st_ro)
                return 1
            }
            .StackFull {
                if st_ro.pk.Has(RxTermBit) {
                    return 3
                }
                return 5
            }
            .Budget | .Interrupted {
                polls += 1
                if st_ro.pk.Has(RxTermBit) {
                    return 3
                }
                if step_limit == 0 && polls >= LiveRxRedosMaxPolls {
                    return 2
                }
                st.resume = 1
                st.budget = slice_budget
            }
        }
    }
}

/// Cold continuation loop for `ExecRegexMicroFast` when a single slice hits `.Budget` or `.Interrupted`.
ExecRegexMicroContinue(
    st_ro: &LiveTierState,
    resolved: ResolvedRx,
    b_ptr: uint,
    b_len: u64,
    start_loc: u64,
    st: mut LiveRxNativeState,
    vals_buf: []u64,
    out_caps: mut []u32,
): u8 {
    var polls := 1
    if st_ro.pk.Has(RxTermBit) {
        return 3
    }
    st.resume = 1
    st.budget = LiveRxDefaultSliceBudget
    for {
        res := CallRxNative(Trunc[uint](resolved.code_start), b_ptr, b_len, start_loc, st)
        match res {
            .Match {
                rx.ConvertCapturesAscii(b_len, vals_buf[0..Cast[int](resolved.nslots)], out_caps)
                BumpRxJitRuns(st_ro)
                return 0
            }
            .NoMatch {
                BumpRxJitRuns(st_ro)
                return 1
            }
            .StackFull {
                if st_ro.pk.Has(RxTermBit) {
                    return 3
                }
                return 5
            }
            .Budget | .Interrupted {
                polls += 1
                if st_ro.pk.Has(RxTermBit) {
                    return 3
                }
                if polls >= LiveRxRedosMaxPolls {
                    return 2
                }
                st.resume = 1
                st.budget = LiveRxDefaultSliceBudget
            }
        }
    }
}

/// Lean single-shot unified micro stack tier (`nvals <= 12`, 16 frames): covers 0..5 capture groups & optional
/// groups with zero `step_limit` checks, zero `ConvertCapturesStack` 512 B frame spill, and zero overflow retries .
ExecRegexMicroStack(
    st_ro: &LiveTierState,
    resolved: ResolvedRx,
    comp_flags: u32,
    subj_ascii: bool,
    subj_bytes: []u8,
    start_byte: u64,
    start_odd: bool,
    start_unit: u64,
    sticky: bool,
    step_limit: u64,
    has_req_hit: bool,
    req_hit_byte: u64,
    out_caps: mut []u32,
): u8 {
    var stack_buf := mem.Zeroed[[LiveRxStackMicroCap]rx.StackEntry]()
    var vals_buf: [LiveRxValsMicroCap]u64 = [regex.NoLoc; LiveRxValsMicroCap]
    if resolved.nregs > 0 {
        ns := Cast[int](resolved.nslots)
        nr := Cast[int](resolved.nregs)
        for i in 0..nr {
            vals_buf[ns + i] = 0
        }
    }
    if step_limit == 0 && subj_ascii && !start_odd {
        var dummy: u8 = 0
        b_ptr := if subj_bytes.Len() > 0 { raw.Addr(raw.Of(&subj_bytes[0])) } else { raw.Addr(raw.Of(&dummy)) }
        b_len := Cast[u64](subj_bytes.Len())
        start_loc := start_byte << 1
        valid_hit := has_req_hit && !sticky && req_hit_byte >= start_byte && req_hit_byte < b_len
        sticky_flags := (if sticky { u32(1) } else { u32(0) }) | (if valid_hit { LiveRxStateFlagHasHit } else { u32(0) })
        nvals := u64(resolved.nslots) + u64(resolved.nregs)
        var st := LiveRxNativeState(
            stack_ptr: Trunc[u64](raw.Addr(raw.OfMut[rx.StackEntry](mut stack_buf[0]))),
            stack_top: 0,
            stack_cap: u64(LiveRxStackMicroCap),
            vals_ptr: Trunc[u64](raw.Addr(raw.OfMut[u64](mut vals_buf[0]))),
            vals_len: nvals,
            poll_ptr: 0,
            budget: LiveRxDefaultSliceBudget,
            start_loc: start_loc,
            resume_loc: start_loc,
            star_n: 0,
            scan_at: if valid_hit { req_hit_byte } else { u64(0) },
            resume_pc: 0,
            resume: 0,
            phase: 0,
            star_live: 0,
            sticky: sticky_flags,
            pad: 0,
        )
        res := CallRxNative(Trunc[uint](resolved.code_start), b_ptr, b_len, start_loc, mut st)
        if res == rx.MatchResult.Match {
            ns := out_caps.Len()
            for i in 0..ns {
                v := vals_buf[i]
                if v == regex.NoLoc {
                    out_caps[i] = regex.NoPos
                } else {
                    vb := v >> 1
                    out_caps[i] = if vb <= b_len { Trunc[u32](vb) } else { regex.NoPos }
                }
            }
            BumpRxJitRuns(st_ro)
            return 0
        }
        if res == rx.MatchResult.NoMatch {
            BumpRxJitRuns(st_ro)
            return 1
        }
        if res == rx.MatchResult.StackFull {
            return if st_ro.pk.Has(RxTermBit) { u8(3) } else { u8(5) }
        }
        return ExecRegexMicroContinue(st_ro, resolved, b_ptr, b_len, start_loc, mut st, vals_buf[..], out_caps)
    }
    return ExecRegexStackSlice(st_ro, resolved, comp_flags, subj_ascii, subj_bytes, start_byte, start_odd, start_unit, sticky, step_limit, has_req_hit, req_hit_byte, mut stack_buf[..], mut vals_buf[..], out_caps)
}

/// Medium unlocked stack tier (`nvals <= 32`, 32 backtrack frames).
ExecRegexFastStack(
    st_ro: &LiveTierState,
    resolved: ResolvedRx,
    comp_flags: u32,
    subj_ascii: bool,
    subj_bytes: []u8,
    start_byte: u64,
    start_odd: bool,
    start_unit: u64,
    sticky: bool,
    step_limit: u64,
    has_req_hit: bool,
    req_hit_byte: u64,
    out_caps: mut []u32,
): u8 {
    var stack_buf := mem.Zeroed[[LiveRxStackFastCap]rx.StackEntry]()
    var vals_buf := mem.Zeroed[[LiveRxValsFastCap]u64]()
    for i in 0..Cast[int](resolved.nslots) {
        vals_buf[i] = regex.NoLoc
    }
    return ExecRegexStackSlice(st_ro, resolved, comp_flags, subj_ascii, subj_bytes, start_byte, start_odd, start_unit, sticky, step_limit, has_req_hit, req_hit_byte, mut stack_buf[..], mut vals_buf[..], out_caps)
}

/// Resolves or compiles the cached regex entry while holding `state_lock`, returning an immutable snapshot.
ResolveCachedRx(
    ctx: uint,
    lock_ref: &atomic.Spin[u32],
    table: mut trusted.CodeTable,
    pat_bytes: []u8,
    comp_flags: u32,
    pat_hash: u64,
): ResolvedRx {
    var g := lock_ref.Lock()
    defer g.Unlock()
    var resolved := ResolvedRx(code_start: 0, code_index: 0, nslots: 0, nregs: 0, ok: false)
    lookup := LiveRxLookupCall(
        table: table,
        pat_bytes: pat_bytes,
        comp_flags: comp_flags,
        pat_hash: pat_hash,
        out: mut resolved,
    )
    RtWithMut[LiveTierState, LiveRxLookupCall](ctx, lookup, fn(st: mut LiveTierState, c: LiveRxLookupCall) {
        LiveRxLookupCall(table: tbl, pat_bytes: pb, comp_flags: cf, pat_hash: ph, out: dst) := c
        *dst = st.LookupOrInstallRx(tbl, pb, cf, ph)
    })
    return resolved
}

/// Direct in-module micro regex execution called by `HeliosLeafRegExpDirect` :
/// bypasses the 14-arg indirect `tier_hooks.ExecRegex` call and writes raw `Loc` results straight into
/// caller's `out_vals[0..nslots]` (eliminating `small_caps: [9]u32` and `ConvertCapturesAscii`!).
/// Returns `0` = Match, `1` = NoMatch, `2` = fallback to `TryFastExecDirect`.
LiveTierExecRegexMicroVals(
    ctx: uint,
    table: &trusted.CodeTable,
    code_idx: u32,
    nslots: int,
    nregs: u32,
    subj_bytes: []u8,
    start_byte: u64,
    sticky: bool,
    has_req_hit: bool,
    req_hit_byte: u64,
    out_vals: mut [LiveRxValsMicroCap]u64,
): u8 {
    if Target.os != Os.Windows || Target.arch != Arch.X64 || table.IsPrepared() || ctx == 0 || (ctx & 7) != 0 {
        return 2
    }
    st_ro := RtRef[LiveTierState](ctx)
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx {
        return 2
    }
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return 2
    }
    // acquire; pairs with the release in LiveTierRuntime.SetTierMode
    if st_ro.tier_mode_atomic.Load(atomic.Acquire) == u32(TierMode.RayOnly) {
        return 2
    }
    entry := table.GetByKind(code_idx, trusted.CodeKindRegex) else {
        return 2
    }
    code_start := entry.EntryAddr()
    if code_start == 0 {
        return 2
    }
    nvals := nslots + Cast[int](nregs)
    if nvals <= 0 || nvals > LiveRxValsMicroCap {
        return 2
    }
    var stack_buf := mem.Zeroed[[LiveRxStackMicroCap]rx.StackEntry]()
    if nregs > 0 {
        nr := Cast[int](nregs)
        for i in 0..nr {
            out_vals[nslots + i] = 0
        }
    }
    var dummy: u8 = 0
    b_ptr := if subj_bytes.Len() > 0 { raw.Addr(raw.Of(&subj_bytes[0])) } else { raw.Addr(raw.Of(&dummy)) }
    b_len := Cast[u64](subj_bytes.Len())
    start_loc := start_byte << 1
    valid_hit := has_req_hit && !sticky && req_hit_byte >= start_byte && req_hit_byte < b_len
    sticky_flags := (if sticky { u32(1) } else { u32(0) }) | (if valid_hit { LiveRxStateFlagHasHit } else { u32(0) })
    var st := LiveRxNativeState(
        stack_ptr: Trunc[u64](raw.Addr(raw.OfMut[rx.StackEntry](mut stack_buf[0]))),
        stack_top: 0,
        stack_cap: u64(LiveRxStackMicroCap),
        vals_ptr: Trunc[u64](raw.Addr(raw.OfMut[u64](mut out_vals[0]))),
        vals_len: Cast[u64](nvals),
        poll_ptr: 0,
        budget: LiveRxDefaultSliceBudget,
        start_loc: start_loc,
        resume_loc: start_loc,
        star_n: 0,
        scan_at: if valid_hit { req_hit_byte } else { u64(0) },
        resume_pc: 0,
        resume: 0,
        phase: 0,
        star_live: 0,
        sticky: sticky_flags,
        pad: 0,
    )
    res := CallRxNative(Trunc[uint](code_start), b_ptr, b_len, start_loc, mut st)
    if res == rx.MatchResult.Match {
        BumpRxJitRuns(st_ro)
        return 0
    }
    if res == rx.MatchResult.NoMatch {
        BumpRxJitRuns(st_ro)
        return 1
    }
    return 2
}

/// Live `TierHooks.ExecRegex` implementation :
/// - Fast hit (`ExecFlagHasCodeHint`): 100% lock-free `CodeTable.GetByKind(code_index, CodeKindRegex)` — zero hash, zero spinlock, zero linear scan.
/// - Cold lookup: holds `state_lock` ONLY for cache lookup/compile, optionally returning `(code_index << 4) | nregs` in the trailing `out_caps` slot (`ExecFlagReturnCodeHint`).
/// - Runs native regex code unlocked over size-specialized micro/tiny/medium stack buffers.
LiveTierExecRegex(
    ctx: uint,
    table: mut trusted.CodeTable,
    pat_bytes: []u8,
    flags_mask: u32,
    subj_bytes: []u8,
    start_byte: u64,
    start_odd: bool,
    start_unit: u64,
    sticky: bool,
    step_limit: u64,
    out_caps: mut []u32,
): u8 {
    if Target.os != Os.Windows || Target.arch != Arch.X64 || table.IsPrepared() || ctx == 0 || (ctx & 7) != 0 {
        return 2
    }
    // Small explicit step limits use the interpreter for exact step-count parity.
    if step_limit > 0 && step_limit < 1024 {
        return 2
    }
    st_ro := RtRef[LiveTierState](ctx)
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx {
        return 2
    }
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return 2
    }
    // acquire; pairs with the release in LiveTierRuntime.SetTierMode
    if st_ro.tier_mode_atomic.Load(atomic.Acquire) == u32(TierMode.RayOnly) {
        return 2
    }

    subj_ascii := (flags_mask & ExecFlagSubjectAscii) != 0
    comp_flags := flags_mask & ExecCompFlagsMask
    has_hint := (flags_mask & ExecFlagHasCodeHint) != 0
    has_trailer := !has_hint && (flags_mask & ExecFlagReturnCodeHint) != 0 && out_caps.Len() >= 3
    cap_len := if has_trailer { out_caps.Len() - 1 } else { out_caps.Len() }
    has_req_hit := (flags_mask & ExecFlagHasReqHit) != 0 && cap_len > 0
    req_hit_byte := if has_req_hit { u64(out_caps[0]) } else { u64(0) }

    var resolved := ResolvedRx(code_start: 0, code_index: 0, nslots: 0, nregs: 0, ok: false)
    if has_hint {
        code_idx := flags_mask >> 15
        nregs := (flags_mask >> 11) & 0xF
        if entry := table.GetByKind(code_idx, trusted.CodeKindRegex) {
            addr := entry.EntryAddr()
            if addr != 0 {
                resolved = ResolvedRx(
                    code_start: addr,
                    code_index: code_idx,
                    nslots: Trunc[u32](cap_len),
                    nregs: nregs,
                    ok: true,
                )
            }
        }
        if !resolved.ok {
            return 2
        }
    } else {
        pat_hash := HashRxPattern(pat_bytes, comp_flags)
        // Acquire state_lock ONLY to resolve/compile the immutable cache entry; release BEFORE running CallRxNative!
        lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
        resolved = ResolveCachedRx(ctx, lock_ref, table, pat_bytes, comp_flags, pat_hash)
        if !resolved.ok || Cast[int](resolved.nslots) != cap_len {
            return 2
        }
        if has_trailer && resolved.code_index != 0 && resolved.code_index <= 0x1_FFFF && resolved.nregs <= 15 {
            out_caps[cap_len] = (resolved.code_index << 4) | resolved.nregs
        }
    }

    nvals := Cast[int](u64(resolved.nslots) + u64(resolved.nregs))
    if nvals <= LiveRxValsMicroCap {
        micro := ExecRegexMicroStack(st_ro, resolved, comp_flags, subj_ascii, subj_bytes, start_byte, start_odd, start_unit, sticky, step_limit, has_req_hit, req_hit_byte, mut out_caps[0..cap_len])
        if micro != 5 {
            return micro
        }
    }
    if nvals <= LiveRxValsFastCap {
        fast := ExecRegexFastStack(st_ro, resolved, comp_flags, subj_ascii, subj_bytes, start_byte, start_odd, start_unit, sticky, step_limit, has_req_hit, req_hit_byte, mut out_caps[0..cap_len])
        if fast != 5 {
            return fast
        }
    }

    // Rare heap fallback (`nvals > 32` or backtrack stack overflow past 32 entries): serialize arena access under state_lock.
    lock_ref2 := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
    var g2 := lock_ref2.Lock()
    defer g2.Unlock()
    var status: u8 = 2
    hcall := LiveRxHeapCall(
        resolved: resolved,
        comp_flags: comp_flags,
        subj_ascii: subj_ascii,
        subj_bytes: subj_bytes,
        start_byte: start_byte,
        start_odd: start_odd,
        start_unit: start_unit,
        sticky: sticky,
        step_limit: step_limit,
        out_caps: mut out_caps[0..cap_len],
        status: mut status,
    )
    RtWithMut[LiveTierState, LiveRxHeapCall](ctx, hcall, fn(st: mut LiveTierState, c: LiveRxHeapCall) {
        LiveRxHeapCall(
            resolved: r, comp_flags: cf, subj_ascii: sa, subj_bytes: sb,
            start_byte: st_b, start_odd: st_o, start_unit: st_u,
            sticky: stk, step_limit: lim, out_caps: caps, status: out_st,
        ) := c
        *out_st = st.ExecRegexHeapSlow(r, cf, sa, sb, st_b, st_o, st_u, stk, lim, caps)
    })
    return status
}
