// Why: Live RegExp execution needs lazy JIT compilation, pattern caching, WTF-8 surrogate alignment, and safe fallback on unsupported flags or step limits.
// What: CompileAndInstallRegex, CompileAndInstallRegexWith, and LiveTierExecRegex.
// How: Compiles constant-blinded x86-64 regex code into live chunks, caches compiled patterns up to LiveRxMaxCachedPatterns, and executes slices through TierRxSession yield loops.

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
import std.raw

/// Compiles and installs the registered regex program `pat_id` into the live cluster code space.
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

/// Immediately compiles `&prog` with constant blinding and installs it under `pat_id`.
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

HashRxPattern(pat: []u8, flags_mask: u32): u64 {
    var h: u64 = 0xCBF2_9CE4_8422_2325 ^ u64(flags_mask)
    for b in pat {
        h = (h ^ u64(b)) *% 0x0000_0100_0000_01B3
    }
    return h
}

RxBytesEq(a: []u8, b: []u8): bool {
    if a.Len() != b.Len() {
        return false
    }
    for i in 0..a.Len() {
        if a[i] != b[i] {
            return false
        }
    }
    return true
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

view struct LiveRxExecCall {
    table: mut trusted.CodeTable
    pat_bytes: []u8
    flags_mask: u32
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
    flags_mask: u32,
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
    flags := RxFlagsFromMask(flags_mask)
    parsed := regexp.ParseBytesWithFlags(&sc, pat_bytes, flags) else {
        _ = self.rx_cache.Push(LiveRxPatternCache(
            hash: pat_hash, flags_mask: flags_mask, pat_bytes: pat_copy[..],
            unsupported: true, compiled: none, range: none, code_index: 0,
        )) else {}
        return none
    }
    prog := regex.CompileWithSource(&sc, &parsed, pat_bytes) else {
        _ = self.rx_cache.Push(LiveRxPatternCache(
            hash: pat_hash, flags_mask: flags_mask, pat_bytes: pat_copy[..],
            unsupported: true, compiled: none, range: none, code_index: 0,
        )) else {}
        return none
    }
    chk_opts := rx.RxOptions.WithBlinding(DefaultRxAbi(), self.cfg.features, 0, false, rx.DefaultBlindingKey)
    rx.ValidateProgram(&prog, chk_opts) else {
        _ = self.rx_cache.Push(LiveRxPatternCache(
            hash: pat_hash, flags_mask: flags_mask, pat_bytes: pat_copy[..],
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
            hash: pat_hash, flags_mask: flags_mask, pat_bytes: pat_copy[..],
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
        flags_mask: flags_mask,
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

LiveTierState.ExecRegexInternal(
    mut self,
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
    if self.closed || self.tier_mode == TierMode.RayOnly || table.IsPrepared() {
        return 2
    }
    // Small explicit step limits use the interpreter for exact step-count parity.
    if step_limit > 0 && step_limit < 1024 {
        return 2
    }
    pat_hash := HashRxPattern(pat_bytes, flags_mask)
    var slot := -1
    for i in 0..self.rx_cache.Len() {
        e := &self.rx_cache[i]
        if e.hash == pat_hash && e.flags_mask == flags_mask && RxBytesEq(e.pat_bytes, pat_bytes) {
            if e.unsupported {
                return 2
            }
            slot = i
            break
        }
    }
    if slot < 0 {
        slot = self.InstallCachedRegex(table, pat_bytes, flags_mask, pat_hash) else {
            return 2
        }
    }
    compiled := if c := &self.rx_cache[slot].compiled { c } else { return 2 }
    range := self.rx_cache[slot].range else { return 2 }
    if Cast[int](compiled.nslots) != out_caps.Len() {
        return 2
    }
    var sc := self.a.Sub() else { return 2 }
    defer sc.Free()
    full_unicode := ((flags_mask & (1 << 5)) != 0) || ((flags_mask & (1 << 6)) != 0)
    // In `/u` and `/v` Unicode modes, snap an odd surrogate start position back to the leading
    // code point boundary for matching while preserving original `start_pos` for `ConvertCaptures`.
    start_pos := string.Pos(byte: start_byte, odd: start_odd)
    match_pos := string.Pos(byte: start_byte, odd: if full_unicode { false } else { start_odd })
    start_loc := rx.LocOfPos(match_pos)
    slice_budget := if step_limit > 0 && step_limit < u64(LiveRxDefaultSliceBudget) {
        Cast[i64](step_limit)
    } else {
        LiveRxDefaultSliceBudget
    }
    var sess := TierRxSession.New(&sc, compiled, start_loc, sticky, step_limit, slice_budget) else {
        return 2
    }
    if sess.stack.Len() == 0 || sess.vals.Len() == 0 {
        return 2
    }
    var dummy: u8 = 0
    b_ptr := if subj_bytes.Len() > 0 { raw.Addr(raw.Of(&subj_bytes[0])) } else { raw.Addr(raw.Of(&dummy)) }
    b_len := Cast[u64](subj_bytes.Len())
    var st := LiveRxNativeState(
        stack_ptr: Trunc[u64](raw.Addr(raw.OfMut[rx.StackEntry](mut sess.stack.ItemsMut()[0]))),
        stack_top: 0,
        stack_cap: sess.stack_cap,
        vals_ptr: Trunc[u64](raw.Addr(raw.OfMut[u64](mut sess.vals.ItemsMut()[0]))),
        vals_len: sess.vals_len,
        poll_ptr: 0,
        budget: sess.budget,
        start_loc: start_loc,
        resume_loc: sess.resume_loc,
        star_n: 0,
        scan_at: 0,
        resume_pc: 0,
        resume: 0,
        phase: 0,
        star_live: 0,
        sticky: if sticky { u32(1) } else { u32(0) },
        pad: 0,
    )
    for {
        st.stack_ptr = Trunc[u64](raw.Addr(raw.OfMut[rx.StackEntry](mut sess.stack.ItemsMut()[0])))
        st.stack_cap = sess.stack_cap
        st.vals_ptr = Trunc[u64](raw.Addr(raw.OfMut[u64](mut sess.vals.ItemsMut()[0])))
        st.vals_len = sess.vals_len
        st.budget = sess.budget
        st.resume = sess.resume
        st.resume_loc = sess.resume_loc
        res := CallRxNative(Trunc[uint](range.start), b_ptr, b_len, start_loc, mut st)
        sess.budget = st.budget
        sess.resume_loc = st.resume_loc
        action := sess.HandleYieldPoke(res, self.pk, slice_budget)
        match action {
            .Matched {
                rx.ConvertCaptures(&sc, subj_bytes, start_pos, start_unit, full_unicode, sess.vals.Items(), out_caps) else {
                    return 2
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
            .Resume {}
            .Interrupted { return 3 }
            .StepLimit {
                // If no host `regex_step_limit` is set, StackFull past MaxRxStackCap falls back to linear-time NFA.
                if step_limit == 0 {
                    return 2
                }
                return 4
            }
        }
    }
}

/// Live `TierHooks.ExecRegex` implementation: compiles eligible JS RegExp patterns lazily via `jit/rx`
/// and runs them natively over WTF-8 bytes, falling back cleanly (`2`) for unsupported features or non-x64.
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
    st_ro := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return 2
    }
    lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
    var g := lock_ref.Lock()
    defer g.Unlock()
    var status: u8 = 2
    call := LiveRxExecCall(
        table: table,
        pat_bytes: pat_bytes,
        flags_mask: flags_mask,
        subj_bytes: subj_bytes,
        start_byte: start_byte,
        start_odd: start_odd,
        start_unit: start_unit,
        sticky: sticky,
        step_limit: step_limit,
        out_caps: out_caps,
        status: mut status,
    )
    RtWithMut[LiveTierState, LiveRxExecCall](ctx, call, fn(st: mut LiveTierState, c: LiveRxExecCall) {
        LiveRxExecCall(
            table: tbl, pat_bytes: pb, flags_mask: fm, subj_bytes: sb,
            start_byte: st_b, start_odd: st_o, start_unit: st_u,
            sticky: stk, step_limit: lim, out_caps: caps, status: out_st,
        ) := c
        *out_st = st.ExecRegexInternal(tbl, pb, fm, sb, st_b, st_o, st_u, stk, lim, caps)
    })
    return status
}
