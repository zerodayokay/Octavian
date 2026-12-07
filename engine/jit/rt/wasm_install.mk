// `CodeKindWasmFn` installation, OS unwind registration (Win64 `.pdata` & Linux `.eh_frame`),
// W1A `N1` stack-map validation, hardware trap-table wiring (`oct_platform.fault`), and Tier-2 compile seam (`plan/W1.md`, `L-677`).
// 100% pure safe Mk (zero unsafe).

import front_wasm = oct_front.wasm
import helios_ir
import layout
import masm_x64
import oct_heap.stack
import oct_heap.trusted
import oct_platform.fault
import oct_platform.vm
import std.atomic
import wasm_jit = wasm

/// Aligned byte prefix placed immediately before every installed Wasm machine-code object
/// to hold Win64 `RUNTIME_FUNCTION` + `UNWIND_INFO` or Linux DWARF `.eh_frame` metadata.
const WasmUnwindPrefixBytes: int = 64

/// Byte length of the minimal x86-64 DWARF `.eh_frame` table (20B CIE + 36B FDE + 4B terminator).
const WasmLinuxEhFrameBytes: int = 60

/// Frame-descriptor kind for WebAssembly frames (`layout.FrameKindWasm == 6`).
const WasmFrameKind: u32 = u32(layout.FrameKindWasm)

/// One installed native WebAssembly code object owned by `LiveWasmState`.
struct LiveWasmCodeObject {
    range: vm.CodeRange
    code_index: u32
    func_id: u32
    has_traps: bool
    trap_count: u32
    smap_words: []u32
    retired: bool
}

/// True iff the current compilation target supports native x86-64 WebAssembly JIT execution (Win64 or Linux SysV).
export IsWasmJitSupported(): bool {
    return (Target.os == Os.Windows || Target.os == Os.Linux) && Target.arch == Arch.X64
}

// Builds Win64 `RUNTIME_FUNCTION` (12B at offset 0) and `UNWIND_INFO` (8B at offset 16) for a standard
// frame-pointer Wasm function or trampoline beginning with `push rbp` (1B) + `mov rbp, rsp` (3B).
BuildWasmWin64Prefix(region_bytes: u32, prefix_rva: u32, code_rva: u32, code_len: u32): ?[WasmUnwindPrefixBytes]u8 {
    if code_len <= 4 || code_rva > region_bytes || code_len > region_bytes - code_rva {
        return none
    }
    var info := UnwindInfo.Begin(4, UnwRbp)
    info.Code(4, UnwSetFrame, 0)
    info.Code(1, UnwPushNonvol, UnwRbp)
    info.Complete()
    template := info.Bytes()
    template_off: u32 = 16
    if Cast[int](template_off) + template.Len() > WasmUnwindPrefixBytes {
        return none
    }
    template_rva := prefix_rva +% template_off
    row := BuildUnwindFunction(region_bytes, code_rva, code_rva +% code_len, template_rva, &info) else {
        return none
    }
    var out: [WasmUnwindPrefixBytes]u8 = [0; WasmUnwindPrefixBytes]
    (mut out[0..UnwRuntimeFunctionBytes]).CopyFrom(row[..])
    (mut out[Cast[int](template_off)..Cast[int](template_off) + template.Len()]).CopyFrom(template)
    return some(out)
}

WriteLeU32(dst: mut []u8, off: int, v: u32) {
    dst[off] = Trunc[u8](v)
    dst[off + 1] = Trunc[u8](v >> 8)
    dst[off + 2] = Trunc[u8](v >> 16)
    dst[off + 3] = Trunc[u8](v >> 24)
}

WriteLeU64(dst: mut []u8, off: int, v: u64) {
    for i in 0..8 {
        dst[off + i] = Trunc[u8](v >> Cast[u64](i * 8))
    }
}

// Builds a valid x86-64 DWARF v1 `.eh_frame` record (20B CIE + 36B FDE + 4B zero terminator = 60B)
// describing `push rbp` (offset 1) + `mov rbp, rsp` (offset 4) for Linux/libgcc unwinding.
BuildWasmLinuxEhFramePrefix(code_start: u64, code_len: u32): [WasmUnwindPrefixBytes]u8 {
    var out: [WasmUnwindPrefixBytes]u8 = [0; WasmUnwindPrefixBytes]
    // CIE (bytes 0..20): length=16, CIE_id=0, version=1, aug="", code_align=1, data_align=-8(0x78), ret_reg=16(RIP).
    WriteLeU32(mut out[..], 0, 16)
    WriteLeU32(mut out[..], 4, 0)
    out[8] = 1
    out[9] = 0
    out[10] = 1
    out[11] = 0x78
    out[12] = 16
    // Initial CFA: DW_CFA_def_cfa (0x0C) reg 7 (RSP) off 8; DW_CFA_offset reg 16 (0x90) factor 1; 2x DW_CFA_nop.
    out[13] = 0x0C
    out[14] = 7
    out[15] = 8
    out[16] = 0x90
    out[17] = 1
    out[18] = 0
    out[19] = 0
    // FDE (bytes 20..56): length=32, CIE_pointer=24 (offset 24 back to offset 0), pc_begin(8B), pc_range(8B), CFA ops(12B).
    WriteLeU32(mut out[..], 20, 32)
    WriteLeU32(mut out[..], 24, 24)
    WriteLeU64(mut out[..], 28, code_start)
    WriteLeU64(mut out[..], 36, u64(code_len))
    // After `push rbp` (+1): CFA = RSP + 16, RBP saved at CFA - 16 (factor 2).
    out[44] = 0x41
    out[45] = 0x0E
    out[46] = 16
    out[47] = 0x86
    out[48] = 2
    // After `mov rbp, rsp` (+3): CFA register = RBP (6).
    out[49] = 0x43
    out[50] = 0x0D
    out[51] = 6
    // Remaining bytes 52..56 = DW_CFA_nop (0), bytes 56..60 = zero terminator CIE length (0).
    return out
}

// Ensures `self.spaces[0]` holds a live `CodeInstaller` + `ClusterCode` ready for Wasm code installation
// on BOTH Windows x64 (reusing `EnsureReady`) and Linux x64 (lazy fresh `CodeSpace` without Win64 JS stubs).
LiveTierState.EnsureCodeSpaceForWasm(mut self, table: mut trusted.CodeTable): layout.CompileError!void {
    if !IsWasmJitSupported() {
        fail helios_ir.UnsupportedError()
    }
    if self.closed {
        fail layout.CompileError.Internal()
    }
    if self.spaces.Len() > 0 {
        return
    }
    if Target.os == Os.Windows {
        try self.EnsureReady(table)
        return
    }
    try ReserveOptSpace(mut self.spaces, self.alloc)
    var inst := CodeInstaller.NewFresh(self.alloc, vm.MaxCodeRegions) else err {
        fail InstSpaceError(err)
    }
    onerr inst.Release()
    var cc := ClusterCode.New(self.alloc, self.cfg.cluster_id) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    onerr cc.Release()
    var opt_sp: ?LiveCodeSpace = some(LiveCodeSpace(inst: inst, cc: cc))
    self.spaces.Push(self.alloc, opt_sp) else {
        if s2 := opt_sp {
            LiveCodeSpace(inst: i2, cc: c2) := s2
            c2.Release()
            i2.Release()
        }
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
}

// Allocates `pages` contiguous 4 KiB pages inside Wasm's dedicated fresh-page chunk cursor (disjoint from JS chunks).
LiveTierState.AllocWasmPages(mut self, pages: int): layout.CompileError!(chunk: vm.Chunk, page_off: int) {
    page := Cast[int](vm.PageBytes)
    per_chunk := vm.CodeChunkBytes / page
    if pages <= 0 || pages > per_chunk {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    if cur := self.wasm.cur_chunk {
        if self.wasm.next_page + pages <= per_chunk {
            off := self.wasm.next_page * page
            self.wasm.next_page += pages
            return (chunk: cur, page_off: off)
        }
    }
    alloc := self.alloc
    sp := self.SpaceMut() else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    sp.cc.st.chunks.Reserve(alloc, 1) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    chunk := try sp.cc.TakeFreshBundleChunk(&sp.inst)
    self.wasm.cur_chunk = some(chunk)
    self.wasm.next_page = pages
    return (chunk: chunk, page_off: 0)
}

// Installs a finalized `CompiledWasmFunc` (function, import bridge, entry stub, or fast JS wrapper) following
// the strict O10 + W1A publication order:
//   1. Reserve `CodeKindWasmFn` in `CodeTable`
//   2. Relocate `Imm32CodeObject` (`FrameKindWasm = 6 | code_index`)
//   3. Write via lock-free `SplitChunk` -> `WriteFreshCode` -> `Finish`
//   4. Register OS unwind (Win64 `.pdata` or Linux `.eh_frame`)
//   5. Publish `CodeTable` code object
//   6. Validate any non-empty variable stack map via `stack.StageVariableStackMap` (W1A `N1`)
//   7. Publish `CodeMap` sorted range
//   8. Register absolute hardware trap sites into `oct_platform.fault.RegisterTrapSites`
LiveTierState.InstallWasmCodeObject(
    mut self,
    table: mut trusted.CodeTable,
    compiled: &wasm_jit.CompiledWasmFunc,
    smap_words: []u32,
    func_id: u32,
    name: str,
): layout.CompileError!LiveWasmCodeObject {
    try self.EnsureCodeSpaceForWasm(table)
    code_total := compiled.code.Len()
    code_len := Cast[int](compiled.code_len)
    if code_total <= 4 || code_len <= 4 || code_len > code_total {
        fail layout.CompileError.Verify()
    }
    prefix := WasmUnwindPrefixBytes
    total := prefix + code_total
    page := Cast[int](vm.PageBytes)
    pages := (total + page - 1) / page
    win_len := pages * page
    if win_len > vm.CodeChunkBytes || self.Space().IsNone() {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }

    var sc := self.a.Sub() else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    defer sc.Free()

    var staging := sc.Slice[u8](win_len) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    var targets := sc.Slice[u64](compiled.relocs.Len()) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    // Pre-reserve bookkeeping lists before touching CodeTable or CodeSpace.
    empty_smap := self.a.Slice[u32](0) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    self.owned_codes.Push(0) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    _ = self.owned_codes.Pop()
    zero_range := vm.CodeRange(start: 0, end: 0, code_index: 0, cluster_id: 0)
    self.wasm.code_objects.Push(LiveWasmCodeObject(
        range: zero_range,
        code_index: 0,
        func_id: 0,
        has_traps: false,
        trap_count: 0,
        smap_words: empty_smap[..],
        retired: false,
    )) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    _ = self.wasm.code_objects.Pop()

    resv := table.ReserveCodeObject(trusted.CodeKindWasmFn) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = table.CancelCodeObjectReservation(resv) }

    (chunk, page_off) := try self.AllocWasmPages(pages)
    staging.Fill(InstPad)
    start := chunk.Base() +% Trunc[u64](page_off + prefix)
    region_base := chunk.RegionChunk().Base()
    region_len := Trunc[u32](vm.CodeRegionBytes)
    prefix_rva := Trunc[u32]((chunk.Base() +% Trunc[u64](page_off)) -% region_base)
    code_rva := Trunc[u32](start -% region_base)

    var code_dst := mut staging[prefix..prefix + code_total]
    code_dst.CopyFrom(compiled.code)
    if compiled.relocs.Len() > 0 {
        for i, r in compiled.relocs {
            if r.kind != masm_x64.RelocKind.Imm32CodeObject {
                fail layout.CompileError.Verify()
            }
            targets[i] = u64(resv.Index())
        }
        reach := masm_x64.Reach(chunk: region_base, chunk_len: Trunc[u64](vm.CodeRegionBytes), far: false)
        try masm_x64.Relocate(code_dst, start, compiled.relocs, targets[..], &reach)
    }

    var unwind_bytes := 0
    if Target.os == Os.Windows {
        win_pfx := BuildWasmWin64Prefix(region_len, prefix_rva, code_rva, compiled.code_len) else {
            fail layout.CompileError.Verify()
        }
        (mut staging[0..prefix]).CopyFrom(win_pfx[..])
        unwind_bytes = UnwRuntimeFunctionBytes
    } else if Target.os == Os.Linux {
        lin_pfx := BuildWasmLinuxEhFramePrefix(start, compiled.code_len)
        (mut staging[0..prefix]).CopyFrom(lin_pfx[..])
        unwind_bytes = WasmLinuxEhFrameBytes
    }

    try self.WriteChunkLockFree(chunk, page_off, staging[..], prefix, code_len, 0, unwind_bytes)

    range := vm.CodeRange(
        start: start,
        end: start +% Trunc[u64](code_len),
        code_index: resv.Index(),
        cluster_id: self.cfg.cluster_id,
    )
    if !table.PublishReservedCodeObject(resv, start) {
        fail layout.CompileError.Internal()
    }

    // W1A `N1` invariant: validate any non-empty Wasm stack map before publishing into CodeMap or fault trap table.
    var owned_smap: []u32 = empty_smap[..]
    if smap_words.Len() > 0 {
        _ = stack.StageVariableStackMap(&*table, range, WasmFrameKind, smap_words) else {
            _ = table.FreeEntry(resv.Index())
            fail layout.CompileError.Verify()
        }
        var smap_copy := self.a.Slice[u32](smap_words.Len()) else {
            _ = table.FreeEntry(resv.Index())
            fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
        }
        smap_copy.CopyFrom(smap_words)
        owned_smap = smap_copy[..]
    }

    ranges := [range]
    sp2 := self.Space() else {
        _ = table.FreeEntry(resv.Index())
        fail layout.CompileError.Internal()
    }
    sp2.inst.PublishRanges(ranges[..]) else err {
        _ = table.FreeEntry(resv.Index())
        fail err
    }

    // Convert relative `TrapSiteOffset` records to absolute RX addresses and publish into `oct_platform.fault`.
    nt := compiled.trap_sites.Len()
    var trap_count: u32 = 0
    if nt > 0 {
        var abs_sites := sc.Slice[fault.TrapSite](nt) else {
            _ = table.FreeEntry(resv.Index())
            fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
        }
        for i in 0..nt {
            ts := compiled.trap_sites[i]
            if Cast[int](ts.fault_off) >= code_len || Cast[int](ts.handler_off) >= code_len || ts.kind == 0 {
                _ = table.FreeEntry(resv.Index())
                fail layout.CompileError.Verify()
            }
            abs_sites[i] = fault.TrapSite(
                fault_pc: start +% u64(ts.fault_off),
                handler_pc: start +% u64(ts.handler_off),
                kind: ts.kind,
            )
        }
        if !fault.RegisterTrapSites(abs_sites[..]) {
            _ = table.FreeEntry(resv.Index())
            fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
        }
        trap_count = Trunc[u32](nt)
        // relaxed; monotonic telemetry counter read by LiveWasmStats
        _ = self.wasm.trap_sites_registered.FetchAdd(trap_count, atomic.Relaxed)
    }

    obj := LiveWasmCodeObject(
        range: range,
        code_index: resv.Index(),
        func_id: func_id,
        has_traps: trap_count > 0,
        trap_count: trap_count,
        smap_words: owned_smap,
        retired: false,
    )
    self.owned_codes.Push(resv.Index()) else {
        if obj.has_traps {
            _ = fault.UnregisterTrapRange(range.start, range.end)
        }
        _ = table.FreeEntry(resv.Index())
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    self.wasm.code_objects.Push(obj) else {
        if obj.has_traps {
            _ = fault.UnregisterTrapRange(range.start, range.end)
        }
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    EtwEmitMethodEvent(
        self.etw_sink,
        self.etw_ctx,
        EtwMethodEventKind.Load,
        range.start,
        Trunc[u32](range.end -% range.start),
        range.code_index,
        func_id,
        trusted.CodeKindWasmFn,
        name,
    )
    return obj
}

// Mandatory O10 + W1A teardown step 1: unregisters EVERY Wasm trap site range via `fault.UnregisterTrapRange`
// BEFORE `UnregisterUnwind` and `CodeSpace.Release` free any executable chunks.
LiveTierState.UnregisterAllWasmTraps(mut self) {
    for i in 0..self.wasm.code_objects.Len() {
        co := mut self.wasm.code_objects[i]
        if co.has_traps {
            _ = fault.UnregisterTrapRange(co.range.start, co.range.end)
            co.has_traps = false
        }
        if !co.retired {
            co.retired = true
            EtwEmitMethodEvent(
                self.etw_sink,
                self.etw_ctx,
                EtwMethodEventKind.Unload,
                co.range.start,
                Trunc[u32](co.range.end -% co.range.start),
                co.code_index,
                co.func_id,
                trusted.CodeKindWasmFn,
                "oct:wasm",
            )
        }
    }
}

/// Compiles defined function `def_func_idx` for Tier-2 promotion (invoked by `WasmHelperTierUp`)
/// using the Tier 2 `Helios-Wasm O2` optimizing SSA compiler (`L-685`, `plan/W1.md`).
export CompileWasmTier2(
    a: &Arena,
    m: &front_wasm.WasmModule,
    def_func_idx: u32,
    opts: wasm_jit.CompileOptions,
): wasm_jit.WasmCompileError!wasm_jit.CompiledWasmFunc from a {
    return try wasm_jit.CompileHeliosO2(a, m, def_func_idx, opts)
}
