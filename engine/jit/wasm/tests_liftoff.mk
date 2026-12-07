// Unit tests for `oct_jit.wasm`: frozen `WasmVmCtx`/`WasmTableSlot`/`WasmArgSlot`/`WasmHelperTable`
// layout verification via `mem.OffsetOf`, `FrameKindWasm = 6` prologue verification, zero-branch guard-page
// trap recording vs explicit-bounds memory mode, control flow & `br_table`, direct/indirect/tail calls,
// all scalar Core 2.0 ops across `Baseline`/`V2`/`V3`, large-frame probing, and Win64/SysV trampolines.

import layout
import masm_x64
import oct_front.wasm
import oct_platform.cpu
import std.mem

// --- Minimal Wasm Binary Builder for Tests ---

struct WBin {
    out: List[u8]
}

WBin.New(a: &Arena): WBin from a {
    return WBin(out: List[u8].New(a))
}

WBin.B(mut self, v: u8) {
    // INVARIANT W1-TEST: bounded test-builder arena allocation does not OOM.
    self.out.Push(v).Must()
}

WBin.Bytes(mut self, xs: []u8) {
    // INVARIANT W1-TEST: bounded test-builder arena allocation does not OOM.
    self.out.Extend(xs).Must()
}

WBin.Header(mut self) {
    self.Bytes(wasm.WasmMagic[..])
    self.Bytes(wasm.WasmVersion1[..])
}

WBin.U32(mut self, val: u32) {
    var v := val
    for {
        var b := Trunc[u8](v & 0x7F)
        v = v >> 7
        if v != 0 {
            b = b | 0x80
        }
        self.B(b)
        if v == 0 {
            break
        }
    }
}

WBin.I32(mut self, val: i32) {
    var v := val
    for {
        var b := Trunc[u8](Trunc[u32](v) & 0x7F)
        v = v >> 7
        done := (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0)
        if !done {
            b = b | 0x80
        }
        self.B(b)
        if done {
            break
        }
    }
}

WBin.I64(mut self, val: i64) {
    var v := val
    for {
        var b := Trunc[u8](Trunc[u64](v) & 0x7F)
        v = v >> 7
        done := (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0)
        if !done {
            b = b | 0x80
        }
        self.B(b)
        if done {
            break
        }
    }
}

WBin.Name(mut self, s: str) {
    bs := s.AsBytes()
    self.U32(Trunc[u32](bs.Len()))
    self.Bytes(bs)
}

WBin.Sec(mut self, id: u8, payload: []u8) {
    self.B(id)
    self.U32(Trunc[u32](payload.Len()))
    self.Bytes(payload)
}

WBin.MemArg(mut self, align: u32, offset: u32) {
    self.U32(align)
    self.U32(offset)
}

WBin.F32Const(mut self, bits: u32) {
    self.B(wasm.OpF32Const)
    self.B(Trunc[u8](bits))
    self.B(Trunc[u8](bits >> 8))
    self.B(Trunc[u8](bits >> 16))
    self.B(Trunc[u8](bits >> 24))
}

WBin.F64Const(mut self, bits: u64) {
    self.B(wasm.OpF64Const)
    for i in 0..8 {
        self.B(Trunc[u8](bits >> Cast[u64](i * 8)))
    }
}

WBin.V128Const(mut self, lo: u64, hi: u64) {
    self.B(wasm.OpPrefixFd)
    self.U32(wasm.SimdV128Const)
    for i in 0..8 {
        self.B(Trunc[u8](lo >> Cast[u64](i * 8)))
    }
    for i in 0..8 {
        self.B(Trunc[u8](hi >> Cast[u64](i * 8)))
    }
}

WBin.Done(self): []u8 from self {
    WBin(out) := self
    return out.Done()[..]
}

// Builds a single-function module with optional 1-page memory.
BuildTestModule(
    a: &Arena,
    params: []u8,
    results: []u8,
    locals: []u8,
    code: []u8,
    with_mem: bool,
): []u8 from a {
    var m := WBin.New(a)
    m.Header()

    var tsec := WBin.New(a)
    tsec.U32(1)
    tsec.B(0x60)
    tsec.U32(Trunc[u32](params.Len()))
    tsec.Bytes(params)
    tsec.U32(Trunc[u32](results.Len()))
    tsec.Bytes(results)
    m.Sec(wasm.SecType, tsec.out.Items())

    var fsec := WBin.New(a)
    fsec.U32(1)
    fsec.U32(0)
    m.Sec(wasm.SecFunction, fsec.out.Items())

    if with_mem {
        var msec := WBin.New(a)
        msec.U32(1)
        msec.B(0x00)
        msec.U32(1)
        m.Sec(wasm.SecMemory, msec.out.Items())
    }

    var body := WBin.New(a)
    body.Bytes(locals)
    body.Bytes(code)
    var csec := WBin.New(a)
    csec.U32(1)
    csec.U32(Trunc[u32](body.out.Len()))
    csec.Bytes(body.out.Items())
    m.Sec(wasm.SecCode, csec.out.Items())
    return m.Done()
}

BuildFuncType(alloc: &Alloc, params: []wasm.ValType, results: []wasm.ValType): wasm.FuncType from alloc {
    var ps := HeapList[wasm.ValType].New(alloc)
    for p in params {
        // INVARIANT W1-TEST: bounded test fixture param list allocation does not OOM.
        ps.Push(alloc, p).Must()
    }
    var rs := HeapList[wasm.ValType].New(alloc)
    for r in results {
        // INVARIANT W1-TEST: bounded test fixture result list allocation does not OOM.
        rs.Push(alloc, r).Must()
    }
    return wasm.FuncType(params: ps, results: rs)
}

ReadLeU32(bs: []u8, off: int): u32 {
    return u32(bs[off]) | (u32(bs[off + 1]) << 8) | (u32(bs[off + 2]) << 16) | (u32(bs[off + 3]) << 24)
}

// --- Test 1: Frozen `WasmVmCtx`, `WasmTableSlot`, `WasmArgSlot`, `WasmHelperTable` Offsets ---

test "wasm_abi_frozen_offsets_exact" {
    Assert(SizeOf[WasmVmCtx]() == 128)
    Assert(WasmVmCtxBytes == 128)
    Assert(OffVmMem0Base == 0 && OffVmMem0Base == Trunc[i32](mem.OffsetOf[WasmVmCtx]("mem0_base")))
    Assert(OffVmMem0Size == 8 && OffVmMem0Size == Trunc[i32](mem.OffsetOf[WasmVmCtx]("mem0_size")))
    Assert(OffVmGlobalsPtr == 16 && OffVmGlobalsPtr == Trunc[i32](mem.OffsetOf[WasmVmCtx]("globals_ptr")))
    Assert(OffVmFuncTablePtr == 24 && OffVmFuncTablePtr == Trunc[i32](mem.OffsetOf[WasmVmCtx]("func_table_ptr")))
    Assert(OffVmFuncCtxPtr == 32 && OffVmFuncCtxPtr == Trunc[i32](mem.OffsetOf[WasmVmCtx]("func_ctx_ptr")))
    Assert(OffVmTable0Base == 40 && OffVmTable0Base == Trunc[i32](mem.OffsetOf[WasmVmCtx]("table0_base")))
    Assert(OffVmTable0Len == 48 && OffVmTable0Len == Trunc[i32](mem.OffsetOf[WasmVmCtx]("table0_len")))
    Assert(OffVmTierBudgets == 56 && OffVmTierBudgets == Trunc[i32](mem.OffsetOf[WasmVmCtx]("tier_budgets_ptr")))
    Assert(OffVmHelpersPtr == 64 && OffVmHelpersPtr == Trunc[i32](mem.OffsetOf[WasmVmCtx]("helpers_ptr")))
    Assert(OffVmStackLimit == 72 && OffVmStackLimit == Trunc[i32](mem.OffsetOf[WasmVmCtx]("stack_limit")))
    Assert(OffVmTrapCode == 80 && OffVmTrapCode == Trunc[i32](mem.OffsetOf[WasmVmCtx]("trap_code")))
    Assert(OffVmInstanceId == 88 && OffVmInstanceId == Trunc[i32](mem.OffsetOf[WasmVmCtx]("instance_id_flags")))
    Assert(OffVmEnvPtr == 96 && OffVmEnvPtr == Trunc[i32](mem.OffsetOf[WasmVmCtx]("env_ptr")))
    Assert(OffVmRetBuf == 104 && OffVmRetBuf == Trunc[i32](mem.OffsetOf[WasmVmCtx]("ret_buf")))
    Assert(OffVmMemTablePtr == 112 && OffVmMemTablePtr == Trunc[i32](mem.OffsetOf[WasmVmCtx]("mem_table_ptr")))
    Assert(OffVmReserved120 == 120 && OffVmReserved120 == Trunc[i32](mem.OffsetOf[WasmVmCtx]("reserved120")))

    Assert(SizeOf[WasmTableSlot]() == 32 && WasmTableSlotBytes == 32)
    Assert(OffSlotSigId == 0 && OffSlotSigId == Trunc[i32](mem.OffsetOf[WasmTableSlot]("sig_id")))
    Assert(OffSlotTargetPc == 8 && OffSlotTargetPc == Trunc[i32](mem.OffsetOf[WasmTableSlot]("target_pc")))
    Assert(OffSlotTargetCtx == 16 && OffSlotTargetCtx == Trunc[i32](mem.OffsetOf[WasmTableSlot]("target_ctx")))
    Assert(OffSlotRefWord == 24 && OffSlotRefWord == Trunc[i32](mem.OffsetOf[WasmTableSlot]("ref_word")))

    Assert(SizeOf[WasmArgSlot]() == 16 && WasmArgSlotBytes == 16)
    Assert(OffValLo == 0 && OffValLo == Trunc[i32](mem.OffsetOf[WasmArgSlot]("lo")))
    Assert(OffValHi == 8 && OffValHi == Trunc[i32](mem.OffsetOf[WasmArgSlot]("hi")))

    Assert(SizeOf[WasmHelperTable]() == 136 && WasmHelperTableBytes == 136)
    Assert(OffHelperMemGrow == 0 && OffHelperMemGrow == Trunc[i32](mem.OffsetOf[WasmHelperTable]("mem_grow")))
    Assert(OffHelperMemCopy == 8 && OffHelperMemCopy == Trunc[i32](mem.OffsetOf[WasmHelperTable]("mem_copy")))
    Assert(OffHelperMemFill == 16 && OffHelperMemFill == Trunc[i32](mem.OffsetOf[WasmHelperTable]("mem_fill")))
    Assert(OffHelperMemInit == 24 && OffHelperMemInit == Trunc[i32](mem.OffsetOf[WasmHelperTable]("mem_init")))
    Assert(OffHelperDataDrop == 32 && OffHelperDataDrop == Trunc[i32](mem.OffsetOf[WasmHelperTable]("data_drop")))
    Assert(OffHelperTableGet == 40 && OffHelperTableGet == Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_get")))
    Assert(OffHelperTableSet == 48 && OffHelperTableSet == Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_set")))
    Assert(OffHelperTableSize == 56 && OffHelperTableSize == Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_size")))
    Assert(OffHelperTableGrow == 64 && OffHelperTableGrow == Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_grow")))
    Assert(OffHelperTableFill == 72 && OffHelperTableFill == Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_fill")))
    Assert(OffHelperTableCopy == 80 && OffHelperTableCopy == Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_copy")))
    Assert(OffHelperTableInit == 88 && OffHelperTableInit == Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_init")))
    Assert(OffHelperElemDrop == 96 && OffHelperElemDrop == Trunc[i32](mem.OffsetOf[WasmHelperTable]("elem_drop")))
    Assert(OffHelperTierUp == 104 && OffHelperTierUp == Trunc[i32](mem.OffsetOf[WasmHelperTable]("tier_up")))
    Assert(OffHelperCallImport == 112 && OffHelperCallImport == Trunc[i32](mem.OffsetOf[WasmHelperTable]("call_import")))
    Assert(OffHelperTrapReport == 120 && OffHelperTrapReport == Trunc[i32](mem.OffsetOf[WasmHelperTable]("trap_report")))
    Assert(OffHelperRefFunc == 128 && OffHelperRefFunc == Trunc[i32](mem.OffsetOf[WasmHelperTable]("ref_func")))
}

// --- Test 2: Direct Wasm Calling Convention & Overflow Layout ---

test "wasm_abi_calling_convention_overflow" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    params := [
        wasm.ValType.I32, wasm.ValType.I64, wasm.ValType.I32, wasm.ValType.I64,
        wasm.ValType.FuncRef, wasm.ValType.ExternRef, wasm.ValType.I32, wasm.ValType.I64,
        wasm.ValType.F32, wasm.ValType.F64, wasm.ValType.V128, wasm.ValType.F32,
        wasm.ValType.F64, wasm.ValType.V128, wasm.ValType.F32, wasm.ValType.F64,
        wasm.ValType.V128, wasm.ValType.F64,
    ]
    results := [
        wasm.ValType.I32, wasm.ValType.I64, wasm.ValType.I32, wasm.ValType.I64, wasm.ValType.I32,
        wasm.ValType.F32, wasm.ValType.F64, wasm.ValType.V128, wasm.ValType.F64, wasm.ValType.V128,
    ]
    abi := ComputeFuncAbi(a, params[..], results[..]).Must()
    // 8 GPR-class params -> 6 in regs + 2 overflow; 10 XMM-class params -> 8 in regs + 2 overflow => 4 overflow params!
    Assert(abi.param_overflow_slots == 4)
    // 5 GPR-class results -> 4 in regs + 1 overflow; 5 XMM-class results -> 4 in regs + 1 overflow => 2 overflow results!
    Assert(abi.result_overflow_slots == 2)
    Assert(abi.params[0].kind == AbiLocKind.Gpr && abi.params[0].gpr == masm_x64.Gpr.Rdi)
    Assert(abi.params[5].kind == AbiLocKind.Gpr && abi.params[5].gpr == masm_x64.Gpr.R9)
    Assert(abi.params[6].kind == AbiLocKind.Overflow && abi.params[6].overflow_idx == 0)
    Assert(abi.params[7].kind == AbiLocKind.Overflow && abi.params[7].overflow_idx == 1)
    Assert(abi.params[8].kind == AbiLocKind.Xmm && abi.params[8].xmm == masm_x64.Xmm.X0)
    Assert(abi.params[15].kind == AbiLocKind.Xmm && abi.params[15].xmm == masm_x64.Xmm.X7)
    Assert(abi.params[16].kind == AbiLocKind.Overflow && abi.params[16].overflow_idx == 2)
    Assert(abi.params[17].kind == AbiLocKind.Overflow && abi.params[17].overflow_idx == 3)
    Assert(abi.results[0].kind == AbiLocKind.Gpr && abi.results[0].gpr == masm_x64.Gpr.Rax)
    Assert(abi.results[4].kind == AbiLocKind.Overflow && abi.results[4].overflow_idx == 0)
    Assert(abi.results[9].kind == AbiLocKind.Overflow && abi.results[9].overflow_idx == 1)

    var ft1 := BuildFuncType(alloc, [wasm.ValType.I32][..], [wasm.ValType.I32][..])
    defer ft1.Free(alloc)
    var ft2 := BuildFuncType(alloc, [wasm.ValType.I64][..], [wasm.ValType.I32][..])
    defer ft2.Free(alloc)
    s1 := CanonicalSigId(&ft1)
    s2 := CanonicalSigId(&ft2)
    Assert(s1 != 0 && s2 != 0 && s1 != s2)
}

// --- Test 3: `FrameKindWasm = 6` Prologue Bytes & Alignment ---

test "liftoff_prologue_frame_kind_wasm" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var body := WBin.New(a)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpLocalGet)
    body.U32(1)
    body.B(wasm.OpI32Add)
    body.B(wasm.OpEnd)
    bytes := BuildTestModule(a, b"\x7F\x7F", b"\x7F", b"\x00", body.out.Items(), false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    var opts := CompileOptions.Default(cpu.FeatureSet.V3, TargetOs.Windows)
    opts.code_index = 0x1234
    compiled := CompileLiftoff(a, &m, 0, opts).Must()
    Assert(compiled.tier == WasmTier.Liftoff)
    Assert(compiled.func_idx == 0)
    Assert(compiled.frame_bytes % 16 == 8)
    Assert(compiled.code_len >= 10)
    // Verify exact prologue: `55` (push rbp), `48 89 E5` (mov rbp, rsp), `68 <desc>` (push imm32).
    Assert(compiled.code[0] == 0x55)
    Assert(compiled.code[1] == 0x48 && compiled.code[2] == 0x89 && compiled.code[3] == 0xE5)
    Assert(compiled.code[4] == 0x68)
    expected_desc := (layout.FrameKindWasm << 28) | 0x1234
    Assert(ReadLeU32(compiled.code, 5) == expected_desc)
    // Verify `Imm32CodeObject` relocation recorded at byte 5.
    var saw_desc_reloc := false
    for r in compiled.relocs {
        if r.kind == masm_x64.RelocKind.Imm32CodeObject && r.at == 5 && r.arg == 0x1234 {
            saw_desc_reloc = true
        }
    }
    Assert(saw_desc_reloc)
}

// --- Test 4: Guarded Zero-Branch Trap Sites vs Explicit-Bounds Memory Mode ---

test "liftoff_guarded_vs_explicit_memory_all_23_ops" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var body := WBin.New(a)
    // All 14 scalar loads (including large unsigned offset >= 0x8000_0000 on first load!).
    loads := [
        wasm.OpI32Load, wasm.OpI64Load, wasm.OpF32Load, wasm.OpF64Load,
        wasm.OpI32Load8S, wasm.OpI32Load8U, wasm.OpI32Load16S, wasm.OpI32Load16U,
        wasm.OpI64Load8S, wasm.OpI64Load8U, wasm.OpI64Load16S, wasm.OpI64Load16U,
        wasm.OpI64Load32S, wasm.OpI64Load32U,
    ]
    for i, op in loads {
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(op)
        off: u32 = if i == 0 { 0x9000_0000 } else if i == 1 { 64 } else { 0 }
        body.MemArg(0, off)
        body.B(wasm.OpDrop)
    }
    // All 9 scalar stores (including large unsigned offset >= 0x8000_0000 on first store!).
    stores := [
        wasm.OpI32Store, wasm.OpI64Store, wasm.OpF32Store, wasm.OpF64Store,
        wasm.OpI32Store8, wasm.OpI32Store16, wasm.OpI64Store8, wasm.OpI64Store16, wasm.OpI64Store32,
    ]
    for i, op in stores {
        body.B(wasm.OpLocalGet)
        body.U32(0)
        if op == wasm.OpI32Store || op == wasm.OpI32Store8 || op == wasm.OpI32Store16 {
            body.B(wasm.OpI32Const)
            body.I32(42)
        } else if op == wasm.OpF32Store {
            body.F32Const(0x3F80_0000)
        } else if op == wasm.OpF64Store {
            body.F64Const(0x3FF0_0000_0000_0000)
        } else {
            body.B(wasm.OpI64Const)
            body.I64(99)
        }
        body.B(op)
        off: u32 = if i == 0 { 0xA000_0000 } else { 16 }
        body.MemArg(0, off)
    }
    body.B(wasm.OpEnd)
    bytes := BuildTestModule(a, b"\x7F", b"", b"\x00", body.out.Items(), true)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    // Guarded mode: exact 23 hardware trap sites with strictly increasing PCs & valid handler.
    var g_opts := CompileOptions.Default(cpu.FeatureSet.V3, TargetOs.Windows)
    g_opts.guarded_mem0 = true
    g_res := CompileLiftoff(a, &m, 0, g_opts).Must()
    Assert(g_res.trap_sites.Len() == 23)
    var prev_pc: u32 = 0
    for i, ts in g_res.trap_sites {
        Assert(ts.kind == TrapOutOfBounds)
        Assert(ts.fault_off < g_res.code_len)
        Assert(ts.handler_off < g_res.code_len)
        if i > 0 {
            Assert(ts.fault_off > prev_pc)
        }
        prev_pc = ts.fault_off
    }

    // Explicit-bounds (Compact) mode: 0 hardware trap sites, larger emitted code due to explicit checks.
    var c_opts := CompileOptions.Default(cpu.FeatureSet.V3, TargetOs.Linux)
    c_opts.guarded_mem0 = false
    c_res := CompileLiftoff(a, &m, 0, c_opts).Must()
    Assert(c_res.trap_sites.Len() == 0)
    Assert(c_res.code_len > g_res.code_len)
}

// --- Test 5: Control Flow, Multi-Value Blocks, `br_table`, and Polymorphic Dead Code ---

test "liftoff_control_flow_br_table_and_dead_code" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var body := WBin.New(a)
    // First test a loop with 0-arity `br_if` backward edge.
    body.B(wasm.OpLoop)
    body.B(0x40)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpI32Const)
    body.I32(1)
    body.B(wasm.OpI32Sub)
    body.B(wasm.OpLocalTee)
    body.U32(0)
    body.B(wasm.OpBrIf)
    body.U32(0)
    body.B(wasm.OpEnd)

    // Nested blocks all carrying `(result i32)` so `br_table [0, 1, 2] default 1` has uniform `[i32]` label types.
    body.B(wasm.OpBlock)
    body.B(0x7F)
    body.B(wasm.OpBlock)
    body.B(0x7F)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpIf)
    body.B(0x7F)
    //   br_table [0, 1, 2] default 1
    body.B(wasm.OpI32Const)
    body.I32(10)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpBrTable)
    body.U32(3)
    body.U32(0)
    body.U32(1)
    body.U32(2)
    body.U32(1)
    //   polymorphic dead code after br_table (including nested dead if/else/simd)
    body.B(wasm.OpUnreachable)
    body.B(wasm.OpIf)
    body.B(0x40)
    body.V128Const(1, 2)
    body.B(wasm.OpDrop)
    body.B(wasm.OpElse)
    body.B(wasm.OpNop)
    body.B(wasm.OpEnd)
    body.B(wasm.OpElse)
    //   if without else inside else arm
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpIf)
    body.B(0x40)
    body.B(wasm.OpNop)
    body.B(wasm.OpEnd)
    //   multi-value br_if to outer block
    body.B(wasm.OpI32Const)
    body.I32(20)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpBrIf)
    body.U32(2)
    body.B(wasm.OpEnd)
    body.B(wasm.OpEnd)
    body.B(wasm.OpEnd)
    body.B(wasm.OpEnd)

    bytes := BuildTestModule(a, b"\x7F", b"\x7F", b"\x00", body.out.Items(), false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    for fs in [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3] {
        compiled := CompileLiftoff(a, &m, 0, CompileOptions.Default(fs, TargetOs.Windows)).Must()
        // Jump table placed after code_len -> total code bytes > code_len!
        Assert(compiled.code.Len() > Cast[int](compiled.code_len))
    }
}

// --- Test 6: Direct `call`, `call_indirect`, `return_call`, `return_call_indirect`, Overflow Args ---

test "liftoff_calls_indirect_and_tail_calls" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var mod := WBin.New(a)
    mod.Header()
    // Type 0: (i32, i32) -> (i32, i32)
    // Type 1: (8 x i32, 9 x f64) -> (i32, i32) (exercises stack overflow params!)
    var tsec := WBin.New(a)
    tsec.U32(2)
    tsec.B(0x60)
    tsec.U32(2)
    tsec.Bytes(b"\x7F\x7F")
    tsec.U32(2)
    tsec.Bytes(b"\x7F\x7F")
    tsec.B(0x60)
    tsec.U32(17)
    for _ in 0..8 {
        tsec.B(0x7F)
    }
    for _ in 0..9 {
        tsec.B(0x7C)
    }
    tsec.U32(2)
    tsec.Bytes(b"\x7F\x7F")
    mod.Sec(wasm.SecType, tsec.out.Items())

    // Function section: 4 funcs (0: type 0 callee, 1: type 1 overflow callee, 2: type 0 caller, 3: type 0 tail caller)
    var fsec := WBin.New(a)
    fsec.U32(4)
    fsec.U32(0)
    fsec.U32(1)
    fsec.U32(0)
    fsec.U32(0)
    mod.Sec(wasm.SecFunction, fsec.out.Items())

    // Table 0: funcref min 4
    var tabsec := WBin.New(a)
    tabsec.U32(1)
    tabsec.B(0x70)
    tabsec.B(0x00)
    tabsec.U32(4)
    mod.Sec(wasm.SecTable, tabsec.out.Items())

    // Code bodies
    var csec := WBin.New(a)
    csec.U32(4)

    // Func 0: swap (a, b) -> (b, a)
    var b0 := WBin.New(a)
    b0.B(0x00)
    b0.B(wasm.OpLocalGet)
    b0.U32(1)
    b0.B(wasm.OpLocalGet)
    b0.U32(0)
    b0.B(wasm.OpEnd)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())

    // Func 1: overflow callee returning (local 7, local 0)
    var b1 := WBin.New(a)
    b1.B(0x00)
    b1.B(wasm.OpLocalGet)
    b1.U32(7)
    b1.B(wasm.OpLocalGet)
    b1.U32(0)
    b1.B(wasm.OpEnd)
    csec.U32(Trunc[u32](b1.out.Len()))
    csec.Bytes(b1.out.Items())

    // Func 2: calls func 0, calls func 1 (overflow), call_indirect type 0, then return_call_indirect type 0
    var b2 := WBin.New(a)
    b2.B(0x00)
    b2.B(wasm.OpLocalGet)
    b2.U32(0)
    b2.B(wasm.OpLocalGet)
    b2.U32(1)
    b2.B(wasm.OpCall)
    b2.U32(0)
    b2.B(wasm.OpDrop)
    b2.B(wasm.OpDrop)
    for k in 0..8 {
        b2.B(wasm.OpI32Const)
        b2.I32(Trunc[i32](k))
    }
    for _ in 0..9 {
        b2.F64Const(0x3FF0_0000_0000_0000)
    }
    b2.B(wasm.OpCall)
    b2.U32(1)
    b2.B(wasm.OpI32Const)
    b2.I32(0)
    b2.B(wasm.OpCallIndirect)
    b2.U32(0)
    b2.U32(0)
    b2.B(wasm.OpI32Const)
    b2.I32(0)
    b2.B(wasm.OpReturnCallIndirect)
    b2.U32(0)
    b2.U32(0)
    b2.B(wasm.OpEnd)
    csec.U32(Trunc[u32](b2.out.Len()))
    csec.Bytes(b2.out.Items())

    // Func 3: true O(1) tail call to func 0 + overflow tail call fallback path via `if`
    var b3 := WBin.New(a)
    b3.B(0x00)
    b3.B(wasm.OpLocalGet)
    b3.U32(0)
    b3.B(wasm.OpIf)
    b3.B(0x40)
    for k in 0..8 {
        b3.B(wasm.OpI32Const)
        b3.I32(Trunc[i32](k))
    }
    for _ in 0..9 {
        b3.F64Const(0x4000_0000_0000_0000)
    }
    b3.B(wasm.OpReturnCall)
    b3.U32(1)
    b3.B(wasm.OpEnd)
    b3.B(wasm.OpLocalGet)
    b3.U32(1)
    b3.B(wasm.OpLocalGet)
    b3.U32(0)
    b3.B(wasm.OpReturnCall)
    b3.U32(0)
    b3.B(wasm.OpEnd)
    csec.U32(Trunc[u32](b3.out.Len()))
    csec.Bytes(b3.out.Items())

    mod.Sec(wasm.SecCode, csec.out.Items())
    var m := wasm.ValidateModule(alloc, mod.Done()).Must()
    defer m.Free(alloc)

    for fi in 0..4 {
        for os in [TargetOs.Windows, TargetOs.Linux] {
            res := CompileLiftoff(a, &m, Trunc[u32](fi), CompileOptions.Default(cpu.FeatureSet.V3, os)).Must()
            Assert(res.code_len > 0)
            Assert(res.frame_bytes % 16 == 8)
        }
    }
}

// Finds the first byte offset of `needle` in `haystack`, or `-1` if absent.
FindBytes(haystack: []u8, needle: []u8): int {
    if needle.Len() == 0 || needle.Len() > haystack.Len() {
        return -1
    }
    limit := haystack.Len() - needle.Len() + 1
    for i in 0..limit {
        var ok := true
        for j in 0..needle.Len() {
            if haystack[i + j] != needle[j] {
                ok = false
                break
            }
        }
        if ok {
            return i
        }
    }
    return -1
}

// --- Test B1: Import Bridge Multi-Value Return Unpack Order (Register Loads BEFORE Overflow Compaction) ---

test "wasm_b1_import_bridge_multivalue_order" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    empty_p: [0]wasm.ValType = []
    // 5-i32 return signature: results 0..3 -> GPRs [rax, rdx, rcx, rsi], result 4 -> Overflow(0) at ret_buf[0].
    res_i32 := [wasm.ValType.I32, wasm.ValType.I32, wasm.ValType.I32, wasm.ValType.I32, wasm.ValType.I32]
    var ft_i32 := BuildFuncType(alloc, empty_p[..], res_i32[..])
    defer ft_i32.Free(alloc)

    // 5-f64 return signature: results 0..3 -> XMMs [xmm0..xmm3], result 4 -> Overflow(0) at ret_buf[0].
    res_f64 := [wasm.ValType.F64, wasm.ValType.F64, wasm.ValType.F64, wasm.ValType.F64, wasm.ValType.F64]
    var ft_f64 := BuildFuncType(alloc, empty_p[..], res_f64[..])
    defer ft_f64.Free(alloc)

    // Assemble exact reference machine-code patterns using `masm_x64`.
    var p_load_eax := masm_x64.Asm.NewFor(a, cpu.FeatureSet.V3)
    p_load_eax.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, MemOff(masm_x64.Gpr.R10, OffZero))
    p_load_eax.enc.Finish().Must()

    var p_load_xmm0 := masm_x64.Asm.NewFor(a, cpu.FeatureSet.V3)
    p_load_xmm0.enc.SseLoad(masm_x64.VecMove.Movsd, masm_x64.Xmm.X0, MemOff(masm_x64.Gpr.R10, OffZero))
    p_load_xmm0.enc.Finish().Must()

    var p_store_ovf0 := masm_x64.Asm.NewFor(a, cpu.FeatureSet.V3)
    p_store_ovf0.enc.SseStore(masm_x64.VecMove.Movdqu, MemOff(masm_x64.Gpr.R10, OffZero), XmmScratch)
    p_store_ovf0.enc.Finish().Must()

    for os in [TargetOs.Windows, TargetOs.Linux] {
        opts := StubOptions(features: cpu.FeatureSet.V3, target_os: os, code_index: 3)

        s_i32 := EmitWasmImportBridge(a, &ft_i32, 0, opts).Must()
        off_eax := FindBytes(s_i32.code[0..Cast[int](s_i32.code_len)], p_load_eax.enc.Bytes())
        off_ovf_i32 := FindBytes(s_i32.code[0..Cast[int](s_i32.code_len)], p_store_ovf0.enc.Bytes())
        Assert(off_eax >= 0 && off_ovf_i32 >= 0)
        // Register return 0 (`eax <- [r10]`) MUST execute BEFORE overflow compaction overwrites `[r10]`!
        Assert(off_eax < off_ovf_i32)

        s_f64 := EmitWasmImportBridge(a, &ft_f64, 1, opts).Must()
        off_xmm0 := FindBytes(s_f64.code[0..Cast[int](s_f64.code_len)], p_load_xmm0.enc.Bytes())
        off_ovf_f64 := FindBytes(s_f64.code[0..Cast[int](s_f64.code_len)], p_store_ovf0.enc.Bytes())
        Assert(off_xmm0 >= 0 && off_ovf_f64 >= 0)
        // Register return 0 (`xmm0 <- [r10]`) MUST execute BEFORE overflow compaction overwrites `[r10]`!
        Assert(off_xmm0 < off_ovf_f64)
    }
}

// --- Test B2: Multi-Table `call_indirect` / `return_call_indirect` (table_idx > 0) Returns Unsupported ---

test "wasm_b2_call_indirect_multitable_unsupported" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var mod := WBin.New(a)
    mod.Header()
    // Type 0: () -> ()
    var tsec := WBin.New(a)
    tsec.U32(1)
    tsec.B(0x60)
    tsec.U32(0)
    tsec.U32(0)
    mod.Sec(wasm.SecType, tsec.out.Items())
    // Functions 0 & 1: both type 0
    var fsec := WBin.New(a)
    fsec.U32(2)
    fsec.U32(0)
    fsec.U32(0)
    mod.Sec(wasm.SecFunction, fsec.out.Items())
    // 2 tables: table 0 (funcref min 1) and table 1 (funcref min 1)
    var tabsec := WBin.New(a)
    tabsec.U32(2)
    tabsec.B(0x70)
    tabsec.B(0x00)
    tabsec.U32(1)
    tabsec.B(0x70)
    tabsec.B(0x00)
    tabsec.U32(1)
    mod.Sec(wasm.SecTable, tabsec.out.Items())

    // Func 0: call_indirect (type 0) (table 1)
    var b0 := WBin.New(a)
    b0.B(0x00)
    b0.B(wasm.OpI32Const)
    b0.I32(0)
    b0.B(wasm.OpCallIndirect)
    b0.U32(0)
    b0.U32(1)
    b0.B(wasm.OpEnd)

    // Func 1: return_call_indirect (type 0) (table 1)
    var b1 := WBin.New(a)
    b1.B(0x00)
    b1.B(wasm.OpI32Const)
    b1.I32(0)
    b1.B(wasm.OpReturnCallIndirect)
    b1.U32(0)
    b1.U32(1)
    b1.B(wasm.OpEnd)

    var csec := WBin.New(a)
    csec.U32(2)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())
    csec.U32(Trunc[u32](b1.out.Len()))
    csec.Bytes(b1.out.Items())
    mod.Sec(wasm.SecCode, csec.out.Items())

    var m := wasm.ValidateModule(alloc, mod.Done()).Must()
    defer m.Free(alloc)

    var rejected0 := false
    _ = CompileLiftoff(a, &m, 0, CompileOptions.Default(cpu.FeatureSet.V3, TargetOs.Windows)) else err {
        rejected0 = err.kind == WasmCompileErrorKind.Unsupported
    }
    Assert(rejected0)

    var rejected1 := false
    _ = CompileLiftoff(a, &m, 1, CompileOptions.Default(cpu.FeatureSet.V3, TargetOs.Windows)) else err {
        rejected1 = err.kind == WasmCompileErrorKind.Unsupported
    }
    Assert(rejected1)
}

// --- Test B3: Overflow i32/f32 Returns & Call Args Emit 32-Bit Zero-Extending Loads and OffValHi = 0 Stores ---

test "wasm_b3_overflow_i32_f32_zero_extend_and_hi_zero" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Build a module with:
    //   - Func 0 (type 0): takes 7 i32 + 9 f32 (overflow 0 = i32, overflow 1 = f32),
    //                      returns 5 i32 + 5 f32 (overflow 0 = i32, overflow 1 = f32).
    //   - Func 1 (type 1): () -> (), calls Func 0 with 7 i32 + 9 f32 constants and drops all 10 results.
    var mod := WBin.New(a)
    mod.Header()
    var tsec := WBin.New(a)
    tsec.U32(2)
    // Type 0: (7 i32, 9 f32) -> (5 i32, 5 f32)
    tsec.B(0x60)
    tsec.U32(16)
    for _ in 0..7 {
        tsec.B(0x7F)
    }
    for _ in 0..9 {
        tsec.B(0x7D)
    }
    tsec.U32(10)
    for _ in 0..5 {
        tsec.B(0x7F)
    }
    for _ in 0..5 {
        tsec.B(0x7D)
    }
    // Type 1: () -> ()
    tsec.B(0x60)
    tsec.U32(0)
    tsec.U32(0)
    mod.Sec(wasm.SecType, tsec.out.Items())

    var fsec := WBin.New(a)
    fsec.U32(2)
    fsec.U32(0)
    fsec.U32(1)
    mod.Sec(wasm.SecFunction, fsec.out.Items())

    // Func 0 body: return locals 0..4 (5 i32) and locals 7..11 (5 f32).
    var b0 := WBin.New(a)
    b0.B(0x00)
    for i in 0..5 {
        b0.B(wasm.OpLocalGet)
        b0.U32(Trunc[u32](i))
    }
    for i in 7..12 {
        b0.B(wasm.OpLocalGet)
        b0.U32(Trunc[u32](i))
    }
    b0.B(wasm.OpEnd)

    // Func 1 body: push 7 i32 + 9 f32, call 0, drop 10 results.
    var b1 := WBin.New(a)
    b1.B(0x00)
    for i in 0..7 {
        b1.B(wasm.OpI32Const)
        b1.I32(Trunc[i32](i))
    }
    for _ in 0..9 {
        b1.F32Const(0x3F80_0000)
    }
    b1.B(wasm.OpCall)
    b1.U32(0)
    for _ in 0..10 {
        b1.B(wasm.OpDrop)
    }
    b1.B(wasm.OpEnd)

    var csec := WBin.New(a)
    csec.U32(2)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())
    csec.U32(Trunc[u32](b1.out.Len()))
    csec.Bytes(b1.out.Items())
    mod.Sec(wasm.SecCode, csec.out.Items())

    var m := wasm.ValidateModule(alloc, mod.Done()).Must()
    defer m.Free(alloc)

    opts := CompileOptions.Default(cpu.FeatureSet.V3, TargetOs.Windows)
    f0 := CompileLiftoff(a, &m, 0, opts).Must()
    f1 := CompileLiftoff(a, &m, 1, opts).Must()
    c0 := f0.code[0..Cast[int](f0.code_len)]
    c1 := f1.code[0..Cast[int](f1.code_len)]

    // 1. Verify Func 0 (`EmitLoadReturnsFromSpill`) emits `mov [r11 + dst], rax; mov qword [r11 + dst + 8], 0`
    //    preceded by a 32-bit zero-extending `mov eax, [rbp + disp]` (NO REX.W `0x48`!) for BOTH overflow i32 (slot 0)
    //    and overflow f32 (slot 1).
    off_slot1_lo := WasmArgSlotBytes
    off_slot1_hi := WasmArgSlotBytes + OffValHi

    var ret0_store := masm_x64.Asm.NewFor(a, cpu.FeatureSet.V3)
    ret0_store.enc.MovMR(masm_x64.Width.W64, MemOff(RegScratch, OffZero), masm_x64.Gpr.Rax)
    ret0_store.enc.MovMI(masm_x64.Width.W64, MemOff(RegScratch, OffValHi), 0)
    ret0_store.enc.Finish().Must()

    var ret1_store := masm_x64.Asm.NewFor(a, cpu.FeatureSet.V3)
    ret1_store.enc.MovMR(masm_x64.Width.W64, MemOff(RegScratch, off_slot1_lo), masm_x64.Gpr.Rax)
    ret1_store.enc.MovMI(masm_x64.Width.W64, MemOff(RegScratch, off_slot1_hi), 0)
    ret1_store.enc.Finish().Must()

    r0_pos := FindBytes(c0, ret0_store.enc.Bytes())
    r1_pos := FindBytes(c0, ret1_store.enc.Bytes())
    Assert(r0_pos >= 6 && r1_pos >= 6)
    // Preceding `mov eax, [rbp + disp32]` is `8B 85 <4B>` (6 bytes) or `mov eax, [rbp + disp8]` is `8B 45 <1B>` (3 bytes);
    // in either case there must NOT be a REX.W `0x48` prefix before `0x8B`!
    is_w32_eax_0 := (c0[r0_pos - 6] == 0x8B && c0[r0_pos - 5] == 0x85 && (r0_pos == 6 || c0[r0_pos - 7] != 0x48)) ||
        (c0[r0_pos - 3] == 0x8B && c0[r0_pos - 2] == 0x45 && c0[r0_pos - 4] != 0x48)
    is_w32_eax_1 := (c0[r1_pos - 6] == 0x8B && c0[r1_pos - 5] == 0x85 && (r1_pos == 6 || c0[r1_pos - 7] != 0x48)) ||
        (c0[r1_pos - 3] == 0x8B && c0[r1_pos - 2] == 0x45 && c0[r1_pos - 4] != 0x48)
    Assert(is_w32_eax_0)
    Assert(is_w32_eax_1)

    // 2. Verify Func 1 (`EmitStoreCallOverflowArgs`) emits `mov [rsp + dst], r11; mov qword [rsp + dst + 8], 0`
    //    preceded by a 32-bit zero-extending `mov r11d, [rbp + disp]` (`44 8B ...`, NOT 64-bit `4C 8B ...`) for BOTH
    //    overflow i32 (slot 0) and overflow f32 (slot 1).
    var arg0_store := masm_x64.Asm.NewFor(a, cpu.FeatureSet.V3)
    arg0_store.enc.MovMR(masm_x64.Width.W64, MemOff(masm_x64.Gpr.Rsp, OffZero), RegScratch)
    arg0_store.enc.MovMI(masm_x64.Width.W64, MemOff(masm_x64.Gpr.Rsp, OffValHi), 0)
    arg0_store.enc.Finish().Must()

    var arg1_store := masm_x64.Asm.NewFor(a, cpu.FeatureSet.V3)
    arg1_store.enc.MovMR(masm_x64.Width.W64, MemOff(masm_x64.Gpr.Rsp, off_slot1_lo), RegScratch)
    arg1_store.enc.MovMI(masm_x64.Width.W64, MemOff(masm_x64.Gpr.Rsp, off_slot1_hi), 0)
    arg1_store.enc.Finish().Must()

    a0_pos := FindBytes(c1, arg0_store.enc.Bytes())
    a1_pos := FindBytes(c1, arg1_store.enc.Bytes())
    Assert(a0_pos >= 7 && a1_pos >= 7)
    // Preceding `mov r11d, [rbp + disp32]` is `44 8B 9D <4B>` (7 bytes) or `mov r11d, [rbp + disp8]` is `44 8B 5D <1B>` (4 bytes).
    is_w32_r11_0 := (c1[a0_pos - 7] == 0x44 && c1[a0_pos - 6] == 0x8B && c1[a0_pos - 5] == 0x9D) ||
        (c1[a0_pos - 4] == 0x44 && c1[a0_pos - 3] == 0x8B && c1[a0_pos - 2] == 0x5D)
    is_w32_r11_1 := (c1[a1_pos - 7] == 0x44 && c1[a1_pos - 6] == 0x8B && c1[a1_pos - 5] == 0x9D) ||
        (c1[a1_pos - 4] == 0x44 && c1[a1_pos - 3] == 0x8B && c1[a1_pos - 2] == 0x5D)
    Assert(is_w32_r11_0)
    Assert(is_w32_r11_1)
}

// --- Test 10: W1J Liftoff Loop-Backedge Tier-Up Budget & `r13` Callee-Saved Preservation ---

test "liftoff_w1j_loop_backedge_tier_up_and_r13_preserved" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // 1. Verify `LiftoffAllocGprs` excludes callee-saved `RegCalleeSaved` (`r13`).
    Assert(LiftoffAllocGprs.Len() == 8)
    for r in LiftoffAllocGprs {
        Assert(r != RegCalleeSaved)
    }

    // 2. Build a loop function `(n: i32) -> (i32)` and verify `emit_tier_budget: true` emits BOTH
    //    prologue AND loop-header `[r12 + OffVmTierBudgets]` budget decrements & helper calls!
    var code := WBin.New(a)
    code.B(wasm.OpLoop)
    code.B(0x40)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpI32Const)
    code.I32(1)
    code.B(wasm.OpI32Sub)
    code.B(wasm.OpLocalTee)
    code.U32(0)
    code.B(wasm.OpBrIf)
    code.U32(0)
    code.B(wasm.OpEnd)
    code.B(wasm.OpLocalGet)
    code.U32(0)
    code.B(wasm.OpEnd)

    var locs := WBin.New(a)
    locs.U32(0)
    p1: [1]u8 = [0x7F]
    r1: [1]u8 = [0x7F]
    bytes := BuildTestModule(a, p1[..], r1[..], locs.out.Items(), code.out.Items(), false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    var opts_on := CompileOptions.Default(cpu.FeatureSet.V3, TargetOs.Windows)
    opts_on.emit_tier_budget = true
    var opts_off := opts_on
    opts_off.emit_tier_budget = false

    c_on := CompileLiftoff(a, &m, 0, opts_on).Must()
    c_off := CompileLiftoff(a, &m, 0, opts_off).Must()
    Assert(c_on.code_len > c_off.code_len + 20)

    // Encode `mov r11, [r12 + OffVmTierBudgets]` and verify it appears >= 2 times (prologue + loop header)
    // when `emit_tier_budget` is true, and 0 times when false!
    var pat := masm_x64.Asm.NewFor(a, cpu.FeatureSet.V3)
    pat.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmTierBudgets))
    pat.enc.Finish().Must()
    pat_bs := pat.enc.Bytes()

    var cnt_on := 0
    bs_on := c_on.code[0..Cast[int](c_on.code_len)]
    var pos := 0
    for pos + pat_bs.Len() <= bs_on.Len() {
        found := FindBytes(bs_on[pos..bs_on.Len()], pat_bs)
        if found < 0 {
            break
        }
        cnt_on += 1
        pos += found + pat_bs.Len()
    }
    Assert(cnt_on >= 2)
    Assert(FindBytes(c_off.code[0..Cast[int](c_off.code_len)], pat_bs) < 0)
}
