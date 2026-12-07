// Exhaustive WebAssembly Core 2.0 SIMD128 (`0xFD`) compilation tests for `oct_jit.wasm`:
// Verifies ALL 236 SIMD128 opcodes validate cleanly through `oct_front.wasm.ValidateModule`
// and compile with ZERO faults across `Baseline` (SSE2), `V2` (SSE3/SSSE3/SSE4.1/SSE4.2),
// and `V3` (AVX/AVX2) feature sets on BOTH Windows x64 and Linux SysV, plus exact hardware
// trap-site recording for all 22 SIMD128 memory instructions!

import layout
import oct_front.wasm
import oct_platform.cpu

// Emits one valid SIMD128 instruction (pushing typed operands & dropping result) into `body`,
// returning true iff `sub` is one of the 236 valid Core 2.0 SIMD128 opcodes.
// Locals expected: local 0 = i32, local 1 = i64, local 2 = f32, local 3 = f64, local 4 = v128, local 5 = v128, local 6 = v128.
EmitSimdTestCase(body: mut WBin, sub: u32): bool {
    // 1. Vector memory loads (`0..10`, `92..93`): `[i32] -> [v128]`.
    if sub <= wasm.SimdV128Load64Splat || sub == wasm.SimdV128Load32Zero || sub == wasm.SimdV128Load64Zero {
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        body.MemArg(0, if sub == wasm.SimdV128Load { 0x9000_0000 } else { 16 })
        body.B(wasm.OpDrop)
        return true
    }
    // 2. `v128.store` (`11`): `[i32, v128] -> []`.
    if sub == wasm.SimdV128Store {
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        body.MemArg(0, 32)
        return true
    }
    // 3. `v128.const` (`12`): `[] -> [v128]`.
    if sub == wasm.SimdV128Const {
        body.V128Const(0x0102_0304_0506_0708, 0x1112_1314_1516_1718)
        body.B(wasm.OpDrop)
        return true
    }
    // 4. `i8x16.shuffle` (`13`): `[v128, v128] -> [v128]`.
    if sub == wasm.SimdI8x16Shuffle {
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpLocalGet)
        body.U32(5)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        for i in 0..16 {
            body.B(Trunc[u8]((i * 2) % 32))
        }
        body.B(wasm.OpDrop)
        return true
    }
    // 5. `i8x16.swizzle` (`14`): `[v128, v128] -> [v128]`.
    if sub == wasm.SimdI8x16Swizzle {
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpLocalGet)
        body.U32(5)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        body.B(wasm.OpDrop)
        return true
    }
    // 6. Splats (`15..20`).
    if sub >= wasm.SimdI8x16Splat && sub <= wasm.SimdF64x2Splat {
        loc: u32 = match sub {
            wasm.SimdI64x2Splat { 1 }
            wasm.SimdF32x4Splat { 2 }
            wasm.SimdF64x2Splat { 3 }
            _ { 0 }
        }
        body.B(wasm.OpLocalGet)
        body.U32(loc)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        body.B(wasm.OpDrop)
        return true
    }
    // 7. Extract lane (`21, 22, 24, 25, 27, 29, 31, 33`) & Replace lane (`23, 26, 28, 30, 32, 34`).
    if sub >= wasm.SimdI8x16ExtractLaneS && sub <= wasm.SimdF64x2ReplaceLane {
        is_replace := sub == wasm.SimdI8x16ReplaceLane || sub == wasm.SimdI16x8ReplaceLane ||
            sub == wasm.SimdI32x4ReplaceLane || sub == wasm.SimdI64x2ReplaceLane ||
            sub == wasm.SimdF32x4ReplaceLane || sub == wasm.SimdF64x2ReplaceLane
        body.B(wasm.OpLocalGet)
        body.U32(4)
        if is_replace {
            loc: u32 = match sub {
                wasm.SimdI64x2ReplaceLane { 1 }
                wasm.SimdF32x4ReplaceLane { 2 }
                wasm.SimdF64x2ReplaceLane { 3 }
                _ { 0 }
            }
            body.B(wasm.OpLocalGet)
            body.U32(loc)
        }
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        body.B(1) // lane 1 is valid for ALL shapes (i8x16, i16x8, i32x4, i64x2, f32x4, f64x2!)
        body.B(wasm.OpDrop)
        return true
    }
    // 8. `v128.load*_lane` (`84..87`) and `v128.store*_lane` (`88..91`).
    if sub >= wasm.SimdV128Load8Lane && sub <= wasm.SimdV128Store64Lane {
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        body.MemArg(0, 8)
        body.B(1)
        if sub <= wasm.SimdV128Load64Lane {
            body.B(wasm.OpDrop)
        }
        return true
    }
    // 9. `v128.bitselect` (`82`): ternary `[v128, v128, v128] -> [v128]`.
    if sub == wasm.SimdV128Bitselect {
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpLocalGet)
        body.U32(5)
        body.B(wasm.OpLocalGet)
        body.U32(6)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        body.B(wasm.OpDrop)
        return true
    }
    // 10. Shifts (`[v128, i32] -> [v128]`).
    if sub == wasm.SimdI8x16Shl || sub == wasm.SimdI8x16ShrS || sub == wasm.SimdI8x16ShrU ||
        sub == wasm.SimdI16x8Shl || sub == wasm.SimdI16x8ShrS || sub == wasm.SimdI16x8ShrU ||
        sub == wasm.SimdI32x4Shl || sub == wasm.SimdI32x4ShrS || sub == wasm.SimdI32x4ShrU ||
        sub == wasm.SimdI64x2Shl || sub == wasm.SimdI64x2ShrS || sub == wasm.SimdI64x2ShrU {
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        body.B(wasm.OpDrop)
        return true
    }
    // 11. Unary ops (`[v128] -> [v128]` or `[v128] -> [i32]`).
    if IsSimdUnaryTestOp(sub) {
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        body.B(wasm.OpDrop)
        return true
    }
    // 12. Binary `[v128, v128] -> [v128]` ops.
    if IsSimdBinaryTestOp(sub) {
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpLocalGet)
        body.U32(5)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        body.B(wasm.OpDrop)
        return true
    }
    return false
}

IsSimdUnaryTestOp(sub: u32): bool {
    return match sub {
        wasm.SimdV128Not | wasm.SimdV128AnyTrue | wasm.SimdF32x4DemoteF64x2Zero | wasm.SimdF64x2PromoteLowF32x4 |
            wasm.SimdI8x16Abs | wasm.SimdI8x16Neg | wasm.SimdI8x16Popcnt | wasm.SimdI8x16AllTrue | wasm.SimdI8x16Bitmask |
            wasm.SimdF32x4Ceil | wasm.SimdF32x4Floor | wasm.SimdF32x4Trunc | wasm.SimdF32x4Nearest |
            wasm.SimdF64x2Ceil | wasm.SimdF64x2Floor | wasm.SimdF64x2Trunc | wasm.SimdF64x2Nearest |
            wasm.SimdI16x8ExtaddPairwiseI8x16S | wasm.SimdI16x8ExtaddPairwiseI8x16U |
            wasm.SimdI32x4ExtaddPairwiseI16x8S | wasm.SimdI32x4ExtaddPairwiseI16x8U |
            wasm.SimdI16x8Abs | wasm.SimdI16x8Neg | wasm.SimdI16x8AllTrue | wasm.SimdI16x8Bitmask |
            wasm.SimdI16x8ExtendLowI8x16S | wasm.SimdI16x8ExtendHighI8x16S | wasm.SimdI16x8ExtendLowI8x16U | wasm.SimdI16x8ExtendHighI8x16U |
            wasm.SimdI32x4Abs | wasm.SimdI32x4Neg | wasm.SimdI32x4AllTrue | wasm.SimdI32x4Bitmask |
            wasm.SimdI32x4ExtendLowI16x8S | wasm.SimdI32x4ExtendHighI16x8S | wasm.SimdI32x4ExtendLowI16x8U | wasm.SimdI32x4ExtendHighI16x8U |
            wasm.SimdI64x2Abs | wasm.SimdI64x2Neg | wasm.SimdI64x2AllTrue | wasm.SimdI64x2Bitmask |
            wasm.SimdI64x2ExtendLowI32x4S | wasm.SimdI64x2ExtendHighI32x4S | wasm.SimdI64x2ExtendLowI32x4U | wasm.SimdI64x2ExtendHighI32x4U |
            wasm.SimdF32x4Abs | wasm.SimdF32x4Neg | wasm.SimdF32x4Sqrt |
            wasm.SimdF64x2Abs | wasm.SimdF64x2Neg | wasm.SimdF64x2Sqrt |
            wasm.SimdI32x4TruncSatF32x4S | wasm.SimdI32x4TruncSatF32x4U |
            wasm.SimdF32x4ConvertI32x4S | wasm.SimdF32x4ConvertI32x4U |
            wasm.SimdI32x4TruncSatF64x2SZero | wasm.SimdI32x4TruncSatF64x2UZero |
            wasm.SimdF64x2ConvertLowI32x4S | wasm.SimdF64x2ConvertLowI32x4U { true }
        _ { false }
    }
}

IsSimdBinaryTestOp(sub: u32): bool {
    if (sub >= wasm.SimdI8x16Eq && sub <= wasm.SimdF64x2Ge) ||
        (sub >= wasm.SimdV128And && sub <= wasm.SimdV128Xor) ||
        (sub >= wasm.SimdI64x2Eq && sub <= wasm.SimdI64x2GeS) {
        return true
    }
    return match sub {
        wasm.SimdI8x16NarrowI16x8S | wasm.SimdI8x16NarrowI16x8U |
            wasm.SimdI8x16Add | wasm.SimdI8x16AddSatS | wasm.SimdI8x16AddSatU |
            wasm.SimdI8x16Sub | wasm.SimdI8x16SubSatS | wasm.SimdI8x16SubSatU |
            wasm.SimdI8x16MinS | wasm.SimdI8x16MinU | wasm.SimdI8x16MaxS | wasm.SimdI8x16MaxU | wasm.SimdI8x16AvgrU |
            wasm.SimdI16x8Q15mulrSatS | wasm.SimdI16x8NarrowI32x4S | wasm.SimdI16x8NarrowI32x4U |
            wasm.SimdI16x8Add | wasm.SimdI16x8AddSatS | wasm.SimdI16x8AddSatU |
            wasm.SimdI16x8Sub | wasm.SimdI16x8SubSatS | wasm.SimdI16x8SubSatU |
            wasm.SimdI16x8Mul | wasm.SimdI16x8MinS | wasm.SimdI16x8MinU | wasm.SimdI16x8MaxS | wasm.SimdI16x8MaxU | wasm.SimdI16x8AvgrU |
            wasm.SimdI16x8ExtmulLowI8x16S | wasm.SimdI16x8ExtmulHighI8x16S | wasm.SimdI16x8ExtmulLowI8x16U | wasm.SimdI16x8ExtmulHighI8x16U |
            wasm.SimdI32x4Add | wasm.SimdI32x4Sub | wasm.SimdI32x4Mul |
            wasm.SimdI32x4MinS | wasm.SimdI32x4MinU | wasm.SimdI32x4MaxS | wasm.SimdI32x4MaxU |
            wasm.SimdI32x4DotI16x8S |
            wasm.SimdI32x4ExtmulLowI16x8S | wasm.SimdI32x4ExtmulHighI16x8S | wasm.SimdI32x4ExtmulLowI16x8U | wasm.SimdI32x4ExtmulHighI16x8U |
            wasm.SimdI64x2Add | wasm.SimdI64x2Sub | wasm.SimdI64x2Mul |
            wasm.SimdI64x2ExtmulLowI32x4S | wasm.SimdI64x2ExtmulHighI32x4S | wasm.SimdI64x2ExtmulLowI32x4U | wasm.SimdI64x2ExtmulHighI32x4U |
            wasm.SimdF32x4Add | wasm.SimdF32x4Sub | wasm.SimdF32x4Mul | wasm.SimdF32x4Div |
            wasm.SimdF32x4Min | wasm.SimdF32x4Max | wasm.SimdF32x4Pmin | wasm.SimdF32x4Pmax |
            wasm.SimdF64x2Add | wasm.SimdF64x2Sub | wasm.SimdF64x2Mul | wasm.SimdF64x2Div |
            wasm.SimdF64x2Min | wasm.SimdF64x2Max | wasm.SimdF64x2Pmin | wasm.SimdF64x2Pmax { true }
        _ { false }
    }
}

// --- Test 13: ALL 236 Core 2.0 SIMD128 Opcodes Compile Cleanly on Baseline, V2, and V3 ---

test "liftoff_all_236_simd128_opcodes_baseline_v2_v3" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var body := WBin.New(a)
    var count := 0
    for sub in 0..256 {
        if EmitSimdTestCase(mut body, Trunc[u32](sub)) {
            count += 1
        }
    }
    body.B(wasm.OpEnd)
    // Confirm we tested EVERY SINGLE ONE of the 236 WebAssembly Core 2.0 SIMD128 opcodes!
    Assert(count == 236)

    // Params: (i32, i64, f32, f64, v128, v128, v128) -> ()
    bytes := BuildTestModule(a, b"\x7F\x7E\x7D\x7C\x7B\x7B\x7B", b"", b"\x00", body.out.Items(), true)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    for fs in [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3] {
        for os in [TargetOs.Windows, TargetOs.Linux] {
            var g_opts := CompileOptions.Default(fs, os)
            g_opts.guarded_mem0 = true
            res := CompileLiftoff(a, &m, 0, g_opts).Must()
            Assert(res.code_len > 1000)
            Assert(res.frame_bytes % 16 == 8)
            // Exact 22 SIMD128 memory ops (0..11 = 12 ops, 84..91 = 8 ops, 92..93 = 2 ops -> 22 hardware trap sites!).
            Assert(res.trap_sites.Len() == 22)
            for ts in res.trap_sites {
                Assert(ts.kind == TrapOutOfBounds)
                Assert(ts.fault_off < res.code_len)
                Assert(ts.handler_off < res.code_len)
            }
        }
    }

    // Explicit-bounds mode compiles all 236 SIMD128 ops with 0 hardware trap sites.
    var c_opts := CompileOptions.Default(cpu.FeatureSet.Baseline, TargetOs.Windows)
    c_opts.guarded_mem0 = false
    c_res := CompileLiftoff(a, &m, 0, c_opts).Must()
    Assert(c_res.trap_sites.Len() == 0)
    Assert(c_res.code_len > 1000)
}

// --- Test 11: Win64 & SysV Trampolines (`EntryStub`, `ImportBridge`, `FastJsToWasmWrapper`) ---

test "trampolines_win64_and_sysv_all_shapes" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // 1. 0-arg void
    var ft0 := BuildFuncType(alloc, [wasm.ValType.I32][0..0], [wasm.ValType.I32][0..0])
    defer ft0.Free(alloc)
    // 2. Scalar fast-eligible `(i32, f32, f64, i32) -> f64`
    var ft_fast := BuildFuncType(alloc, [wasm.ValType.I32, wasm.ValType.F32, wasm.ValType.F64, wasm.ValType.I32][..], [wasm.ValType.F64][..])
    defer ft_fast.Free(alloc)
    // 3. Overflow + v128 + multi-value `(9 GPR, 10 XMM incl. v128) -> (6 GPR, 6 XMM incl. v128)`
    ovf_params := [
        wasm.ValType.I32, wasm.ValType.I64, wasm.ValType.I32, wasm.ValType.I64, wasm.ValType.I32,
        wasm.ValType.I64, wasm.ValType.I32, wasm.ValType.I64, wasm.ValType.FuncRef,
        wasm.ValType.F32, wasm.ValType.F64, wasm.ValType.V128, wasm.ValType.F32, wasm.ValType.F64,
        wasm.ValType.V128, wasm.ValType.F32, wasm.ValType.F64, wasm.ValType.V128, wasm.ValType.V128,
    ]
    ovf_results := [
        wasm.ValType.I32, wasm.ValType.I64, wasm.ValType.I32, wasm.ValType.I64, wasm.ValType.I32, wasm.ValType.I64,
        wasm.ValType.F32, wasm.ValType.F64, wasm.ValType.V128, wasm.ValType.F32, wasm.ValType.F64, wasm.ValType.V128,
    ]
    var ft_ovf := BuildFuncType(alloc, ovf_params[..], ovf_results[..])
    defer ft_ovf.Free(alloc)

    Assert(IsFastJsWrapperEligible(&ft0))
    Assert(IsFastJsWrapperEligible(&ft_fast))
    Assert(!IsFastJsWrapperEligible(&ft_ovf))

    for os in [TargetOs.Windows, TargetOs.Linux] {
        opts := StubOptions(features: cpu.FeatureSet.V3, target_os: os, code_index: 7)

        e0 := EmitWasmEntryStub(a, &ft0, opts).Must()
        ef := EmitWasmEntryStub(a, &ft_fast, opts).Must()
        eo := EmitWasmEntryStub(a, &ft_ovf, opts).Must()
        Assert(e0.code_len > 0 && ef.code_len > 0 && eo.code_len > e0.code_len)
        Assert(eo.frame_bytes > e0.frame_bytes)

        i0 := EmitWasmImportBridge(a, &ft0, 0, opts).Must()
        ifast := EmitWasmImportBridge(a, &ft_fast, 1, opts).Must()
        iovf := EmitWasmImportBridge(a, &ft_ovf, 2, opts).Must()
        Assert(i0.code_len > 0 && ifast.code_len > 0 && iovf.code_len > i0.code_len)
        Assert(iovf.func_idx == 2)
        // Verify FrameKindWasm descriptor in import bridge prologue.
        Assert(i0.code[4] == 0x68)
        Assert(ReadLeU32(i0.code, 5) == ((layout.FrameKindWasm << 28) | 7))

        w0 := EmitFastJsToWasmWrapper(a, &ft0, opts).Must()
        wf := EmitFastJsToWasmWrapper(a, &ft_fast, opts).Must()
        Assert(w0.code_len > 0 && wf.code_len > w0.code_len)

        // Ineligible signature rejected cleanly with Unsupported (G1 panic-free).
        var rejected := false
        _ = EmitFastJsToWasmWrapper(a, &ft_ovf, opts) else err {
            rejected = err.kind == WasmCompileErrorKind.Unsupported
        }
        Assert(rejected)
    }
}

// --- Test 12: Invalid Function Index Rejection (G1 Panic-Free) ---

test "liftoff_invalid_func_index_panic_free" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var body := WBin.New(a)
    body.B(wasm.OpEnd)
    bytes := BuildTestModule(a, b"", b"", b"\x00", body.out.Items(), false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    var failed := false
    _ = CompileLiftoff(a, &m, 99, CompileOptions.Default(cpu.FeatureSet.V3, TargetOs.Windows)) else err {
        failed = err.kind == WasmCompileErrorKind.InvalidModule
    }
    Assert(failed)
}

// --- Test 13: Large >4 KiB Stack Frame Probe & Spill-Depth Retry Convergence ---

test "liftoff_large_frame_probe_and_spill_retry" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // 600 locals (4800 bytes > 4096 Windows guard page!) + 45 nested live i32 additions (> InitialSpillSlots = 32!).
    var locals := WBin.New(a)
    locals.U32(1)
    locals.U32(600)
    locals.B(0x7F)

    var body := WBin.New(a)
    for i in 0..45 {
        body.B(wasm.OpLocalGet)
        body.U32(Trunc[u32](i))
        body.B(wasm.OpI32Const)
        body.I32(1)
        body.B(wasm.OpI32Add)
    }
    for _ in 0..44 {
        body.B(wasm.OpI32Add)
    }
    body.B(wasm.OpEnd)

    bytes := BuildTestModule(a, b"", b"\x7F", locals.out.Items(), body.out.Items(), false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    res := CompileLiftoff(a, &m, 0, CompileOptions.Default(cpu.FeatureSet.V3, TargetOs.Windows)).Must()
    Assert(res.frame_bytes > 4096)
    Assert(res.frame_bytes % 16 == 8)
    Assert(res.code_len > 100)
}

// --- Test 14: Bulk Memory, Tables, Globals, Refs, `select` ---

test "liftoff_bulk_memory_tables_globals_refs" (sys: &System) {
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
    // Function 0
    var fsec := WBin.New(a)
    fsec.U32(1)
    fsec.U32(0)
    mod.Sec(wasm.SecFunction, fsec.out.Items())
    // Table 0: funcref min 2
    var tabsec := WBin.New(a)
    tabsec.U32(1)
    tabsec.B(0x70)
    tabsec.B(0x00)
    tabsec.U32(2)
    mod.Sec(wasm.SecTable, tabsec.out.Items())
    // Memory 0: min 1
    var msec := WBin.New(a)
    msec.U32(1)
    msec.B(0x00)
    msec.U32(1)
    mod.Sec(wasm.SecMemory, msec.out.Items())
    // Global 0: mutable i32 = 0
    var gsec := WBin.New(a)
    gsec.U32(1)
    gsec.B(0x7F)
    gsec.B(0x01)
    gsec.B(wasm.OpI32Const)
    gsec.I32(0)
    gsec.B(wasm.OpEnd)
    mod.Sec(wasm.SecGlobal, gsec.out.Items())
    // Element 0: passive funcref [func 0] (declares func 0 for `ref.func 0`!)
    var esec := WBin.New(a)
    esec.U32(1)
    esec.U32(1) // passive elemkind=0x00 vec(funcidx)
    esec.B(0x00)
    esec.U32(1)
    esec.U32(0)
    mod.Sec(wasm.SecElement, esec.out.Items())
    // DataCount = 1 (required for `memory.init` & `data.drop`)
    var dcsec := WBin.New(a)
    dcsec.U32(1)
    mod.Sec(wasm.SecDataCount, dcsec.out.Items())

    // Code body exercising all bulk memory, table, global, ref, select ops
    var body := WBin.New(a)
    body.B(0x00) // 0 locals
    // global.get / global.set / select / select typed
    body.B(wasm.OpGlobalGet)
    body.U32(0)
    body.B(wasm.OpI32Const)
    body.I32(1)
    body.B(wasm.OpI32Const)
    body.I32(1)
    body.B(wasm.OpSelect)
    body.B(wasm.OpGlobalSet)
    body.U32(0)
    // ref.null / ref.is_null / ref.func / typed select
    body.B(wasm.OpRefNull)
    body.B(0x70)
    body.B(wasm.OpRefFunc)
    body.U32(0)
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpSelectTyped)
    body.U32(1)
    body.B(0x70)
    body.B(wasm.OpRefIsNull)
    body.B(wasm.OpDrop)
    // memory.size / memory.grow / memory.fill / memory.copy / memory.init / data.drop
    body.B(wasm.OpMemorySize)
    body.U32(0)
    body.B(wasm.OpMemoryGrow)
    body.U32(0)
    body.B(wasm.OpDrop)
    for _ in 0..3 {
        body.B(wasm.OpI32Const)
        body.I32(0)
    }
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcMemoryFill)
    body.U32(0)
    for _ in 0..3 {
        body.B(wasm.OpI32Const)
        body.I32(0)
    }
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcMemoryCopy)
    body.U32(0)
    body.U32(0)
    for _ in 0..3 {
        body.B(wasm.OpI32Const)
        body.I32(0)
    }
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcMemoryInit)
    body.U32(0)
    body.U32(0)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcDataDrop)
    body.U32(0)
    // table.get / table.set / table.size / table.grow / table.fill / table.copy / table.init / elem.drop
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpTableGet)
    body.U32(0)
    body.B(wasm.OpDrop)
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpRefNull)
    body.B(0x70)
    body.B(wasm.OpTableSet)
    body.U32(0)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcTableSize)
    body.U32(0)
    body.B(wasm.OpDrop)
    body.B(wasm.OpRefNull)
    body.B(0x70)
    body.B(wasm.OpI32Const)
    body.I32(1)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcTableGrow)
    body.U32(0)
    body.B(wasm.OpDrop)
    body.B(wasm.OpI32Const)
    body.I32(0)
    body.B(wasm.OpRefNull)
    body.B(0x70)
    body.B(wasm.OpI32Const)
    body.I32(1)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcTableFill)
    body.U32(0)
    for _ in 0..3 {
        body.B(wasm.OpI32Const)
        body.I32(0)
    }
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcTableCopy)
    body.U32(0)
    body.U32(0)
    for _ in 0..3 {
        body.B(wasm.OpI32Const)
        body.I32(0)
    }
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcTableInit)
    body.U32(0)
    body.U32(0)
    body.B(wasm.OpPrefixFc)
    body.U32(wasm.FcElemDrop)
    body.U32(0)
    body.B(wasm.OpEnd)

    var csec := WBin.New(a)
    csec.U32(1)
    csec.U32(Trunc[u32](body.out.Len()))
    csec.Bytes(body.out.Items())
    mod.Sec(wasm.SecCode, csec.out.Items())

    // Passive data segment 0
    var dsec := WBin.New(a)
    dsec.U32(1)
    dsec.U32(1)
    dsec.U32(4)
    dsec.Bytes(b"\x01\x02\x03\x04")
    mod.Sec(wasm.SecData, dsec.out.Items())

    var m := wasm.ValidateModule(alloc, mod.Done()).Must()
    defer m.Free(alloc)

    for os in [TargetOs.Windows, TargetOs.Linux] {
        res := CompileLiftoff(a, &m, 0, CompileOptions.Default(cpu.FeatureSet.V2, os)).Must()
        Assert(res.code_len > 200)
    }
}

// --- Test 15: All Scalar `i32`/`i64` Ops Across `Baseline`, `V2`, and `V3` ---

test "liftoff_all_scalar_int_ops_across_features" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var body := WBin.New(a)
    // Unary i32 ops
    for op in [wasm.OpI32Eqz, wasm.OpI32Clz, wasm.OpI32Ctz, wasm.OpI32Popcnt, wasm.OpI32Extend8S, wasm.OpI32Extend16S] {
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(op)
        body.B(wasm.OpDrop)
    }
    // Binary i32 ops (both register RHS and constant RHS!)
    i32_bins := [
        wasm.OpI32Eq, wasm.OpI32Ne, wasm.OpI32LtS, wasm.OpI32LtU, wasm.OpI32GtS, wasm.OpI32GtU,
        wasm.OpI32LeS, wasm.OpI32LeU, wasm.OpI32GeS, wasm.OpI32GeU,
        wasm.OpI32Add, wasm.OpI32Sub, wasm.OpI32Mul, wasm.OpI32DivS, wasm.OpI32DivU, wasm.OpI32RemS, wasm.OpI32RemU,
        wasm.OpI32And, wasm.OpI32Or, wasm.OpI32Xor, wasm.OpI32Shl, wasm.OpI32ShrS, wasm.OpI32ShrU, wasm.OpI32Rotl, wasm.OpI32Rotr,
    ]
    for op in i32_bins {
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(wasm.OpLocalGet)
        body.U32(1)
        body.B(op)
        body.B(wasm.OpDrop)
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(wasm.OpI32Const)
        body.I32(7)
        body.B(op)
        body.B(wasm.OpDrop)
    }
    // Unary i64 ops + wrap/extend
    for op in [wasm.OpI64Clz, wasm.OpI64Ctz, wasm.OpI64Popcnt, wasm.OpI64Extend8S, wasm.OpI64Extend16S, wasm.OpI64Extend32S] {
        body.B(wasm.OpLocalGet)
        body.U32(2)
        body.B(op)
        body.B(wasm.OpDrop)
    }
    body.B(wasm.OpLocalGet)
    body.U32(2)
    body.B(wasm.OpI64Eqz)
    body.B(wasm.OpDrop)
    body.B(wasm.OpLocalGet)
    body.U32(2)
    body.B(wasm.OpI32WrapI64)
    body.B(wasm.OpDrop)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpI64ExtendI32S)
    body.B(wasm.OpDrop)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpI64ExtendI32U)
    body.B(wasm.OpDrop)

    // Binary i64 ops
    i64_bins := [
        wasm.OpI64Eq, wasm.OpI64Ne, wasm.OpI64LtS, wasm.OpI64LtU, wasm.OpI64GtS, wasm.OpI64GtU,
        wasm.OpI64LeS, wasm.OpI64LeU, wasm.OpI64GeS, wasm.OpI64GeU,
        wasm.OpI64Add, wasm.OpI64Sub, wasm.OpI64Mul, wasm.OpI64DivS, wasm.OpI64DivU, wasm.OpI64RemS, wasm.OpI64RemU,
        wasm.OpI64And, wasm.OpI64Or, wasm.OpI64Xor, wasm.OpI64Shl, wasm.OpI64ShrS, wasm.OpI64ShrU, wasm.OpI64Rotl, wasm.OpI64Rotr,
    ]
    for op in i64_bins {
        body.B(wasm.OpLocalGet)
        body.U32(2)
        body.B(wasm.OpLocalGet)
        body.U32(3)
        body.B(op)
        body.B(wasm.OpDrop)
    }
    body.B(wasm.OpEnd)

    bytes := BuildTestModule(a, b"\x7F\x7F\x7E\x7E", b"", b"\x00", body.out.Items(), false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    for fs in [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3] {
        for os in [TargetOs.Windows, TargetOs.Linux] {
            res := CompileLiftoff(a, &m, 0, CompileOptions.Default(fs, os)).Must()
            Assert(res.code_len > 100)
        }
    }
}

// --- Test 16: All Scalar `f32`/`f64`, Conversions, Trapping & Saturating Truncations Across Features ---

test "liftoff_all_scalar_fp_and_trunc_sat_across_features" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var body := WBin.New(a)
    // f32 unary & binary
    for op in [wasm.OpF32Abs, wasm.OpF32Neg, wasm.OpF32Ceil, wasm.OpF32Floor, wasm.OpF32Trunc, wasm.OpF32Nearest, wasm.OpF32Sqrt] {
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(op)
        body.B(wasm.OpDrop)
    }
    for op in [wasm.OpF32Eq, wasm.OpF32Ne, wasm.OpF32Lt, wasm.OpF32Gt, wasm.OpF32Le, wasm.OpF32Ge, wasm.OpF32Add, wasm.OpF32Sub, wasm.OpF32Mul, wasm.OpF32Div, wasm.OpF32Min, wasm.OpF32Max, wasm.OpF32Copysign] {
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(wasm.OpLocalGet)
        body.U32(1)
        body.B(op)
        body.B(wasm.OpDrop)
    }
    // f64 unary & binary
    for op in [wasm.OpF64Abs, wasm.OpF64Neg, wasm.OpF64Ceil, wasm.OpF64Floor, wasm.OpF64Trunc, wasm.OpF64Nearest, wasm.OpF64Sqrt] {
        body.B(wasm.OpLocalGet)
        body.U32(2)
        body.B(op)
        body.B(wasm.OpDrop)
    }
    for op in [wasm.OpF64Eq, wasm.OpF64Ne, wasm.OpF64Lt, wasm.OpF64Gt, wasm.OpF64Le, wasm.OpF64Ge, wasm.OpF64Add, wasm.OpF64Sub, wasm.OpF64Mul, wasm.OpF64Div, wasm.OpF64Min, wasm.OpF64Max, wasm.OpF64Copysign] {
        body.B(wasm.OpLocalGet)
        body.U32(2)
        body.B(wasm.OpLocalGet)
        body.U32(3)
        body.B(op)
        body.B(wasm.OpDrop)
    }
    // Trapping truncs (`0xA8..0xB1`) & reinterprets (`0xBC..0xBF`) & demote/promote & converts (`0xB2..0xBB`)
    for op in [wasm.OpI32TruncF32S, wasm.OpI32TruncF32U, wasm.OpI64TruncF32S, wasm.OpI64TruncF32U, wasm.OpF64PromoteF32, wasm.OpI32ReinterpretF32] {
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(op)
        body.B(wasm.OpDrop)
    }
    for op in [wasm.OpI32TruncF64S, wasm.OpI32TruncF64U, wasm.OpI64TruncF64S, wasm.OpI64TruncF64U, wasm.OpF32DemoteF64, wasm.OpI64ReinterpretF64] {
        body.B(wasm.OpLocalGet)
        body.U32(2)
        body.B(op)
        body.B(wasm.OpDrop)
    }
    for op in [wasm.OpF32ConvertI32S, wasm.OpF32ConvertI32U, wasm.OpF64ConvertI32S, wasm.OpF64ConvertI32U, wasm.OpF32ReinterpretI32] {
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(op)
        body.B(wasm.OpDrop)
    }
    for op in [wasm.OpF32ConvertI64S, wasm.OpF32ConvertI64U, wasm.OpF64ConvertI64S, wasm.OpF64ConvertI64U, wasm.OpF64ReinterpretI64] {
        body.B(wasm.OpLocalGet)
        body.U32(5)
        body.B(op)
        body.B(wasm.OpDrop)
    }
    // Saturating truncations (`0xFC 0..7`)
    for sub in [wasm.FcI32TruncSatF32S, wasm.FcI32TruncSatF32U, wasm.FcI64TruncSatF32S, wasm.FcI64TruncSatF32U] {
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(wasm.OpPrefixFc)
        body.U32(sub)
        body.B(wasm.OpDrop)
    }
    for sub in [wasm.FcI32TruncSatF64S, wasm.FcI32TruncSatF64U, wasm.FcI64TruncSatF64S, wasm.FcI64TruncSatF64U] {
        body.B(wasm.OpLocalGet)
        body.U32(2)
        body.B(wasm.OpPrefixFc)
        body.U32(sub)
        body.B(wasm.OpDrop)
    }
    body.B(wasm.OpEnd)

    bytes := BuildTestModule(a, b"\x7D\x7D\x7C\x7C\x7F\x7E", b"", b"\x00", body.out.Items(), false)
    var m := wasm.ValidateModule(alloc, bytes).Must()
    defer m.Free(alloc)

    for fs in [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3] {
        res := CompileLiftoff(a, &m, 0, CompileOptions.Default(fs, TargetOs.Windows)).Must()
        Assert(res.code_len > 200)
        // Constant pool emitted for FP bitmasks & range thresholds.
        Assert(res.code.Len() > Cast[int](res.code_len))
    }
}
