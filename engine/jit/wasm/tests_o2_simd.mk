// Exhaustive Tier 2 `Helios-Wasm O2` WebAssembly Core 2.0 SIMD128 (`0xFD`) compilation tests:
// - Verifies ALL 236 Core 2.0 SIMD128 opcodes with LIVE accumulated results (ZERO dead-code skipping!)
//   compile cleanly through `CompileHeliosO2` AND `CompileHeliosO2FromIr` across `Baseline` (SSE2),
//   `V2` (SSE3..SSE4.2), and `V3` (AVX/AVX2 3-op VEX) on BOTH Windows x64 and Linux SysV!
// - Verifies exact 22 hardware trap-site records on all 22 SIMD128 memory ops in Guarded mode
//   and 0 trap sites in Compact mode!
// - Verifies high `V128` spill pressure (20 live `V128`s + call-crossing `V128`s) with 16-byte aligned spills!

import masm_x64
import oct_front.wasm
import oct_platform.cpu
import wasm_ir

// Emits one valid SIMD128 instruction AND accumulates its result into the appropriate live local
// (`0 = i32`, `1 = i64`, `2 = f32`, `3 = f64`, `4 = v128` accumulator, `5..6 = v128` inputs)
// so that ZERO opcodes can ever be dead-code eliminated by `wasm_ir` or skipped by regalloc!
EmitLiveSimdCase(body: mut WBin, sub: u32): bool {
    // 1. Vector memory loads (`0..10`, `92..93`): `[i32] -> [v128]`.
    if sub <= wasm.SimdV128Load64Splat || sub == wasm.SimdV128Load32Zero || sub == wasm.SimdV128Load64Zero {
        body.B(wasm.OpLocalGet)
        body.U32(0)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        body.MemArg(0, if sub == wasm.SimdV128Load { 0x9000_0000 } else { 16 })
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpPrefixFd)
        body.U32(wasm.SimdV128Xor)
        body.B(wasm.OpLocalSet)
        body.U32(4)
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
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpPrefixFd)
        body.U32(wasm.SimdV128Xor)
        body.B(wasm.OpLocalSet)
        body.U32(4)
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
        body.B(wasm.OpLocalSet)
        body.U32(4)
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
        body.B(wasm.OpLocalSet)
        body.U32(4)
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
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpPrefixFd)
        body.U32(wasm.SimdV128Xor)
        body.B(wasm.OpLocalSet)
        body.U32(4)
        return true
    }
    // 7. Extract lane & Replace lane (`21..34`).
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
        body.B(1)
        if is_replace {
            body.B(wasm.OpLocalSet)
            body.U32(4)
        } else if sub == wasm.SimdI64x2ExtractLane {
            body.B(wasm.OpLocalGet)
            body.U32(1)
            body.B(wasm.OpI64Xor)
            body.B(wasm.OpLocalSet)
            body.U32(1)
        } else if sub == wasm.SimdF32x4ExtractLane {
            body.B(wasm.OpLocalGet)
            body.U32(2)
            body.B(wasm.OpF32Add)
            body.B(wasm.OpLocalSet)
            body.U32(2)
        } else if sub == wasm.SimdF64x2ExtractLane {
            body.B(wasm.OpLocalGet)
            body.U32(3)
            body.B(wasm.OpF64Add)
            body.B(wasm.OpLocalSet)
            body.U32(3)
        } else {
            body.B(wasm.OpLocalGet)
            body.U32(0)
            body.B(wasm.OpI32Xor)
            body.B(wasm.OpLocalSet)
            body.U32(0)
        }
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
            body.B(wasm.OpLocalSet)
            body.U32(4)
        }
        return true
    }
    // 9. `v128.bitselect` (`82`).
    if sub == wasm.SimdV128Bitselect {
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpLocalGet)
        body.U32(5)
        body.B(wasm.OpLocalGet)
        body.U32(6)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        body.B(wasm.OpLocalSet)
        body.U32(4)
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
        body.B(wasm.OpLocalSet)
        body.U32(4)
        return true
    }
    // 11. Unary ops (`[v128] -> [v128]` or `[v128] -> [i32]`).
    if IsSimdUnaryTestOp(sub) {
        body.B(wasm.OpLocalGet)
        body.U32(4)
        body.B(wasm.OpPrefixFd)
        body.U32(sub)
        is_i32_res := sub == wasm.SimdV128AnyTrue ||
            sub == wasm.SimdI8x16AllTrue || sub == wasm.SimdI8x16Bitmask ||
            sub == wasm.SimdI16x8AllTrue || sub == wasm.SimdI16x8Bitmask ||
            sub == wasm.SimdI32x4AllTrue || sub == wasm.SimdI32x4Bitmask ||
            sub == wasm.SimdI64x2AllTrue || sub == wasm.SimdI64x2Bitmask
        if is_i32_res {
            body.B(wasm.OpLocalGet)
            body.U32(0)
            body.B(wasm.OpI32Xor)
            body.B(wasm.OpLocalSet)
            body.U32(0)
        } else {
            body.B(wasm.OpLocalSet)
            body.U32(4)
        }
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
        body.B(wasm.OpLocalSet)
        body.U32(4)
        return true
    }
    return false
}

// --- Test 1: ALL 236 Live Core 2.0 SIMD128 Opcodes Across Baseline / V2 / V3 x Win64 / Linux ---

test "o2_simd_all_236_live_opcodes_baseline_v2_v3_win_linux" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var body := WBin.New(a)
    var count := 0
    for sub in 0..256 {
        if EmitLiveSimdCase(mut body, Trunc[u32](sub)) {
            count += 1
        }
    }
    Assert(count == 236)

    // Return ALL 5 accumulated locals so EVERY SINGLE ONE of the 236 SIMD128 opcodes stays live!
    for k in 0..5 {
        body.B(wasm.OpLocalGet)
        body.U32(Trunc[u32](k))
    }
    body.B(wasm.OpEnd)

    var locals := WBin.New(a)
    locals.U32(0)
    // Params: (i32, i64, f32, f64, v128, v128, v128) -> Results: (i32, i64, f32, f64, v128)
    params: [7]u8 = [0x7F, 0x7E, 0x7D, 0x7C, 0x7B, 0x7B, 0x7B]
    results: [5]u8 = [0x7F, 0x7E, 0x7D, 0x7C, 0x7B]
    bytes := BuildTestModule(a, params[..], results[..], locals.out.Items(), body.out.Items(), true)
    m := ValidateTestMod(alloc, bytes)
    defer m.Free(alloc)

    tiers: [3]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3]
    for ti in 0..3 {
        for oi in 0..2 {
            os := if oi == 0 { TargetOs.Windows } else { TargetOs.Linux }
            out := CompileHeliosO2(a, &m, 0, O2TestOpts(tiers[ti], os, true)).Must()
            Assert(out.tier == WasmTier.HeliosO2)
            Assert(out.code_len > 1500)
            Assert(out.frame_bytes % 16 == 8)
            Assert(out.trap_sites.Len() == 22)
        }
    }

    // Also verify un-optimized IR compiles cleanly through `CompileHeliosO2FromIr`!
    bopts := wasm_ir.BuildOptions.Default(true)
    var raw_ir := wasm_ir.BuildFunc(a, &m, 0, bopts).Must()
    wasm_ir.ComputeCfg(a, mut raw_ir).Must()
    raw_out := CompileHeliosO2FromIr(a, &m, &raw_ir, 0, O2TestOpts(cpu.FeatureSet.V3, TargetOs.Windows, true)).Must()
    Assert(raw_out.tier == WasmTier.HeliosO2)
    Assert(raw_out.trap_sites.Len() == 22)
}

// --- Test 2: Exact 22 Hardware Trap Sites on All 22 SIMD128 Memory Ops (Guarded vs Compact) ---

test "o2_simd_guarded_all_22_mem_trap_sites_exact" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    var body := WBin.New(a)
    mem_ops: [22]u32 = [
        wasm.SimdV128Load,
        wasm.SimdV128Load8x8S, wasm.SimdV128Load8x8U,
        wasm.SimdV128Load16x4S, wasm.SimdV128Load16x4U,
        wasm.SimdV128Load32x2S, wasm.SimdV128Load32x2U,
        wasm.SimdV128Load8Splat, wasm.SimdV128Load16Splat, wasm.SimdV128Load32Splat, wasm.SimdV128Load64Splat,
        wasm.SimdV128Load32Zero, wasm.SimdV128Load64Zero,
        wasm.SimdV128Store,
        wasm.SimdV128Load8Lane, wasm.SimdV128Load16Lane, wasm.SimdV128Load32Lane, wasm.SimdV128Load64Lane,
        wasm.SimdV128Store8Lane, wasm.SimdV128Store16Lane, wasm.SimdV128Store32Lane, wasm.SimdV128Store64Lane,
    ]
    for k in 0..mem_ops.Len() {
        Assert(EmitLiveSimdCase(mut body, mem_ops[k]))
    }
    body.B(wasm.OpLocalGet)
    body.U32(4)
    body.B(wasm.OpEnd)

    var locals := WBin.New(a)
    locals.U32(0)
    params: [7]u8 = [0x7F, 0x7E, 0x7D, 0x7C, 0x7B, 0x7B, 0x7B]
    results: [1]u8 = [0x7B]
    bytes := BuildTestModule(a, params[..], results[..], locals.out.Items(), body.out.Items(), true)
    m := ValidateTestMod(alloc, bytes)
    defer m.Free(alloc)

    tiers: [3]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3]
    for ti in 0..3 {
        g := CompileHeliosO2(a, &m, 0, O2TestOpts(tiers[ti], TargetOs.Windows, true)).Must()
        Assert(g.trap_sites.Len() == 22)
        for i in 0..g.trap_sites.Len() {
            ts := g.trap_sites[i]
            Assert(ts.fault_off < g.code_len)
            Assert(ts.handler_off < g.code_len)
            Assert(ts.kind == TrapOutOfBounds)
            if i > 0 {
                Assert(g.trap_sites[i - 1].fault_off < ts.fault_off)
            }
        }

        c := CompileHeliosO2(a, &m, 0, O2TestOpts(tiers[ti], TargetOs.Windows, false)).Must()
        Assert(c.trap_sites.Len() == 0)
        Assert(c.code_len > 0)
    }
}

// --- Test 3: High V128 Spill Pressure (20 Live V128s + Call Crossing) Across Baseline / V2 / V3 ---

test "o2_simd_high_v128_spill_pressure_and_call_crossing" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // Module with 1 imported func 0 `(v128) -> (v128)` (cannot be inlined!) and 1 defined func 1
    // (defined_func_idx = 0) that loads 20 V128s, calls imported func 0 while all 20 V128s are live
    // across the call, and reduces them all with shuffle/swizzle/bitselect/popcnt/min/trunc_sat after!
    var mbin := WBin.New(a)
    mbin.Header()

    var tsec := WBin.New(a)
    tsec.U32(1)
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7B)
    tsec.U32(1)
    tsec.B(0x7B)
    mbin.Sec(wasm.SecType, tsec.out.Items())

    var isec := WBin.New(a)
    isec.U32(1)
    isec.Name("e")
    isec.Name("f")
    isec.B(0x00) // func import
    isec.U32(0)  // type 0
    mbin.Sec(wasm.SecImport, isec.out.Items())

    var fsec := WBin.New(a)
    fsec.U32(1)
    fsec.U32(0)
    mbin.Sec(wasm.SecFunction, fsec.out.Items())

    var msec := WBin.New(a)
    msec.U32(1)
    msec.B(0x00)
    msec.U32(1)
    mbin.Sec(wasm.SecMemory, msec.out.Items())

    var b0 := WBin.New(a)
    b0.U32(1)
    b0.U32(20)
    b0.B(0x7B) // locals 1..20: 20 x v128
    for k in 0..20 {
        b0.B(wasm.OpI32Const)
        b0.I32(Trunc[i32](k * 16))
        b0.B(wasm.OpPrefixFd)
        b0.U32(wasm.SimdV128Load)
        b0.MemArg(0, 0)
        b0.B(wasm.OpLocalGet)
        b0.U32(0)
        b0.B(wasm.OpPrefixFd)
        b0.U32(wasm.SimdI64x2Mul)
        b0.B(wasm.OpLocalSet)
        b0.U32(Trunc[u32](1 + k))
    }
    // Call imported func 0 while ALL 20 V128 locals are live across the call!
    b0.B(wasm.OpLocalGet)
    b0.U32(1)
    b0.B(wasm.OpCall)
    b0.U32(0)
    // Combine with shuffle, swizzle, bitselect, popcnt, f32x4.min, trunc_sat_f64x2_u_zero, and remaining spilled locals!
    for k in 1..20 {
        b0.B(wasm.OpLocalGet)
        b0.U32(Trunc[u32](1 + k))
        if k == 1 {
            b0.B(wasm.OpPrefixFd)
            b0.U32(wasm.SimdI8x16Swizzle)
        } else if k == 2 {
            b0.B(wasm.OpPrefixFd)
            b0.U32(wasm.SimdI8x16Shuffle)
            for l in 0..16 { b0.B(Trunc[u8]((l * 3) % 32)) }
        } else if k == 3 {
            b0.B(wasm.OpLocalGet)
            b0.U32(0)
            b0.B(wasm.OpPrefixFd)
            b0.U32(wasm.SimdV128Bitselect)
        } else if k == 4 {
            b0.B(wasm.OpPrefixFd)
            b0.U32(wasm.SimdI8x16Popcnt)
            b0.B(wasm.OpPrefixFd)
            b0.U32(wasm.SimdV128Xor)
        } else if k == 5 {
            b0.B(wasm.OpPrefixFd)
            b0.U32(wasm.SimdF32x4Min)
        } else if k == 6 {
            b0.B(wasm.OpPrefixFd)
            b0.U32(wasm.SimdI32x4TruncSatF64x2UZero)
            b0.B(wasm.OpPrefixFd)
            b0.U32(wasm.SimdV128Xor)
        } else {
            b0.B(wasm.OpPrefixFd)
            b0.U32(wasm.SimdV128Xor)
        }
    }
    b0.B(wasm.OpEnd)

    var csec := WBin.New(a)
    csec.U32(1)
    csec.U32(Trunc[u32](b0.out.Len()))
    csec.Bytes(b0.out.Items())
    mbin.Sec(wasm.SecCode, csec.out.Items())

    m := ValidateTestMod(alloc, mbin.Done())
    defer m.Free(alloc)

    bopt := wasm_ir.BuildOptions.Default(true)
    opt := wasm_ir.OptOptions.Default()
    f := wasm_ir.BuildAndOptimizeO2(a, &m, 0, bopt, opt).Must()
    ra := AllocateRegsO2(a, &m, &f, cpu.FeatureSet.V3).Must()
    Assert(ra.has_calls)
    Assert(ra.spill16_slots >= 20)
    for i in 0..ra.locs.Len() {
        loc := ra.locs[i]
        if loc.kind == O2LocKind.Spill16 {
            Assert(loc.rbp_off < 0 && (-loc.rbp_off) % 16 == 0)
        }
    }

    tiers: [3]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3]
    for ti in 0..3 {
        out := CompileHeliosO2(a, &m, 0, O2TestOpts(tiers[ti], TargetOs.Windows, true)).Must()
        Assert(out.tier == WasmTier.HeliosO2)
        Assert(out.trap_sites.Len() == 20)
        Assert(out.frame_bytes % 16 == 8)
    }
}

// Helper: returns true iff `needle` appears as a contiguous byte subsequence in `haystack`.
BytesContain(haystack: []u8, needle: []u8): bool {
    if needle.Len() == 0 {
        return true
    }
    if needle.Len() > haystack.Len() {
        return false
    }
    limit := haystack.Len() - needle.Len() + 1
    for i in 0..limit {
        var matched := true
        for j in 0..needle.Len() {
            if haystack[i + j] != needle[j] {
                matched = false
                break
            }
        }
        if matched {
            return true
        }
    }
    return false
}

// Helper: builds a module with imported func 0 `(v128) -> (v128)` and defined func 1 (`defined_func_idx = 0`)
// taking `(v128, v128) -> (v128)` with custom body bytes.
BuildImportV128Mod(a: &Arena, body: []u8): []u8 from a {
    var mbin := WBin.New(a)
    mbin.Header()

    var tsec := WBin.New(a)
    tsec.U32(2)
    // type 0: (v128) -> (v128)
    tsec.B(0x60)
    tsec.U32(1)
    tsec.B(0x7B)
    tsec.U32(1)
    tsec.B(0x7B)
    // type 1: (v128, v128) -> (v128)
    tsec.B(0x60)
    tsec.U32(2)
    tsec.B(0x7B)
    tsec.B(0x7B)
    tsec.U32(1)
    tsec.B(0x7B)
    mbin.Sec(wasm.SecType, tsec.out.Items())

    var isec := WBin.New(a)
    isec.U32(1)
    isec.Name("e")
    isec.Name("f")
    isec.B(0x00)
    isec.U32(0)
    mbin.Sec(wasm.SecImport, isec.out.Items())

    var fsec := WBin.New(a)
    fsec.U32(1)
    fsec.U32(1)
    mbin.Sec(wasm.SecFunction, fsec.out.Items())

    var csec := WBin.New(a)
    csec.U32(1)
    csec.U32(Trunc[u32](body.Len()))
    csec.Bytes(body)
    mbin.Sec(wasm.SecCode, csec.out.Items())
    return mbin.Done()
}

// --- Regression Test B1: `VecBin` & `VecCmp` Scratch-Register Collision on Baseline / V2 ---

test "o2_simd_b1_vecbin_veccmp_scratch_no_self_clobber" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // 1. `f32x4.min(p0, p1)` triggers `VecBin(Andnps, XmmScratch, XmmScratch2, XmmScratch)` on Baseline/V2!
    var min_code := WBin.New(a)
    min_code.B(wasm.OpLocalGet)
    min_code.U32(0)
    min_code.B(wasm.OpLocalGet)
    min_code.U32(1)
    min_code.B(wasm.OpPrefixFd)
    min_code.U32(wasm.SimdF32x4Min)
    min_code.B(wasm.OpEnd)
    var no_locs := WBin.New(a)
    no_locs.U32(0)
    ps2: [2]u8 = [0x7B, 0x7B]
    rs1: [1]u8 = [0x7B]
    min_m := ValidateTestMod(alloc, BuildTestModule(a, ps2[..], rs1[..], no_locs.out.Items(), min_code.out.Items(), false))
    defer min_m.Free(alloc)

    // 2. Spilled `f32x4.gt(p0, p1)`: call before & after so `p0`, `p1`, and `res` ALL cross calls -> `Spill16`!
    //    `EmitO2SimdFpCmp` emits `VecCmp(Cmpps, Lt, dst=XmmScratch, a=XmmScratch2, b=XmmScratch)`!
    var gt_body := WBin.New(a)
    gt_body.U32(1)
    gt_body.U32(1)
    gt_body.B(wasm.OpLocalGet)
    gt_body.U32(0)
    gt_body.B(wasm.OpCall)
    gt_body.U32(0)
    gt_body.B(wasm.OpDrop)
    gt_body.B(wasm.OpLocalGet)
    gt_body.U32(0)
    gt_body.B(wasm.OpLocalGet)
    gt_body.U32(1)
    gt_body.B(wasm.OpPrefixFd)
    gt_body.U32(wasm.SimdF32x4Gt)
    gt_body.B(wasm.OpLocalSet)
    gt_body.U32(2)
    gt_body.B(wasm.OpLocalGet)
    gt_body.U32(0)
    gt_body.B(wasm.OpCall)
    gt_body.U32(0)
    gt_body.B(wasm.OpLocalGet)
    gt_body.U32(2)
    gt_body.B(wasm.OpPrefixFd)
    gt_body.U32(wasm.SimdV128Xor)
    gt_body.B(wasm.OpEnd)
    // Prepend local decl (`1 run: 1 x v128`) properly:
    var gt_full := WBin.New(a)
    gt_full.U32(1)
    gt_full.U32(1)
    gt_full.B(0x7B)
    gt_full.Bytes(gt_body.out.Items()[2..gt_body.out.Len()])
    gt_m := ValidateTestMod(alloc, BuildImportV128Mod(a, gt_full.out.Items()))
    defer gt_m.Free(alloc)

    sse_tiers: [2]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2]
    for ti in 0..2 {
        feat := sse_tiers[ti]

        // Encode forbidden buggy & expected fixed `VecBin(Andnps, X15, X14, X15)` sequences:
        var bad_bin := masm_x64.Enc.NewFor(a, feat)
        bad_bin.SseMov(masm_x64.VecMove.Movaps, XmmScratch2, XmmScratch)
        bad_bin.SseMov(masm_x64.VecMove.Movaps, XmmScratch, XmmScratch2)
        bad_bin.SseRR(masm_x64.VecOp.Andnps, XmmScratch, XmmScratch2)
        bad_bin.Finish().Must()

        var good_bin := masm_x64.Enc.NewFor(a, feat)
        good_bin.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffO2ScratchD), XmmScratch)
        good_bin.SseMov(masm_x64.VecMove.Movaps, XmmScratch, XmmScratch2)
        good_bin.SseRM(masm_x64.VecOp.Andnps, XmmScratch, MemOff(RegFp, OffO2ScratchD))
        good_bin.Finish().Must()

        min_out := CompileHeliosO2(a, &min_m, 0, O2TestOpts(feat, TargetOs.Windows, true)).Must()
        Assert(!BytesContain(min_out.code, bad_bin.Bytes()))
        Assert(BytesContain(min_out.code, good_bin.Bytes()))

        // Encode forbidden buggy & expected fixed `VecCmp(Cmpps, Lt, X15, X14, X15)` sequences:
        var bad_cmp := masm_x64.Enc.NewFor(a, feat)
        bad_cmp.SseMov(masm_x64.VecMove.Movaps, XmmScratch2, XmmScratch)
        bad_cmp.SseMov(masm_x64.VecMove.Movaps, XmmScratch, XmmScratch2)
        bad_cmp.SseCmpRR(masm_x64.VecCmp.Cmpps, masm_x64.CmpPred.Lt, XmmScratch, XmmScratch2)
        bad_cmp.Finish().Must()

        var good_cmp := masm_x64.Enc.NewFor(a, feat)
        good_cmp.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffO2ScratchD), XmmScratch)
        good_cmp.SseMov(masm_x64.VecMove.Movaps, XmmScratch, XmmScratch2)
        good_cmp.SseCmpRM(masm_x64.VecCmp.Cmpps, masm_x64.CmpPred.Lt, XmmScratch, MemOff(RegFp, OffO2ScratchD))
        good_cmp.Finish().Must()

        gt_out := CompileHeliosO2(a, &gt_m, 0, O2TestOpts(feat, TargetOs.Windows, true)).Must()
        Assert(!BytesContain(gt_out.code, bad_cmp.Bytes()))
        Assert(BytesContain(gt_out.code, good_cmp.Bytes()))
    }
}

// --- Regression Test B2: Spilled `i32x4.trunc_sat_f32x4_u` Across Baseline / V2 / V3 ---

test "o2_simd_b2_trunc_sat_f32x4_u_spilled_no_clobber" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // `res = i32x4.trunc_sat_f32x4_u(p0)` crosses imported `call 0` -> `res` MUST be `Spill16` (`dst == XmmScratch2`)!
    var body := WBin.New(a)
    body.U32(1)
    body.U32(1)
    body.B(0x7B)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpPrefixFd)
    body.U32(wasm.SimdI32x4TruncSatF32x4U)
    body.B(wasm.OpLocalSet)
    body.U32(2)
    body.B(wasm.OpLocalGet)
    body.U32(1)
    body.B(wasm.OpCall)
    body.U32(0)
    body.B(wasm.OpLocalGet)
    body.U32(2)
    body.B(wasm.OpPrefixFd)
    body.U32(wasm.SimdV128Xor)
    body.B(wasm.OpEnd)

    m := ValidateTestMod(alloc, BuildImportV128Mod(a, body.out.Items()))
    defer m.Free(alloc)

    // Verify regalloc indeed placed the `trunc_sat` result in `Spill16`!
    f := wasm_ir.BuildAndOptimizeO2(a, &m, 0, wasm_ir.BuildOptions.Default(true), wasm_ir.OptOptions.Default()).Must()
    ra := AllocateRegsO2(a, &m, &f, cpu.FeatureSet.V3).Must()
    var saw_spilled_trunc := false
    for i in 0..f.insts.Len() {
        inst := &f.insts[i]
        if inst.op == wasm_ir.IrOp.SimdUnary && Trunc[u32](inst.imm) == wasm.SimdI32x4TruncSatF32x4U {
            loc := ra.locs[Cast[int](inst.result)]
            Assert(loc.kind == O2LocKind.Spill16)
            Assert((-loc.rbp_off) % 16 == 0)
            saw_spilled_trunc = true
        }
    }
    Assert(saw_spilled_trunc)

    tiers: [3]cpu.FeatureSet = [cpu.FeatureSet.Baseline, cpu.FeatureSet.V2, cpu.FeatureSet.V3]
    for ti in 0..3 {
        feat := tiers[ti]
        use_avx := feat.Has(cpu.Feature.Avx)

        var bad := masm_x64.Enc.NewFor(a, feat)
        if use_avx {
            bad.VexRRR(masm_x64.VecOp.Pandn, masm_x64.VecLen.L128, XmmScratch2, XmmScratch2, XmmScratch2)
        } else {
            bad.SseRR(masm_x64.VecOp.Pandn, XmmScratch2, XmmScratch2)
        }
        bad.Finish().Must()

        var good := masm_x64.Enc.NewFor(a, feat)
        if use_avx {
            good.VexStore(masm_x64.VecMove.Movdqa, masm_x64.VecLen.L128, MemOff(RegFp, OffFrameTempA), XmmScratch2)
            good.VexLoad(masm_x64.VecMove.Movdqa, masm_x64.VecLen.L128, XmmScratch2, MemOff(RegFp, OffFrameTempB))
            good.VexRRM(masm_x64.VecOp.Pandn, masm_x64.VecLen.L128, XmmScratch2, XmmScratch2, MemOff(RegFp, OffFrameTempA))
        } else {
            good.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), XmmScratch2)
            good.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempB))
            good.SseRM(masm_x64.VecOp.Pandn, XmmScratch2, MemOff(RegFp, OffFrameTempA))
        }
        good.Finish().Must()

        out := CompileHeliosO2(a, &m, 0, O2TestOpts(feat, TargetOs.Windows, true)).Must()
        Assert(!BytesContain(out.code, bad.Bytes()))
        Assert(BytesContain(out.code, good.Bytes()))
    }
}

// --- Regression Test B3: Baseline SSE2 Spilled `i64x2.gt_s` (`EmitO2Pcmpgtq`) ---

test "o2_simd_b3_pcmpgtq_baseline_spilled_no_clobber" (sys: &System) {
    alloc := sys.heap.Alloc()
    a := sys.arena

    // `res = i64x2.gt_s(p0, p1)` crosses imported `call 0` -> `res` MUST be `Spill16` (`dst == XmmScratch2`)!
    var body := WBin.New(a)
    body.U32(1)
    body.U32(1)
    body.B(0x7B)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpLocalGet)
    body.U32(1)
    body.B(wasm.OpPrefixFd)
    body.U32(wasm.SimdI64x2GtS)
    body.B(wasm.OpLocalSet)
    body.U32(2)
    body.B(wasm.OpLocalGet)
    body.U32(0)
    body.B(wasm.OpCall)
    body.U32(0)
    body.B(wasm.OpLocalGet)
    body.U32(2)
    body.B(wasm.OpPrefixFd)
    body.U32(wasm.SimdV128Xor)
    body.B(wasm.OpEnd)

    m := ValidateTestMod(alloc, BuildImportV128Mod(a, body.out.Items()))
    defer m.Free(alloc)

    f := wasm_ir.BuildAndOptimizeO2(a, &m, 0, wasm_ir.BuildOptions.Default(true), wasm_ir.OptOptions.Default()).Must()
    ra := AllocateRegsO2(a, &m, &f, cpu.FeatureSet.Baseline).Must()
    var saw_spilled_gt := false
    for i in 0..f.insts.Len() {
        inst := &f.insts[i]
        if inst.op == wasm_ir.IrOp.SimdBinary && Trunc[u32](inst.imm) == wasm.SimdI64x2GtS {
            loc := ra.locs[Cast[int](inst.result)]
            Assert(loc.kind == O2LocKind.Spill16)
            Assert((-loc.rbp_off) % 16 == 0)
            saw_spilled_gt = true
        }
    }
    Assert(saw_spilled_gt)

    var bad := masm_x64.Enc.NewFor(a, cpu.FeatureSet.Baseline)
    bad.SseRR(masm_x64.VecOp.Por, XmmScratch2, XmmScratch2)
    bad.Finish().Must()

    var good := masm_x64.Enc.NewFor(a, cpu.FeatureSet.Baseline)
    good.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffFrameTempA))
    good.SseRM(masm_x64.VecOp.Pcmpgtd, XmmScratch, MemOff(RegFp, OffFrameTempB))
    good.SseRR(masm_x64.VecOp.Por, XmmScratch, XmmScratch2)
    good.SseShufRR(masm_x64.VecShuf.Pshufd, XmmScratch2, XmmScratch, 0xF5)
    good.Finish().Must()

    out := CompileHeliosO2(a, &m, 0, O2TestOpts(cpu.FeatureSet.Baseline, TargetOs.Windows, true)).Must()
    Assert(!BytesContain(out.code, bad.Bytes()))
    Assert(BytesContain(out.code, good.Bytes()))
}
