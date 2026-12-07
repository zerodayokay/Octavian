// Tier 2 Helios-Wasm O2 SSA IR (`oct_jit.wasm_ir`): compact SSA-with-block-parameters IR,
// single-pass Wasm Core 2.0 + SIMD128 -> SSA builder, independent dominator-based IR verifier,
// and peak O2 optimizing passes (inlining, constant folding, algebraic & magic-multiply strength
// reduction, address-mode & compare-branch fusion, scoped GVN, LICM, BCE, and DCE).
// 100% pure safe Mk (zero unsafe, zero panics on valid or invalid inputs).

import layout
import oct_base.bits
import oct_front.wasm

/// Layer witness for workspace dependency checks (`oct_jit.wasm_ir`, layer 6).
export Layer(): int {
    return 1 + layout.Layer() + bits.Layer() + wasm.Layer()
}

/// Builds SSA IR for defined function `defined_func_idx`, runs `OptimizeO2`, and verifies the result.
export BuildAndOptimizeO2(
    a: &Arena,
    m: &wasm.WasmModule,
    defined_func_idx: u32,
    build_opts: BuildOptions,
    opt_opts: OptOptions,
): WasmIrError!Func from a {
    var f := try BuildFunc(a, m, defined_func_idx, build_opts)
    try OptimizeO2(a, mut f, m, opt_opts)
    return f
}
