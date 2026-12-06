// Why: lowers remaining non-vector Helios IR ops (checked div/mod, clz, Float64
// math, NaN-boxing, tag tests, globals, strings, Atomics, ConstructJs) to MopX64 macros.
// What: IselSelectExt, IselSelectBaselineFloatRound, IselSelectInt32Clz, and
// IselSignMaskOrMacro.
// How: maps multi-instruction runtime/math sequences to dedicated MopX64 macro opcodes
// while preserving 1-to-1 operand locations, clobbers, stack maps, and exit recipes.

import helios_ir
import layout
import oct_platform.cpu

// Selects all extended scalar, guard, global, string, atomic, construct, and vector IR ops.
IselSelectExt(st: mut IselSel, op: helios_ir.Op): layout.CompileError!void {
    match op {
        // ---- Int32 division, remainder, overflow/minus-zero predicates, and baseline CLZ ----
        .Int32Div | .Int32Mod | .Int32DivChecked | .Int32ModChecked |
            .Int32AddFits | .Int32SubFits | .Int32MulFits | .Int32NegFits |
            .Int32MulNotMinusZero | .Int32DivFits | .Int32DivNotMinusZero |
            .Int32ModFits | .Int32ModNotMinusZero | .Uint32FitsInt32 {
            try IselMacro(st, MopX64.IntDivMod, u64(u16(op)))
        }

        // ---- Float64 complex arithmetic, rounding, comparisons, and ToInt32 truncation ----
        .Float64Mod | .Float64Pow | .Float64Min | .Float64Max |
            .Float64Round | .Float64Fround | .Float64Eq | .Float64Ne |
            .Float64IsInt32 | .Float64IsNaN | .TruncateFloat64ToInt32 {
            try IselMacro(st, MopX64.FloatMacro, u64(u16(op)))
        }

        // ---- NaN-boxing and unboxing ----
        .BoxInt32 | .BoxUint32 | .BoxFloat64 | .BoxBit | .BoxIndex |
            .UnboxFloat64 | .UnboxBit {
            imm := u64(u16(op)) | ((st.g.NodeAt(st.node).imm & 0xFF) << 16)
            try IselMacro(st, MopX64.BoxMacro, imm)
        }

        // ---- Tag tests, truthiness, and typeof ----
        .TagTest | .ToBoolean | .TypeOf {
            imm := u64(u16(op)) | ((st.g.NodeAt(st.node).imm & 0xFF) << 16)
            try IselMacro(st, MopX64.TagMacro, imm)
        }

        // ---- Inline guards (CheckTag, CheckElementsKind, CheckNotHole, CheckFunction, CheckSameRealm, CheckNotDetached, CheckBrandRange) ----
        .CheckTag | .CheckElementsKind | .CheckNotHole | .CheckFunction |
            .CheckSameRealm | .CheckNotDetached | .CheckBrandRange {
            try IselMacro(st, MopX64.CheckGuard, st.g.NodeAt(st.node).imm)
        }

        // ---- Globals, intrinsics, data-cage address, and strings ----
        .DataAddr | .LoadGlobal | .StoreGlobal | .LoadIntrinsic | .StringCodeUnit {
            try IselMacro(st, MopX64.GlobalMacro, st.g.NodeAt(st.node).imm)
        }
        .StringLength {
            d := st.Out()
            s := st.In(0)
            if s.loc.kind == helios_ir.LocKind.Gpr {
                _ = try st.Emit(MopX64.LoadCage32, Cast[u64](layout.StrUnits), false)
                try st.Def(d)
                try st.Use(s)
            } else {
                try IselMacro(st, MopX64.GlobalMacro, 0)
            }
        }

        // ---- Shared-memory / TypedArray Atomics ----
        .Atomic {
            try IselMacro(st, MopX64.AtomicMacro, st.g.NodeAt(st.node).imm)
        }

        // ---- ConstructJs and AllocArguments ----
        .ConstructJs {
            try IselMacro(st, MopX64.CallJs, 1)
        }
        .AllocArguments {
            try IselMacro(st, MopX64.AllocInline, 0)
        }

        // ---- Refinement and detached rematerialization recipes ----
        .Refine {
            try IselCopy(st)
        }
        .RematObject | .RematArguments {
            _ = try st.Emit(MopX64.Nop, 0, false)
            try st.Def(st.Out())
        }

        // ---- O2 SIMD Vector ops (27 Vec* ops) ----
        _ {
            try IselSelectVec(st, op)
        }
    }
}

// Baseline `Int32Clz` when `Lzcnt` is unavailable, or `Float64Floor`/`Ceil`/`Trunc` when `Sse41` is unavailable.
IselSelectBaselineFloatRound(st: mut IselSel, op: helios_ir.Op): layout.CompileError!void {
    if st.set.Has(cpu.Feature.Sse41) {
        mode: u64 = match op {
            .Float64Floor { 9 }
            .Float64Ceil { 10 }
            _ { 11 }
        }
        try IselRound(st, mode)
        return
    }
    try IselMacro(st, MopX64.FloatMacro, u64(u16(op)))
}

// Baseline `Int32Clz` fallback (`bsr` + `cmove`) when `Lzcnt` is unavailable.
IselSelectInt32Clz(st: mut IselSel): layout.CompileError!void {
    if st.set.Has(cpu.Feature.Lzcnt) {
        try IselUnary(st, MopX64.Lzcnt32, false)
        return
    }
    try IselMacro(st, MopX64.IntClzBase, 0)
}

// Fallback for `Float64Neg` / `Float64Abs` when the input is spilled or constant (avoids `IselUnsupported`).
IselSignMaskOrMacro(st: mut IselSel, op: MopX64, mask: u64): layout.CompileError!void {
    a := st.In(0)
    if a.loc.IsReg() {
        try IselSignMask(st, op, mask)
        return
    }
    try IselMacro(st, MopX64.FloatMacro, u64(u16(st.g.Op(st.node))))
}
