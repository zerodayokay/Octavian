// Why: lowers remaining non-vector Helios IR ops (checked div/mod, clz, Float64
// math, NaN-boxing, tag tests, globals, strings, Atomics, ConstructJs) to MopX64 macros.
// What: IselSelectExt, IselSelectBaselineFloatRound, IselSelectInt32Clz, and
// IselSignMaskOrMacro.
// How: maps multi-instruction runtime/math sequences to dedicated MopX64 macro opcodes
// while preserving 1-to-1 operand locations, clobbers, stack maps, and exit recipes.

import helios_ir
import layout
import masm_x64
import oct_platform.cpu

// Direct zero-spill selection for `Int32AddFits` / `Int32SubFits` / `Int32MulFits` / `Int32NegFits` / `Uint32FitsInt32`,
// using scratch `r11` + `CompareResult` so `Guard`/`Branch` fuse directly into `jo`/`je`/`js` without `[rsp]` spills.
IselSelectIntFits(st: mut IselSel, op: helios_ir.Op): layout.CompileError!void {
    d := st.Out()
    if !d.loc.IsReg() && !st.FusesNext(d.v) {
        try IselMacro(st, MopX64.IntDivMod, u64(u16(op)))
        return
    }
    if op == helios_ir.Op.Int32NegFits {
        a := st.In(0)
        x := if a.loc.kind == helios_ir.LocKind.Const { try st.Reg(a, false) } else { a }
        _ = try st.Emit(MopX64.Cmp32I, u64(Trunc[u32](i64(-0x8000_0000))), false)
        try st.Use(x)
        try st.CompareResult(masm_x64.Cond.Ne)
        return
    }
    if op == helios_ir.Op.Uint32FitsInt32 {
        a := st.In(0)
        x := if a.loc.kind == helios_ir.LocKind.Const { try st.Reg(a, false) } else { a }
        try IselEmitCmpImm(st, x, 0, false)
        try st.CompareResult(masm_x64.Cond.Ns)
        return
    }
    a := st.In(0)
    b := st.In(1)
    if a.loc.kind == helios_ir.LocKind.Const && b.loc.kind == helios_ir.LocKind.Const {
        try IselMacro(st, MopX64.IntDivMod, u64(u16(op)))
        return
    }
    if imm := st.Imm(b, false) {
        t := try st.Temp(false, helios_ir.Rep.Int32)
        mop := match op {
            .Int32AddFits { MopX64.Add32I }
            .Int32SubFits { MopX64.Sub32I }
            _ { MopX64.Imul32I }
        }
        _ = try st.Emit(mop, u64(Trunc[u32](i64(imm))), false)
        try st.Def(t)
        try st.Use(a)
        try st.CompareResult(masm_x64.Cond.No)
        return
    }
    if op != helios_ir.Op.Int32SubFits {
        if imm := st.Imm(a, false) {
            t := try st.Temp(false, helios_ir.Rep.Int32)
            mop := if op == helios_ir.Op.Int32AddFits { MopX64.Add32I } else { MopX64.Imul32I }
            _ = try st.Emit(mop, u64(Trunc[u32](i64(imm))), false)
            try st.Def(t)
            try st.Use(b)
            try st.CompareResult(masm_x64.Cond.No)
            return
        }
    }
    if a.loc.kind == helios_ir.LocKind.Const {
        ar := try st.Reg(a, false)
        t := try st.Chain(ar, helios_ir.Rep.Int32)
        _ = try st.Emit(MopX64.Sub32, 0, false)
        try st.Def(t)
        try st.Use(ar)
        try st.Use(b)
        try st.CompareResult(masm_x64.Cond.No)
        return
    }
    t := try st.Temp(false, helios_ir.Rep.Int32)
    mop := match op {
        .Int32AddFits { MopX64.Add32 }
        .Int32SubFits { MopX64.Sub32 }
        _ { MopX64.Imul32 }
    }
    _ = try st.Emit(mop, 0, false)
    try st.Def(t)
    try st.Use(a)
    try st.Use(b)
    try st.CompareResult(masm_x64.Cond.No)
}

// Selects all extended scalar, guard, global, string, atomic, construct, and vector IR ops.
IselSelectExt(st: mut IselSel, op: helios_ir.Op): layout.CompileError!void {
    match op {
        // ---- Int32 fits predicates (direct r11 + fused CompareResult, zero stack spills) ----
        .Int32AddFits | .Int32SubFits | .Int32MulFits | .Int32NegFits | .Uint32FitsInt32 {
            try IselSelectIntFits(st, op)
        }

        // ---- Int32 division, remainder, minus-zero predicates, and baseline CLZ ----
        .Int32Div | .Int32Mod | .Int32DivChecked | .Int32ModChecked |
            .Int32MulNotMinusZero | .Int32DivFits | .Int32DivNotMinusZero |
            .Int32ModFits | .Int32ModNotMinusZero {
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
        .DataAddr | .LoadGlobal | .StoreGlobal | .LoadIntrinsic | .LoadShapePrototype | .StringCodeUnit {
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
