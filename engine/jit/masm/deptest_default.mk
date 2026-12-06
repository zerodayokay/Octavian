// Why: Staging and testing a default-entry Helios frame with Ray-baseline dependency checks requires a finalized code artifact with resolved unwind and slow-path offsets.
// What: `HeliosRayDepCode`, `HeliosRayDepCode.Bytes`, `HeliosRayDepCode.Storage`, `HeliosRayDepCode.Relocs`, `StageHeliosRayDeps`, and `StageHeliosRayDepsBody`.
// How: Emits `PrologueHeliosDefault`, wires `DependencyTest` to out-of-line validation (`ShimId.ValidateDeps`) and `DetourEnterRay` cold paths, and resolves unwind metadata upon finalization.

import layout
import oct_object.protector
import oct_platform.cpu
import masm_x64

/// One finalized Win64 default-entry witness and its dependency, unwind, and detour locations.
/// This artifact has no installed code or shim authority.
export view struct HeliosRayDepCode {
    code: masm_x64.Asm
    export frame: FrameUnwind
    export body: int
    export return_jump: int
    export slow: int
    export validate_return: int
    export detour: int
    export detour_leave: int
    export detour_jump: int
    export exit: int
    export cold_returns: [3]int
    export cold_unwind: FrameColdUnwind
}

/// Final instruction extent, including the prologue and both cold paths. Use this extent for unwind rows.
export HeliosRayDepCode.Bytes(&self): []u8 {
    return self.code.enc.Bytes()[..self.code.enc.CodeLen()]
}

/// Complete finalized object storage, including alignment padding and any constant pool.
export HeliosRayDepCode.Storage(&self): []u8 from self {
    return self.code.enc.Bytes()
}

/// Final relocations of these same native bytes.
export HeliosRayDepCode.Relocs(&self): []masm_x64.Reloc {
    return self.code.enc.Relocs()
}

/// Stages a Win64 default entry with a Ray baseline and a diagnostic body that leaves immediately.
/// The optional unreachable gap exercises branch relaxation without changing runtime control.
/// Live use needs committed active-realm admission, the actual argument loads and an owned Validate shim.
export StageHeliosRayDeps(a: &Arena, index: u32, frame_size: int, ray_baseline: bool, relax_body: bool): layout.CompileError!HeliosRayDepCode from a {
    if !ray_baseline {
        fail layout.CompileError.Verify()
    }
    return try StageHeliosRayDepsBody(a, index, frame_size, relax_body, fn(e: mut masm_x64.Enc): layout.CompileError!void {})
}

/// The caller's certified body emits in this encoder, after dependency admission and home loads.
/// This owner emits the jump to the balanced return and resolves every offset after relaxation.
export StageHeliosRayDepsBody(a: &Arena, index: u32, frame_size: int, relax_body: bool,
    const emit: fn(e: mut masm_x64.Enc): layout.CompileError!void): layout.CompileError!HeliosRayDepCode from a {
    if frame_size < ShimShadowBytes - layout.HeliosClosure - layout.FrameWordBytes {
        fail layout.CompileError.Verify()
    }
    var code := HeliosFrameCode(a, cpu.FeatureSet.Baseline)
    var frame := Frame.New(layout.FrameKindHelios)
    frame.PrologueHeliosDefault(mut code, index, frame_size)
    if code.enc.Failure() != Fault.None {
        fail layout.CompileError.Verify()
    }
    slow := code.enc.NewLabel()
    homes := code.enc.NewLabel()
    frame.DependencyTest(mut code, index, Gpr.Rax, slow)
    code.enc.Bind(homes)
    frame.LoadHeliosDefaultHomes(mut code)
    body := ColdSite(mut code.enc, true)
    try emit(mut code.enc)
    return_jump := ColdSite(mut code.enc, true)
    code.enc.JmpRelax(frame.Exit())
    if relax_body {
        code.enc.Nop(130)
    }
    detour := code.enc.NewLabel()
    code.enc.Bind(slow)
    // RAX still names the table loaded by the fast test. Only UNVALIDATED may call Validate.
    code.enc.AluMSite(masm_x64.RelocKind.Imm32CodeObject, AluOp.Cmp, Width.W8, Gpr.Rax, Trunc[i32](index), i32(protector.DepUnvalidated))
    code.enc.JccRelax(Cond.Ne, detour)

    // Populate the closure home before publishing exit_fp/pc. CallShim's LEA kills the temporary closure in RAX.
    frame.LoadHeliosDefaultHomes(mut code)
    validate := frame.CallShim(mut code, ShimId.Validate, none)
    frame.SentinelTest(mut code, frame.Exit())
    frame.DependencyTest(mut code, index, Gpr.Rax, detour)
    code.enc.JmpRelax(homes)

    code.enc.Bind(detour)
    code.enc.StepM(masm_x64.StepOp.Dec, Width.W32, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxJsDepth)))
    detour_leave := ColdSite(mut code.enc, true)
    CallTearDown(mut code.enc)
    detour_jump := ColdSite(mut code.enc, true)
    code.enc.JmpStub(SharedStubId.EnterRay.Id())

    ends := try frame.FinishHeliosDefaultWithUnwind(mut code)
    return HeliosRayDepCode(
        frame: frame.Win64Unwind(),
        body: code.enc.LabelOffset(body) else { fail layout.CompileError.Verify() },
        return_jump: code.enc.LabelOffset(return_jump) else { fail layout.CompileError.Verify() },
        slow: code.enc.LabelOffset(slow) else { fail layout.CompileError.Verify() },
        validate_return: code.enc.LabelOffset(validate) else { fail layout.CompileError.Verify() },
        detour: code.enc.LabelOffset(detour) else { fail layout.CompileError.Verify() },
        detour_leave: code.enc.LabelOffset(detour_leave) else { fail layout.CompileError.Verify() },
        detour_jump: code.enc.LabelOffset(detour_jump) else { fail layout.CompileError.Verify() },
        exit: code.enc.LabelOffset(frame.Exit()) else { fail layout.CompileError.Verify() },
        cold_returns: ends.returns, cold_unwind: ends.cold, code: code,
    )
}
