// Why: provides staged constant-fold compilation for trivial verified Lumen functions
// into dependency-guarded Helios code objects before full runtime execution.
// What: HeliosFoldArtifact, CompileHeliosFold, CompileReservedHeliosFold, and internal
// template compilation helpers for diagnostic unblinded fold artifacts.
// How: checks strict constant-addition bytecode shape, runs O1/LSRA/IselRun, verifies
// allocation/recipes, and stages code through masm.StageHeliosRayDepsBody with stack maps.

import helios
import helios_ir
import layout
import oct_base.hash
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.trusted
import oct_heap.word
import oct_platform.cpu
import masm
import masm_x64
import verify_rel

/// Staged fold frame and identity shared by the diagnostic and blinded folds. The native template,
/// maps and unwind offsets belong to the exact verified Ray image and its prepared slot.
export view struct HeliosFoldArtifact {
    function: u32
    image: trusted.ImageRef
    reservation: &trusted.PreparedCodeObjectReservation
    native: masm.HeliosRayDepCode
    maps: []u32
}

/// The function-state slot whose verified image was compiled.
export HeliosFoldArtifact.FunctionIndex(&self): u32 {
    return self.function
}

/// The original verified image of FunctionIndex.
export HeliosFoldArtifact.Image(&self): trusted.ImageRef {
    return self.image
}

/// The issuer-bound, unpublished slot named by the descriptor and dependency tests.
export HeliosFoldArtifact.Reservation(&self): &trusted.PreparedCodeObjectReservation from self {
    return self.reservation
}

/// Bytes, relocations, and native labels from the one finalized encoder.
export HeliosFoldArtifact.Native(&self): &masm.HeliosRayDepCode from self {
    return &self.native
}

/// Stack-map words for the return PCs in Native.
export HeliosFoldArtifact.MapWords(&self): []u32 from self {
    return self.maps
}

/// Rechecks the same verified function and issuer-bound pending slot. The installer must repeat these
/// checks under its own authority before any release store.
export HeliosFoldArtifact.StillPending(&self, table: &trusted.CodeTable): bool {
    input := table.PreparedHeliosRayInput(self.reservation, self.function) else { return false }
    return input.image.Ref().Addr() == self.image.Addr()
}

// The narrow staged entry reads no argument, this, local, environment or constant-pool state. It
// accepts a single statically int32 addition and the generator's unreachable fall-through return.
FoldInput(rec: &lumen.CodeRecord, entry: &trusted.CodeTableEntry): ?i32 {
    if rec.kind != lumen.FunctionKind.Normal || rec.flags != (lumen.FlagStrict | lumen.FlagSimpleParams) ||
        rec.param_count != 0 || rec.local_count != 0 || rec.length != 0 ||
        rec.param_count != entry.Arity() || rec.reg_count != entry.Regs() ||
        rec.captures.Len() != 0 || rec.consts.Len() != 0 || rec.handlers.Len() != 0 ||
        rec.suspends.Len() != 0 || rec.slots.Len() != 1 || rec.slots[0] != sem.SlotKind.Arith {
        return none
    }
    code := rec.code.Items()
    load := lumen.DecodeInstruction(code, 0) else { return none }
    add := lumen.DecodeInstruction(code, load.len) else { return none }
    ret := lumen.DecodeInstruction(code, add.pc + add.len) else { return none }
    undef := lumen.DecodeInstruction(code, ret.pc + ret.len) else { return none }
    end := lumen.DecodeInstruction(code, undef.pc + undef.len) else { return none }
    if load.op != ops.Op.LdInt || add.op != ops.Op.AddImm || ret.op != ops.Op.Return ||
        undef.op != ops.Op.LdUndef || end.op != ops.Op.Return || int(end.pc + end.len) != code.Len() ||
        load.operands[0].val != add.operands[1].val || add.operands[0].val != ret.operands[0].val ||
        add.operands[3].val != 0 || undef.operands[0].val != end.operands[0].val {
        return none
    }
    // The decoder sign-extends each Imm from at most 32 bits. The specialized case must not overflow.
    sum := load.operands[1].val + add.operands[2].val
    result := Trunc[i32](sum)
    return if sum == i64(result) { some(result) } else { none }
}

// Neither the constant operands nor the staged graph assume a runtime validity cell; the separate
// NoDebug dependency belongs to the outer owner of the prepared slot.
struct FoldNoCells {
    unused: u8
}

impl helios.ValidityCells for FoldNoCells {
    Holds(&self, cell: helios.Assumption): bool {
        return false
    }
}

FoldSelect(a: &Arena, rec: &lumen.CodeRecord): layout.CompileError!IselOut from a {
    // The only AddImm inputs are int32 constants proven by FoldInput; no runtime feedback is needed.
    var profiles := [helios.BuildEmptyProfile()]
    profiles[0].types = sem.FbInt32
    var g := helios_ir.Graph.New(a)
    var b := helios.Builder.New(a, helios.CompileInput(rec: rec, profiles: profiles[..]), helios.BuildFrame.Outer())
    try b.EnterDefault(mut g)
    var pass := helios.BuildPass.New(a, b, helios.LowSpectrum.New(a, helios.LowStubSource(unused: 0)), FoldNoCells(unused: 0), 0)
    _ = try helios.RunStepped(mut pass, mut g, helios.DefaultStepBudget)
    var eliminate := try helios.LinRedundancy.New(a, &g, helios.LinScope.Block)
    _ = try helios.RunStepped(mut eliminate, mut g, helios.DefaultStepBudget)
    var fold := try helios.LinConstFold.New(a, &g)
    _ = try helios.RunStepped(mut fold, mut g, helios.DefaultStepBudget)
    var clean := try helios.LinCopyProp.New(a, &g)
    _ = try helios.RunStepped(mut clean, mut g, helios.DefaultStepBudget)
    lsra := try helios.LsraRun(mut g, helios_ir.Abi.Win64, a, helios.DefaultStepBudget)
    try verify_rel.VerifyJ27(lsra.Func(), lsra.Alloc())
    return try IselRun(&g, lsra.Func(), lsra.Alloc(), cpu.FeatureSet.Baseline, a)
}

FoldMapWords(a: &Arena, native: &masm.HeliosRayDepCode): layout.CompileError![]u32 from a {
    no_spills: [0]helios_ir.MachMapSlot = []
    var maps := try SmapBuild.New(a)
    code_len := native.Bytes().Len()
    for pc in [native.validate_return, native.cold_returns[0], native.cold_returns[1], native.cold_returns[2]] {
        if pc <= 0 || pc >= code_len {
            fail layout.CompileError.Verify()
        }
        try maps.Add(a, Trunc[u32](pc), no_spills[..])
    }
    return try maps.Finish(a)
}

/// Compiles the unblinded diagnostic fold for the exact pending slot. These bytes are diagnostic only.
export CompileHeliosFold(a: &Arena, table: &trusted.CodeTable, function: u32,
    reservation: &trusted.PreparedCodeObjectReservation): layout.CompileError!HeliosFoldArtifact from a, reservation {
    (fold, scalar: _) := try CompileFoldTemplate(a, table, function, reservation, none)
    return fold
}

/// Compiles the diagnostic fold for the staged slot's bound function and verified image.
export CompileReservedHeliosFold(a: &Arena, slot: &trusted.PreparedHeliosDepSlot):
    layout.CompileError!HeliosFoldArtifact from a, slot {
    (fold, scalar: _) := try CompileReservedFoldTemplate(a, slot, none)
    return fold
}

CompileReservedFoldTemplate(a: &Arena, slot: &trusted.PreparedHeliosDepSlot, seed: ?hash.Secret):
    layout.CompileError!(fold: HeliosFoldArtifact, scalar: i32) from a, slot {
    (function, entry, image: img) := slot.ReadInput() else { fail layout.CompileError.Verify() }
    (fold, scalar) := try CompilePreparedHeliosFold(a, function, slot.Reservation(), &entry, &img, seed)
    if !fold.Reservation().MatchesPendingHeliosRay(fold.FunctionIndex(), fold.Image()) {
        fail layout.CompileError.Verify()
    }
    return (fold: fold, scalar: scalar)
}

CompileFoldTemplate(a: &Arena, table: &trusted.CodeTable, function: u32,
    reservation: &trusted.PreparedCodeObjectReservation, seed: ?hash.Secret):
    layout.CompileError!(fold: HeliosFoldArtifact, scalar: i32) from a, reservation {
    (entry, image: img) := table.PreparedHeliosRayInput(reservation, function) else { fail layout.CompileError.Verify() }
    (fold, scalar) := try CompilePreparedHeliosFold(a, function, reservation, &entry, &img, seed)
    if !fold.StillPending(table) {
        fail layout.CompileError.Verify()
    }
    return (fold: fold, scalar: scalar)
}

CompilePreparedHeliosFold(a: &Arena, function: u32, reservation: &trusted.PreparedCodeObjectReservation,
    entry: &trusted.CodeTableEntry, img: &trusted.TrustedImage, seed: ?hash.Secret):
    layout.CompileError!(fold: HeliosFoldArtifact, scalar: i32) from a, reservation {
    rec := lumen.ReadImage(a, img.Bytes()) else err {
        match err {
            OutOfMemory { fail helios_ir.LimitError() }
            _ { fail layout.CompileError.Verify() }
        }
    }
    result := FoldInput(&rec, entry) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
    }

    selected := try FoldSelect(a, &rec)
    f := &selected.func
    al := &selected.alloc
    // Selection re-points the allocator's locations and moves. Check the actual form we will emit.
    try verify_rel.VerifyAlloc(f, al, a)
    (ret, bits) := try EmitFoldShape(f, al)
    if bits != word.BoxInt32(result) {
        fail layout.CompileError.Verify()
    }
    frame_size := masm.ShimShadowBytes - layout.HeliosClosure
    index := reservation.Index()
    key := if secret := seed { some(FoldMaskKey(secret, index)) } else { none }
    native := try masm.StageHeliosRayDepsBody(a, index, frame_size, false, fn(e: mut masm_x64.Enc): layout.CompileError!void {
        if mask := key {
            masm.EmitBlindedHeliosFold(e, bits, mask)
        } else {
            try EmitFoldReturn(e, f, al, ret)
        }
    })
    maps := try FoldMapWords(a, &native)
    artifact := HeliosFoldArtifact(function: function, image: img.Ref(), reservation: reservation,
        native: native, maps: maps)
    return (fold: artifact, scalar: result)
}
