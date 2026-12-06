// Why: Completes IC stub lowering with table-chaining, finalization, generic/megamorphic templates, and inline native `BrandSlot` get/set compilers.
// What: `EmitTableChainStep`, `FinishStubTemplate`, `LowerTemplateOps*`, `EmitBailoutTemplate`, `EmitMegamorphicTemplate`, `CompileBrandSlotInlineGet`, and `CompileBrandSlotInlineSet`.
// How: Emits either `ret` or a tail `jmp` to `IcCallAccessor`, binds the miss label with optional `StubTable` chaining via `Abs64Cluster` before `IcMiss`, and builds self-contained `BrandSlot` templates enforcing object/shape guards and SATB write barriers.

import layout
import oct_exec.ic
import oct_front.spectrum.sem
import oct_heap.barrier
import oct_heap.word
import masm_x64

// Emits optional [r10 + StubNext] table chain jump using Abs64Cluster before the patchable miss_stub jump.
// Preserves `r10` (`StubRecordReg`) across every fallback path until transferring control to a verified IcStub target.
EmitTableChainStep(enc: mut masm_x64.Enc, targets: &IcTargets, miss_fallback: masm_x64.Label) {
    table_lbl := enc.Abs64(masm_x64.RelocKind.Abs64Cluster, targets.stub_table_id)
    enc.TestRR(masm_x64.Width.W64, StubRecordReg, StubRecordReg)
    enc.Jcc(masm_x64.Cond.E, miss_fallback)
    enc.MovRM(masm_x64.Width.W32, ScratchPrimary, masm_x64.Mem.Plus(StubRecordReg, Trunc[i32](layout.StubNext)))
    enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchPrimary, FirstStubImm)
    enc.Jcc(masm_x64.Cond.B, miss_fallback)
    enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, ScratchPrimary, Trunc[i32](targets.stub_table_mask))
    enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchPrimary, FirstStubImm)
    enc.Jcc(masm_x64.Cond.B, miss_fallback)
    enc.MovRM(masm_x64.Width.W64, ScratchAux, masm_x64.Mem.Rip(table_lbl))
    enc.TestRR(masm_x64.Width.W64, ScratchAux, ScratchAux)
    enc.Jcc(masm_x64.Cond.E, miss_fallback)
    enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, ScratchPrimary, ShiftStubRecord)
    enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, ScratchAux, ScratchPrimary)
    // Check CxCodeTable != 0 and validate CodeKindIcStub + non-null entry address before updating r10.
    enc.MovRM(masm_x64.Width.W64, ScratchPrimary, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxCodeTable)))
    enc.TestRR(masm_x64.Width.W64, ScratchPrimary, ScratchPrimary)
    enc.Jcc(masm_x64.Cond.E, miss_fallback)
    enc.MovRM(masm_x64.Width.W32, ScratchPrimary, masm_x64.Mem.Plus(ScratchAux, Trunc[i32](layout.StubTemplate)))
    enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, ScratchPrimary, DescriptorIndexMaskImm)
    enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, ScratchPrimary, ShiftCodeEntry)
    enc.AluRM(masm_x64.AluOp.Add, masm_x64.Width.W64, ScratchPrimary, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxCodeTable)))
    enc.MovRM(masm_x64.Width.W32, ScratchPrimary, masm_x64.Mem.Plus(ScratchPrimary, Trunc[i32](layout.CodeEntryKindWord)))
    enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, ScratchPrimary, CodeKindMaskImm)
    enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchPrimary, IcStubCodeKindImm)
    enc.Jcc(masm_x64.Cond.Ne, miss_fallback)
    enc.MovRM(masm_x64.Width.W32, ScratchPrimary, masm_x64.Mem.Plus(ScratchAux, Trunc[i32](layout.StubTemplate)))
    enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, ScratchPrimary, DescriptorIndexMaskImm)
    enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, ScratchPrimary, ShiftCodeEntry)
    enc.AluRM(masm_x64.AluOp.Add, masm_x64.Width.W64, ScratchPrimary, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxCodeTable)))
    enc.MovRM(masm_x64.Width.W64, ScratchPrimary, masm_x64.Mem.Plus(ScratchPrimary, Trunc[i32](layout.CodeEntryAddr)))
    enc.TestRR(masm_x64.Width.W64, ScratchPrimary, ScratchPrimary)
    enc.Jcc(masm_x64.Cond.E, miss_fallback)
    enc.MovRR(masm_x64.Width.W64, StubRecordReg, ScratchAux)
    enc.JmpR(ScratchPrimary)
}

CopyRelocs(a: &Arena, src: []masm_x64.Reloc): OutOfMemory!List[masm_x64.Reloc] from a {
    var out := List[masm_x64.Reloc].New(a)
    for r in src {
        try out.Push(r)
    }
    return out
}

// Finalizes an `Enc.NewStub` encoder and extracts miss/chain relocation site offsets into arena `a`.
FinishStubTemplate(
    a: &Arena,
    enc: mut masm_x64.Enc,
    abi: IcAbi,
    kind: u8,
    case_id: u16,
    miss_reloc_idx: ?int,
    chain_reloc_idx: ?int,
    uses_spills: bool,
    op_hash: u64,
): IccError!CompiledTemplate from a {
    if enc.Failure() != masm_x64.Fault.None {
        fail IccError(kind: IccErrorKind.EncoderFault)
    }
    enc.Finish() else {
        fail IccError(kind: IccErrorKind.EncoderFault)
    }
    relocs := enc.Relocs()
    var miss_site: ?u32 = none
    if idx := miss_reloc_idx {
        if idx >= 0 && idx < relocs.Len() {
            miss_site = some(relocs[idx].at)
        }
    }
    var chain_site: ?u32 = none
    if idx := chain_reloc_idx {
        if idx >= 0 && idx < relocs.Len() {
            chain_site = some(relocs[idx].at)
        }
    }
    owned_bytes := CopyBytes(a, enc.Bytes()) else {
        fail IccError(kind: IccErrorKind.OutOfMemory)
    }
    owned_relocs := CopyRelocs(a, relocs) else {
        fail IccError(kind: IccErrorKind.OutOfMemory)
    }
    return CompiledTemplate(
        bytes_buf: owned_bytes,
        relocs_buf: owned_relocs,
        code_len: enc.CodeLen(),
        abi: abi,
        kind: kind,
        case_id: case_id,
        miss_site: miss_site,
        chain_site: chain_site,
        uses_spills: uses_spills,
        op_hash: op_hash,
    )
}

// Lowers a validated StubOp sequence into a complete leaf x86-64 template stub.
LowerTemplateOps(
    a: &Arena,
    kind: u8,
    case_id: u16,
    abi: IcAbi,
    ops: []StubOp,
    wire: []u8,
    targets: &IcTargets,
): IccError!CompiledTemplate from a {
    return try LowerTemplateOpsWithOptions(a, kind, case_id, abi, ops, wire, targets, IcCompileOptions.Default())
}

// Lowers a validated StubOp sequence with explicit `IcCompileOptions`.
LowerTemplateOpsWithOptions(
    a: &Arena,
    kind: u8,
    case_id: u16,
    abi: IcAbi,
    ops: []StubOp,
    wire: []u8,
    targets: &IcTargets,
    options: IcCompileOptions,
): IccError!CompiledTemplate from a {
    var st := NewStubLower(a, abi, options.spectre_index_mask)
    var has_accessor_tail := false
    for i in 0..ops.Len() {
        op := &ops[i]
        try st.EmitOp(op)
        if op.op == sem.StepOp.CallJs {
            has_accessor_tail = true
        }
    }
    var chain_reloc_idx: ?int = none
    if has_accessor_tail {
        chain_reloc_idx = some(st.enc.Relocs().Len())
        st.enc.JmpStub(targets.accessor_stub)
    } else if !st.has_terminated {
        st.enc.Ret()
    }
    st.enc.Bind(st.miss)
    if targets.chain_via_table {
        miss_fallback := st.enc.NewLabel()
        EmitTableChainStep(mut st.enc, targets, miss_fallback)
        st.enc.Bind(miss_fallback)
    }
    miss_reloc_idx := st.enc.Relocs().Len()
    st.enc.JmpStub(targets.miss_stub)
    op_hash := HashTemplateKey(abi, kind, wire)
    return try FinishStubTemplate(
        a,
        mut st.enc,
        abi,
        kind,
        case_id,
        some(miss_reloc_idx),
        chain_reloc_idx,
        st.uses_spills,
        op_hash,
    )
}

// Emits a single `jmp rel32` bailout template targeting `stub_id` (`IcGeneric` or `IcInterpret`).
EmitBailoutTemplate(
    a: &Arena,
    abi: IcAbi,
    kind: u8,
    case_id: u16,
    stub_id: u32,
    hash_tag: []u8,
): IccError!CompiledTemplate from a {
    var enc := masm_x64.Enc.NewStub(a)
    miss_idx := enc.Relocs().Len()
    enc.JmpStub(stub_id)
    h := HashTemplateKey(abi, kind, hash_tag)
    return try FinishStubTemplate(a, mut enc, abi, kind, case_id, some(miss_idx), none, false, h)
}

// Emits a megamorphic leaf template: guards object receiver and shape validity, then
// branches to patchable IcMiss jump (no global cache, non-calling leaf stub).
EmitMegamorphicTemplate(
    a: &Arena,
    kind: u8,
    abi: IcAbi,
    targets: &IcTargets,
): IccError!CompiledTemplate from a {
    var enc := masm_x64.Enc.NewStub(a)
    miss := enc.NewLabel()
    recv := InputReg(abi, 0)
    // Verify receiver is a non-zero Object cage ref (unless Global kind, which reads cx.realm intrinsics) before Miss bailout.
    if kind != ic.StubKindGlobal {
        enc.MovRR(masm_x64.Width.W64, ScratchAux, recv)
        enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, ScratchAux, ShiftHighHalf)
        enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchAux, Trunc[i32](word.HiObject))
        enc.Jcc(masm_x64.Cond.Ne, miss)
        enc.MovRR(masm_x64.Width.W32, ScratchPrimary, recv)
        enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
        enc.Jcc(masm_x64.Cond.E, miss)
        enc.MovRM(
            masm_x64.Width.W32,
            ScratchPrimary,
            masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchPrimary, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)),
        )
        enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
        enc.Jcc(masm_x64.Cond.E, miss)
    } else {
        enc.MovRM(masm_x64.Width.W64, ScratchPrimary, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxRealm)))
        enc.TestRR(masm_x64.Width.W64, ScratchPrimary, ScratchPrimary)
        enc.Jcc(masm_x64.Cond.E, miss)
    }
    enc.Bind(miss)
    miss_idx := enc.Relocs().Len()
    enc.JmpStub(targets.miss_stub)
    h := HashTemplateKey(abi, kind, b"\xFE")
    return try FinishStubTemplate(a, mut enc, abi, kind, ic.CaseMegamorphic, some(miss_idx), none, false, h)
}

/// Emits an inline `BrandSlot` native-class field getter matching the standard `icc` `word.Value` IC ABI:
/// guards `HiObject`, extracts non-zero 32-bit cage index, guards non-zero `shape_id`, loads `[r14+idx*8+off]` into `rax`.
/// Input: tagged receiver `word.Value` in `InputReg(abi, 0)`, expected `shape_id` in `[r10 + StubParams]`.
export CompileBrandSlotInlineGet(
    a: &Arena,
    abi: IcAbi,
    targets: &IcTargets,
    member_offset: i32,
): IccError!CompiledTemplate from a {
    if member_offset < MinOverflowSlotOffImm || (member_offset & 7) != 0 {
        fail IccError(kind: IccErrorKind.BadOffset)
    }
    var enc := masm_x64.Enc.NewStub(a)
    miss := enc.NewLabel()
    recv := InputReg(abi, 0)
    // 1. Guard tagged `word.Value` receiver is a non-zero Object cage reference.
    enc.MovRR(masm_x64.Width.W64, ScratchAux, recv)
    enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, ScratchAux, ShiftHighHalf)
    enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchAux, Trunc[i32](word.HiObject))
    enc.Jcc(masm_x64.Cond.Ne, miss)
    enc.MovRR(masm_x64.Width.W32, ScratchAux, recv)
    enc.TestRR(masm_x64.Width.W32, ScratchAux, ScratchAux)
    enc.Jcc(masm_x64.Cond.E, miss)
    // 2. Load expected non-zero native-class `shape_id` from StubParams[0] and compare with object's ShapeId.
    enc.MovRM(masm_x64.Width.W32, ScratchPrimary, masm_x64.Mem.Plus(StubRecordReg, StubParam0Disp))
    enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
    enc.Jcc(masm_x64.Cond.E, miss)
    enc.AluRM(
        masm_x64.AluOp.Cmp,
        masm_x64.Width.W32,
        ScratchPrimary,
        masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchAux, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)),
    )
    enc.Jcc(masm_x64.Cond.Ne, miss)
    // 3. Direct load of native-class member word into `rax` + return.
    enc.MovRM(
        masm_x64.Width.W64,
        masm_x64.Gpr.Rax,
        masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchAux, masm_x64.Scale.S8, member_offset),
    )
    enc.Ret()
    enc.Bind(miss)
    miss_idx := enc.Relocs().Len()
    enc.JmpStub(targets.miss_stub)
    mo := Trunc[u32](member_offset)
    tag_bytes: [6]u8 = [
        0xFD,
        0x01,
        Trunc[u8](mo & 0xFF),
        Trunc[u8]((mo >> 8) & 0xFF),
        Trunc[u8]((mo >> 16) & 0xFF),
        Trunc[u8]((mo >> 24) & 0xFF),
    ]
    h := HashTemplateKey(abi, ic.StubKindGet, tag_bytes[..])
    return try FinishStubTemplate(a, mut enc, abi, ic.StubKindGet, 1, some(miss_idx), none, false, h)
}

/// Emits an inline `BrandSlot` native-class non-ref field setter matching the standard `icc` `word.Value` IC ABI:
/// checks SATB marking barrier, guards non-ref value, guards tagged `HiObject` receiver and non-zero `shape_id`,
/// then writes `[r14+idx*8+off] = val` and returns `val` in `rax`.
/// Inputs: tagged receiver `word.Value` in `InputReg(abi, 0)`, value `word.Value` in `InputReg(abi, 1)`, expected `shape_id` in `[r10 + StubParams]`.
export CompileBrandSlotInlineSet(
    a: &Arena,
    abi: IcAbi,
    targets: &IcTargets,
    member_offset: i32,
): IccError!CompiledTemplate from a {
    if member_offset < MinOverflowSlotOffImm || (member_offset & 7) != 0 {
        fail IccError(kind: IccErrorKind.BadOffset)
    }
    var enc := masm_x64.Enc.NewStub(a)
    miss := enc.NewLabel()
    recv := InputReg(abi, 0)
    val := InputReg(abi, 1)
    // 1. SATB marking pre-store barrier: bail to miss if concurrent marking is active.
    enc.TestMI(
        masm_x64.Width.W8,
        masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxBarrierState)),
        Trunc[i32](barrier.BarrierStateMarkingMask),
    )
    enc.Jcc(masm_x64.Cond.Ne, miss)
    // 2. Guard non-ref value so no generational write barrier is needed on the inline store.
    enc.MovRR(masm_x64.Width.W64, ScratchPrimary, val)
    enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, ScratchPrimary, ShiftRefTag)
    enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W32, ScratchPrimary, RefBaseHi16Imm)
    enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchPrimary, RefSpanHi16MinusOneImm)
    enc.Jcc(masm_x64.Cond.Be, miss)
    // 3. Guard tagged `word.Value` receiver is a non-zero Object cage reference.
    enc.MovRR(masm_x64.Width.W64, ScratchAux, recv)
    enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, ScratchAux, ShiftHighHalf)
    enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, ScratchAux, Trunc[i32](word.HiObject))
    enc.Jcc(masm_x64.Cond.Ne, miss)
    enc.MovRR(masm_x64.Width.W32, ScratchAux, recv)
    enc.TestRR(masm_x64.Width.W32, ScratchAux, ScratchAux)
    enc.Jcc(masm_x64.Cond.E, miss)
    // 4. Guard non-zero expected `shape_id` matches `[r14 + idx*8 + ObjShapeId]`.
    enc.MovRM(masm_x64.Width.W32, ScratchPrimary, masm_x64.Mem.Plus(StubRecordReg, StubParam0Disp))
    enc.TestRR(masm_x64.Width.W32, ScratchPrimary, ScratchPrimary)
    enc.Jcc(masm_x64.Cond.E, miss)
    enc.AluRM(
        masm_x64.AluOp.Cmp,
        masm_x64.Width.W32,
        ScratchPrimary,
        masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchAux, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)),
    )
    enc.Jcc(masm_x64.Cond.Ne, miss)
    // 5. Store non-ref word and return `val` in `rax`.
    enc.MovMR(
        masm_x64.Width.W64,
        masm_x64.Mem.Indexed(masm_x64.Gpr.R14, ScratchAux, masm_x64.Scale.S8, member_offset),
        val,
    )
    enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, val)
    enc.Ret()
    enc.Bind(miss)
    miss_idx := enc.Relocs().Len()
    enc.JmpStub(targets.miss_stub)
    mo := Trunc[u32](member_offset)
    tag_bytes: [6]u8 = [
        0xFD,
        0x02,
        Trunc[u8](mo & 0xFF),
        Trunc[u8]((mo >> 8) & 0xFF),
        Trunc[u8]((mo >> 16) & 0xFF),
        Trunc[u8]((mo >> 24) & 0xFF),
    ]
    h := HashTemplateKey(abi, ic.StubKindSet, tag_bytes[..])
    return try FinishStubTemplate(a, mut enc, abi, ic.StubKindSet, 1, some(miss_idx), none, false, h)
}
