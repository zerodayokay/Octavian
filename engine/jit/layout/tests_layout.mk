import oct_exec.ic
import oct_front.lumen
import oct_heap.cx
import oct_heap.stack
import oct_heap.trusted
import oct_object.realm
import std.mem

// The freeze (L4-11, E10): every const is pinned at its value, so a re-layout fails here until the decisions.md line
// and this test change together (11-contracts.md CT1), and every `mem.OffsetOf` const is checked against the field
// it names. The values a type does not give are checked by relations here and at run time in oct_jit.rt's tests.

// True iff `disp` fits a signed 8-bit displacement, the short ModRM form (12-jit.md 3.3).
FitsDisp8(disp: int): bool {
    return disp >= -128 && disp <= 127
}

// Bytes of the Win64 shadow space above a call's return address (CT2.6).
const ShadowSpaceBytes: int = 32

// 12-jit.md 8.1's tier-budget entry, the words in their order and widths: the budget, Ray's `quick_fails` in the
// spare bytes after it, then the agent-local overlay word. tables.mk's stub consts must equal its offsets until
// C4-ray-polls-hints declares the type in oct_heap.trusted (ruling Q6), whose type must then match or be changed by a
// decision.
struct BudgetEntryOf81 {
    budget: i32
    quick_fails: u16
    overlay: u64
}

test "layout J4 every Cx offset matches oct_heap.cx.Cx via mem.OffsetOf" {
    Assert(Layer() == 1 + lumen.Layer() + cx.Layer())
    Assert(CxSize == 232)
    Assert(CxSize == SizeOf[cx.Cx]())

    Assert(CxCageBase == 0 && CxCageBase == mem.OffsetOf[cx.Cx]("cage_base"))
    Assert(CxRealm == 8 && CxRealm == mem.OffsetOf[cx.Cx]("realm"))
    Assert(CxVmSp == 16 && CxVmSp == mem.OffsetOf[cx.Cx]("vm_sp"))
    Assert(CxVmLimit == 24 && CxVmLimit == mem.OffsetOf[cx.Cx]("vm_limit"))
    Assert(CxJsDepth == 32 && CxJsDepth == mem.OffsetOf[cx.Cx]("js_depth"))
    Assert(CxJsDepthLimit == 36 && CxJsDepthLimit == mem.OffsetOf[cx.Cx]("js_depth_limit"))
    Assert(CxVmBase == 40 && CxVmBase == mem.OffsetOf[cx.Cx]("vm_base"))
    Assert(CxExitFp == 48 && CxExitFp == mem.OffsetOf[cx.Cx]("exit_fp"))
    Assert(CxExitPc == 56 && CxExitPc == mem.OffsetOf[cx.Cx]("exit_pc"))
    Assert(CxTierBudget == 64 && CxTierBudget == mem.OffsetOf[cx.Cx]("tier_budget"))
    Assert(CxSatbCursor == 72 && CxSatbCursor == mem.OffsetOf[cx.Cx]("satb_cursor"))
    Assert(CxAllocTop == 80 && CxAllocTop == mem.OffsetOf[cx.Cx]("alloc_top"))
    Assert(CxAllocLimit == 88 && CxAllocLimit == mem.OffsetOf[cx.Cx]("alloc_limit"))
    Assert(CxBarrierState == 96 && CxBarrierState == mem.OffsetOf[cx.Cx]("barrier_state"))
    Assert(CxLumenPc == 100 && CxLumenPc == mem.OffsetOf[cx.Cx]("lumen_pc"))
    Assert(CxCodeTable == 104 && CxCodeTable == mem.OffsetOf[cx.Cx]("code_table"))
    Assert(CxShapeTable == 112 && CxShapeTable == mem.OffsetOf[cx.Cx]("shape_table"))
    Assert(CxLumenFp == 120 && CxLumenFp == mem.OffsetOf[cx.Cx]("lumen_fp"))
    Assert(CxSatbLimit == 128 && CxSatbLimit == mem.OffsetOf[cx.Cx]("satb_limit"))
    Assert(CxStackLimit == 136 && CxStackLimit == mem.OffsetOf[cx.Cx]("stack_limit"))
    Assert(CxEntryTop == 144 && CxEntryTop == mem.OffsetOf[cx.Cx]("entry_top"))
    Assert(CxPending == 152 && CxPending == mem.OffsetOf[cx.Cx]("pending"))
    Assert(CxCollectDue == 160 && CxCollectDue == mem.OffsetOf[cx.Cx]("collect_due"))
    Assert(CxMegaPropTable == 168 && CxMegaPropTable == mem.OffsetOf[cx.Cx]("mega_prop_table"))
    Assert(CxAgentId == 176 && CxAgentId == mem.OffsetOf[cx.Cx]("agent_id"))
    Assert(CxFlags == 180 && CxFlags == mem.OffsetOf[cx.Cx]("flags"))
    Assert(CxStress == 184 && CxStress == mem.OffsetOf[cx.Cx]("stress"))
    Assert(CxObjectState == 188 && CxObjectState == mem.OffsetOf[cx.Cx]("object_state"))
    Assert(CxHooks == 192 && CxHooks == mem.OffsetOf[cx.Cx]("hooks"))
    Assert(CxCode == 200 && CxCode == mem.OffsetOf[cx.Cx]("code"))
    Assert(CxRayProps == 208 && CxRayProps == mem.OffsetOf[cx.Cx]("ray_props"))
    Assert(CxRayPropMask == 216 && CxRayPropMask == mem.OffsetOf[cx.Cx]("ray_prop_mask"))
    Assert(CxPrototypeAtom == 220 && CxPrototypeAtom == mem.OffsetOf[cx.Cx]("prototype_atom"))
    Assert(CxAsciiUnits == 224 && CxAsciiUnits == mem.OffsetOf[cx.Cx]("ascii_units"))
}

test "layout the poke record's words sit at -16 and -8 from r15, from the agent block's layout" {
    Assert(CxNativeLimit == -16 && CxInterrupt == -8)
    // The record ends where the Cx begins, and holds both words inside it.
    Assert(trusted.PokeFromCx == -Cast[int](trusted.BlockCxOffset))
    Assert(CxNativeLimit == trusted.PokeFromCx + mem.OffsetOf[trusted.Poke]("native_limit"))
    Assert(CxInterrupt == trusted.PokeFromCx + mem.OffsetOf[trusted.Poke]("interrupt"))
    Assert(CxNativeLimit >= trusted.PokeFromCx && CxInterrupt + 4 <= 0)
}

test "layout every Cx word a hot path reads takes the disp8 form from r15, and only cold ones do not (L4-11 Q1)" {
    // The hot words (12-jit.md 3.8, 3.9, 4.3, 4.5, 4.6, 8.1, CT6.2): a field moved past 127 fails here.
    hot: [18]int = [
        CxNativeLimit, CxInterrupt, CxRealm, CxVmSp, CxVmLimit, CxJsDepth, CxJsDepthLimit, CxVmBase, CxExitFp, CxExitPc,
        CxTierBudget, CxSatbCursor, CxAllocTop, CxAllocLimit, CxBarrierState, CxCodeTable, CxShapeTable, CxLumenFp,
    ]
    for d in hot {
        Assert(FitsDisp8(d))
    }
    // Exactly these take disp32: slow paths, the entry stub, throw and catch, exit stubs, mega cache, and Mk-only readers.
    cold: [16]int = [CxSatbLimit, CxStackLimit, CxEntryTop, CxPending, CxCollectDue, CxMegaPropTable, CxAgentId, CxFlags,
        CxStress, CxObjectState, CxHooks, CxCode, CxRayProps, CxRayPropMask, CxPrototypeAtom, CxAsciiUnits]
    for d in cold {
        Assert(!FitsDisp8(d))
    }
    // cage_base and lumen_pc complete the 34 fields: r14 holds cage_base, and only Ray (Mk code) writes lumen_pc.
    Assert(FitsDisp8(CxCageBase) && FitsDisp8(CxLumenPc))
}

test "layout Lumen frame cells match oct_heap.stack's cell numbers" {
    Assert(LumenCellBytes == 8)
    Assert(LumenCallerVmSp == 0 && LumenCodeRecord == 8 && LumenReturnState == 16 && LumenArgc == 24)
    Assert(LumenCallerRealm == 32 && LumenCallee == 40 && LumenNewTarget == 48 && LumenThis == 56)
    Assert(LumenArgs == 64 && LumenHeaderBytes == 64)
    Assert(LumenArgs == Cast[int](stack.CellArgsBase) * LumenCellBytes)
    Assert(Cast[u64](1) << Cast[u64](LumenArgsOnlyBit) == stack.FrameTagArgsOnly)
    Assert(Cast[u64](1) << Cast[u64](LumenNativeMarkerBit) == stack.FrameTagNativeMarker)
    // Cell 15 is the last that a disp8 from rbx reaches.
    Assert(FitsDisp8(LumenArgs + 7 * LumenCellBytes) && !FitsDisp8(LumenArgs + 8 * LumenCellBytes))
}

test "layout ValueHighHalf addresses the tag half of a value word in memory" {
    Assert(ValueHighHalf == 4 && ValueHighHalf * 2 == LumenCellBytes)
    // The high half of an Int32 word, read at ValueHighHalf from the word's first byte, is its tag (, V4).
    w: u64 = (u64(0xFFF9_0000) << 32) | 0x1234_5678
    var bytes: [8]u8 = [0; 8]
    for i in 0..8 {
        bytes[i] = Trunc[u8](w >> Cast[u64](i * 8))
    }
    var hi: u32 = 0
    for i in 0..4 {
        hi |= u32(bytes[ValueHighHalf + i]) << Cast[u32](i * 8)
    }
    Assert(hi == 0xFFF9_0000)
}

test "layout native frame words, Glint's and Helios's slots are CT1's contiguous 8-byte words" {
    Assert(FrameWordBytes == 8)
    Assert(FrameReturnAddr == 8 && FrameCallerRbp == 0 && FrameDescriptor == -8)
    Assert(FrameReturnAddr == FrameCallerRbp + FrameWordBytes && FrameDescriptor == FrameCallerRbp - FrameWordBytes)
    // Glint (12-jit.md 4.2): the six fixed slots, then scratch, each one word below the last.
    glint: [7]int = [GlintLumenOffset, GlintIcTable, GlintStubR4, GlintStubR5, GlintStubR6, GlintStubR7, GlintScratch]
    var at := FrameDescriptor
    for i in 0..7 {
        at -= FrameWordBytes
        Assert(glint[i] == at)
    }
    Assert(GlintLumenOffset == -16 && GlintIcTable == -24 && GlintStubR7 == -56 && GlintScratch == -64)
    // Helios (12-jit.md 5.6, 5.13): the Lumen offset, the closure, then the seven fast-entry spills.
    helios: [8]int = [HeliosLumenOffset, HeliosClosure, HeliosFastThis, HeliosFastArg0, HeliosFastArg1, HeliosFastArg2,
        HeliosFastArg3, HeliosFastArg4]
    at = FrameDescriptor
    for i in 0..8 {
        at -= FrameWordBytes
        Assert(helios[i] == at)
    }
    Assert(HeliosLumenOffset == -16 && HeliosClosure == -24 && HeliosFastThis == -32 && HeliosFastArg4 == -72)
    Assert(HeliosNotOwnLumenBit == 63)
    // limit_slow runs with rsp at rbp - 8 (rbp 16-aligned): after `sub rsp, 104`, rsp is 16-aligned and its 32-byte
    // Win64 shadow space lies below the lowest spill slot; the next smaller aligned reserve would overlap that slot,
    // so 104 is the least that works (12-jit.md 5.6, CT2.6).
    Assert(HeliosFastSpillReserve == 104)
    Assert((-FrameDescriptor + HeliosFastSpillReserve) % 16 == 0)
    Assert(FrameDescriptor - HeliosFastSpillReserve + ShadowSpaceBytes <= HeliosFastArg4)
    Assert(FrameDescriptor - (HeliosFastSpillReserve - 16) + ShadowSpaceBytes > HeliosFastArg4)
    Assert(FitsDisp8(GlintScratch) && FitsDisp8(HeliosFastArg4))
}

// The kinds of 12-jit.md 3.9, every one a frame.
const FrameKinds: [6]u32 = [FrameKindGlint, FrameKindHelios, FrameKindExitStub, FrameKindStub, FrameKindRegex, FrameKindWasm]

// The frame kind descriptor word `desc` names, or none: a walker's decode.
DescriptorKindOf(desc: u32): ?u32 {
    kind := (desc >> Cast[u32](DescriptorKindShift)) & DescriptorKindMask
    for k in FrameKinds {
        if k == kind {
            return some(k)
        }
    }
    return none
}

test "layout frame descriptor: index bits 27..0, kind bits 30..28, bit 31 zero, and kind 0 is no frame (Q4)" {
    Assert(DescriptorIndexMask == 0x0FFF_FFFF && DescriptorKindShift == 28 && DescriptorKindMask == 7)
    // The kind field starts right above the index, and the two leave exactly bit 31 free: `push imm32` sign-extends.
    Assert(DescriptorIndexMask == trusted.CodeIndexMask)
    Assert(DescriptorIndexMask + 1 == Cast[u32](1) << Cast[u32](DescriptorKindShift))
    kind_bits := DescriptorKindMask << Cast[u32](DescriptorKindShift)
    Assert((kind_bits & DescriptorIndexMask) == 0 && (kind_bits | DescriptorIndexMask) == ~(Cast[u32](1) << 31))
    // The numbers, frozen (delta D5): 0 is no frame, 7 is spare.
    Assert(FrameKindInvalid == 0 && FrameKindGlint == 1 && FrameKindHelios == 2 && FrameKindExitStub == 3)
    Assert(FrameKindStub == 4 && FrameKindRegex == 5 && FrameKindWasm == 6)
    // A zeroed descriptor slot names no frame, whatever its index bits, and neither does the spare kind.
    Assert(DescriptorKindOf(0).IsNone() && DescriptorKindOf(DescriptorIndexMask).IsNone())
    Assert(DescriptorKindOf(kind_bits).IsNone())
    // Each kind decodes to itself at the lowest and highest index, and to no other.
    for k in FrameKinds {
        for index in [Cast[u32](0), DescriptorIndexMask] {
            desc := (k << Cast[u32](DescriptorKindShift)) | index
            Assert((DescriptorKindOf(desc) else { FrameKindInvalid }) == k && (desc >> 31) == 0)
        }
    }
}

test "layout entry record: oct_heap.stack's prefix, then CT2.5's saves in order" {
    Assert(EntryCallerVmSp == 0 && EntryPrevEntryTop == 8 && EntryPrevExitFp == 16)
    Assert(EntryPrevExitPc == 24 && EntryCallerRealm == 32 && EntryStartRbp == 40)
    Assert(EntryEnv == 48 && EntryEnv == mem.OffsetOf[stack.EntryRecord]("env"))
    Assert(mem.OffsetOf[EntryRecordWin64]("prefix") == 0 && mem.OffsetOf[EntryRecordSysV]("prefix") == 0)
    prefix := Cast[int](stack.EntryRecordPrefixBytes)
    Assert(prefix == SizeOf[stack.EntryRecord]())
    win: [8]int = [EntryWin64Rbx, EntryWin64Rbp, EntryWin64Rdi, EntryWin64Rsi, EntryWin64R12, EntryWin64R13,
        EntryWin64R14, EntryWin64R15]
    for i in 0..8 {
        Assert(win[i] == prefix + 8 * i)
    }
    Assert(EntryWin64Xmm6 == EntryWin64R15 + 16 && EntryWin64Xmm6 == 128 && EntryWin64Xmm6 % 16 == 0)
    Assert(EntryXmmBytes == 16 && EntryWin64Bytes == EntryWin64Xmm6 + 10 * EntryXmmBytes && EntryWin64Bytes == 288)
    sysv: [6]int = [EntrySysVRbx, EntrySysVRbp, EntrySysVR12, EntrySysVR13, EntrySysVR14, EntrySysVR15]
    for i in 0..6 {
        Assert(sysv[i] == prefix + 8 * i)
    }
    Assert(EntrySysVBytes == 112 && EntryWin64Bytes % 16 == 0 && EntrySysVBytes % 16 == 0)
}

test "layout cage cell offsets are the owners' values" {
    Assert(CellHeaderBytes == 8 && ObjectHeaderBytes == 16)
    Assert(ObjShapeId == 0 && ObjAux8 == 4 && ObjGc == 5 && ObjAux16 == 6 && ObjElements == 8 && ObjOverflow == 12)
    Assert(OverflowCap == 12 && OverflowHeaderBytes == 16)
    Assert(ElemsLength == 8 && ElemsCapacity == 12 && ElemsStart == 16 && ElemsHeaderBytes == 24)
    Assert(ArrayLength == 16)
    Assert(StrUnits == 8 && StrHash == 12 && StrByteLen == 16 && StrRef == 20 && StrData == 24)
    Assert(ClosureFunctionIndex == 16 && ClosureCaptureCount == 24 && ClosureHomeObject == 32)
    Assert(ClosureFirstCapture == 40 && CaptureCellValue == 8)
}

test "layout code-table, tier-budget, image, IC entry and stub record offsets" {
    Assert(CodeEntryBytes == 16 && 1 << CodeEntryShift == CodeEntryBytes)
    Assert(CodeEntryKindWord == 0 && CodeEntryAddr == 8 && CodeEntryArity == 4 && CodeEntryRegs == 6)
    Assert(CodeEntrySelector == 0 && CodeEntryPayload == 8 && CodeEntryAdapterReady == 0x8000_0000)
    Assert(CodeEntryKindWord == mem.OffsetOf[trusted.CodeTableEntry]("kind_word"))
    Assert(CodeEntryAddr == mem.OffsetOf[trusted.CodeTableEntry]("addr"))

    Assert(BudgetEntryBytes == 16 && 1 << BudgetEntryShift == BudgetEntryBytes)
    Assert(BudgetValue == 0 && BudgetQuickFails == 4 && BudgetOverlay == 8)
    Assert(BudgetValue == mem.OffsetOf[BudgetEntryOf81]("budget"))
    Assert(BudgetQuickFails == mem.OffsetOf[BudgetEntryOf81]("quick_fails"))
    Assert(BudgetOverlay == mem.OffsetOf[BudgetEntryOf81]("overlay") && BudgetEntryBytes == SizeOf[BudgetEntryOf81]())

    Assert(ImageKind == 0 && ImageFlags == 2 && ImageParams == 4 && ImageLocals == 6 && ImageRegs == 8)
    Assert(ImageLength == 10 && ImageNameAtom == 12 && ImageSourceStart == 16 && ImageSourceLen == 20)
    Assert(ImageDir == 24 && ImageSourceLen + 4 == ImageDir && ImageCode == 112)

    Assert(IcEntryBytes == 4 && 1 << IcEntryShift == IcEntryBytes && IcEntryHead == 0)
    Assert(StubRecordBytes == 64 && 1 << StubRecordShift == StubRecordBytes)
    Assert(StubNext == 0 && StubNext == mem.OffsetOf[ic.StubRecord]("next"))
    Assert(StubTemplate == 4 && StubTemplate == mem.OffsetOf[ic.StubRecord]("template"))
    Assert(StubOps == 8 && StubOps == mem.OffsetOf[ic.StubRecord]("ops"))
    Assert(StubCaseId == 12 && StubCaseId == mem.OffsetOf[ic.StubRecord]("case_id"))
    Assert(StubKind == 14 && StubKind == mem.OffsetOf[ic.StubRecord]("kind"))
    Assert(StubOpCount == 15 && StubOpCount == mem.OffsetOf[ic.StubRecord]("op_count"))
    Assert(StubParamCount == 16 && StubParamCount == mem.OffsetOf[ic.StubRecord]("param_count"))
    Assert(StubChainLen == 17 && StubChainLen == mem.OffsetOf[ic.StubRecord]("chain_len"))
    Assert(StubParams == 24 && StubParams == mem.OffsetOf[ic.StubRecord]("params") && StubParamBytes == 8)
    Assert(StubParams + ic.MaxStubParams * StubParamBytes == StubRecordBytes)

    Assert(MegaEntryBytes == 32 && MegaEntryBytes == SizeOf[ic.MegaPropEntry]() && AlignOf[ic.MegaPropEntry]() == 8)
    Assert(MegaSetBytes == 64 && (1 << Cast[int](MegaSetShift)) == MegaSetBytes && MegaSetMask == 2047)
    Assert(MegaOffShapeId == 0 && MegaOffShapeId == mem.OffsetOf[ic.MegaPropEntry]("shape_id"))
    Assert(MegaOffKeyAtom == 4 && MegaOffKeyAtom == mem.OffsetOf[ic.MegaPropEntry]("key_atom"))
    Assert(MegaOffRealmId == 8 && MegaOffRealmId == mem.OffsetOf[ic.MegaPropEntry]("realm_id"))
    Assert(MegaOffKind == 12 && MegaOffKind == mem.OffsetOf[ic.MegaPropEntry]("kind"))
    Assert(MegaOffByteOff == 20 && MegaOffByteOff == mem.OffsetOf[ic.MegaPropEntry]("byte_off"))
    Assert(MegaOffOverflowIdx == 24 && MegaOffOverflowIdx == mem.OffsetOf[ic.MegaPropEntry]("overflow_idx"))
}

test "layout realm record offsets are pinned, the header is disp8 and the intrinsics fit the record (L-410 Q2, RL1)" {
    Assert(RealmDepsBase == 0 && RealmIndex == 8 && RealmPrimary == 16 && RealmSubspaceBase == 24)
    Assert(RealmSubspaceMask == 32 && RealmCellsBase == 40 && RealmCellsMask == 48)
    Assert(RealmGlobalDict == 56 && RealmScriptScope == 64 && RealmProtoVersion == 72 && RealmIntrinsics == 128 && RealmIntrinsicBytes == 8)
    // 3.9's dependency test is two disp8 loads: `[r15 + CxRealm]`, then `[rax + RealmDepsBase]`.
    header: [10]int = [RealmDepsBase, RealmIndex, RealmPrimary, RealmSubspaceBase, RealmSubspaceMask, RealmCellsBase,
        RealmCellsMask, RealmGlobalDict, RealmScriptScope, RealmProtoVersion]
    for d in header {
        Assert(FitsDisp8(d))
    }
    Assert(FitsDisp8(CxRealm))
    // Intrinsic n's word is inside the record's committed page for every u8 number.
    Assert(RealmIntrinsics + 256 * RealmIntrinsicBytes <= Cast[int](realm.RecordWords) * 8)
    Assert(Cast[int](realm.IntrinsicCount) <= 256)
}

FailOrOk(code: int): CompileError!int {
    if code == 1 {
        fail CompileError.Internal()
    }
    if code == 2 {
        fail CompileError.CodeSpace()
    }
    if code == 3 {
        fail CompileError.Reach()
    }
    if code == 4 {
        fail CompileError.Verify()
    }
    return code
}

PropagateCompile(code: int): CompileError!int {
    v := try FailOrOk(code)
    return v + 10
}

// The kind a failed PropagateCompile(code) carries, or none when it succeeded.
KindOf(code: int): ?CompileErrorKind {
    return match PropagateCompile(code) {
        ok(_) { none }
        err(e) { some(e.kind) }
    }
}

test "layout CompileError carries its kind through try" {
    v := PropagateCompile(0) else { -1 }
    Assert(v == 10)
    Assert(KindOf(0).IsNone())
    Assert((KindOf(1) else { CompileErrorKind.Verify }) == CompileErrorKind.Internal)
    Assert((KindOf(2) else { CompileErrorKind.Internal }) == CompileErrorKind.CodeSpace)
    Assert((KindOf(3) else { CompileErrorKind.Internal }) == CompileErrorKind.Reach)
    Assert((KindOf(4) else { CompileErrorKind.Internal }) == CompileErrorKind.Verify)
}
