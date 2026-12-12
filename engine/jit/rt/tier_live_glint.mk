// Why: Live Tier 1 execution needs on-demand Glint compilation, compiled native IC stubs, GlobalCell caching, and hotness-driven tier-up dispatch.
// What: LiveTierUpGlint, InstallCoreIcStubs, AttachGlobalIcAt, and LiveTierOnHot.
// How: Compiles verified functions via CompileGlintFull with Win64 OSR/cold unwind rows, installs native x86-64 IC templates, and upgrades hot functions or loop backedges to Glint or Helios.

import glint
import helios
import helios_ir
import icc
import layout
import masm
import masm_x64
import builtin_object = oct_exec.builtins.object
import builtin_string = oct_exec.builtins.string
import builtin_table = oct_exec.builtins.table
import oct_exec.ic
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.trusted
import oct_object.protector
import oct_object.realm
import oct_object.shape
import oct_platform.vm
import std.atomic
import std.raw

// Live Tier 1 Glint compilation, OSR entry publication, compiled `icc` native IC stubs (including 3-instruction
// `BrandSlot` native-class accessors), and `LiveTierOnHot` lock-free tier-up dispatch.

const LiveGlintThresholdDefault: u32 = 200
// A direct Helios compile should have the same evidence of hotness
// as a normal promotion after two Glint budget refills.
const DirectHeliosTicks: u32 = 2 * 1000
const LiveNoLoopPc: u32 = 0xFFFF_FFFF
const LiveMaxCompileFailures: u8 = 6
const LiveHotDisabledBit: u32 = 0x8000_0000
const LiveBrandMemberOffset: i32 = 16

/// Compiles verified JS function `fn_index` through Tier 1 Glint (`CompileGlintFull`) and installs it live
/// with Win64 unwind, OSR entry, `GlintIcTable`, and core compiled `icc` IC stubs.
export LiveTierUpGlint(env: mut runtime.Env, fn_index: u32): layout.CompileError!u32 {
    tier := env.tier else { fail layout.CompileError.Internal() }
    out := WithLiveTierRuntimeEnv[u32](tier.ctx, env, &fn_index,
        fn(e: mut runtime.Env, st: mut LiveTierState, fi: &u32): LiveHookOut {
            idx := st.TierUpAndInstallGlint(e, *fi) else err {
                return LiveHookOut.Err(v: err)
            }
            return LiveHookOut.U32(v: idx)
    }) else { fail layout.CompileError.Internal() }
    return match out {
        .U32(v) { v }
        .Err(v: e) { fail e }
        _ { fail layout.CompileError.Internal() }
    }
}

const ObjectHasOwnOrdinal: u32 = builtin_table.NativeOrdinalOfMethod(realm.IntrinsicId.Object, "hasOwn").Must() fuel 2_000_000
const HasOwnPropertyOrdinal: u32 = builtin_table.NativeOrdinalOfMethod(realm.IntrinsicId.ObjectProto, "hasOwnProperty").Must() fuel 2_000_000

// Resolve the real code-table index, including the native table's base.
// A custom table without this intrinsic keeps the normal call path.
LiveNativeIndex(env: &runtime.Env, ordinal: ?u32, intrinsic: runtime.NativeFn): u32 {
    ord := ordinal else { return 0 }
    index := env.natives.Index(ord)
    body := env.natives.Lookup(index) else { return 0 }
    if EntBodyAddr(&body) != EntBodyAddr(&intrinsic) { return 0 }
    entry := env.code.GetFunction(index) else { return 0 }
    return if entry.Kind() == trusted.CodeKindNative { index } else { 0 }
}

LiveTierState.OwnCalls(&self, a: &Arena, fn_index: u32, has_own: u32, has_own_property: u32): List[glint.OwnCall] from a {
    var sites := List[glint.OwnCall].New(a)
    for hot in &self.hot_fns {
        if hot.fn_index != fn_index { continue }
        for s in &hot.calls {
            if s.megamorphic || s.ntargets != 1 { continue }
            target := s.targets[0]
            if target != 0 && (target == has_own || target == has_own_property) {
                sites.Push(glint.OwnCall(slot: s.slot, index: target, method: target == has_own_property)) else { break }
            }
        }
        break
    }
    return sites
}

LiveTierState.TierUpAndInstallGlint(mut self, env: mut runtime.Env, fn_index: u32): layout.CompileError!u32 {
    if !IsJsJitSupported() || self.closed || env.code.IsPrepared() {
        fail helios_ir.UnsupportedError()
    }
    if self.tier_mode == TierMode.RayOnly || env.s.agent_cx.tier_budget == 0 || self.IsDebugDisabled(fn_index) {
        fail helios_ir.UnsupportedError()
    }
    fn_entry := env.code.GetFunction(fn_index) else {
        fail layout.CompileError.Verify()
    }
    if fn_entry.Kind() == trusted.CodeKindFnGlint {
        return fn_entry.CodeIndex()
    }
    if fn_entry.Kind() != trusted.CodeKindRay {
        fail helios_ir.UnsupportedError()
    }
    var sc := self.a.Sub() else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    defer sc.Free()

    var fn_name_buf: [64]u8 = [0; 64]
    var fn_name_len: u8 = 0
    rec := if img := env.code.States().Verified(fn_index) {
        fn_name_len = EtwResolveImageFnNameBuf(&env.s.Cells(), img.Bytes(), fn_index, mut fn_name_buf)
        lumen.ReadImage(&sc, img.Bytes()) else {
            fail layout.CompileError.Verify()
        }
    } else {
        fail layout.CompileError.Verify()
    }
    is_sync := match rec.kind {
        .Normal | .Arrow | .Method | .Getter | .Setter | .BaseCtor | .DerivedCtor | .FieldInit | .StaticBlock | .Script | .Eval { true }
        _ { false }
    }
    if !is_sync || rec.suspends.Len() != 0 {
        fail helios_ir.UnsupportedError()
    }

    try self.EnsureReady(mut *env.code)
    if !self.ic_stubs_installed {
        self.InstallCoreIcStubs(mut *env.code)
    }
    // Expose CodeTable and ShapeTable bases to generated Glint/IC code (`cx.code_table`, `cx.shape_table`).
    env.s.agent_cx.code_table = Trunc[uint](env.code.TableBase())
    env.s.agent_cx.shape_table = Trunc[uint](env.ss.Table().TableBase())

    resv := env.code.ReserveCodeObject(trusted.CodeKindGlintFn) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = env.code.CancelCodeObjectReservation(resv) }

    input := glint.GlintCompileInput(
        function_index: fn_index,
        code_object_index: resv.Index(),
        ic_table: 0,
        features: self.cfg.features,
        scratch_slots: 2,
    )
    opts := glint.GlintCompileOptions(spectre_index_mask: self.cfg.spectre_index_mask, abi: HostJsAbi(), full_entry: true)
    has_own := LiveNativeIndex(&*env, some(ObjectHasOwnOrdinal), builtin_object.HasOwnNative)
    has_own_property := LiveNativeIndex(&*env, some(HasOwnPropertyOrdinal), builtin_object.HasOwnPropertyNative)
    own_calls := self.OwnCalls(&sc, fn_index, has_own, has_own_property)
    live := glint.GlintLiveConstants(
        cells: env.s.Cells(),
        length_atom: env.names.length,
        char_code_at: LiveNativeIndex(&*env, helios.StringCharCodeAtOrdinal(), builtin_string.StringProtoCharCodeAt),
        own_calls: own_calls.Items(),
    )
    compiled := try glint.CompileGlintFull(&sc, &rec, &input, opts, some(live))
    cold := compiled.win64_cold else {
        fail layout.CompileError.Verify()
    }
    if compiled.native_end <= 0 || compiled.native_end > compiled.bytes.Len() ||
        cold.limit_start <= 0 || cold.limit_start >= compiled.native_end {
        fail layout.CompileError.Verify()
    }

    has_osr := compiled.osr_entry_offset.IsSome() && compiled.osr_unwind.IsSome()
    prefix := if has_osr { 2 * FirstUnwindPrefixBytes } else { FirstUnwindPrefixBytes }
    rows_count := if has_osr { 3 } else { 2 }
    rows_bytes := rows_count * UnwRuntimeFunctionBytes
    page := Cast[int](vm.PageBytes)
    total := prefix + compiled.bytes.Len() + rows_bytes
    pages := (total + page - 1) / page
    win_len := pages * page
    if win_len > vm.CodeChunkBytes {
        if hi := self.FindOrAddHot(fn_index) { self.hot_fns[hi].glint_oversize = true }
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    if self.Space().IsNone() {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }

    var staging := sc.Slice[u8](win_len) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    var targets := sc.Slice[u64](compiled.relocs.Len()) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    // Pre-reserve container slots before allocating pages or publishing code entries.
    self.owned_codes.Push(0) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    _ = self.owned_codes.Pop()
    empty_smap := self.a.Slice[u32](0) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    empty_ic := NewAtomicU64Slice(self.a, 0)
    self.glint_fns.Push(LiveGlintFn(
        fn_index: 0, code_index: 0,
        range: vm.CodeRange(start: 0, end: 0, code_index: 0, cluster_id: 0),
        osr_entry: 0, ic_table: empty_ic, smap_words: empty_smap[..], stack_bytes: 0, retired: false, freed: false,
    )) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    _ = self.glint_fns.Pop()

    // The IC array lives for the agent lifetime. Only allocate it once
    // the body, unwind rows and all temporary storage have passed checks.
    ic_slots := if rec.slots.Len() > 0 { rec.slots.Len() } else { 1 }
    ic_words := NewAtomicU64Slice(self.a, ic_slots * 2)
    if ic_words.Len() < ic_slots * 2 {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    ic_table_addr := u64(raw.Addr(raw.Of(&ic_words[0])))

    (chunk, page_off) := try self.AllocPages(mut *env.code, pages)
    region := chunk.RegionChunk().Base()
    region_ray := self.RegionRayStart(region)
    region_native := self.RegionNativeStart(region)
    if region_ray == 0 || region_native == 0 {
        fail layout.CompileError(kind: layout.CompileErrorKind.CodeSpace)
    }
    region_len := Trunc[u32](vm.CodeRegionBytes)
    glint_start := chunk.Base() +% Trunc[u64](page_off + prefix)
    stubs := region +% Trunc[u64](InstallShimTableOffset)
    code_index := resv.Index()

    staging.Fill(InstPad)
    (mut staging[prefix..prefix + compiled.bytes.Len()]).CopyFrom(compiled.bytes)
    for i, r in compiled.relocs {
        targets[i] = match r.kind {
            .Imm32CodeObject { u64(code_index) }
            .Imm32Function {
                // A site names the enclosing function or a verified builtin.
                if r.arg != fn_index && (r.arg == 0 || (r.arg != live.char_code_at && r.arg != has_own && r.arg != has_own_property)) {
                    fail layout.CompileError.Verify()
                }
                u64(r.arg)
            }
            // Glint accepts only pinned public atoms from this cluster.
            .Imm32Atom { u64(r.arg) }
            .Abs64Record { ic_table_addr }
            .ShimSlot { stubs +% 8 * u64(r.arg) }
            .SharedStub {
                if r.arg == masm.SharedStubId.EnterRay.Id() {
                    region_ray
                } else if r.arg == masm.SharedStubId.EnterNative.Id() {
                    region_native
                } else {
                    fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
                }
            }
            _ { fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported) }
        }
    }
    reach := masm_x64.Reach(chunk: region, chunk_len: Trunc[u64](vm.CodeRegionBytes), far: false)
    try masm_x64.Relocate(mut staging[prefix..prefix + compiled.bytes.Len()], glint_start, compiled.relocs, targets[..], &reach)

    n := UnwRuntimeFunctionBytes
    rows_at := win_len - rows_bytes
    start_rva := Trunc[u32](glint_start -% region)
    var osr_entry_addr: u64 = 0
    var unwind_at := rows_at
    var unwind_len := rows_bytes
    if has_osr {
        osr_off := compiled.osr_entry_offset else { fail layout.CompileError.Verify() }
        osr_uw := compiled.osr_unwind else { fail layout.CompileError.Verify() }
        if osr_off <= cold.limit_start || osr_off >= compiled.native_end {
            fail layout.CompileError.Verify()
        }
        if Target.os == Os.Windows {
            (frame: uw_frame, row: uw_cold) := FirstUnwindChainedFrame(region_len, start_rva,
                osr_off, compiled.win64_prologue, cold) else {
                fail layout.CompileError.Verify()
            }
            osr_info := BuildFrameUnwind(osr_uw) else {
                fail layout.CompileError.Verify()
            }
            osr_prefix := FirstUnwindRecord(
                region_len,
                start_rva - Trunc[u32](2 * FirstUnwindPrefixBytes),
                start_rva + Trunc[u32](osr_off),
                start_rva + Trunc[u32](compiled.native_end),
                &osr_info,
            ) else {
                fail layout.CompileError.Verify()
            }
            // Prefix layout: [0..96) = OSR unwind template, [96..192) = primary + chained cold template.
            (mut staging[..FirstUnwindPrefixBytes]).CopyFrom(&osr_prefix)
            (mut staging[FirstUnwindPrefixBytes..2 * FirstUnwindPrefixBytes]).CopyFrom(&uw_frame.prefix)
            // Strictly ascending Win64 RUNTIME_FUNCTION rows: [start, cold), [cold, osr), [osr, native_end).
            (mut staging[rows_at..rows_at + n]).CopyFrom(uw_frame.prefix[..n])
            (mut staging[rows_at + n..rows_at + 2 * n]).CopyFrom(&uw_cold)
            (mut staging[rows_at + 2 * n..win_len]).CopyFrom(osr_prefix[..n])
        } else {
            // Linux `.eh_frame`: one FDE for [start, osr) including the cold tail, one for the OSR entry.
            var eh := EhFrameTable.New()
            eh.Frame(glint_start, osr_off, compiled.win64_prologue)
            eh.Frame(glint_start +% Trunc[u64](osr_off), compiled.native_end - osr_off, osr_uw)
            unwind_len = EhWrite(mut staging[..prefix], mut eh) else { fail layout.CompileError.Verify() }
            unwind_at = 0
        }
        osr_entry_addr = glint_start +% Trunc[u64](osr_off)
    } else if Target.os == Os.Windows {
        (frame: uw_frame, row: uw_cold) := FirstUnwindChainedFrame(region_len, start_rva,
            compiled.native_end, compiled.win64_prologue, cold) else {
            fail layout.CompileError.Verify()
        }
        (mut staging[..FirstUnwindPrefixBytes]).CopyFrom(&uw_frame.prefix)
        (mut staging[rows_at..rows_at + n]).CopyFrom(uw_frame.prefix[..n])
        (mut staging[rows_at + n..win_len]).CopyFrom(&uw_cold)
    } else {
        if compiled.native_end <= cold.limit_start {
            fail layout.CompileError.Verify()
        }
        unwind_len = EhWriteFrameTable(mut staging[..prefix], glint_start, compiled.native_end,
            compiled.win64_prologue) else {
            fail layout.CompileError.Verify()
        }
        unwind_at = 0
    }

    try self.WriteChunkLockFree(chunk, page_off, staging[..], prefix, compiled.bytes.Len(), unwind_at, unwind_len)

    range := vm.CodeRange(
        start: glint_start,
        end: glint_start +% Trunc[u64](compiled.native_end),
        code_index: code_index,
        cluster_id: self.cfg.cluster_id,
    )
    if !env.code.PublishReservedCodeObject(resv, glint_start) {
        fail layout.CompileError.Internal()
    }
    ranges := [range]
    sp_p := self.Space() else {
        _ = env.code.FreeEntry(code_index)
        fail layout.CompileError.Internal()
    }
    sp_p.Inst().PublishRanges(&ranges) else err {
        _ = env.code.FreeEntry(code_index)
        fail err
    }
    InstallFunctionEntry(mut *env.code, fn_index, trusted.CodeKindFnGlint, code_index) else err {
        _ = env.code.FreeEntry(code_index)
        fail err
    }
    if osr_entry_addr != 0 {
        self.PublishOsrEntry(fn_index, code_index, osr_entry_addr)
    }
    // Seed this agent's budget entry so the first Glint entry runs hot without immediate TierCheck.
    _ = AgentBudgetRefill(&*env.s.agent_cx, env.pk, fn_index, 1000)

    self.owned_codes.Push(code_index) else {}
    self.glint_fns.Push(LiveGlintFn(
        fn_index: fn_index,
        code_index: code_index,
        range: range,
        osr_entry: osr_entry_addr,
        ic_table: ic_words,
        smap_words: empty_smap[..],
        stack_bytes: Trunc[u64](compiled.win64_prologue.stack_bytes),
        retired: false,
        freed: false,
    )) else {}

    fn_name := str.From(fn_name_buf[0..Cast[int](fn_name_len)]) else { "oct:glint" }
    EtwEmitMethodEvent(
        self.etw_sink,
        self.etw_ctx,
        EtwMethodEventKind.Load,
        range.start,
        Trunc[u32](range.end -% range.start),
        code_index,
        fn_index,
        trusted.CodeKindFnGlint,
        fn_name,
    )
    return code_index
}

// Helper for building `icc.StubOp` sequences in `InstallCoreIcStubs`.
IcOp1(op: sem.StepOp, dst: u8, a0: icc.StubOpArg): icc.StubOp {
    return icc.StubOp(op: op, dst: dst, argc: 1, args: [a0, icc.RegArg(0), icc.RegArg(0), icc.RegArg(0)])
}

IcOp2(op: sem.StepOp, dst: u8, a0: icc.StubOpArg, a1: icc.StubOpArg): icc.StubOp {
    return icc.StubOp(op: op, dst: dst, argc: 2, args: [a0, a1, icc.RegArg(0), icc.RegArg(0)])
}

IcOp3(op: sem.StepOp, dst: u8, a0: icc.StubOpArg, a1: icc.StubOpArg, a2: icc.StubOpArg): icc.StubOp {
    return icc.StubOp(op: op, dst: dst, argc: 3, args: [a0, a1, a2, icc.RegArg(0)])
}

CompileCoreStubRecord(
    sc: &Arena,
    cache: mut TierIcCache,
    kind: u8,
    param_count: u8,
    ops: []icc.StubOp,
): ?icc.CompiledTemplate from sc {
    wire := icc.EncodeStubOps(sc, ops) else { return none }
    rec := ic.StubRecord(
        next: ic.GenericStub,
        template: ic.UncompiledTemplate,
        ops: 0,
        case_id: 1,
        kind: kind,
        op_count: Trunc[u8](ops.Len()),
        param_count: param_count,
        chain_len: 1,
        params: [0; 5],
    )
    res := cache.CompileRecord(sc, &rec, wire.Items()) else { return none }
    TierIcCompiled(lookup: _, template) := res
    return template
}

AppendBrandSlotGet(sc: &Arena, tmpls: mut List[icc.CompiledTemplate], targets: &icc.IcTargets) {
    t := icc.CompileBrandSlotInlineGet(sc, DefaultIcAbi(), targets, LiveBrandMemberOffset) else { return }
    _ = tmpls.Push(t) else {}
}

AppendBrandSlotSet(sc: &Arena, tmpls: mut List[icc.CompiledTemplate], targets: &icc.IcTargets) {
    t := icc.CompileBrandSlotInlineSet(sc, DefaultIcAbi(), targets, LiveBrandMemberOffset) else { return }
    _ = tmpls.Push(t) else {}
}

AppendGlobalProbe(sc: &Arena, tmpls: mut List[icc.CompiledTemplate], targets: &icc.IcTargets) {
    t := icc.CompileMegamorphicProbe(sc, ic.StubKindGlobal, DefaultIcAbi(), targets) else { return }
    _ = tmpls.Push(t) else {}
}

/// Compiles and installs the cluster's core native x86-64 `icc` IC stubs via `TierIcCache`:
/// 3-instruction inline `BrandSlot` native-class Get/Set, polymorphic `GuardBrandRange` Get, monomorphic property
/// Get/Set, dense array element Get/Set, and GlobalCell IC â€” all sealed through `WriteChunkLockFree`.
LiveTierState.InstallCoreIcStubs(mut self, table: mut trusted.CodeTable) {
    if self.ic_stubs_installed || self.closed || !IsJsJitSupported() {
        return
    }
    self.ic_stubs_installed = true
    var sc := self.a.Sub() else { return }
    defer sc.Free()

    targets := icc.DefaultIcTargets()
    var cache := TierIcCache.NewWithOptions(&sc, DefaultIcAbi(), targets, self.cfg.spectre_index_mask)

    var tmpls := List[icc.CompiledTemplate].New(&sc)
    // 0. BrandSlot 3-instruction inline native-class Get
    AppendBrandSlotGet(&sc, mut tmpls, &targets)
    // 1. BrandSlot 3-instruction inline native-class Set
    AppendBrandSlotSet(&sc, mut tmpls, &targets)
    // 2. Polymorphic GuardBrandRange + LoadMember native-class accessor
    brand_ops := [
        IcOp1(sem.StepOp.GuardObject, 0, icc.OperandArg(0)),
        IcOp1(sem.StepOp.LoadShape, 1, icc.RegArg(0)),
        IcOp3(sem.StepOp.GuardBrandRange, icc.NoStubReg, icc.RegArg(1), icc.ParamArg(0), icc.ParamArg(1)),
        IcOp2(sem.StepOp.LoadMember, 2, icc.RegArg(0), icc.ParamArg(2)),
        IcOp1(sem.StepOp.ReturnVal, icc.NoStubReg, icc.RegArg(2)),
    ]
    if t := CompileCoreStubRecord(&sc, mut cache, ic.StubKindGet, 3, &brand_ops) {
        _ = tmpls.Push(t) else {}
    }
    // 3. Monomorphic property Get (GuardObject + GuardShape + LoadSlot)
    mono_get_ops := [
        IcOp1(sem.StepOp.GuardObject, 0, icc.OperandArg(0)),
        IcOp2(sem.StepOp.GuardShape, icc.NoStubReg, icc.RegArg(0), icc.ParamArg(0)),
        IcOp2(sem.StepOp.LoadSlot, 1, icc.RegArg(0), icc.ParamArg(1)),
        IcOp1(sem.StepOp.ReturnVal, icc.NoStubReg, icc.RegArg(1)),
    ]
    if t := CompileCoreStubRecord(&sc, mut cache, ic.StubKindGet, 2, &mono_get_ops) {
        _ = tmpls.Push(t) else {}
    }
    // 4. Monomorphic property Set (GuardObject + GuardShape + StoreSlot)
    mono_set_ops := [
        IcOp1(sem.StepOp.GuardObject, 0, icc.OperandArg(0)),
        IcOp2(sem.StepOp.GuardShape, icc.NoStubReg, icc.RegArg(0), icc.ParamArg(0)),
        IcOp3(sem.StepOp.StoreSlot, icc.NoStubReg, icc.RegArg(0), icc.ParamArg(1), icc.OperandArg(1)),
        IcOp1(sem.StepOp.ReturnVal, icc.NoStubReg, icc.OperandArg(1)),
    ]
    if t := CompileCoreStubRecord(&sc, mut cache, ic.StubKindSet, 2, &mono_set_ops) {
        _ = tmpls.Push(t) else {}
    }
    // 5. Dense array element Get (GuardObject + GuardInt32 + LoadElems + LoadElem)
    arr_get_ops := [
        IcOp1(sem.StepOp.GuardObject, 0, icc.OperandArg(0)),
        IcOp1(sem.StepOp.GuardInt32, 1, icc.OperandArg(1)),
        IcOp1(sem.StepOp.LoadElems, 2, icc.RegArg(0)),
        IcOp2(sem.StepOp.LoadElem, 3, icc.RegArg(2), icc.RegArg(1)),
        IcOp1(sem.StepOp.ReturnVal, icc.NoStubReg, icc.RegArg(3)),
    ]
    if t := CompileCoreStubRecord(&sc, mut cache, ic.StubKindGet, 0, &arr_get_ops) {
        _ = tmpls.Push(t) else {}
    }
    // 6. Dense array element Set (GuardObject + GuardInt32 + LoadElems + StoreElem)
    arr_set_ops := [
        IcOp1(sem.StepOp.GuardObject, 0, icc.OperandArg(0)),
        IcOp1(sem.StepOp.GuardInt32, 1, icc.OperandArg(1)),
        IcOp1(sem.StepOp.LoadElems, 2, icc.RegArg(0)),
        IcOp3(sem.StepOp.StoreElem, icc.NoStubReg, icc.RegArg(2), icc.RegArg(1), icc.OperandArg(2)),
        IcOp1(sem.StepOp.ReturnVal, icc.NoStubReg, icc.OperandArg(2)),
    ]
    if t := CompileCoreStubRecord(&sc, mut cache, ic.StubKindSet, 0, &arr_set_ops) {
        _ = tmpls.Push(t) else {}
    }
    // 7. GlobalCell IC megamorphic probe stub
    AppendGlobalProbe(&sc, mut tmpls, &targets)
    if tmpls.Len() == 0 {
        return
    }

    page := Cast[int](vm.PageBytes)
    var staging := sc.Slice[u8](page) else { return }
    staging.Fill(InstPad)

    (chunk, page_off) := self.AllocPages(table, 1) else { return }
    region := chunk.RegionChunk().Base()
    region_ray := self.RegionRayStart(region)
    if region_ray == 0 {
        return
    }
    base_addr := chunk.Base() +% Trunc[u64](page_off)
    reach := masm_x64.Reach(chunk: region, chunk_len: Trunc[u64](vm.CodeRegionBytes), far: false)

    var offs: [8]int = [0; 8]
    var lens: [8]int = [0; 8]
    var installed := 0
    var cursor := 0
    for i in 0..tmpls.Len() {
        if i >= 8 {
            break
        }
        t := &tmpls.Items()[i]
        tb := t.Bytes()
        aligned := (cursor + 15) & ~15
        if aligned + tb.Len() > page {
            break
        }
        relocs := t.Relocs()
        var rtargets := sc.Slice[u64](relocs.Len()) else { break }
        for ri in 0..relocs.Len() {
            rtargets[ri] = region_ray
        }
        t_addr := base_addr +% Trunc[u64](aligned)
        cache.Relocate(t, mut staging[aligned..aligned + tb.Len()], t_addr, rtargets[..], &reach) else {
            continue
        }
        offs[installed] = aligned
        lens[installed] = t.code_len
        cursor = aligned + tb.Len()
        installed += 1
    }
    if installed == 0 || cursor == 0 {
        return
    }
    self.WriteChunkLockFree(chunk, page_off, staging[..], 0, cursor, 0, 0) else { return }

    var ranges := List[vm.CodeRange].New(&sc)
    var count: u32 = 0
    for i in 0..installed {
        resv := table.ReserveCodeObject(trusted.CodeKindIcStub) else { break }
        addr := base_addr +% Trunc[u64](offs[i])
        if !table.PublishReservedCodeObject(resv, addr) {
            continue
        }
        _ = ranges.Push(vm.CodeRange(
            start: addr,
            end: addr +% Trunc[u64](lens[i]),
            code_index: resv.Index(),
            cluster_id: self.cfg.cluster_id,
        )) else { break }
        self.owned_codes.Push(resv.Index()) else {}
        self.ic_stub_addrs[i] = addr
        count += 1
    }
    if ranges.Len() > 0 {
        if sp := self.Space() {
            _ = sp.Inst().PublishRanges(ranges.Items()) else {}
        }
    }
    if count > 0 {
        // release; pairs with the acquire in LiveTierState.Stats
        _ = self.ic_stubs_compiled.FetchAdd(count, atomic.Release)
    }
}

/// Attaches a monomorphic VC7 `GlobalPropertyCell` pointer into Glint's per-function `ic_table` after a
/// `GetGlobal` / `SetGlobal` miss. 100% safe Mk slice store (0 `unsafe`).
LiveTierState.AttachGlobalIcAt(mut self, env: mut runtime.Env, fn_idx: u32, pc: u32) {
    var gf_i := -1
    var i := self.glint_fns.Len()
    for i > 0 {
        i -= 1
        if self.glint_fns[i].fn_index == fn_idx && !self.glint_fns[i].retired && !self.glint_fns[i].freed {
            gf_i = i
            break
        }
    }
    if gf_i < 0 {
        return
    }
    img := env.code.States().Verified(fn_idx) else { return }
    bytes := img.Bytes()
    instr := lumen.DecodeInstruction(runtime.CodeOf(bytes), pc) else { return }
    if instr.op != ops.Op.GetGlobal && instr.op != ops.Op.SetGlobal {
        return
    }
    const_idx := if instr.op == ops.Op.GetGlobal {
        Trunc[u32](instr.operands[1].val)
    } else {
        Trunc[u32](instr.operands[0].val)
    }
    site := Cast[int](instr.operands[2].val)
    if site < 0 || site * 2 + 1 >= self.glint_fns[gf_i].ic_table.Len() {
        return
    }
    atom := runtime.ConstField(runtime.RayRt.Consts(bytes), const_idx, lumen.ConstTag.Atom)
    if atom == 0 {
        return
    }
    info := env.realm.LookupGlobalCellSlot(atom) else { return }
    var cell_addr: u64 = 0
    if info.is_scope {
        cell_addr = env.realm.GlobalObject().ScriptScope().CellAddr(info.slot)
    } else {
        c := env.realm.GlobalObject().ReadGlobalCellAt(info.slot) else { return }
        // Only attach non-configurable, non-accessor global properties so later lexical `let` cannot shadow.
        if (c.attrs & (shape.AttrConfigurable | 0x08)) != 0 {
            return
        }
        cell_addr = env.realm.GlobalObject().Dict().CellAddr(info.slot)
    }
    if cell_addr == 0 {
        return
    }
    ic_slice := self.glint_fns[gf_i].ic_table
    // release; pairs with the acquire in EmitGlintGetGlobal (publishes `cell_addr` before `realm` is observed).
    ic_slice[site * 2].Store(cell_addr, atomic.Release)
    // release; pairs with the acquire in EmitGlintGetGlobal (`realm` at `site*2+1` guards the paired `cell_addr`).
    ic_slice[site * 2 + 1].Store(u64(env.s.agent_cx.realm), atomic.Release)
}

struct LiveOnHotArgs {
    fn_idx: u32
    ticks: u32
    loop_pc: u32
}

LiveTierState.FindOrAddHot(mut self, fn_idx: u32): ?int {
    for i in 0..self.hot_fns.Len() {
        if self.hot_fns[i].fn_index == fn_idx {
            return some(i)
        }
    }
    self.hot_fns.Push(LiveHotEntry(calls: List[LiveCallSite].New(self.a), fn_index: fn_idx, ticks: 0, glint_refills: 0, failures: 0, glint_oversize: false, direct_retires: 0, helios_failures: 0, slack_retires: 0, helios_tier: 0, compiled: false, helios_entry_failed: false)) else {
        return none
    }
    return some(self.hot_fns.Len() - 1)
}

/// Returns a live Glint multi-PC OSR entry for `fn_idx` only when `code[fn_idx]` still points to that
/// unretired Glint code object AND `LiveTierEnter` will accept it via the OSR slot (matching or empty slot).
/// Never returns a Glint OSR address while a Helios OSR entry occupies the slot (`` `EntInternal` guard).
LiveGlintOsrFallbackAddr(st: mut LiveTierState, code: &trusted.CodeTable, fn_idx: u32): u64 {
    ent := code.GetFunction(fn_idx) else { return 0 }
    if ent.Kind() != trusted.CodeKindFnGlint {
        return 0
    }
    code_idx := ent.CodeIndex()
    if st.IsCodeRetiredLockFree(code_idx) {
        return 0
    }
    osr_cur := st.LookupOsrEntryLockFree(fn_idx)
    for gi in 0..st.glint_fns.Len() {
        g_fn := st.glint_fns[gi].fn_index
        g_ret := st.glint_fns[gi].retired
        g_osr := st.glint_fns[gi].osr_entry
        g_ci := st.glint_fns[gi].code_index
        if g_fn == fn_idx && !g_ret && g_osr != 0 && g_ci == code_idx {
            if osr_cur.osr_addr == g_osr && osr_cur.code_index == g_ci {
                return g_osr
            }
            if osr_cur.osr_addr == 0 {
                st.PublishOsrEntry(fn_idx, g_ci, g_osr)
                return g_osr
            }
            return 0
        }
    }
    return 0
}

/// Live `TierHooks.OnHot` hook: tracks hotness across function invocations and `Op.Loop` backedges,
/// compiles hot functions automatically to Tier 1 Glint (+ OSR) or Tier 2 Helios O1/O2 (+ Helios OSR), drains
/// background compile queue requests, and returns the OSR entry address when `loop_pc != LiveNoLoopPc`.
LiveTierOnHot(ctx: uint, env: mut runtime.Env, fn_idx: u32, ticks: u32, loop_pc: u32): uint {
    if !IsJsJitSupported() || env.code.IsPrepared() || ctx == 0 || (ctx & 7) != 0 {
        return 0
    }
    st_ro := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return 0
    }
    // Fast lock-free OSR hit before taking state_lock (`` + `O12B` Helios OSR keyed by `loop_pc`).
    if loop_pc != LiveNoLoopPc {
        osr_fast := st_ro.LookupOsrEntryAtLockFree(fn_idx, loop_pc)
        if osr_fast.osr_addr != 0 && osr_fast.code_index != 0 && !st_ro.IsCodeRetiredLockFree(osr_fast.code_index) {
            if ce := env.code.GetCodeObject(osr_fast.code_index) {
                if ce.Kind() == trusted.CodeKindHeliosFn && ce.EntryAddr() == osr_fast.osr_addr {
                    return Trunc[uint](osr_fast.osr_addr)
                }
            }
            if ent := env.code.GetFunction(fn_idx) {
                if ent.Kind() == trusted.CodeKindFnGlint && ent.CodeIndex() == osr_fast.code_index {
                    return Trunc[uint](osr_fast.osr_addr)
                }
            }
        }
    }
    // acquire; pairs with the release in LiveTierRuntime.SetTierMode and LiveTierSetMode
    mode_raw := st_ro.tier_mode_atomic.Load(atomic.Acquire)
    if mode_raw == u32(u8(TierMode.RayOnly)) {
        return 0
    }
    is_forced_fast := mode_raw == u32(u8(TierMode.GlintFirst)) ||
        mode_raw == u32(u8(TierMode.HeliosO1Forced)) ||
        mode_raw == u32(u8(TierMode.HeliosO2Forced))
    fast_thresh := if is_forced_fast { u32(1) } else { LiveGlintThresholdDefault }
    var total_ticks: u32 = ticks
    if st_ro.hot_ticks.Len() > 0 {
        hslot := Cast[int](fn_idx & OsrDirectMask)
        // relaxed; approximate hotness counter gated by state_lock on threshold crossing
        cur_t := st_ro.hot_ticks[hslot].Load(atomic.Relaxed)
        if (cur_t & LiveHotDisabledBit) != 0 {
            return 0
        }
        // relaxed; approximate hotness increment before threshold check
        prev_t := st_ro.hot_ticks[hslot].FetchAdd(ticks, atomic.Relaxed)
        if (prev_t & LiveHotDisabledBit) != 0 {
            return 0
        }
        total_ticks = prev_t +% ticks
        if total_ticks < fast_thresh && total_ticks >= prev_t {
            return 0
        }
    }
    args := LiveOnHotArgs(fn_idx: fn_idx, ticks: total_ticks, loop_pc: loop_pc)
    out := WithLiveTierRuntimeEnv[LiveOnHotArgs](ctx, env, &args,
        fn(e: mut runtime.Env, st: mut LiveTierState, a: &LiveOnHotArgs): LiveHookOut {
            if st.tier_mode == TierMode.RayOnly {
                return LiveHookOut.Addr(v: 0)
            }
            threshold := match st.tier_mode {
                .GlintFirst | .HeliosO1Forced | .HeliosO2Forced { u32(1) }
                _ { LiveGlintThresholdDefault }
            }
            hi := st.FindOrAddHot(a.fn_idx) else { return LiveHookOut.Addr(v: 0) }
            if st.hot_fns[hi].ticks < a.ticks {
                st.hot_fns[hi].ticks = a.ticks
            } else if st.hot_fns[hi].ticks <= 0xFFFF_FFFF -% 1 {
                st.hot_fns[hi].ticks += 1
            }
            // Retiring an OSR loop can also demote the ordinary entry
            // to Ray. Keep backedge retries direct, but don't wait for a
            // long loop to recompile a function called with short inputs.
            if a.loop_pc == LiveNoLoopPc && st.hot_fns[hi].compiled &&
                st.hot_fns[hi].helios_tier == 0 && !st.hot_fns[hi].helios_entry_failed {
                if entry := e.code.GetFunction(a.fn_idx) {
                    if entry.Kind() == trusted.CodeKindRay && !st.IsDebugDisabled(a.fn_idx) &&
                        IsCallableFunctionKind(&*e.code, a.fn_idx) {
                        st.hot_fns[hi].compiled = false
                    }
                }
            }
            if st.hot_fns[hi].compiled {
                if a.loop_pc != LiveNoLoopPc {
                    osr_hit := st.LookupOsrEntryAtLockFree(a.fn_idx, a.loop_pc)
                    if osr_hit.osr_addr != 0 && osr_hit.code_index != 0 && !st.IsCodeRetiredLockFree(osr_hit.code_index) {
                        if ce := e.code.GetCodeObject(osr_hit.code_index) {
                            if ce.Kind() == trusted.CodeKindHeliosFn && ce.EntryAddr() == osr_hit.osr_addr {
                                return LiveHookOut.Addr(v: Trunc[uint](osr_hit.osr_addr))
                            }
                        }
                        if ent := e.code.GetFunction(a.fn_idx) {
                            if ent.Kind() == trusted.CodeKindFnGlint && ent.CodeIndex() == osr_hit.code_index {
                                return LiveHookOut.Addr(v: Trunc[uint](osr_hit.osr_addr))
                            }
                        }
                    }
                    // Compile Helios OSR for a newly reached hot loop (`a.loop_pc`) when no OSR entry matches it yet
                    // (e.g. a second loop in a script whose earlier loop already compiled Helios OSR, or forced O2 entry).
                    if (st.tier_mode == TierMode.Default || st.tier_mode == TierMode.HeliosO1Forced || st.tier_mode == TierMode.HeliosO2Forced) &&
                        st.hot_fns[hi].helios_failures < LiveMaxCompileFailures {
                        h_mode := if st.tier_mode == TierMode.HeliosO1Forced { helios.PipelineMode.O1 } else { helios.PipelineMode.O2 }
                        hosr := st.TierUpAndInstallHeliosOsr(e, a.fn_idx, a.loop_pc, h_mode) else {
                            st.hot_fns[hi].helios_failures += 1
                            u64(0)
                        }
                        if hosr != 0 {
                            st.TryInstallHeliosEntryFromOsr(e, hi, a.fn_idx, h_mode)
                            return LiveHookOut.Addr(v: Trunc[uint](hosr))
                        }
                    }
                    // Fallback: reuse live Glint multi-PC OSR entry only when CodeTable and OSR slot accept it.
                    glint_osr := LiveGlintOsrFallbackAddr(st, &*e.code, a.fn_idx)
                    if glint_osr != 0 {
                        return LiveHookOut.Addr(v: Trunc[uint](glint_osr))
                    }
                }
                return LiveHookOut.Addr(v: 0)
            }
            if st.IsDebugDisabled(a.fn_idx) || st.hot_fns[hi].ticks < threshold || st.hot_fns[hi].failures >= LiveMaxCompileFailures {
                return LiveHookOut.Addr(v: 0)
            }
            // Under HeliosO1Forced / HeliosO2Forced, compile directly to Tier 2 Helios (or Helios OSR for hot loops),
            // falling back cleanly to Tier 1 Glint only if Helios declines the function!
            if (st.tier_mode == TierMode.HeliosO1Forced || st.tier_mode == TierMode.HeliosO2Forced) &&
                st.hot_fns[hi].helios_failures < LiveMaxCompileFailures {
                h_mode := if st.tier_mode == TierMode.HeliosO2Forced { helios.PipelineMode.O2 } else { helios.PipelineMode.O1 }
                tier_tag := if h_mode == helios.PipelineMode.O2 { u8(2) } else { u8(1) }
                if a.loop_pc != LiveNoLoopPc {
                    hosr := st.TierUpAndInstallHeliosOsr(e, a.fn_idx, a.loop_pc, h_mode) else { u64(0) }
                    if hosr != 0 {
                        st.hot_fns[hi].compiled = true
                        st.TryInstallHeliosEntryFromOsr(e, hi, a.fn_idx, h_mode)
                        if st.hot_fns[hi].helios_tier == 0 {
                            st.hot_fns[hi].helios_tier = tier_tag
                        }
                        return LiveHookOut.Addr(v: Trunc[uint](hosr))
                    }
                } else {
                    empty_p: [0]helios.SiteProfile = []
                    var h_ok := true
                    _ = st.TierUpAndInstallHelios(e, a.fn_idx, h_mode, &empty_p, protector.InvalidCellId) else {
                        h_ok = false
                    }
                    if h_ok {
                        st.hot_fns[hi].compiled = true
                        st.hot_fns[hi].helios_tier = tier_tag
                        return LiveHookOut.Addr(v: 0)
                    }
                }
            }
            // An oversized Glint layout cannot fit on retry. Wait for
            // sustained use before trying Helios. A body that repeatedly
            // deoptimizes must eventually settle on the interpreter.
            if st.hot_fns[hi].glint_oversize {
                if st.tier_mode == TierMode.Default && st.hot_fns[hi].helios_failures < LiveMaxCompileFailures {
                    if st.hot_fns[hi].ticks < DirectHeliosTicks { return LiveHookOut.Addr(v: 0) }
                    st.TryInstallHeliosEntryFromOsr(e, hi, a.fn_idx, helios.PipelineMode.O1)
                    if st.hot_fns[hi].helios_tier != 0 {
                        st.hot_fns[hi].compiled = true
                        return LiveHookOut.Addr(v: 0)
                    }
                }
                st.hot_fns[hi].failures = LiveMaxCompileFailures
                return LiveHookOut.Addr(v: 0)
            }
            _ = st.TierUpAndInstallGlint(e, a.fn_idx) else {
                st.hot_fns[hi].failures += 1
                if st.hot_fns[hi].failures >= LiveMaxCompileFailures && st.hot_ticks.Len() > 0 {
                    hslot := Cast[int](a.fn_idx & OsrDirectMask)
                    // release; pairs with the relaxed/acquire loads in LiveTierOnHot
                    _ = st.hot_ticks[hslot].FetchOr(LiveHotDisabledBit, atomic.Release)
                }
                return LiveHookOut.Addr(v: 0)
            }
            st.hot_fns[hi].compiled = true
            // Drain one pending request from the lock-free background queue if present (skipping debug-disabled functions).
            if req := st.DequeueBgCompile() {
                if req.fn_index != a.fn_idx && !st.IsDebugDisabled(req.fn_index) {
                    if ent := e.code.GetFunction(req.fn_index) {
                        if ent.Kind() == trusted.CodeKindRay {
                            if other := st.FindOrAddHot(req.fn_index) {
                                if !st.hot_fns[other].glint_oversize {
                                    _ = st.TierUpAndInstallGlint(e, req.fn_index) else {}
                                }
                            }
                        }
                    }
                }
            }
            if a.loop_pc != LiveNoLoopPc {
                osr_new := st.LookupOsrEntryLockFree(a.fn_idx)
                if osr_new.osr_addr != 0 {
                    if ent := e.code.GetFunction(a.fn_idx) {
                        if ent.Kind() == trusted.CodeKindFnGlint && ent.CodeIndex() == osr_new.code_index {
                            return LiveHookOut.Addr(v: Trunc[uint](osr_new.osr_addr))
                        }
                    }
                }
            }
            return LiveHookOut.Addr(v: 0)
    }) else { return 0 }
    return match out {
        .Addr(v) { v }
        _ { 0 }
    }
}
