import helios
import helios_ir
import helios_x64
import layout
import oct_exec.ic
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.cx
import oct_heap.trusted
import oct_object.closure
import oct_object.protector
import oct_object.realm
import oct_platform.vm
import masm
import masm_x64
import std.raw

// Live PEA toggle (`V2`, `W2B`): enabled with virtual `RematObject` vregs, loop-carried virtual object phi,
// and constant-size `AllocInline`. `AdmitExitWithRemat` and `MaterializeExitRemat` are fully live.
const LiveEnablePea: bool = true

// Ensures the 2-way Megamorphic Property Cache (`4096 * 32B`, fixed capacity) is allocated in the agent's arena
// and publishes its stable base address to `Cx.mega_prop_table` (offset 168) with zero `unsafe` blocks (`W2B`).
SyncMegaPropTable(cx_ptr: mut cx.Cx, ray_ic: mut ic.RayIcCache) {
    if ray_ic.EnsureMegaProps() {
        cx_ptr.mega_prop_table = Trunc[uint](raw.Addr(raw.Of(&ray_ic.mega_props.Items()[0])))
    }
}

// True when `fn_index` is a callable JS function (not a one-shot top-level `Script`/`Eval`/`StaticBlock`)
// whose Helios function entry should be installed alongside Helios OSR (`U1`).
IsCallableFunctionKind(code: &trusted.CodeTable, fn_index: u32): bool {
    img := code.States().Verified(fn_index) else { return false }
    info := lumen.ImageFunction(img.Bytes()) else { return false }
    return match info.kind {
        .Normal | .Arrow | .Method | .Getter | .Setter | .BaseCtor | .DerivedCtor | .FieldInit { true }
        _ { false }
    }
}

// Installs the Helios function entry (`CodeKindFnHeliosO1`/`O2`) into `CodeTable[fn_index]` when a callable
// function triggers Helios OSR (`U1`), so calls #2..N enter Helios directly at iteration 0 without trapping
// through Glint -> `LiveShimTierCheck` -> OSR on every invocation.
LiveTierState.TryInstallHeliosEntryFromOsr(mut self, e: mut runtime.Env, hi: int, fn_index: u32, h_mode: helios.PipelineMode) {
    if hi < 0 || hi >= self.hot_fns.Len() || self.hot_fns[hi].helios_tier != 0 ||
        self.hot_fns[hi].helios_entry_failed || self.IsDebugDisabled(fn_index) {
        return
    }
    if cur := e.code.GetFunction(fn_index) {
        if cur.Kind() == trusted.CodeKindFnHeliosO1 || cur.Kind() == trusted.CodeKindFnHeliosO2 {
            self.hot_fns[hi].helios_tier = if cur.Kind() == trusted.CodeKindFnHeliosO2 { u8(2) } else { u8(1) }
            return
        }
    }
    if !IsCallableFunctionKind(&*e.code, fn_index) {
        return
    }
    empty_p: [0]helios.SiteProfile = []
    _ = self.TierUpAndInstallHelios(e, fn_index, h_mode, &empty_p, protector.InvalidCellId) else err {
        // A loop can fit O2 while the enclosing function needs a less
        // speculative pipeline. Keep its O2 loop and try one O1 entry.
        // Forced runs stay in their selected tier.
        if self.tier_mode != TierMode.Default || h_mode != helios.PipelineMode.O2 ||
            (err.kind != layout.CompileErrorKind.Unsupported && err.kind != layout.CompileErrorKind.Limit) {
            self.hot_fns[hi].helios_entry_failed = true
            return
        }
        _ = self.TierUpAndInstallHelios(e, fn_index, helios.PipelineMode.O1, &empty_p, protector.InvalidCellId) else {
            self.hot_fns[hi].helios_entry_failed = true
            return
        }
        self.hot_fns[hi].helios_tier = 1
        return
    }
    self.hot_fns[hi].helios_tier = if h_mode == helios.PipelineMode.O2 { u8(2) } else { u8(1) }
}

// Live realm `ValidityCells` adapter reading `realm.Realm.IsAssumptionValid` (`O12B`).
plain view struct LiveRealmValidityCells {
    rlm: &realm.Realm
}

impl helios.ValidityCells for LiveRealmValidityCells {
    Holds(&self, cell: helios.Assumption): bool {
        if cell.cluster || cell.cell == helios.BuildNoCell || cell.cell == protector.InvalidCellId {
            return false
        }
        return self.rlm.IsAssumptionValid(cell.cell)
    }
}

// Returns true when `rec` (at or after `start_pc`) contains an opcode that implicitly reads or writes
// parent-frame Lumen registers outside its decoded operand list (`O16`: e.g. overflow/import `CreateClosure`,
// `CreateClass`, `GetSuper*`/`SetSuper*`, `CallEval*`, multi-reg iterator/for-in/disposable/copy-data-props ops).
// Inline-capture `CreateClosure` (`ncap <= MaxInlineCaptures`, no `ImportCell`) is promoted natively.
HeliosRecordHasImplicitFrameOp(code: &trusted.CodeTable, rec: &lumen.CodeRecord, start_pc: u32): bool {
    code_bytes := rec.code.Items()
    var pc: u32 = 0
    for Cast[int](pc) < code_bytes.Len() {
        ins := lumen.DecodeInstruction(code_bytes, pc) else { return true }
        if pc >= start_pc {
            bad := match ins.op {
                ops.Op.CreateClosure {
                    var needs_parent := true
                    if ins.operand_count >= 2 {
                        ci := ins.operands[1].val
                        if ci >= 0 && ci < i64(rec.consts.Len()) {
                            if ent := rec.consts.Get(Trunc[u32](ci)) {
                                if ent.tag == lumen.ConstTag.Function && (ent.u32_a & ~helios.LowHostCreateClosureFnMask) == 0 {
                                    if child_img := code.States().Verified(ent.u32_a) {
                                        cb := child_img.Bytes()
                                        if info := lumen.ImageFunction(cb) {
                                            ncap := lumen.ImageCaptureCount(cb)
                                            if runtime.ClosureKindSupported(info.kind, lumen.ImageFlags(cb)) && ncap >= 0 && ncap <= Cast[int](closure.MaxInlineCaptures) {
                                                needs_parent = false
                                                for j in 0..ncap {
                                                    if d := lumen.ImageCapture(cb, j) {
                                                        match d.src_kind {
                                                            .ParentReg | .ParentCell | .ParentCapture {}
                                                            _ {
                                                                needs_parent = true
                                                                break
                                                            }
                                                        }
                                                    } else {
                                                        needs_parent = true
                                                        break
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    needs_parent
                }
                ops.Op.CreateClass | ops.Op.CreateSharedStruct |
                    ops.Op.LdSuperBase | ops.Op.LdSuperConstructor | ops.Op.NewPrivateName |
                    ops.Op.GetSuper | ops.Op.SetSuper | ops.Op.GetSuperKeyed | ops.Op.SetSuperKeyed |
                    ops.Op.SuperCall | ops.Op.SuperCallSpread |
                    ops.Op.CallEval | ops.Op.CallEvalSpread |
                    ops.Op.GetAsyncIterator |
                    ops.Op.ForInPrepare | ops.Op.ForInNext |
                    ops.Op.SpreadInto | ops.Op.CopyDataProps | ops.Op.AddDisposable | ops.Op.DisposeResources |
                    ops.Op.Yield | ops.Op.YieldResult | ops.Op.CheckIterResult | ops.Op.Await | ops.Op.GenStart | ops.Op.AsyncReturn | ops.Op.AsyncThrow |
                    ops.Op.ModuleBody | ops.Op.WithBaseObject | ops.Op.ResolveName | ops.Op.LdResolvedName | ops.Op.StResolvedName | ops.Op.InitEvalFunction { true }
                _ { false }
            }
            if bad {
                return true
            }
        }
        if ins.len == 0 {
            break
        }
        pc = pc +% Trunc[u32](ins.len)
    }
    return false
}

LiveTierState.LivePipelineOptions(&self, mode: helios.PipelineMode, code_index: u32, owner_agent: u32): helios_x64.CompilePipelineOptions {
    return helios_x64.CompilePipelineOptions(
        mode: mode,
        abi: DefaultHeliosAbi(),
        features: self.cfg.features,
        code_index: code_index,
        owner_agent: owner_agent,
        step_budget: if self.cfg.step_budget > 0 { self.cfg.step_budget } else { helios.DefaultStepBudget },
        default_entry: true,
        osr_entry: false,
        dep_entry: true,
        limits: match mode {
            .O1 { helios.PipelineLimits.O1() }
            .O2 { helios.PipelineLimits.O2() }
        },
    )
}

DetectGraphShapeOwner(g: &helios_ir.Graph, env: &runtime.Env, force_agent_owned: bool): layout.CompileError!u32 {
    var found_owner: u32 = 0
    for ni in 0..g.NodeCount() {
        nid := Trunc[u32](ni)
        if !helios_ir.IsLiveNode(g, nid) {
            continue
        }
        op := g.Op(nid)
        if op == helios_ir.Op.LoadShapePrototype {
            // A receiver check may be folded after inlining. Its immutable
            // shape still binds this load to the owner of the prototype.
            rec := env.ss.GetShape(Trunc[u32](g.NodeAt(nid).imm))
            if !rec.IsValid() || !realm.IsObjectProto(rec.prototype) ||
                (rec.owner != 0 && found_owner != 0 && rec.owner != found_owner) {
                fail layout.CompileError.Verify()
            }
            if rec.owner != 0 {
                found_owner = rec.owner
            }
            continue
        }
        if op != helios_ir.Op.CheckShape && op != helios_ir.Op.LoadPropPoly {
            continue
        }
        shapes := g.ExtraRun(g.NodeAt(nid).imm)
        step := if op == helios_ir.Op.LoadPropPoly { 2 } else { 1 }
        var si := 0
        for si < shapes.Len() {
            rec := env.ss.GetShape(shapes[si])
            if rec.owner != 0 {
                if found_owner != 0 && found_owner != rec.owner {
                    fail layout.CompileError.Verify()
                }
                found_owner = rec.owner
            }
            si += step
        }
    }
    if found_owner != 0 {
        if found_owner != env.s.agent_cx.agent_id || env.s.agent_cx.agent_id == 0 {
            fail layout.CompileError.Verify()
        }
        return found_owner
    }
    if force_agent_owned {
        if env.s.agent_cx.agent_id == 0 {
            fail layout.CompileError.Verify()
        }
        return env.s.agent_cx.agent_id
    }
    return 0
}

LiveTierState.RecordOverlayBinding(mut self, agent_id: u32, fn_index: u32, code_index: u32, entry_addr: u64): layout.CompileError!void {
    for i in 0..self.agent_overlays.Len() {
        b := &self.agent_overlays[i]
        if b.agent_id == agent_id && b.fn_index == fn_index {
            self.agent_overlays[i].code_index = code_index
            self.agent_overlays[i].entry_addr = entry_addr
            return
        }
    }
    self.agent_overlays.Push(LiveOverlayBinding(
        agent_id: agent_id,
        fn_index: fn_index,
        code_index: code_index,
        entry_addr: entry_addr,
    )) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
}

LiveTierState.ClearAgentOverlayBindings(mut self, agent_id: u32) {
    var i := self.agent_overlays.Len()
    for i > 0 {
        i -= 1
        if self.agent_overlays[i].agent_id == agent_id {
            _ = self.agent_overlays.Remove(i)
        }
    }
}

LiveTierState.ClearFnOverlayBinding(mut self, agent_id: u32, fn_index: u32) {
    var i := self.agent_overlays.Len()
    for i > 0 {
        i -= 1
        if self.agent_overlays[i].agent_id == agent_id && self.agent_overlays[i].fn_index == fn_index {
            _ = self.agent_overlays.Remove(i)
        }
    }
}

/// Compiles verified JS function `fn_index` with `CompileBytecodePipeline` (`O1` or `O2`)
/// and installs it cleanly on fresh Win64 pages + unwind + dep cell + `CodeTable` function entry.
export LiveTierRuntime.TierUpAndInstallHelios(
    mut self,
    env: mut runtime.Env,
    fn_index: u32,
    mode: helios.PipelineMode,
    profiles: []helios.SiteProfile,
    dep_cell: u32,
): layout.CompileError!u32 {
    s := self.StateMut() else { fail layout.CompileError.Internal() }
    return try s.TierUpAndInstallHelios(env, fn_index, mode, profiles, dep_cell)
}

LiveTierState.TierUpAndInstallHelios(
    mut self,
    env: mut runtime.Env,
    fn_index: u32,
    mode: helios.PipelineMode,
    profiles: []helios.SiteProfile,
    dep_cell: u32,
): layout.CompileError!u32 {
    if !IsJsJitSupported() || self.closed || self.IsDebugDisabled(fn_index) {
        fail helios_ir.UnsupportedError()
    }
    try self.EnsureReady(mut *env.code)
    if !self.ic_stubs_installed {
        self.InstallCoreIcStubs(mut *env.code)
    }
    env.s.agent_cx.code_table = Trunc[uint](env.code.TableBase())
    env.s.agent_cx.shape_table = Trunc[uint](env.ss.Table().TableBase())
    SyncMegaPropTable(mut *env.s.agent_cx, mut env.jobs.ray_ic)
    // compile inputs, IR and the artifact live in one scratch arena freed after
    // install, so the tier state's lifetime arena keeps only what the installed code needs.
    var sc := self.a.Sub() else { fail layout.CompileError.Internal() }
    defer sc.Free()
    (img: img_ref, profs: prof_buf) := try PrepareHeliosProfiles(&sc, &*env, &self.ledger, fn_index, profiles)
    resv := env.code.ReserveCodeObject(trusted.CodeKindHeliosFn) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = env.code.CancelCodeObjectReservation(resv) }

    record := try ReadVerifiedHeliosRecord(&sc, &*env.code, fn_index)
    is_sync := match record.kind {
        .Normal | .Arrow | .Method | .Getter | .Setter | .BaseCtor | .DerivedCtor | .FieldInit | .StaticBlock | .Script | .Eval { true }
        _ { false }
    }
    if !is_sync || record.suspends.Len() != 0 || !HeliosIteratorHandlers(&record) ||
        HeliosRecordHasImplicitFrameOp(&*env.code, &record, 0) {
        fail helios_ir.UnsupportedError()
    }
    var fn_name_buf: [64]u8 = [0; 64]
    var fn_name_len: u8 = 0
    if ver := env.code.States().Verified(fn_index) {
        fn_name_len = EtwResolveImageFnNameBuf(&env.s.Cells(), ver.Bytes(), fn_index, mut fn_name_buf)
    } else {
        fn_name_len = EtwCopyNameBuf(mut fn_name_buf, "oct:helios")
    }
    var callees := try self.InlineInputs(&sc, &*env, fn_index, &record, prof_buf)
    wasm_hints := self.PopulateWasmCallHints(&sc, &*env, fn_index, &record, prof_buf, mut callees)
    host_fast := self.PopulateHostFastHints(&sc, &*env, fn_index, &record, prof_buf, mut callees, wasm_hints.host_fast)
    input := helios.CompileInput(rec: &record, profiles: prof_buf[..])
    opts := helios_x64.CompilePipelineSpectreOptions(
        base: self.LivePipelineOptions(mode, resv.Index(), 0),
        spectre_index_mask: self.cfg.spectre_index_mask,
        data_cage_mask: env.s.c.DataMask(),
    )
    self.last_helios_data_cage_mask = opts.EffectiveDataCageMask()
    proto_cells := CollectAddInlineProtoCells(&sc, env, fn_index, &record, &callees)
    brand_sites := CollectLiveBrandSites(&sc, env, fn_index, &record, &callees)
    closures := CollectLiveClosures(&sc, &*env, &record, &callees)
    data_buffer_sites := CollectLiveDataBufferSites(&sc, &*env, fn_index, &record, &callees)
    saved_keyed := PrepareHeliosNewArrayKeyedHints(&sc, env, fn_index, &record, false)
    compile_realm_id := if env.realm.Id() != realm.InvalidRealmId { env.realm.Id() } else { u32(0) }
    art := if true {
        var src := BuildLiveLowSource(&sc, &*env, proto_cells, &record, &callees)
        src.host_fast = host_fast
        src.brand_sites = brand_sites
        src.closures = closures
        src.data_buffer_sites = data_buffer_sites
        src.wasm_inlines = wasm_hints.wasm_inlines
        cells := LiveRealmValidityCells(rlm: &*env.realm)
        sites := CollectBytecodeSites(&sc, &*env, fn_index, &record)
        if LiveEnablePea {
            pea := helios.ShapePeaLayout(shapes: env.ss)
            helios_x64.CompileInlineBytecodePipelineWithWasm(
                &sc, &input, helios.LowClusterLive.New(src), &callees, cells, pea, some(env.ss), fn_index, 0, opts, sites, compile_realm_id, wasm_hints.wasm_calls,
            ) else err {
                RestoreHeliosKeyedHints(env, saved_keyed)
                fail err
            }
        } else {
            pea := helios.PipelineNoPeaLayout(unused: 0)
            helios_x64.CompileInlineBytecodePipelineWithWasm(
                &sc, &input, helios.LowClusterLive.New(src), &callees, cells, pea, some(env.ss), fn_index, 0, opts, sites, compile_realm_id, wasm_hints.wasm_calls,
            ) else err {
                RestoreHeliosKeyedHints(env, saved_keyed)
                fail err
            }
        }
    } else {
        fail layout.CompileError.Internal()
    }
    RestoreHeliosKeyedHints(env, saved_keyed)
    try self.InstallHeliosArtifact(&sc, mut *env.code, mut *env.realm, fn_index, fn_name_buf, fn_name_len, img_ref, mode, resv, &art, dep_cell, some(&*env.s.agent_cx), some(env.pk), 0, env.s.c.DataBase(), LiveNoLoopPc)
    return resv.Index()
}

/// Compiles verified JS function `fn_index` from loop header `loop_pc` via Helios OSR (`O1`/`O2`) and
/// publishes its live OSR entry so hot top-level scripts and loops enter Helios directly (`O12B`).
LiveTierState.TierUpAndInstallHeliosOsr(
    mut self,
    env: mut runtime.Env,
    fn_index: u32,
    loop_pc: u32,
    mode: helios.PipelineMode,
): layout.CompileError!u64 {
    if !IsJsJitSupported() || self.closed || env.code.IsPrepared() || self.IsDebugDisabled(fn_index) {
        fail helios_ir.UnsupportedError()
    }
    try self.EnsureReady(mut *env.code)
    if !self.ic_stubs_installed {
        self.InstallCoreIcStubs(mut *env.code)
    }
    env.s.agent_cx.code_table = Trunc[uint](env.code.TableBase())
    env.s.agent_cx.shape_table = Trunc[uint](env.ss.Table().TableBase())
    SyncMegaPropTable(mut *env.s.agent_cx, mut env.jobs.ray_ic)
    empty_p: [0]helios.SiteProfile = []
    // per-compile scratch, as in TierUpAndInstallHelios.
    var sc := self.a.Sub() else { fail layout.CompileError.Internal() }
    defer sc.Free()
    (img: img_ref, profs: prof_buf) := try PrepareHeliosProfiles(&sc, &*env, &self.ledger, fn_index, &empty_p)
    record := try ReadVerifiedHeliosRecord(&sc, &*env.code, fn_index)
    is_sync := match record.kind {
        .Normal | .Arrow | .Method | .Getter | .Setter | .BaseCtor | .DerivedCtor | .FieldInit | .StaticBlock | .Script | .Eval { true }
        _ { false }
    }
    if !is_sync || record.suspends.Len() != 0 || !HeliosIteratorHandlers(&record) ||
        HeliosRecordHasImplicitFrameOp(&*env.code, &record, 0) {
        fail helios_ir.UnsupportedError()
    }
    resv := env.code.ReserveCodeObject(trusted.CodeKindHeliosFn) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = env.code.CancelCodeObjectReservation(resv) }

    var fn_name_buf: [64]u8 = [0; 64]
    var fn_name_len: u8 = 0
    if ver := env.code.States().Verified(fn_index) {
        fn_name_len = EtwResolveImageFnNameBuf(&env.s.Cells(), ver.Bytes(), fn_index, mut fn_name_buf)
    } else {
        fn_name_len = EtwCopyNameBuf(mut fn_name_buf, "oct:helios:osr")
    }
    var callees := try self.InlineInputs(&sc, &*env, fn_index, &record, prof_buf)
    wasm_hints := self.PopulateWasmCallHints(&sc, &*env, fn_index, &record, prof_buf, mut callees)
    host_fast := self.PopulateHostFastHints(&sc, &*env, fn_index, &record, prof_buf, mut callees, wasm_hints.host_fast)
    input := helios.CompileInput(rec: &record, profiles: prof_buf[..])
    var opts := helios_x64.CompilePipelineSpectreOptions(
        base: self.LivePipelineOptions(mode, resv.Index(), 0),
        spectre_index_mask: self.cfg.spectre_index_mask,
        data_cage_mask: env.s.c.DataMask(),
    )
    self.last_helios_data_cage_mask = opts.EffectiveDataCageMask()
    proto_cells := CollectAddInlineProtoCells(&sc, env, fn_index, &record, &callees)
    brand_sites := CollectLiveBrandSites(&sc, env, fn_index, &record, &callees)
    closures := CollectLiveClosures(&sc, &*env, &record, &callees)
    data_buffer_sites := CollectLiveDataBufferSites(&sc, &*env, fn_index, &record, &callees)
    saved_keyed := PrepareHeliosNewArrayKeyedHints(&sc, env, fn_index, &record, true)
    compile_realm_id := if env.realm.Id() != realm.InvalidRealmId { env.realm.Id() } else { u32(0) }
    opts.base.osr_entry = true
    art := if true {
        var src := BuildLiveLowSource(&sc, &*env, proto_cells, &record, &callees)
        src.host_fast = host_fast
        src.brand_sites = brand_sites
        src.closures = closures
        src.data_buffer_sites = data_buffer_sites
        src.wasm_inlines = wasm_hints.wasm_inlines
        cells := LiveRealmValidityCells(rlm: &*env.realm)
        sites := CollectBytecodeSites(&sc, &*env, fn_index, &record)
        if LiveEnablePea {
            pea := helios.ShapePeaLayout(shapes: env.ss)
            if mode == helios.PipelineMode.O2 {
                helios_x64.CompileInlineBytecodePipelineWithWasm(&sc, &input, helios.LowClusterLive.New(src),
                    &callees, cells, pea, some(env.ss), fn_index, loop_pc, opts, sites, compile_realm_id, wasm_hints.wasm_calls) else err {
                    RestoreHeliosKeyedHints(env, saved_keyed)
                    fail err
                }
            } else {
                helios_x64.CompileOsrBytecodePipelineWithWasm(&sc, &input, src, cells, pea, some(env.ss), fn_index, loop_pc, opts, sites, compile_realm_id, wasm_hints.wasm_calls) else err {
                    RestoreHeliosKeyedHints(env, saved_keyed)
                    fail err
                }
            }
        } else {
            pea := helios.PipelineNoPeaLayout(unused: 0)
            if mode == helios.PipelineMode.O2 {
                helios_x64.CompileInlineBytecodePipelineWithWasm(&sc, &input, helios.LowClusterLive.New(src),
                    &callees, cells, pea, some(env.ss), fn_index, loop_pc, opts, sites, compile_realm_id, wasm_hints.wasm_calls) else err {
                    RestoreHeliosKeyedHints(env, saved_keyed)
                    fail err
                }
            } else {
                helios_x64.CompileOsrBytecodePipelineWithWasm(&sc, &input, src, cells, pea, some(env.ss), fn_index, loop_pc, opts, sites, compile_realm_id, wasm_hints.wasm_calls) else err {
                    RestoreHeliosKeyedHints(env, saved_keyed)
                    fail err
                }
            }
        }
    } else {
        fail layout.CompileError.Internal()
    }
    RestoreHeliosKeyedHints(env, saved_keyed)
    try self.InstallHeliosArtifact(&sc, mut *env.code, mut *env.realm, fn_index, fn_name_buf, fn_name_len, img_ref, mode, resv, &art, protector.InvalidCellId, some(&*env.s.agent_cx), some(env.pk), 0, env.s.c.DataBase(), loop_pc)
    return self.fns[self.fns.Len() - 1].range.start
}

/// Callback type for compiling an explicit Helios IR graph over verified JS function `fn_index`.
export type LiveGraphBuildFn = fn(&Arena, mut helios_ir.Graph, u16, u16): layout.CompileError!void

/// Compiles an explicit Helios IR graph through `CompileGraphPipeline` (`O1` or `O2`) for verified
/// JS function `fn_index` and installs it with live `DepEntry` + `ExitSaveArea` + `ResumeBaseline`.
export LiveTierRuntime.TierUpAndInstallHeliosGraph(
    mut self,
    env: mut runtime.Env,
    fn_index: u32,
    mode: helios.PipelineMode,
    build: LiveGraphBuildFn,
    dep_cell: u32,
): layout.CompileError!u32 {
    s := self.StateMut() else { fail layout.CompileError.Internal() }
    return try s.TierUpAndInstallHeliosGraph(env, fn_index, mode, build, dep_cell, false)
}

LiveTierState.TierUpAndInstallHeliosGraph(
    mut self,
    env: mut runtime.Env,
    fn_index: u32,
    mode: helios.PipelineMode,
    build: LiveGraphBuildFn,
    dep_cell: u32,
    force_agent_owned: bool,
): layout.CompileError!u32 {
    if !IsJsJitSupported() || self.closed || self.IsDebugDisabled(fn_index) {
        fail helios_ir.UnsupportedError()
    }
    try self.EnsureReady(mut *env.code)
    fn_entry := env.code.GetFunction(fn_index) else {
        fail layout.CompileError.Verify()
    }
    if fn_entry.Kind() == trusted.CodeKindNative || fn_entry.Kind() == trusted.CodeKindFnWasm {
        fail layout.CompileError.Verify()
    }
    img := env.code.States().Verified(fn_index) else {
        fail layout.CompileError.Verify()
    }
    img_ref := img.Ref()
    var fn_name_buf: [64]u8 = [0; 64]
    fn_name_len := EtwResolveImageFnNameBuf(&env.s.Cells(), img.Bytes(), fn_index, mut fn_name_buf)
    resv := env.code.ReserveCodeObject(trusted.CodeKindHeliosFn) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = env.code.CancelCodeObjectReservation(resv) }
    // Graph nodes and compiler tables live for one compilation. Keep
    // them off the arena that owns installed code and shared metadata.
    var sc := self.a.Sub() else { fail layout.CompileError.Internal() }
    defer sc.Free()
    var g := helios_ir.Graph.New(&sc)
    try build(&sc, mut g, fn_entry.Arity(), fn_entry.Regs())
    owner_agent := try DetectGraphShapeOwner(&g, &*env, force_agent_owned)
    if owner_agent != 0 {
        if !self.code_gc.RegisterAgent(owner_agent, raw.Addr(raw.Of(&*env.s.agent_cx))) {
            fail layout.CompileError.Verify()
        }
    }
    empty := helios.ReprLedger.Empty()
    opts := helios_x64.CompilePipelineSpectreOptions(
        base: self.LivePipelineOptions(mode, resv.Index(), owner_agent),
        spectre_index_mask: self.cfg.spectre_index_mask,
        data_cage_mask: env.s.c.DataMask(),
    )
    self.last_helios_data_cage_mask = opts.EffectiveDataCageMask()
    env.s.agent_cx.code_table = Trunc[uint](env.code.TableBase())
    env.s.agent_cx.shape_table = Trunc[uint](env.ss.Table().TableBase())
    SyncMegaPropTable(mut *env.s.agent_cx, mut env.jobs.ray_ic)
    compile_realm_id := if env.realm.Id() != realm.InvalidRealmId { env.realm.Id() } else { u32(0) }
    art := try helios_x64.CompileGraphPipelineWithRealm(&sc, mut g, &empty, opts, compile_realm_id)
    try self.InstallHeliosArtifact(&sc, mut *env.code, mut *env.realm, fn_index, fn_name_buf, fn_name_len, img_ref, mode, resv, &art, dep_cell, some(&*env.s.agent_cx), some(env.pk), owner_agent, env.s.c.DataBase(), LiveNoLoopPc)
    return resv.Index()
}

LiveTierState.InstallHeliosArtifact(
    mut self,
    scratch: &Arena,
    code: mut trusted.CodeTable,
    rlm: mut realm.Realm,
    fn_index: u32,
    fn_name_buf: [64]u8,
    fn_name_len: u8,
    image: trusted.ImageRef,
    mode: helios.PipelineMode,
    resv: trusted.CodeObjectReservation,
    art: &helios_x64.CompiledPipelineCode,
    dep_cell: u32,
    cx_opt: ?&cx.Cx,
    pk_opt: ?trusted.AgentPoke,
    owner_agent: u32,
    data_cage_base: u64,
    osr_pc: u32,
): layout.CompileError!void {
    is_osr := osr_pc != LiveNoLoopPc
    cold := art.cold_unwind else {
        fail layout.CompileError.Verify()
    }
    if art.code_len <= 0 || art.code_len > art.bytes.Len() ||
        art.validate_return <= 0 || art.validate_return >= art.code_len ||
        art.smap_words.Len() < 11 || i64(art.alloc.FrameSlots()) > 0x0FFF_FFFF {
        fail layout.CompileError.Verify()
    }
    if art.exit_count > 0 {
        expected_save_off := layout.HeliosClosure - int(art.alloc.FrameSlots()) * layout.FrameWordBytes - helios.ExitSaveAreaBytes
        if art.exit_save_offset != expected_save_off {
            fail layout.CompileError.Verify()
        }
        if art.exit_return != 0 || art.resume_return != 0 {
            if art.exit_return <= 0 || art.exit_return >= art.code_len ||
                art.resume_return <= 0 || art.resume_return >= art.code_len {
                fail layout.CompileError.Verify()
            }
        }
    } else if art.exit_return != 0 || art.resume_return != 0 || art.exit_save_offset != 0 {
        fail layout.CompileError.Verify()
    }
    if self.closed || self.Space().IsNone() {
        fail layout.CompileError.Internal()
    }
    fn_kind := FunctionKindForPipelineMode(mode)
    if !CanInstallHeliosTarget(&*code, fn_index, fn_kind) ||
        !code.HasCodeObjectReservation(resv, trusted.CodeKindHeliosFn) ||
        resv.Index() > trusted.CodeIndexMask {
        fail layout.CompileError.Verify()
    }
    if owner_agent != 0 {
        c_own := cx_opt else { fail layout.CompileError.Verify() }
        p_own := pk_opt else { fail layout.CompileError.Verify() }
        if !p_own.Pairs(c_own) || c_own.agent_id != owner_agent ||
            AgentOverlaySlot(c_own, p_own, fn_index).IsNone() {
            fail layout.CompileError.Verify()
        }
    }
    prefix := FirstUnwindPrefixBytes
    rows_bytes := 2 * UnwRuntimeFunctionBytes
    page := Cast[int](vm.PageBytes)
    total := prefix + art.bytes.Len() + rows_bytes
    pages := (total + page - 1) / page
    win_len := pages * page
    if win_len > vm.CodeChunkBytes {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }

    // WriteChunkLockFree copies the relocated window. Neither that
    // temporary copy nor the relocation targets survive publication.
    var staging := scratch.Slice[u8](win_len) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    var targets := scratch.Slice[u64](art.relocs.Len()) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    nc := art.func.ConstCount()
    var pool := self.a.Slice[helios_ir.MachConst](nc) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    for i in 0..nc {
        pool[i] = art.func.ConstAt(Trunc[u32](i))
    }
    var eb := self.a.Slice[u8](art.exit_bytes.Len()) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    eb.CopyFrom(art.exit_bytes)

    // Preserve the REAL variable-length CT1.5 `StackMaps` produced by Helios (`O11`, `[B-7]`).
    if art.smap_words.Len() == 0 {
        fail layout.CompileError.Verify()
    }
    var smap_copy := self.a.Slice[u32](art.smap_words.Len()) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    smap_copy.CopyFrom(art.smap_words)

    // Pre-reserve container capacity before allocating pages or publishing code entries.
    self.owned_codes.Push(0) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    _ = self.owned_codes.Pop()
    if !self.code_gc.ReserveEntry() {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    if owner_agent != 0 {
        self.agent_overlays.Push(LiveOverlayBinding(agent_id: 0, fn_index: 0, code_index: 0, entry_addr: 0)) else {
            fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
        }
        _ = self.agent_overlays.Pop()
    }

    (chunk, page_off) := try self.AllocPages(code, pages)
    region := chunk.RegionChunk().Base()
    region_ray := self.RegionRayStart(region)
    region_native := self.RegionNativeStart(region)
    if region_ray == 0 || region_native == 0 {
        fail layout.CompileError(kind: layout.CompileErrorKind.CodeSpace)
    }
    region_len := Trunc[u32](vm.CodeRegionBytes)
    helios_start := chunk.Base() +% Trunc[u64](page_off + prefix)
    stubs := region +% Trunc[u64](InstallShimTableOffset)
    code_index := resv.Index()

    staging.Fill(InstPad)
    (mut staging[prefix..prefix + art.bytes.Len()]).CopyFrom(art.bytes)
    ic_stubs_addr := if self.ic_stubs_installed { u64(raw.Addr(raw.Of(&self.ic_stub_addrs[0]))) } else { u64(0) }
    for i, r in art.relocs {
        targets[i] = match r.kind {
            .Imm32CodeObject { u64(code_index) }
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
            .Abs64Cluster {
                if r.arg == helios_x64.HeliosClusterDataCage {
                    data_cage_base
                } else if r.arg == helios_x64.HeliosClusterIcStubs {
                    ic_stubs_addr
                } else {
                    h_addr := HeliosClusterHelperAddr(r.arg)
                    if h_addr == 0 {
                        fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
                    }
                    h_addr
                }
            }
            .CodeRel32 {
                // `[N-Promote-1]`: non-host fast-entry prologues are not yet emitted; fail closed.
                fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
            }
            _ { fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported) }
        }
    }
    reach := masm_x64.Reach(chunk: region, chunk_len: Trunc[u64](vm.CodeRegionBytes), far: false)
    try masm_x64.Relocate(mut staging[prefix..prefix + art.bytes.Len()], helios_start, art.relocs, targets[..], &reach)

    n := UnwRuntimeFunctionBytes
    rows_at := win_len - rows_bytes
    var unwind_at := rows_at
    var unwind_len := rows_bytes
    if Target.os == Os.Windows {
        (frame: uw_frame, row: uw_cold) := FirstUnwindChainedFrame(region_len, Trunc[u32](helios_start -% region),
            art.code_len, art.frame_unwind, cold) else {
            fail layout.CompileError.Verify()
        }
        (mut staging[..prefix]).CopyFrom(&uw_frame.prefix)
        (mut staging[rows_at..rows_at + n]).CopyFrom(uw_frame.prefix[..n])
        (mut staging[rows_at + n..win_len]).CopyFrom(&uw_cold)
    } else {
        // Linux `.eh_frame`: one rbp-based FDE covers the frame and its rbp-keeping cold tail.
        if art.code_len <= cold.limit_start {
            fail layout.CompileError.Verify()
        }
        unwind_len = EhWriteFrameTable(mut staging[..prefix], helios_start, art.code_len, art.frame_unwind) else {
            fail layout.CompileError.Verify()
        }
        unwind_at = 0
    }

    range := vm.CodeRange(
        start: helios_start,
        end: helios_start +% Trunc[u64](art.code_len),
        code_index: code_index,
        cluster_id: self.cfg.cluster_id,
    )
    exit_ret := if art.exit_return > 0 { helios_start +% Trunc[u64](art.exit_return) } else { u64(0) }
    resume_ret := if art.resume_return > 0 { helios_start +% Trunc[u64](art.resume_return) } else { u64(0) }
    // Materialize full realm validity-cell dependency list (`dep_cell` + all `!d.cluster` cells from `art.deps`).
    var dep_tmp := List[u32].New(self.a)
    if dep_cell != protector.InvalidCellId {
        dep_tmp.Push(dep_cell) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    }
    for d in art.deps {
        if !d.cluster && d.cell != helios.BuildNoCell && d.cell != protector.InvalidCellId {
            var dup := false
            for existing in dep_tmp.Items() {
                if existing == d.cell {
                    dup = true
                    break
                }
            }
            if !dup {
                dep_tmp.Push(d.cell) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
            }
        }
    }
    dep_cells := dep_tmp.Done()[..]

    var indices := self.a.Slice[u32](if art.inline_functions.Len() == 0 { 1 } else { art.inline_functions.Len() }) else { fail helios_ir.LimitError() }
    if art.inline_functions.Len() > 0 {
        if art.inline_functions[0] != fn_index { fail layout.CompileError.Verify() }
        indices.CopyFrom(art.inline_functions)
    } else {
        indices[0] = fn_index
    }
    rec := LiveHeliosFn(
        inline_functions: indices[..],
        fn_index: fn_index,
        fn_kind: fn_kind,
        code_index: range.code_index,
        owner_agent: owner_agent,
        mode: mode,
        range: range,
        smap_words: smap_copy[..],
        stack_bytes: Trunc[u64](art.frame_unwind.stack_bytes),
        validate_return: helios_start +% Trunc[u64](art.validate_return),
        exit_return: exit_ret,
        resume_return: resume_ret,
        dep_cell: dep_cell,
        dep_cells: dep_cells,
        is_osr: is_osr,
        exit_count: 0, learned_guard: false,
        exit_save_offset: art.exit_save_offset,
        image: image,
        exit_bytes: eb[..],
        constants: pool[..],
        spill_words: art.alloc.FrameSlots(),
        pipeline_work: art.pipeline_work,
        fn_name: fn_name_buf,
        fn_name_len: fn_name_len,
        retired: false,
        freed: false,
    )
    // Reserve fns capacity before publishing unwind/code entries.
    self.fns.Push(rec) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    _ = self.fns.Pop()

    try self.WriteChunkLockFree(chunk, page_off, staging[..], prefix, art.bytes.Len(), unwind_at, unwind_len)

    rlm.EnsureCodeDepCommitted(range.code_index) else {
        fail layout.CompileError.Internal()
    }

    if !code.PublishReservedCodeObject(resv, helios_start) {
        fail layout.CompileError.Internal()
    }
    ranges := [range]
    sp_p := self.Space() else {
        _ = code.FreeEntry(range.code_index)
        fail layout.CompileError.Internal()
    }
    sp_p.Inst().PublishRanges(&ranges) else err {
        _ = code.FreeEntry(range.code_index)
        fail err
    }
    fn_name := str.From(fn_name_buf[0..Cast[int](fn_name_len)]) else { "oct:helios" }
    EtwEmitMethodEvent(
        self.etw_sink,
        self.etw_ctx,
        EtwMethodEventKind.Load,
        range.start,
        Trunc[u32](range.end -% range.start),
        range.code_index,
        fn_index,
        fn_kind,
        fn_name,
    )
    if owner_agent != 0 {
        c_own := cx_opt else {
            EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Unload, range.start, Trunc[u32](range.end -% range.start), range.code_index, fn_index, fn_kind, fn_name)
            _ = code.FreeEntry(range.code_index)
            fail layout.CompileError.Verify()
        }
        p_own := pk_opt else {
            EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Unload, range.start, Trunc[u32](range.end -% range.start), range.code_index, fn_index, fn_kind, fn_name)
            _ = code.FreeEntry(range.code_index)
            fail layout.CompileError.Verify()
        }
        if !AgentOverlayWrite(c_own, p_own, fn_index, helios_start) {
            EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Unload, range.start, Trunc[u32](range.end -% range.start), range.code_index, fn_index, fn_kind, fn_name)
            _ = code.FreeEntry(range.code_index)
            fail layout.CompileError.Internal()
        }
        if !self.code_gc.RegisterCode(range.code_index, fn_index, helios_start, owner_agent) {
            EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Unload, range.start, Trunc[u32](range.end -% range.start), range.code_index, fn_index, fn_kind, fn_name)
            _ = AgentOverlayWrite(c_own, p_own, fn_index, 0)
            _ = code.FreeEntry(range.code_index)
            fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
        }
        self.RecordOverlayBinding(owner_agent, fn_index, range.code_index, helios_start) else err {
            EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Unload, range.start, Trunc[u32](range.end -% range.start), range.code_index, fn_index, fn_kind, fn_name)
            _ = self.code_gc.RetireCode(range.code_index)
            _ = AgentOverlayWrite(c_own, p_own, fn_index, 0)
            _ = code.FreeEntry(range.code_index)
            fail err
        }
        for fi in 0..self.fns.Len() {
            if self.fns[fi].owner_agent == owner_agent && self.fns[fi].fn_index == fn_index && self.fns[fi].code_index != range.code_index {
                self.RetireFnIndex(fi)
            }
        }
    } else if is_osr {
        // Helios OSR entry: publish into the lock-free OSR slot keyed by `osr_pc` without replacing the Ray/Glint function entry!
        self.PublishOsrEntryAt(fn_index, range.code_index, helios_start, osr_pc)
        if !self.code_gc.RegisterCode(range.code_index, fn_index, helios_start, 0) {
            self.ClearOsrEntry(fn_index)
            EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Unload, range.start, Trunc[u32](range.end -% range.start), range.code_index, fn_index, fn_kind, fn_name)
            _ = code.FreeEntry(range.code_index)
            fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
        }
    } else {
        InstallFunctionEntry(code, fn_index, fn_kind, range.code_index) else err {
            EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Unload, range.start, Trunc[u32](range.end -% range.start), range.code_index, fn_index, fn_kind, fn_name)
            _ = code.FreeEntry(range.code_index)
            fail err
        }
        // `[B-3]`: clear any stale Glint OSR slot and retire prior Glint code for `fn_index` now that cluster tier is Helios,
        // preserving any live Helios OSR entry installed alongside this function entry (`U1`).
        cur_osr := self.LookupOsrEntryLockFree(fn_index)
        for gi in 0..self.glint_fns.Len() {
            if self.glint_fns[gi].fn_index == fn_index && !self.glint_fns[gi].retired {
                if cur_osr.code_index == self.glint_fns[gi].code_index {
                    self.ClearOsrEntry(fn_index)
                }
                self.glint_fns[gi].retired = true
                self.MarkCodeRetired(self.glint_fns[gi].code_index)
            }
        }
        if !self.code_gc.RegisterCode(range.code_index, fn_index, helios_start, 0) {
            EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Unload, range.start, Trunc[u32](range.end -% range.start), range.code_index, fn_index, fn_kind, fn_name)
            _ = code.FreeEntry(range.code_index)
            fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
        }
    }
    // Capacity pre-reserved above; list/unwind appends succeed cleanly.
    self.owned_codes.Push(range.code_index) else {
        EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Unload, range.start, Trunc[u32](range.end -% range.start), range.code_index, fn_index, fn_kind, fn_name)
        _ = code.FreeEntry(range.code_index)
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    self.fns.Push(rec) else {
        EtwEmitMethodEvent(self.etw_sink, self.etw_ctx, EtwMethodEventKind.Unload, range.start, Trunc[u32](range.end -% range.start), range.code_index, fn_index, fn_kind, fn_name)
        _ = self.owned_codes.Pop()
        _ = code.FreeEntry(range.code_index)
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
}

// The implicit finally block emitted by the synchronous for-of and
// destructuring lowerings only closes a live iterator and rethrows.
// More complex user handlers can contain completion switches, eval
// and suspend edges that are outside the scope of this lowering.
HeliosIteratorHandlers(rec: &lumen.CodeRecord): bool {
    code := rec.code.Items()
    for h in rec.handlers.Items() {
        if h.kind != lumen.HandlerKind.Finally { return false }
        pending := lumen.DecodeInstruction(code, h.handler_pc) else { return false }
        skip := lumen.DecodeInstruction(code, pending.pc +% pending.len) else { return false }
        close := lumen.DecodeInstruction(code, skip.pc +% skip.len) else { return false }
        raise := lumen.DecodeInstruction(code, close.pc +% close.len) else { return false }
        if pending.op != ops.Op.GetPending || skip.op != ops.Op.JmpTrue ||
            close.op != ops.Op.IterCloseQuiet || raise.op != ops.Op.ReThrow ||
            skip.pc +% Trunc[u32](skip.operands[1].val) != raise.pc ||
            skip.operands[0].val != close.operands[0].val + 2 ||
            pending.operands[1].val != raise.operands[0].val {
            return false
        }
    }
    return true
}
