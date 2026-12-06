// Why: Live Tier 2 execution needs ledger-guided Helios O1/O2 bytecode and IR-graph compilation, OSR entry publication, and overlay installation.
// What: LiveGraphBuildFn, TierUpAndInstallHelios, TierUpAndInstallHeliosOsr, TierUpAndInstallHeliosGraph, and feedback/source adapters.
// How: Hydrates site feedback profiles from the cluster deopt ledger, skips functions with implicit parent-frame ops, installs blinded code into fresh pages, and routes agent-local shapes to overlays.

import helios
import helios_ir
import helios_x64
import layout
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cx
import oct_heap.trusted
import oct_object.protector
import oct_object.realm
import oct_object.shape
import oct_platform.vm
import masm
import masm_x64
import std.raw
import tier

// Live realm `ValidityCells` adapter reading `realm.Realm.IsAssumptionValid`.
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

// Empty `InlineCallees` adapter for live compiles without pre-materialized callee profiles.
struct LiveNoCallees {
    unused: u8
}

impl helios.InlineCallees for LiveNoCallees {
    Callee(&self, fn_index: u32): ?helios.InlineCallee from self {
        _ = fn_index
        return none
    }
}

// Builds a live `LowClusterSource` wired to the active realm, `ShapeSpace`, `RayIcCache`,
// `global_dict`, and `script_scope`.
BuildLiveLowSource(env: &runtime.Env): helios.LowClusterSource from env {
    var src := helios.LowClusterSource.Empty()
    src.realm_id = env.realm.Id()
    src.shapes = some(env.ss)
    src.ray_ic = some(&env.jobs.ray_ic)
    src.global_dict = some(env.realm.GlobalObject().Dict())
    src.script_scope = some(env.realm.GlobalObject().ScriptScope())
    return src
}

// Collects non-configurable, writable, non-accessor `Mutable` `SetGlobal` sites for Helios inline fast-path emission.
CollectMutableGlobalSets(a: &Arena, env: &runtime.Env, rec: &lumen.CodeRecord): []helios_x64.PipeGlobalSetFast from a {
    var out := List[helios_x64.PipeGlobalSetFast].New(a)
    realm_addr := u64(env.s.agent_cx.realm)
    if realm_addr == 0 {
        return out.Done()[..]
    }
    gd := env.realm.GlobalObject().Dict()
    sc := env.realm.GlobalObject().ScriptScope()
    set_op := u32(ops.OpCode(ops.Op.SetGlobal))
    code_bytes := rec.code.Items()
    var pc: u32 = 0
    for Cast[int](pc) < code_bytes.Len() {
        ins := lumen.DecodeInstruction(code_bytes, pc) else { break }
        next_pc := pc +% ins.len
        if ins.op == ops.Op.SetGlobal && ins.operand_count == 3 {
            ci := ins.operands[0].val
            if ci >= 0 && ci < i64(rec.consts.Len()) {
                if ent := rec.consts.Get(Trunc[u32](ci)) {
                    if ent.tag == lumen.ConstTag.Atom && ent.u32_a != 0 {
                        key_atom := ent.u32_a
                        if sc.Lookup(key_atom).IsNone() {
                            if found := gd.Lookup(key_atom) {
                                c := found.cell
                                non_cfg := (c.attrs & shape.AttrConfigurable) == 0
                                writable := (c.attrs & shape.AttrWritable) != 0
                                accessor := (c.attrs & shape.AttrAccessor) != 0
                                if c.state == protector.GlobalCellState.Mutable && non_cfg && writable && !accessor && !c.deleted {
                                    out.Push(helios_x64.PipeGlobalSetFast(
                                        op_code: set_op,
                                        ins_pc: pc,
                                        next_pc: next_pc,
                                        slot: found.slot,
                                        key_atom: key_atom,
                                        realm_addr: realm_addr,
                                    )) else { break }
                                }
                            }
                        }
                    }
                }
            }
        }
        if ins.len == 0 {
            break
        }
        pc = next_pc
    }
    return out.Done()[..]
}

// Builds ledger-aware `SiteProfile`s for `fn_index`: consults `ledger.ReadWord(fn_index, pc)`,
// `rec.consts` (`ConstTag.Double`), and per-slot `SlotKind` so float/string/object/IC sites never enter
// permanent `FbInt32` deopt storms while pure integer kernels keep full unboxed Int32 speed!
PrepareHeliosProfiles(a: &Arena, code: &trusted.CodeTable, ledger: &tier.ClusterLedger, fn_index: u32,
    profiles: []helios.SiteProfile): layout.CompileError!(img: trusted.ImageRef, profs: []helios.SiteProfile) from a {
    fn_entry := code.GetFunction(fn_index) else {
        fail layout.CompileError.Verify()
    }
    if fn_entry.Kind() == trusted.CodeKindNative || fn_entry.Kind() == trusted.CodeKindFnWasm {
        fail layout.CompileError.Verify()
    }
    img := code.States().Verified(fn_index) else {
        fail layout.CompileError.Verify()
    }
    img_ref := img.Ref()
    if profiles.Len() > 0 {
        var copy := a.Slice[helios.SiteProfile](profiles.Len()) else {
            fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
        }
        for i, sp in profiles {
            copy[i] = sp
        }
        return (img: img_ref, profs: copy[..])
    }
    rec := lumen.ReadImage(a, img.Bytes()) else {
        fail layout.CompileError.Verify()
    }
    nslots := if rec.slots.Len() == 0 { 1 } else { rec.slots.Len() }
    var p := a.Slice[helios.SiteProfile](nslots) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    var has_double_const := false
    for ci in 0..rec.consts.Len() {
        if ent := rec.consts.Get(Trunc[u32](ci)) {
            if ent.tag == lumen.ConstTag.Double {
                has_double_const = true
                break
            }
        }
    }
    for i in 0..nslots {
        var sp := helios.BuildEmptyProfile()
        if i < rec.slots.Len() {
            sp.types = match rec.slots[i] {
                .Loop { sem.FbNone }
                .Arith | .Compare { if has_double_const { sem.FbInt32 | sem.FbDouble } else { sem.FbInt32 } }
                _ { sem.FbAny }
            }
        } else {
            sp.types = sem.FbAny
        }
        p[i] = sp
    }
    // Hydrate exact per-site ledger bits and widen feedback types for any site that previously deopted.
    int_fail_mask := helios.BuildLedgerBit(helios_ir.CheckKind.Int32) |
        helios.BuildLedgerBit(helios_ir.CheckKind.NoOverflow) |
        helios.BuildLedgerBit(helios_ir.CheckKind.NotMinusZero)
    any_fail_mask := helios.BuildLedgerBit(helios_ir.CheckKind.Number) |
        helios.BuildLedgerBit(helios_ir.CheckKind.CaseMiss) |
        helios.BuildLedgerBit(helios_ir.CheckKind.String) |
        helios.BuildLedgerBit(helios_ir.CheckKind.Object)
    code_bytes := rec.code.Items()
    var pc: u32 = 0
    for Cast[int](pc) < code_bytes.Len() {
        ins := lumen.DecodeInstruction(code_bytes, pc) else { break }
        for oi in 0..int(ins.operand_count) {
            if ins.operands[oi].kind != sem.OperandKind.Slot {
                continue
            }
            slot := int(ins.operands[oi].val)
            if slot < 0 || slot >= p.Len() || slot >= rec.slots.Len() {
                continue
            }
            led := ledger.ReadWord(fn_index, pc)
            p[slot].ledger = p[slot].ledger | led
            sk := rec.slots[slot]
            if sk == sem.SlotKind.Arith || sk == sem.SlotKind.Compare {
                if (p[slot].ledger & any_fail_mask) != 0 {
                    p[slot].types = sem.FbInt32 | sem.FbDouble | sem.FbString | sem.FbAny
                } else if (p[slot].ledger & int_fail_mask) != 0 || has_double_const || ins.op == ops.Op.Div {
                    p[slot].types = sem.FbInt32 | sem.FbDouble
                } else {
                    p[slot].types = sem.FbInt32
                }
            }
        }
        if ins.len == 0 {
            break
        }
        pc = pc +% Trunc[u32](ins.len)
    }
    return (img: img_ref, profs: p[..])
}

// Returns true when `rec` (at or after `start_pc`) contains an opcode that implicitly reads or writes
// parent-frame Lumen registers outside its decoded operand list (e.g. `CreateClosure` capturing
// `ParentReg`/`ParentCell`, `CreateClass`, `GetSuper*`/`SetSuper*`, `CallEval*`, multi-reg iterator/for-in/
// disposable/copy-data-props ops). Such functions stay on Glint (which maintains a full Lumen frame).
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
                                if ent.tag == lumen.ConstTag.Function {
                                    if child_img := code.States().Verified(ent.u32_a) {
                                        cb := child_img.Bytes()
                                        ncap := lumen.ImageCaptureCount(cb)
                                        needs_parent = false
                                        for j in 0..ncap {
                                            if d := lumen.ImageCapture(cb, j) {
                                                if d.src_kind == lumen.CaptureSrc.ParentReg || d.src_kind == lumen.CaptureSrc.ParentCell {
                                                    needs_parent = true
                                                    break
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
                    needs_parent
                }
                ops.Op.CreateClass | ops.Op.CreateSharedStruct |
                    ops.Op.GetSuper | ops.Op.SetSuper | ops.Op.GetSuperKeyed | ops.Op.SetSuperKeyed |
                    ops.Op.SuperCall | ops.Op.SuperCallSpread |
                    ops.Op.CallEval | ops.Op.CallEvalSpread |
                    ops.Op.GetIterator | ops.Op.GetAsyncIterator | ops.Op.IterNext | ops.Op.IterClose | ops.Op.IterCloseQuiet |
                    ops.Op.ForInPrepare | ops.Op.ForInNext |
                    ops.Op.SpreadInto | ops.Op.CopyDataProps | ops.Op.AddDisposable | ops.Op.DisposeResources |
                    ops.Op.Yield | ops.Op.Await | ops.Op.GenStart | ops.Op.AsyncReturn | ops.Op.AsyncThrow |
                    ops.Op.WithBaseObject { true }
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
        abi: helios_ir.Abi.Win64,
        features: self.cfg.features,
        code_index: code_index,
        owner_agent: owner_agent,
        step_budget: if self.cfg.step_budget > 0 { self.cfg.step_budget } else { helios.DefaultStepBudget },
        default_entry: true,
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
        if !helios_ir.IsLiveNode(g, nid) || g.Op(nid) != helios_ir.Op.CheckShape {
            continue
        }
        shapes := g.ExtraRun(g.NodeAt(nid).imm)
        for sid in shapes {
            rec := env.ss.GetShape(sid)
            if rec.owner != 0 {
                if found_owner != 0 && found_owner != rec.owner {
                    fail layout.CompileError.Verify()
                }
                found_owner = rec.owner
            }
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
    if Target.os != Os.Windows || Target.arch != Arch.X64 || self.closed || self.IsDebugDisabled(fn_index) {
        fail helios_ir.UnsupportedError()
    }
    try self.EnsureReady(mut *env.code)
    if !self.ic_stubs_installed {
        self.InstallCoreIcStubs(mut *env.code)
    }
    env.s.agent_cx.code_table = Trunc[uint](env.code.TableBase())
    env.s.agent_cx.shape_table = Trunc[uint](env.ss.Table().TableBase())
    (img: img_ref, profs: prof_buf) := try PrepareHeliosProfiles(self.a, &*env.code, &self.ledger, fn_index, profiles)
    resv := env.code.ReserveCodeObject(trusted.CodeKindHeliosFn) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = env.code.CancelCodeObjectReservation(resv) }

    record := try ReadVerifiedHeliosRecord(self.a, &*env.code, fn_index)
    is_sync := match record.kind {
        .Normal | .Arrow | .Method | .Getter | .Setter | .BaseCtor | .DerivedCtor | .FieldInit | .StaticBlock | .Script | .Eval { true }
        _ { false }
    }
    if !is_sync || record.suspends.Len() != 0 || record.handlers.Len() != 0 ||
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
    input := helios.CompileInput(rec: &record, profiles: prof_buf)
    opts := helios_x64.CompilePipelineSpectreOptions(
        base: self.LivePipelineOptions(mode, resv.Index(), 0),
        spectre_index_mask: self.cfg.spectre_index_mask,
    )
    src := BuildLiveLowSource(&*env)
    cells := LiveRealmValidityCells(rlm: &*env.realm)
    callees := LiveNoCallees(unused: 0)
    // Disable live PEA RematObject emission until ReconstructExitFrame materializes `d.nobjects > 0`.
    pea := helios.PipelineNoPeaLayout(unused: 0)
    gsets := CollectMutableGlobalSets(self.a, &*env, &record)
    art := try helios_x64.CompileInlineBytecodePipelineWithGlobals(
        self.a, &input, helios.LowClusterLive.New(src), &callees, cells, pea, fn_index, 0, opts, gsets,
    )
    try self.InstallHeliosArtifact(mut *env.code, mut *env.realm, fn_index, fn_name_buf, fn_name_len, img_ref, mode, resv, &art, dep_cell, some(&*env.s.agent_cx), some(env.pk), 0, env.s.c.DataBase(), LiveNoLoopPc)
    return resv.Index()
}

/// Compiles verified JS function `fn_index` from loop header `loop_pc` via Helios OSR (`O1`/`O2`) and
/// publishes its live OSR entry so hot top-level scripts and loops enter Helios directly.
LiveTierState.TierUpAndInstallHeliosOsr(
    mut self,
    env: mut runtime.Env,
    fn_index: u32,
    loop_pc: u32,
    mode: helios.PipelineMode,
): layout.CompileError!u64 {
    if Target.os != Os.Windows || Target.arch != Arch.X64 || self.closed || env.code.IsPrepared() || self.IsDebugDisabled(fn_index) {
        fail helios_ir.UnsupportedError()
    }
    try self.EnsureReady(mut *env.code)
    if !self.ic_stubs_installed {
        self.InstallCoreIcStubs(mut *env.code)
    }
    env.s.agent_cx.code_table = Trunc[uint](env.code.TableBase())
    env.s.agent_cx.shape_table = Trunc[uint](env.ss.Table().TableBase())
    empty_p: [0]helios.SiteProfile = []
    (img: img_ref, profs: prof_buf) := try PrepareHeliosProfiles(self.a, &*env.code, &self.ledger, fn_index, empty_p[..])
    record := try ReadVerifiedHeliosRecord(self.a, &*env.code, fn_index)
    is_sync := match record.kind {
        .Normal | .Arrow | .Method | .Getter | .Setter | .BaseCtor | .DerivedCtor | .FieldInit | .StaticBlock | .Script | .Eval { true }
        _ { false }
    }
    if !is_sync || record.suspends.Len() != 0 || record.handlers.Len() != 0 ||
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
    input := helios.CompileInput(rec: &record, profiles: prof_buf)
    opts := helios_x64.CompilePipelineSpectreOptions(
        base: self.LivePipelineOptions(mode, resv.Index(), 0),
        spectre_index_mask: self.cfg.spectre_index_mask,
    )
    src := BuildLiveLowSource(&*env)
    cells := LiveRealmValidityCells(rlm: &*env.realm)
    // Disable live PEA RematObject emission until ReconstructExitFrame materializes `d.nobjects > 0`.
    pea := helios.PipelineNoPeaLayout(unused: 0)
    gsets := CollectMutableGlobalSets(self.a, &*env, &record)
    art := try helios_x64.CompileOsrBytecodePipelineWithGlobals(
        self.a, &input, src, cells, pea, fn_index, loop_pc, opts, gsets,
    )
    try self.InstallHeliosArtifact(mut *env.code, mut *env.realm, fn_index, fn_name_buf, fn_name_len, img_ref, mode, resv, &art, protector.InvalidCellId, some(&*env.s.agent_cx), some(env.pk), 0, env.s.c.DataBase(), loop_pc)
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
    if Target.os != Os.Windows || Target.arch != Arch.X64 || self.closed || self.IsDebugDisabled(fn_index) {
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
    var g := helios_ir.Graph.New(self.a)
    try build(self.a, mut g, fn_entry.Arity(), fn_entry.Regs())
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
    )
    env.s.agent_cx.code_table = Trunc[uint](env.code.TableBase())
    env.s.agent_cx.shape_table = Trunc[uint](env.ss.Table().TableBase())
    art := try helios_x64.CompileGraphPipelineWithSpectre(self.a, mut g, &empty, opts)
    try self.InstallHeliosArtifact(mut *env.code, mut *env.realm, fn_index, fn_name_buf, fn_name_len, img_ref, mode, resv, &art, dep_cell, some(&*env.s.agent_cx), some(env.pk), owner_agent, env.s.c.DataBase(), LiveNoLoopPc)
    return resv.Index()
}

LiveTierState.InstallHeliosArtifact(
    mut self,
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

    var staging := self.a.Slice[u8](win_len) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    var targets := self.a.Slice[u64](art.relocs.Len()) else {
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

    // Preserve the variable-length `StackMaps` produced by Helios.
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
                // Non-host fast-entry prologues are not yet emitted; fail closed.
                fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
            }
            _ { fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported) }
        }
    }
    reach := masm_x64.Reach(chunk: region, chunk_len: Trunc[u64](vm.CodeRegionBytes), far: false)
    try masm_x64.Relocate(mut staging[prefix..prefix + art.bytes.Len()], helios_start, art.relocs, targets[..], &reach)

    (frame: uw_frame, row: uw_cold) := FirstUnwindChainedFrame(region_len, Trunc[u32](helios_start -% region),
        art.code_len, art.frame_unwind, cold) else {
        fail layout.CompileError.Verify()
    }
    (mut staging[..prefix]).CopyFrom(uw_frame.prefix[..])
    n := UnwRuntimeFunctionBytes
    rows_at := win_len - rows_bytes
    (mut staging[rows_at..rows_at + n]).CopyFrom(uw_frame.prefix[..n])
    (mut staging[rows_at + n..win_len]).CopyFrom(uw_cold[..])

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

    rec := LiveHeliosFn(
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
        exit_count: 0,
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

    if Target.os != Os.Windows {
        fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
    }
    try self.WriteChunkLockFree(chunk, page_off, staging[..], prefix, art.bytes.Len(), rows_at, 2 * UnwRuntimeFunctionBytes)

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
    sp_p.inst.PublishRanges(ranges[..]) else err {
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
        // Clear any stale Glint OSR slot and retire prior Glint code for `fn_index` now that cluster tier is Helios.
        self.ClearOsrEntry(fn_index)
        for gi in 0..self.glint_fns.Len() {
            if self.glint_fns[gi].fn_index == fn_index && !self.glint_fns[gi].retired {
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
