// Live Helios profile hydration, public-atom collection, and fast-SetGlobal / O(1) ins_pc metadata (`O12B`).

import front_wasm = oct_front.wasm
import helios
import helios_ir
import helios_x64
import layout
import oct_exec.ic
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.protector
import oct_object.realm
import oct_object.shape
import oct_object.string
import std.raw
import tier
import wasm_jit = wasm

AppendPublicAtomsFrom(out: mut List[helios.LowPublicAtom], cl: &string.Cells, rec: &lumen.CodeRecord) {
    for ci in 0..rec.consts.Len() {
        ent := rec.consts.Get(Trunc[u32](ci)) else { continue }
        if ent.tag != lumen.ConstTag.Atom || ent.u32_a == 0 || ent.u32_a == runtime.NoAtom {
            continue
        }
        atom := ent.u32_a
        if (cl.Gc(atom) & cage.GcPublic) == 0 {
            continue
        }
        var dup := false
        for prev in out.Items() {
            if prev.atom_id == atom {
                dup = true
                break
            }
        }
        if !dup {
            out.Push(helios.LowPublicAtom(atom_id: atom, public_index: atom)) else { break }
        }
    }
}

// Collects verified J5-admissible public interned string atoms referenced by `rec` and inlined callees (`LdConst` fast path).
CollectPublicAtoms(a: &Arena, env: &runtime.Env, rec: &lumen.CodeRecord, callees: &LiveCallees): []helios.LowPublicAtom from a {
    var out := List[helios.LowPublicAtom].New(a)
    cl := env.s.Cells()
    AppendPublicAtomsFrom(mut out, &cl, rec)
    for t in &callees.targets {
        AppendPublicAtomsFrom(mut out, &cl, &t.rec)
    }
    return out.Done()[..]
}

// Appends realm VC2/VC3 prototype-chain validity cells for warm `PropKindAddInline` `SetNamed` sites in `rec`.
AppendAddInlineProtoCellsFrom(
    out: mut List[helios.LowProtoCell],
    env: mut runtime.Env,
    fn_index: u32,
    rec: &lumen.CodeRecord,
    cached_vc: mut u32,
) {
    nsites := env.jobs.ray_ic.props.Len()
    if nsites == 0 {
        return
    }
    rid := env.realm.Id()
    pver := env.realm.ProtoVersion()
    mask := Trunc[u32](nsites - 1)
    code_bytes := rec.code.Items()
    var pc: u32 = 0
    for Cast[int](pc) < code_bytes.Len() {
        ins := lumen.DecodeInstruction(code_bytes, pc) else { break }
        if ins.op == ops.Op.SetNamed && ins.operand_count == 4 && ins.operands[1].val >= 0 {
            if cent := rec.consts.Get(Trunc[u32](ins.operands[1].val)) {
                if cent.tag == lumen.ConstTag.Atom && cent.u32_a != 0 {
                    key_atom := cent.u32_a
                    slot := ic.SiteSlot(fn_index, pc, mask)
                    if slot >= 0 && slot < nsites {
                        site := env.jobs.ray_ic.props.Items()[slot]
                        if site.fn_index == fn_index && site.pc == pc && site.key_atom == key_atom &&
                            site.realm_id == rid && !site.megamorphic {
                            k_opt := match prop.AtomPropertyKey(env.s.Cells(), key_atom) {
                                .Named(k) { some(k) }
                                .Index(i: _) { none }
                            }
                            if k := k_opt {
                                for i in 0..Cast[int](site.count) {
                                    ent := env.jobs.ray_ic.props.Items()[slot].entries[i]
                                    if ent.kind != ic.PropKindAddInline || ent.proto_version != pver || ent.shape_id == 0 {
                                        continue
                                    }
                                    // Walk the live prototype chain from `ent.shape_id`, verify `key_atom` is still absent
                                    // on every hop, and lazily promote each prototype to `ShapeFlagIsPrototype` (VC3) ONLY
                                    // here at Helios compile time (never on cold Ray scripts) so any future prototype mutation
                                    // fires `env.realm.InvalidateProtoChain` without leaking shapes in warm clusters.
                                    var cur_rec := env.ss.GetShape(ent.shape_id)
                                    subspace := env.realm.Subspace()
                                    if !cur_rec.IsValid() || cur_rec.realm_subspace != subspace {
                                        continue
                                    }
                                    var chain_ok := true
                                    var promoted_shapes := ent.proto_shapes
                                    var hop: int = 0
                                    for {
                                        p := env.realm.ResolveShapePrototype(&cur_rec, &*env.realm) else {
                                            chain_ok = false
                                            break
                                        }
                                        if word.IsNull(p) {
                                            if hop != Cast[int](ent.chain_len) {
                                                chain_ok = false
                                            }
                                            break
                                        }
                                        if !word.IsObject(p) || hop >= Cast[int](ent.chain_len) || hop >= ic.MaxRayProtoHops {
                                            chain_ok = false
                                            break
                                        }
                                        p_idx := word.RefIndex(p)
                                        c2 := env.s.Cells()
                                        if !runtime.HasValidRayHeader(c2.bt, p_idx) {
                                            chain_ok = false
                                            break
                                        }
                                        var p_sid := c2.bt.CellLoadShapeId(c2.c, p_idx, cage.ObjectHeaderBytes)
                                        var p_rec := env.ss.GetShape(p_sid)
                                        if !runtime.IsPlainAddInlineProtoShape(&p_rec, subspace) ||
                                            (p_rec.instance_type == shape.InstanceArray && key_atom == env.names.length) ||
                                            env.ss.LookupOwn(p_sid, &p_rec, k.Index(), k.hash).found.IsSome() {
                                            chain_ok = false
                                            break
                                        }
                                        if (p_rec.flags & shape.ShapeFlagIsPrototype) == 0 {
                                            proto_sid := env.ss.PrototypeShape(env.agent, p_sid) else {
                                                chain_ok = false
                                                break
                                            }
                                            if !env.s.bt.CellStoreShapeId(env.s.c, p_idx, cage.ObjectHeaderBytes, proto_sid) {
                                                chain_ok = false
                                                break
                                            }
                                            p_sid = proto_sid
                                            p_rec = env.ss.GetShape(p_sid)
                                        }
                                        promoted_shapes[hop] = p_sid
                                        hop = hop + 1
                                        cur_rec = p_rec
                                    }
                                    if !chain_ok {
                                        continue
                                    }
                                    env.jobs.ray_ic.props.ItemsMut()[slot].entries[i].proto_shapes = promoted_shapes
                                    if *cached_vc == protector.InvalidCellId {
                                        if vc := env.realm.EnsureProtoChainCell() {
                                            *cached_vc = vc
                                        } else {
                                            return
                                        }
                                    }
                                    var dup := false
                                    for prev in out.Items() {
                                        if prev.shape_id == ent.shape_id && prev.key_atom == key_atom {
                                            dup = true
                                            break
                                        }
                                    }
                                    if !dup {
                                        out.Push(helios.LowProtoCell(
                                            shape_id: ent.shape_id,
                                            key_atom: key_atom,
                                            validity_cell: *cached_vc,
                                        )) else { return }
                                    }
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
        pc = pc +% Trunc[u32](ins.len)
    }
}

// Collects live realm VC2/VC3 prototype-chain validity cells for `PropKindAddInline` sites across `rec` and `callees`.
CollectAddInlineProtoCells(a: &Arena, env: mut runtime.Env, fn_index: u32, rec: &lumen.CodeRecord, callees: &LiveCallees): []helios.LowProtoCell from a {
    var out := List[helios.LowProtoCell].New(a)
    var cached_vc: u32 = protector.InvalidCellId
    AppendAddInlineProtoCellsFrom(mut out, env, fn_index, rec, mut cached_vc)
    for t in &callees.targets {
        AppendAddInlineProtoCellsFrom(mut out, env, t.index, &t.rec, mut cached_vc)
    }
    return out.Done()[..]
}

// Saved `RayIcCache.keyed` slot overridden temporarily during Helios compilation (`V2`).
struct KeyedSiteSaved {
    slot: int
    site: ic.KeyedIcSite
}

// Temporarily aligns `RayIcCache.keyed` `elem_kind` hints for `GetKeyed`/`SetKeyed` sites whose receiver
// register comes from a small `Op.NewArrayFromRun` (`count <= 16`) in the same function:
//   - Helios function entries (`!is_osr`) execute `LowEmitNewArrayFromRun` -> `Op.AllocArray(KindPackedAny)`,
//     so specializing `GetKeyed`/`SetKeyed` on `KindPackedAny` avoids a guaranteed Call #2 `CheckElementsKind`
//     deopt when Ray originally populated `KindPackedInt32`/`KindPackedRef32`.
//   - Helios OSR entries (`is_osr`) enter a Ray-created array; if a prior Helios exit mixed `KindPackedAny` into
//     `site.entries`, prefer the non-`KindPackedAny` Ray entry so OSR stays monomorphic.
// Fully sound: Helios still emits full runtime `CheckShape` + `CheckElementsKind` guards, and the original
// `RayIcCache.keyed` slots are unconditionally restored immediately after compilation.
PrepareHeliosNewArrayKeyedHints(
    a: &Arena,
    env: mut runtime.Env,
    fn_index: u32,
    rec: &lumen.CodeRecord,
    is_osr: bool,
): []KeyedSiteSaved from a {
    var saved := List[KeyedSiteSaved].New(a)
    nsites := env.jobs.ray_ic.keyed.Len()
    if nsites == 0 {
        return saved.Done()[..]
    }
    var arr_kind: [256]u8 = [0; 256]
    var reg_kind: [256]u8 = [0; 256]
    code_bytes := rec.code.Items()
    var pc: u32 = 0
    for Cast[int](pc) < code_bytes.Len() {
        ins := lumen.DecodeInstruction(code_bytes, pc) else { break }
        if (ins.op == ops.Op.GetKeyed || ins.op == ops.Op.SetKeyed) && ins.operand_count == 4 {
            obj_op := if ins.op == ops.Op.SetKeyed { 0 } else { 1 }
            obj_reg := int(ins.operands[obj_op].val)
            if obj_reg >= 0 && obj_reg < 256 && arr_kind[obj_reg] != 0 {
                want_kind := arr_kind[obj_reg]
                slot := env.jobs.ray_ic.KeyedSlot(fn_index, pc)
                if slot >= 0 && slot < nsites {
                    var already := false
                    for prev in saved.Items() {
                        if prev.slot == slot {
                            already = true
                            break
                        }
                    }
                    if !already {
                        site := env.jobs.ray_ic.keyed.Items()[slot]
                        if site.fn_index == fn_index && site.pc == pc && !site.megamorphic && site.count > 0 {
                            var any_arr: ?ic.KeyedIcEntry = none
                            var ray_arr: ?ic.KeyedIcEntry = none
                            for ei in 0..Cast[int](site.count) {
                                e := site.entries[ei]
                                if e.is_array && e.shape_id != 0 {
                                    if any_arr.IsNone() {
                                        any_arr = some(e)
                                    }
                                    if e.elem_kind != elements.KindPackedAny && ray_arr.IsNone() {
                                        ray_arr = some(e)
                                    }
                                }
                            }
                            if !is_osr {
                                if base_e := any_arr {
                                    if site.count != 1 || site.entries[0].elem_kind != want_kind {
                                        saved.Push(KeyedSiteSaved(slot: slot, site: site)) else { break }
                                        var next_site := site
                                        next_site.count = 1
                                        next_site.entries[0] = ic.KeyedIcEntry(
                                            shape_id: base_e.shape_id,
                                            elem_kind: want_kind,
                                            is_array: true,
                                            writable: base_e.writable,
                                        )
                                        env.jobs.ray_ic.keyed.ItemsMut()[slot] = next_site
                                    }
                                }
                            } else if site.count > 1 {
                                if base_e := ray_arr {
                                    saved.Push(KeyedSiteSaved(slot: slot, site: site)) else { break }
                                    var next_site := site
                                    next_site.count = 1
                                    next_site.entries[0] = base_e
                                    env.jobs.ray_ic.keyed.ItemsMut()[slot] = next_site
                                }
                            }
                        }
                    }
                }
            }
        }
        // Track registers produced by small `NewArrayFromRun` and their specialized element kind (`W3A`),
        // matching `LowEmitNewArrayFromRun`: `KindPackedRef32` for all-Object runs, `KindPackedInt32` for
        // all-Int32 runs, and `KindPackedAny` otherwise.
        meta := ops.OpMetaOf(ins.op)
        var dest_reg := -1
        for oi in 0..int(ins.operand_count) {
            if ins.operands[oi].kind == sem.OperandKind.Reg && (meta.write_mask & (u8(1) << Trunc[u8](oi))) != 0 {
                dest_reg = int(ins.operands[oi].val)
                break
            }
        }
        if dest_reg >= 0 && dest_reg < 256 {
            if ins.op == ops.Op.NewArrayFromRun && ins.operand_count == 3 &&
                ins.operands[1].count > 0 && ins.operands[1].count <= 16 {
                base_r := int(ins.operands[1].val)
                cnt := int(ins.operands[1].count)
                var all_obj := true
                var all_i32 := true
                for ri in 0..cnt {
                    r := base_r + ri
                    rk := if r >= 0 && r < 256 { reg_kind[r] } else { u8(0) }
                    if rk != 1 {
                        all_obj = false
                    }
                    if rk != 2 {
                        all_i32 = false
                    }
                }
                arr_kind[dest_reg] = if all_obj {
                    elements.KindPackedRef32
                } else if all_i32 {
                    elements.KindPackedInt32
                } else {
                    elements.KindPackedAny
                }
                reg_kind[dest_reg] = 1
            } else if ins.op == ops.Op.NewObject && ins.operand_count == 3 && ins.operands[1].val >= 0 {
                var is_fast_obj := false
                if ent := rec.consts.Get(Trunc[u32](ins.operands[1].val)) {
                    if ent.tag == lumen.ConstTag.ObjectBlueprint && ent.u32_b == 0 && ent.blob_len == 0 {
                        var bp := ent.u32_a
                        if bp == 0 {
                            if sh := env.jobs.ray_ic.LookupNewObjShape(fn_index, pc, env.realm.Id()) {
                                bp = sh
                            }
                        }
                        if bp != 0 {
                            srec := env.ss.GetShape(bp)
                            is_fast_obj = srec.IsValid() && srec.instance_type == shape.InstanceOrdinary &&
                                (srec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagDictionary)) == 0
                        }
                    }
                }
                arr_kind[dest_reg] = 0
                reg_kind[dest_reg] = if is_fast_obj { 1 } else { 0 }
            } else if ins.op == ops.Op.NewArray && ins.operand_count == 3 && ins.operands[1].val >= 0 {
                var is_fast_arr := false
                if ent := rec.consts.Get(Trunc[u32](ins.operands[1].val)) {
                    is_fast_arr = ent.tag == lumen.ConstTag.ArrayBlueprint && ent.blob_len == 0 &&
                        ent.u32_a <= u32(elements.KindHoleyAny) && ent.u32_b <= 1024
                }
                arr_kind[dest_reg] = 0
                reg_kind[dest_reg] = if is_fast_arr { 1 } else { 0 }
            } else if ins.op == ops.Op.LdInt {
                arr_kind[dest_reg] = 0
                reg_kind[dest_reg] = 2
            } else if ins.op == ops.Op.LdConst && ins.operand_count >= 2 && ins.operands[1].val >= 0 {
                var is_i32 := false
                if ent := rec.consts.Get(Trunc[u32](ins.operands[1].val)) {
                    is_i32 = ent.tag == lumen.ConstTag.Int32
                }
                arr_kind[dest_reg] = 0
                reg_kind[dest_reg] = if is_i32 { 2 } else { 0 }
            } else if ins.op == ops.Op.Mov && ins.operand_count >= 2 {
                src_reg := int(ins.operands[1].val)
                arr_kind[dest_reg] = if src_reg >= 0 && src_reg < 256 { arr_kind[src_reg] } else { 0 }
                reg_kind[dest_reg] = if src_reg >= 0 && src_reg < 256 { reg_kind[src_reg] } else { 0 }
            } else {
                arr_kind[dest_reg] = 0
                reg_kind[dest_reg] = 0
            }
        }
        if ins.len == 0 {
            break
        }
        pc = pc +% Trunc[u32](ins.len)
    }
    return saved.Done()[..]
}

RestoreHeliosKeyedHints(env: mut runtime.Env, saved: []KeyedSiteSaved) {
    items := env.jobs.ray_ic.keyed.ItemsMut()
    for s in saved {
        if s.slot >= 0 && s.slot < items.Len() {
            items[s.slot] = s.site
        }
    }
}

// Builds a live `O12A` `LowClusterSource` wired to the active realm, `ShapeSpace`, `RayIcCache`,
// `global_dict`, `script_scope`, verified `public_atoms`, and live `proto_cells` (`O12B`, `V2`).
BuildLiveLowSource(a: &Arena, env: &runtime.Env, proto_cells: []helios.LowProtoCell, rec: &lumen.CodeRecord, callees: &LiveCallees): helios.LowClusterSource from a, env, proto_cells {
    pub_atoms := CollectPublicAtoms(a, env, rec, callees)
    var src := helios.LowClusterSource.Empty()
    src.realm_id = env.realm.Id()
    src.shapes = some(env.ss)
    src.ray_ic = some(&env.jobs.ray_ic)
    src.global_dict = some(env.realm.GlobalObject().Dict())
    src.script_scope = some(env.realm.GlobalObject().ScriptScope())
    src.public_atoms = pub_atoms
    src.proto_cells = proto_cells
    return src
}

// Resolves the `NativeTable` function index of `WebAssemblyInstanceConstructor` (shared by all JS Exported Wasm Functions).
ResolveLiveWasmExportFnIndex(env: &runtime.Env): u32 {
    if env.WasmHooks().IsNone() {
        return 0
    }
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.WebAssemblyInstance)
    if !word.IsObject(ctor) {
        return 0
    }
    c_idx := word.RefIndex(ctor)
    return env.s.bt.CellLoadRef32(env.s.c, c_idx, closure.OffHomeObject, closure.OffFunctionIndex)
}

// Resolves canonical unmodified realm shapes for Exported Wasm Functions and `WebAssembly.Instance` objects (`W1L`).
ResolveWasmFastShapes(env: &runtime.Env): (wasm_sid: u32, inst_sid: u32) {
    sub := env.realm.Subspace()
    w_root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(
        cell.InstanceMethodFunction,
        realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto),
        2,
        Trunc[u8](closure.FunctionInternalWords(2)),
        sub,
        0,
    )) else { return (wasm_sid: 0, inst_sid: 0) }
    w_len := env.ss.AddDataProperty(w_root, env.names.length, shape.AttrConfigurable) else {
        return (wasm_sid: 0, inst_sid: 0)
    }
    w_sid := env.ss.AddDataProperty(w_len, env.names.name, shape.AttrConfigurable) else {
        return (wasm_sid: 0, inst_sid: 0)
    }
    i_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(
        cell.InstanceWasmInstance,
        realm.EncodeIntrinsicProto(realm.IntrinsicId.WebAssemblyInstanceProto),
        0,
        2,
        sub,
        0,
    )) else { return (wasm_sid: 0, inst_sid: 0) }
    return (wasm_sid: w_sid, inst_sid: i_sid)
}

WasmValTypeToPipeTag(vt: front_wasm.ValType): ?u8 {
    return match vt {
        .I32 { some(helios_x64.PipeWasmValI32) }
        .F32 { some(helios_x64.PipeWasmValF32) }
        .F64 { some(helios_x64.PipeWasmValF64) }
        _ { none }
    }
}

PushWasmHostFastTarget(out: mut List[helios.LowHostFastEntry], target: u32) {
    if target == 0 {
        return
    }
    for e in out.Items() {
        if e.target == target {
            return
        }
    }
    out.Push(helios.LowHostFastEntry(
        target: target,
        desc: helios.LowHostFast(
            entry: helios.LowHostWasmDirect,
            arity: 4,
            values: true,
            flags: helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript,
        ),
    )) else {}
}

// Hydrates monomorphic Wasm Exported Function and `CodeKindFnWasm` call targets onto `prof_buf` (and inlined
// callees) and builds verified inline `PipeWasmCallFast` hints for pure-scalar `0..4`-arg Wasm sites (`W1L`).
LiveTierState.PopulateWasmCallHints(
    &self,
    a: &Arena,
    env: &runtime.Env,
    fn_index: u32,
    rec: &lumen.CodeRecord,
    prof_buf: mut []helios.SiteProfile,
    callees: mut LiveCallees,
): (host_fast: []helios.LowHostFastEntry, wasm_calls: []helios_x64.PipeWasmCallFast) from a {
    var host_list := List[helios.LowHostFastEntry].New(a)
    var call_list := List[helios_x64.PipeWasmCallFast].New(a)
    if env.WasmHooks().IsNone() {
        return (host_fast: host_list.Done()[..], wasm_calls: call_list.Done()[..])
    }
    wasm_ctor_fn := ResolveLiveWasmExportFnIndex(env)
    PushWasmHostFastTarget(mut host_list, wasm_ctor_fn)

    // Pass A: hydrate `HarvestCallSamples` (Glint `ic_table` + Ray `hot.calls`) for `fn_index` and inlined callees.
    sites := self.HarvestCallSamples(a, fn_index, rec)
    for site in &sites {
        if site.megamorphic || site.ntargets != 1 || (site.slot & WasmCallSiteTagBit) != 0 ||
            int(site.slot) >= prof_buf.Len() {
            continue
        }
        tgt := site.targets[0]
        is_export := wasm_ctor_fn != 0 && tgt == wasm_ctor_fn
        is_wasm_fn := if fe := env.code.GetFunction(tgt) { fe.Kind() == trusted.CodeKindFnWasm } else { false }
        if (is_export || is_wasm_fn) && prof_buf[int(site.slot)].ntargets == 0 {
            prof_buf[int(site.slot)].ntargets = 1
            prof_buf[int(site.slot)].targets[0] = tgt
            PushWasmHostFastTarget(mut host_list, tgt)
        }
    }
    for ci in 0..callees.targets.Len() {
        t_idx := callees.targets[ci].index
        t_sites := self.HarvestCallSamples(a, t_idx, &callees.targets[ci].rec)
        for site in &t_sites {
            if site.megamorphic || site.ntargets != 1 || (site.slot & WasmCallSiteTagBit) != 0 ||
                int(site.slot) >= callees.targets[ci].profiles.Len() {
                continue
            }
            tgt := site.targets[0]
            is_export := wasm_ctor_fn != 0 && tgt == wasm_ctor_fn
            is_wasm_fn := if fe := env.code.GetFunction(tgt) { fe.Kind() == trusted.CodeKindFnWasm } else { false }
            if (is_export || is_wasm_fn) && callees.targets[ci].profiles[int(site.slot)].ntargets == 0 {
                callees.targets[ci].profiles[int(site.slot)].ntargets = 1
                callees.targets[ci].profiles[int(site.slot)].targets[0] = tgt
                PushWasmHostFastTarget(mut host_list, tgt)
            }
        }
    }

    // Pass B: inspect `WasmCallSiteTagBit | call_pc` samples recorded by `JsExecWasmExportNative` for `fn_index`.
    shapes := ResolveWasmFastShapes(env)
    code_bytes := rec.code.Items()
    for hot in &self.hot_fns {
        if hot.fn_index != fn_index {
            continue
        }
        for s in &hot.calls {
            if (s.slot & WasmCallSiteTagBit) == 0 {
                continue
            }
            call_pc := s.slot & ~WasmCallSiteTagBit
            ins := lumen.DecodeInstruction(code_bytes, call_pc) else { continue }
            if ins.op != ops.Op.Call && ins.op != ops.Op.CallUndefThis {
                continue
            }
            want_ops := if ins.op == ops.Op.Call { 5 } else { 4 }
            if int(ins.operand_count) != want_ops {
                continue
            }
            run_i := if ins.op == ops.Op.Call { 3 } else { 2 }
            if ins.operands[run_i + 1].kind != sem.OperandKind.Slot {
                continue
            }
            fb_slot := int(ins.operands[run_i + 1].val)
            if fb_slot < 0 || fb_slot >= prof_buf.Len() {
                continue
            }
            if prof_buf[fb_slot].ntargets == 0 && wasm_ctor_fn != 0 {
                prof_buf[fb_slot].ntargets = 1
                prof_buf[fb_slot].targets[0] = wasm_ctor_fn
            }
            // Build inline direct-call hint only for monomorphic, pure-scalar, <= 4-arg Wasm calls.
            if s.megamorphic || s.ntargets != 1 || shapes.wasm_sid == 0 || shapes.inst_sid == 0 {
                continue
            }
            argc := ins.operands[run_i].count
            if argc > 4 {
                continue
            }
            inst_id := s.targets[0]
            w_func_idx := s.targets[1]
            inst_addr := self.FindWasmInstAddr(inst_id)
            if inst_addr == 0 {
                continue
            }
            inst_ro := RtRef[NativeWasmInst](inst_addr)
            if !inst_ro.is_pure_fast || Cast[int](w_func_idx) >= inst_ro.func_table.Len() {
                continue
            }
            mref := self.FindWasmModuleRef(inst_ro.module_handle) else { continue }
            type_idx := mref.mod.FuncTypeIdxOf(w_func_idx) else { continue }
            ft := &mref.mod.types[Cast[int](type_idx)]
            if !wasm_jit.IsFastJsWrapperEligible(ft) || Cast[u32](ft.params.Len()) > argc {
                continue
            }
            var ptypes: [4]u8 = [0; 4]
            var sig_ok := true
            for pi in 0..ft.params.Len() {
                if tag := WasmValTypeToPipeTag(ft.params[pi]) {
                    ptypes[pi] = tag
                } else {
                    sig_ok = false
                    break
                }
            }
            var rtype: u8 = helios_x64.PipeWasmValVoid
            if sig_ok && ft.results.Len() == 1 {
                if rtag := WasmValTypeToPipeTag(ft.results[0]) {
                    rtype = rtag
                } else {
                    sig_ok = false
                }
            } else if ft.results.Len() > 1 {
                sig_ok = false
            }
            if !sig_ok {
                continue
            }
            call_list.Push(helios_x64.PipeWasmCallFast(
                ins_pc: call_pc,
                next_pc: call_pc +% ins.len,
                target_inst_id: inst_id,
                target_func_idx: w_func_idx,
                wasm_fn_index: wasm_ctor_fn,
                wasm_shape_id: shapes.wasm_sid,
                inst_shape_id: shapes.inst_sid,
                inst_addr: u64(inst_addr),
                func_slot_addr: u64(raw.Addr(raw.Of(&inst_ro.func_table[Cast[int](w_func_idx)]))),
                dropped_addr: u64(raw.Addr(raw.Of(&mref.dropped))),
                native_calls_addr: u64(raw.Addr(raw.Of(&self.wasm.native_calls))),
                fast_calls_addr: u64(raw.Addr(raw.Of(&self.wasm.fast_wrapper_calls))),
                off_stack_limit: wasm_jit.OffVmStackLimit,
                off_trap_code: wasm_jit.OffVmTrapCode,
                param_count: Trunc[u8](ft.params.Len()),
                param_types: ptypes,
                ret_type: rtype,
            )) else { break }
        }
        break
    }
    return (host_fast: host_list.Done()[..], wasm_calls: call_list.Done()[..])
}

// Collects non-configurable, writable, non-accessor `Mutable` `SetGlobal` sites for Helios inline fast-path emission
// plus `(op_code, ins_pc, next_pc)` entries (`slot: 0xFFFF_FFFF`) so `HeliosLeafGenericOp` decodes in O(1) (`[B-11]`, `O12B`).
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
        var pushed := false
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
                                    pushed = true
                                }
                            }
                        }
                    }
                }
            }
        }
        if !pushed {
            out.Push(helios_x64.PipeGlobalSetFast(
                op_code: u32(ops.OpCode(ins.op)),
                ins_pc: pc,
                next_pc: next_pc,
                slot: 0xFFFF_FFFF,
                key_atom: 0,
                realm_addr: 0,
            )) else { break }
        }
        if ins.len == 0 {
            break
        }
        pc = next_pc
    }
    return out.Done()[..]
}

// Looks up the current VC7 `GlobalValueKind` for `GetGlobal` constant index `ci` in `env.realm`.
LiveGlobalConstKind(env: &runtime.Env, rec: &lumen.CodeRecord, ci: i64): protector.GlobalValueKind {
    if ci < 0 || ci >= i64(rec.consts.Len()) {
        return protector.GlobalValueKind.None
    }
    ent := rec.consts.Get(Trunc[u32](ci)) else { return protector.GlobalValueKind.None }
    if ent.tag != lumen.ConstTag.Atom || ent.u32_a == 0 {
        return protector.GlobalValueKind.None
    }
    key_atom := ent.u32_a
    if found := env.realm.GlobalObject().ScriptScope().Lookup(key_atom) {
        return found.cell.value_kind
    }
    if found := env.realm.GlobalObject().Dict().Lookup(key_atom) {
        return found.cell.value_kind
    }
    return protector.GlobalValueKind.None
}

// Builds ledger-aware per-slot `SiteProfile`s for `fn_index` (`[B-11]`, `O12B`, `V2`): consults
// `ledger.ReadWord(fn_index, pc)`, per-register double/string dataflow (including `GetGlobal` VC7 kinds,
// loop-header backedge propagation, and failed-`Int32` input propagation), and per-slot `SlotKind` so
// integer loop counters (`i < N`, `i++`) stay strictly `FbInt32` even in functions with double constants!
PrepareHeliosProfiles(a: &Arena, env: &runtime.Env, ledger: &tier.ClusterLedger, fn_index: u32,
    profiles: []helios.SiteProfile): layout.CompileError!(img: trusted.ImageRef, profs: mut []helios.SiteProfile) from a {
    code := &*env.code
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
        return (img: img_ref, profs: copy)
    }
    rec := lumen.ReadImage(a, img.Bytes()) else {
        fail layout.CompileError.Verify()
    }
    nslots := if rec.slots.Len() == 0 { 1 } else { rec.slots.Len() }
    var p := a.Slice[helios.SiteProfile](nslots) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    for i in 0..nslots {
        var sp := helios.BuildEmptyProfile()
        if i < rec.slots.Len() {
            sp.types = match rec.slots[i] {
                .Loop { sem.FbNone }
                .Arith | .Compare { sem.FbInt32 }
                _ { sem.FbAny }
            }
        } else {
            sp.types = sem.FbAny
        }
        p[i] = sp
    }
    // Hydrate exact per-site ledger bits (`J23`) and widen feedback types ONLY on slots that consume
    // string/double registers or previously deopted (leaving integer loop counters strictly `FbInt32`).
    int32_bit := helios.BuildLedgerBit(helios_ir.CheckKind.Int32)
    unreached_bit := helios.BuildLedgerBit(helios_ir.CheckKind.Unreached)
    int_fail_mask := int32_bit |
        helios.BuildLedgerBit(helios_ir.CheckKind.NoOverflow) |
        helios.BuildLedgerBit(helios_ir.CheckKind.NotMinusZero)
    any_fail_mask := helios.BuildLedgerBit(helios_ir.CheckKind.Number) |
        helios.BuildLedgerBit(helios_ir.CheckKind.CaseMiss) |
        helios.BuildLedgerBit(helios_ir.CheckKind.String) |
        helios.BuildLedgerBit(helios_ir.CheckKind.Object)
    var loop_hdrs: [16]u32 = [0xFFFF_FFFF; 16]
    var loop_hdr_n := 0
    var loop_dbl: [256]bool = [false; 256]
    var loop_pure_dbl: [256]bool = [false; 256]
    var loop_str: [256]bool = [false; 256]
    var param_dbl: [256]bool = [false; 256]
    var need_pass2 := false
    code_bytes := rec.code.Items()
    for pass in 0..2 {
        if pass == 1 && !need_pass2 {
            break
        }
        var str_regs: [256]bool = [false; 256]
        var dbl_regs: [256]bool = [false; 256]
        var pure_dbl_regs: [256]bool = [false; 256]
        if pass == 1 {
            for r in 0..256 {
                dbl_regs[r] = param_dbl[r]
            }
        }
        var pc: u32 = 0
        for Cast[int](pc) < code_bytes.Len() {
            if pass == 1 && loop_hdr_n > 0 {
                for hi in 0..loop_hdr_n {
                    if loop_hdrs[hi] == pc {
                        for r in 0..256 {
                            if loop_dbl[r] {
                                dbl_regs[r] = true
                            }
                            if loop_pure_dbl[r] {
                                pure_dbl_regs[r] = true
                            }
                            if loop_str[r] {
                                str_regs[r] = true
                            }
                        }
                        break
                    }
                }
            }
            ins := lumen.DecodeInstruction(code_bytes, pc) else { break }
            meta := ops.OpMetaOf(ins.op)
            led := ledger.ReadWord(fn_index, pc)
            var input_has_str := false
            var in_reg_count := 0
            var str_in_reg_count := 0
            var input_has_dbl := false
            var input_has_pure_dbl := false
            var dest_reg := -1
            for oi in 0..int(ins.operand_count) {
                if ins.operands[oi].kind != sem.OperandKind.Reg {
                    continue
                }
                r := int(ins.operands[oi].val)
                is_write := (meta.write_mask & (u8(1) << Trunc[u8](oi))) != 0
                if is_write {
                    if dest_reg < 0 {
                        dest_reg = r
                    }
                } else if r >= 0 && r < 256 {
                    in_reg_count += 1
                    if str_regs[r] {
                        input_has_str = true
                        str_in_reg_count += 1
                    }
                    if dbl_regs[r] {
                        input_has_dbl = true
                    }
                    if pure_dbl_regs[r] {
                        input_has_pure_dbl = true
                    }
                    if pass == 0 && (led & int32_bit) != 0 && !param_dbl[r] {
                        param_dbl[r] = true
                        need_pass2 = true
                    }
                }
            }
            input_all_str := in_reg_count > 0 && str_in_reg_count == in_reg_count
            for oi in 0..int(ins.operand_count) {
                if ins.operands[oi].kind != sem.OperandKind.Slot {
                    continue
                }
                slot := int(ins.operands[oi].val)
                if slot < 0 || slot >= p.Len() || slot >= rec.slots.Len() {
                    continue
                }
                p[slot].ledger = p[slot].ledger | led
                sk := rec.slots[slot]
                if sk == sem.SlotKind.Arith {
                    is_bin_dbl_op := ins.op == ops.Op.Add || ins.op == ops.Op.Sub || ins.op == ops.Op.Mul || ins.op == ops.Op.Div
                    if (p[slot].ledger & any_fail_mask) != 0 {
                        p[slot].types = sem.FbInt32 | sem.FbDouble | sem.FbString | sem.FbAny
                    } else if ins.op == ops.Op.Add && (p[slot].ledger & int32_bit) != 0 {
                        p[slot].types = sem.FbInt32 | sem.FbDouble | sem.FbString | sem.FbAny
                    } else if ins.op == ops.Op.Add && input_all_str {
                        p[slot].types = sem.FbString
                    } else if ins.op == ops.Op.Add && input_has_str {
                        // Mixed string + non-string (e.g. `"p" + k`): avoid emitting String+String guards that deopt (`W3A`).
                        p[slot].types = sem.FbInt32 | sem.FbDouble | sem.FbString | sem.FbAny
                    } else if is_bin_dbl_op && input_has_pure_dbl && !(ins.op == ops.Op.Add && input_has_str) {
                        // `FbDouble` guards `Number` (accepting both Int32 and Double without deopt); skipping the
                        // dead `FbInt32` diamond eliminates speculative int32 branches on proven double ops.
                        p[slot].types = sem.FbDouble
                    } else if (p[slot].ledger & int_fail_mask) != 0 || input_has_dbl || ins.op == ops.Op.Div {
                        p[slot].types = sem.FbInt32 | sem.FbDouble
                    } else {
                        p[slot].types = sem.FbInt32
                    }
                } else if sk == sem.SlotKind.Compare {
                    is_eq := ins.op == ops.Op.StrictEq || ins.op == ops.Op.StrictNe || ins.op == ops.Op.Eq || ins.op == ops.Op.Ne
                    if (p[slot].ledger & any_fail_mask) != 0 || (is_eq && (p[slot].ledger & int_fail_mask) != 0) {
                        p[slot].types = sem.FbInt32 | sem.FbDouble | sem.FbBool | sem.FbString | sem.FbAny
                    } else if (p[slot].ledger & int_fail_mask) != 0 || input_has_dbl {
                        p[slot].types = sem.FbInt32 | sem.FbDouble
                    } else if input_has_str {
                        p[slot].types = sem.FbString | sem.FbAny
                    } else {
                        p[slot].types = sem.FbInt32
                    }
                } else if sk == sem.SlotKind.KeyedProp && (ins.op == ops.Op.GetKeyed || ins.op == ops.Op.SetKeyed) &&
                    (p[slot].ledger & unreached_bit) == 0 {
                    // Mark unexecuted keyed IC sites `FbNone` so `LowRayKeyed` emits a one-shot `CheckKind.Unreached`
                    // exit instead of burning `CallGeneric` after premature OSR on an earlier loop (`W3A`).
                    var populated := false
                    nk := env.jobs.ray_ic.keyed.Len()
                    if nk > 0 {
                        ks := ic.SiteSlot(fn_index, pc, Trunc[u32](nk - 1))
                        if ks >= 0 && ks < nk {
                            site := env.jobs.ray_ic.keyed.Items()[ks]
                            populated = site.fn_index == fn_index && site.pc == pc && (site.count > 0 || site.megamorphic)
                        }
                    }
                    if !populated {
                        p[slot].types = sem.FbNone
                    }
                } else if sk == sem.SlotKind.Prop &&
                    (ins.op == ops.Op.GetNamed || ins.op == ops.Op.SetNamed || ins.op == ops.Op.GetNamedOpt) &&
                    ins.operand_count == 4 && (p[slot].ledger & unreached_bit) == 0 {
                    ci := ins.operands[if ins.op == ops.Op.SetNamed { 1 } else { 2 }].val
                    if ci >= 0 && ci < i64(rec.consts.Len()) {
                        var is_len := false
                        if ins.op == ops.Op.GetNamed {
                            if bs := rec.consts.AtomBytes(Trunc[u32](ci)) {
                                is_len = bs.Len() == 6 && bs[0] == 0x6C && bs[1] == 0x65 && bs[2] == 0x6E &&
                                    bs[3] == 0x67 && bs[4] == 0x74 && bs[5] == 0x68
                            }
                        }
                        if !is_len {
                            if cent := rec.consts.Get(Trunc[u32](ci)) {
                                if cent.tag == lumen.ConstTag.Atom && cent.u32_a != 0 {
                                    key_atom := cent.u32_a
                                    var populated := false
                                    np := env.jobs.ray_ic.props.Len()
                                    if np > 0 {
                                        ps := ic.SiteSlot(fn_index, pc, Trunc[u32](np - 1))
                                        if ps >= 0 && ps < np {
                                            site := env.jobs.ray_ic.props.Items()[ps]
                                            populated = site.fn_index == fn_index && site.pc == pc &&
                                                site.key_atom == key_atom && site.realm_id == env.realm.Id() &&
                                                (site.count > 0 || site.megamorphic)
                                        }
                                    }
                                    if !populated {
                                        p[slot].types = sem.FbNone
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if pass == 0 && ins.op == ops.Op.Loop && ins.operand_count >= 1 {
                tgt := i64(pc) + ins.operands[0].val
                if tgt >= 0 && tgt < i64(code_bytes.Len()) {
                    tpc := Trunc[u32](tgt)
                    var seen := false
                    for hi in 0..loop_hdr_n {
                        if loop_hdrs[hi] == tpc {
                            seen = true
                            break
                        }
                    }
                    if !seen && loop_hdr_n < 16 {
                        loop_hdrs[loop_hdr_n] = tpc
                        loop_hdr_n += 1
                    }
                    for r in 0..256 {
                        if dbl_regs[r] && !loop_dbl[r] {
                            loop_dbl[r] = true
                            need_pass2 = true
                        }
                        if pure_dbl_regs[r] && !loop_pure_dbl[r] {
                            loop_pure_dbl[r] = true
                            need_pass2 = true
                        }
                        if str_regs[r] && !loop_str[r] {
                            loop_str[r] = true
                            need_pass2 = true
                        }
                    }
                }
            }
            if dest_reg >= 0 && dest_reg < 256 {
                match ins.op {
                    ops.Op.LdConst {
                        var is_s := false
                        var is_d := false
                        var is_pd := false
                        if ins.operand_count >= 2 {
                            ci := ins.operands[1].val
                            if ci >= 0 && ci < i64(rec.consts.Len()) {
                                if ent := rec.consts.Get(Trunc[u32](ci)) {
                                    is_s = ent.tag == lumen.ConstTag.Atom
                                    is_d = ent.tag == lumen.ConstTag.Double
                                    if is_d {
                                        dv := f64.FromBits(ent.u64_val)
                                        in_i32 := dv >= -2147483648.0 && dv <= 2147483647.0 &&
                                            f64(Cast[i32](dv)) == dv && !(dv == 0.0 && ent.u64_val != 0)
                                        is_pd = !in_i32
                                    }
                                }
                            }
                        }
                        str_regs[dest_reg] = is_s
                        dbl_regs[dest_reg] = is_d
                        pure_dbl_regs[dest_reg] = is_pd
                    }
                    ops.Op.GetGlobal {
                        vk := if ins.operand_count >= 2 { LiveGlobalConstKind(env, &rec, ins.operands[1].val) } else { protector.GlobalValueKind.None }
                        str_regs[dest_reg] = vk == protector.GlobalValueKind.String
                        dbl_regs[dest_reg] = vk == protector.GlobalValueKind.Double
                        pure_dbl_regs[dest_reg] = vk == protector.GlobalValueKind.Double
                    }
                    ops.Op.Mov {
                        str_regs[dest_reg] = input_has_str
                        dbl_regs[dest_reg] = input_has_dbl
                        pure_dbl_regs[dest_reg] = input_has_pure_dbl
                    }
                    ops.Op.Add {
                        str_regs[dest_reg] = input_has_str
                        dbl_regs[dest_reg] = !input_has_str && ((led & int_fail_mask) != 0 || input_has_dbl)
                        pure_dbl_regs[dest_reg] = !input_has_str && input_has_pure_dbl
                    }
                    ops.Op.Sub | ops.Op.Mul | ops.Op.Div | ops.Op.Mod | ops.Op.Exp | ops.Op.Neg | ops.Op.Inc | ops.Op.Dec {
                        str_regs[dest_reg] = false
                        dbl_regs[dest_reg] = (led & int_fail_mask) != 0 || input_has_dbl || ins.op == ops.Op.Div
                        pure_dbl_regs[dest_reg] = input_has_pure_dbl
                    }
                    ops.Op.Shr {
                        str_regs[dest_reg] = false
                        dbl_regs[dest_reg] = (led & int_fail_mask) != 0
                        pure_dbl_regs[dest_reg] = false
                    }
                    _ {
                        str_regs[dest_reg] = false
                        dbl_regs[dest_reg] = false
                        pure_dbl_regs[dest_reg] = false
                    }
                }
            }
            if ins.len == 0 {
                break
            }
            pc = pc +% Trunc[u32](ins.len)
        }
    }
    return (img: img_ref, profs: p)
}
