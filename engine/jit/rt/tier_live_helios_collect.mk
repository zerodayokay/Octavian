// Live Helios Wave 1B.2 profile & metadata collectors:
//   - `CollectLiveBrandSites`: hydrates verified non-weak `BrandSlot` prototype accessors into `src.brand_sites`
//     with lazy `ShapeFlagIsPrototype` (VC3) promotion and live realm VC4 validity cells.

import helios
import oct_exec.ic
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.prop
import oct_object.protector
import oct_object.shape

const BrandNativeInternalWords: u32 = 2
const BrandMinMemberOff: u64 = cell.InlineSlotOffset(BrandNativeInternalWords, 0)
const BrandAlignMask: u64 = 7

// Appends verified `LowBrandSite` descriptors for warm `PropKindBrandSlot` `GetNamed`/`SetNamed` sites in `rec`.
AppendLiveBrandSitesFrom(
    out: mut List[helios.LowBrandSite],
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
    subspace := env.realm.Subspace()
    mask := Trunc[u32](nsites - 1)
    code_bytes := rec.code.Items()
    var pc: u32 = 0
    for Cast[int](pc) < code_bytes.Len() {
        ins := lumen.DecodeInstruction(code_bytes, pc) else { break }
        is_get := ins.op == ops.Op.GetNamed
        is_set := ins.op == ops.Op.SetNamed
        if (is_get || is_set) && ins.operand_count == 4 {
            key_op := if is_set { 1 } else { 2 }
            if ins.operands[key_op].val >= 0 {
                if cent := rec.consts.Get(Trunc[u32](ins.operands[key_op].val)) {
                    if cent.tag == lumen.ConstTag.Atom && cent.u32_a != 0 {
                        key_atom := cent.u32_a
                        slot := ic.SiteSlot(fn_index, pc, mask)
                        if slot >= 0 && slot < nsites {
                            site := env.jobs.ray_ic.props.Items()[slot]
                            if site.fn_index == fn_index && site.pc == pc && site.key_atom == key_atom &&
                                site.realm_id == rid && !site.megamorphic && site.count == 1 {
                                ent := site.entries[0]
                                if ent.kind == ic.PropKindBrandSlot && ent.writable == is_set &&
                                    ent.proto_version == pver && ent.shape_id != 0 &&
                                    ent.holder_hops > 0 && ent.holder_hops <= u8(ic.MaxRayProtoHops) &&
                                    ent.brand_min <= ent.brand_max {
                                    k_opt := match prop.AtomPropertyKey(env.s.Cells(), key_atom) {
                                        .Named(k) { some(k) }
                                        .Index(i: _) { none }
                                    }
                                    if k := k_opt {
                                        recv_rec := env.ss.GetShape(ent.shape_id)
                                        recv_sz := cell.ObjectCellSize(BrandNativeInternalWords, u32(recv_rec.inline_cap))
                                        moff := u64(ent.byte_off)
                                        recv_ok := recv_rec.IsValid() &&
                                            recv_rec.instance_type == cell.InstanceNativeClass &&
                                            u32(recv_rec.internal_words) == BrandNativeInternalWords &&
                                            recv_rec.realm_subspace == subspace &&
                                            (recv_rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet)) == 0 &&
                                            moff >= BrandMinMemberOff && (moff & BrandAlignMask) == 0 &&
                                            moff +% 8 <= recv_sz &&
                                            env.ss.LookupOwn(ent.shape_id, &recv_rec, k.Index(), k.hash).found.IsNone()
                                        if recv_ok {
                                            var cur_rec := recv_rec
                                            var promoted_shapes := ent.proto_shapes
                                            var chain_ok := true
                                            hops := Cast[int](ent.holder_hops)
                                            for hop in 0..hops {
                                                p := runtime.ResolveProtoParts(&*env.realm, &*env.jobs, &cur_rec) else {
                                                    chain_ok = false
                                                    break
                                                }
                                                if !word.IsObject(p) {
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
                                                if !runtime.IsPlainAddInlineProtoShape(&p_rec, subspace) {
                                                    chain_ok = false
                                                    break
                                                }
                                                if hop + 1 < hops {
                                                    if env.ss.LookupOwn(p_sid, &p_rec, k.Index(), k.hash).found.IsSome() {
                                                        chain_ok = false
                                                        break
                                                    }
                                                } else {
                                                    found := env.ss.LookupOwn(p_sid, &p_rec, k.Index(), k.hash).found else {
                                                        chain_ok = false
                                                        break
                                                    }
                                                    if (found.attrs & shape.AttrAccessor) == 0 {
                                                        chain_ok = false
                                                        break
                                                    }
                                                    info := runtime.ReadBrandSlotAccessor(c2, env.ss, &*env.jobs, p_idx, &p_rec, found.slot, is_set) else {
                                                        chain_ok = false
                                                        break
                                                    }
                                                    if info.brand_min != ent.brand_min || info.brand_max != ent.brand_max || info.member_off != ent.byte_off {
                                                        chain_ok = false
                                                        break
                                                    }
                                                }
                                                // Lazily promote each prototype hop to `ShapeFlagIsPrototype` (VC3) so any
                                                // future mutation invalidates our realm VC4 cell (`env.realm.InvalidateProtoChain`).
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
                                                cur_rec = p_rec
                                            }
                                            if chain_ok {
                                                env.jobs.ray_ic.props.ItemsMut()[slot].entries[0].proto_shapes = promoted_shapes
                                                if *cached_vc == protector.InvalidCellId {
                                                    if vc := env.realm.EnsureProtoChainCell() {
                                                        *cached_vc = vc
                                                    } else {
                                                        return
                                                    }
                                                }
                                                out.Push(helios.LowBrandSite(
                                                    fn_index: fn_index,
                                                    pc: pc,
                                                    accessor: helios.LowBrandAccessor(
                                                        brand_lo: ent.brand_min,
                                                        brand_hi: ent.brand_max,
                                                        member_off: ent.byte_off,
                                                        is_store: is_set,
                                                        shape_id: ent.shape_id,
                                                        validity_cell: *cached_vc,
                                                    ),
                                                )) else { return }
                                            }
                                        }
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

// Collects live verified `LowBrandSite` descriptors across `rec` and all inlined `callees`.
CollectLiveBrandSites(a: &Arena, env: mut runtime.Env, fn_index: u32, rec: &lumen.CodeRecord, callees: &LiveCallees): []helios.LowBrandSite from a {
    var out := List[helios.LowBrandSite].New(a)
    var cached_vc: u32 = protector.InvalidCellId
    AppendLiveBrandSitesFrom(mut out, env, fn_index, rec, mut cached_vc)
    for t in &callees.targets {
        AppendLiveBrandSitesFrom(mut out, env, t.index, &t.rec, mut cached_vc)
    }
    return out.Done()[..]
}

const HostFastMaxTableIndex: u32 = 0x1000_0000

PushLiveHostFastEntry(out: mut List[helios.LowHostFastEntry], target: u32, entry_idx: u32, meta: runtime.HostFastMeta) {
    if entry_idx >= HostFastMaxTableIndex {
        return
    }
    for prev in out.Items() {
        if prev.target == target {
            return
        }
    }
    out.Push(helios.LowHostFastEntry(
        target: target,
        desc: helios.LowHostFast(
            entry: entry_idx,
            arity: meta.arity,
            flags: meta.flags,
            values: true,
            arg_guards: meta.arg_guards,
        ),
    )) else {}
}

// Hydrates registered `fast_ok` host function targets from `HarvestCallSamples` onto `prof_buf` and inlined
// `callees`, merging them alongside `base_host_fast` (e.g. `wasm_hints.host_fast`) for `src.host_fast`.
LiveTierState.PopulateHostFastHints(
    &self,
    a: &Arena,
    env: &runtime.Env,
    fn_index: u32,
    rec: &lumen.CodeRecord,
    prof_buf: mut []helios.SiteProfile,
    callees: mut LiveCallees,
    base_host_fast: []helios.LowHostFastEntry,
): []helios.LowHostFastEntry from a {
    var out := List[helios.LowHostFastEntry].New(a)
    for b in base_host_fast {
        out.Push(b) else { break }
    }
    self.HydrateBuiltinCallSites(a, env.natives.Index(0), fn_index, rec, prof_buf, callees)
    if env.jobs.HostFastEntries().Len() == 0 {
        return out.Done()[..]
    }
    sites := self.HarvestCallSamples(a, fn_index, rec)
    for site in &sites {
        if site.megamorphic || site.ntargets != 1 || (site.slot & WasmCallSiteTagBit) != 0 ||
            int(site.slot) >= prof_buf.Len() {
            continue
        }
        tgt := site.targets[0]
        if found := env.jobs.LookupHostFast(tgt) {
            if prof_buf[int(site.slot)].ntargets == 0 {
                prof_buf[int(site.slot)].ntargets = 1
                prof_buf[int(site.slot)].targets[0] = tgt
            }
            PushLiveHostFastEntry(mut out, tgt, found.idx, found.meta)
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
            if found := env.jobs.LookupHostFast(tgt) {
                if callees.targets[ci].profiles[int(site.slot)].ntargets == 0 {
                    callees.targets[ci].profiles[int(site.slot)].ntargets = 1
                    callees.targets[ci].profiles[int(site.slot)].targets[0] = tgt
                }
                PushLiveHostFastEntry(mut out, tgt, found.idx, found.meta)
            }
        }
    }
    return out.Done()[..]
}

// Appends verified inline-capture `LowClosureDesc` entries for all `Op.CreateClosure` sites in `rec`.
AppendLiveClosuresFrom(
    a: &Arena,
    out: mut List[helios.LowClosureDesc],
    env: &runtime.Env,
    rec: &lumen.CodeRecord,
) {
    code_bytes := rec.code.Items()
    var pc: u32 = 0
    for Cast[int](pc) < code_bytes.Len() {
        ins := lumen.DecodeInstruction(code_bytes, pc) else { break }
        if ins.op == ops.Op.CreateClosure && ins.operand_count >= 2 && ins.operands[1].val >= 0 {
            if ent := rec.consts.Get(Trunc[u32](ins.operands[1].val)) {
                if ent.tag == lumen.ConstTag.Function {
                    child_fn := ent.u32_a
                    var seen := false
                    for prev in out.Items() {
                        if prev.child_fn_index == child_fn {
                            seen = true
                            break
                        }
                    }
                    if !seen && (child_fn & ~helios.LowHostCreateClosureFnMask) == 0 {
                        if child_img := env.code.States().Verified(child_fn) {
                            cb := child_img.Bytes()
                            if info := lumen.ImageFunction(cb) {
                                ncap := lumen.ImageCaptureCount(cb)
                                if runtime.ClosureKindSupported(info.kind) && (lumen.ImageFlags(cb) & lumen.FlagNeedsHomeObject) == 0 && ncap >= 0 && ncap <= Cast[int](closure.MaxInlineCaptures) {
                                    var caps := List[lumen.CaptureDesc].New(a)
                                    var ok := true
                                    for j in 0..ncap {
                                        d := lumen.ImageCapture(cb, j) else {
                                            ok = false
                                            break
                                        }
                                        match d.src_kind {
                                            .ParentReg | .ParentCell | .ParentCapture {}
                                            _ {
                                                ok = false
                                                break
                                            }
                                        }
                                        caps.Push(d) else {
                                            ok = false
                                            break
                                        }
                                    }
                                    if ok {
                                        out.Push(helios.LowClosureDesc(
                                            child_fn_index: child_fn,
                                            captures: caps.Done()[..],
                                        )) else {}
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

// Collects verified child closure capture metadata across `rec` and all inlined `callees`.
CollectLiveClosures(a: &Arena, env: &runtime.Env, rec: &lumen.CodeRecord, callees: &LiveCallees): []helios.LowClosureDesc from a {
    var out := List[helios.LowClosureDesc].New(a)
    AppendLiveClosuresFrom(a, mut out, env, rec)
    for t in &callees.targets {
        AppendLiveClosuresFrom(a, mut out, env, &t.rec)
    }
    return out.Done()[..]
}

// Appends monomorphic unshared `ArrayBuffer` `LowDataBufferSite` entries for warm TypedArray `GetKeyed`/`SetKeyed`
// sites in `rec`.
AppendLiveDataBufferSitesFrom(
    out: mut List[helios.LowDataBufferSite],
    env: &runtime.Env,
    fn_index: u32,
    rec: &lumen.CodeRecord,
) {
    nsites := env.jobs.ray_ic.keyed.Len()
    if nsites == 0 {
        return
    }
    mask := Trunc[u32](nsites - 1)
    code_bytes := rec.code.Items()
    var pc: u32 = 0
    for Cast[int](pc) < code_bytes.Len() {
        ins := lumen.DecodeInstruction(code_bytes, pc) else { break }
        if (ins.op == ops.Op.GetKeyed || ins.op == ops.Op.SetKeyed) && ins.operand_count == 4 {
            slot := ic.SiteSlot(fn_index, pc, mask)
            if slot >= 0 && slot < nsites {
                site := env.jobs.ray_ic.keyed.Items()[slot]
                if site.fn_index == fn_index && site.pc == pc && !site.megamorphic && site.count == 1 &&
                    site.buf_shape_id != 0 && site.ta_byte_off != ic.KeyedIcNoByteOff &&
                    u64(site.ta_byte_off) <= helios.TypedMaxUnsharedByteOffset {
                    buf_rec := env.ss.GetShape(site.buf_shape_id)
                    if buf_rec.IsValid() && buf_rec.instance_type == cell.InstanceArrayBuffer {
                        out.Push(helios.LowDataBufferSite(
                            fn_index: fn_index,
                            pc: pc,
                            info: helios.LowDataBufferInfo(
                                buf_shape_id: site.buf_shape_id,
                                store_idx: 0,
                                data_offset: u64(site.ta_byte_off),
                            ),
                        )) else { return }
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

// Collects monomorphic unshared `ArrayBuffer` TypedArray descriptors across `rec` and inlined `callees`.
CollectLiveDataBufferSites(a: &Arena, env: &runtime.Env, fn_index: u32, rec: &lumen.CodeRecord, callees: &LiveCallees): []helios.LowDataBufferSite from a {
    var out := List[helios.LowDataBufferSite].New(a)
    AppendLiveDataBufferSitesFrom(mut out, env, fn_index, rec)
    for t in &callees.targets {
        AppendLiveDataBufferSitesFrom(mut out, env, t.index, &t.rec)
    }
    return out.Done()[..]
}
