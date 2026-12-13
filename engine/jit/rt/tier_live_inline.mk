// Why: Feeds observed monomorphic leaf call targets into live Helios O2 compilation so hot helper calls inline directly.
// What: `LiveSampleCall`, `LiveInlineTarget`, `LiveCallees`, `LiveInlineLeaf`, and `LiveTierState.InlineInputs`.
// How: Records monomorphic scalar callee targets per call slot, validates pure leaf bytecodes and arity bounds, and builds `helios.InlineCallees` profiles for O2 inlining.

import helios
import helios_ir
import layout
import masm
import oct_exec.ic
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import std.atomic
import tier

// Merges a single observed `(slot, target)` (or megamorphic marker when `is_mega`) into `sites`.
MergeCallSample(sites: mut List[LiveCallSite], slot: u32, target: u32, is_mega: bool) {
    for i in 0..sites.Len() {
        if sites[i].slot == slot {
            if is_mega {
                sites[i].megamorphic = true
                return
            }
            if sites[i].megamorphic {
                return
            }
            n := Cast[int](sites[i].ntargets)
            for ti in 0..n {
                if sites[i].targets[ti] == target {
                    return
                }
            }
            if n < 2 {
                sites[i].targets[n] = target
                sites[i].ntargets = sites[i].ntargets +% 1
            } else {
                sites[i].megamorphic = true
            }
            return
        }
    }
    if sites.Len() < 64 {
        if is_mega {
            sites.Push(LiveCallSite(slot: slot, targets: [0, 0], ntargets: 0, megamorphic: true)) else {}
        } else {
            sites.Push(LiveCallSite(slot: slot, targets: [target, 0], ntargets: 1, megamorphic: false)) else {}
        }
    }
}

// Only scalar function indices enter the feedback table (tracks up to 2 targets per site for mono & 2-way poly inlining).
LiveSampleCall(ctx: uint, caller: u32, slot: u32, target: u32) {
    sample := (caller: caller, slot: slot, target: target)
    _ = WithLiveTierRuntime[(caller: u32, slot: u32, target: u32)](ctx, &sample,
        fn(st: mut LiveTierState, s: &(caller: u32, slot: u32, target: u32)): LiveHookOut {
            hi := st.FindOrAddHot(s.caller) else { return LiveHookOut.Ok(v: false) }
            MergeCallSample(mut st.hot_fns.ItemsMut()[hi].calls, s.slot, s.target, false)
            return LiveHookOut.Ok(v: true)
    })
}

view struct LiveInlineTarget {
    index: u32
    rec: lumen.CodeRecord
    profiles: mut []helios.SiteProfile
    closure_shape: helios.FunctionShapeId
}

view struct LiveCallees {
    targets: List[LiveInlineTarget]
}

impl helios.InlineCallees for LiveCallees {
    Callee(&self, fn_index: u32): ?helios.InlineCallee from self {
        for t in &self.targets {
            if t.index == fn_index {
                return some(helios.InlineCallee(input: helios.CompileInput(rec: &t.rec, profiles: t.profiles[..]),
                    has_feedback: true, rest: false, no_debug: helios.BuildNoCell, closure_shape: t.closure_shape))
            }
        }
        return none
    }
}

const LiveInlineMaxBytes: int = 96
const LiveInlineMaxRegs: u16 = 24
const GlintCallMegaSentinel: u64 = 0xFFFF_FFFF_FFFF_FFFF

// Resolves the canonical `InstanceFunction` closure shape for a `.Normal` JS function so O2 `LowerPolyCall`
// can emit shape-guarded 2-target polymorphic inlining (`L-422 (18)`).
ResolveNormalClosureShape(env: &runtime.Env, rec: &lumen.CodeRecord): helios.FunctionShapeId {
    if rec.kind != lumen.FunctionKind.Normal || rec.captures.Len() > Cast[int](closure.MaxInlineCaptures) {
        return helios.NoFunctionShape
    }
    k := Trunc[u32](Cast[u64](rec.captures.Len()))
    root := env.ss.GetOrCreateRootShape(
        none,
        shape.MakeRootShapeKey(
            cell.InstanceFunction,
            realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto),
            3,
            Trunc[u8](closure.FunctionInternalWords(k)),
            env.realm.Subspace(),
            0,
        ),
    ) else { return helios.NoFunctionShape }
    var sid := env.ss.AddDataProperty(root, env.names.length, shape.AttrConfigurable) else { return helios.NoFunctionShape }
    sid = env.ss.AddDataProperty(sid, env.names.name, shape.AttrConfigurable) else { return helios.NoFunctionShape }
    sid = env.ss.AddDataProperty(sid, env.names.prototype, shape.AttrWritable) else { return helios.NoFunctionShape }
    return helios.VerifiedFunctionShape(env.ss, sid)
}

// True when a `GetNamed`/`SetNamed` site inside an inlined callee is guaranteed to lower cleanly in `LowRayProp`
// without emitting `Op.CallGeneric` or `Op.CallStub` (which read outer `lumen_fp`).
InlinePropSiteLowersDirect(env: &runtime.Env, ledger: &tier.ClusterLedger, callee_fn: u32, rec: &lumen.CodeRecord, ins: &lumen.DecodedInstr, pc: u32): bool {
    is_set := ins.op == ops.Op.SetNamed
    if ins.operand_count != 4 {
        return false
    }
    ci := ins.operands[if is_set { 1 } else { 2 }].val
    if ci < 0 || ci >= i64(rec.consts.Len()) {
        return false
    }
    cent := rec.consts.Get(Trunc[u32](ci)) else { return false }
    if cent.tag != lumen.ConstTag.Atom || cent.u32_a == 0 {
        return false
    }
    key_atom := cent.u32_a
    sites := env.jobs.ray_ic.props.Items()
    if sites.Len() == 0 {
        return false
    }
    slot := ic.LookupPropSlot(sites, callee_fn, pc, env.realm.Id(), 0)
    if slot < 0 || slot >= sites.Len() {
        return false
    }
    site := sites[slot]
    if site.fn_index != callee_fn || site.pc != pc || site.key_atom != key_atom ||
        site.realm_id != env.realm.Id() || site.megamorphic {
        return false
    }
    n := Cast[int](site.count)
    if n < 1 || n > ic.RayIcPolyMax {
        return false
    }
    led := ledger.ReadWord(callee_fn, pc)
    ic_miss_bit := helios.BuildLedgerBit(helios_ir.CheckKind.IcMiss)
    case_miss_bit := helios.BuildLedgerBit(helios_ir.CheckKind.CaseMiss)
    if (led & (ic_miss_bit | case_miss_bit)) != 0 {
        return false
    }
    if !is_set && n == 1 && (site.entries[0].kind == ic.PropKindStringLength || site.entries[0].kind == ic.PropKindStringProto) {
        return (led & helios.BuildLedgerBit(helios_ir.CheckKind.String)) == 0
    }
    pver := env.realm.ProtoVersion()
    for i in 0..n {
        ent := site.entries[i]
        if ent.shape_id == 0 {
            return false
        }
        srec := env.ss.GetShape(ent.shape_id)
        if !srec.IsValid() || (srec.flags & shape.ShapeFlagExoticGet) != 0 ||
            srec.instance_type == shape.InstanceSharedStruct || srec.instance_type == shape.InstanceSharedArray {
            return false
        }
        arm_ok := match ent.kind {
            ic.PropKindOwnInline | ic.PropKindOwnOverflow { !is_set || ent.writable }
            ic.PropKindProtoInline | ic.PropKindProtoOverflow {
                // LowReadObjectPrototype emits two shape checks and a slot
                // read. Never admit a site needing a generic outer frame.
                blocked := helios.BuildLedgerBit(helios_ir.CheckKind.Shape) | helios.BuildLedgerBit(helios_ir.CheckKind.Object)
                reject := shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagIntegerIndexed
                if is_set || n != 1 || (led & blocked) != 0 || !helios.IsImmediatePrototypeSlot(&ent) ||
                    srec.instance_type != shape.InstanceOrdinary || (srec.flags & reject) != 0 ||
                    !realm.IsObjectProto(srec.prototype) {
                    false
                } else {
                    holder := env.ss.GetShape(ent.proto_shapes[0])
                    holder.IsValid() && holder.instance_type == shape.InstanceOrdinary && (holder.flags & reject) == 0
                }
            }
            ic.PropKindAbsent {
                !is_set && (ent.chain_len == 0 || (ent.chain_len == 1 && ent.proto_intrinsic > 0 && ent.proto_shapes[0] != 0))
            }
            ic.PropKindAddInline {
                if !is_set || !ent.writable || ent.target_shape_id == 0 || ent.proto_version != pver {
                    false
                } else {
                    trec := env.ss.GetShape(ent.target_shape_id)
                    subspace := env.realm.Subspace()
                    var ok := srec.realm_subspace == subspace &&
                        trec.IsValid() && (trec.flags & shape.ShapeFlagExoticGet) == 0 &&
                        trec.instance_type != shape.InstanceSharedStruct && trec.instance_type != shape.InstanceSharedArray
                    if ok {
                        k_opt := match prop.AtomPropertyKey(env.s.Cells(), key_atom) {
                            .Named(k) { some(k) }
                            .Index(i: _) { none }
                        }
                        if k := k_opt {
                            var cur_rec := srec
                            var hop: int = 0
                            for {
                                p := env.realm.ResolveShapePrototype(&cur_rec, &*env.realm) else {
                                    ok = false
                                    break
                                }
                                if word.IsNull(p) {
                                    if hop != Cast[int](ent.chain_len) {
                                        ok = false
                                    }
                                    break
                                }
                                if !word.IsObject(p) || hop >= Cast[int](ent.chain_len) || hop >= ic.MaxRayProtoHops {
                                    ok = false
                                    break
                                }
                                p_idx := word.RefIndex(p)
                                c2 := env.s.Cells()
                                if !runtime.HasValidRayHeader(c2.bt, p_idx) {
                                    ok = false
                                    break
                                }
                                p_sid := c2.bt.CellLoadShapeId(c2.c, p_idx, cage.ObjectHeaderBytes)
                                p_rec := env.ss.GetShape(p_sid)
                                if !runtime.IsPlainAddInlineProtoShape(&p_rec, subspace) ||
                                    (p_rec.instance_type == shape.InstanceArray && key_atom == env.names.length) ||
                                    env.ss.LookupOwn(p_sid, &p_rec, k.Index(), k.hash).found.IsSome() {
                                    ok = false
                                    break
                                }
                                hop = hop + 1
                                cur_rec = p_rec
                            }
                        } else {
                            ok = false
                        }
                    }
                    ok
                }
            }
            _ { false }
        }
        if !arm_ok {
            return false
        }
    }
    return true
}

// True when a `GetKeyed` site inside an inlined callee is guaranteed to lower cleanly in `LowRayKeyed`
// without emitting `Op.CallGeneric`.
InlineKeyedSiteLowersDirect(env: &runtime.Env, ledger: &tier.ClusterLedger, callee_fn: u32, pc: u32): bool {
    sites := env.jobs.ray_ic.keyed.Items()
    if sites.Len() == 0 {
        return false
    }
    slot := ic.SiteSlot(callee_fn, pc, Trunc[u32](sites.Len() - 1))
    if slot < 0 || slot >= sites.Len() {
        return false
    }
    site := sites[slot]
    if site.fn_index != callee_fn || site.pc != pc || site.megamorphic || site.count != 1 {
        return false
    }
    ent := site.entries[0]
    if ent.shape_id == 0 {
        return false
    }
    srec := env.ss.GetShape(ent.shape_id)
    if !srec.IsValid() || (srec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagIntegerIndexed)) != 0 ||
        srec.instance_type == shape.InstanceSharedStruct || srec.instance_type == shape.InstanceSharedArray {
        return false
    }
    dense_ok := match ent.elem_kind {
        elements.KindPackedInt32 | elements.KindPackedRef32 | elements.KindPackedDouble |
            elements.KindPackedAny | elements.KindHoleyAny { true }
        _ { false }
    }
    if !dense_ok {
        return false
    }
    led := ledger.ReadWord(callee_fn, pc)
    bad_mask := helios.BuildLedgerBit(helios_ir.CheckKind.Object) |
        helios.BuildLedgerBit(helios_ir.CheckKind.Int32) |
        helios.BuildLedgerBit(helios_ir.CheckKind.Shape) |
        helios.BuildLedgerBit(helios_ir.CheckKind.Bounds) |
        helios.BuildLedgerBit(helios_ir.CheckKind.ElementsKind) |
        helios.BuildLedgerBit(helios_ir.CheckKind.CaseMiss) |
        helios.BuildLedgerBit(helios_ir.CheckKind.NotHole)
    return (led & bad_mask) == 0
}

// Generalized live inlining eligibility check (`V2`): accepts capturing closures (`LdCell`/`StCell`/`LdCapture`),
// expanded arithmetic/bitwise/comparison/property/keyed/control bytecodes up to 96B / 24 regs, while proving
// zero `Op.CallGeneric` emission inside the inlined frame.
LiveInlineEligible(env: &runtime.Env, ledger: &tier.ClusterLedger, callee_fn: u32, rec: &lumen.CodeRecord, profs: []helios.SiteProfile): bool {
    if rec.suspends.Len() != 0 || rec.handlers.Len() != 0 || rec.reg_count > LiveInlineMaxRegs ||
        rec.code.Len() == 0 || rec.code.Len() > LiveInlineMaxBytes {
        return false
    }
    kind_ok := match rec.kind {
        .Normal | .Arrow | .Method | .Getter | .Setter { true }
        _ { false }
    }
    if !kind_ok || (rec.flags & (lumen.FlagHasDirectEval | lumen.FlagUsesDynEnv | lumen.FlagArgsMapped)) != 0 {
        return false
    }
    if rec.captures.Len() > Cast[int](closure.MaxInlineCaptures) {
        return false
    }
    for cap in &rec.captures {
        if cap.src_kind == lumen.CaptureSrc.ImportCell {
            return false
        }
    }
    int_fail_mask := helios.BuildLedgerBit(helios_ir.CheckKind.Int32) |
        helios.BuildLedgerBit(helios_ir.CheckKind.NoOverflow) |
        helios.BuildLedgerBit(helios_ir.CheckKind.NotMinusZero)
    any_fail_mask := helios.BuildLedgerBit(helios_ir.CheckKind.Number) |
        helios.BuildLedgerBit(helios_ir.CheckKind.CaseMiss) |
        helios.BuildLedgerBit(helios_ir.CheckKind.String) |
        helios.BuildLedgerBit(helios_ir.CheckKind.Object)
    cl := env.s.Cells()
    code := rec.code.Items()
    var pc: u32 = 0
    for int(pc) < code.Len() {
        ins := lumen.DecodeInstruction(code, pc) else { return false }
        match ins.op {
            .Mov | .LdUndef | .LdNull | .LdTrue | .LdFalse | .LdInt |
                .LdCallee | .LdNewTarget | .Not | .IsUndef | .IsUndefOrNull |
                .Jmp | .JmpFalse | .JmpTrue | .JmpNullish | .JmpUndef | .Return {}
            .LdCapture | .LdCell | .StCell | .LdCellChecked | .StCellChecked {}
            .LdConst {
                if ins.operand_count != 2 || ins.operands[1].val < 0 {
                    return false
                }
                ent := rec.consts.Get(Trunc[u32](ins.operands[1].val)) else { return false }
                const_ok := match ent.tag {
                    .Int32 | .Double { true }
                    .Atom { ent.u32_a != 0 && ent.u32_a != runtime.NoAtom && (cl.Gc(ent.u32_a) & cage.GcPublic) != 0 }
                    _ { false }
                }
                if !const_ok {
                    return false
                }
            }
            .Add | .AddImm | .Sub | .SubImm | .Mul | .Div | .Mod |
                .Neg | .BitNot | .BitOr | .BitAnd | .BitXor | .Shl | .Sar | .Shr | .Inc | .Dec |
                .Eq | .StrictEq | .Ne | .StrictNe | .Lt | .Le | .Gt | .Ge {
                var slot := -1
                for oi in 0..int(ins.operand_count) {
                    if ins.operands[oi].kind == sem.OperandKind.Slot {
                        slot = int(ins.operands[oi].val)
                        break
                    }
                }
                if slot < 0 || slot >= profs.Len() {
                    return false
                }
                sp := profs[slot]
                if (sp.types & (sem.FbAny | sem.FbString)) != 0 || (sp.ledger & any_fail_mask) != 0 {
                    return false
                }
                if sp.types == sem.FbInt32 && (sp.ledger & int_fail_mask) != 0 {
                    return false
                }
            }
            .GetNamed | .SetNamed {
                if !InlinePropSiteLowersDirect(env, ledger, callee_fn, rec, &ins, pc) {
                    return false
                }
            }
            .GetKeyed {
                if !InlineKeyedSiteLowersDirect(env, ledger, callee_fn, pc) {
                    return false
                }
            }
            .Call | .CallUndefThis {
                run := if ins.op == ops.Op.Call { 3 } else { 2 }
                if int(ins.operand_count) <= run + 1 || ins.operands[run].count > u32(masm.JsCallMaxArgs) {
                    return false
                }
            }
            _ { return false }
        }
        if ins.len == 0 {
            return false
        }
        pc += ins.len
    }
    return true
}

// Collects merged call-site samples for `caller` from BOTH Ray (`hot.calls`) and Glint (`glint_fns[i].ic_table`).
LiveTierState.HarvestCallSamples(&self, a: &Arena, caller: u32, rec: &lumen.CodeRecord): List[LiveCallSite] from a {
    var out := List[LiveCallSite].New(a)
    for hot in &self.hot_fns {
        if hot.fn_index == caller {
            for s in &hot.calls {
                out.Push(*s) else { break }
            }
            break
        }
    }
    var gi := self.glint_fns.Len()
    for gi > 0 {
        gi -= 1
        gf := &self.glint_fns[gi]
        if gf.fn_index != caller || gf.freed || gf.ic_table.Len() == 0 {
            continue
        }
        tbl := gf.ic_table
        code := rec.code.Items()
        var pc: u32 = 0
        for int(pc) < code.Len() {
            ins := lumen.DecodeInstruction(code, pc) else { break }
            if ins.op == ops.Op.Call || ins.op == ops.Op.CallUndefThis {
                run := if ins.op == ops.Op.Call { 3 } else { 2 }
                if int(ins.operand_count) > run + 1 && ins.operands[run + 1].kind == sem.OperandKind.Slot {
                    s := int(ins.operands[run + 1].val)
                    if s >= 0 && s * 2 + 1 < tbl.Len() {
                        // relaxed; monotonic 2-target feedback table updated atomically via LOCK CMPXCHG in Glint
                        w0 := tbl[s * 2].Load(atomic.Relaxed)
                        // relaxed; paired second target slot updated monotonically via LOCK CMPXCHG in Glint
                        w1 := tbl[s * 2 + 1].Load(atomic.Relaxed)
                        if w0 == GlintCallMegaSentinel {
                            MergeCallSample(mut out, Trunc[u32](s), 0, true)
                        } else if w0 > 0 {
                            MergeCallSample(mut out, Trunc[u32](s), Trunc[u32](w0 -% 1), false)
                            if w1 == GlintCallMegaSentinel {
                                MergeCallSample(mut out, Trunc[u32](s), 0, true)
                            } else if w1 > 0 {
                                MergeCallSample(mut out, Trunc[u32](s), Trunc[u32](w1 -% 1), false)
                            }
                        }
                    }
                }
            }
            if ins.len == 0 {
                break
            }
            pc += ins.len
        }
        break
    }
    return out
}

// Populates call-target profiles on `caller_profiles` and appends eligible callees into `out.targets`.
LiveTierState.PopulateInlineSites(
    &self,
    a: &Arena,
    env: &runtime.Env,
    root_caller: u32,
    caller: u32,
    outer: &lumen.CodeRecord,
    caller_profiles: mut []helios.SiteProfile,
    out: mut LiveCallees,
    depth: int,
): layout.CompileError!void {
    sites := self.HarvestCallSamples(a, caller, outer)
    for site in &sites {
        if site.megamorphic || site.ntargets == 0 || site.ntargets > 2 || int(site.slot) >= caller_profiles.Len() {
            continue
        }
        // Check call site's argument count in `outer` (rebuilt inline frames carry only declared arguments).
        var site_argc: u32 = 0
        var has_call := false
        code := outer.code.Items()
        var pc: u32 = 0
        for int(pc) < code.Len() {
            ins := lumen.DecodeInstruction(code, pc) else { break }
            if ins.op == ops.Op.Call || ins.op == ops.Op.CallUndefThis {
                run := if ins.op == ops.Op.Call { 3 } else { 2 }
                if ins.operands[run + 1].val == i64(site.slot) {
                    site_argc = ins.operands[run].count
                    has_call = true
                    break
                }
            }
            if ins.len == 0 {
                break
            }
            pc += ins.len
        }
        if !has_call {
            continue
        }
        n := Cast[int](site.ntargets)
        var all_ok := true
        var shapes: [2]helios.FunctionShapeId = [helios.NoFunctionShape, helios.NoFunctionShape]
        for ti in 0..n {
            tgt := site.targets[ti]
            if tgt == caller || tgt == root_caller || self.IsDebugDisabled(tgt) {
                all_ok = false
                break
            }
            rec := ReadVerifiedHeliosRecord(a, &*env.code, tgt) else {
                all_ok = false
                break
            }
            if site_argc > u32(rec.param_count) {
                all_ok = false
                break
            }
            empty: [0]helios.SiteProfile = []
            (img: _, profs: child) := PrepareHeliosProfiles(a, env, &self.ledger, tgt, &empty) else {
                all_ok = false
                break
            }
            if !LiveInlineEligible(env, &self.ledger, tgt, &rec, child[..]) {
                all_ok = false
                break
            }
            if n > 1 {
                sh := ResolveNormalClosureShape(env, &rec)
                if sh.Raw() == 0 {
                    all_ok = false
                    break
                }
                shapes[ti] = sh
            }
        }
        if !all_ok {
            continue
        }
        caller_profiles[int(site.slot)].ntargets = site.ntargets
        for ti in 0..n {
            tgt := site.targets[ti]
            caller_profiles[int(site.slot)].targets[ti] = tgt
            var existing_idx := -1
            for oi in 0..out.targets.Len() {
                if out.targets[oi].index == tgt {
                    existing_idx = oi
                    break
                }
            }
            if existing_idx >= 0 {
                if n > 1 && out.targets[existing_idx].closure_shape.Raw() == 0 {
                    out.targets[existing_idx].closure_shape = shapes[ti]
                }
                continue
            }
            rec := try ReadVerifiedHeliosRecord(a, &*env.code, tgt)
            empty: [0]helios.SiteProfile = []
            (img: _, profs: child) := try PrepareHeliosProfiles(a, env, &self.ledger, tgt, &empty)
            if depth > 1 {
                try self.PopulateInlineSites(a, env, root_caller, tgt, &rec, child, out, depth - 1)
            }
            out.targets.Push(LiveInlineTarget(index: tgt, rec: rec, profiles: child, closure_shape: shapes[ti])) else {
                fail helios_ir.LimitError()
            }
        }
    }
}

LiveTierState.InlineInputs(&self, a: &Arena, env: &runtime.Env, caller: u32, outer: &lumen.CodeRecord,
    profiles: mut []helios.SiteProfile): layout.CompileError!LiveCallees from a {
    var out := LiveCallees(targets: List[LiveInlineTarget].New(a))
    try self.PopulateInlineSites(a, env, caller, caller, outer, profiles, mut out, 2)
    return out
}
