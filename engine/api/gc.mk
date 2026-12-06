// Why: entered agents need nursery attachment, post-collection heap verification, and prototype-pin checks.
// What: NurseryWanted, AttachAgentNursery, and VerifyAgentHeap.
// How: attaches the moving nursery after realm intrinsics are pre-tenured in old space and walks cells under HV1 checks when enabled.

import oct_exec.runtime
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object.bigint
import oct_object.closure
import oct_object.elements

/// The stress bits that ask for a moving nursery: HV1 after every collection (every octavian_check run) and the modes that
/// name a nursery collection.
const NurseryStressBits: u32 = halo.StressVerifyHeap | halo.StressGcEveryAlloc | halo.StressGcEveryN | halo.StressNurseryEverySafepoint | halo.StressPublishAll | halo.StressPrivateIntoPublic

/// True when the run asks for a moving nursery (enabled by default).
NurseryWanted(stress: u32, blocks: u32): bool {
    _ = stress
    _ = blocks
    return true
}

/// Attaches the agent's nursery to its frame loop after the realm's installation, so the intrinsics stay in
/// old space, when the run asks for it (`NurseryWanted`); `blocks` fixes its size (`--nursery=<blocks>`,
/// NU1), 0 leaving NU1's adaptation.
AttachNursery(env: mut runtime.Env, blocks: u32) {
    if !NurseryWanted(env.s.agent_cx.stress, blocks) {
        return
    }
    if blocks != 0 {
        env.s.nursery.FixCapacity(blocks)
    }
    env.realm.SealIntrinsics()
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
}

/// The verifier the safepoint runs after each collection: HV1's check under the `verify-heap` stress bit, which the
/// checking roots set by default (`oct_checking.stress`), else none.
AfterCollectCheck(stress: u32): ?fn(mut runtime.Env): void {
    if (stress & halo.StressVerifyHeap) == 0 {
        return none
    }
    return some(CheckAfterCollect)
}

/// HV1 after a nursery collection or old-phase change (HV1, 's moving-collector check): the cell walk, which reports a
/// `forwarded` bit left behind (O6) and every structure check of the cluster's verifier hooks; the generational
/// check (every old cell naming a nursery cell is remembered); and the root census, every root naming a cell
/// start in a live block (RT1). A failure sets the agent's integrity flag, which the host reports (`Inside.HeapLost`).
CheckAfterCollect(env: mut runtime.Env) {
    var sc := env.scratch.Sub() else {
        env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
        return
    }
    defer sc.Free()
    phase := env.cycle.Phase()
    if phase == halo.PhaseEvacuating || phase == halo.PhaseSweeping {
        unswept := env.cycle.UnsweptBlocks(&sc) else {
            env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
            return
        }
        unswept_opt: ?&Map[u32, bool] = if unswept.Len() > 0 { some(&unswept) } else { none }
        if !HeapWalkOk(&sc, &*env, unswept_opt) || !RootsOk(env, unswept_opt) {
            env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
        }
        return
    }
    if !HeapWalkOk(&sc, &*env, none) || !RootsOk(env, none) {
        env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagIntegrity
    }
}

CheckLiveWithShape(ctx: uint, idx: u32, sid: u32): u32 {
    if sid >= trusted.FirstDynamicShapeId || (elements.IsStoreLayout(sid) && sid != elements.LayoutDictionaryStore) {
        return trusted.VerifyCheckCell(ctx, idx, elements.CheckElementsCell)
    }
    if sid == closure.DynEnvLayout {
        return trusted.VerifyCheckCell(ctx, idx, closure.CheckDynEnv)
    }
    if sid == bigint.FormBigInt {
        return trusted.VerifyCheckCell(ctx, idx, bigint.CheckBigIntCell)
    }
    return cx.CheckPassed
}

CheckDeadWithShape(ctx: uint, idx: u32, sid: u32): u32 {
    if sid >= trusted.FirstDynamicShapeId || (elements.IsStoreLayout(sid) && sid != elements.LayoutDictionaryStore) {
        return trusted.VerifyCheckCell(ctx, idx, elements.CheckDeadElementsCell)
    }
    if sid == closure.DynEnvLayout {
        return trusted.VerifyCheckCell(ctx, idx, closure.CheckDeadDynEnv)
    }
    if sid == bigint.FormBigInt {
        return trusted.VerifyCheckCell(ctx, idx, bigint.CheckBigIntCell)
    }
    return cx.CheckPassed
}

/// The cell walk and the generational check over the agent's heap.
HeapWalkOk(a: &Arena, env: &runtime.Env, unswept: ?&Map[u32, bool]): bool {
    n := &*env.s.nursery
    v := walk.HeapView(
        c: env.s.c,
        bt: &*env.s.bt,
        shapes: env.ss.Table(),
        types: env.types,
        open_top: n.OpenTop(&*env.s.agent_cx),
        open_block: n.OpenBlock(),
    )
    vctx := trusted.VerifyContext.New(v.c, v.bt, v.shapes)
    hooks := ClusterVerifyHooks(vctx.Ctx())
    dead_hooks := cx.VerifyHooks(ctx: hooks.ctx, shape_checksum: none, check_object: some(CheckDeadObject), check_shape: none)
    res := verify.CheckWalkAndRememberedFastWithUnswept(a, &v, &hooks, &dead_hooks, CheckLiveWithShape, CheckDeadWithShape, &*env.s.bctx, unswept) else {
        return false
    }
    return res.walk_report.Ok() && res.gen_report.Ok() && ShapePrototypesOk(env)
}

/// HV1 checks the immutable fields skipped by the nursery root scanner: each prototype is a live object start
/// with a stable index. A pinned nursery prototype is already promoted at this point.
ShapePrototypesOk(env: &runtime.Env): bool {
    if agent := env.agent {
        bt := &*env.s.bt
        var i: u32 = 0
        for i < agent.ObjectProtoCount() {
            w := env.ss.ObjectProtoAt(agent, i)
            if word.IsObject(w) {
                idx := word.RefIndex(w)
                hdr := bt.ReadCell(env.s.c, idx, cage.ObjectHeaderBytes) else {
                    return false
                }
                desc := bt.GetDesc(idx >> 12)
                gc := hdr.U8(cage.OffGc)
                public := (gc & cage.GcPublic) != 0 || desc.state == trusted.BlockStatePublic || desc.state == trusted.BlockStateImage
                if desc.state == trusted.BlockStateNursery || (!public && ((gc & cage.GcPinned) == 0 || desc.owner != agent.Id())) {
                    return false
                }
                if env.ss.Table().RefExact(hdr.U32(cage.OffShapeId)).IsNone() {
                    return false
                }
            }
            i = i +% 1
        }
    }
    return true
}

/// RT1's census checks the nursery remembered roots (plus secondary realms, Env.global_object, and RootScope)
/// and, after old marking begins, all full-scope roots.
RootsOk(env: mut runtime.Env, unswept: ?&Map[u32, bool]): bool {
    var sc := env.scratch.Sub() else {
        return false
    }
    defer sc.Free()
    var rs_buf := List[u64].New(&sc)
    defer {
        _ = rs_buf.Done()
    }
    var native_buf := List[u64].New(&sc)
    defer {
        _ = native_buf.Done()
    }
    if !runtime.SnapshotRootScope(env.root_scope, mut rs_buf) {
        return false
    }
    if !runtime.SnapshotEnvNativeRoots(&*env, mut native_buf) {
        return false
    }
    var src := runtime.AgentRoots.OfFullWithNative(
        mut *env.realm,
        mut *env.jobs,
        env.ss,
        env.agent,
        mut env.global_object,
        mut rs_buf,
        mut native_buf,
    )
    var ci := verify.CensusInput[runtime.AgentRoots](
        c: env.s.c,
        bt: &*env.s.bt,
        agent_cx: mut *env.s.agent_cx,
        vs: mut *env.vs,
        code_table: &*env.code,
        source: mut src,
        trusted_rem: &*env.trusted_rem,
        remembered: env.s.bctx.RememberedLen(),
    )
    census := verify.TakeCensusWithUnswept(mut ci, halo.ScanScope.Nursery, unswept) else {
        return false
    }
    if census.dangling != 0 {
        return false
    }
    if env.cycle.Markings() != 0 || env.cycle.Phase() != halo.PhaseIdle {
        full := verify.TakeCensusWithUnswept(mut ci, halo.ScanScope.Full, unswept) else {
            return false
        }
        return full.dangling == 0
    }
    return true
}
