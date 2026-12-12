// Why: batch native-class registration, WeakMember GC clearing, generational job pins, cyclic ES modules, stale JIT queue suppression, and debugger edge cases need targeted tests.
// What: tests for batch DFS RegisterNativeClasses, WeakMember clearing, PinJobRootGen ABA immunity, DrainJobs TERM preservation, cyclic A<->B modules, stale bg_ring refusal, and StepWithDebugCore/StepOver.
// How: constructs targeted adversarial scenarios around native layouts, cyclic module evaluation, and debug-copy stepping.

import oct_base.sync
import oct_exec.ray
import oct_exec.runtime
import oct_heap.halo
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.verify
import oct_heap.word
import oct_jit.rt
import std.atomic
import std.dyn

// ---- NativeClassRegistry batch DFS, validation, and WeakMember Halo GC ----

const RevNoSlots: []BrandSlotDesc = []

const RevRootASlots: []BrandSlotDesc = [
    BrandSlotDesc(
        name: "aVal",
        slot_index: 0,
        member_offset: NativeMemberSlotOffset(0),
        has_getter: true,
        has_setter: true,
        is_ref_slot: false,
        is_weak_slot: false,
    ),
]

const RevWeakSlots: []BrandSlotDesc = [
    BrandSlotDesc(
        name: "strongRef",
        slot_index: 0,
        member_offset: NativeMemberSlotOffset(0),
        has_getter: true,
        has_setter: true,
        is_ref_slot: true,
        is_weak_slot: false,
    ),
    BrandSlotDesc(
        name: "weakRef",
        slot_index: 1,
        member_offset: NativeMemberSlotOffset(1),
        has_getter: true,
        has_setter: true,
        is_ref_slot: false,
        is_weak_slot: true,
    ),
]

const RevBadOffsetSlots: []BrandSlotDesc = [
    BrandSlotDesc(
        name: "oob",
        slot_index: 0,
        member_offset: 800,
        has_getter: true,
        has_setter: false,
        is_ref_slot: false,
        is_weak_slot: false,
    ),
]

const RevBadAlignSlots: []BrandSlotDesc = [
    BrandSlotDesc(
        name: "unaligned",
        slot_index: 0,
        member_offset: 34,
        has_getter: true,
        has_setter: false,
        is_ref_slot: false,
        is_weak_slot: false,
    ),
]

BodyReviewB1AndB4(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref

    // 1. Out-of-order batch registration with multiple roots and branches assigns final DFS class_ids ONCE.
    var batch: [5]NativeClassDesc = [
        NativeClassDesc(
            name: "GrandA",
            parent_name: "ChildA1",
            member_count: 2,
            weak_slot_mask: 0,
            has_external: false,
            brand_slots: RevNoSlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
        NativeClassDesc(
            name: "RootA",
            parent_name: "",
            member_count: 1,
            weak_slot_mask: 0,
            has_external: false,
            brand_slots: RevRootASlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
        NativeClassDesc(
            name: "ChildA1",
            parent_name: "RootA",
            member_count: 1,
            weak_slot_mask: 0,
            has_external: false,
            brand_slots: RevNoSlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
        NativeClassDesc(
            name: "RootB",
            parent_name: "",
            member_count: 2,
            weak_slot_mask: 2,
            has_external: false,
            brand_slots: RevWeakSlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
        NativeClassDesc(
            name: "ChildA2",
            parent_name: "RootA",
            member_count: 1,
            weak_slot_mask: 0,
            has_external: false,
            brand_slots: RevNoSlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
    ]
    ids := w.RegisterNativeClasses(w.a, &batch) else {
        p.Check(false)
        return
    }
    p.Check(ids.Len() == 5)
    grand_a := ids.Items()[0]
    root_a := ids.Items()[1]
    child_a1 := ids.Items()[2]
    root_b := ids.Items()[3]
    child_a2 := ids.Items()[4]

    // RootA subtree is contiguous and completely disjoint from RootB!
    p.Check(root_a != root_b)
    p.Check(grand_a != root_b && child_a1 != root_b && child_a2 != root_b)

    // 2. Reject single-class subclassing of non-trailing RootA (would shift RootB's class_id!).
    var shift_rejected := false
    _ = w.RegisterNativeClass(NativeClassDesc(
        name: "ShiftBad",
        parent_name: "RootA",
        member_count: 1,
        weak_slot_mask: 0,
        has_external: false,
        brand_slots: RevNoSlots,
        methods: EmptyNativeClassMethods,
        ctor: none,
        trace: none,
    )) else {
        shift_rejected = true
        u32(0)
    }
    p.Check(shift_rejected)

    // 3. Reject member_count < parent.member_count and OOB/unaligned BrandSlot offsets!
    var shrink_rejected := false
    _ = w.RegisterNativeClass(NativeClassDesc(
        name: "ShrinkBad",
        parent_name: "RootB",
        member_count: 1,
        weak_slot_mask: 0,
        has_external: false,
        brand_slots: RevNoSlots,
        methods: EmptyNativeClassMethods,
        ctor: none,
        trace: none,
    )) else {
        shrink_rejected = true
        u32(0)
    }
    p.Check(shrink_rejected)

    var oob_rejected := false
    _ = w.RegisterNativeClass(NativeClassDesc(
        name: "OobBad",
        parent_name: "",
        member_count: 1,
        weak_slot_mask: 0,
        has_external: false,
        brand_slots: RevBadOffsetSlots,
        methods: EmptyNativeClassMethods,
        ctor: none,
        trace: none,
    )) else {
        oob_rejected = true
        u32(0)
    }
    p.Check(oob_rejected)

    var align_rejected := false
    _ = w.RegisterNativeClass(NativeClassDesc(
        name: "AlignBad",
        parent_name: "",
        member_count: 1,
        weak_slot_mask: 0,
        has_external: false,
        brand_slots: RevBadAlignSlots,
        methods: EmptyNativeClassMethods,
        ctor: none,
        trace: none,
    )) else {
        align_rejected = true
        u32(0)
    }
    p.Check(align_rejected)

    // Allocate instances of GrandA and RootB -> verify zero brand confusion + post-alloc subclass rejection.
    inst_ga := w.AllocOldNativeInstance(grand_a, 1) else {
        p.Check(false)
        return
    }
    inst_b := w.AllocOldNativeInstance(root_b, 2) else {
        p.Check(false)
        return
    }
    p.Check(w.NativeIsInstance(inst_ga, root_a))
    p.Check(w.NativeIsInstance(inst_ga, child_a1))
    p.Check(!w.NativeIsInstance(inst_ga, root_b))
    p.Check(!w.NativeIsInstance(inst_b, root_a))

    // Reject single-class subclassing after any instance has been allocated (even on trailing root!).
    var post_alloc_rejected := false
    _ = w.RegisterNativeClass(NativeClassDesc(
        name: "PostAllocSub",
        parent_name: "RootB",
        member_count: 2,
        weak_slot_mask: 2,
        has_external: false,
        brand_slots: RevNoSlots,
        methods: EmptyNativeClassMethods,
        ctor: none,
        trace: none,
    )) else {
        post_alloc_rejected = true
        u32(0)
    }
    p.Check(post_alloc_rejected)

    w.SetGlobal("instGA", inst_ga) else {
        p.Check(false)
        return
    }
    w.SetGlobal("instB", inst_b) else {
        p.Check(false)
        return
    }

    // 4. Cross-class brand check refuses RootA's `aVal` getter on RootB instance with TypeError!
    // 5. WeakMember slot (`instB.weakRef`) returns target while live, and clears to `undefined` after Halo GC!
    v1 := w.Eval(
        "b1_b4_live.js",
        "instGA.aVal = 99; let crossErr = false; try { Object.getOwnPropertyDescriptor(RootA.prototype, 'aVal').get.call(instB); } catch (e) { crossErr = (e instanceof TypeError); } instB.strongRef = { keep: 777 }; let tmp = { ephemeral: 123 }; instB.weakRef = tmp; const sawLive = (instB.weakRef && instB.weakRef.ephemeral === 123); tmp = null; (instGA.aVal === 99 && crossErr && sawLive) ? 1 : 0",
    ) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(v1) && word.UnboxInt32(v1) == 1)

    // Verify TraceNativeGraph traces ONLY strong slot 0 on instB (not weak slot 1)!
    tr := w.TraceNativeGraph(w.GetGlobal("instB") else { word.Undefined }) else {
        p.Check(false)
        return
    }
    p.Check(tr.visited == 2)

    // Clear KeptObjects + run full Halo GC -> `instB.weakRef` MUST clear to `undefined` while `instB.strongRef.keep === 777`!
    w.MicrotaskCheckpoint() else {}
    w.RequestFullCollection()
    _ = w.Eval("churn_gc.js", "let s = ''; for (let i = 0; i < 4000; i++) { s = 'x' + i; } s.length;") else {}
    w.RequestFullCollection()
    _ = w.Eval("churn_gc2.js", "let s2 = ''; for (let i = 0; i < 2000; i++) { s2 = 'y' + i; } s2.length;") else {}

    v2 := w.Eval(
        "b4_after_gc.js",
        "(instB.weakRef === undefined && instB.strongRef && instB.strongRef.keep === 777) ? 1 : 0",
    ) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(v2) && word.UnboxInt32(v2) == 1)
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "O13 review [B-1]+[B-4]: batch RegisterNativeClasses, layout checks, and WeakMember Halo GC clearing" (sys: &System) {
    Assert(RunO13Embed(sys, halo.StressVerifyHeap, false, false, BodyReviewB1AndB4))
}

// ---- Generational PinJobRootGen ABA immunity + DrainJobs ScriptTerminated ----

O13TermDrainHook(host: ?dyn.SharedRef, ctx: u64, env: mut runtime.Env): bool {
    _ = host
    _ = ctx
    if ag := trusted.LendAgent(mut *env.s.agent_cx, env.pk) {
        var ag_v := ag
        var sy := sync.EngineSync.New()
        _ = ag_v.Defer(mut sy, runtime.InterruptTermBit)
    }
    return true
}

BodyReviewB9AndTermDrain(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref

    // 1. Pin v1 -> unpin -> pin v2 (recycles same slot index with bumped generation!).
    h1 := runtime.PinJobRootGen(mut w.env, word.BoxInt32(111)) else {
        p.Check(false)
        return
    }
    p.Check(runtime.GetPinnedJobRootGen(&w.env, h1) == word.BoxInt32(111))
    p.Check(runtime.UnpinJobRootGen(mut w.env, h1))
    // Double unpin MUST return false cleanly!
    p.Check(!runtime.UnpinJobRootGen(mut w.env, h1))

    h2 := runtime.PinJobRootGen(mut w.env, word.BoxInt32(222)) else {
        p.Check(false)
        return
    }
    // Recycled same low-32 slot index, DIFFERENT upper-32 generation tag!
    p.Check(Trunc[u32](h1) == Trunc[u32](h2))
    p.Check((h1 >> 32) != (h2 >> 32))
    // Stale handle h1 MUST NOT read, overwrite, or unpin h2!
    p.Check(runtime.GetPinnedJobRootGen(&w.env, h1) == word.Undefined)
    p.Check(!runtime.SetPinnedJobRootGen(mut w.env, h1, word.BoxInt32(999)))
    p.Check(!runtime.UnpinJobRootGen(mut w.env, h1))
    p.Check(runtime.GetPinnedJobRootGen(&w.env, h2) == word.BoxInt32(222))
    p.Check(runtime.UnpinJobRootGen(mut w.env, h2))

    // 2. Custom drain_microtasks returning `true` after TERM MUST surface Failure.Terminated!
    w.env.host_event_loop = some(HostEventLoopHooks(
        host: none,
        ctx: 0,
        wake: none,
        on_enqueue_microtask: none,
        drain_microtasks: some(O13TermDrainHook),
        async_context_snapshot: none,
        async_context_enter: none,
        async_context_leave: none,
    ))
    var got_term := false
    w.MicrotaskCheckpoint() else err {
        got_term = FailureOf(err) == Failure.Terminated
    }
    p.Check(got_term)
}

test "O13 review [B-9]+[N-Promote-1]: generational PinJobRootGen ABA safety and DrainJobs TERM preservation" (sys: &System) {
    Assert(RunO13Embed(sys, halo.StressVerifyHeap, false, false, BodyReviewB9AndTermDrain))
}

// ---- Cyclic ES module graph (A -> B -> A) live bindings + cached evaluation errors ----

struct RevCycHost {
    throw_loads: atomic.Atomic[u32]
}

RevCycResolve(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    referrer: u32,
    spec_word: word.Value,
    attrs_word: word.Value,
    out_id: mut u32,
): HostModuleStatus {
    _ = host
    _ = ctx
    _ = referrer
    _ = attrs_word
    var sc := env.scratch.Sub() else { return HostModuleStatus.Unsupported }
    defer sc.Free()
    spec := O13ReadWordStr(env, &sc, spec_word) else { return HostModuleStatus.Unsupported }
    if spec == "./cycA.mjs" {
        *out_id = 201
        return HostModuleStatus.Ok
    }
    if spec == "./cycB.mjs" {
        *out_id = 202
        return HostModuleStatus.Ok
    }
    if spec == "./throwInit.mjs" {
        *out_id = 203
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

RevCycLoad(host: ?dyn.SharedRef, ctx: u64, env: mut runtime.Env, mod_id: u32, payload: mut HostModuleSource): HostModuleStatus {
    _ = ctx
    _ = env
    payload.kind = HostModuleKind.Js
    var src: str = ""
    if mod_id == 201 {
        src = "import { fromB, readA } from './cycB.mjs'; export const fromA = 10; export const sumA = fromA + fromB; export function checkCycle() { return sumA * 100 + readA(); }"
    } else if mod_id == 202 {
        src = "import { fromA } from './cycA.mjs'; export const fromB = 20; export function readA() { return fromA; }"
    } else if mod_id == 203 {
        if h := host {
            _ = h.Get[RevCycHost]().throw_loads.FetchAdd(1, atomic.AcqRel)
        }
        src = "export const bad = 1; throw new Error('init-boom');"
    } else {
        return HostModuleStatus.Unsupported
    }
    for b in src.AsBytes() {
        payload.bytes.Push(b) else { return HostModuleStatus.Unsupported }
    }
    return HostModuleStatus.Ok
}

view struct RevCycCase {
    a: &Arena
    probe: &O13Probe
    host: &RevCycHost
}

RevCycEngineBody(e: mut Engine, sc: &Scope, c: &RevCycCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else {
        c.probe.Check(false)
        return
    }
    href := dyn.SharedRef.Of(c.host)
    hooks := EnterHooks(
        event_loop: none,
        module_hooks: some(HostModuleHooks(
            host: some(href),
            ctx: 0,
            resolve_module: some(RevCycResolve),
            load_module: some(RevCycLoad),
            init_import_meta: none,
            import_dynamic: none,
            ensure_can_compile_strings: none,
        )),
        promise_rejection: none,
        buffer_host: none,
    )
    var cr := c
    census := cl.EnterWithHooks(&*e, c.a, some(23), hooks, mut cr, fn(w: mut Inside, cref: mut &RevCycCase) {
        cc := *cref
        p := cc.probe
        // 1. Cyclic A <-> B links cleanly with zero stack overflow and live shared cells!
        ns_a := w.ImportModule("./cycA.mjs") else {
            p.Check(false)
            return
        }
        w.SetGlobal("cycNsA", ns_a) else {
            p.Check(false)
            return
        }
        v := w.Eval("cyc_check.js", "(cycNsA.sumA === 30 && cycNsA.checkCycle() === 3010) ? 1 : 0") else {
            p.Check(false)
            return
        }
        p.Check(word.IsInt32(v) && word.UnboxInt32(v) == 1)

        // 2. The canonical module id has a single evaluation. The next
        // host import must rethrow the same object without loading again.
        var threw1 := false
        _ = w.ImportModule("./throwInit.mjs") else {
            threw1 = true
            word.Undefined
        }
        p.Check(threw1)
        first := w.TakeException()
        p.Check(word.IsObject(first))
        pin := runtime.PinJobRootGen(mut w.env, first) else {
            p.Check(false)
            return
        }
        var threw2 := false
        _ = w.ImportModule("./throwInit.mjs") else {
            threw2 = true
            word.Undefined
        }
        p.Check(threw2)
        second := w.TakeException()
        p.Check(second == runtime.GetPinnedJobRootGen(&w.env, pin))
        p.Check(runtime.UnpinJobRootGen(mut w.env, pin))
        p.Check(cc.host.throw_loads.Load(atomic.Acquire) == 1)
        hv_v := w.HeapView()
        hv_vctx := trusted.VerifyContext.New(hv_v.c, hv_v.bt, hv_v.shapes)
        hv_hooks := ClusterVerifyHooks(hv_vctx.Ctx())
        hv_rep := verify.VerifyHeap(w.a, &hv_v, &hv_hooks, w.hv.sums) else {
            p.Check(false)
            return
        }
        if hv_rep.failures != 0 {
            fcode: u32 = match hv_rep.fault {
                .BadValue { 101 }
                .InternalSpecial { 102 }
                .DanglingRef { 103 }
                .NonObjectRef { 104 }
                .ObjectCheck { 105 }
                .ShapeCheck { 106 }
                .Checksum { 107 }
                _ { 199 }
            }
            cc.host.throw_loads.Store((fcode << 16) | hv_rep.failures, atomic.Release)
        }
        p.Check(hv_rep.failures == 0)
    }) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

test "O13 review [B-10]: cyclic ES modules (A <-> B) live bindings and cached module evaluation error identity" (sys: &System) {
    host := RevCycHost(throw_loads: atomic.Atomic[u32].New(0))
    probe := O13Probe(
        seen: atomic.Atomic[u32].New(0),
        failed: atomic.Atomic[u32].New(0),
        first_fail: atomic.Atomic[u32].New(0),
        census_blocks: atomic.Atomic[u64].New(99),
    )
    c := RevCycCase(a: sys.arena, probe: &probe, host: &host)
    Run[&RevCycCase](sys.arena, sys.io, Options.Default(), &c, RevCycEngineBody) else {
        Assert(false)
        return
    }
    if !(probe.Passed() && probe.census_blocks.Load(atomic.Relaxed) == 0) {
        sys.PrintErr("B10 FAIL: seen={s} failed={f} first_fail={ff} census={cb} extra={ex}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
            cb: probe.census_blocks.Load(atomic.Relaxed),
            ex: host.throw_loads.Load(atomic.Acquire),
        )) else {}
    }
    Assert(probe.Passed() && probe.census_blocks.Load(atomic.Relaxed) == 0)
}

// ---- Stale bg_ring entry refusal + modulo-2048 hot_ticks collision safety ----

BodyReviewB6BgAndCollision(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    if !rt.IsJsJitSupported() {
        p.Check(true)
        return
    }
    p.Check(TierSetMode(&w.env, rt.TierMode.GlintFirst))
    _ = w.Eval(
        "b6_jit.js",
        "function targetFn(n) { let s = 0; for (let i = 0; i < n; i++) { s = (s + i) | 0; } return s; } function helperFn(n) { let s = 0; for (let i = 0; i < n; i++) { s = (s + 1) | 0; } return s; } targetFn(500); targetFn(500); helperFn(10);",
    ) else {
        p.Check(false)
        return
    }
    // Locate compiled Glint `targetFn` in CodeTable.
    target_fi := FindGlobalJsFn(mut w.env, "targetFn") else {
        p.Check(false)
        return
    }
    if ent0 := w.env.code.GetFunction(target_fi) {
        if ent0.Kind() != trusted.CodeKindFnGlint {
            _ = TierUpGlint(mut w.env, target_fi) else {
                p.Check(false)
                return
            }
        }
    }

    // Enqueue stale bg_ring compile for `target_fi`, then invalidate `target_fi` AND a colliding `target_fi + 2048`!
    p.Check(TierEnqueueBgForTest(mut w.env, target_fi))
    p.Check(TierInvalidateForDebug(mut w.env, target_fi))
    p.Check(TierInvalidateForDebug(mut w.env, target_fi +% 2048))
    p.Check(TierIsDebugDisabled(mut w.env, target_fi))

    // Restoring ONLY the colliding `target_fi + 2048` MUST NOT re-enable `target_fi`!
    p.Check(TierRestoreNoDebug(mut w.env, target_fi +% 2048))
    p.Check(TierIsDebugDisabled(mut w.env, target_fi))

    // Running another hot function drains bg_ring; `target_fi` MUST remain strictly CodeKindRay!
    _ = w.Eval("b6_drain.js", "helperFn(600); helperFn(600); targetFn(600); targetFn(600);") else {
        p.Check(false)
        return
    }
    ent_after := w.env.code.GetFunction(target_fi) else {
        p.Check(false)
        return
    }
    p.Check(ent_after.Kind() == trusted.CodeKindRay)

    // Direct TierUpGlint on debug-disabled `target_fi` MUST also refuse!
    var direct_refused := false
    _ = TierUpGlint(mut w.env, target_fi) else {
        direct_refused = true
        u32(0)
    }
    p.Check(direct_refused)

    // Once `target_fi` itself restores, re-tiering succeeds cleanly!
    p.Check(TierRestoreNoDebug(mut w.env, target_fi))
    p.Check(!TierIsDebugDisabled(mut w.env, target_fi))
    _ = TierUpGlint(mut w.env, target_fi) else {
        p.Check(false)
        return
    }
    ent_restored := w.env.code.GetFunction(target_fi) else {
        p.Check(false)
        return
    }
    p.Check(ent_restored.Kind() == trusted.CodeKindFnGlint)
}

test "O13 review [B-6]: L8-16 stale bg_ring refusal and modulo-2048 hot_ticks collision safety" (sys: &System) {
    if !rt.IsJsJitSupported() {
        return
    }
    Assert(RunO13Embed(sys, halo.StressVerifyHeap, false, false, BodyReviewB6BgAndCollision))
}

// ---- Op.Debugger in StepWithDebugCore (RunInWithDebug) + StepOver on return in RunInWithDebugEnv ----

struct RevNonEnvDebuggerHandler {
    pauses: u32
}

impl ray.DebugPauseHandler for RevNonEnvDebuggerHandler {
    OnPause(
        mut self,
        cluster: mut runtime.ClusterDebugState,
        agent: mut runtime.AgentDebugState,
        vs: &stack.VmStack,
        ct: &trusted.CodeTable,
        info: &ray.DebugPauseInfo,
    ): ray.DebugAction {
        _ = cluster
        _ = agent
        _ = vs
        _ = ct
        _ = info
        self.pauses = self.pauses +% 1
        return ray.DebugAction.Continue
    }
}

RunScriptDebugNonEnvTest(w: mut Inside, dbg: mut DebuggerSession, rec: &DebugScriptRecord, handler: mut RevNonEnvDebuggerHandler): ?word.Value {
    _ = runtime.EnsureGlobalObject(mut w.env)
    e := w.env.code.GetFunction(rec.root_fn) else { return none }
    ray_entry := w.env.ray else { return none }
    var h := roots.Heap.New(mut *w.env.s.agent_cx, w.env.pk) else { return none }
    fp := h.Cx().vm_sp
    f := runtime.CallFrame(
        fn_index: rec.root_fn,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: 0,
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: w.env.global_object,
        realm: h.Cx().realm,
    )
    if runtime.PushFrame(mut h, mut *w.env.vs, &f) != word.Undefined {
        return none
    }
    runtime.Prologue(mut *w.env.vs, fp, e.Arity(), e.Regs(), 0)
    res := ray.RunInWithDebug(ray_entry.frame, mut w.env, mut dbg.cluster, mut dbg.agent, handler, fp, 0)
    if word.IsSentinel(res) {
        return none
    }
    return some(res)
}

BodyReviewB11DebuggerRegressions(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref

    // 1. `debugger;` through non-env `RunInWithDebug` (StepWithDebugCore) pauses & resumes with ZERO InternalError!
    var dbg1 := DebuggerSession.New(w.a, 1)
    dbg1.SetEnabled(true)
    rec1 := w.CompileScriptDebug(mut dbg1, "b11_dbg.js", "let x = 10;\ndebugger;\nx = x + 32;\nx;\n") else {
        p.Check(false)
        return
    }
    if img := w.env.code.States().Verified(rec1.root_fn) {
        _ = dbg1.cluster.PatchDebuggerStatements(mut dbg1.agent, rec1.root_fn, img.Bytes())
    }
    var h1 := RevNonEnvDebuggerHandler(pauses: 0)
    res1 := RunScriptDebugNonEnvTest(w, mut dbg1, &rec1, mut h1) else {
        p.Check(false)
        return
    }
    p.Check(h1.pauses == 1)
    p.Check(word.IsInt32(res1) && word.UnboxInt32(res1) == 42)

    // 2. `StepOver` issued while paused directly on `return` inside `leaf()` MUST flood caller and pause on `let y = x + 1;`!
    var dbg2 := DebuggerSession.New(w.a, 1)
    dbg2.SetEnabled(true)
    src2 := "function leaf() {\n  return 41;\n}\nfunction main() {\n  let x = leaf();\n  let y = x + 1;\n  return y;\n}\nmain();\n"
    rec2 := w.CompileScriptDebug(mut dbg2, "b11_ret.js", src2) else {
        p.Check(false)
        return
    }
    // Breakpoint directly on line 2 (return 41, inside `leaf, 1-based line=2, col=1).
    _ = w.SetBreakpointByUrl(mut dbg2, "b11_ret.js", 2, 1) else {
        p.Check(false)
        return
    }
    var acts2: [2]DebugAction = [DebugAction.StepOver, DebugAction.Continue]
    var h2 := O13StepScriptHandler(
        actions: &acts2,
        cursor: 0,
        paused_lines: List[u32].New(w.a),
        paused_fns: List[u32].New(w.a),
        meta: &dbg2.meta,
    )
    res2 := w.RunScriptDebugSplit(mut dbg2.cluster, mut dbg2.agent, false, &rec2, mut h2) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(res2) && word.UnboxInt32(res2) == 42)
    // Must pause TWICE: first on line 2 inside `leaf`, then after StepOver on return inside `main` (line 5, 6, 7)!
    p.Check(h2.paused_lines.Len() >= 2)
    if h2.paused_lines.Len() >= 2 {
        p.Check(h2.paused_lines.Items()[0] == 2)
        p.Check(h2.paused_fns.Items()[1] != h2.paused_fns.Items()[0])
    }
}

test "O13 review [B-11]: StepWithDebugCore Op.Debugger resume and RunInWithDebugEnv StepOver on return" (sys: &System) {
    Assert(RunO13Embed(sys, halo.StressVerifyHeap, false, false, BodyReviewB11DebuggerRegressions))
}
