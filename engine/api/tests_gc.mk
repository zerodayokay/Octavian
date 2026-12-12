// Why: moving nursery GC, global/prototype rooting, full old-space cycles, and HV1 verification must work end to end.
// What: tests for gc-every-alloc, nursery-every-safepoint, 100k-string churn, default-on nursery, global cell/prototype pinning, RequestFullCollection/NotifyMemoryPressure, and RootScope/ShadowRealm relocation.
// How: runs JS churn and mutation scripts inside Cluster.Enter under StressVerifyHeap and inspects HeapLost and VerifyHeap.

import oct_exec.runtime
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.verify
import oct_heap.word
import oct_object.bigint
import oct_object.elements
import oct_object.realm
import std.atomic
import stdrt = std.runtime

// 's wiring through octavian (02 AL3, NU1 to NU3, HV1, HV2): allocations reached from Mk code request collections, the
// frame loop runs them at RunIn's safepoint, and what scripts hold survives them. Each run checks HV1 after every
// collection (`verify-heap`), whose failure `Inside.HeapLost` reports. The scripts keep their live values in function
// registers, natives' temporaries, or the realm's global cells.

// Runs `body` inside a fresh agent of an engine made with `opts`; true when every check held and nothing leaked.
RunInsideWith(sys: &System, opts: Options, body: InsideBody[&Probe]): bool {
    probe := Probe(seen: atomic.Atomic[u32].New(0), failed: atomic.Atomic[u32].New(0), census_blocks: atomic.Atomic[u64].New(99))
    c := Case(body: body, probe: &probe, a: sys.arena)
    Run[&Case](sys.arena, sys.io, opts, &c, EngineBody) else {
        return false
    }
    // relaxed; octavian.Run joined the body
    return probe.AllHeld() && probe.census_blocks.Load(atomic.Relaxed) == 0
}

// An engine whose agents run under `stress` with a nursery of `blocks` (0: NU1's adaptation, and no `--nursery`).
OptionsWith(stress: u32, blocks: u32): Options {
    return Options(simulated: false, checks: ChecksRecord(slot: 0, stress: stress), coverage: 0, nursery_blocks: blocks, cluster_inbox_slots: 0)
}

// An engine whose agents run under `stress` with HV1 after every collection, and a nursery fixed at 8 blocks.
GcOptions(stress: u32): Options {
    return OptionsWith(stress | halo.StressVerifyHeap, 8)
}

// A String in a Ray register, `s`, lives across a native whose own value words (JSON.stringify's holder object and
// its partial result) sit in its temporaries while it calls the replacer, which allocates until collections run.
const RegisterAndTempsScript: str = "function churn(n) { var t = ''; for (var i = 0; i < n; i++) { t = 'c' + i; } return t; } function f() { var s = 'k' + 1; var r = JSON.stringify({a: s, b: [s, 2]}, function (k, v) { churn(40); return v; }); return s + '|' + r; } print(f());"

const RegisterAndTempsOut: str = "k1|{\"a\":\"k1\",\"b\":[\"k1\",2]}\n"

RegisterAndTempsBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, RegisterAndTempsScript, RegisterAndTempsOut))
    p.That(w.CollectionCount() > 0 && !w.HeapLost())
}

test "L-394 safepoint: under gc-every-alloc a String in a Ray register and a native's temporaries survive collections run across a nested call" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(halo.StressGcEveryAlloc), RegisterAndTempsBody))
}

test "L-394 safepoint: under nursery-every-safepoint every safepoint collects and the script's values survive" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(halo.StressNurseryEverySafepoint), RegisterAndTempsBody))
}

// 100,000 Strings churned through `+`, an op Ray leaves to the environment (no Rt function allocates: each allocating
// op answers NeedsEnv, (3)), whose allocation requests the collection the next safepoint runs; the live String
// `keep`, in a register, reads back after the churn.
const ChurnScript: str = "function churn(n) { var keep = 'live' + n; var t = ''; for (var i = 0; i < n; i++) { t = 'x' + i; } return keep + ':' + t; } print(churn(100000));"

const ChurnOut: str = "live100000:x99999\n"

ChurnBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, ChurnScript, ChurnOut))
    p.That(w.CollectionCount() > 0 && !w.HeapLost())
}

// Default-ON moving nursery: a default run attaches the moving nursery, collects on churn, and keeps the heap clean.
DefaultChurnBody(w: mut Inside, p: mut &Probe) {
    p.That(w.env.s.nursery.Attached())
    p.That(Prints(w, ChurnScript, ChurnOut))
    p.That(w.CollectionCount() > 0 && !w.HeapLost())
}

test "L-394: with a fixed nursery and HV1, 100,000 Strings churned through Ray's string + collect by themselves and the live String survives" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), ChurnBody))
}

test "O03 default-ON moving nursery: a default run churning 100,000 Strings attaches the nursery, collects, and reads its values back" (sys: &System) {
    Assert(RunInsideWith(sys, OptionsWith(0, 0), DefaultChurnBody))
}

test "O03: --nursery=<blocks> alone attaches a fixed nursery, and the churn collects" (sys: &System) {
    Assert(RunInsideWith(sys, OptionsWith(0, 8), ChurnBody))
}

test "O03: the verify-heap stress bit alone (every octavian_check run) attaches the nursery, and the churn collects" (sys: &System) {
    Assert(RunInsideWith(sys, OptionsWith(halo.StressVerifyHeap, 0), ChurnBody))
}

test "O03 default-ON moving nursery: NurseryWanted is enabled by default while shipping runs no verifier" (sys: &System) {
    _ = sys
    Assert(NurseryWanted(0, 0) && NurseryWanted(0, 8))
    for bit in [halo.StressVerifyHeap, halo.StressGcEveryAlloc, halo.StressGcEveryN, halo.StressNurseryEverySafepoint, halo.StressEvacuateAll] {
        Assert(NurseryWanted(bit, 0))
    }
    Assert(AfterCollectCheck(NoChecks.stress).IsNone() && AfterCollectCheck(halo.StressVerifyHeap).IsSome())
}

NurseryGlobalsBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "var gr_v = 'var-' + 12; let gr_l = 'let-' + 34; const gr_c = 'const-' + 56; gr_l = gr_l + 7; print(gr_v, gr_l, gr_c)", "var-12 let-347 const-56\n"))
    p.That(w.CollectionCount() > 0 && !w.HeapLost())
    // Intrinsic installation is refused after the engine attaches the nursery.
    old := w.env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    p.That(!w.env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.Undefined))
    p.That(w.env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto) == old)
}

test "L-412: young Strings survive collections in var, let and const global cells" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(halo.StressNurseryEverySafepoint), NurseryGlobalsBody))
}

IndexedAccessorGcBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "var a = []; Object.defineProperty(a, '0', {get: function(){ return 7; }});", ""))
    before := w.CollectionCount()
    p.That(Prints(w, "var kept = {}; print(a[0]);", "7\n"))
    p.That(w.CollectionCount() > before && !w.HeapLost())
}

test "HV1 PR2 E9: an indexed accessor and its getter survive GC at every allocation" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(halo.StressGcEveryAlloc), IndexedAccessorGcBody))
}

PrototypeFixtureGlobal(w: mut Inside, name: str): word.Value {
    key := Atom(mut w.env, name) else {
        return word.Undefined
    }
    return w.env.realm.GetGlobalBinding(key).val
}

PrototypeGcBody(w: mut Inside, p: mut &Probe) {
    // No stress clamp during setup. Keep both neighbours live and let only the instance's shape hold its prototype.
    setup := "var gr_left = {v: 17}; var GrCtor = function() {}; var gr_proto = GrCtor.prototype; gr_proto.m = function() { return this.v + 1; }; gr_proto.n = function() { return 9; }; var gr_right = {v: 23}; var gr_inst = new GrCtor(); gr_inst.v = 41; GrCtor.prototype = null; gr_proto = null;"
    p.That(Prints(w, setup, ""))
    left := PrototypeFixtureGlobal(w, "gr_left")
    right := PrototypeFixtureGlobal(w, "gr_right")
    inst := PrototypeFixtureGlobal(w, "gr_inst")
    if !word.IsObject(left) || !word.IsObject(right) || !word.IsObject(inst) {
        p.That(false)
        return
    }
    proto := runtime.GetPrototypeOf(mut w.env, word.RefIndex(inst))
    if !word.IsObject(proto) {
        p.That(false)
        return
    }
    idx := word.RefIndex(proto)
    block := idx >> 12
    p.That(halo.NamesNursery(&*w.env.s.bt, proto) && halo.NamesNursery(&*w.env.s.bt, left) && halo.NamesNursery(&*w.env.s.bt, right))
    p.That(w.CollectionCount() == 0 && w.env.s.bt.GetDesc(block).pinned_count > 0)
    lo := word.RefIndex(left)
    hi := word.RefIndex(right)
    p.That(lo < idx && idx < hi && lo >> 12 == block && hi >> 12 == block)
    for name in ["m", "n"] {
        key := Atom(mut w.env, name) else {
            p.That(false)
            return
        }
        method := runtime.GenericGetNamed(mut w.env, proto, key)
        p.That(word.IsObject(method) && halo.NamesNursery(&*w.env.s.bt, method))
    }
    w.env.s.agent_cx.collect_due = 1
    runtime.Safepoint(mut w.env)
    p.That(w.CollectionCount() == 1 && !w.HeapLost())
    p.That(w.env.s.bt.LoadState(block) == trusted.BlockStateOldPrivate)
    after := PrototypeFixtureGlobal(w, "gr_inst")
    p.That(word.IsObject(after) && runtime.GetPrototypeOf(mut w.env, word.RefIndex(after)) == word.EncodeObjectUnchecked(idx))
    p.That(Prints(w, "print(gr_left.v, gr_inst.m(), gr_inst.n(), gr_right.v)", "17 42 9 23\n") && !w.HeapLost())
}

test "L-412: HV1 accepts a pinned constructor prototype, its methods and both live neighbours" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), PrototypeGcBody))
}

RepeatedGlobalStoreBody(w: mut Inside, p: mut &Probe) {
    var env := mut w.env
    key := Atom(env, "gr_keep") else {
        p.That(false)
        return
    }
    idx := env.s.NewFlat("live global".AsBytes()) else {
        p.That(false)
        return
    }
    v := word.EncodeStringUnchecked(idx)
    p.That(halo.NamesNursery(&*env.s.bt, v))
    // No frame-loop safepoint occurs in this loop. Every store reaches the same dictionary slot.
    for _ in 0..1_048_576 {
        if runtime.GenericSetGlobal(env, key, v, false) != v {
            p.That(false)
            return
        }
    }
    p.That(env.trusted_rem.Len() == 1 && !env.trusted_rem.ScansWhole(runtime.RangeGlobalDict))
    runtime.Safepoint(env)
    p.That(w.CollectionCount() == 1 && !w.HeapLost())
    p.That(Prints(w, "print(gr_keep)", "live global\n"))
}

test "CT6.3a: 2^20 successful young writes into one global keep one remembered slot and the value survives" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(halo.StressNurseryEverySafepoint), RepeatedGlobalStoreBody))
}

StoreHostGlobal(env: mut runtime.Env, key: u32, text: str): bool {
    idx := env.s.NewFlat(text.AsBytes()) else {
        return false
    }
    DefineGlobal(env, key, word.EncodeStringUnchecked(idx)) else {
        return false
    }
    runtime.Safepoint(env)
    return true
}

HostGlobalStoreBody(w: mut Inside, p: mut &Probe) {
    key := Atom(mut w.env, "gr_host") else {
        p.That(false)
        return
    }
    p.That(StoreHostGlobal(mut w.env, key, "host define") && Prints(w, "print(gr_host)", "host define\n"))
    p.That(StoreHostGlobal(mut w.env, key, "host redefine") && Prints(w, "print(gr_host)", "host redefine\n"))
    p.That(!w.HeapLost())
}

test "CT6.3a: host definition and redefinition register young global values" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(halo.StressNurseryEverySafepoint), HostGlobalStoreBody))
}

MarkGlobalRoots(w: mut Inside, dict_key: u32, scope_key: u32): bool {
    var env := mut w.env
    var rs_empty := List[u64].New(w.a)
    defer { _ = rs_empty.Done() }
    // StartMarking promotes young globals to old space first, then marks old space from global property cells.
    if !MarkGlobalRootsPhase(w.a, env, mut rs_empty) {
        return false
    }
    dict := env.realm.GetGlobalBinding(dict_key).val
    lexical := env.realm.GetGlobalBinding(scope_key).val
    if !word.IsObject(dict) || !word.IsObject(lexical) {
        return false
    }
    d := word.RefIndex(dict)
    s := word.RefIndex(lexical)
    if halo.IndexInNursery(&*env.s.bt, d) || halo.IndexInNursery(&*env.s.bt, s) {
        return false
    }
    var src := runtime.AgentRoots.OfFull(mut *env.realm, mut *env.jobs, env.ss, env.agent, mut env.global_object, mut rs_empty)
    layouts := halo.Layouts(shapes: env.ss.Table(), types: env.types)
    var oi := verify.OracleInput[runtime.AgentRoots](c: env.s.c, bt: &*env.s.bt, layouts: layouts,
        agent_cx: mut *env.s.agent_cx, vs: mut *env.vs, code_table: &*env.code, source: mut src)
    rep := verify.CheckMarked(w.a, mut oi, env.cycle.Epoch()) else {
        return false
    }
    return rep.Ok() && env.s.bt.HasMarkBit(d) && env.s.bt.HasMarkBit(s)
}

MarkGlobalRootsPhase(a: &Arena, env: mut runtime.Env, rs_empty: mut List[u64]): bool {
    var src := runtime.AgentRoots.OfFull(mut *env.realm, mut *env.jobs, env.ss, env.agent, mut env.global_object, mut *rs_empty)
    layouts := halo.Layouts(shapes: env.ss.Table(), types: env.types)
    var p := halo.NurseryParts(c: env.s.c, tbl: env.s.tbl, pool: env.s.pool, bt: mut *env.s.bt,
        chunks: mut *env.s.chunks, old: mut *env.s.old, bctx: mut *env.s.bctx, agent_cx: mut *env.s.agent_cx,
        layouts: layouts, state: some(env.s.state), cycle: mut *env.cycle, large: mut *env.s.large)
    var r := halo.NurseryRoots[runtime.AgentRoots](vs: mut *env.vs, code_table: &*env.code, source: mut src, trusted_rem: mut *env.trusted_rem)
    return env.s.nursery.StartMarking(a, mut p, mut r) && halo.FinishMarking(mut p)
}

FullScopeGlobalsBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "var gr_dict = { value: 9 }; const gr_scope = { value: 17 };", ""))
    dict := Atom(mut w.env, "gr_dict") else {
        p.That(false)
        return
    }
    lexical := Atom(mut w.env, "gr_scope") else {
        p.That(false)
        return
    }
    p.That(MarkGlobalRoots(w, dict, lexical))
}

test "L-412: full-scope marking reaches old objects whose only references are global property cells" (sys: &System) {
    // Unattached so ordinary objects stay old even when their default allocation policy changes (GR6).
    Assert(RunInsideWith(sys, OptionsWith(0, 0), FullScopeGlobalsBody))
}

OldSpaceRoots(w: mut Inside, p: mut &Probe) {
    setup := "var keep_global = {value: 9}; const keep_scope = {value: 17}; var GcCtor = function() {}; GcCtor.prototype.read = function() { return 41; }; var keep_instance = new GcCtor(); GcCtor.prototype = null; GcCtor = null;"
    p.That(Prints(w, setup, ""))
    inst := PrototypeFixtureGlobal(w, "keep_instance")
    if !word.IsObject(inst) {
        p.That(false)
        return
    }
    proto := runtime.GetPrototypeOf(mut w.env, word.RefIndex(inst))
    if !word.IsObject(proto) {
        p.That(false)
        return
    }
    proto_idx := word.RefIndex(proto)
    p.That(w.env.cycle.Markings() == 0 && !w.env.cycle.FullRequested())
    // The first call promotes the live globals and pins the shape's prototype at its original index.
    p.That(Prints(w, "$262.gc(); print(keep_global.value, keep_scope.value, keep_instance.read());", "9 17 41\n"))
    p.That(w.env.cycle.Markings() == 1 && w.env.cycle.Phase() == halo.PhaseIdle && !w.env.cycle.FullRequested())
    p.That(w.env.cycle.EvacStats().evacuated > 0 && w.env.cycle.EvacStats().moved > 0)
    p.That(w.env.cycle.EvacStats().prototype_pinned > 0 && w.env.cycle.Stats().recycled_blocks > 0 && !w.HeapLost())
    after := PrototypeFixtureGlobal(w, "keep_instance")
    p.That(word.IsObject(after) && runtime.GetPrototypeOf(mut w.env, word.RefIndex(after)) == word.EncodeObjectUnchecked(proto_idx))
}

test "OS11 Env: the script host request sweeps and evacuates while global and pinned-prototype roots survive" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(halo.StressEvacuateAll), OldSpaceRoots))
}

OldSpaceDueBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "var old_global = {value: 23}; var OldCtor = function() {}; OldCtor.prototype.read = function() { return 17; }; var old_instance = new OldCtor(); OldCtor.prototype = null; OldCtor = null;", ""))
    p.That(w.env.cycle.Markings() == 0)
    // Enable OS1's checking trigger only after setup, so no explicit request can account for the first cycle.
    w.env.s.agent_cx.stress = w.env.s.agent_cx.stress | halo.StressMarkingAlways | halo.StressEvacuateAll
    p.That(Prints(w, "var sum = 0; for (var i = 0; i < 64; i++) { sum += old_instance.read(); } print(old_global.value, sum);", "23 1088\n"))
    p.That(w.env.cycle.Markings() > 0 && w.env.cycle.EvacStats().evacuated > 0 && !w.HeapLost())
}

test "OS1 Env: frame-loop safepoints start and drive an old-space cycle without an explicit request" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), OldSpaceDueBody))
}

FullRequestRefusalBody(w: mut Inside, p: mut &Probe) {
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags | cx.FlagNoCollect
    p.That(Prints(w, "$262.gc();", ""))
    p.That(w.env.cycle.FullRequested() && w.env.cycle.Markings() == 0 && w.CollectionCount() == 0)
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags & (0xFFFF_FFFF ^ cx.FlagNoCollect)
    p.That(Prints(w, "print(1);", "1\n"))
    p.That(!w.env.cycle.FullRequested() && w.env.cycle.Markings() == 1 && !w.HeapLost())
    runtime.RequestFullCollection(&w.env)
    before := w.CollectionCount()
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags | cx.FlagIntegrity
    w.env.s.agent_cx.collect_due = 1
    runtime.Safepoint(mut w.env)
    p.That(w.env.cycle.FullRequested() && w.env.cycle.Markings() == 1 && w.CollectionCount() == before)
    p.That(w.env.s.agent_cx.collect_due == 0)
}

test "OS11 Env: no-collect defers the request and integrity refusal performs no further collection" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), FullRequestRefusalBody))
}

DescribeCollectBody(w: mut Inside, p: mut &Probe) {
    _ = w.Eval("describe-gc", "throw { get name() { $262.gc(); return 'Moved'; }, message: 'kept' };") else {
        word.Exc
    }
    before := word.RefIndex(w.env.s.agent_cx.pending)
    p.That(before != 0 && w.env.s.agent_cx.vm_sp == 0 && w.env.cycle.Markings() == 0)
    info := w.Describe(w.a, w.env.s.agent_cx.pending) else {
        p.That(false)
        return
    }
    p.That(info.error_type == "Moved" && info.message == "kept" && w.env.cycle.Markings() == 1)
    restored := w.TakeException()
    p.That(word.IsObject(restored) && word.RefIndex(restored) != before)
    p.That(w.env.s.bt.HasStartBit(word.RefIndex(restored)) && !w.HeapLost() && w.env.s.agent_cx.vm_sp == 0)
}

test "OS11 Env: Describing an exception preserves the prior pending error across a getter which requests a full collection" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(halo.StressEvacuateAll), DescribeCollectBody))
}

CardReuseBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "var keep = []; for (var i = 0; i < 90000; i++) { keep[i] = { value: i }; } print(keep[89999].value);", "89999\n"))
    p.That(w.env.cycle.Markings() > 0 && w.env.cycle.Stats().freed_large > 0 && !w.HeapLost())
}

test "BR6 Env: an automatically swept carded store does not shadow the nursery roots of a larger replacement" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), CardReuseBody))
}

CardResetBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "var keep = []; for (var i = 0; i < 2048; i++) { keep[i] = { value: i }; } $262.gc(); keep[0] = {value: 17};", ""))
    arr := PrototypeFixtureGlobal(w, "keep")
    if !word.IsObject(arr) {
        p.That(false)
        return
    }
    store := w.env.s.bt.CellLoadRef32(w.env.s.c, word.RefIndex(arr), cage.ObjectHeaderBytes, cage.OffElements)
    p.That(store != 0 && w.env.s.bctx.HasCards(store))
    p.That(Prints(w, "$262.gc(); print(keep[0].value);", "17\n"))
    p.That(w.env.cycle.Markings() == 2 && !w.env.s.bctx.HasCards(store) && !w.HeapLost())
}

test "BR6 Env: a full collection returns the cards of a live store after promoting its nursery references" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), CardResetBody))
}

NoteOldSweepCheck(env: mut runtime.Env) {
    CheckAfterCollect(env)
    if env.cycle.Phase() == halo.PhaseIdle {
        env.out.Push(u8(1)) else {}
    }
}

OldSweepChecksBody(w: mut Inside, p: mut &Probe) {
    setup := "var SweepCtor = function() {}; var pinned = new SweepCtor(); var discard = []; for (var i = 0; i < 2048; i++) { discard[i] = { value: i }; } $262.gc(); discard = null;"
    p.That(Prints(w, setup, ""))
    w.env.after_collect = some(NoteOldSweepCheck)
    w.env.s.agent_cx.stress = w.env.s.agent_cx.stress | halo.StressMarkingAlways | halo.StressEvacuateAll
    runtime.Safepoint(mut w.env)
    for _ in 0..128 {
        if w.env.cycle.Phase() == halo.PhaseIdle || w.HeapLost() {
            break
        }
        runtime.Safepoint(mut w.env)
    }
    p.That(w.env.cycle.Markings() == 2 && w.env.cycle.Stats().freed_large > 0)
    p.That(w.env.cycle.Phase() == halo.PhaseIdle && !w.HeapLost())
    p.That(w.Output().Len() == 1)
}

test "HV1 Env: the checking hook runs after an automatic old cycle finishes sweeping" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), OldSweepChecksBody))
}

// The final mark frees the large store before OS8 sweeps its header's ordinary old block.
UnsweptHolderBody(w: mut Inside, p: mut &Probe) {
    setup := "var gc_dead = [], gc_live = [1]; for (var i = 0; i < 4096; i++) gc_dead[i] = i; $262.gc();"
    if !Prints(w, setup, "") {
        p.That(false)
        return
    }
    dead := word.RefIndex(PrototypeFixtureGlobal(w, "gc_dead"))
    live := word.RefIndex(PrototypeFixtureGlobal(w, "gc_live"))
    store := w.env.s.bt.CellLoadRef32(w.env.s.c, dead, cage.ObjectHeaderBytes, cage.OffElements)
    if w.env.s.bt.LoadLargeRun(store) == 0 || !Prints(w, "gc_dead = null;", "") {
        p.That(false)
        return
    }
    w.env.cycle.SetEvacBudget(0)
    w.env.s.agent_cx.stress = w.env.s.agent_cx.stress | halo.StressMarkingAlways
    runtime.Safepoint(mut w.env)
    for _ in 0..128 {
        if w.env.cycle.Phase() != halo.PhaseMarking || w.HeapLost() {
            break
        }
        runtime.Safepoint(mut w.env)
    }
    if w.env.cycle.Phase() != halo.PhaseSweeping || w.HeapLost() || !w.env.s.bt.HasStartBit(dead) ||
        w.env.s.bt.HasMarkBit(dead) || !w.env.s.bt.HasMarkBit(live) || w.env.s.bt.HasStartBit(store) {
        p.That(false)
        return
    }
    p.That(w.env.s.bt.CellLoadRef32(w.env.s.c, dead, cage.ObjectHeaderBytes, cage.OffElements) == store)
    p.That(SliceMarksOk(mut w.env))
    CheckPlantedStaleStore(mut w.env, live, store, *p)
    CheckPlantedStaleStore(mut w.env, dead, 1, *p)
    _ = w.env.s.bt.CellFetchOrGc(w.env.s.c, dead, cage.ObjectHeaderBytes, cage.GcForwarded)
    CheckAfterCollect(mut w.env)
    p.That(w.HeapLost())
    _ = w.env.s.bt.CellFetchAndGc(w.env.s.c, dead, cage.ObjectHeaderBytes, ~cage.GcForwarded)
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags & ~cx.FlagIntegrity
    // A root may never name the dead header, even though the sweep has yet to clear its start bit.
    w.env.s.agent_cx.pending = word.EncodeObjectUnchecked(dead)
    CheckAfterCollect(mut w.env)
    p.That(w.HeapLost())
    w.env.s.agent_cx.pending = word.Undefined
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags & ~cx.FlagIntegrity
    for _ in 0..128 {
        if w.env.cycle.Phase() != halo.PhaseSweeping || w.HeapLost() {
            break
        }
        runtime.Safepoint(mut w.env)
    }
    p.That(w.env.cycle.Phase() == halo.PhaseIdle && !w.HeapLost() && !w.env.s.bt.HasStartBit(dead))
    CheckPlantedStaleStore(mut w.env, live, store, *p)
}

CheckPlantedStaleStore(env: mut runtime.Env, holder: u32, stale: u32, p: &Probe) {
    old := env.s.bt.CellLoadRef32(env.s.c, holder, cage.ObjectHeaderBytes, cage.OffElements)
    p.That(env.s.bt.CellStoreRef32(env.s.c, holder, cage.ObjectHeaderBytes, cage.OffElements, stale))
    CheckAfterCollect(env)
    p.That(halo.Flagged(&*env.s.agent_cx))
    p.That(env.s.bt.CellStoreRef32(env.s.c, holder, cage.ObjectHeaderBytes, cage.OffElements, old))
    env.s.agent_cx.flags = env.s.agent_cx.flags & ~cx.FlagIntegrity
}

test "HV1 Env: only a dead unswept holder may name a reclaimed large store" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), UnsweptHolderBody))
}

view struct BeforeEnterCase {
    probe: &Probe
    a: &Arena
    pressure: bool
}

BeforeEnterInside(w: mut Inside, p: mut &Probe) {
    p.That(w.env.cycle.FullRequested() && w.env.cycle.Markings() == 0)
    // First safepoint inside Eval consumes the pre-Enter external request and runs a full collection.
    p.That(Prints(w, "var keep_pre = { value: 31 }; print(keep_pre.value);", "31\n"))
    p.That(w.env.cycle.Markings() == 1 && w.env.cycle.Phase() == halo.PhaseIdle && !w.env.cycle.FullRequested() && !w.HeapLost())
}

BeforeEnterEngine(e: mut Engine, sc: &Scope, c: &BeforeEnterCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else {
        c.probe.That(false)
        return
    }
    if c.pressure {
        cl.NotifyMemoryPressure()
    } else {
        cl.RequestFullCollection()
    }
    var p := c.probe
    census := cl.Enter(&*e, c.a, some(7), mut p, BeforeEnterInside) else {
        c.probe.That(false)
        cl.Close(e)
        return
    }
    // relaxed; read after octavian.Run returns
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

RunBeforeEnter(sys: &System, pressure: bool): bool {
    probe := Probe(seen: atomic.Atomic[u32].New(0), failed: atomic.Atomic[u32].New(0), census_blocks: atomic.Atomic[u64].New(99))
    c := BeforeEnterCase(probe: &probe, a: sys.arena, pressure: pressure)
    Run[&BeforeEnterCase](sys.arena, sys.io, GcOptions(halo.StressEvacuateAll), &c, BeforeEnterEngine) else {
        return false
    }
    // relaxed; octavian.Run joined the body
    return probe.AllHeld() && probe.census_blocks.Load(atomic.Relaxed) == 0
}

test "OS11 Cluster: RequestFullCollection before Cluster.Enter triggers full collection at first safepoint" (sys: &System) {
    Assert(RunBeforeEnter(sys, false))
}

test "OS11 Cluster: NotifyMemoryPressure before Cluster.Enter triggers full collection at first safepoint" (sys: &System) {
    Assert(RunBeforeEnter(sys, true))
}

InsideExternalRequestBody(w: mut Inside, p: mut &Probe) {
    setup := "var keep_in = { value: 55 }; var drop_large = []; for (var i = 0; i < 4096; i++) drop_large[i] = i; var InCtor = function() {}; InCtor.prototype.read = function() { return 88; }; var in_inst = new InCtor(); InCtor.prototype = null; InCtor = null;"
    p.That(Prints(w, setup, ""))
    p.That(w.env.cycle.Markings() == 0 && !w.env.cycle.FullRequested())
    w.RequestFullCollection()
    p.That(w.env.cycle.FullRequested())
    p.That(Prints(w, "print(keep_in.value, in_inst.read());", "55 88\n"))
    p.That(w.env.cycle.Markings() == 1 && !w.env.cycle.FullRequested() && !w.HeapLost())
    p.That(w.env.cycle.EvacStats().evacuated > 0 && w.env.cycle.EvacStats().prototype_pinned > 0)

    p.That(Prints(w, "drop_large = null;", ""))
    w.NotifyMemoryPressure()
    p.That(w.env.cycle.FullRequested())
    p.That(Prints(w, "print(keep_in.value, in_inst.read());", "55 88\n"))
    p.That(w.env.cycle.Markings() == 2 && !w.env.cycle.FullRequested() && !w.HeapLost())
    p.That(w.env.cycle.Stats().freed_large > 0)
}

test "OS11 Inside: RequestFullCollection and NotifyMemoryPressure collect old and large cells and keep HV1 clean" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(halo.StressEvacuateAll), InsideExternalRequestBody))
}

const CrossTaskReadyBit: u32 = 1 << 2
const CrossTaskAckBit: u32 = 1 << 3

view struct CrossTaskCase {
    probe: &Probe
    a: &Arena
    ext_req: atomic.Atomic[u32]
    sent: atomic.Atomic[u32]
    pressure: bool
}

AfterCollectCrossTask(env: mut runtime.Env) {
    CheckAfterCollect(env)
    if env.s.nursery.CollectionCount() != 1 || env.cycle.Markings() != 0 {
        return
    }
    if req := env.cycle.ExternalRequests() {
        if (req.Load(atomic.Relaxed) & CrossTaskReadyBit) != 0 {
            return
        }
        // release; tells the helper task the entering agent is inside Eval's safepoint loop.
        _ = req.FetchOr(CrossTaskReadyBit, atomic.Release)
        req.Wake(true)
        if tio := stdrt.TaskIo() {
            for {
                cur := req.Load(atomic.Acquire)
                if (cur & CrossTaskAckBit) != 0 {
                    break
                }
                req.Wait(tio, cur) else {
                    break
                }
            }
        }
    }
}

CrossTaskRequester(io: Io, req: &atomic.Atomic[u32], sent: &atomic.Atomic[u32], pressure: bool) {
    for {
        cur := req.Load(atomic.Acquire)
        if (cur & CrossTaskReadyBit) != 0 {
            break
        }
        req.Wait(io, cur) else {
            return
        }
    }
    if pressure {
        halo.OldCycle.RequestMemoryPressure(req)
    } else {
        halo.OldCycle.RequestExternalFull(req)
    }
    // release; pairs with AfterCollectCrossTask's acquire load before returning to RunIn.
    _ = req.FetchOr(CrossTaskAckBit, atomic.Release)
    req.Wake(true)
    sent.Store(1, atomic.Release)
}

CrossTaskInside(w: mut Inside, p: mut &Probe) {
    w.env.after_collect = some(AfterCollectCrossTask)
    script := "var keep = { v: 77 }; var drop = []; for (var i = 0; i < 4096; i++) drop[i] = i; drop = null; var tmp = ''; for (var j = 0; j < 12000; j++) tmp = 'x' + j; print(keep.v, tmp);"
    p.That(Prints(w, script, "77 x11999\n"))
    p.That(w.env.cycle.Markings() >= 1 && !w.env.cycle.FullRequested() && !w.HeapLost())
    p.That(w.env.cycle.Stats().freed_large > 0)
}

CrossTaskEngine(e: mut Engine, sc: &Scope, c: &CrossTaskCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else {
        c.probe.That(false)
        return
    }
    scope m_scope := e.MarkingIo().Scope() {
        m_scope.go CrossTaskRequester(e.MarkingIo(), &c.ext_req, &c.sent, c.pressure)
        var p := c.probe
        census := cl.EnterWith(&*e, c.a, some(7), some(&c.ext_req), mut p, CrossTaskInside) else {
            c.probe.That(false)
            cl.Close(e)
            return
        }
        // relaxed; read after octavian.Run returns
        c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    }
    cl.Close(e)
}

RunCrossTask(sys: &System, pressure: bool): bool {
    probe := Probe(seen: atomic.Atomic[u32].New(0), failed: atomic.Atomic[u32].New(0), census_blocks: atomic.Atomic[u64].New(99))
    c := CrossTaskCase(probe: &probe, a: sys.arena, ext_req: atomic.Atomic[u32].New(0), sent: atomic.Atomic[u32].New(0), pressure: pressure)
    Run[&CrossTaskCase](sys.arena, sys.io, GcOptions(halo.StressEvacuateAll), &c, CrossTaskEngine) else {
        return false
    }
    // relaxed; octavian.Run joined the body and marking task
    return probe.AllHeld() && c.sent.Load(atomic.Relaxed) == 1 && probe.census_blocks.Load(atomic.Relaxed) == 0
}

test "OS11 External: separate carrier RequestExternalFull during Cluster.Enter collects and passes HV1" (sys: &System) {
    Assert(RunCrossTask(sys, false))
}

test "OS11 External: separate carrier RequestMemoryPressure during Cluster.Enter collects and passes HV1" (sys: &System) {
    Assert(RunCrossTask(sys, true))
}

DefaultOnExternalInside(w: mut Inside, p: mut &Probe) {
    p.That(w.env.s.nursery.Attached() && w.env.cycle.FullRequested() && w.env.cycle.Markings() == 0)
    w.RequestFullCollection()
    w.NotifyMemoryPressure()
    p.That(Prints(w, "var arr = []; for (var i = 0; i < 4096; i++) arr[i] = i; print(arr[4095]);", "4095\n"))
    p.That(w.CollectionCount() > 0 && w.env.cycle.Markings() > 0 && !w.HeapLost())
    p.That(!w.env.cycle.FullRequested())
}

DefaultOnExternalEngine(e: mut Engine, sc: &Scope, c: &BeforeEnterCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else {
        c.probe.That(false)
        return
    }
    cl.RequestFullCollection()
    cl.NotifyMemoryPressure()
    var p := c.probe
    census := cl.Enter(&*e, c.a, some(7), mut p, DefaultOnExternalInside) else {
        c.probe.That(false)
        cl.Close(e)
        return
    }
    // relaxed; read after octavian.Run returns
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

test "OS11 Default-ON: external and inside full/pressure requests are serviced under default OptionsWith(0, 0)" (sys: &System) {
    probe := Probe(seen: atomic.Atomic[u32].New(0), failed: atomic.Atomic[u32].New(0), census_blocks: atomic.Atomic[u64].New(99))
    c := BeforeEnterCase(probe: &probe, a: sys.arena, pressure: false)
    Run[&BeforeEnterCase](sys.arena, sys.io, OptionsWith(0, 0), &c, DefaultOnExternalEngine) else {
        Assert(false)
        return
    }
    // relaxed; octavian.Run joined the body
    Assert(probe.AllHeld() && probe.census_blocks.Load(atomic.Relaxed) == 0)
}

ExternalRefusalBody(w: mut Inside, p: mut &Probe) {
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags | cx.FlagNoCollect
    w.NotifyMemoryPressure()
    p.That(Prints(w, "print(1);", "1\n"))
    p.That(w.env.cycle.FullRequested() && w.env.cycle.Markings() == 0 && w.CollectionCount() == 0)
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags & ~cx.FlagNoCollect
    p.That(Prints(w, "print(2);", "2\n"))
    p.That(!w.env.cycle.FullRequested() && w.env.cycle.Markings() == 1 && !w.HeapLost())

    // Even if an external atomic request arrives after FlagIntegrity, Safepoint exits early without clearing it.
    before := w.CollectionCount()
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags | cx.FlagIntegrity
    w.NotifyMemoryPressure()
    if ext := w.env.cycle.ExternalRequests() {
        halo.OldCycle.RequestMemoryPressure(ext)
    } else {
        p.That(false)
    }
    w.env.s.agent_cx.collect_due = 1
    runtime.Safepoint(mut w.env)
    p.That(w.env.cycle.FullRequested() && w.env.cycle.Markings() == 1 && w.CollectionCount() == before)
    p.That(w.env.s.agent_cx.collect_due == 0)
}

test "OS11 Refusal: FlagNoCollect defers pressure request and FlagIntegrity preserves external request without collecting" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), ExternalRefusalBody))
}

CheckHookLive(w: &Inside, idx: u32, sid: u32): u32 {
    vctx := trusted.VerifyContext.New(w.env.s.c, &*w.env.s.bt, w.env.ss.Table())
    return CheckLiveWithShape(vctx.Ctx(), idx, sid)
}

CheckHookDead(w: &Inside, idx: u32, sid: u32): u32 {
    vctx := trusted.VerifyContext.New(w.env.s.c, &*w.env.s.bt, w.env.ss.Table())
    return CheckDeadWithShape(vctx.Ctx(), idx, sid)
}

ShapeAwareHooksBody(w: mut Inside, p: mut &Probe) {
    setup := "function makeAcc(x) { return function() { return x; }; } var sh_fn = makeAcc(42); var sh_arr = [1, 2, 3]; var sh_bi = BigInt('123456789012345678901234567890'); var sh_str = 'hello-' + 7; print(sh_fn(), sh_arr[1], typeof sh_bi, sh_str);"
    p.That(Prints(w, setup, "42 2 bigint hello-7\n"))
    CheckAfterCollect(mut w.env)
    p.That(!w.HeapLost())

    arr := PrototypeFixtureGlobal(w, "sh_arr")
    bi := PrototypeFixtureGlobal(w, "sh_bi")
    strv := PrototypeFixtureGlobal(w, "sh_str")
    if !word.IsObject(arr) || !word.IsBigInt(bi) || !word.IsString(strv) {
        p.That(false)
        return
    }
    arr_idx := word.RefIndex(arr)
    bi_idx := word.RefIndex(bi)
    str_idx := word.RefIndex(strv)
    arr_sid := w.env.s.bt.CellLoadShapeId(w.env.s.c, arr_idx, cage.CellHeaderBytes)
    str_sid := w.env.s.bt.CellLoadShapeId(w.env.s.c, str_idx, cage.CellHeaderBytes)
    p.That(CheckHookLive(&*w, arr_idx, arr_sid) == cx.CheckPassed)
    p.That(CheckHookLive(&*w, bi_idx, bigint.FormBigInt) == cx.CheckPassed)
    p.That(CheckHookLive(&*w, str_idx, str_sid) == cx.CheckPassed)

    // Plant an O4 kind corruption on `sh_arr` (`KindNone` while holding a store) and verify both hooks catch it.
    saved_aux := w.env.s.bt.CellLoadAux8(w.env.s.c, arr_idx, cage.ObjectHeaderBytes)
    p.That(w.env.s.bt.CellStoreAux8(w.env.s.c, arr_idx, cage.ObjectHeaderBytes, (saved_aux & (0xFF ^ cage.KindMask)) | elements.KindNone))
    p.That(CheckHookLive(&*w, arr_idx, arr_sid) == elements.VerifyFailO4)
    p.That(CheckHookDead(&*w, arr_idx, arr_sid) == elements.VerifyFailO4)
    CheckAfterCollect(mut w.env)
    p.That(w.HeapLost())
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags & ~cx.FlagIntegrity
    p.That(w.env.s.bt.CellStoreAux8(w.env.s.c, arr_idx, cage.ObjectHeaderBytes, saved_aux))
    CheckAfterCollect(mut w.env)
    p.That(!w.HeapLost())

    // Plant a BG1 BigInt normalization fault (zero top limb) and verify CheckLiveWithShape + CheckAfterCollect catch it.
    limbs := u64(w.env.s.bt.CellLoadRef32(w.env.s.c, bi_idx, bigint.HeaderBytes, bigint.OffLimbCount))
    bi_size := bigint.CellSize(limbs)
    top_off := bigint.OffLimbs +% ((limbs -% 1) << 3)
    saved_top := w.env.s.bt.CellLoadValue(w.env.s.c, bi_idx, bi_size, top_off)
    p.That(w.env.s.bt.CellStoreValue(w.env.s.c, bi_idx, bi_size, top_off, 0))
    p.That(CheckHookLive(&*w, bi_idx, bigint.FormBigInt) == bigint.VerifyFailBG1)
    CheckAfterCollect(mut w.env)
    p.That(w.HeapLost())
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags & ~cx.FlagIntegrity
    p.That(w.env.s.bt.CellStoreValue(w.env.s.c, bi_idx, bi_size, top_off, saved_top))
    CheckAfterCollect(mut w.env)
    p.That(!w.HeapLost())
}

test "HV1 shape-aware hooks: CheckLiveWithShape and CheckDeadWithShape report object, store, and BigInt faults cleanly" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), ShapeAwareHooksBody))
}

NurseryAcceptanceBody(w: mut Inside, p: mut &Probe) {
    p.That(w.env.realm.IsSoleRealm())
    churn := "function churn(n) { var keep = 'live:' + (n - 1); var holder = { k: 7, s: '' }; var kept = []; var sum = 0; for (var i = 0; i < n; i++) { var o = { v: i, s: 'x' + i }; holder.s = o.s; sum = sum + (i % 10); if (i % 1000 === 0) kept.push(o); } return keep + ' ' + holder.k + ' ' + holder.s + ' ' + sum + ' ' + kept.length; } print(churn(20000));"
    p.That(Prints(w, churn, "live:19999 7 x19999 90000 20\n"))
    concat := "var cs = ''; for (var i = 0; i < 10000; i++) cs += 'x'; print(cs.length);"
    p.That(Prints(w, concat, "10000\n"))
    p.That(w.CollectionCount() > 0 && !w.HeapLost())
}

test "L-412 (7): attached nursery collects gc_churn and concat workloads cleanly under HV1 and sole-realm guard" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), NurseryAcceptanceBody))
    Assert(RunInsideWith(sys, OptionsWith(halo.StressVerifyHeap | halo.StressEvacuateAll, 32), NurseryAcceptanceBody))
}

RootScopeRelocationBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "var rs_obj = { answer: 42 }; var rs_str = 'root-' + 77;", ""))
    k_obj := Atom(mut w.env, "rs_obj") else {
        p.That(false)
        return
    }
    k_str := Atom(mut w.env, "rs_str") else {
        p.That(false)
        return
    }
    v_obj := w.env.realm.GetGlobalBinding(k_obj).val
    v_str := w.env.realm.GetGlobalBinding(k_str).val
    p.That(word.IsObject(v_obj) && word.IsString(v_str))
    old_obj := word.RefIndex(v_obj)
    old_str := word.RefIndex(v_str)
    p.That(halo.IndexInNursery(&*w.env.s.bt, old_obj) && halo.IndexInNursery(&*w.env.s.bt, old_str))

    rs := w.env.root_scope else {
        p.That(false)
        return
    }
    r_obj := rs.Push(v_obj)
    defer r_obj.Pop()
    r_str := rs.Push(v_str)
    defer r_str.Pop()

    // Drop JS globals so ONLY Env.root_scope keeps both young cells alive across moving GC.
    p.That(Prints(w, "rs_obj = null; rs_str = null; var s = ''; for (var i = 0; i < 12000; i++) s = 'x' + i;", ""))
    p.That(w.CollectionCount() > 0 && !w.HeapLost())

    moved_obj := r_obj.Get()
    moved_str := r_str.Get()
    p.That(word.IsObject(moved_obj) && word.IsString(moved_str))
    p.That(word.RefIndex(moved_obj) != old_obj && word.RefIndex(moved_str) != old_str)

    // Store relocated words back into globals and verify JS reads exact live contents + HV1 passes.
    var set_ok := true
    DefineGlobal(mut w.env, k_obj, moved_obj) else { set_ok = false }
    DefineGlobal(mut w.env, k_str, moved_str) else { set_ok = false }
    p.That(set_ok)
    p.That(Prints(w, "print(rs_obj.answer, rs_str);", "42 root-77\n"))
    p.That(!w.HeapLost())
}

test "O03 RootScope: Root[word.Value] handles on Env.root_scope survive and relocate across moving GC + HV1" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), RootScopeRelocationBody))
}

ShadowRealmEngineBody(e: mut Engine, sc: &Scope, c: &Case into sc) {
    _ = sc
    var cl_opts := ClusterOptions.Default()
    cl_opts.proposals = ProposalShadowRealm
    var cl := e.NewCluster(c.a, cl_opts) else {
        c.probe.That(false)
        return
    }
    var p := c.probe
    census := cl.Enter(&*e, c.a, some(17), mut p, c.body) else {
        c.probe.That(false)
        cl.Close(e)
        return
    }
    // relaxed; read after octavian.Run returns
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

SecondaryRealmGcBody(w: mut Inside, p: mut &Probe) {
    script := "var sr = new ShadowRealm(); sr.evaluate(\"var peer_obj = { s: 'peer-' + 99, k: 42 };\"); var acc = ''; for (var i = 0; i < 4000; i++) acc = 'c' + i; $262.gc(); print(sr.evaluate(\"peer_obj.s + ':' + peer_obj.k\"), acc);"
    p.That(Prints(w, script, "peer-99:42 c3999\n"))
    p.That(!w.env.realm.IsSoleRealm() && w.env.realm.PeerCount() == 2)
    p.That(w.CollectionCount() > 0 && w.env.cycle.Markings() > 0 && !w.HeapLost())
}

test "O03 Secondary Realms: ShadowRealm peer roots survive moving nursery and full old-space evacuation + HV1" (sys: &System) {
    probe := Probe(seen: atomic.Atomic[u32].New(0), failed: atomic.Atomic[u32].New(0), census_blocks: atomic.Atomic[u64].New(99))
    c := Case(body: SecondaryRealmGcBody, probe: &probe, a: sys.arena)
    Run[&Case](sys.arena, sys.io, OptionsWith(halo.StressVerifyHeap | halo.StressEvacuateAll, 16), &c, ShadowRealmEngineBody) else {
        Assert(false)
        return
    }
    // relaxed; octavian.Run joined the body
    Assert(probe.AllHeld() && probe.census_blocks.Load(atomic.Relaxed) == 0)
}

EnvGlobalObjectRelocationBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "var go_tmp = { tag: 88 };", ""))
    k_go := Atom(mut w.env, "go_tmp") else {
        p.That(false)
        return
    }
    go_val := w.env.realm.GetGlobalBinding(k_go).val
    p.That(word.IsObject(go_val))
    old_idx := word.RefIndex(go_val)
    p.That(halo.IndexInNursery(&*w.env.s.bt, old_idx))

    saved_go := w.env.global_object
    w.env.global_object = go_val
    p.That(Prints(w, "go_tmp = null; var s = ''; for (var i = 0; i < 12000; i++) s = 'g' + i;", ""))
    moved_go := w.env.global_object
    w.env.global_object = saved_go

    p.That(w.CollectionCount() > 0 && !w.HeapLost())
    p.That(word.IsObject(moved_go) && word.RefIndex(moved_go) != old_idx)
    var set_ok := true
    DefineGlobal(mut w.env, k_go, moved_go) else { set_ok = false }
    p.That(set_ok)
    p.That(Prints(w, "print(go_tmp.tag);", "88\n"))
    p.That(!w.HeapLost())
}

test "O03 Env.global_object: young nursery object stored in Env.global_object relocates in place across moving GC + HV1" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), EnvGlobalObjectRelocationBody))
}

B5DirectCollectAndPublishBody(w: mut Inside, p: mut &Probe) {
    rs := w.env.root_scope else {
        p.That(false)
        return
    }

    // 1. Direct runtime.CollectNursery (used by tier_live.mk & first_helios_deopt_entry.mk) relocates both
    //    Env.root_scope handles and Env.global_object in place.
    p.That(Prints(w, "var b5_col_rs = { tag: 101 }; var b5_col_go = { tag: 202 };", ""))
    k_crs := Atom(mut w.env, "b5_col_rs") else {
        p.That(false)
        return
    }
    k_cgo := Atom(mut w.env, "b5_col_go") else {
        p.That(false)
        return
    }
    v_crs := w.env.realm.GetGlobalBinding(k_crs).val
    v_cgo := w.env.realm.GetGlobalBinding(k_cgo).val
    p.That(word.IsObject(v_crs) && word.IsObject(v_cgo))
    old_crs := word.RefIndex(v_crs)
    old_cgo := word.RefIndex(v_cgo)
    p.That(halo.IndexInNursery(&*w.env.s.bt, old_crs) && halo.IndexInNursery(&*w.env.s.bt, old_cgo))

    r_col := rs.Push(v_crs)
    defer r_col.Pop()
    p.That(Prints(w, "b5_col_rs = null; b5_col_go = null;", ""))
    saved_go1 := w.env.global_object
    w.env.global_object = v_cgo

    var col_ok := true
    if true {
        var sc1 := w.env.scratch.Sub() else {
            w.env.global_object = saved_go1
            p.That(false)
            return
        }
        defer sc1.Free()
        _ = runtime.CollectNursery(&sc1, mut w.env) else { col_ok = false }
    }
    moved_cgo := w.env.global_object
    w.env.global_object = saved_go1
    moved_crs := r_col.Get()
    p.That(col_ok && !w.HeapLost())
    p.That(word.IsObject(moved_crs) && word.RefIndex(moved_crs) != old_crs)
    p.That(word.IsObject(moved_cgo) && word.RefIndex(moved_cgo) != old_cgo)

    var restore1 := true
    DefineGlobal(mut w.env, k_crs, moved_crs) else { restore1 = false }
    DefineGlobal(mut w.env, k_cgo, moved_cgo) else { restore1 = false }
    p.That(restore1)
    p.That(Prints(w, "print(b5_col_rs.tag, b5_col_go.tag);", "101 202\n"))
    CheckAfterCollect(mut w.env)
    p.That(!w.HeapLost())

    // 2. Direct runtime.RunPublishStep3 (used by runtime/shared_struct.mk, agents/publish.mk, and
    //    builtins/atomics/shared_struct.mk) relocates Env.root_scope and Env.global_object across H7 nursery evacuation.
    p.That(Prints(w, "var b5_pub_rs = { tag: 303 }; var b5_pub_go = { tag: 404 }; var b5_pub_t = { tag: 505 };", ""))
    k_prs := Atom(mut w.env, "b5_pub_rs") else {
        p.That(false)
        return
    }
    k_pgo := Atom(mut w.env, "b5_pub_go") else {
        p.That(false)
        return
    }
    k_pt := Atom(mut w.env, "b5_pub_t") else {
        p.That(false)
        return
    }
    v_prs := w.env.realm.GetGlobalBinding(k_prs).val
    v_pgo := w.env.realm.GetGlobalBinding(k_pgo).val
    v_pt := w.env.realm.GetGlobalBinding(k_pt).val
    p.That(word.IsObject(v_prs) && word.IsObject(v_pgo) && word.IsObject(v_pt))
    old_prs := word.RefIndex(v_prs)
    old_pgo := word.RefIndex(v_pgo)
    old_pt := word.RefIndex(v_pt)
    p.That(halo.IndexInNursery(&*w.env.s.bt, old_prs) && halo.IndexInNursery(&*w.env.s.bt, old_pgo) && halo.IndexInNursery(&*w.env.s.bt, old_pt))

    r_pub := rs.Push(v_prs)
    defer r_pub.Pop()
    p.That(Prints(w, "b5_pub_rs = null; b5_pub_go = null;", ""))
    saved_go2 := w.env.global_object
    w.env.global_object = v_pgo

    var pub_ok := true
    if true {
        var sc2 := w.env.scratch.Sub() else {
            w.env.global_object = saved_go2
            p.That(false)
            return
        }
        defer sc2.Free()
        var ents := List[halo.PublishEntry].New(&sc2)
        defer { _ = ents.Done() }
        ents.Push(halo.PublishEntry(
            idx: old_pt,
            size_bytes: 32,
            is_string: false,
            is_slice: false,
            slice_parent: 0,
        )) else {
            w.env.global_object = saved_go2
            p.That(false)
            return
        }
        var no_refs: [0]halo.PublishRefSlot = []
        _ = runtime.RunPublishStep3(&sc2, mut w.env, mut ents, &no_refs) else { pub_ok = false }
    }
    moved_pgo := w.env.global_object
    w.env.global_object = saved_go2
    moved_prs := r_pub.Get()
    p.That(pub_ok && !w.HeapLost())
    p.That(word.IsObject(moved_prs) && word.RefIndex(moved_prs) != old_prs)
    p.That(word.IsObject(moved_pgo) && word.RefIndex(moved_pgo) != old_pgo)

    var restore2 := true
    DefineGlobal(mut w.env, k_prs, moved_prs) else { restore2 = false }
    DefineGlobal(mut w.env, k_pgo, moved_pgo) else { restore2 = false }
    p.That(restore2)
    p.That(Prints(w, "print(b5_pub_rs.tag, b5_pub_go.tag, b5_pub_t.tag);", "303 404 505\n"))
    CheckAfterCollect(mut w.env)
    p.That(!w.HeapLost())
}

test "O03 [B-5]: RunPublishStep3 and CollectNursery preserve and relocate Env.root_scope and Env.global_object + HV1" (sys: &System) {
    Assert(RunInsideWith(sys, GcOptions(0), B5DirectCollectAndPublishBody))
}
