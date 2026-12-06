// Why: young shape-only constructor prototypes must remain valid across nursery
// collections and corrupt prototype-pin enumeration must leave state untouched.
// What: unit tests verifying prototype-pin GC survival and corruption rollback.
// How: allocates young constructor prototypes, triggers CollectNursery, and checks
// preserved indices, methods, and root shapes alongside corrupted-pin handling.

import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm

/// The fixture puts an ordinary object or a native method in the nursery using its normal shape and exact payload.
YoungClone(env: mut Env, source: u32): vm.Error!u32 {
    s := mut *env.s
    sid := s.bt.CellLoadShapeId(s.c, source, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    bytes := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    kind := s.bt.CellLoadAux8(s.c, source, bytes)
    idx := s.nursery.AllocCell(s.c, s.tbl, s.pool, mut *s.bt, mut *s.chunks, mut *s.agent_cx, bytes, sid, kind, 0, none) else {
        fail OutOfMemory
    }
    body := s.bt.CellBytes(s.c, source, bytes, 8, bytes -% 8) else {
        fail vm.RangeError
    }
    if !s.bt.CellWriteBytes(s.c, idx, bytes, 8, body) {
        fail vm.RangeError
    }
    return idx
}

SlotShape(env: &Env, w: word.Value): u32 {
    return env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(w), cage.ObjectHeaderBytes)
}

PrototypeHeapOk(env: &Env, a: &Arena): OutOfMemory!bool {
    v := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    hooks := cx.NoVerifyHooks
    heap := try walk.Walk(a, &v, &hooks)
    rem := try verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx)
    return heap.Ok() && rem.Ok()
}

/// Old-space cycles remain unwired in the engine. Give the test's ordinary AgentRoots to the Halo test driver.
MarkPrototypeFixture(env: mut Env, a: &Arena, proto: u32): OutOfMemory!bool {
    layouts := halo.Layouts(shapes: env.ss.Table(), types: env.types)
    var src := AgentRoots.Of(mut *env.realm, mut *env.jobs, env.ss, env.agent)
    var p := halo.NurseryParts(c: env.s.c, tbl: env.s.tbl, pool: env.s.pool, bt: mut *env.s.bt, chunks: mut *env.s.chunks, old: mut *env.s.old, bctx: mut *env.s.bctx, agent_cx: mut *env.s.agent_cx, layouts: layouts, state: none, cycle: mut *env.cycle, large: mut *env.s.large)
    var r := halo.NurseryRoots[AgentRoots](vs: mut *env.vs, code_table: &*env.code, source: mut src, trusted_rem: mut *env.trusted_rem)
    if !env.s.nursery.RunOldCycle(a, mut p, mut r) {
        return false
    }
    var oracle := verify.OracleInput[AgentRoots](c: env.s.c, bt: &*env.s.bt, layouts: layouts, agent_cx: mut *env.s.agent_cx, vs: mut *env.vs, code_table: &*env.code, source: mut src)
    rep := try verify.CheckMarked(a, mut oracle, env.cycle.Epoch())
    return rep.Ok() && env.s.bt.HasMarkBit(proto)
}

CheckPrototypeCollection(env: mut Env, a: &Arena, ck: mut string.Checks): string.HeapError!void {
    // The source cells and the constructor used across nursery pauses deliberately start in old space.
    blank := try NewObj(env)
    method_source := Builtin(env, 8, false)
    ctor := Builtin(env, 4, true)
    ck.That(!env.s.nursery.Attached() && !halo.NamesNursery(&*env.s.bt, ctor))
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    live := try YoungClone(env, blank)
    proto := try YoungClone(env, blank)
    dead := try YoungClone(env, blank)
    method := try YoungClone(env, word.RefIndex(method_source))
    pw := word.EncodeObjectUnchecked(proto)
    mw := word.EncodeObjectUnchecked(method)
    m := try Atom(env, "m")
    ck.That(GenericDefineNamed(env, pw, m, mw) == mw)
    ck.That(GenericDefineNamed(env, ctor, env.names.prototype, pw) == pw)
    inst := OrdinaryCreateFromConstructor(env, ctor, realm.IntrinsicId.ObjectProto)
    if !word.IsObject(inst) {
        fail vm.RangeError
    }
    sid := SlotShape(&*env, inst)
    rec := env.ss.GetShape(sid)
    ck.That(rec.prototype == pw && rec.parent == trusted.InvalidShapeId)
    ck.That(env.s.bt.GetDesc(proto >> 12).pinned_count == 1)
    // The instance is live, but only its shape holds the prototype. The live neighbour precedes it in from-space.
    ck.That(GenericDefineNamed(env, ctor, env.names.prototype, word.Undefined) == word.Undefined)
    try EnqueueJob(env, word.EncodeObjectUnchecked(live))
    env.s.agent_cx.pending = inst
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    ck.That(env.s.nursery.CollectionCount() == 1)
    ck.That(env.s.bt.LoadState(proto >> 12) == trusted.BlockStateOldPrivate && env.s.bt.HasStartBit(proto))
    ck.That(!env.s.bt.HasStartBit(dead) && !env.s.bt.HasStartBit(live) && !env.s.bt.HasStartBit(method))
    ck.That(word.RefIndex(env.jobs.jobs.Items()[0]) != live && (try PrototypeHeapOk(&*env, a)))
    young_method := GenericGetNamed(env, env.s.agent_cx.pending, m)
    ck.That(word.IsObject(young_method) && word.RefIndex(young_method) != method && halo.NamesNursery(&*env.s.bt, young_method))
    ck.That(Call0(env, young_method, env.s.agent_cx.pending) == word.BoxInt32(42))
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    ck.That(env.s.nursery.CollectionCount() == 2 && (try PrototypeHeapOk(&*env, a)))
    stable := word.EncodeObjectUnchecked(proto)
    ck.That(GenericDefineNamed(env, ctor, env.names.prototype, stable) == stable)
    next := OrdinaryCreateFromConstructor(env, ctor, realm.IntrinsicId.ObjectProto)
    if !word.IsObject(next) {
        fail vm.RangeError
    }
    ck.That(SlotShape(&*env, next) == sid && GetPrototypeOf(env, word.RefIndex(next)) == stable)
    ck.That(env.s.bt.GetDesc(proto >> 12).pinned_count == 1)
    promoted_method := GenericGetNamed(env, next, m)
    ck.That(!halo.NamesNursery(&*env.s.bt, promoted_method) && Call0(env, promoted_method, next) == word.BoxInt32(42))
    _ = GenericDefineNamed(env, ctor, env.names.prototype, word.Undefined)
    env.s.agent_cx.pending = next
    ck.That(try MarkPrototypeFixture(env, a, proto))
    ck.That(env.s.bt.HasStartBit(proto) && !env.s.bt.HasStartBit(dead) && (try PrototypeHeapOk(&*env, a)))
    // Sweeping made the pinned block's dead lines available to the old allocator without moving its prototype.
    // Use a shape with no slots so allocation initializes the whole cell.
    empty := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 0, 0, env.realm.Subspace(), 0))
    s := mut *env.s
    var reused := false
    for _ in 0..2500 {
        idx := s.old.AllocPretenured(s.c, s.tbl, s.pool, mut *s.bt, mut *s.chunks, &*s.agent_cx, cell.ObjectCellSize(0, 0), empty, elements.KindPackedInt32, none) else {
            fail OutOfMemory
        }
        if idx >> 12 == proto >> 12 {
            reused = true
            break
        }
    }
    ck.That(reused && GetPrototypeOf(env, word.RefIndex(env.s.agent_cx.pending)) == stable)
}

PrototypeCollection(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    CheckPrototypeCollection(env, fx.a, mut *ck) else {
        ck.That(false)
    }
}

test "L-412: a constructor's young shape-only prototype keeps its index, method and root shape through collections" (sys: &System) {
    Assert(WithEnv(sys, PrototypeCollection).Must())
}

/// A corrupt tail, span or pin count makes the collection stop before it changes roots or promotes a seeded cell.
FailPrototypeSeed(env: mut Env, ck: mut string.Checks, defect: u32): string.HeapError!void {
    blank := try NewObj(env)
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    proto := try YoungClone(env, blank)
    neighbour := try YoungClone(env, blank)
    w := try NewOrdinaryObject(env, word.EncodeObjectUnchecked(proto), realm.IntrinsicId.ObjectProto)
    b := proto >> 12
    ck.That(env.s.bt.GetDesc(b).pinned_count == 1)
    if defect == 0 {
        env.s.agent_cx.alloc_top = env.s.agent_cx.alloc_top +% Trunc[uint](cage.BlockSize)
    } else if defect == 1 {
        ck.That(env.s.bt.CellStoreShapeId(env.s.c, neighbour, cage.ObjectHeaderBytes, 0xFFFF_FFFF))
    } else {
        ck.That(env.s.bt.IncPinned(b))
    }
    env.s.agent_cx.pending = w
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    ck.That(halo.Flagged(&*env.s.agent_cx) && env.s.nursery.CollectionCount() == 0)
    ck.That(env.s.nursery.BlockCount() == 1 && env.s.bt.LoadState(b) == trusted.BlockStateNursery)
    ck.That(!env.s.bt.HasStartBit(proto) && env.s.agent_cx.pending == w)
}

BadPrototypeTail(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    FailPrototypeSeed(env, mut *ck, 0) else {
        ck.That(false)
    }
}

BadPrototypeSpan(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    FailPrototypeSeed(env, mut *ck, 1) else {
        ck.That(false)
    }
}

BadPrototypeCount(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    FailPrototypeSeed(env, mut *ck, 2) else {
        ck.That(false)
    }
}

test "L-412: a corrupt prototype-pin enumeration leaves the from-space state and roots unchanged" (sys: &System) {
    Assert(WithEnv(sys, BadPrototypeTail).Must())
    Assert(WithEnv(sys, BadPrototypeSpan).Must())
    Assert(WithEnv(sys, BadPrototypeCount).Must())
}
