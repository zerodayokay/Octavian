// Reuse only transitions observed after a successful call. Publishing a
// final shape is sound when the whole body consists of parameter copies
// and no store can reach an inherited descriptor. The cached information
// contains neither a receiver nor a prototype address.

import ic
import oct_heap.cage
import oct_heap.halo
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.shape

struct RecordShape {
    target: u32
    epoch: u32
    realm_id: u32
    proto_version: u64
    hops: int
    protos: [ic.MaxRayProtoHops]u32
}

const NoRecordShape: RecordShape = RecordShape(
    target: 0, epoch: halo.PublicShapeEpochUncacheable, realm_id: 0,
    proto_version: 0, hops: 0, protos: [0; ic.MaxRayProtoHops],
)

RecordEpoch(env: &Env): ?u32 {
    epoch := env.cycle.PublicShapeEpoch()
    if epoch == halo.PublicShapeEpochUncacheable || (epoch & 7) == halo.PubPhaseSweeping {
        return none
    }
    return some(epoch)
}

// An instance field or private brand must still be installed, even when
// the constructor itself contains nothing but assignments.
NoInstanceElements(env: &Env, ctor: word.Value): bool {
    if !word.IsObject(ctor) { return false }
    hdr := env.s.bt.ReadCell(env.s.c, word.RefIndex(ctor), closure.OffHomeObject) else { return false }
    rec := env.ss.GetShape(hdr.U32(0))
    if rec.instance_type != cell.InstanceClassConstructor { return false }
    count := hdr.U32(closure.OffCaptureCount)
    if count == 0 || u32(rec.internal_words) != closure.FunctionInternalWords(count) { return false }
    fn_cell := hdr.Resize(closure.CaptureOffset(count)) else { return false }
    return word.IsUndefined(fn_cell.Value(closure.CaptureOffset(count -% 1)))
}

// Accept a dense sequence of ordinary own properties, in source order.
// A setter could have run on the previous call. Inspect the final shape
// and the current chain independently before allowing the next call.
LearnRecordShape(env: &Env, obj: word.Value, fn_index: u32, width: u8): ?RecordShape {
    plan := &env.jobs.record_ctor
    img := env.code.States().Verified(fn_index) else { return none }
    if img.Ref().Addr() != plan.image || plan.count == 0 { return none }
    epoch := RecordEpoch(env) else { return none }
    target := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(obj), cage.ObjectHeaderBytes)
    var rec := env.ss.GetShape(target)
    subspace := env.realm.Subspace()
    if !IsPlainAddInlineProtoShape(&rec, subspace) || rec.instance_type != cell.InstanceOrdinary ||
        rec.flags != shape.ShapeFlagExtensible ||
        rec.inline_cap != width || rec.internal_words != 0 || Cast[int](rec.prop_count) != plan.count ||
        plan.count > Cast[int](width) {
        return none
    }
    for i in 0..plan.count {
        d := rec.descriptors.At(Cast[u32](i))
        if shape.DescriptorKey(d) != plan.stores[i].atom || shape.DescriptorSlot(d) != Cast[u32](i) ||
            shape.DescriptorAttrs(d) != shape.AttrDefaultData {
            return none
        }
    }
    var guard := NoRecordShape
    guard.epoch = epoch
    guard.realm_id = env.realm.Id()
    guard.proto_version = env.realm.ProtoVersion()
    guard.target = target
    for {
        proto := ResolveProtoIn(env, &rec) else { return none }
        if word.IsNull(proto) {
            if guard.hops == 0 { return none }
            return some(guard)
        }
        if !word.IsObject(proto) || guard.hops == ic.MaxRayProtoHops { return none }
        header := env.s.bt.ReadCell(env.s.c, word.RefIndex(proto), cage.ObjectHeaderBytes) else { return none }
        sid := header.U32(0)
        rec = env.ss.GetShape(sid)
        if !IsPlainAddInlineProtoShape(&rec, subspace) || rec.instance_type != cell.InstanceOrdinary {
            return none
        }
        for i in 0..plan.count {
            if rec.descriptors.FindNewest(u32(rec.prop_count), plan.stores[i].atom).IsSome() {
                return none
            }
        }
        guard.protos[guard.hops] = sid
        guard.hops += 1
    }
}

CanCopyRecord(env: &Env, t: &Temps): bool {
    guard := &env.jobs.record_ctor.guard
    if guard.target == 0 || guard.realm_id != env.realm.Id() ||
        guard.proto_version != env.realm.ProtoVersion() || env.pk.Pending() ||
        env.s.agent_cx.stress != 0 || env.s.agent_cx.collect_due != 0 {
        return false
    }
    epoch := RecordEpoch(env) else { return false }
    if guard.epoch != epoch || !NoInstanceElements(env, t.Load(&*env.vs, 1)) { return false }
    actual := OwnConstructorPrototype(env, t.Load(&*env.vs, 2)) else { return false }
    expected := GuardedPrototype(env, guard.target) else { return false }
    return actual == expected && ChainEndsAtNull(env, guard.target, guard.hops, &guard.protos)
}

CopyRecord(env: mut Env, t: &Temps, nargs: int, run: ArgRun, width: u8): ?word.Value {
    if Cast[u64](nargs) +% u64(run.count) > u64(MaxArgs) || !CanCopyRecord(&*env, t) {
        return none
    }
    var body: [RecordFieldLimit + 1]word.Value = [word.Undefined; RecordFieldLimit + 1]
    body[0] = 0
    plan := &env.jobs.record_ctor
    for i in 0..plan.count {
        param := plan.stores[i].param
        if param < Cast[u32](nargs) {
            body[i + 1] = t.Load(&*env.vs, CtorArgsFirst +% u64(param))
        } else {
            offset := param -% Cast[u32](nargs)
            if offset < run.count {
                body[i + 1] = env.vs.ReadReg(run.fp, run.first +% offset)
            }
        }
    }
    return TryFreshObject(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx,
        plan.guard.target, body[..1 + Cast[int](width)])
}
