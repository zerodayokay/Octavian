// A proxy with an ordinary, trap-free handler can delegate a read or
// call directly. Remember the absence of trap names, never the target,
// handler or a property value. Revocation clears both pointers in place.

import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape

/// A proxy stores its handler immediately after its target.
export const OffProxyHandler: u64 = OffProxyTarget + 8
/// End of the two proxy slots.
export const ProxyFixedEnd: u64 = OffProxyHandler + 8

struct HandlerProof {
    sid: u32
    proto: u32
    no_get: bool
    no_apply: bool
}

const NoHandlerProof: HandlerProof = HandlerProof(sid: 0, proto: 0, no_get: false, no_apply: false)

HandlerOrdinary(rec: &trusted.ShapeRecord, subspace: u16): bool {
    return rec.instance_type == cell.InstanceOrdinary && IsPlainRayIcShape(rec) &&
        (rec.flags & shape.ShapeFlagHasWatched) == 0 && rec.realm_subspace == subspace
}

InspectHandler(env: &Env, sid: u32): ?HandlerProof {
    if sid == 0 { return none }
    if BuiltinShapesValid(env) {
        for h in env.jobs.builtin_shapes.handlers {
            if h.sid == sid && (h.proto == 0 || h.proto == ObjectProtoShapeId(env)) { return some(h) }
        }
    }
    rec := env.ss.GetShape(sid)
    if !HandlerOrdinary(&rec, env.realm.Subspace()) { return none }
    var proof := HandlerProof(
        sid: sid, proto: 0,
        no_get: rec.descriptors.FindNewest(u32(rec.prop_count), env.names.proxy_get).IsNone(),
        no_apply: rec.descriptors.FindNewest(u32(rec.prop_count), env.names.proxy_apply).IsNone(),
    )
    if rec.prototype == realm.ProtoNull { return some(proof) }
    if rec.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto) { return none }
    psid := ObjectProtoShapeId(env)
    pr := env.ss.GetShape(psid)
    if psid == 0 || !HandlerOrdinary(&pr, env.realm.Subspace()) || pr.prototype != realm.ProtoNull {
        return none
    }
    proof.proto = psid
    proof.no_get = proof.no_get && pr.descriptors.FindNewest(u32(pr.prop_count), env.names.proxy_get).IsNone()
    proof.no_apply = proof.no_apply && pr.descriptors.FindNewest(u32(pr.prop_count), env.names.proxy_apply).IsNone()
    return some(proof)
}

// The caller has checked the instance type. Keep the original receiver
// through the whole walk. An inherited getter still sees the outer proxy.
ForwardProxy(env: &Env, obj: u32, call: bool): ?(target: word.Value, proof: HandlerProof) {
    hooks := env.proxy else { return none }
    if !hooks.standard_forwarding { return none }
    p := env.s.bt.ReadCell(env.s.c, obj, ProxyFixedEnd) else { return none }
    handler := p.Value(OffProxyHandler)
    if !word.IsObject(handler) { return none }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(handler), cage.ObjectHeaderBytes)
    proof := InspectHandler(env, sid) else { return none }
    target := p.Value(OffProxyTarget)
    if !word.IsObject(target) { return none }
    if (call && !proof.no_apply) || (!call && !proof.no_get) { return none }
    return some((target: target, proof: proof))
}

BuiltinShapes.RememberHandler(mut self, h: HandlerProof, id: u32, subspace: u16, epoch: u32) {
    if !self.Prepare(id, subspace, epoch) { return }
    if self.handlers[0].sid == h.sid { self.handlers[0] = h } else if self.handlers[1].sid == h.sid { self.handlers[1] = h } else {
        self.handlers[1] = self.handlers[0]
        self.handlers[0] = h
    }
}

FillProxyArgs(env: mut Env, f: word.Value, r: &Resolved, args: []word.Value, run: ArgRun, out: mut []word.Value) {
    var at := r.extra
    var b := f
    for _ in 0..r.levels {
        var h := HeapOf(mut *env.s)
        bi := word.RefIndex(b)
        list := exotic.BoundArguments(&h, bi)
        at = at -% u64(list.len)
        for j in 0..list.len {
            v := elements.ReadSlot(&h, &list, j) else { word.Undefined }
            out[Cast[int](at +% u64(j))] = v
        }
        b = exotic.BoundTarget(&h, bi)
    }
    off := Cast[int](r.extra)
    for j in 0..args.Len() {
        out[off + j] = args[j]
    }
    run_off := off + args.Len()
    for j in 0..u64(run.count) {
        out[run_off + Cast[int](j)] = env.vs.ReadReg(run.fp, run.first +% Trunc[u32](j))
    }
}

CallProxy(env: mut Env, f: word.Value, r: &Resolved, args: []word.Value, run: ArgRun, construct: bool): word.Value {
    if !construct && r.levels == 0 {
        var cur := word.RefIndex(r.target)
        for {
            next := ForwardProxy(&*env, cur, true) else { break }
            env.jobs.builtin_shapes.RememberHandler(next.proof, env.realm.Id(), env.realm.Subspace(), env.cycle.PublicShapeEpoch())
            cur = word.RefIndex(next.target)
            sid := env.s.bt.CellLoadShapeId(env.s.c, cur, cage.ObjectHeaderBytes)
            if env.ss.Table().Ref(sid).Header().instance_type != cell.InstanceProxy {
                return Invoke(env, next.target, r.this, word.Undefined, args, run, false)
            }
        }
    }
    if r.levels == 0 && run.count == 0 {
        if construct {
            return ProxyConstructHook(env, r.target, args, r.new_target)
        }
        return ProxyCallHook(env, r.target, r.this, args)
    }
    total := r.extra +% Cast[u64](args.Len()) +% u64(run.count)
    if total > u64(MaxArgs) {
        return ThrowIn(env, ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    n := Cast[int](total)
    if n <= 64 {
        var stack_buf: [64]word.Value = [word.Undefined; 64]
        FillProxyArgs(env, f, r, args, run, mut stack_buf[0..n])
        if construct {
            return ProxyConstructHook(env, r.target, stack_buf[0..n], r.new_target)
        }
        return ProxyCallHook(env, r.target, r.this, stack_buf[0..n])
    }
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    buf := sc.Slice[word.Value](n) else {
        return Fault(env, OutOfMemory)
    }
    FillProxyArgs(env, f, r, args, run, buf)
    if construct {
        return ProxyConstructHook(env, r.target, buf[..], r.new_target)
    }
    return ProxyCallHook(env, r.target, r.this, buf[..])
}
