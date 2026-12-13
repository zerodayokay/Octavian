// Why: Host and intrinsic calls can enter another realm. Their globals, errors
// and prototype fallbacks must come from the function that owns the operation.
// What: Native invocation, function realm lookup and GetPrototypeFromConstructor.
// How: Use the closure's owning id or an installed intrinsic's shape subspace.
// Follow bound targets and proxies without observable property reads. Restore
// the active realm on every return, including throws and termination.

import oct_front.lumen
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.shape
import oct_object.cell
import oct_object.closure
import oct_object.exotic
import oct_object.realm

/// Byte offset of [[ProxyTarget]] in a proxy's first internal word.
export const OffProxyTarget: u64 = 16

// Functions created by script have an explicit realm id. During installation
// some native methods are created before the new realm is attached to Env.
// Their subspace still identifies that realm after the installer finishes.
FunctionOwner(env: &Env, idx: u32): u32 {
    rid := env.s.bt.CellLoadRef32(env.s.c, idx, closure.OffHomeObject, closure.OffFunctionRealm)
    if rid != 0 {
        return rid
    }
    rec := LookShape(env, idx)
    owner := env.realm.SubspaceRealmId(rec.realm_subspace)
    return if owner == realm.InvalidRealmId { env.realm.Id() } else { owner }
}

// Both interpreter and generated-code entries use the already rooted callee
// in the frame. Keep the ordinary one-realm call free of additional shape reads.
RunNativeInRealm(env: mut Env, fp: u64, native: NativeFn): word.Value {
    if env.realm.SecondaryRealmCount() == 0 {
        return native(env, fp)
    }
    prev := SwitchEnvToCalleeRealm(env, CalleeArg(&*env, fp))
    defer RestoreEnvFromCalleeRealm(env, prev)
    return native(env, fp)
}

// ECMA-262 7.3.24 GetFunctionRealm (sec-getfunctionrealm)
// A bound function and a proxy delegate to their immutable targets. A proxy
// can become revoked while its prototype getter is executing.
ConstructorRealm(env: mut Env, ctor: word.Value): ?u32 {
    var cur := ctor
    for word.IsObject(cur) {
        if TermPending(&*env) {
            return none
        }
        idx := word.RefIndex(cur)
        rec := LookShape(&*env, idx)
        if rec.instance_type == cell.InstanceBoundFunction {
            cur = env.s.bt.CellLoadValue(env.s.c, idx, exotic.OffBoundThis, exotic.OffBoundTarget)
            continue
        }
        if rec.instance_type == cell.InstanceProxy {
            size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
            cur = env.s.bt.CellLoadValue(env.s.c, idx, size, OffProxyTarget)
            if !word.IsObject(cur) {
                _ = ThrowIn(env, ErrorKind.TypeError, "Cannot get the realm of a revoked proxy")
                return none
            }
            continue
        }
        if IsFunctionInstanceType(rec.instance_type) {
            return some(FunctionOwner(&*env, idx))
        }
        break
    }
    return some(env.realm.Id())
}

// ECMA-262 10.1.14 GetPrototypeFromConstructor (sec-getprototypefromconstructor)
/// Read prototype exactly once. For a non-object value resolve the intrinsic
/// in the constructor's realm. Undefined requests the current root default.
export ConstructorPrototype(env: mut Env, ctor: word.Value, fallback: realm.IntrinsicId): word.Value {
    if !word.IsObject(ctor) {
        return word.Undefined
    }
    if proto := OwnConstructorPrototype(&*env, ctor) { return proto }
    t := ReserveTopWith(env, &[ctor]) else {
        return word.Exc
    }
    defer Release(env, t)
    proto := GenericGetNamed(env, t.Load(&*env.vs, 0), env.names.prototype)
    if word.IsSentinel(proto) || word.IsObject(proto) {
        return proto
    }
    rid := ConstructorRealm(env, t.Load(&*env.vs, 0)) else {
        return if TermPending(&*env) { word.Term } else { word.Exc }
    }
    if rid == env.realm.Id() {
        return word.Undefined
    }
    return env.realm.GetIntrinsicIn(rid, fallback) else { InternalIn(env) }
}

/// Constructors with a non-configurable intrinsic prototype can skip the
/// property read when the active constructor itself is the new target.
export IntrinsicConstructorPrototype(env: mut Env, target: word.Value, ctor: realm.IntrinsicId, proto: realm.IntrinsicId): word.Value {
    if target == env.realm.GetIntrinsic(ctor) {
        return word.Undefined
    }
    return ConstructorPrototype(env, target, proto)
}

const DynamicAsync: i32 = 1
const DynamicGenerator: i32 = 2
const DynamicAsyncGenerator: i32 = 3
const AsyncFnProtoIndex: u32 = 0
const GenFnProtoIndex: u32 = 1
const AsyncGenFnProtoIndex: u32 = 2

// ECMA-262 20.2.1.1.1 CreateDynamicFunction (sec-createdynamicfunction)
// The new function's code and own prototype are created in the active realm.
// Only its [[Prototype]] fallback follows newTarget to a different realm.
DynamicPrototype(env: mut Env, t: &Temps, nt_slot: u64, kind: i32): word.Value {
    proto := GenericGetNamed(env, t.Load(&*env.vs, nt_slot), env.names.prototype)
    if word.IsSentinel(proto) || word.IsObject(proto) {
        return proto
    }
    rid := ConstructorRealm(env, t.Load(&*env.vs, nt_slot)) else {
        return if TermPending(&*env) { word.Term } else { word.Exc }
    }
    if rid == env.realm.Id() {
        return word.Undefined
    }
    prev := SwitchToFunctionRealm(env, rid)
    defer RestoreEnvFromCalleeRealm(env, prev)
    if kind == DynamicAsync {
        cl := GetAsyncFunctionProtos(env)
        if word.IsSentinel(cl) {
            return cl
        }
        return CaptureListAtIn(&*env, word.RefIndex(cl), AsyncFnProtoSlotCount, AsyncFnProtoIndex)
    }
    if kind == DynamicGenerator {
        cl := GetGeneratorProtos(env)
        if word.IsSentinel(cl) {
            return cl
        }
        return CaptureListAtIn(&*env, word.RefIndex(cl), GenProtoSlotCount, GenFnProtoIndex)
    }
    if kind == DynamicAsyncGenerator {
        cl := GetAsyncGeneratorProtos(env)
        if word.IsSentinel(cl) {
            return cl
        }
        return CaptureListAtIn(&*env, word.RefIndex(cl), AsyncGenProtoSlotCount, AsyncGenFnProtoIndex)
    }
    return env.realm.GetIntrinsic(realm.IntrinsicId.FunctionProto)
}

// Avoid creating temporaries for an ordinary own data property. In
// particular, an uninitialized lazy prototype, a proxy or a non-object
// still needs the normal lookup and realm-dependent fallback.
OwnConstructorPrototype(env: &Env, ctor: word.Value): ?word.Value {
    header := env.s.bt.ReadCell(env.s.c, word.RefIndex(ctor), cage.ObjectHeaderBytes) else { return none }
    sid := header.U32(cage.OffShapeId)
    rec := env.ss.GetShape(sid)
    if (rec.instance_type != cell.InstanceClassConstructor && rec.instance_type != cell.InstanceFunction) ||
        (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet)) != 0 { return none }
    if IsLazyPrototype(env.s.Cells(), word.RefIndex(ctor), &rec) { return none }
    d := rec.descriptors.FindNewest(u32(rec.prop_count), env.names.prototype) else { return none }
    if (shape.DescriptorAttrs(d) & shape.AttrAccessor) != 0 { return none }
    loc := shape.ResolveSlot(&rec, shape.DescriptorSlot(d))
    if !loc.is_inline { return none }
    r := header.Resize(cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))) else { return none }
    v := r.Value(loc.inline_byte_offset)
    return if word.IsObject(v) { some(v) } else { none }
}

// Derived constructors have an initially unbound this. RunDerivedBody
// handles it on Ray. Glint still needs generic property stores in
// ordinary function constructors.
NeedsRayConstructor(env: &Env, fn_index: u32, entry: trusted.CodeTableEntry): bool {
    img := env.code.States().Verified(fn_index) else { return true }
    info := lumen.ImageFunction(img.Bytes()) else { return true }
    return info.kind == lumen.FunctionKind.DerivedCtor ||
        (entry.Kind() == trusted.CodeKindFnGlint && info.kind != lumen.FunctionKind.BaseCtor)
}
