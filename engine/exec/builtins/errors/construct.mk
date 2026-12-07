import builtins.object
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_platform.vm
import runtime

// Error objects made by the constructors (ECMA-262 20.5.1.1, 20.5.6.1.1, 20.5.7.1): an object of the Error instance
// type, whose [[ErrorData]] is cell.mk's Error row (a raw word, then a value word), its prototype `newTarget`'s
// `prototype` or the realm's %NativeError.prototype%.
// Rooting (13 1.2, L-367): a constructor keeps the error it makes, the value a step carries across a call that may
// collect, and a key atom no shape names yet in temporaries of its frame (ErrObject, ErrValue, ErrKey); `message`,
// `options` and `newTarget` are re-read from the frame. ThrowNative, which has no frame of its own, roots its error in
// `cx.pending` (02 RT1) from the moment it is made.
// OCT: runtime.NewError makes the four kinds its throw helpers throw, with the current realm's prototype only; this
// path takes any NativeError and `newTarget`. One maker of Error cells is the coordinator's call (status Q3).
// OCT: stub until L1-90: each slow function's first line is L1-90's `Cov`, which does not exist yet.

/// The attributes of `message`, `cause`, `errors` and `stack`: writable, configurable, not enumerable
/// (CreateNonEnumerableDataPropertyOrThrow).
export const HiddenAttrs: u8 = shape.AttrWritable | shape.AttrConfigurable

/// A constructor's temporaries: the error object, a value carried across a call, and a key's atom (a String word).
const ErrObject: u64 = 0
const ErrValue: u64 = 1
const ErrKey: u64 = 2
const ErrCells: u64 = 3

/// A new Error cell of the interned root of the current realm's %`fallback`% (S9), [[ErrorData]] empty, or a sentinel.
NewErrorCell(env: mut runtime.Env, fallback: realm.IntrinsicId): word.Value {
    o := MakeErrorCell(env, fallback) else err {
        _ = err
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o)
}

/// The cell of a new Error of the interned root of %`fallback`% (S9): [[ErrorData]] empty.
MakeErrorCell(env: mut runtime.Env, fallback: realm.IntrinsicId): vm.Error!u32 {
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceError, realm.EncodeIntrinsicProto(fallback), 3, 2, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedAny, closure.NoSlots[..])
    if !h.StoreRaw64(o.idx, o.size, OffErrorData, 0) || !h.InitValue(o.idx, o.size, OffErrorValue, word.Undefined) {
        fail vm.RangeError
    }
    return o.idx
}

// ECMA-262 7.3.7 CreateNonEnumerableDataPropertyOrThrow (sec-createnonenumerabledatapropertyorthrow)
/// Defines `key` on object `o` as a hidden data property holding `v`: false with a sentinel pending when it throws.
/// The caller makes `key` before it reads `o` and `v`, so nothing allocates between those reads and the define.
export DefineHidden(env: mut runtime.Env, o: word.Value, key: prop.PropertyKey, v: word.Value): bool {
    // 1. Assert: O is an ordinary, extensible object with no non-configurable properties.
    // 2. Let newDesc be the PropertyDescriptor { [[Value]]: V, [[Writable]]: true, [[Enumerable]]: false,
    // [[Configurable]]: true }. 3. Perform ! DefinePropertyOrThrow(O, P, newDesc).
    r := runtime.DefineOwnProperty(env, word.RefIndex(o), key, &runtime.DataDescriptor(v, HiddenAttrs))
    if word.IsSentinel(r) {
        return false
    }
    if r == word.False {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "cannot define property")
        return false
    }
    return true
}

/// The key of the agent's `message` atom (runtime.Names, alive as long as the agent): no allocation.
MessageKey(env: &runtime.Env): prop.PropertyKey {
    return prop.AtomPropertyKey(env.s.Cells(), env.names.message)
}

/// Interns `name` into temporary `at` of `t` as a String word, so the atom stays alive while it is rooted there:
/// false with an internal error pending.
RootName(env: mut runtime.Env, t: &runtime.Temps, at: u64, name: str): bool {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, at, word.EncodeStringUnchecked(atom))
    return true
}

/// The key of the atom rooted in temporary `at` of `t` (RootName).
RootedKey(env: &runtime.Env, t: &runtime.Temps, at: u64): prop.PropertyKey {
    return prop.AtomPropertyKey(env.s.Cells(), word.RefIndex(t.Load(&*env.vs, at)))
}

/// Reads argument `i` directly from `vs` at frame `fp` (disjoint borrow from `env.s` for post-alloc CS38 reload).
ReadFrameArg(vs: &stack.VmStack, fp: u64, i: u32): word.Value {
    argc := vs.ReadFrameCell(fp, stack.CellArgc)
    return if u64(i) < argc { vs.ReadFrameCell(fp, stack.CellArgsBase +% u64(i)) } else { word.Undefined }
}

/// Fast single-allocation Error cell for default-constructor calls with `undefined` or String `message`, non-object
/// `options`, and `<= 2` inline-packable stack frames: skips Reserve, PrototypeFrom, SetPrototypeOf, DefineOwnProperty,
/// and Array allocation. Reloads `message` from `env.vs` after `NewObjectCell` so no heap ref crosses GC (CS38).
MakeFastErrorCell(
    env: mut runtime.Env,
    fp: u64,
    fallback: realm.IntrinsicId,
    first: u32,
    has_msg: bool,
    packed: InlinePackedFrames,
): vm.Error!u32 {
    // Use inline_cap = 1 (40 bytes, matching runtime.NewError) so default errors share shapes with engine throws and
    // cut nursery footprint by 29% relative to the 3-slot slow-path shape.
    root := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceError, realm.EncodeIntrinsicProto(fallback), 1, 2, env.realm.Subspace(), 0))
    sid := if has_msg {
        try env.ss.AddDataProperty(root, env.names.message, HiddenAttrs)
    } else {
        root
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedAny, closure.NoSlots[..])
    if !h.StoreRaw64(o.idx, o.size, OffErrorData, packed.data) || !h.InitValue(o.idx, o.size, OffErrorValue, packed.Val()) {
        fail vm.RangeError
    }
    if has_msg {
        live_msg := ReadFrameArg(&*env.vs, fp, first)
        if !h.InitValue(o.idx, o.size, cell.InlineSlotOffset(2, 0), live_msg) {
            fail vm.RangeError
        }
    }
    return o.idx
}

/// Attempts the zero-overhead Error construction fast path when `newTarget` is the realm's own intrinsic constructor
/// (whose `prototype` is `AttrFixed` == `%fallback%`), `message` is undefined or a String, `options` is not an Object,
/// and the call stack fits in inline [[ErrorData]] (`<= 2` frames). Returns `none` to fall back to `ConstructError`.
TryConstructErrorFast(
    env: mut runtime.Env,
    fp: u64,
    fallback: realm.IntrinsicId,
    first: u32,
    has_msg: bool,
): ?word.Value {
    walk := WalkInlineFrames(&*env, fp, true)
    if walk.count > 2 {
        return none
    }
    packed := TryPackInlineFrames(walk.count, walk.f0, walk.f1) else {
        return none
    }
    idx := MakeFastErrorCell(env, fp, fallback, first, has_msg, packed) else err {
        _ = err
        return some(runtime.InternalIn(env))
    }
    return some(word.EncodeObjectUnchecked(idx))
}

/// Captures frames from `env`'s VM stack (skipping active frame `fp`) into the Error object in `t[ErrObject]`.
/// Uses the zero-memset `WalkInlineFrames` path for `<= 2` frames before falling back to full `CaptureStackFrames`.
CaptureErrorFrames(env: mut runtime.Env, fp: u64, t: &runtime.Temps): bool {
    walk := WalkInlineFrames(&*env, fp, true)
    if walk.count == 0 {
        return true
    }
    if walk.count <= 2 {
        if packed := TryPackInlineFrames(walk.count, walk.f0, walk.f1) {
            var h := runtime.HeapOf(mut *env.s)
            err_idx := word.RefIndex(t.Load(&*env.vs, ErrObject))
            rec := env.ss.GetShape(h.ShapeId(err_idx))
            size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
            if !h.StoreValue(err_idx, size, OffErrorValue, packed.Val()) || !h.StoreRaw64(err_idx, size, OffErrorData, packed.data) {
                _ = runtime.InternalIn(env)
                return false
            }
            return true
        }
    }
    var frames: [MaxStackFrames]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: 0); MaxStackFrames]
    frame_n := CaptureStackFrames(env, fp, NoOptArg, true, mut frames)
    return StoreCapturedFrames(env, t, ErrObject, ErrValue, frames[0..frame_n])
}

// ECMA-262 20.5.1.1 Error (sec-error-message)
// Steps 2 to 5, shared by every NativeError (20.5.6.1.1) and by AggregateError (20.5.7.1 steps 2 to 4).
/// The Error object for the frame at `fp`'s newTarget (the active function when the call had none), with `message`
/// argument `first` and `options` argument `first + 1`, in temporary ErrObject of `t`; or a sentinel.
ConstructError(
    env: mut runtime.Env,
    fp: u64,
    t: &runtime.Temps,
    ctor_id: realm.IntrinsicId,
    fallback: realm.IntrinsicId,
    first: u32,
): word.Value {
    // 2. Let O be ? OrdinaryCreateFromConstructor(newTarget, "%Error.prototype%", « [[ErrorData]] »).
    // OCT: the cell is made before GetPrototypeFromConstructor's Get, which is unobservable (nothing reaches the cell
    // yet), so the prototype goes straight into the prototype edge and no Mk local holds it across the allocation.
    o := NewErrorCell(env, fallback)
    if word.IsSentinel(o) {
        return o
    }
    t.Store(mut *env.vs, ErrObject, o)
    // Capture the call stack at construction before PrototypeFrom, ToString(message), or cause getters run.
    if !CaptureErrorFrames(env, fp, t) {
        return word.Exc
    }
    nt := NewTargetOrCallee(env, fp)
    ctor := env.realm.GetIntrinsic(ctor_id)
    fallback_proto := env.realm.GetIntrinsic(fallback)
    if !(word.IsObject(ctor) && nt == ctor && word.IsObject(fallback_proto)) {
        if p := object.PrototypeFrom(env, nt) {
            if word.IsSentinel(p) {
                return p
            }
            if p != env.realm.GetIntrinsic(fallback) {
                // The prototype edge (S11); a fresh object is extensible, so it cannot refuse.
                r := runtime.SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, ErrObject)), p)
                if word.IsSentinel(r) {
                    return r
                }
            }
        }
    }
    // 3. If message is not undefined, then
    message := runtime.Arg(&*env, fp, first)
    if !word.IsUndefined(message) {
        // a. Let msg be ? ToString(message).
        msg := if word.IsString(message) { message } else { runtime.ToString(env, message) }
        if word.IsSentinel(msg) {
            return msg
        }
        // b. Perform CreateNonEnumerableDataPropertyOrThrow(O, "message", msg).
        if !DefineHidden(env, t.Load(&*env.vs, ErrObject), MessageKey(&*env), msg) {
            return word.Exc
        }
    }
    // 4. Perform ? InstallErrorCause(O, options).
    if !InstallErrorCause(env, fp, t, first +% 1) {
        return word.Exc
    }
    // 5. Return O.
    return t.Load(&*env.vs, ErrObject)
}

// ECMA-262 20.5.9.1 InstallErrorCause (sec-installerrorcause)
/// Copies `options.cause` (options is argument `at` of the frame at `fp`) onto the error in ErrObject of `t` when
/// present: false with a sentinel pending when a step throws.
InstallErrorCause(env: mut runtime.Env, fp: u64, t: &runtime.Temps, at: u32): bool {
    // 1. If options is an Object and ? HasProperty(options, "cause") is true, then
    if !word.IsObject(runtime.Arg(&*env, fp, at)) {
        // 2. Return unused.
        return true
    }
    // The "cause" atom stays rooted in ErrKey: HasProperty and Get may run script that drops the last name of it.
    if !RootName(env, t, ErrKey, "cause") {
        return false
    }
    has := runtime.ObjectHasProperty(env, word.RefIndex(runtime.Arg(&*env, fp, at)), RootedKey(&*env, t, ErrKey))
    if word.IsSentinel(has) {
        return false
    }
    if has == word.False {
        return true
    }
    // a. Let cause be ? Get(options, "cause").
    options := runtime.Arg(&*env, fp, at)
    cause := runtime.GetProperty(env, word.RefIndex(options), RootedKey(&*env, t, ErrKey), options)
    if word.IsSentinel(cause) {
        return false
    }
    // b. Perform CreateNonEnumerableDataPropertyOrThrow(O, "cause", cause).
    return DefineHidden(env, t.Load(&*env.vs, ErrObject), RootedKey(&*env, t, ErrKey), cause)
}

/// Throws a new error whose prototype is the current realm's `proto` (a %NativeError.prototype%) with `message`: EXC
/// with the error pending, runtime.ThrowIn's form for the kinds it does not name (URIError, EvalError). The error is
/// pending (a root, 02 RT1) from the moment it is made, so the message's allocation cannot lose it.
export ThrowNative(env: mut runtime.Env, proto: realm.IntrinsicId, message: str): word.Value {
    e := NewErrorCell(env, proto)
    if word.IsSentinel(e) {
        return e
    }
    env.s.agent_cx.pending = e
    if !CaptureFramesIntoPending(env) {
        return word.Exc
    }
    msg := object.NewString(env, message.AsBytes())
    if word.IsSentinel(msg) {
        return msg
    }
    // A define that throws leaves its own error pending, which is then the one thrown.
    _ = DefineHidden(env, env.s.agent_cx.pending, MessageKey(&*env), msg)
    return word.Exc
}

/// The `newTarget` a NativeError constructor uses: the frame's, or the active function for a [[Call]] (20.5.1.1
/// step 1: "If NewTarget is undefined, let newTarget be the active function object").
export NewTargetOrCallee(env: mut runtime.Env, fp: u64): word.Value {
    nt := runtime.NewTargetArg(&*env, fp)
    return if word.IsUndefined(nt) { runtime.CalleeArg(&*env, fp) } else { nt }
}

/// A NativeError constructor's native body: takes the zero-overhead inline-stack fast path for default-constructor
/// calls, else falls back to ConstructError in temporaries of its frame.
NativeErrorIn(env: mut runtime.Env, fp: u64, ctor_id: realm.IntrinsicId, fallback: realm.IntrinsicId): word.Value {
    nt := NewTargetOrCallee(env, fp)
    ctor := env.realm.GetIntrinsic(ctor_id)
    proto_w := env.realm.GetIntrinsic(fallback)
    msg := runtime.Arg(&*env, fp, 0)
    opts := runtime.Arg(&*env, fp, 1)
    if word.IsObject(ctor) && nt == ctor && word.IsObject(proto_w) && (word.IsUndefined(msg) || word.IsString(msg)) && !word.IsObject(opts) {
        if fast := TryConstructErrorFast(env, fp, fallback, 0, word.IsString(msg)) {
            return fast
        }
    }
    t := runtime.Reserve(env, fp, 2, ErrCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ConstructError(env, fp, &t, ctor_id, fallback, 0)
}

/// Maps a `NativeError` prototype intrinsic id to its paired constructor intrinsic id for the fast path.
CtorForNativeErrorProto(proto_id: realm.IntrinsicId): realm.IntrinsicId {
    return match proto_id {
        realm.IntrinsicId.EvalErrorProto { realm.IntrinsicId.EvalError }
        realm.IntrinsicId.RangeErrorProto { realm.IntrinsicId.RangeError }
        realm.IntrinsicId.ReferenceErrorProto { realm.IntrinsicId.ReferenceError }
        realm.IntrinsicId.SyntaxErrorProto { realm.IntrinsicId.SyntaxError }
        realm.IntrinsicId.TypeErrorProto { realm.IntrinsicId.TypeError }
        realm.IntrinsicId.UriErrorProto { realm.IntrinsicId.UriError }
        realm.IntrinsicId.WebAssemblyCompileErrorProto { realm.IntrinsicId.WebAssemblyCompileError }
        realm.IntrinsicId.WebAssemblyLinkErrorProto { realm.IntrinsicId.WebAssemblyLinkError }
        realm.IntrinsicId.WebAssemblyRuntimeErrorProto { realm.IntrinsicId.WebAssemblyRuntimeError }
        _ { realm.IntrinsicId.Error }
    }
}

/// Shared NativeError constructor helper reusing exact `Error` / `NativeError` semantics (`.stack`, `.cause`,
/// `new.target` subclassing, and fast-path inline stack capture) for `proto_id` (ECMA-262 20.5.6.1.1, W1D).
export ConstructNativeErrorIn(env: mut runtime.Env, fp: u64, proto_id: realm.IntrinsicId): word.Value {
    return NativeErrorIn(env, fp, CtorForNativeErrorProto(proto_id), proto_id)
}

/// The native of Error (20.5.1.1).
export ErrorNative(env: mut runtime.Env, fp: u64): word.Value {
    return NativeErrorIn(env, fp, realm.IntrinsicId.Error, realm.IntrinsicId.ErrorProto)
}

/// The native of EvalError (20.5.6.1.1, as are the next five).
export EvalErrorNative(env: mut runtime.Env, fp: u64): word.Value {
    return NativeErrorIn(env, fp, realm.IntrinsicId.EvalError, realm.IntrinsicId.EvalErrorProto)
}

/// The native of RangeError.
export RangeErrorNative(env: mut runtime.Env, fp: u64): word.Value {
    return NativeErrorIn(env, fp, realm.IntrinsicId.RangeError, realm.IntrinsicId.RangeErrorProto)
}

/// The native of ReferenceError.
export ReferenceErrorNative(env: mut runtime.Env, fp: u64): word.Value {
    return NativeErrorIn(env, fp, realm.IntrinsicId.ReferenceError, realm.IntrinsicId.ReferenceErrorProto)
}

/// The native of SyntaxError.
export SyntaxErrorNative(env: mut runtime.Env, fp: u64): word.Value {
    return NativeErrorIn(env, fp, realm.IntrinsicId.SyntaxError, realm.IntrinsicId.SyntaxErrorProto)
}

/// The native of TypeError.
export TypeErrorNative(env: mut runtime.Env, fp: u64): word.Value {
    return NativeErrorIn(env, fp, realm.IntrinsicId.TypeError, realm.IntrinsicId.TypeErrorProto)
}

/// The native of URIError.
export UriErrorNative(env: mut runtime.Env, fp: u64): word.Value {
    return NativeErrorIn(env, fp, realm.IntrinsicId.UriError, realm.IntrinsicId.UriErrorProto)
}
