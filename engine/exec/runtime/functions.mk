// Why: runtime builtins and Function.prototype.bind need lightweight constructors for
// built-in and bound exotic function objects.
// What: NewBuiltinFunction, NewBuiltinFunctionOn and NewBoundFromFrame.
// How: interns per-realm builtin shapes with configurable name/length properties and builds
// bound functions from VM-stack slots that stay traced through proxy traps.

import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_platform.vm

/// The attributes of a function's `length` and `name`: configurable only (ECMA-262 10.2.9 SetFunctionName step 6,
/// 10.2.10 SetFunctionLength step 2).
const FnPropAttrs: u8 = shape.AttrConfigurable

// ECMA-262 10.3.4 CreateBuiltinFunction (sec-createbuiltinfunction)
/// A built-in function object of the current realm naming function entry `fn_index` (a native-kind entry from
/// `NativeTable.Index`), with own `length` `length` and `name` the String of atom `name`, its [[Prototype]]
/// %Function.prototype%, a constructor when `constructor` (the function instance type) and otherwise a method (no
/// [[Construct]]). Its shape is interned per realm subspace (S9), so making one allocates its cell and nothing else.
export NewBuiltinFunction(env: mut Env, fn_index: u32, name: u32, length: u32, constructor: bool): vm.Error!word.Value {
    var h := HeapOf(mut *env.s)
    fw := try NewBuiltinFunctionOn(mut h, env.ss, env.realm.Subspace(), &env.names, fn_index, name, length, constructor)
    fw_r := elements.PushWordRoot(env.root_scope, fw)
    defer fw_r.Pop()
    if word.IsObject(fw_r.Get()) {
        f := word.RefIndex(fw_r.Get())
        sid := h.ShapeId(f)
        rec := env.ss.GetShape(sid)
        size := closure.FunctionCellSize(0, u32(rec.inline_cap))
        if !closure.InitFunctionRealm(mut h, f, size, 0, env.realm.Id()) {
            fail vm.RangeError
        }
    }
    return fw_r.Get()
}

/// NewBuiltinFunction over the heap view `h`, the shape space `ss` and the realm subspace `subspace` alone, for the
/// installer, which makes a realm's builtins before that realm is an environment's.
export NewBuiltinFunctionOn(
    h: mut elements.ObjectHeap,
    ss: &shape.ShapeSpace,
    subspace: u16,
    names: &Names,
    fn_index: u32,
    name: u32,
    length: u32,
    constructor: bool,
): vm.Error!word.Value {
    // 1. If realm is not present, set realm to the current Realm Record. 2. If prototype is not present, set
    // prototype to realm.[[Intrinsics]].[[%Function.prototype%]].
    t := if constructor { cell.InstanceFunction } else { cell.InstanceMethodFunction }
    proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto)
    // 3-7. Let func be a new built-in function object that, when called, performs the action described by
    // behaviour (its function entry), with [[Realm]], [[Prototype]] and [[InitialName]].
    root := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, proto, 2, Trunc[u8](closure.FunctionInternalWords(0)), subspace, 0))
    // 8. Perform SetFunctionLength(func, length). 9-11. Perform SetFunctionName(func, name, prefix).
    with_length := try ss.AddDataProperty(root, names.length, FnPropAttrs)
    sid := try ss.AddDataProperty(with_length, names.name, FnPropAttrs)
    rec := ss.GetShape(sid)
    f := try closure.NewFunction(h, sid, &rec, fn_index, word.Undefined, &closure.NoSlots)
    words := u32(rec.internal_words)
    size := closure.FunctionCellSize(0, u32(rec.inline_cap))
    if !h.InitValue(f, size, cell.InlineSlotOffset(words, 0), word.BoxInt32(Cast[i32](length))) {
        fail vm.RangeError
    }
    if !h.InitValue(f, size, cell.InlineSlotOffset(words, 1), AtomWord(name)) {
        fail vm.RangeError
    }
    // 12. Return func.
    return word.EncodeObject(f) else {
        fail vm.RangeError
    }
}

// ECMA-262 10.4.1.3 BoundFunctionCreate (sec-boundfunctioncreate)
/// Bind directly from the calling native frame. Its first argument is bound this,
/// followed by count arguments. Keep frame offsets, never raw values, while
/// [[GetPrototypeOf]] can invoke a Proxy trap that collects the nursery.
export NewBoundFromFrame(env: mut Env, fp: u64, count: u32): word.Value {
    target := ThisArg(&*env, fp)
    if !word.IsObject(target) || u64(count) +% 1 > u64(ArgCount(&*env, fp)) {
        return ThrowIn(env, ErrorKind.TypeError, "Invalid bind frame")
    }
    roots := [target, Arg(&*env, fp, 0), word.Undefined]
    t := ReserveTopWith(env, &roots) else {
        return word.Exc
    }
    defer Release(env, t)
    return BindRooted(env, &t, fp, stack.CellArgsBase +% 1, count)
}

BindRooted(env: mut Env, t: &Temps, fp: u64, first: u64, count: u32): word.Value {
    // 1. Let proto be ? targetFunction.[[GetPrototypeOf]]().
    proto := GetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 0)))
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, 2, proto)
    return BoundIn(env, t, fp, first, count) else err {
        Fault(env, err)
    }
}

// BoundFunctionCreate's steps 2 to 10 with the target, [[BoundThis]] and the target's prototype (an object or null) in
// temporaries 0 to 2 of `t`.
// Allocate the shell before the argument store. The shell is rooted while the
// store is allocated. Fill the latter once, directly from relocated VM cells.
BoundIn(env: mut Env, t: &Temps, fp: u64, first: u64, count: u32): vm.Error!word.Value {
    // 2-6. internalSlotsList and MakeBasicObject; [[Construct]] when IsConstructor(targetFunction) (step 5): the
    // root's target bit (shape.RootFlags).
    var key := shape.MakeRootShapeKey(cell.InstanceBoundFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, 3, env.realm.Subspace(), 0)
    if IsConstructor(env, t.Load(&*env.vs, 0)) {
        key = key.WithConstructorTarget()
    }
    root := try env.ss.GetOrCreateRootShape(none, key)
    rec := env.ss.GetShape(root)
    var h := HeapOf(mut *env.s)
    // 7-10. [[BoundTargetFunction]], [[BoundThis]], [[BoundArguments]] (oct_object.exotic's object side).
    b := try exotic.BoundFunctionCreate(mut h, root, &rec, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), &NoArgs)
    b_w := word.EncodeObject(b) else {
        fail vm.RangeError
    }
    b_r := elements.PushWordRoot(env.root_scope, b_w)
    defer b_r.Pop()
    if count != 0 {
        store := try elements.NewLatticeStore(mut h, elements.KindPackedAny, count, count, 0)
        for i in 0..count {
            arg := env.vs.ReadFrameCell(fp, first +% u64(i))
            if word.IsSentinel(arg) || word.IsInternalSpecial(arg) || !elements.WriteSlot(mut h, &store, i, arg, true) {
                fail vm.RangeError
            }
        }
        try exotic.InstallBoundArguments(mut h, word.RefIndex(b_r.Get()), &store)
    }
    // 6. Set obj.[[Prototype]] to proto, when it is not the root's %Function.prototype%: a prototype edge, made in the
    // shape space, with no cell allocated while `b` is held.
    proto := t.Load(&*env.vs, 2)
    if proto != env.realm.GetIntrinsic(realm.IntrinsicId.FunctionProto) {
        if proto == word.Null || word.IsObject(proto) {
            _ = try SetProto(env, word.RefIndex(b_r.Get()), proto)
        }
    }
    return b_r.Get()
}
