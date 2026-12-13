// Why: Expose the `Object` constructor, non-scratch static methods, and `%Object.prototype%` methods as `runtime.NativeFn` entrypoints.
// What: `ObjectNative`, `DefinePropertyNative`, `FreezeNative`, `SealNative`, `FromEntriesNative`, `GetOwnPropertyDescriptorNative`, `GetPrototypeOfNative`, `GroupByNative`, `HasOwnNative`, `IsNative`, `IsExtensibleNative`, `PreventExtensionsNative`, `SetPrototypeOfNative`, `HasOwnPropertyNative`, `IsPrototypeOfNative`, `PropertyIsEnumerableNative`, `ToLocaleStringNative`, `ObjectToStringNative`, `ValueOfNative`, `ProtoGetterNative`, `ProtoSetterNative`, `DefineGetterNative`, `DefineSetterNative`, `LookupGetterNative`, and `LookupSetterNative`.
// How: Unpacks frame arguments and delegates to `statics.mk`, `enumerate.mk`, or `proto.mk`, reserving `runtime.Temps` via `runtime.WithTemps` whenever values must survive GC or script calls.

import ic
import oct_heap.cage
import oct_heap.stack
import oct_heap.word
import oct_object.shape
import oct_object.string
import runtime

/// The native of Object (20.1.1.1).
export ObjectNative(env: mut runtime.Env, fp: u64): word.Value {
    return ObjectConstructor(env, runtime.NewTargetArg(&*env, fp), runtime.CalleeArg(&*env, fp), runtime.Arg(&*env, fp, 0))
}

/// The native of Object.defineProperty.
export DefinePropertyNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, DpCells, DefineProperty)
}

/// The native of Object.freeze.
export FreezeNative(env: mut runtime.Env, fp: u64): word.Value {
    return FreezeObject(env, fp, Level.Frozen)
}

/// The native of Object.seal.
export SealNative(env: mut runtime.Env, fp: u64): word.Value {
    return FreezeObject(env, fp, Level.Sealed)
}

/// The native of Object.fromEntries.
export FromEntriesNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, FeCells, FromEntries)
}

/// The native of Object.getOwnPropertyDescriptor.
export GetOwnPropertyDescriptorNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, GdCells, GetOwnPropertyDescriptor)
}

/// The native of Object.getPrototypeOf.
export GetPrototypeOfNative(env: mut runtime.Env, fp: u64): word.Value {
    return GetPrototypeOf(env, runtime.Arg(&*env, fp, 0))
}

/// The native of Object.groupBy.
export GroupByNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, GbCells, GroupBy)
}

// With an ordinary receiver and an interned non-index key both
// conversions are identities. Only descriptor presence matters. An own
// accessor counts without running its getter.
PlainHasOwn(env: mut runtime.Env, fp: u64, obj: word.Value, key: word.Value): ?word.Value {
    if !word.IsObject(obj) || !word.IsString(key) { return none }
    cells := env.s.Cells()
    atom := word.RefIndex(key)
    if atom == 0 { return none }
    name := cells.bt.ReadCell(cells.c, atom, string.FixedCellBytes) else { return none }
    if (name.U8(cage.OffAux8) & (string.FlagAtom | string.FlagArrayIndex)) != string.FlagAtom {
        return none
    }
    sid := cells.bt.CellLoadShapeId(cells.c, word.RefIndex(obj), cage.ObjectHeaderBytes)
    // Native functions have no bytecode sites. Their own function index at
    // PC zero keeps this result independent of callers, including .call()
    // and bound wrappers. Never create the property table just for a test.
    fn_index := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    rid := env.realm.Id()
    var slot: int = -1
    if env.jobs.ray_ic.props.Len() != 0 && env.natives.OrdinalOf(fn_index).IsSome() {
        slot = env.jobs.ray_ic.ReservePropSlot(fn_index, 0, rid, atom)
        if slot >= 0 {
            site := &env.jobs.ray_ic.props.Items()[slot]
            if site.fn_index == fn_index && site.pc == 0 && site.key_atom == atom && site.realm_id == rid {
                for i in 0..Cast[int](site.count) {
                    arm := &site.entries[i]
                    if arm.shape_id == sid {
                        if arm.kind == ic.PropKindOwnPresent { return some(word.True) }
                        if arm.kind == ic.PropKindOwnMissing { return some(word.False) }
                    }
                }
                if site.megamorphic { slot = -1 }
            }
        }
    }
    rec := env.ss.GetShape(sid)
    if rec.instance_type != shape.InstanceOrdinary ||
        (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagUnstable)) != 0 {
        return none
    }
    found := env.ss.LookupOwn(sid, &rec, atom, name.U32(string.OffHash)).found.IsSome()
    if slot >= 0 {
        var arm := ic.EmptyPropIcEntry
        arm.kind = if found { ic.PropKindOwnPresent } else { ic.PropKindOwnMissing }
        arm.shape_id = sid
        env.jobs.ray_ic.AttachPropEntry(slot, fn_index, 0, atom, rid, arm)
    }
    return some(word.BoxBool(found))
}

/// The native of Object.hasOwn.
export HasOwnNative(env: mut runtime.Env, fp: u64): word.Value {
    obj := runtime.Arg(&*env, fp, 0)
    key := runtime.Arg(&*env, fp, 1)
    if hit := PlainHasOwn(env, fp, obj, key) { return hit }
    return runtime.WithTemps(env, fp, 2, 1, HasOwn)
}

/// The native of Object.is.
export IsNative(env: mut runtime.Env, fp: u64): word.Value {
    return Is(env, runtime.Arg(&*env, fp, 0), runtime.Arg(&*env, fp, 1))
}

/// The native of Object.isExtensible.
export IsExtensibleNative(env: mut runtime.Env, fp: u64): word.Value {
    return IsExtensible(env, runtime.Arg(&*env, fp, 0))
}

/// The native of Object.preventExtensions.
export PreventExtensionsNative(env: mut runtime.Env, fp: u64): word.Value {
    return PreventExtensions(env, fp)
}

/// The native of Object.setPrototypeOf.
export SetPrototypeOfNative(env: mut runtime.Env, fp: u64): word.Value {
    return SetPrototypeOf(env, fp)
}

/// The native of Object.prototype.hasOwnProperty.
export HasOwnPropertyNative(env: mut runtime.Env, fp: u64): word.Value {
    obj := runtime.ThisArg(&*env, fp)
    key := runtime.Arg(&*env, fp, 0)
    if hit := PlainHasOwn(env, fp, obj, key) { return hit }
    return runtime.WithTemps(env, fp, 1, 1, HasOwnPropertyMethod)
}

/// The native of Object.prototype.isPrototypeOf.
export IsPrototypeOfNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 1, IsPrototypeOf)
}

/// The native of Object.prototype.propertyIsEnumerable.
export PropertyIsEnumerableNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 1, PropertyIsEnumerable)
}

/// The native of Object.prototype.toLocaleString.
export ToLocaleStringNative(env: mut runtime.Env, fp: u64): word.Value {
    return ToLocaleString(env, fp)
}

/// The native of Object.prototype.toString.
export ObjectToStringNative(env: mut runtime.Env, fp: u64): word.Value {
    return ObjectToString(env, runtime.ThisArg(&*env, fp))
}

/// The native of Object.prototype.valueOf.
export ValueOfNative(env: mut runtime.Env, fp: u64): word.Value {
    return ValueOf(env, runtime.ThisArg(&*env, fp))
}

/// The native of the getter of Object.prototype.__proto__.
export ProtoGetterNative(env: mut runtime.Env, fp: u64): word.Value {
    return ProtoGetter(env, runtime.ThisArg(&*env, fp))
}

/// The native of the setter of Object.prototype.__proto__.
export ProtoSetterNative(env: mut runtime.Env, fp: u64): word.Value {
    return ProtoSetter(env, fp)
}

/// The native of Object.prototype.__defineGetter__.
export DefineGetterNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 1, DefineGetterIn)
}

DefineGetterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return DefineAccessor(env, fp, t, true)
}

/// The native of Object.prototype.__defineSetter__.
export DefineSetterNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 1, DefineSetterIn)
}

DefineSetterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return DefineAccessor(env, fp, t, false)
}

/// The native of Object.prototype.__lookupGetter__.
export LookupGetterNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, LaCells, LookupGetterIn)
}

LookupGetterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return LookupAccessor(env, fp, t, true)
}

/// The native of Object.prototype.__lookupSetter__.
export LookupSetterNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, LaCells, LookupSetterIn)
}

LookupSetterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return LookupAccessor(env, fp, t, false)
}
