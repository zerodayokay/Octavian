// Why: adding properties or storing dense elements may require growing heap storage
// without holding unrooted raw object pointers across the allocation.
// What: internal helpers AddOwn, AddGrown, GrowElement, GrownElement, and ElementInPlace.
// How: attempts the write in place first; when growth is needed, roots operands in Temps,
// allocates and installs the larger store, and retries the write on the reloaded object.

import oct_heap.word
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_platform.vm

/// Adds own property `k` with `value` and `attrs` to object `obj` (prop.AddProperty, which the caller checked may
/// add): True, or a sentinel when the temporaries cannot be reserved.
AddOwn(env: mut Env, obj: u32, k: prop.PropKey, value: word.Value, attrs: u8): vm.Error!word.Value {
    o := word.EncodeObject(obj) else {
        fail vm.RangeError
    }
    // The operands the slow path roots, taken before the attempt: an attempt that asks for room has allocated nothing,
    // so they are still the objects' words then.
    operands := [o, value]
    keys := prop.CellKeys(secret: env.s.secret)
    cap := try prop.AddProperty[prop.CellKeys](mut HeapOf(mut *env.s), env.ss, env.agent, &keys, obj, k, value, attrs)
    if cap == 0 {
        return word.True
    }
    t := ReserveTopWith(env, operands[..]) else {
        return word.Exc
    }
    defer Release(env, t)
    return AddGrown(env, &t, k, attrs, cap)
}

// AddOwn's slow path: the object and the value in temporaries 0 and 1 of `t` while an overflow store of `cap` slots is
// made, then the store installed and the add tried again over them read back.
AddGrown(env: mut Env, t: &Temps, k: prop.PropKey, attrs: u8, cap: u32): word.Value {
    var h := HeapOf(mut *env.s)
    ov := prop.AllocOverflow(mut h, cap) else err {
        return Fault(env, err)
    }
    prop.InstallOverflow(mut h, word.RefIndex(t.Load(&*env.vs, 0)), ov, cap) else err {
        return Fault(env, err)
    }
    keys := KeysOf(&h)
    again := prop.AddProperty[prop.CellKeys](mut h, env.ss, env.agent, &keys, word.RefIndex(t.Load(&*env.vs, 0)), k, t.Load(&*env.vs, 1), attrs) else err {
        return Fault(env, err)
    }
    // INVARIANT: the store installed above holds the slot the attempt asked for, so the add needs nothing.
    if again != 0 {
        return InternalIn(env)
    }
    return word.True
}

/// Stores the value as element `i` of the object (`operands`: the object's word, then the value, taken before the
/// attempt, which allocated nothing when it asked for room) whose store must move to the lattice store `g` first
/// (elements.SetElementInPlace's answer; an array's when `is_array`, its length following): both wait in temporaries
/// while the store is made, then it is installed and the store tried again over them read back. True, or a sentinel.
GrowElement(env: mut Env, operands: []word.Value, is_array: bool, i: u32, g: &elements.Growth): word.Value {
    t := ReserveTopWith(env, operands) else {
        return word.Exc
    }
    defer Release(env, t)
    return GrownElement(env, &t, is_array, i, g)
}

// GrowElement's steps with the object and the value in temporaries 0 and 1 of `t`.
GrownElement(env: mut Env, t: &Temps, is_array: bool, i: u32, g: &elements.Growth): word.Value {
    var h := HeapOf(mut *env.s)
    dst := elements.AllocGrowth(mut h, g) else err {
        return Fault(env, err)
    }
    elements.InstallGrowth(mut h, word.RefIndex(t.Load(&*env.vs, 0)), &dst, g.keep) else err {
        return Fault(env, err)
    }
    left := ElementInPlace(mut h, is_array, word.RefIndex(t.Load(&*env.vs, 0)), i, t.Load(&*env.vs, 1)) else err {
        return Fault(env, err)
    }
    // INVARIANT: the installed store has the kind and the room the attempt asked for, so it stores in place.
    if left.IsSome() {
        return InternalIn(env)
    }
    return word.True
}

// The attempt of an element store: an array's (its length following) when `is_array`, else any object's.
ElementInPlace(h: mut elements.ObjectHeap, is_array: bool, obj: u32, i: u32, v: word.Value): vm.Error!?elements.Growth {
    if is_array {
        return try exotic.ArraySetIndexInPlace(h, obj, i, v)
    }
    return try elements.SetElementInPlace(h, obj, i, v)
}
