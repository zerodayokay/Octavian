// Why: Provide shared array-index boxing, rope concatenation, empty-slice constants, and key-interning helpers across builtin families.
// What: `IndexWord`, `Join`, `NoValues`, `NamedKey`, and `IterableArrayLength`.
// How: Boxes array indexes as `Int32` below 2^31 or `f64` above, joins strings as ropes, and interns named `PropertyKey` atoms.

import oct_base.bits
import oct_heap.word
import oct_object.cell
import oct_object.prop
import oct_object.value
import runtime

/// The value word of array index or count `i` (a key GenericGetKeyed and GenericDefineKeyed take): an Int32 below
/// 2^31, a double above, so no index reaches a checked cast.
export IndexWord(i: u32): word.Value {
    return if i <= 0x7FFF_FFFF { word.BoxInt32(Cast[i32](i)) } else { word.Box(Cast[f64](i)) }
}

/// String `a` then String `b` (a rope), or a sentinel; a sentinel on either side passes through.
export Join(env: mut runtime.Env, a: word.Value, b: word.Value): word.Value {
    if word.IsSentinel(a) || word.IsSentinel(b) {
        return if word.IsSentinel(a) { a } else { b }
    }
    s := env.s.Concat(word.RefIndex(a), word.RefIndex(b)) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeStringUnchecked(s)
}

/// The empty argument list.
export const NoValues: [0]word.Value = []

/// The property key of the atom of `name`, interned (a slow path's key: one table probe after the first call), or
/// none with an internal error pending.
export NamedKey(env: mut runtime.Env, name: str): ?prop.PropertyKey {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(prop.AtomPropertyKey(env.s.Cells(), atom))
}

/// The length of `v` read as GetIterator(v, sync) would walk it, or none with a TypeError pending.
// OCT: reads an Array by index up to its length until general iterator-protocol fast-pathing is wired here;
// is what its unmodified %Array.prototype.values% yields; any other value is "not iterable".
export IterableArrayLength(env: mut runtime.Env, v: word.Value): ?u32 {
    r_v := ValueRoot.Push(env.root_scope, v)
    defer r_v.Pop()
    if !word.IsObject(r_v.Load()) || InstanceTypeOf(env, word.RefIndex(r_v.Load())) != cell.InstanceArray {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "value is not iterable")
        return none
    }
    len := runtime.GenericGetNamed(env, r_v.Load(), env.names.length)
    if word.IsSentinel(len) {
        return none
    }
    // An array's length is a Number below 2^32.
    return some(if word.IsInt32(len) { Cast[u32](word.UnboxInt32(len)) } else { bits.ToUint32(value.NumberValue(len)) })
}
