// Why: `for-in` loops enumerate own and inherited enumerable string keys once while
// skipping deleted properties and keeping non-enumerable shadows hidden.
// What: internal handlers ForInPrepareAt and ForInNextAt.
// How: stores the target object, cursor index, and collected keys in an internal Array
// register while checking live property presence and enumerability on each step.

import oct_heap.word
import oct_object.prop
import oct_object.shape

/// The state Array's slots: the object, the next key's position, then the keys.
const StateObject: i32 = 0
const StatePos: i32 = 1
const StateKeys: i32 = 2

// ECMA-262 14.7.5.6 ForIn/OfHeadEvaluation (sec-runtime-semantics-forinofheadevaluation), steps 6 and 7
/// `ForInPrepare st, o` at `fp`: the iteration state of `o` (written to `st` as it is built), or undefined (nothing
/// to visit) for undefined and null, or a sentinel.
ForInPrepareAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    // 6.a. If exprValue is either undefined or null, return Completion { [[Type]]: break }.
    if word.IsUndefinedOrNull(In(&*env, fp, x, 1)) {
        return word.Undefined
    }
    // 6.b. Let obj be ! ToObject(exprValue).
    obj := ToObject(env, In(&*env, fp, x, 1))
    if word.IsSentinel(obj) {
        return obj
    }
    d := Reg(x, 0)
    env.vs.WriteReg(fp, d, obj)
    // 6.c. Let iterator be EnumerateObjectProperties(obj): the state, its object and cursor `obj`.
    st := NewArrayIn(env)
    if word.IsSentinel(st) {
        return st
    }
    held := env.vs.ReadReg(fp, d)
    env.vs.WriteReg(fp, d, st)
    r0 := GenericDefineKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StateObject), held)
    if word.IsSentinel(r0) {
        return r0
    }
    r1 := GenericDefineKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StatePos), GenericGetKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StateObject)))
    if word.IsSentinel(r1) {
        return r1
    }
    // Uses a fresh sub-arena per call because the agent's scratch arena has no mark and release.
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    r := CollectKeys(env, &sc, fp, d)
    if word.IsSentinel(r) {
        return r
    }
    return env.vs.ReadReg(fp, d)
}

// ECMA-262 14.7.5.9 EnumerateObjectProperties (sec-enumerate-object-properties)
/// Appends to the state in register `d` every enumerable String key of its object and of its prototypes, each once,
/// own keys first and each object's in [[OwnPropertyKeys]] order; a key an earlier object has (enumerable or not)
/// shadows later ones. Leaves the position at the first key. Undefined, or a sentinel.
CollectKeys(env: mut Env, a: &Arena, fp: u64, d: u32): word.Value {
    // Keys already seen: indexes by number, names by atom (named keys are atoms, PR1), so no check allocates.
    var seen_indexes := List[u64].New(a)
    var seen_names := List[word.Value].New(a)
    var next: i32 = StateKeys
    var depth := 0
    for {
        cur := GenericGetKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StatePos))
        if !word.IsObject(cur) {
            break
        }
        var indexes := List[u32].New(a)
        var names := List[word.Value].New(a)
        st := OwnPropertyKeysStatus(env, word.RefIndex(cur), mut indexes, mut names)
        if word.IsSentinel(st) {
            return st
        }
        for i in indexes.Items() {
            if depth > 0 && Contains(seen_indexes.Items(), u64(i)) {
                continue
            }
            seen_indexes.Push(u64(i)) else {
                return InternalIn(env)
            }
            on := Enumerable(env, fp, d, prop.PropertyKey.Index(i: i))
            if word.IsSentinel(on) {
                return on
            }
            if on == word.True {
                s := ToString(env, word.Box(Cast[f64](i)))
                if word.IsSentinel(s) {
                    return s
                }
                r := GenericDefineKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(next), s)
                if word.IsSentinel(r) {
                    return r
                }
                next += 1
            }
        }
        for j in 0..names.Len() {
            // A Symbol is never enumerated (14.7.5.9).
            if !word.IsString(names.Items()[j]) || (depth > 0 && Contains(seen_names.Items(), names.Items()[j])) {
                continue
            }
            seen_names.Push(names.Items()[j]) else {
                return InternalIn(env)
            }
            on := Enumerable(env, fp, d, prop.AtomPropertyKey(env.s.Cells(), word.RefIndex(names.Items()[j])))
            if word.IsSentinel(on) {
                return on
            }
            if on == word.True {
                r := GenericDefineKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(next), names.Items()[j])
                if word.IsSentinel(r) {
                    return r
                }
                next += 1
            }
        }
        proto := GetPrototypeOf(env, word.RefIndex(GenericGetKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StatePos))))
        if word.IsSentinel(proto) {
            return proto
        }
        r := GenericSetKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StatePos), proto, true)
        if word.IsSentinel(r) {
            return r
        }
        depth += 1
    }
    return GenericSetKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StatePos), word.BoxInt32(StateKeys), true)
}

/// Whether the object being walked (the state's cursor, in register `d`) has own property `key` and it is enumerable:
/// True or False, or a sentinel.
Enumerable(env: mut Env, fp: u64, d: u32, key: prop.PropertyKey): word.Value {
    cur := GenericGetKeyed(env, env.vs.ReadReg(fp, d), word.BoxInt32(StatePos))
    if !word.IsObject(cur) {
        return InternalIn(env)
    }
    res := GetOwnPropertyStatus(env, word.RefIndex(cur), key)
    if res.outcome == ProxyOwnOutcome.Term {
        return word.Term
    }
    if res.outcome == ProxyOwnOutcome.Exc {
        return word.Exc
    }
    if res.outcome == ProxyOwnOutcome.Absent {
        return word.False
    }
    return word.BoxBool((res.desc.attrs & shape.AttrEnumerable) != 0)
}

/// True when `v` is one of `items` (an index, or a name's word).
Contains(items: []u64, v: u64): bool {
    for it in items {
        if it == v {
            return true
        }
    }
    return false
}

// ECMA-262 14.7.5.10.2.1 %ForInIteratorPrototype%.next (sec-%foriniteratorprototype%.next)
/// `ForInNext d, st, done` at `fp`: writes the next key of state `st` still present on the object (a key deleted
/// before its visit is skipped) to `d` and goes on after the instruction, or goes to `done` when none is left.
ForInNextAt(env: mut Env, fp: u64, x: &Exited): Resume {
    done := Resume(fp: fp, pc: x.ins.pc +% Trunc[u32](x.ins.operands[2].val), raise: word.Undefined)
    if !word.IsObject(In(&*env, fp, x, 1)) {
        return done
    }
    pos := GenericGetKeyed(env, In(&*env, fp, x, 1), word.BoxInt32(StatePos))
    if !word.IsInt32(pos) {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    var i := word.UnboxInt32(pos)
    len := GenericGetNamed(env, In(&*env, fp, x, 1), env.names.length)
    if !word.IsInt32(len) {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    n := word.UnboxInt32(len)
    for i < n {
        k := GenericGetKeyed(env, In(&*env, fp, x, 1), word.BoxInt32(i))
        if word.IsSentinel(k) {
            return Resume(fp: fp, pc: x.ins.pc, raise: k)
        }
        // The key waits in `d` while the object is asked for it.
        env.vs.WriteReg(fp, Reg(x, 0), k)
        i += 1
        has := GenericHasKeyed(env, GenericGetKeyed(env, In(&*env, fp, x, 1), word.BoxInt32(StateObject)), In(&*env, fp, x, 0))
        if word.IsSentinel(has) {
            return Resume(fp: fp, pc: x.ins.pc, raise: has)
        }
        if has == word.True {
            r := GenericSetKeyed(env, In(&*env, fp, x, 1), word.BoxInt32(StatePos), word.BoxInt32(i), true)
            if word.IsSentinel(r) {
                return Resume(fp: fp, pc: x.ins.pc, raise: r)
            }
            return Resume(fp: fp, pc: x.next, raise: word.Undefined)
        }
    }
    return done
}
