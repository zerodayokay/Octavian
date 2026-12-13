// Why: instance definitions must survive moving collections without exposing
// internal cells through JavaScript arrays or ordinary property slots.
// What: the constructor's final capture holds one immutable list of triples.
// How: pair private accessors once per class, then record methods before fields
// so construction can walk the list in specification order.

import oct_base.bits
import oct_front.lumen
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.prop
import oct_object.shape
import oct_object.symbol

const ClassHeaderBytes: int = 13
const ClassNameBytes: int = 7
const ClassFieldBytes: int = 11
const ClassMethodBytes: int = 9
const ClassEntryWords: u32 = 3
const ClassAccessors: u8 = lumen.ClassElemGetter | lumen.ClassElemSetter
const NoClassReg: u16 = 0xFFFF
const SeenMethod: int = -2

// The private environment is already rooted by the caller's frame. Read
// the original symbol again after any allocation while evaluating this class.
ClassNameAt(env: &Env, fp: u64, blob: []u8, i: int): ?word.Value {
    reg := ReadU16LE(blob, ClassHeaderBytes + i * ClassNameBytes + 5) else { return none }
    if reg == NoClassReg {
        return none
    }
    w := env.vs.ReadReg(fp, u32(reg))
    if !word.IsSymbol(w) || !symbol.IsPrivateName(env.s.Cells(), word.RefIndex(w)) {
        return none
    }
    return some(w)
}

// A method's value is its closure or a shared PR2 pair. No user code can
// observe a half-installed accessor or overwrite a previous instance's pair.
ClassMethodValue(env: mut Env, t: &Temps, fp: u64, dest: u32, blob: []u8, at: int, mate: int): word.Value {
    flags := blob[at + 4]
    fn_id := bits.ReadU32LE(blob, at + 5) else {
        return InternalIn(env)
    }
    if (flags & lumen.ClassElemField) != 0 {
        if (flags & lumen.ClassElemStatic) == 0 || mate != at {
            return InternalIn(env)
        }
        return word.Undefined
    }
    home := if (flags & lumen.ClassElemStatic) != 0 { u64(4) } else { u64(3) }
    first := CreateClosureWithHome(env, fp, dest, fn_id, t.Load(&*env.vs, home))
    if word.IsSentinel(first) || (flags & ClassAccessors) == 0 {
        return first
    }
    getter := if (flags & lumen.ClassElemGetter) != 0 { u64(7) } else { u64(8) }
    other := if getter == 7 { u64(8) } else { u64(7) }
    t.Store(mut *env.vs, getter, first)
    t.Store(mut *env.vs, other, word.Undefined)
    if mate != at {
        other_id := bits.ReadU32LE(blob, mate + 5) else {
            return InternalIn(env)
        }
        second := CreateClosureWithHome(env, fp, dest, other_id, t.Load(&*env.vs, home))
        if word.IsSentinel(second) {
            return second
        }
        t.Store(mut *env.vs, other, second)
    }
    var h := HeapOf(mut *env.s)
    return prop.NewAccessorPair(mut h, t.Load(&*env.vs, 7), t.Load(&*env.vs, 8)) else err {
        Fault(env, err)
    }
}

ClassPrivateKind(flags: u8): shape.PrivateKind {
    if (flags & ClassAccessors) != 0 {
        return shape.PrivateKind.Accessor
    }
    if (flags & lumen.ClassElemField) != 0 {
        return shape.PrivateKind.Field
    }
    return shape.PrivateKind.Method
}

StoreClassEntry(env: mut Env, t: &Temps, n: u32, i: u32, flags: u8): bool {
    if i >= n || n -% i < ClassEntryWords {
        return false
    }
    var h := HeapOf(mut *env.s)
    size := closure.CaptureListBytes(n)
    return h.StoreValue(word.RefIndex(t.Load(&*env.vs, 5)), size, closure.CaptureListBytes(i), word.BoxInt32(i32(flags))) &&
        h.StoreValue(word.RefIndex(t.Load(&*env.vs, 5)), size, closure.CaptureListBytes(i +% 1), t.Load(&*env.vs, 6)) &&
        h.StoreValue(word.RefIndex(t.Load(&*env.vs, 5)), size, closure.CaptureListBytes(i +% 2), t.Load(&*env.vs, 7))
}

// ClassDefinitionEvaluation steps 15-17. Static private methods are
// installed on the constructor. Only instance definitions remain in the list.
BuildClassElements(env: mut Env, t: &Temps, fp: u64, dest: u32, sc: &Arena, blob: []u8, names: int, field_count: int): word.Value {
    fbase := ClassHeaderBytes + names * ClassNameBytes
    tail := fbase + field_count * ClassFieldBytes
    if field_count == 0 && tail == blob.Len() {
        return t.Load(&*env.vs, 4)
    }
    var methods := 0
    if tail != blob.Len() {
        count := bits.ReadU32LE(blob, tail) else {
            return InternalIn(env)
        }
        methods = Cast[int](count)
        if tail + 4 + methods * ClassMethodBytes != blob.Len() {
            return InternalIn(env)
        }
    }
    last := sc.Slice[int](names) else {
        return Fault(env, OutOfMemory)
    }
    for i in 0..names {
        last[i] = -1
    }
    var entries := field_count
    for j in 0..methods {
        at := tail + 4 + j * ClassMethodBytes
        id := bits.ReadU32LE(blob, at) else {
            return InternalIn(env)
        }
        p := Cast[int](id)
        if p >= names {
            return InternalIn(env)
        }
        flags := blob[at + 4]
        if last[p] >= 0 {
            // The sole permitted repetition is the other accessor half.
            if (flags & ClassAccessors) == 0 || (flags ^ blob[last[p] + 4]) != ClassAccessors {
                return InternalIn(env)
            }
        } else if (flags & lumen.ClassElemStatic) == 0 {
            entries += 1
        }
        last[p] = at
    }
    if Cast[u64](entries) > 0xFFFF_FFFF / u64(ClassEntryWords) {
        return Fault(env, OutOfMemory)
    }
    n := Trunc[u32](Cast[u64](entries)) *% ClassEntryWords
    if n != 0 {
        var h := HeapOf(mut *env.s)
        list := closure.EmptyCaptureList(mut h, n) else err {
            return Fault(env, err)
        }
        t.Store(mut *env.vs, 5, word.EncodeObjectUnchecked(list))
    }
    var next: u32 = 0
    for j in 0..methods {
        at := tail + 4 + j * ClassMethodBytes
        id := bits.ReadU32LE(blob, at) else {
            return InternalIn(env)
        }
        p := Cast[int](id)
        if last[p] == SeenMethod {
            continue
        }
        flags := blob[at + 4]
        pn := ClassNameAt(&*env, fp, blob, p) else {
            return InternalIn(env)
        }
        t.Store(mut *env.vs, 6, pn)
        value := ClassMethodValue(env, t, fp, dest, blob, at, last[p])
        if word.IsSentinel(value) {
            return value
        }
        t.Store(mut *env.vs, 7, value)
        last[p] = SeenMethod
        if (flags & lumen.ClassElemStatic) != 0 {
            r := AddPrivateOnRooted(env, t, 4, word.RefIndex(t.Load(&*env.vs, 6)), 7, ClassPrivateKind(flags))
            if word.IsSentinel(r) {
                return r
            }
        } else {
            if !StoreClassEntry(env, t, n, next, flags) {
                return InternalIn(env)
            }
            next = next +% ClassEntryWords
        }
    }
    for i in 0..field_count {
        at := fbase + i * ClassFieldBytes
        flags := blob[at]
        key := ClassFieldKey(&*env, fp, blob, names, at) else {
            return InternalIn(env)
        }
        t.Store(mut *env.vs, 6, key)
        init := bits.ReadU32LE(blob, at + 7) else {
            return InternalIn(env)
        }
        t.Store(mut *env.vs, 7, word.Undefined)
        if init != NoAtom {
            f := CreateClosureWithHome(env, fp, dest, init, t.Load(&*env.vs, 3))
            if word.IsSentinel(f) {
                return f
            }
            t.Store(mut *env.vs, 7, f)
        }
        if !StoreClassEntry(env, t, n, next, flags) {
            return InternalIn(env)
        }
        next = next +% ClassEntryWords
    }
    if next != n {
        return InternalIn(env)
    }
    if n != 0 {
        var h := HeapOf(mut *env.s)
        ctor := word.RefIndex(t.Load(&*env.vs, 4))
        k := closure.CaptureCount(&h, ctor)
        if k == 0 || env.ss.GetShape(h.ShapeId(ctor)).instance_type != cell.InstanceClassConstructor ||
            !h.StoreValue(ctor, closure.CaptureOffset(k), closure.CaptureOffset(k -% 1), t.Load(&*env.vs, 5)) {
            return InternalIn(env)
        }
    }
    return t.Load(&*env.vs, 4)
}

ClassFieldKey(env: &Env, fp: u64, blob: []u8, names: int, at: int): ?word.Value {
    flags := blob[at]
    atom := bits.ReadU32LE(blob, at + 1) else { return none }
    if (flags & lumen.ClassElemPrivate) != 0 {
        for i in 0..names {
            id := bits.ReadU32LE(blob, ClassHeaderBytes + i * ClassNameBytes) else { return none }
            if atom == id {
                return ClassNameAt(env, fp, blob, i)
            }
        }
        return none
    }
    if (flags & lumen.ClassElemComputed) != 0 {
        reg := ReadU16LE(blob, at + 5) else { return none }
        if reg == NoClassReg {
            return none
        }
        return some(env.vs.ReadReg(fp, u32(reg)))
    }
    if atom == 0 || atom == NoAtom {
        return none
    }
    return some(word.EncodeStringUnchecked(atom))
}
