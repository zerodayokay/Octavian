// Why: Maintain reusable parser state, shape caches, and scratch buffers across nested JSON.parse calls.
// What: Parse state structs, shape-transition lookup caches, and bounded recursion/stack helpers for JSON.parse.
// How: Keeps transient key and value staging buffers off the GC heap while tracking exact GC roots across collections.

import builtins.array
import oct_heap.word
import oct_object.realm
import runtime

// Reviver-mode JSON parsing (ECMA-262 25.5.2.2 CreateJSONParseRecord): builds `[value, more]` parse records alongside
// the parsed JS graph so `InternalizeJSONProperty` (`revive.mk`) has exact `context.source` text snapshots for every
// primitive and child entry/element. Split from `parse.mk` so both files stay well under 1,000 LOC.

/// Temporaries of a reviver record `[value, more]` and of one reviver nesting level.
const RecValue: u64 = 0
const RecMore: u64 = 1
const RecSelf: u64 = 2
const RecCells: u64 = 3
const LevelMember: u64 = 3
const LevelKey: u64 = 4
const LevelCells: u64 = 5

/// Parses one JSON value together with its parse record `[value, more]` (used only when `JSON.parse` has a reviver).
Parser.ValueRecord(mut self, env: mut runtime.Env): Parsed {
    self.count += 1
    if (self.count & 4095) == 4095 && runtime.TermPending(&*env) {
        return Stop(word.Term)
    }
    c := self.SkipWs() else {
        return Stop(self.Bad(env))
    }
    if c == 0x7B {
        return self.ObjectRecord(env)
    }
    if c == 0x5B {
        return self.ArrayRecord(env)
    }
    t := runtime.Reserve(env, self.fp, 0, RecCells) else {
        return Stop(word.Exc)
    }
    defer runtime.Release(env, t)
    start := self.pos
    v := self.ValueFast(env, 0)
    if v >= word.Exc {
        return Stop(v)
    }
    t.Store(mut *env.vs, RecValue, v)
    return self.PrimitiveRecord(env, &t, start, self.pos)
}

/// Builds `[value, sourceText]` directly from `self.buf[start..end]` via `NewFlatTrusted*`.
Parser.PrimitiveRecord(mut self, env: mut runtime.Env, t: &runtime.Temps, start: int, end: int): Parsed {
    slice := self.buf[start..end]
    src := if self.input_ascii {
        s := env.s.NewFlatTrustedAscii(slice) else err {
            return Stop(array.StringFault(env, err))
        }
        word.EncodeStringUnchecked(s)
    } else {
        s := env.s.NewFlatTrustedWtf8(slice) else err {
            return Stop(array.StringFault(env, err))
        }
        word.EncodeStringUnchecked(s)
    }
    t.Store(mut *env.vs, RecMore, src)
    return Record(env, t)
}

/// Builds parse record array `[RecValue, RecMore]` into `RecSelf`.
Record(env: mut runtime.Env, t: &runtime.Temps): Parsed {
    rec := array.NewArray(env, 0)
    if word.IsSentinel(rec) {
        return Stop(rec)
    }
    t.Store(mut *env.vs, RecSelf, rec)
    r0 := array.StoreElement(env, word.RefIndex(t.Load(&*env.vs, RecSelf)), 0, t.Load(&*env.vs, RecValue))
    if word.IsSentinel(r0) {
        return Stop(r0)
    }
    r1 := array.StoreElement(env, word.RefIndex(t.Load(&*env.vs, RecSelf)), 1, t.Load(&*env.vs, RecMore))
    if word.IsSentinel(r1) {
        return Stop(r1)
    }
    return Parsed(v: t.Load(&*env.vs, RecValue), rec: t.Load(&*env.vs, RecSelf))
}

/// New null-prototype object for a parse record's entries map.
NullProtoObject(env: mut runtime.Env): word.Value {
    o := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(o) {
        return o
    }
    o_r := PushJsonRoot(env.root_scope, o)
    defer o_r.Pop()
    r := runtime.SetPrototypeOf(env, word.RefIndex(o_r.Get()), word.Null)
    return if word.IsSentinel(r) { r } else { o_r.Get() }
}

/// Parses an object with its reviver parse record.
Parser.ObjectRecord(mut self, env: mut runtime.Env): Parsed {
    room := StackRoom(env)
    if word.IsSentinel(room) {
        return Stop(room)
    }
    self.pos += 1
    t := runtime.Reserve(env, self.fp, 0, LevelCells) else {
        return Stop(word.Exc)
    }
    defer runtime.Release(env, t)
    return self.ObjectRecordIn(env, &t)
}

Parser.ObjectRecordIn(mut self, env: mut runtime.Env, t: &runtime.Temps): Parsed {
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return Stop(obj)
    }
    t.Store(mut *env.vs, RecValue, obj)
    entries := NullProtoObject(env)
    if word.IsSentinel(entries) {
        return Stop(entries)
    }
    t.Store(mut *env.vs, RecMore, entries)
    c := self.SkipWs() else {
        return Stop(self.Bad(env))
    }
    if c == 0x7D {
        self.pos += 1
        return Record(env, t)
    }
    for {
        qc := self.Expect(env, 0x22)
        if word.IsSentinel(qc) {
            return Stop(qc)
        }
        kinfo := self.ParseStringKey(env) else {
            return Stop(word.Exc)
        }
        t.Store(mut *env.vs, LevelKey, word.EncodeStringUnchecked(kinfo.atom))
        col := self.Expect(env, 0x3A)
        if word.IsSentinel(col) {
            return Stop(col)
        }
        v := self.ValueRecord(env)
        if word.IsSentinel(v.v) {
            return v
        }
        t.Store(mut *env.vs, LevelMember, v.rec)
        atom := word.RefIndex(t.Load(&*env.vs, LevelKey))
        d := runtime.GenericDefineNamed(env, t.Load(&*env.vs, RecValue), atom, v.v)
        if word.IsSentinel(d) {
            return Stop(d)
        }
        de := runtime.GenericDefineNamed(env, t.Load(&*env.vs, RecMore), word.RefIndex(t.Load(&*env.vs, LevelKey)), t.Load(&*env.vs, LevelMember))
        if word.IsSentinel(de) {
            return Stop(de)
        }
        next := self.SkipWs() else {
            return Stop(self.Bad(env))
        }
        self.pos += 1
        if next == 0x7D {
            return Record(env, t)
        }
        if next != 0x2C {
            self.pos -= 1
            return Stop(self.Bad(env))
        }
    }
}

/// Parses an array with its reviver parse record.
Parser.ArrayRecord(mut self, env: mut runtime.Env): Parsed {
    room := StackRoom(env)
    if word.IsSentinel(room) {
        return Stop(room)
    }
    self.pos += 1
    t := runtime.Reserve(env, self.fp, 0, LevelCells) else {
        return Stop(word.Exc)
    }
    defer runtime.Release(env, t)
    return self.ArrayRecordIn(env, &t)
}

Parser.ArrayRecordIn(mut self, env: mut runtime.Env, t: &runtime.Temps): Parsed {
    arr := array.NewArray(env, 0)
    if word.IsSentinel(arr) {
        return Stop(arr)
    }
    t.Store(mut *env.vs, RecValue, arr)
    elems := array.NewArray(env, 0)
    if word.IsSentinel(elems) {
        return Stop(elems)
    }
    t.Store(mut *env.vs, RecMore, elems)
    c := self.SkipWs() else {
        return Stop(self.Bad(env))
    }
    if c == 0x5D {
        self.pos += 1
        return Record(env, t)
    }
    var n: u32 = 0
    for {
        v := self.ValueRecord(env)
        if word.IsSentinel(v.v) {
            return v
        }
        t.Store(mut *env.vs, LevelMember, v.rec)
        r := array.StoreElement(env, word.RefIndex(t.Load(&*env.vs, RecValue)), n, v.v)
        if word.IsSentinel(r) {
            return Stop(r)
        }
        e := array.StoreElement(env, word.RefIndex(t.Load(&*env.vs, RecMore)), n, t.Load(&*env.vs, LevelMember))
        if word.IsSentinel(e) {
            return Stop(e)
        }
        n = n +% 1
        next := self.SkipWs() else {
            return Stop(self.Bad(env))
        }
        self.pos += 1
        if next == 0x5D {
            return Record(env, t)
        }
        if next != 0x2C {
            self.pos -= 1
            return Stop(self.Bad(env))
        }
    }
}
