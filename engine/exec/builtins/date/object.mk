// Why: Defines `InstanceDate` object layout, construction from `NewTarget`, and `[[DateValue]]` slot accessors.
// What: `NewDate`, `DateRef`, `ThisDate`, `DateValue`, `SetDateValue`, `NotADate`.
// How: Stores `[[DateValue]]` in internal word 0 (`OffDateValue`), uses the realm's interned `%Date.prototype%` root shape for default construction, and roots custom prototypes across `AllocDate` via `RootScope`.

import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.value
import oct_platform.vm
import runtime
import stdrt = std.runtime

/// The offset of [[DateValue]], the cell's internal word 0.
const OffDateValue: u64 = cage.ObjectHeaderBytes

/// The inline slots a fresh Date gets (a target): room for a few expando properties before an overflow store.
const DateInlineSlots: u8 = 4

/// Linear GC root guard backed by `env.root_scope` (with fallback when unit fixtures pass `root_scope: none`).
linear view struct DateHandle {
    root: ?stdrt.Root[word.Value]
    fallback: word.Value
}

PushDateHandle(rs: ?&stdrt.RootScope, v: word.Value): DateHandle from rs {
    if s := rs {
        return DateHandle(root: some(s.Push(v)), fallback: v)
    }
    return DateHandle(root: none, fallback: v)
}

DateHandle.Get(&self): word.Value {
    if r := &self.root {
        return r.Get()
    }
    return self.fallback
}

DateHandle.Pop(self) {
    DateHandle(root: opt, fallback: _) := self
    if r := opt {
        r.Pop()
    }
}

/// The root shape of a Date whose prototype is %Date.prototype%, in the current realm's subspace.
DateRoot(env: mut runtime.Env): vm.Error!u32 {
    key := shape.MakeRootShapeKey(cell.InstanceDate, realm.EncodeIntrinsicProto(realm.IntrinsicId.DateProto), DateInlineSlots, 1, env.realm.Subspace(), 0)
    return try env.ss.GetOrCreateRootShape(none, key)
}

// ECMA-262 10.1.13 OrdinaryCreateFromConstructor (sec-ordinarycreatefromconstructor)
// For %Date.prototype% and « [[DateValue]] »
/// A new Date object with [[DateValue]] `dv`, its prototype from `new_target` (GetPrototypeFromConstructor): the object,
/// or a sentinel when reading `prototype` threw.
export NewDate(env: mut runtime.Env, new_target: word.Value, dv: f64): word.Value {
    // 10.1.14 3. Let proto be ? Get(constructor, "prototype").
    proto := runtime.GenericGetNamed(env, new_target, env.names.prototype)
    if word.IsSentinel(proto) {
        return proto
    }
    // Root `proto` across `AllocDate` so moving nursery GC relocates it safely.
    proto_h := PushDateHandle(env.root_scope, proto)
    defer proto_h.Pop()
    obj := AllocDate(env, dv) else {
        return runtime.InternalIn(env)
    }
    obj_w := word.EncodeObjectUnchecked(obj)
    obj_h := PushDateHandle(env.root_scope, obj_w)
    defer obj_h.Pop()
    // 10.1.14 4. If proto is not an Object, the realm's %Date.prototype% (the root shape's) stays; an object other than
    // it becomes the prototype through the shape's prototype edge.
    // OCT: GetFunctionRealm uses the current realm until functions record their own.
    p := proto_h.Get()
    if word.IsObject(p) && p != env.realm.GetIntrinsic(realm.IntrinsicId.DateProto) {
        set := runtime.SetPrototypeOf(env, word.RefIndex(obj_h.Get()), p)
        if word.IsSentinel(set) {
            return set
        }
    }
    return obj_h.Get()
}

/// Allocates a Date cell of the interned root shape with [[DateValue]] `dv`.
AllocDate(env: mut runtime.Env, dv: f64): vm.Error!u32 {
    sid := try DateRoot(env)
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..])
    if !h.InitValue(o.idx, o.size, OffDateValue, value.FromNumber(dv)) {
        fail vm.RangeError
    }
    return o.idx
}

/// A Date object `this` names: its cell and the cell's size, for reading and writing [[DateValue]].
export struct DateRef {
    idx: u32
    size: u64
}

/// RequireInternalSlot(`this`, [[DateValue]]) (ECMA-262 10.1.15 step 1-2): the Date `this` names, or none when it is
/// no Date object (the caller throws the TypeError).
export ThisDate(env: mut runtime.Env, this: word.Value): ?DateRef {
    if !word.IsObject(this) {
        return none
    }
    idx := word.RefIndex(this)
    var h := runtime.HeapOf(mut *env.s)
    rec := env.ss.GetShape(h.ShapeId(idx))
    if rec.instance_type != cell.InstanceDate {
        return none
    }
    return some(DateRef(idx: idx, size: cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))))
}

/// The [[DateValue]] of Date `d`.
export DateValue(env: mut runtime.Env, d: DateRef): f64 {
    var h := runtime.HeapOf(mut *env.s)
    return value.NumberValue(h.LoadValue(d.idx, d.size, OffDateValue))
}

/// Sets the [[DateValue]] of Date `d` to `dv`; false when the cell refuses the store (a corrupt cell).
export SetDateValue(env: mut runtime.Env, d: DateRef, dv: f64): bool {
    var h := runtime.HeapOf(mut *env.s)
    return h.StoreValue(d.idx, d.size, OffDateValue, value.FromNumber(dv))
}

/// The TypeError of a Date method called on something that is not a Date object.
export NotADate(env: mut runtime.Env): word.Value {
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "this is not a Date object")
}
