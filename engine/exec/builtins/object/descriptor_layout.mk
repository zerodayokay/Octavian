// A descriptor bag often contains many objects with one shape. Resolve
// their data slots once per uninterrupted run of ordinary own reads.
// The caller clears the layout before invoking a getter or a proxy trap.
// Nothing here allocates or keeps a pointer into the JS heap.

import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.shape
import oct_object.symbol
import oct_object.value
import runtime
import std.simd

// Byte offset zero is the header, never a value slot.
struct DataLayout {
    sid: u32
    bytes: u64
    item: u64
    writable: u64
    enumerable: u64
    configurable: u64
}

const PlainBadFlags: u16 = shape.ShapeFlagExoticGet | shape.ShapeFlagIntegerIndexed | shape.ShapeFlagHasWatched

PlainBag(env: &runtime.Env, obj: u32): bool {
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    return rec.instance_type == cell.InstanceOrdinary && (rec.flags & PlainBadFlags) == 0
}

// Inspect a fast shape, refusing inherited fields, accessors and flags
// that would require observing the object through its internal methods.
DataLayout.Scan(mut self, env: &runtime.Env, rec: &trusted.ShapeRecord, inherited: bool): bool {
    if rec.instance_type != cell.InstanceOrdinary || (rec.flags & (PlainBadFlags | shape.ShapeFlagDictionary)) != 0 {
        return false
    }
    cl := env.s.Cells()
    for i in 0..u32(rec.prop_count) {
        d := rec.descriptors.At(i)
        key := shape.DescriptorKey(d)
        if symbol.IsSymbol(cl, key) { continue }
        name := cl.AsciiBytes(key) else { return false }
        if simd.Equal(name, "get".AsBytes()) || simd.Equal(name, "set".AsBytes()) { return false }
        slot := shape.ResolveSlot(rec, shape.DescriptorSlot(d))
        ordinary := !inherited && slot.is_inline && (shape.DescriptorAttrs(d) & (shape.AttrPrivate | shape.AttrAccessor)) == 0
        if simd.Equal(name, "value".AsBytes()) {
            if !ordinary { return false }
            self.item = slot.inline_byte_offset
        } else if simd.Equal(name, "writable".AsBytes()) {
            if !ordinary { return false }
            self.writable = slot.inline_byte_offset
        } else if simd.Equal(name, "enumerable".AsBytes()) {
            if !ordinary { return false }
            self.enumerable = slot.inline_byte_offset
        } else if simd.Equal(name, "configurable".AsBytes()) {
            if !ordinary { return false }
            self.configurable = slot.inline_byte_offset
        }
    }
    return true
}

DataLayout.ForShape(env: &runtime.Env, sid: u32): ?DataLayout {
    rec := env.ss.GetShape(sid)
    bytes := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    var layout := DataLayout(sid: sid, bytes: bytes, item: 0, writable: 0, enumerable: 0, configurable: 0)
    if !layout.Scan(env, &rec, false) { return none }
    if rec.prototype != realm.ProtoNull {
        proto := runtime.ResolveProtoParts(&*env.realm, &*env.jobs, &rec) else { return none }
        if !word.IsObject(proto) { return none }
        pid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(proto), cage.ObjectHeaderBytes)
        parent := env.ss.GetShape(pid)
        if parent.prototype != realm.ProtoNull || !layout.Scan(env, &parent, true) { return none }
    }
    return some(layout)
}

DataFlag(r: &trusted.CellReader, off: u64, bit: u8, attr: u8, d: mut runtime.PropertyDescriptor): bool {
    if off == 0 { return true }
    d.present = d.present | bit
    match value.ToBoolean(r.Value(off)) {
        .True { d.attrs = d.attrs | attr }
        .False {}
        .ReadCell { return false }
    }
    return true
}

struct DescriptorRun {
    prior: ?DataLayout
}

DescriptorRun.Read(mut self, env: &runtime.Env, obj: word.Value): ?runtime.PropertyDescriptor {
    if !word.IsObject(obj) { return none }
    header := env.s.bt.ReadCell(env.s.c, word.RefIndex(obj), cage.ObjectHeaderBytes) else { return none }
    sid := header.U32(cage.OffShapeId)
    if old := self.prior {
        if old.sid != sid { self.prior = none }
    }
    if self.prior.IsNone() { self.prior = DataLayout.ForShape(env, sid) }
    layout := self.prior else { return none }
    full := header.Resize(layout.bytes) else { return none }
    var d := runtime.PropertyDescriptor(present: 0, attrs: 0, value: word.Undefined, get: word.Undefined, set: word.Undefined)
    if layout.item != 0 {
        d.value = full.Value(layout.item)
        d.present = runtime.DescValue
    }
    if !DataFlag(&full, layout.enumerable, runtime.DescEnumerable, shape.AttrEnumerable, mut d) ||
        !DataFlag(&full, layout.configurable, runtime.DescConfigurable, shape.AttrConfigurable, mut d) ||
        !DataFlag(&full, layout.writable, runtime.DescWritable, shape.AttrWritable, mut d) {
        return none
    }
    return some(d)
}
