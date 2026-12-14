// Why: property lookup on a shape must be fast for small objects and scale to large shapes via lazy own-key hash tables.
// What: OwnLookup and ShapeSpace methods LookupProperty, LookupPropertyIn, LookupOwn, DescriptorAt, BuildOwnKeyTable, and HasOwnKeyTable.
// How: scans descriptors backward when descriptor count <= ShapeLinearLookupLimit and probes the shape's own-key table above it, signaling no_table when the property layer must build it.

import oct_heap.trusted
import oct_platform.vm
import tuning

/// Looks up own property `key` of shape `shape_id`. With n <= 8 it scans the
/// descriptors from the newest; above that it probes the shape's own-key table with `key_hash`, the key's cached hash
/// (HS1), and scans until a table is published. One masked slot address, two word loads of its record, no hashing here.
/// OCT: S14 builds the table on a shape's first lookup; the build needs every key's cached hash, which only the property
/// layer can read (atoms), so that layer calls `BuildOwnKeyTable` on its first lookup.
export ShapeSpace.LookupProperty(&self, shape_id: u32, key: u32, key_hash: u32): ?PropertyDescriptor {
    r := self.shapes.Ref(shape_id)
    return LookupIn(r, r.LookupView(), key, key_hash).found
}

/// LookupProperty over `rec`, the record of `shape_id` that the caller has already read (GetShape), so a caller that
/// needs the record's flags too reads it once (S13, S14).
export ShapeSpace.LookupPropertyIn(&self, shape_id: u32, rec: &trusted.ShapeRecord, key: u32, key_hash: u32): ?PropertyDescriptor {
    return LookupIn(self.shapes.Ref(shape_id), rec.LookupView(), key, key_hash).found
}

/// An own-property lookup's result (S13, S14): the descriptor found, and whether the shape is above the scan limit with
/// no own-key table published yet, so the property layer, which builds the table, learns it from the one
/// read of the table word the lookup made.
export struct OwnLookup {
    /// The descriptor found, if any.
    export found: ?PropertyDescriptor
    /// True when the shape has more than `tuning.ShapeLinearLookupLimit` properties and no own-key table yet.
    export no_table: bool
}

/// LookupPropertyIn with the "no own-key table yet" signal beside its result (S14).
export ShapeSpace.LookupOwn(&self, shape_id: u32, rec: &trusted.ShapeRecord, key: u32, key_hash: u32): OwnLookup {
    return LookupIn(self.shapes.Ref(shape_id), rec.LookupView(), key, key_hash)
}

/// The lookup of `key` in `rec`, the lookup fields of slot `r`: the found descriptor and the own-key word are each
/// loaded once (S13, S14).
LookupIn(r: trusted.ShapeRef, rec: trusted.ShapeLookupView, key: u32, key_hash: u32): OwnLookup {
    n := u32(rec.prop_count)
    if n == 0 {
        return OwnLookup(found: none, no_table: false)
    }
    var found: ?u64 = none
    var no_table := false
    if rec.prop_count > tuning.ShapeLinearLookupLimit {
        tbl := r.OwnKeys()
        if tbl.IsEmpty() {
            no_table = true
            found = rec.descriptors.FindNewest(n, key)
        } else if i := tbl.Find(key, key_hash) {
            found = some(rec.descriptors.At(i))
        }
    } else {
        found = rec.descriptors.FindNewest(n, key)
    }
    d := found else {
        return OwnLookup(found: none, no_table: no_table)
    }
    p := PropertyDescriptor(key: key, attrs: EffectiveAttrs(rec.flags, DescriptorAttrs(d)), slot: DescriptorSlot(d))
    return OwnLookup(found: some(p), no_table: no_table)
}

/// Returns descriptor `i` of shape `shape_id`, for `i` below its property count (S13).
export ShapeSpace.DescriptorAt(&self, shape_id: u32, i: u32): ?PropertyDescriptor {
    rec := self.shapes.Get(shape_id)
    if i >= u32(rec.prop_count) {
        return none
    }
    d := rec.descriptors.At(i)
    return some(PropertyDescriptor(key: DescriptorKey(d), attrs: EffectiveAttrs(rec.flags, DescriptorAttrs(d)), slot: DescriptorSlot(d)))
}

/// Builds and publishes shape `shape_id`'s own-key table, `key_hashes[i]` being the cached hash of descriptor i's key
/// (HS1); O(n) once per shape (S14). Returns false when the shape has at most 8 properties, already has a table, or
/// another task published one first (whose table then stays in the store until it is released).
export ShapeSpace.BuildOwnKeyTable(&self, shape_id: u32, key_hashes: []u32): vm.Error!bool {
    r := self.shapes.RefExact(shape_id) else {
        fail vm.RangeError
    }
    rec := r.Record()
    if rec.prop_count <= tuning.ShapeLinearLookupLimit || !r.OwnKeys().IsEmpty() {
        return false
    }
    tbl := try trusted.OwnKeyTable.Build(&self.store, rec.descriptors, u32(rec.prop_count), key_hashes)
    return r.PublishOwnKeys(tbl)
}

/// Returns true once shape `shape_id` has a published own-key table (S14).
export ShapeSpace.HasOwnKeyTable(&self, shape_id: u32): bool {
    return !self.shapes.Ref(shape_id).OwnKeys().IsEmpty()
}
