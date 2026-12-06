// Why: Verify that every intrinsic cell, shape, property slot, alias, and global binding installed into a realm matches `builtins.table` without leaving empty or dangling slots.
// What: `Installer.Check` and private verification helpers (`CheckCell`, `CheckSlots`, `CheckAliases`, `HoldsRow`, `SlotMatches`, `BuiltMethodMatches`, `PropText`).
// How: Walks `table.Intrinsics`, `table.Props`, and `table.Globals` in the same native-index order as `Installer.Run`, checking shapes, internal words, inline slots, aliases, and global bindings through `IntrinsicHeap`.

import builtins.table
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.exotic
import oct_object.realm
import oct_object.shape

/// Verifies realm `r` against `table`, where `types` is the cluster's instance-type table and `prop_start` is the
/// generator's plan. Every installed intrinsic must match its row's instance type, fixed internal words (with a
/// function's word 0 holding its native index), `r`'s subspace, and a made prototype; its own properties must match
/// `length`/`name` and its property rows in order, and `table.Globals` must match the global bindings. Fails if any
/// reachable value or prototype names an empty slot. Reads state only and interns atoms identically to `Install`.
export Installer.Check[H: IntrinsicHeap](
    h: mut H,
    ss: &shape.ShapeSpace,
    types: &trusted.InstanceTypeTable,
    r: &realm.Realm,
    prop_start: []u16,
): bool {
    if !PlanFits(prop_start) {
        return false
    }
    empty := EmptyString(h) else {
        return false
    }
    // The natives are numbered as Run numbers them: the function intrinsics', then the method rows', then the globals'.
    var native: u32 = 0
    for k in 0..table.Intrinsics.Len() {
        if !CheckCell(h, ss, types, r, &table.Intrinsics[k], Cast[int](prop_start[k]), Cast[int](prop_start[k + 1]), empty, mut native) {
            return false
        }
    }
    for k in 0..table.Intrinsics.Len() {
        if !CheckSlots(h, ss, r, &table.Intrinsics[k], Cast[int](prop_start[k]), Cast[int](prop_start[k + 1]), mut native) {
            return false
        }
    }
    for k in 0..table.Intrinsics.Len() {
        if !CheckAliases(h, ss, r, &table.Intrinsics[k], prop_start, Cast[int](prop_start[k]), Cast[int](prop_start[k + 1])) {
            return false
        }
    }
    for prop in table.Globals {
        key := PropKeyIndex(h, prop.key) else {
            return false
        }
        var gated_skip := false
        match prop.value {
            .Intrinsic(id) {
                if !ShouldInstallIntrinsic(r, id) {
                    gated_skip = true
                }
            }
            _ {}
        }
        res := r.GetGlobalBinding(key)
        if gated_skip {
            if res.status != exotic.GlobalReadStatus.NotDefined {
                return false
            }
            continue
        }
        if res.status != exotic.GlobalReadStatus.Ok || res.binding != exotic.GlobalBindingKind.GlobalProperty || !HoldsRow(h, ss, r, &prop, res.val, mut native) {
            return false
        }
    }
    return true
}

/// Checks the cell of intrinsic `row` of `r`: its shape (instance type, prototype, subspace, property count) and its
/// internal words, a function's naming the next native (`native`, advanced).
CheckCell[H: IntrinsicHeap](
    h: mut H,
    ss: &shape.ShapeSpace,
    types: &trusted.InstanceTypeTable,
    r: &realm.Realm,
    row: &table.IntrinsicRow,
    lo: int,
    hi: int,
    empty: word.Value,
    native: mut u32,
): bool {
    if !ShouldInstallIntrinsic(r, row.id) {
        if Prefix(row.form) > 0 {
            *native = *native +% 1
        }
        return MadeIntrinsic(r, row.id).IsNone()
    }
    v := MadeIntrinsic(r, row.id) else {
        return false
    }
    obj := word.RefIndex(v)
    rec := ss.GetShape(h.ShapeOf(obj))
    t := InstanceType(row.form)
    var proto := realm.ProtoNull
    if p := row.proto {
        if MadeIntrinsic(r, p).IsNone() {
            return false
        }
        proto = realm.EncodeIntrinsicProto(p)
    }
    if rec.instance_type != t || rec.prototype != proto || rec.realm_subspace != r.Subspace() {
        return false
    }
    if row.id == realm.IntrinsicId.ThrowTypeError {
        if (rec.flags & shape.ShapeFlagExtensible) != 0 || (rec.flags & shape.ShapeFlagFrozen) == 0 {
            return false
        }
    }
    if Cast[int](rec.prop_count) != Prefix(row.form) + hi - lo {
        return false
    }
    // Each intrinsic's internal word count equals its instance type's fixed words, since intrinsics have no captures.
    desc := types.Get(t)
    n := u32(rec.internal_words)
    if desc.instance_type != t || n != u32(desc.fixed_internal_words) {
        return false
    }
    for i in 0..n {
        var want := InitialWord(&desc, Cast[int](i), empty)
        if i == 0 && Prefix(row.form) > 0 {
            want = u64(h.NativeIndex(*native))
            *native = *native +% 1
        }
        if h.LoadWord(obj, &rec, i) != want {
            return false
        }
    }
    return true
}

/// Checks the properties of intrinsic `row` of `r`: a function's `length` and `name`, then rows `lo` to `hi`, each
/// at its slot with its key and attributes, holding its value.
CheckSlots[H: IntrinsicHeap](h: mut H, ss: &shape.ShapeSpace, r: &realm.Realm, row: &table.IntrinsicRow, lo: int, hi: int, native: mut u32): bool {
    if !ShouldInstallIntrinsic(r, row.id) {
        SkipRowNatives(lo, hi, mut *native)
        return r.GetIntrinsic(row.id) == word.Undefined
    }
    obj := word.RefIndex(r.GetIntrinsic(row.id))
    sid := h.ShapeOf(obj)
    rec := ss.GetShape(sid)
    n := u32(rec.internal_words)
    prefix := Prefix(row.form)
    if prefix > 0 {
        fn_attrs := if row.id == realm.IntrinsicId.ThrowTypeError { table.AttrFixed } else { FnPropAttrs }
        fn_name := FunctionName(h, row.form) else {
            return false
        }
        if !SlotIs(h, ss, sid, 0, table.PropKey.Name(name: "length"), fn_attrs) || !SlotIs(h, ss, sid, 1, table.PropKey.Name(name: "name"), fn_attrs) {
            return false
        }
        if h.LoadWord(obj, &rec, n) != FunctionLength(row.form) || h.LoadWord(obj, &rec, n + 1) != fn_name {
            return false
        }
    }
    for p in lo..hi {
        prop := &table.Props[p].prop
        slot := Trunc[u32](prefix + p - lo)
        want_attrs := match prop.value {
            .Accessor(get: _, set: _) | .IntrinsicAccessor(get: _, set: _) { prop.attrs | shape.AttrAccessor }
            _ { prop.attrs }
        }
        if !SlotIs(h, ss, sid, slot, prop.key, want_attrs) {
            return false
        }
        if IsAliasValue(prop.value) {
            continue
        }
        if !HoldsRow(h, ss, r, prop, h.LoadWord(obj, &rec, n + slot), mut *native) {
            return false
        }
    }
    return true
}

/// Checks every `.Alias` / `.AliasOf` slot on intrinsic `row`, verifying exact `word.Value` (`===`) equality.
CheckAliases[H: IntrinsicHeap](
    h: mut H,
    ss: &shape.ShapeSpace,
    r: &realm.Realm,
    row: &table.IntrinsicRow,
    prop_start: []u16,
    lo: int,
    hi: int,
): bool {
    if !ShouldInstallIntrinsic(r, row.id) {
        return true
    }
    obj := word.RefIndex(r.GetIntrinsic(row.id))
    rec := ss.GetShape(h.ShapeOf(obj))
    n := u32(rec.internal_words)
    prefix := Prefix(row.form)
    for p in lo..hi {
        prop := &table.Props[p].prop
        var target_holder := row.id
        var target_name := ""
        var is_alias := false
        match prop.value {
            .Alias(name) {
                target_name = name
                is_alias = true
            }
            .AliasOf(holder, name) {
                target_holder = holder
                target_name = name
                is_alias = true
            }
            _ {}
        }
        if !is_alias {
            continue
        }
        target_slot := FindPropSlot(target_holder, target_name, prop_start) else {
            return false
        }
        tval := MadeIntrinsic(r, target_holder) else {
            return false
        }
        tobj := word.RefIndex(tval)
        trec := ss.GetShape(h.ShapeOf(tobj))
        want := h.LoadWord(tobj, &trec, u32(trec.internal_words) +% target_slot)
        got := h.LoadWord(obj, &rec, n +% Trunc[u32](prefix + p - lo))
        if got != want {
            return false
        }
    }
    return true
}

/// True iff slot `slot` of shape `sid` is property `prop_key` with `attrs`.
SlotIs[H: IntrinsicHeap](h: mut H, ss: &shape.ShapeSpace, sid: u32, slot: u32, prop_key: table.PropKey, attrs: u8): bool {
    key := PropKeyIndex(h, prop_key) else {
        return false
    }
    d := ss.DescriptorAt(sid, slot) else {
        return false
    }
    return d.key == key && d.attrs == attrs && d.slot == slot
}

/// True iff `got` is a builtin method (no [[Construct]]) naming the next native (`native`, advanced).
IsBuiltinMethod[H: IntrinsicHeap](h: mut H, ss: &shape.ShapeSpace, got: word.Value, native: mut u32): bool {
    want := h.NativeIndex(*native)
    *native = *native +% 1
    if !word.IsObject(got) {
        return false
    }
    f := word.RefIndex(got)
    frec := ss.GetShape(h.ShapeOf(f))
    return frec.instance_type == cell.InstanceMethodFunction && h.LoadWord(f, &frec, 0) == u64(want)
}

/// Returns the text of a `.String` property value, or none for any other property value kind.
StringPropText(v: table.PropValue): ?str {
    return match v {
        .String(s) { some(s) }
        _ { none }
    }
}

/// True iff `got` is what row `prop` installs in `r`: for a method row, a builtin method (no [[Construct]]) naming the
/// next native (`native`, advanced); for an accessor row, an accessor pair whose getter and setter match the row's
/// natives (or `undefined` when absent); for a String row, the String of its text; else PropWord's word.
HoldsRow[H: IntrinsicHeap](h: mut H, ss: &shape.ShapeSpace, r: &realm.Realm, prop: &table.Prop, got: word.Value, native: mut u32): bool {
    if s := StringPropText(prop.value) {
        w := StringWord(h, s) else {
            return false
        }
        return got == w
    }
    match prop.value {
        .Method(call: _) {
            return IsBuiltinMethod(h, ss, got, mut *native)
        }
        .Accessor(get, set) {
            if !word.IsObject(got) {
                return false
            }
            parts := h.AccessorPairParts(word.RefIndex(got)) else {
                return false
            }
            if get.IsSome() {
                if !IsBuiltinMethod(h, ss, parts.get, mut *native) {
                    return false
                }
            } else if parts.get != word.Undefined {
                return false
            }
            if set.IsSome() {
                if !IsBuiltinMethod(h, ss, parts.set, mut *native) {
                    return false
                }
            } else if parts.set != word.Undefined {
                return false
            }
            return true
        }
        .IntrinsicAccessor(get, set) {
            if !word.IsObject(got) {
                return false
            }
            parts := h.AccessorPairParts(word.RefIndex(got)) else {
                return false
            }
            var want_get := word.Undefined
            if gid := get {
                want_get = MadeIntrinsic(r, gid) else {
                    return false
                }
            }
            var want_set := word.Undefined
            if sid := set {
                want_set = MadeIntrinsic(r, sid) else {
                    return false
                }
            }
            return parts.get == want_get && parts.set == want_set
        }
        .Unscopables(names) {
            if !word.IsObject(got) {
                return false
            }
            uobj := word.RefIndex(got)
            usid := h.ShapeOf(uobj)
            urec := ss.GetShape(usid)
            if urec.instance_type != cell.InstanceOrdinary || urec.prototype != realm.ProtoNull || urec.internal_words != 0 || Cast[int](urec.prop_count) != names.Len() {
                return false
            }
            for i in 0..names.Len() {
                slot := Trunc[u32](i)
                if !SlotIs(h, ss, usid, slot, table.PropKey.Name(name: names[i]), shape.AttrDefaultData) || h.LoadWord(uobj, &urec, slot) != word.True {
                    return false
                }
            }
            return true
        }
        .WellKnownSymbol(id) {
            return got == h.WellKnownSymbolValue(id)
        }
        _ {}
    }
    want := PropWord(r, prop.value) else {
        return false
    }
    return got == want
}
