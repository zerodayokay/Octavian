// Why: Install all active ECMAScript intrinsics, prototype chains, property slots, aliases, and default global bindings into a realm without GC hazards.
// What: `IntrinsicHeap`, `Installer`, `Prefix`, `Installer.Run`, `WellKnownDisplayName`, `PropDisplayName`, `Installer.RunRealmCtx`, `SecondaryInstallHeap`, and layout/slot helpers.
// How: Allocates every intrinsic cell at its final transitioned shape before filling slots and resolving `.Alias`/`.AliasOf` links, numbering natives sequentially; all `IntrinsicHeap` calls must be non-collecting.

import builtins.table
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.symbol
import oct_object.value
import oct_platform.vm
import runtime

/// Heap seam provided when creating a realm: interns property-name atoms, allocates intrinsic and method cells,
/// and exposes cell/shape reads for verification. Abstracts over atom interning, old-space placement, and native
/// function registration. The installer holds cage indexes across calls, so no call may collect or move objects.
export interface IntrinsicHeap {
    /// Returns the atom of `name`, a string cell's cage index, interning it; none when out of memory.
    Atom(mut self, name: str): ?u32
    /// Allocates an object of shape `shape_id`, whose record is `rec`, with internal words `internal` (one per
    /// `rec.internal_words`, stored according to its field kind) and every slot `undefined`, and returns its cage
    /// index; none when out of memory. It neither collects nor moves an object.
    NewObject(mut self, shape_id: u32, rec: &trusted.ShapeRecord, internal: []word.Value): ?u32
    /// Makes a builtin function object of the realm being installed (ECMA-262 10.3.4 CreateBuiltinFunction) calling
    /// native `native` (an index of the emitted `Natives`), with `name` and `length`, a constructor when
    /// `constructor`; none when out of memory. It neither collects nor moves an object.
    NewMethod(mut self, native: u32, name: str, length: u8, constructor: bool): ?word.Value
    /// Makes a builtin function object from raw UTF-8 name bytes `name`, calling native `native`, with `length` and
    /// `constructor`; none when out of memory. It neither collects nor moves an object.
    NewMethodBytes(mut self, native: u32, name: []u8, length: u8, constructor: bool): ?word.Value
    /// Makes an accessor pair cell holding `getter` and `setter` (each a function object or `undefined`); none
    /// when out of memory. It neither collects nor moves an object.
    NewAccessorPair(mut self, getter: word.Value, setter: word.Value): ?word.Value
    /// Returns `(get, set)` of accessor pair `pair`, or none if `pair` is not an `InstanceInternalAccessorPair`.
    AccessorPairParts(&self, pair: u32): ?(get: word.Value, set: word.Value)
    /// The function index of native `native` (an index of the emitted `Natives`; `runtime.NativeTable.Index`).
    NativeIndex(&self, native: u32): u32
    /// Initializes slot `slot` of `obj`, a cell NewObject made with shape record `rec`, to `v`; false if `slot`
    /// is past the cell.
    InitSlot(mut self, obj: u32, rec: &trusted.ShapeRecord, slot: u32, v: word.Value): bool
    /// Returns the shape id of object `obj`.
    ShapeOf(&self, obj: u32): u32
    /// Returns the cage index of well-known symbol `id` (a public pinned symbol cell).
    WellKnownSymbolKey(&self, id: symbol.WellKnownId): u32
    /// Returns the Symbol value word of well-known symbol `id`.
    WellKnownSymbolValue(&self, id: symbol.WellKnownId): word.Value
    /// Returns word `j` after the header of `obj`, a cell of shape record `rec`: internal word `j` below
    /// `rec.internal_words`, else slot `j - rec.internal_words`.
    LoadWord(&self, obj: u32, rec: &trusted.ShapeRecord, j: u32): word.Value
}

/// The installer's run-time half, a marker type whose `Run` and `Check` the emitted `Install` and `CheckInstall` call;
/// the gen line passes it and IntrinsicHeap as types, since a quote resolves only this module's imports and a type
/// spliced by name (as Spectrum's generators splice `Rt`).
export struct Installer {}

/// An intrinsic the installer has made: its final shape and its cell.
struct Made {
    shape: u32
    obj: u32
}

/// The attributes of a builtin function's own `length` and `name`: configurable only (ECMA-262 10.2.9 step 6,
/// 10.2.10 step 2).
const FnPropAttrs: u8 = shape.AttrConfigurable

/// The own properties a function intrinsic has before its rows: `length` (slot 0) and `name` (slot 1), as
/// CreateBuiltinFunction gives every builtin function (ECMA-262 10.3.4 steps 8-11); none for another object.
export Prefix(form: table.Form): int {
    return match form {
        .Object(instance_type: _) { 0 }
        .Function(name: _) { 2 }
    }
}

// ECMA-262 9.3.2 CreateIntrinsics (sec-createintrinsics)
// ECMA-262 9.3.3 SetDefaultGlobalBindings (sec-setdefaultglobalbindings)
/// Installs fresh realm `r` from `table`, `types` being the cluster's instance-type table and `prop_start` the
/// generator's plan. Per realm it costs one atom lookup and one transition lookup per property row; it makes an
/// atom or a shape only the first time its cluster or subspace needs it, and otherwise allocates only the intrinsic
/// cells, the method objects and the global property cells. The natives are numbered as the emitted `Natives` lists
/// them: the function intrinsics' in row order, then the method rows' in row order, then the globals'.
/// OCT: the realm record and its global object exist already (`Realm.New`), so InitializeHostDefinedRealm's other
/// steps are the realm's, and the intrinsic table is filled in place.
/// OCT: CreateIntrinsics step 3, AddRestrictedFunctionProperties on %Function.prototype%, needs accessor rows.
export Installer.Run[H: IntrinsicHeap](
    h: mut H,
    ss: &shape.ShapeSpace,
    types: &trusted.InstanceTypeTable,
    r: mut realm.Realm,
    prop_start: []u16,
): vm.Error!void {
    rows := table.Intrinsics.Len()
    if !PlanFits(prop_start) {
        fail vm.RangeError
    }
    empty := try EmptyString(h)
    // CreateIntrinsics 1-2. Set the fields of [[Intrinsics]], a new object per intrinsic, "ordered to avoid any
    // dependencies upon objects that have not yet been created": every object is made first, at its final shape, so no
    // object changes shape and the shapes are shared by every realm of the subspace; the slots are filled after,
    // when every intrinsic they name exists. `made` is indexed by intrinsic number.
    var made: [realm.IntrinsicCount]Made = [Made(shape: 0, obj: 0); realm.IntrinsicCount]
    var native: u32 = 0
    for k in 0..rows {
        row := &table.Intrinsics[k]
        made[Cast[int](realm.IntrinsicIndex(row.id))] = try MakeIntrinsic(h, ss, types, r, row, Cast[int](prop_start[k]), Cast[int](prop_start[k + 1]), empty, mut native)
    }
    for k in 0..rows {
        row := &table.Intrinsics[k]
        m := made[Cast[int](realm.IntrinsicIndex(row.id))]
        try FillIntrinsic(h, ss, &*r, row, m, Cast[int](prop_start[k]), Cast[int](prop_start[k + 1]), mut native)
    }
    for k in 0..rows {
        row := &table.Intrinsics[k]
        m := made[Cast[int](realm.IntrinsicIndex(row.id))]
        try FillAliases(h, ss, &*r, row, m, &made, prop_start, Cast[int](prop_start[k]), Cast[int](prop_start[k + 1]))
    }
    // SetDefaultGlobalBindings.
    try InstallGlobals(h, ss, r, &made, mut native)
}

/// True iff `prop_start` is a plan of the table: one entry per row and one more, ascending from 0 to `table.Props`' end,
/// no row holding more than an intrinsic's inline slots (the generator's checks). The plan is the generator's constant,
/// so this never fails for the emitted `Install`; it keeps another caller's plan from indexing past the table.
PlanFits(prop_start: []u16): bool {
    rows := table.Intrinsics.Len()
    if prop_start.Len() != rows + 1 || prop_start[0] != 0 || Cast[int](prop_start[rows]) != table.Props.Len() {
        return false
    }
    for k in 0..rows {
        lo := Cast[int](prop_start[k])
        hi := Cast[int](prop_start[k + 1])
        if lo > hi || hi - lo + Prefix(table.Intrinsics[k].form) > Cast[int](shape.MaxInlineCap) {
            return false
        }
    }
    return true
}

/// The empty String's value word, [[StringData]] of %String.prototype% (ECMA-262 22.1.3).
EmptyString[H: IntrinsicHeap](h: mut H): vm.Error!word.Value {
    return try StringWord(h, "")
}

/// The String value word of `s`, its atom.
StringWord[H: IntrinsicHeap](h: mut H, s: str): vm.Error!word.Value {
    atom := h.Atom(s) else {
        fail OutOfMemory
    }
    return word.EncodeString(atom) else {
        fail vm.RangeError
    }
}

/// The instance type of an intrinsic's cell: a constructor's type carries [[Construct]], any other function's
/// not (shape.RootFlags).
InstanceType(form: table.Form): u16 {
    return match form {
        .Object(instance_type) { instance_type }
        .Function(constructor) { if constructor { cell.InstanceFunction } else { cell.InstanceMethodFunction } }
    }
}

/// True iff InitialWord knows the internal words of instance type `t`: the types the table's intrinsics have.
LaysOut(t: u16): bool {
    return t == cell.InstanceOrdinary || t == cell.InstanceArray || t == cell.InstanceStringWrapper || t == cell.InstanceNumberWrapper || t == cell.InstanceBooleanWrapper || t == cell.InstanceFunction || t == cell.InstanceMethodFunction
}

/// The initial content of internal word `i` of a fresh intrinsic whose instance type is `desc`'s: an Array's
/// `length` and [[NumberData]] +0 (ECMA-262 23.1.3, 21.1.3), [[BooleanData]] false (20.3.3), [[StringData]]
/// `empty` (22.1.3); any other value word undefined and any raw word 0. A function intrinsic has capture count 0;
/// its function index (word 0) is its native's, which MakeIntrinsic writes over this 0.
InitialWord(desc: &trusted.InstanceTypeDesc, i: int, empty: word.Value): word.Value {
    t := desc.instance_type
    if i == 0 {
        if t == cell.InstanceArray || t == cell.InstanceNumberWrapper {
            return word.BoxInt32(0)
        }
        if t == cell.InstanceBooleanWrapper {
            return word.False
        }
        if t == cell.InstanceStringWrapper {
            return empty
        }
    }
    return if desc.FieldKindAt(i) == trusted.FieldKindValue { word.Undefined } else { 0 }
}

/// True when intrinsic `id` should be installed on realm `r` (gates `SharedArrayBuffer` on `shared_memory`,
/// `ShadowRealm`/`WrappedFunctionCall` on `ShadowRealm` proposal flag, and `SharedArray` on `experimental_structs`).
ShouldInstallIntrinsic(r: &realm.Realm, id: realm.IntrinsicId): bool {
    if id == realm.IntrinsicId.SharedArrayBuffer || id == realm.IntrinsicId.SharedArrayBufferProto {
        return r.SharedMemory()
    }
    if id == realm.IntrinsicId.ShadowRealm || id == realm.IntrinsicId.ShadowRealmProto || id == realm.IntrinsicId.WrappedFunctionCall {
        return r.ShadowRealmEnabled()
    }
    if id == realm.IntrinsicId.SharedArray {
        return r.ExperimentalStructs()
    }
    return true
}

/// Advances `native` past any native slots belonging to skipped property rows `lo..hi`.
SkipRowNatives(lo: int, hi: int, native: mut u32) {
    for p in lo..hi {
        *native = *native +% Trunc[u32](Cast[u64](PropNativeCount(table.Props[p].prop.value)))
    }
}

/// Makes intrinsic `row` with rows `lo` to `hi` of `table.Props`: its root shape keyed on its instance type's
/// internal words, its intrinsic prototype and this realm's subspace, a function's `length` and `name`,
/// one transition per row, then one cell at that shape with its initial internal words, a function's naming its
/// native (`native`, the next native number, which it advances). PlanFits bounds the slots by the inline capacity.
MakeIntrinsic[H: IntrinsicHeap](
    h: mut H,
    ss: &shape.ShapeSpace,
    types: &trusted.InstanceTypeTable,
    r: mut realm.Realm,
    row: &table.IntrinsicRow,
    lo: int,
    hi: int,
    empty: word.Value,
    native: mut u32,
): vm.Error!Made {
    prefix := Prefix(row.form)
    if !ShouldInstallIntrinsic(&*r, row.id) {
        if prefix > 0 {
            *native = *native +% 1
        }
        return Made(shape: 0, obj: 0)
    }
    t := InstanceType(row.form)
    desc := types.Get(t)
    n := Cast[int](desc.fixed_internal_words)
    // The cluster's table must hold the type: its descriptor sizes the cell for heap layout.
    if desc.instance_type != t || n > trusted.MaxFixedInternalWords {
        fail vm.RangeError
    }
    var proto := realm.ProtoNull
    if p := row.proto {
        proto = realm.EncodeIntrinsicProto(p)
    }
    // An intrinsic has no captures, so its internal words are its type's fixed words (CL1, S9).
    var root_key := shape.MakeRootShapeKey(t, proto, Trunc[u8](prefix + hi - lo), desc.fixed_internal_words, r.Subspace(), 0)
    // ECMA-262 10.4.7: %Object.prototype% is an immutable prototype exotic object.
    if row.id == realm.IntrinsicId.ObjectProto {
        root_key = root_key.WithImmutableProto()
    }
    var sid := try ss.GetOrCreateRootShape(none, root_key)
    if prefix > 0 {
        fn_attrs := if row.id == realm.IntrinsicId.ThrowTypeError { table.AttrFixed } else { FnPropAttrs }
        sid = try AddDataProp(h, ss, sid, table.PropKey.Name(name: "length"), fn_attrs)
        sid = try AddDataProp(h, ss, sid, table.PropKey.Name(name: "name"), fn_attrs)
    }
    for p in lo..hi {
        prop := &table.Props[p].prop
        sid = match prop.value {
            .Accessor(get: _, set: _) | .IntrinsicAccessor(get: _, set: _) { try AddAccessorProp(h, ss, sid, prop.key, prop.attrs) }
            _ { try AddDataProp(h, ss, sid, prop.key, prop.attrs) }
        }
    }
    // ECMA-262 10.2.4.1: %ThrowTypeError% is frozen (non-extensible with non-writable, non-configurable length & name).
    if row.id == realm.IntrinsicId.ThrowTypeError {
        sid = try ss.Transition(none, sid, trusted.ShapeEdge(kind: shape.EdgeFreeze, attrs: 0, key: 0), false)
    }
    rec := ss.GetShape(sid)
    var words: [trusted.MaxFixedInternalWords]word.Value = [0; trusted.MaxFixedInternalWords]
    for i in 0..n {
        words[i] = InitialWord(&desc, i, empty)
    }
    if prefix > 0 {
        // Word 0 is the function index of this intrinsic's native entry.
        words[0] = u64(h.NativeIndex(*native))
        *native = *native +% 1
    }
    obj := h.NewObject(sid, &rec, words[..n]) else {
        fail OutOfMemory
    }
    val := word.EncodeObject(obj) else {
        fail vm.RangeError
    }
    if !r.SetIntrinsic(row.id, val) {
        fail vm.Unsupported
    }
    return Made(shape: sid, obj: obj)
}

/// ECMAScript SetFunctionName display string `"[description]"` for well-known symbol `id` (10.2.9 step 2).
export WellKnownDisplayName(id: symbol.WellKnownId): str {
    return match id {
        .AsyncIterator { "[Symbol.asyncIterator]" }
        .HasInstance { "[Symbol.hasInstance]" }
        .IsConcatSpreadable { "[Symbol.isConcatSpreadable]" }
        .Iterator { "[Symbol.iterator]" }
        .Match { "[Symbol.match]" }
        .MatchAll { "[Symbol.matchAll]" }
        .Replace { "[Symbol.replace]" }
        .Search { "[Symbol.search]" }
        .Species { "[Symbol.species]" }
        .Split { "[Symbol.split]" }
        .ToPrimitive { "[Symbol.toPrimitive]" }
        .ToStringTag { "[Symbol.toStringTag]" }
        .Unscopables { "[Symbol.unscopables]" }
        .Dispose { "[Symbol.dispose]" }
        .AsyncDispose { "[Symbol.asyncDispose]" }
    }
}

/// The ECMAScript function-name string for `key` (10.2.9): the name for a string key, `"[description]"` for a symbol key.
export PropDisplayName(key: table.PropKey): str {
    return match key {
        .Name(name) { name }
        .Symbol(id) { WellKnownDisplayName(id) }
    }
}

/// The descriptor key index (atom or public symbol cage index) for `prop_key`.
PropKeyIndex[H: IntrinsicHeap](h: mut H, prop_key: table.PropKey): vm.Error!u32 {
    return match prop_key {
        .Name(name) {
            h.Atom(name) else {
                fail OutOfMemory
            }
        }
        .Symbol(id) { h.WellKnownSymbolKey(id) }
    }
}

/// The shape after adding data property `prop_key` with `attrs` to shape `sid`.
AddDataProp[H: IntrinsicHeap](h: mut H, ss: &shape.ShapeSpace, sid: u32, prop_key: table.PropKey, attrs: u8): vm.Error!u32 {
    key := try PropKeyIndex(h, prop_key)
    return try ss.AddDataProperty(sid, key, attrs)
}

/// The shape after adding accessor property `prop_key` with `attrs` to shape `sid`.
AddAccessorProp[H: IntrinsicHeap](h: mut H, ss: &shape.ShapeSpace, sid: u32, prop_key: table.PropKey, attrs: u8): vm.Error!u32 {
    key := try PropKeyIndex(h, prop_key)
    return try ss.AddAccessorProperty(sid, key, attrs)
}

/// Fills the slots of intrinsic `m`, made from `row`: a function's `length` and `name`, then rows `lo` to `hi`. Row
/// `lo + k` was the k-th property added after the prefix, so its slot is the prefix plus k. Each method row
/// makes its function object, naming the next native number (`native`, advanced).
FillIntrinsic[H: IntrinsicHeap](
    h: mut H,
    ss: &shape.ShapeSpace,
    r: &realm.Realm,
    row: &table.IntrinsicRow,
    m: Made,
    lo: int,
    hi: int,
    native: mut u32,
): vm.Error!void {
    if !ShouldInstallIntrinsic(r, row.id) {
        SkipRowNatives(lo, hi, mut *native)
        return
    }
    rec := ss.GetShape(m.shape)
    prefix := Prefix(row.form)
    if prefix > 0 {
        // ECMA-262 10.3.4 steps 8-11: SetFunctionLength and SetFunctionName.
        fn_name := try FunctionName(h, row.form)
        if !h.InitSlot(m.obj, &rec, 0, FunctionLength(row.form)) || !h.InitSlot(m.obj, &rec, 1, fn_name) {
            fail vm.RangeError
        }
    }
    for p in lo..hi {
        prop := &table.Props[p].prop
        if IsAliasValue(prop.value) {
            continue
        }
        v := try MakeWord(h, ss, r, prop, mut *native)
        if !h.InitSlot(m.obj, &rec, Trunc[u32](prefix + p - lo), v) {
            fail vm.RangeError
        }
    }
}

/// True iff `v` is an `.Alias` or `.AliasOf` row resolved in the alias pass.
IsAliasValue(v: table.PropValue): bool {
    return match v {
        .Alias(name: _) | .AliasOf(holder: _, name: _) { true }
        _ { false }
    }
}

/// Returns the slot index of string-keyed own property `name` on intrinsic `holder`, or `none`.
FindPropSlot(holder: realm.IntrinsicId, name: str, prop_start: []u16): ?u32 {
    k := Cast[int](realm.IntrinsicIndex(holder))
    lo := Cast[int](prop_start[k])
    hi := Cast[int](prop_start[k + 1])
    prefix := Prefix(table.Intrinsics[k].form)
    for p in lo..hi {
        if n := table.Props[p].prop.key.NameStr() {
            if n == name {
                return some(Trunc[u32](prefix + p - lo))
            }
        }
    }
    return none
}

/// Resolves all `.Alias` and `.AliasOf` slots on intrinsic `m`, copying the exact `word.Value` of the target property.
FillAliases[H: IntrinsicHeap](
    h: mut H,
    ss: &shape.ShapeSpace,
    r: &realm.Realm,
    row: &table.IntrinsicRow,
    m: Made,
    made: &[realm.IntrinsicCount]Made,
    prop_start: []u16,
    lo: int,
    hi: int,
): vm.Error!void {
    if !ShouldInstallIntrinsic(r, row.id) {
        return
    }
    rec := ss.GetShape(m.shape)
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
            fail vm.RangeError
        }
        tm := made[Cast[int](realm.IntrinsicIndex(target_holder))]
        trec := ss.GetShape(tm.shape)
        val := h.LoadWord(tm.obj, &trec, u32(trec.internal_words) +% target_slot)
        if !h.InitSlot(m.obj, &rec, Trunc[u32](prefix + p - lo), val) {
            fail vm.RangeError
        }
    }
}

/// A function intrinsic's `length` value (0 for any other form).
FunctionLength(form: table.Form): word.Value {
    return match form {
        .Function(length) { word.BoxInt32(i32(length)) }
        _ { word.BoxInt32(0) }
    }
}

/// A function intrinsic's `name` value, the String of its name ("" for any other form).
FunctionName[H: IntrinsicHeap](h: mut H, form: table.Form): vm.Error!word.Value {
    return match form {
        .Function(name) { try StringWord(h, name) }
        _ { try StringWord(h, "") }
    }
}

/// Makes a builtin accessor function named `prefix + name` (ECMA-262 10.2.9 SetFunctionName) calling the next native.
MakePrefixedMethod[H: IntrinsicHeap](h: mut H, prefix: str, name: str, length: u8, native: mut u32): vm.Error!word.Value {
    pb := prefix.AsBytes()
    nb := name.AsBytes()
    if pb.Len() + nb.Len() > 128 {
        fail vm.RangeError
    }
    var buf: [128]u8 = [0; 128]
    var k := 0
    for b in pb {
        buf[k] = b
        k += 1
    }
    for b in nb {
        buf[k] = b
        k += 1
    }
    n := *native
    *native = n +% 1
    return h.NewMethodBytes(n, buf[0..k], length, false) else {
        fail OutOfMemory
    }
}

/// Empty internal-words slice for ordinary objects with 0 internal words.
const NoInternalWords: [0]word.Value = []

/// The value word a property row installs in realm `r`: a method row's new function object (the next native number,
/// `native`, advanced), an accessor row's pair cell (making its getter/setter functions in order), a String's atom, or
/// PropWord's.
MakeWord[H: IntrinsicHeap](h: mut H, ss: &shape.ShapeSpace, r: &realm.Realm, prop: &table.Prop, native: mut u32): vm.Error!word.Value {
    display := PropDisplayName(prop.key)
    match prop.value {
        .Method(length) {
            n := *native
            *native = n +% 1
            return h.NewMethod(n, display, length, false) else {
                fail OutOfMemory
            }
        }
        .Accessor(get, set) {
            getter := if get.IsSome() { try MakePrefixedMethod(h, "get ", display, 0, mut *native) } else { word.Undefined }
            setter := if set.IsSome() { try MakePrefixedMethod(h, "set ", display, 1, mut *native) } else { word.Undefined }
            return h.NewAccessorPair(getter, setter) else {
                fail OutOfMemory
            }
        }
        .IntrinsicAccessor(get, set) {
            var getter := word.Undefined
            if gid := get {
                getter = MadeIntrinsic(r, gid) else {
                    fail vm.RangeError
                }
            }
            var setter := word.Undefined
            if sid := set {
                setter = MadeIntrinsic(r, sid) else {
                    fail vm.RangeError
                }
            }
            return h.NewAccessorPair(getter, setter) else {
                fail OutOfMemory
            }
        }
        .Unscopables(names) {
            var sid := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, Trunc[u8](names.Len()), 0, r.Subspace(), 0))
            for name in names {
                sid = try AddDataProp(h, ss, sid, table.PropKey.Name(name: name), shape.AttrDefaultData)
            }
            rec := ss.GetShape(sid)
            obj := h.NewObject(sid, &rec, &NoInternalWords) else {
                fail OutOfMemory
            }
            for i in 0..names.Len() {
                if !h.InitSlot(obj, &rec, Trunc[u32](i), word.True) {
                    fail vm.RangeError
                }
            }
            return word.EncodeObject(obj) else {
                fail vm.RangeError
            }
        }
        .String(s) {
            return try StringWord(h, s)
        }
        .WellKnownSymbol(id) {
            return h.WellKnownSymbolValue(id)
        }
        _ {}
    }
    return PropWord(r, prop.value) else {
        fail vm.RangeError
    }
}

// ECMA-262 9.3.3 SetDefaultGlobalBindings (sec-setdefaultglobalbindings) over the rows of `table.Globals` (clause
// 19): each a property cell of the global object whose object value's shape is recorded for global-binding folding.
// Run reaches this only after SetIntrinsic accepted every intrinsic. The nursery is unattached: the heap makes
// objects in old space, atoms are public, and immediate values contain no references.
InstallGlobals[H: IntrinsicHeap](h: mut H, ss: &shape.ShapeSpace, r: mut realm.Realm, made: &[realm.IntrinsicCount]Made, native: mut u32): vm.Error!void {
    // 1. Let global be realmRecord.[[GlobalObject]]: `r`'s global object.
    // 2. For each property of the Global Object specified in clause 19, do
    for prop in table.Globals {
        var gated_skip := false
        match prop.value {
            .Intrinsic(id) {
                if !ShouldInstallIntrinsic(&*r, id) {
                    gated_skip = true
                }
            }
            _ {}
        }
        if gated_skip {
            continue
        }
        // 2.a. Let name be the String value of the property name.
        key := try PropKeyIndex(h, prop.key)
        // 2.b. Let propertyDesc be the fully populated data Property Descriptor, its [[Value]] the corresponding
        // intrinsic of realmRecord for the function, constructor and other properties.
        v := try MakeWord(h, ss, &*r, &prop, mut *native)
        var obj_shape: u32 = 0
        match prop.value {
            .Intrinsic(id) {
                obj_shape = made[Cast[int](realm.IntrinsicIndex(id))].shape
            }
            _ {}
        }
        // 2.c. Perform ? DefinePropertyOrThrow(global, name, propertyDesc). A fresh realm's global object is
        // extensible and no code depends on its cells yet: epoch 0.
        cell_ref := try r.DefineGlobalProperty(key, v, prop.attrs, obj_shape, 0)
        if cell_ref.IsNone() {
            fail vm.RangeError
        }
    }
}

/// The value word of a row that names no new object in realm `r`, or none when it names an intrinsic `r` has not made
/// (the generator refuses such a row; an empty slot is never installed), or is a method or String row (made by
/// MakeWord, which needs the heap).
PropWord(r: &realm.Realm, v: table.PropValue): ?word.Value {
    return match v {
        .Intrinsic(id) { MadeIntrinsic(r, id) }
        .Number(n) { some(value.FromNumber(n)) }
        .Undefined { some(word.Undefined) }
        _ { none }
    }
}

/// Intrinsic `id` of realm `r` when `r` has made it, else none (its slot is empty).
MadeIntrinsic(r: &realm.Realm, id: realm.IntrinsicId): ?word.Value {
    v := r.GetIntrinsic(id)
    return if word.IsObject(v) { some(v) } else { none }
}

view struct SecondaryInstallHeap {
    ctx: mut realm.RealmInstallCtx
    names: runtime.Names
    subspace: u16
}

impl IntrinsicHeap for SecondaryInstallHeap {
    Atom(mut self, name: str): ?u32 {
        atom := self.ctx.s.InternBytes(self.ctx.atoms, name.AsBytes()) else {
            return none
        }
        return some(atom)
    }

    NewObject(mut self, shape_id: u32, rec: &trusted.ShapeRecord, internal: []word.Value): ?u32 {
        if internal.Len() != Cast[int](rec.internal_words) {
            return none
        }
        var h := runtime.HeapOf(mut *self.ctx.s)
        kind := if cell.IsFunctionType(rec.instance_type) { elements.KindPackedAny } else { elements.KindPackedInt32 }
        o := closure.NewObjectCell(mut h, shape_id, rec, kind, &closure.NoSlots) else {
            return none
        }
        desc := self.ctx.types.Get(rec.instance_type)
        for j in 0..internal.Len() {
            off := cell.InlineSlotOffset(0, Trunc[u32](Cast[u64](j)))
            stored := if desc.FieldKindAt(j) == trusted.FieldKindValue { h.InitValue(o.idx, o.size, off, internal[j]) } else { h.StoreRaw64(o.idx, o.size, off, internal[j]) }
            if !stored {
                return none
            }
        }
        return some(o.idx)
    }

    NewMethod(mut self, native: u32, name: str, length: u8, constructor: bool): ?word.Value {
        return self.NewMethodBytes(native, name.AsBytes(), length, constructor)
    }

    NewMethodBytes(mut self, native: u32, name: []u8, length: u8, constructor: bool): ?word.Value {
        atom := self.ctx.s.InternBytes(self.ctx.atoms, name) else {
            return none
        }
        var h := runtime.HeapOf(mut *self.ctx.s)
        f := runtime.NewBuiltinFunctionOn(mut h, self.ctx.ss, self.subspace, &self.names, self.ctx.natives_base +% native, atom, u32(length), constructor) else {
            return none
        }
        return some(f)
    }

    NewAccessorPair(mut self, getter: word.Value, setter: word.Value): ?word.Value {
        var h := runtime.HeapOf(mut *self.ctx.s)
        pair := prop.NewAccessorPair(mut h, getter, setter) else {
            return none
        }
        return some(pair)
    }

    AccessorPairParts(&self, pair: u32): ?(get: word.Value, set: word.Value) {
        if self.ShapeOf(pair) != u32(cell.InstanceInternalAccessorPair) {
            return none
        }
        g := self.ctx.s.bt.CellLoadValue(self.ctx.s.c, pair, prop.AccessorPairBytes, 8)
        s := self.ctx.s.bt.CellLoadValue(self.ctx.s.c, pair, prop.AccessorPairBytes, 16)
        return some((get: g, set: s))
    }

    NativeIndex(&self, native: u32): u32 {
        return self.ctx.natives_base +% native
    }

    InitSlot(mut self, obj: u32, rec: &trusted.ShapeRecord, slot: u32, v: word.Value): bool {
        if slot >= u32(rec.inline_cap) {
            return false
        }
        var h := runtime.HeapOf(mut *self.ctx.s)
        words := u32(rec.internal_words)
        return h.InitValue(obj, cell.ObjectCellSize(words, u32(rec.inline_cap)), cell.InlineSlotOffset(words, slot), v)
    }

    ShapeOf(&self, obj: u32): u32 {
        return self.ctx.s.bt.CellLoadShapeId(self.ctx.s.c, obj, cage.ObjectHeaderBytes)
    }

    WellKnownSymbolKey(&self, id: symbol.WellKnownId): u32 {
        return self.ctx.well_known[Cast[int](u8(id))]
    }

    WellKnownSymbolValue(&self, id: symbol.WellKnownId): word.Value {
        return word.EncodeSymbolUnchecked(self.ctx.well_known[Cast[int](u8(id))])
    }

    LoadWord(&self, obj: u32, rec: &trusted.ShapeRecord, j: u32): word.Value {
        words := u32(rec.internal_words)
        return self.ctx.s.bt.CellLoadValue(self.ctx.s.c, obj, cell.ObjectCellSize(words, u32(rec.inline_cap)), cell.InlineSlotOffset(0, j))
    }
}

/// Installs all active intrinsics and globals on secondary realm `r` using `ctx`.
export Installer.RunRealmCtx(ctx: mut realm.RealmInstallCtx, r: mut realm.Realm, prop_start: []u16): vm.Error!void {
    ss := ctx.ss
    types := ctx.types
    names := runtime.Names(
        length: ctx.length_atom,
        byte_length: 0,
        byte_offset: 0,
        buffer: 0,
        to_json: 0,
        proxy_get: 0,
        proxy_set: 0,
        proxy_apply: 0,
        promise_then: 0,
        regexp_exec: 0,
        iter_next: 0,
        iter_done: 0,
        iter_value: 0,
        iter_return: 0,
        message: 0,
        callee: 0,
        name: ctx.name_atom,
        prototype: 0,
        constructor: 0,
        empty: 0,
        value_of: 0,
        to_string: 0,
        hint_default: 0,
        hint_string: 0,
        hint_number: 0,
        undefined: 0,
        null: 0,
        true_: 0,
        false_: 0,
        to_primitive: 0,
        has_instance: 0,
        iterator: 0,
        async_iterator: 0,
        to_string_tag: 0,
        species: 0,
        dispose: 0,
        async_dispose: 0,
        is_concat_spreadable: 0,
        match_: 0,
        match_all: 0,
        replace: 0,
        search: 0,
        split: 0,
        unscopables: 0,
    )
    var sh := SecondaryInstallHeap(ctx: ctx, names: names, subspace: r.Subspace())
    try Installer.Run(mut sh, ss, types, r, prop_start)
}
