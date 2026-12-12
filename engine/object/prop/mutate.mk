// Why: adding, deleting, reconfiguring, and sealing own properties must maintain fast shapes, overflow stores, and dictionary-mode fallbacks.
// What: AddProperty, DeleteProperty, DefineAttributes, and SetIntegrity.
// How: transitions fast shapes inline or into a pre-allocated overflow store, pops the last-added property on delete when possible before falling back to dictionary mode, and updates integrity flags.

import elements
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import shape

/// Returns the child of object `o`'s shape along `e`, whose key names a private cell when `private_cell` (S12): under
/// the shape stress mode a fresh shape (S16's slow-path branch, read only here, on the runtime's path), else the
/// interned one (S11).
ChildShape(
    h: &elements.ObjectHeap,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    o: &ObjectView,
    e: trusted.ShapeEdge,
    private_cell: bool,
): vm.Error!u32 {
    if shape.ShapeStress(h.Cx().stress) {
        return try ss.FreshTransition(agent, o.shape_id, e, private_cell)
    }
    return try ss.Transition(agent, o.shape_id, e, private_cell)
}

/// Adds own property `key` with `value` and `attrs` to object `obj`, which has no such property and is extensible
/// (the caller checked both, S10): the storage half of ValidateAndApplyPropertyDescriptor's step 2 (ECMA-262 10.1.6.3,
/// esid sec-validateandapplypropertydescriptor). A fast object transitions (S11) and stores the value in slot n (O7);
/// one whose chain would grow past S18's limit goes to dictionary mode first; a dictionary object adds to its property
/// dictionary (S7: the version changes). Returns 0 when it added, or, with nothing changed, the capacity a fast
/// object's overflow store must grow to first: the caller allocates it with `AllocOverflow` while `obj` and
/// `value` wait in its rooted cells, installs it with InstallOverflow, and calls again with them read back.
/// OCT: the dictionary paths (`ToDictionaryMode`, `TablePut`'s growth) require `obj` and `value` rooted across
/// internal multi-step allocations.
export AddProperty[K: KeySource](
    h: mut elements.ObjectHeap,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    keys: &K,
    obj: u32,
    key: PropKey,
    value: word.Value,
    attrs: u8,
): vm.Error!u32 {
    val_r := elements.PushWordRoot(h.root_scope, value)
    defer val_r.Pop()
    o := ViewObject(&*h, ss, obj)
    var dictionary := o.IsDictionary()
    // Dictionary triggers: chain length, parent's live child count (65th child), and prototype layout churn (32nd change).
    if !dictionary {
        var children := ss.ChildCount(o.shape_id)
        // Fresh S16 transitions skip the lookup table. They still consume
        // shape ids and must participate in the S18 dictionary threshold.
        if shape.ShapeStress(h.Cx().stress) {
            children = children +% ss.Table().FreshChildCount(o.shape_id)
        }
        proto_changes := if (o.rec.flags & shape.ShapeFlagIsPrototype) != 0 { ss.PrototypeChurnCount(o.shape_id) } else { u32(0) }
        if shape.AddTrigger(&o.rec, children, proto_changes) != shape.DictionaryTrigger.None {
            try ToDictionaryMode[K](h, ss, agent, keys, obj)
            dictionary = true
        }
    }
    if dictionary {
        _ = try elements.TablePut(h, &DictTable(obj, OverflowOf(&*h, obj)), key.word, key.hash, val_r.Get(), attrs, false)
        return 0
    }
    // Slot n of the child: an add edge keeps the parent's inline capacity and internal words (S11's DeriveChild), so
    // the parent's view addresses it, with no read of the child's record. A slot past the overflow store's capacity
    // is the caller's allocation, asked for before anything changes.
    slot := u32(o.rec.prop_count)
    if slot >= u32(o.rec.inline_cap) {
        if cap := OverflowGrowth(&*h, obj, slot -% u32(o.rec.inline_cap) +% 1) {
            return cap
        }
    }
    kind := if (attrs & shape.AttrAccessor) != 0 { shape.EdgeAddAccessor } else { shape.EdgeAddData }
    child := try ChildShape(&*h, ss, agent, &o, trusted.ShapeEdge(kind: kind, attrs: attrs, key: u64(key.Index())), key.private_cell)
    // The value is in its slot before the shape that names the slot is published (O2's release store of the id).
    if !StoreSlot(h, &o, slot, val_r.Get()) || !h.SetShapeId(obj, child) {
        fail vm.RangeError
    }
    return 0
}

/// Deletes own property `key` of object `obj`: the storage half of OrdinaryDelete (ECMA-262 10.1.10.1, esid
/// sec-ordinarydelete). S6: deleting the most recently added property, when its add is the shape's own edge, moves the
/// object back along that edge; any other delete sends it to dictionary mode first (S18). A shape whose own edge is
/// something else (an integrity edge after the add, say) does not step back, since its parent would drop that edge.
export DeleteProperty[K: KeySource](
    h: mut elements.ObjectHeap,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    keys: &K,
    obj: u32,
    key: PropKey,
): vm.Error!bool {
    o := ViewObject(&*h, ss, obj)
    if o.IsDictionary() {
        return try RemoveFromDictionary(h, &o, key)
    }
    // 1. Let desc be ? O.[[GetOwnProperty]](P). 2. If desc is undefined, return true.
    d := o.Lookup[K](ss, CellsOf(&*h), keys, key) else {
        return true
    }
    // 3. If desc.[[Configurable]] is true (the shape's integrity level applied, S10), then
    if (d.attrs & shape.AttrConfigurable) == 0 {
        // 4. Return false.
        return false
    }
    // 3.a. Remove the own property with name P from O.
    if shape.IsAddEdge(o.rec.transition_kind) && o.rec.transition_key == u64(key.Index()) {
        if !StoreSlot(h, &o, d.slot, word.Undefined) || !h.SetShapeId(obj, o.rec.parent) {
            fail vm.RangeError
        }
        return true
    }
    try ToDictionaryMode[K](h, ss, agent, keys, obj)
    return try RemoveFromDictionary(h, &o, key)
}

/// Removes `key` from the property dictionary of object `o`, which is in dictionary mode now, its entry's attributes
/// read under `o`'s shape flags (S10; entering dictionary mode keeps them); false when it is non-configurable.
RemoveFromDictionary(h: mut elements.ObjectHeap, o: &ObjectView, key: PropKey): vm.Error!bool {
    r := DictTable(o.obj, OverflowOf(&*h, o.obj))
    return (try elements.TableRemove(h, &r, key.word, key.hash, o.rec.flags)) != elements.RemoveResult.Refused
}

/// Gives object `obj`'s existing own property `key` attributes `attrs` and value `value` (the caller validated the
/// change: ValidateAndApplyPropertyDescriptor's step 6, ECMA-262 10.1.6.3). The last-added property changes by an
/// attribute transition (S11); any other goes to dictionary mode first (S18), where the version changes (S7). Returns
/// false when the object has no such property.
export DefineAttributes[K: KeySource](
    h: mut elements.ObjectHeap,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    keys: &K,
    obj: u32,
    key: PropKey,
    value: word.Value,
    attrs: u8,
): vm.Error!bool {
    val_r := elements.PushWordRoot(h.root_scope, value)
    defer val_r.Pop()
    o := ViewObject(&*h, ss, obj)
    if !o.IsDictionary() {
        d := o.Lookup[K](ss, CellsOf(&*h), keys, key) else {
            return false
        }
        if d.attrs == attrs {
            // Unchanged attributes: the layout stays, only the value is stored.
            if !StoreSlot(h, &o, d.slot, val_r.Get()) {
                fail vm.RangeError
            }
            return true
        }
        if d.slot +% 1 == u32(o.rec.prop_count) {
            proto_churn := (o.rec.flags & shape.ShapeFlagIsPrototype) != 0 && shape.PrototypeTrigger(&o.rec, ss.PrototypeChurnCount(o.shape_id)) != shape.DictionaryTrigger.None
            if !proto_churn {
                // An attribute edge keeps the slots where they are (DeriveChild), so the parent's view addresses them.
                child := try ChildShape(&*h, ss, agent, &o, trusted.ShapeEdge(kind: shape.EdgeChangeAttrs, attrs: attrs, key: 0), false)
                if !StoreSlot(h, &o, d.slot, val_r.Get()) || !h.SetShapeId(obj, child) {
                    fail vm.RangeError
                }
                return true
            }
        }
        try ToDictionaryMode[K](h, ss, agent, keys, obj)
    }
    r := DictTable(obj, OverflowOf(&*h, obj))
    return try elements.TableUpdate(h, &r, key.word, key.hash, val_r.Get(), some(attrs))
}

/// Applies integrity edge `kind` (EdgePreventExtensions, EdgeSeal or EdgeFreeze) to object `obj` (S10: integrity
/// levels are shape flags, so `Object.preventExtensions`, `Object.seal` and `Object.freeze` are transitions, and a
/// shape guard also guards them). A fast object transitions (S11); a dictionary object takes the dictionary shape with
/// the new flags, and its entries read with them applied (EffectiveAttrs).
export SetIntegrity(h: mut elements.ObjectHeap, ss: &shape.ShapeSpace, agent: ?&shape.AgentShapes, obj: u32, kind: u8): vm.Error!void {
    o := ViewObject(&*h, ss, obj)
    if shape.IntegrityHolds(o.rec.flags, kind) {
        return
    }
    child := if o.IsDictionary() {
        try ss.DictionaryIntegrityShape(agent, o.shape_id, kind)
    } else {
        try ChildShape(&*h, ss, agent, &o, trusted.ShapeEdge(kind: kind, attrs: 0, key: 0), false)
    }
    if child != o.shape_id && !h.SetShapeId(obj, child) {
        fail vm.RangeError
    }
}
