import oct_heap.trusted
import oct_platform.vm
import tuning

/// Edge kind: the object enters dictionary mode; the key is the dictionary shape's flags (S11, S18). Such an edge
/// leaves the object's root shape, so a dictionary shape is interned for (instance type, prototype, inline capacity,
/// internal words, realm subspace) and its flags: the capacity and internal words fix the cell's size (O1), and the
/// flags carry the integrity level over (S10).
export const EdgeToDictionary: u8 = 10

/// Why an object enters dictionary mode (S18), or None.
export enum DictionaryTrigger {
    /// The object stays fast.
    None
    /// A property other than the last is deleted (S6).
    DeleteNotLast
    /// Its chain would exceed `tuning.DictMaxChainProperties` properties.
    ChainTooLong
    /// The shape it transitions from would get its 65th child.
    TooManyChildren
    /// `Object.defineProperty` changes the attributes of a property other than the last.
    AttributesNotLast
    /// It is a prototype receiving its 32nd layout change.
    PrototypeChurn
}

/// Extended fast-shape transition chain ceiling for prototype objects (`ShapeFlagIsPrototype` or newly-materialized
/// constructor/class `.prototype` objects whose property 0 carries the ECMA-262 `constructor` attribute pattern
/// `AttrWritable | AttrConfigurable`; ). Keeps large real-world prototypes (e.g. Acorn's 272-method
/// `Parser.prototype`) in fast shapes for inline-cached property/method loads.
export const DictMaxProtoChainProperties: u16 = 512

/// True when `rec` is an explicit prototype (`ShapeFlagIsPrototype`) or a constructor/class `.prototype` object whose
/// property 0 has the non-enumerable `constructor` attributes (`AttrWritable | AttrConfigurable`, ECMA-262 10.2.5 /
/// 15.7.14) before its first instance marks `ShapeFlagIsPrototype` .
export IsPrototypeLikeShape(rec: &trusted.ShapeRecord): bool {
    if (rec.flags & ShapeFlagIsPrototype) != 0 {
        return true
    }
    if rec.prop_count > 0 && !rec.descriptors.IsNone() {
        return DescriptorAttrs(rec.descriptors.At(0)) == (AttrWritable | AttrConfigurable)
    }
    return false
}

/// S18's triggers for adding a property to an object of shape `rec`: the chain's length, the parent's child count
/// (`children`, the edges it already has), and for a prototype the layout changes it has received.
export AddTrigger(rec: &trusted.ShapeRecord, children: u32, proto_changes: u32): DictionaryTrigger {
    max_props := if IsPrototypeLikeShape(rec) { DictMaxProtoChainProperties } else { tuning.DictMaxChainProperties }
    if rec.prop_count >= max_props {
        return DictionaryTrigger.ChainTooLong
    }
    if children >= tuning.DictMaxChildren {
        return DictionaryTrigger.TooManyChildren
    }
    return PrototypeTrigger(rec, proto_changes)
}

/// S18's trigger for any layout change of a prototype: its 32nd change sends it to dictionary mode.
export PrototypeTrigger(rec: &trusted.ShapeRecord, proto_changes: u32): DictionaryTrigger {
    if (rec.flags & ShapeFlagIsPrototype) != 0 && proto_changes +% 1 >= tuning.DictPrototypeLayoutChanges {
        return DictionaryTrigger.PrototypeChurn
    }
    return DictionaryTrigger.None
}

/// Returns the dictionary shape for an object of shape `from_id` (S18, S10): flagged dictionary, no descriptors, the
/// same instance type, prototype, inline capacity, internal words, realm subspace and flags. Every such object shares
/// it (interned as an EdgeToDictionary child of its root shape), except a prototype, which gets a unique one of its own
/// so VC3's exact guard on a prototype's shape id still holds.
export ShapeSpace.DictionaryShape(&self, agent: ?&AgentShapes, from_id: u32): vm.Error!u32 {
    rec := try self.LiveRecord(from_id)
    if (rec.flags & ShapeFlagNoTransitions) != 0 {
        fail vm.RangeError
    }
    return try self.FlaggedDictionaryShape(agent, &rec, rec.flags)
}

/// Returns the dictionary shape an object of shape `from_id` takes after flag edge `kind` (EdgePreventExtensions,
/// EdgeSeal, EdgeFreeze, or an array's EdgeLengthReadOnly): the flags DeriveChild gives that edge, on a dictionary
/// shape (S10: integrity levels are shape flags in dictionary mode too; E10: so is the read-only length), shared per
/// root and flags as every dictionary shape is (S18).
export ShapeSpace.DictionaryIntegrityShape(&self, agent: ?&AgentShapes, from_id: u32, kind: u8): vm.Error!u32 {
    if kind != EdgePreventExtensions && kind != EdgeSeal && kind != EdgeFreeze && kind != EdgeLengthReadOnly {
        fail vm.RangeError
    }
    rec := try self.LiveRecord(from_id)
    if (rec.flags & ShapeFlagNoTransitions) != 0 {
        fail vm.RangeError
    }
    derived := try DeriveChild(&rec, from_id, trusted.ShapeEdge(kind: kind, attrs: 0, key: 0))
    if derived.flags == rec.flags {
        return from_id
    }
    return try self.FlaggedDictionaryShape(agent, &rec, derived.flags)
}

/// Returns true when shape flags `flags` already hold what integrity edge `kind` sets (S10), so the edge would change
/// nothing.
export IntegrityHolds(flags: u16, kind: u8): bool {
    if (flags & ShapeFlagExtensible) != 0 {
        return false
    }
    if kind == EdgeSeal {
        return (flags & ShapeFlagSealed) != 0
    }
    return kind != EdgeFreeze || (flags & ShapeFlagFrozen) != 0
}

/// The record of live shape `id`, read once; RangeError for a freed or invalid id (S20).
ShapeSpace.LiveRecord(&self, id: u32): vm.Error!trusted.ShapeRecord {
    r := self.shapes.RefExact(id) else {
        fail vm.RangeError
    }
    return r.Record()
}

/// The dictionary shape with `flags` for objects of the live shape whose record is `rec` (see DictionaryShape).
ShapeSpace.FlaggedDictionaryShape(&self, agent: ?&AgentShapes, rec: &trusted.ShapeRecord, flags: u16): vm.Error!u32 {
    dict_flags := flags | ShapeFlagDictionary
    root_id := try self.GetOrCreateRootShape(agent, RootKeyOf(rec))
    root := self.shapes.Get(root_id)
    if (rec.flags & ShapeFlagIsPrototype) != 0 {
        // A child of the root that no table names: unique, and its chain is the root's (S13's walk).
        unique := DictionaryRecord(&root, root_id, dict_flags)
        try ReserveObjectProto(agent, &unique)
        id := try self.shapes.AllocShape(unique)
        self.Published(agent, id, &unique)
        return id
    }
    e := trusted.ShapeEdge(kind: EdgeToDictionary, attrs: 0, key: u64(dict_flags))
    if hit := self.shapes.FindTransition(root_id, e) {
        return hit
    }
    return try self.NewTableChild(agent, root_id, &root, DictionaryRecord(&root, root_id, dict_flags))
}

/// The record of a dictionary shape with flags `flags`, reached from `parent` (`parent_id`) along EdgeToDictionary.
DictionaryRecord(parent: &trusted.ShapeRecord, parent_id: u32, flags: u16): trusted.ShapeRecord {
    var c := *parent
    c.flags = flags
    c.prop_count = 0
    c.parent = parent_id
    c.transition_kind = EdgeToDictionary
    c.transition_attrs = 0
    c.transition_key = u64(flags)
    c.descriptors = trusted.NoDescArray
    c.field_feedback = NoFeedbackRun
    return c
}
