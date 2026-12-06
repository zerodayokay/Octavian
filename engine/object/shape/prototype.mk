// Why: objects used as [[Prototype]] need unique non-interned shapes and a churn counter to trigger dictionary mode after repeated layout changes.
// What: EdgeToPrototype, ShapeSpace.PrototypeChurnCount, and ShapeSpace.PrototypeShape.
// How: creates an uninterned ShapeFlagIsPrototype shape sharing its parent's descriptor array and counts subsequent layout transitions up to DictPrototypeLayoutChanges.

import oct_platform.vm
import tuning

/// Edge kind: the object becomes a prototype (VC3). A shape reached by it is in no transition table, so it is unique.
export const EdgeToPrototype: u8 = 12

/// Counts layout transitions received by prototype shape `shape_id` since its `EdgeToPrototype` edge, capped at
/// `tuning.DictPrototypeLayoutChanges`, for the 32nd-layout-change prototype-churn trigger.
export ShapeSpace.PrototypeChurnCount(&self, shape_id: u32): u32 {
    var cur := shape_id
    var count: u32 = 0
    limit := tuning.DictPrototypeLayoutChanges
    for count < limit {
        rec := self.shapes.Get(cur)
        if !rec.IsValid() || (rec.flags & ShapeFlagIsPrototype) == 0 {
            break
        }
        if rec.transition_kind == EdgeToPrototype || rec.transition_kind == EdgeNone || rec.parent == 0 {
            break
        }
        count = count +% 1
        cur = rec.parent
    }
    return count
}

/// Returns the unique shape an object of shape `from_id` takes when it is installed as another object's or shape's
/// `[[Prototype]]`: `from_id`'s record flagged is-prototype-shape, sharing its descriptors
/// and their field-feedback run (S13, S17), reached along EdgeToPrototype and entered in no table, so no other object
/// ever has it and a guard on its id is an exact check of the prototype's own layout. A shape already flagged is the
/// prototype's own: it is returned as is. Its later transitions are unique too, since only this object reaches them
/// from a unique parent. The caller gives the prototype its info and chain cell (`protector.ProtoInfoTable`).
export ShapeSpace.PrototypeShape(&self, agent: ?&AgentShapes, from_id: u32): vm.Error!u32 {
    rec := try self.LiveRecord(from_id)
    if (rec.flags & ShapeFlagNoTransitions) != 0 {
        fail vm.RangeError
    }
    if rec.owner != 0 {
        ag := agent else {
            fail vm.RangeError
        }
        if ag.Id() != rec.owner {
            fail vm.RangeError
        }
    }
    if (rec.flags & ShapeFlagIsPrototype) != 0 {
        return from_id
    }
    var p := rec
    p.flags = rec.flags | ShapeFlagIsPrototype
    p.parent = from_id
    p.transition_kind = EdgeToPrototype
    p.transition_attrs = 0
    p.transition_key = 0
    try ReserveObjectProto(agent, &p)
    id := try self.shapes.AllocShape(p)
    self.Published(agent, id, &p)
    return id
}
