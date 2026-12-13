// Why: ECMA-262 private fields, methods, accessors, and class brands require shape transitions and lookups isolated from public property rules.
// What: PrivateKind, PrivateAttrs, PrivateFault, PrivateFind, PrivateAdd, PrivateEdge, and ShapeSpace methods FindPrivate, CheckPrivateAdd, and AddPrivate.
// How: stores private entries as ordinary shape descriptors keyed by private-name cell indices, keeping them unaffected by seal/freeze and never walking prototypes.

import oct_heap.trusted
import oct_platform.vm

// Private elements at the shape layer (01 PN2 to PN5; S11, S12, S13). A private field or a brand is a descriptor keyed
// by a private name (PN1) with the private attribute, added by an add-private edge, so a private access is the shape
// lookup a named slot takes (S14) and a brand check is one lookup of the brand's key: no side table on the hot path,
// and the IC stubs of PN5 guard the shape id as named ones do. Private names are never inherited, so nothing here
// walks a prototype chain or uses a chain cell (PN5). An exotic object's shape takes private elements like an
// ordinary one and no trap runs (PN4). The value stores, the shape-id write and a dictionary object's private
// elements are the property layer's; these functions read and transition shapes only.

/// Attributes of a private field: writable; never enumerable or configurable, and freeze and seal leave them (PN2,
/// `EffectiveAttrs`).
export const AttrPrivateField: u8 = AttrPrivate | AttrWritable

/// A method is read-only. An accessor uses the same immutable pair as an
/// ordinary descriptor, identifiable on both fast and dictionary objects.
export const AttrPrivateBrand: u8 = AttrPrivate

/// How the private descriptor stores and accesses its value.
export enum PrivateKind {
    Field
    Method
    Accessor
}

/// Attributes used by both the descriptor transition and the property table.
export PrivateAttrs(kind: PrivateKind): u8 {
    return match kind {
        PrivateKind.Field { AttrPrivateField }
        PrivateKind.Method { AttrPrivateBrand }
        PrivateKind.Accessor { AttrPrivate | AttrAccessor }
    }
}

/// Why a private-element step throws its TypeError (PN2, PN3): the status the runtime turns into the exception, as
/// `exotic.GlobalWriteStatus` does for global bindings.
export enum PrivateFault {
    /// The step succeeded.
    None
    /// PrivateFieldAdd or PrivateMethodOrAccessorAdd found the name already present.
    Present
    /// PrivateGet, PrivateSet or a brand check found the name absent.
    Absent
    /// `nonextensible-applies-to-private`: the add met a non-extensible object (PN2, behind the flag).
    NotExtensible
}

/// PrivateElementFind's result on a shape: the element's slot (O7), meaningful when `fault` is None.
export struct PrivateFind {
    /// The slot of the descriptor found.
    export slot: u32
    /// None when found, else Absent.
    export fault: PrivateFault
}

/// A private add's result: the object's new shape and the new element's slot (slot n, S13); on a fault, the shape
/// unchanged.
export struct PrivateAdd {
    /// The shape the object takes.
    export shape: u32
    /// The new element's slot.
    export slot: u32
    /// None when added, else Present or NotExtensible.
    export fault: PrivateFault
}

/// The private descriptor records whether the value is a field, method or accessor.
export PrivateEdge(name: u32, kind: PrivateKind): trusted.ShapeEdge {
    return trusted.ShapeEdge(kind: EdgeAddPrivate, attrs: PrivateAttrs(kind), key: u64(name))
}

// ECMA-262 7.3.26 PrivateElementFind (sec-privateelementfind)
/// PrivateElementFind on shape `shape_id` of a fast object, `name_hash` being the name's key hash (HS1, the symbol
/// cell's word 1): one own-key lookup, from the newest descriptor or through the own-key table (S14). PrivateGet's and
/// PrivateSet's steps 1 and 2 (7.3.30, 7.3.31) throw on Absent; a brand check (PN3) is this lookup of the brand; and
/// `#x in o` (13.10.1) is true exactly when it finds the name. A dictionary object's private elements are in its
/// property dictionary, which the property layer probes.
export ShapeSpace.FindPrivate(&self, shape_id: u32, name: u32, name_hash: u32): PrivateFind {
    // 1. If O.[[PrivateElements]] contains a PrivateElement entry such that entry.[[Key]] is P, then a. Return entry.
    if d := self.LookupProperty(shape_id, name, name_hash) {
        return PrivateFind(slot: d.slot, fault: PrivateFault.None)
    }
    // 2. Return empty.
    return PrivateFind(slot: 0, fault: PrivateFault.Absent)
}

/// The fault of adding `name` to an object of the shape whose slot is `r` and lookup fields `v`: with `proposals` on,
/// NotExtensible when the shape is not extensible; else Present when the name is there (PrivateFieldAdd step 3,
/// PrivateMethodOrAccessorAdd step 4). Reads the record once and allocates nothing.
AddFault(r: trusted.ShapeRef, v: trusted.ShapeLookupView, name: u32, name_hash: u32, proposals: bool): PrivateFault {
    // OCT: `nonextensible-applies-to-private` checks `O.[[Extensible]]` before adding a private element
    // false, throw a TypeError exception" first in PrivateFieldAdd and in the brand's add (test262's
    // `class/subclass/private-class-field-on-nonextensible-return-override.js`). `proposals` is the cluster option the
    // when enabled by `--proposals`. [[Extensible]] is the object's own flag in its shape: no trap runs.
    if proposals && (v.flags & ShapeFlagExtensible) == 0 {
        return PrivateFault.NotExtensible
    }
    if !LookupIn(r, v, name, name_hash).found.IsNone() {
        return PrivateFault.Present
    }
    return PrivateFault.None
}

/// Whether adding `name` to an object of shape `shape_id` throws, decided before any allocation: for a property
/// layer that makes the child itself (S16's fresh transitions) and then stores the value.
export ShapeSpace.CheckPrivateAdd(&self, shape_id: u32, name: u32, name_hash: u32, proposals: bool): PrivateFault {
    r := self.shapes.Ref(shape_id)
    return AddFault(r, r.LookupView(), name, name_hash, proposals)
}

// ECMA-262 7.3.27 PrivateFieldAdd (sec-privatefieldadd)
// ECMA-262 7.3.28 PrivateMethodOrAccessorAdd (sec-privatemethodoraccessoradd)
/// PrivateFieldAdd or PrivateMethodOrAccessorAdd (PN3) on
/// shape `shape_id` of a fast object, for `agent`, which owns the child (S12): the child shape and its slot, or the
/// TypeError's fault with nothing changed. The child is interned (S11): from a cluster shape it is in the agent's
/// overlay and copies the parent's descriptors, from an agent-local one in that shape's own table. The value's store
/// into the slot (a field, method or accessor pair) and the shape-id write are the property layer's.
export ShapeSpace.AddPrivate(
    &self,
    agent: &AgentShapes,
    shape_id: u32,
    name: u32,
    name_hash: u32,
    kind: PrivateKind,
    proposals: bool,
): vm.Error!PrivateAdd {
    // 1. If the host is a web browser, then a. Perform ? HostEnsureCanAddPrivateElement(O).
    // OCT: the host hook is called by the runtime before this step; the object layer has none.
    r := self.shapes.Ref(shape_id)
    v := r.LookupView()
    if (v.flags & ShapeFlagDictionary) != 0 {
        // A dictionary object adds to its property dictionary (S18), never by an edge.
        fail vm.RangeError
    }
    // (The proposal's extensible check, then) 2. Let entry be PrivateElementFind(O, P). 3. If entry is not empty,
    // throw a TypeError exception.
    fault := AddFault(r, v, name, name_hash, proposals)
    if fault != PrivateFault.None {
        return PrivateAdd(shape: shape_id, slot: 0, fault: fault)
    }
    // 4. Append the PrivateElement to O.[[PrivateElements]]: the add-private edge, whose descriptor takes slot n (S13).
    child := try self.Transition(some(agent), shape_id, PrivateEdge(name, kind), true)
    // 5. Return unused.
    return PrivateAdd(shape: child, slot: u32(v.prop_count), fault: PrivateFault.None)
}
