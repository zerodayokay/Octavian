// Why: shape transitions must be lock-free on read, synchronized per parent on write, and share descriptor tails safely across threads.
// What: ShapeSpace methods LookupTransition, Transition, AddDataProperty, AddAccessorProperty, ChildCount, FreeShape, FreeAgentShapes, ReleaseRetiredShapes, LiveSegmentCount, and StoreRetained.
// How: routes private-key transitions through the agent's overlay table first, claims shared descriptor array tails atomically via CAS, and retires freed shape segments cleanly.

import oct_base.bits
import oct_heap.trusted
import oct_platform.vm
import tuning

/// Returns the child of `parent_id` along `e`, or none; lock-free (S11, S14). An edge that names a private cell
/// (a private name, a private key, or a private prototype for EdgeChangeProto) from a cluster parent lives in the
/// agent's overlay, read first (S11, S12); every other edge lives in the parent's own table.
export ShapeSpace.LookupTransition(&self, agent: ?&AgentShapes, parent_id: u32, e: trusted.ShapeEdge, private_cell: bool): ?u32 {
    if private_cell || e.kind == EdgeAddPrivate {
        if ag := agent {
            if hit := ag.FindEdge(OverlayWords(parent_id, e)) {
                return some(hit)
            }
        }
    }
    return self.shapes.FindTransition(parent_id, e)
}

/// Returns the child of `parent_id` along `e`, creating and interning it on a miss (S1, S2, S10, S11, S13).
/// `private_cell` says the edge names a private cell (its key, or its new prototype); a child that names one, or whose
/// parent is agent-local, is agent-local and needs `agent`, its owner (S12). A cluster parent's agent-local child goes
/// in the agent's overlay and never touches the parent's table or descriptors (S11).
export ShapeSpace.Transition(
    &self,
    agent: ?&AgentShapes,
    parent_id: u32,
    e: trusted.ShapeEdge,
    private_cell: bool,
): vm.Error!u32 {
    parent := self.shapes.RefExact(parent_id) else {
        fail vm.RangeError
    }
    prec := parent.Record()
    if (prec.flags & ShapeFlagNoTransitions) != 0 {
        fail vm.RangeError
    }
    names_private := private_cell || e.kind == EdgeAddPrivate
    if hit := self.LookupTransition(agent, parent_id, e, names_private && prec.owner == 0) {
        return hit
    }
    var child := try DeriveChild(&prec, parent_id, e)
    child.owner = try ChildOwner(&prec, agent, names_private)
    if prec.owner == 0 && child.owner != 0 {
        ag := agent else {
            fail vm.RangeError
        }
        return try self.NewOverlayChild(ag, parent_id, &prec, child)
    }
    return try self.NewTableChild(agent, parent_id, &prec, child)
}

/// Adds data property `key` with `attrs` to cluster shape `parent_id` (S11). An agent-local parent's existing child is
/// found too, but making one needs its agent, through Transition (S12).
export ShapeSpace.AddDataProperty(&self, parent_id: u32, key: u32, attrs: u8): vm.Error!u32 {
    return try self.Transition(none, parent_id, trusted.ShapeEdge(kind: EdgeAddData, attrs: attrs, key: u64(key)), false)
}

/// Adds accessor property `key` with `attrs` to cluster shape `parent_id`, as AddDataProperty does (S11, PR2).
export ShapeSpace.AddAccessorProperty(&self, parent_id: u32, key: u32, attrs: u8): vm.Error!u32 {
    return try self.Transition(none, parent_id, trusted.ShapeEdge(kind: EdgeAddAccessor, attrs: attrs | AttrAccessor, key: u64(key)), false)
}

/// Returns the child record of `parent` along `e` with every field but `owner` and `descriptors` set: the edge, the
/// new property count, and the flags, prototype or capacity the edge changes (S10, S11). RangeError for an edge the
/// parent cannot take.
DeriveChild(parent: &trusted.ShapeRecord, parent_id: u32, e: trusted.ShapeEdge): vm.Error!trusted.ShapeRecord {
    var c := *parent
    c.parent = parent_id
    c.transition_kind = e.kind
    c.transition_attrs = e.attrs
    c.transition_key = e.key
    // An add or a change of attributes that gives a descriptor the watched attribute marks the shape (VC6).
    if (e.attrs & AttrWatched) != 0 {
        c.flags = c.flags | ShapeFlagHasWatched
    }
    if IsAddEdge(e.kind) {
        // PN2: a private name is added whatever the extensible flag says.
        if (e.kind != EdgeAddPrivate && (parent.flags & ShapeFlagExtensible) == 0) || e.key > 0xFFFF_FFFF || parent.prop_count == 0xFFFF {
            fail vm.RangeError
        }
        c.prop_count = parent.prop_count +% 1
        if e.kind == EdgeAddPrivate {
            c.flags = c.flags | ShapeFlagHasPrivate
        }
        return c
    }
    if e.kind == EdgeChangeAttrs {
        if parent.prop_count == 0 {
            fail vm.RangeError
        }
    } else if e.kind == EdgePreventExtensions {
        c.flags = c.flags & ~ShapeFlagExtensible
    } else if e.kind == EdgeSeal {
        c.flags = (c.flags & ~ShapeFlagExtensible) | ShapeFlagSealed
    } else if e.kind == EdgeFreeze {
        c.flags = (c.flags & ~ShapeFlagExtensible) | ShapeFlagSealed | ShapeFlagFrozen
    } else if e.kind == EdgeChangeProto {
        c.prototype = e.key
    } else if e.kind == EdgeChangeCapacity && e.key <= u64(MaxInlineCap) {
        c.inline_cap = Trunc[u8](e.key)
    } else if e.kind == EdgeLengthReadOnly && parent.instance_type == InstanceArray {
        c.flags = c.flags | ShapeFlagLengthReadOnly
    } else {
        fail vm.RangeError
    }
    return c
}

/// Returns the child's owner (S12): an agent-local parent's agent, which alone extends its shapes; the agent itself
/// when the edge names a private cell; else 0, a cluster shape.
ChildOwner(parent: &trusted.ShapeRecord, agent: ?&AgentShapes, names_private: bool): vm.Error!u32 {
    if parent.owner == 0 && !names_private {
        return 0
    }
    ag := agent else {
        fail vm.RangeError
    }
    if parent.owner != 0 && parent.owner != ag.Id() {
        fail vm.RangeError
    }
    return ag.Id()
}

/// Capacity of a fresh descriptor array that must hold `n` descriptors.
DescCapFor(n: u32): vm.Error!u32 {
    return bits.NextPowerOfTwoU32(if n < tuning.InitialDescriptorCap { tuning.InitialDescriptorCap } else { n }) else {
        fail OutOfMemory
    }
}

/// Returns the child's descriptor array (S13). An add appends to the parent's array when `share` is set and the parent
/// owns its tail, else copies the parent's first n into a new array and appends there. A change of the last
/// property's attributes copies, so the parent's array is unchanged. Every other edge shares the parent's array when
/// `share` is set, and copies it otherwise: a cluster parent's agent-local child never shares, so neither it nor its
/// own children ever append to, or claim the tail of, the cluster parent's array (S11).
ShapeSpace.ChildDescriptors(&self, parent: &trusted.ShapeRecord, e: trusted.ShapeEdge, share: bool): vm.Error!trusted.DescArray {
    n := u32(parent.prop_count)
    src := parent.descriptors
    if IsAddEdge(e.kind) {
        desc := PackDescriptor(Trunc[u32](e.key), e.attrs, n)
        if share && src.TryAppend(n, desc) {
            src.Retain()
            return src
        }
        copy := try trusted.DescArray.NewCopy(&self.store, try DescCapFor(n +% 1), src, n)
        _ = copy.TryAppend(n, desc)
        return copy
    }
    if e.kind != EdgeChangeAttrs {
        if share || src.IsNone() {
            src.Retain()
            return src
        }
        return try trusted.DescArray.NewCopy(&self.store, try DescCapFor(n), src, n)
    }
    last := src.At(n -% 1)
    copy := try trusted.DescArray.NewCopy(&self.store, try DescCapFor(n), src, n -% 1)
    _ = copy.TryAppend(n -% 1, PackDescriptor(DescriptorKey(last), e.attrs, DescriptorSlot(last)))
    return copy
}

/// Drops an unpublished child's descriptor reference and frees its feedback run if it owned the sole reference.
ShapeSpace.AbortUnpublishedChild(&self, descs: trusted.DescArray, fb_run: u32) {
    if descs.IsNone() {
        return
    }
    desc_cap := descs.Cap()
    if descs.Release(&self.store) && fb_run != NoFeedbackRun {
        self.feedback_bytes.FreeRun(fb_run, desc_cap)
    }
}

/// Creates the child in the parent's own table under the parent's stripe (rank 4, 04 13.3), so writers of one table
/// serialize and a lost race returns the winner's child (S11, S14). AddTransition counts the child with its edge
/// (S18) and fails only before it publishes the edge, so the id is freed only while no reader can hold it (S20).
ShapeSpace.NewTableChild(&self, agent: ?&AgentShapes, parent_id: u32, parent: &trusted.ShapeRecord, child: trusted.ShapeRecord): vm.Error!u32 {
    e := child.Edge()
    var g := self.stripes.Lock(parent_id)
    defer g.Unlock()
    if hit := self.shapes.FindTransition(parent_id, e) {
        return hit
    }
    var rec := child
    rec.descriptors = try self.ChildDescriptors(parent, e, true)
    rec.field_feedback = self.FeedbackRunFor(parent, rec.descriptors) else err {
        self.AbortUnpublishedChild(rec.descriptors, NoFeedbackRun)
        fail err
    }
    ReserveObjectProto(agent, &rec) else err {
        self.AbortUnpublishedChild(rec.descriptors, rec.field_feedback)
        fail err
    }
    id := self.shapes.AllocShape(rec) else err {
        self.AbortUnpublishedChild(rec.descriptors, rec.field_feedback)
        fail err
    }
    self.shapes.AddTransition(&self.store, parent_id, e, id) else err {
        _ = self.shapes.FreeShape(id)
        fail err
    }
    self.Published(agent, id, &rec)
    return id
}

/// Returns how many children `parent_id` has in its own transition table, lock-free, one load past the parent's
/// transitions word (S14, S18's trigger; `trusted.ShapeTable.ChildCount`). An agent's overlay children of a cluster
/// parent are that agent's and are not counted (S11, S12).
export ShapeSpace.ChildCount(&self, parent_id: u32): u32 {
    return self.shapes.ChildCount(parent_id)
}

/// Creates an agent-local child of a cluster parent in the agent's overlay, with its own copy of the parent's
/// descriptors (S11, S12, S13).
ShapeSpace.NewOverlayChild(
    &self,
    agent: &AgentShapes,
    parent_id: u32,
    parent: &trusted.ShapeRecord,
    child: trusted.ShapeRecord,
): vm.Error!u32 {
    e := child.Edge()
    var rec := child
    rec.descriptors = try self.ChildDescriptors(parent, e, false)
    rec.field_feedback = self.FeedbackRunFor(parent, rec.descriptors) else err {
        self.AbortUnpublishedChild(rec.descriptors, NoFeedbackRun)
        fail err
    }
    ReserveObjectProto(some(agent), &rec) else err {
        self.AbortUnpublishedChild(rec.descriptors, rec.field_feedback)
        fail err
    }
    id := self.shapes.AllocShape(rec) else err {
        self.AbortUnpublishedChild(rec.descriptors, rec.field_feedback)
        fail err
    }
    agent.AddEdge(OverlayWords(parent_id, e), id) else err {
        _ = self.shapes.FreeShape(id)
        fail err
    }
    self.Published(some(agent), id, &rec)
    return id
}

/// Frees `shape_id` after unlinking it from the table that leads to it, so no edge names a freed or reused id (S20):
/// a cluster root leaves the root table, any other shape its parent's transitions. Agent roots and overlay children
/// are freed with their agent (S20) and are refused here. The id is reused only after ReleaseRetiredShapes.
export ShapeSpace.FreeShape(&self, shape_id: u32): bool {
    r := self.shapes.RefExact(shape_id) else {
        return false
    }
    rec := r.Record()
    if rec.parent == trusted.InvalidShapeId {
        if rec.owner != 0 {
            return false
        }
        if (rec.flags & ShapeFlagNoTransitions) != 0 && rec.prop_count > 0 {
            return self.shapes.FreeShape(shape_id)
        }
        words := RootKeyOf(&rec).Words()
        // Removed only while the key still names this root (F28): of two racing frees of one root, the loser never
        // removes a newer root interned under the same key between them.
        if !self.roots.CompareAndRemove(words, shape_id) {
            return false
        }
        return self.shapes.FreeShape(shape_id)
    }
    if rec.owner != self.shapes.Get(rec.parent).owner {
        return false
    }
    var g := self.stripes.Lock(rec.parent)
    defer g.Unlock()
    _ = self.shapes.RemoveTransition(rec.parent, rec.Edge(), shape_id)
    return self.shapes.FreeShape(shape_id)
}

/// Frees every live agent-local shape owned by `agent_id` across its segments at agent teardown and releases retired
/// slots so the agent's slot index can never be confused with a later agent's shapes (S12, S20).
export ShapeSpace.FreeAgentShapes(&self, agent_id: u32): u32 {
    if agent_id == 0 {
        return 0
    }
    committed := self.shapes.CommittedLen()
    seg_count := self.shapes.SegmentCount()
    var freed: u32 = 0
    for seg_idx in 0..seg_count {
        seg := seg_idx *% trusted.ShapeSegmentSize
        if seg >= committed {
            break
        }
        owner := self.shapes.SegmentOwner(seg) else {
            // Recycled free segment; later segments may still belong to this agent.
            continue
        }
        if owner == agent_id {
            end := if committed -% seg < trusted.ShapeSegmentSize { committed } else { seg +% trusted.ShapeSegmentSize }
            var id := seg
            for id < end {
                if r := self.shapes.RefExact(id) {
                    if r.Record().owner == agent_id && self.shapes.FreeShape(id) {
                        freed = freed +% 1
                    }
                }
                id = id +% 1
            }
        }
    }
    if freed > 0 {
        _ = self.ReleaseRetiredShapes()
    }
    return freed
}

/// Makes freed ids reusable after the completed epoch or full collection that freed them,
/// recycling empty segments and reclaiming retired descriptor arrays, transition tables, own-key tables, and feedback runs.
export ShapeSpace.ReleaseRetiredShapes(&self): u32 {
    var reclaimer := FeedbackReclaimer(fb: &self.feedback_bytes)
    return self.shapes.ReleaseRetiredShapesWithStore[FeedbackReclaimer](&self.store, mut reclaimer)
}

/// Returns the number of live (currently owned, non-recycled) 1,024-slot shape segments.
export ShapeSpace.LiveSegmentCount(&self): u32 {
    return self.shapes.LiveSegmentCount()
}

/// Returns the shape store's currently retained block and byte counts in cluster allocator charge units.
export ShapeSpace.StoreRetained(&self): trusted.StoreRetained {
    return self.store.Retained()
}
