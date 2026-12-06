// Why: agent-local shapes that hold private keys or object prototypes must act as strong roots for their owning agent's garbage collections.
// What: AgentKeyVisitor, ShapeSpace.VisitAgentKeys, AgentShapes.ObjectProtoCount, ShapeSpace.ObjectProtoAt, ReserveObjectProto, and NoteObjectProto.
// How: scans only the segments owned by agent_id to yield private keys added by agent-local edges and tracks object-prototype roots in creation order.

import oct_heap.trusted
import oct_heap.word
import oct_platform.vm

// S12's strong hold (01 S12, S13; 02 RT1): every private key an agent-local shape's descriptors name is held by the
// shape as a trusted root of its agent, so the agent's collections keep it, and is pinned, so its cage index never
// changes under the shape and the scanner marks it but never rewrites it. The keys are not copied into a list: each
// agent-local shape names its one new key in its own edge, so the shapes themselves are the root set.

/// What VisitAgentKeys hands each key to: RT1's scanner for the agent's full collection, which marks the key.
export interface AgentKeyVisitor {
    /// Visits key `key`, the cage index an agent-local shape's own add edge named.
    Key(mut self, key: u32)
}

/// Visits, once per shape, the key each live agent-local shape of agent `agent_id` added by its own edge (S11). These
/// are all the private keys S12 holds for the agent: a key a shape inherits is its ancestor's own key, and a cluster
/// ancestor's keys are public (S13). A visited key may be public too (an agent-local shape made by a private prototype
/// adds atoms as any shape does); the scanner tells them apart by the key's block (02 H2) and marks only its agent's
/// cells. Reads only the agent's segments (02 C12's per-owner segments of 1024 ids): one owner read per segment, then
/// O(1) per shape of the agent.
export ShapeSpace.VisitAgentKeys[V: AgentKeyVisitor](&self, agent_id: u32, v: mut V) {
    committed := self.shapes.CommittedLen()
    seg_count := self.shapes.SegmentCount()
    for seg_idx in 0..seg_count {
        seg := seg_idx *% trusted.ShapeSegmentSize
        if seg >= committed {
            break
        }
        owner := self.shapes.SegmentOwner(seg) else {
            // Recycled free segment; later segments may still be owned by this agent.
            continue
        }
        if owner == agent_id {
            end := if committed -% seg < trusted.ShapeSegmentSize { committed } else { seg +% trusted.ShapeSegmentSize }
            self.VisitIdKeys[V](agent_id, seg, end, mut *v)
        }
    }
}

/// VisitAgentKeys over the ids `from` to `end` of one of the agent's segments.
ShapeSpace.VisitIdKeys[V: AgentKeyVisitor](&self, agent_id: u32, from: u32, end: u32, v: mut V) {
    var id := from
    for id < end {
        if r := self.shapes.RefExact(id) {
            rec := r.Record()
            if rec.owner == agent_id && IsAddEdge(rec.transition_kind) {
                v.Key(Trunc[u32](rec.transition_key))
            }
        }
        id = id +% 1
    }
}

/// Published agent-local shapes with object prototypes, in creation order.
/// Shape recycling must remove retired entries before reusing these ids.
/// before releasing their ids for reuse.
struct ObjectProtoList {
    addr: u64
    len: u32
    cap: u32
}

/// Number of object-prototype shape records to visit in the full-scope root scan.
export AgentShapes.ObjectProtoCount(&self): u32 {
    return self.object_protos.Load().len
}

/// The immutable prototype field of a live object-prototype shape in this agent, or undefined for a removed shape.
export ShapeSpace.ObjectProtoAt(&self, agent: &AgentShapes, i: u32): word.Value {
    list := agent.object_protos.Load()
    if i < list.len {
        id := Trunc[u32](agent.alloc.ReadU64(list.addr, u64(i) << 3))
        if r := self.shapes.RefExact(id) {
            rec := r.Record()
            if rec.owner == agent.Id() && word.IsObject(rec.prototype) {
                return rec.prototype
            }
        }
    }
    return word.Undefined
}

/// Reserves the entry before a new shape is published, so publication cannot lose its root on OOM.
ReserveObjectProto(agent: ?&AgentShapes, rec: &trusted.ShapeRecord): vm.Error!void {
    if rec.owner == 0 || !word.IsObject(rec.prototype) {
        return
    }
    ag := agent else {
        fail vm.RangeError
    }
    if ag.Id() != rec.owner {
        fail vm.RangeError
    }
    var list := ag.object_protos.Load()
    if list.len < list.cap {
        return
    }
    if list.cap >= 1 << 24 {
        fail OutOfMemory
    }
    cap := if list.cap == 0 { 16 } else { list.cap << 1 }
    addr := try ag.alloc.AllocBytes(u64(cap) << 3, 8)
    for i in 0..Cast[int](list.len) {
        off := Cast[u64](i) << 3
        _ = ag.alloc.WriteU64(addr, off, ag.alloc.ReadU64(list.addr, off))
    }
    if list.addr != 0 {
        _ = ag.alloc.FreeBytes(list.addr, u64(list.cap) << 3, 8)
    }
    list.addr = addr
    list.cap = cap
    ag.object_protos.Store(list)
}

/// Publishes the root slot after the shape was entered in its table. ReserveObjectProto guaranteed space.
NoteObjectProto(agent: ?&AgentShapes, id: u32, rec: &trusted.ShapeRecord) {
    if rec.owner != 0 && word.IsObject(rec.prototype) {
        if ag := agent {
            var list := ag.object_protos.Load()
            _ = ag.alloc.WriteU64(list.addr, u64(list.len) << 3, u64(id))
            list.len = list.len +% 1
            ag.object_protos.Store(list)
        }
    }
}
