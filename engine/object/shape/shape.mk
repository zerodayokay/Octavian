// Why: the engine's hidden-class model encodes instance types, integrity/callability flags, property attributes, slot resolution, and agent-local overlay tables.
// What: instance-type re-exports, ShapeFlag* constants, Attr* constants, Edge* constants, PropertyDescriptor, SlotLocation, ResolveSlot, RootShapeKey, MakeRootShapeKey, AgentShapes, and Layer.
// How: packs descriptors into u64s, resolves slots to inline offsets or overflow indices, and separates cluster-shared shapes from per-agent shapes in AgentShapes.

import cell
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_platform.vm
import tuning

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cell.Layer() + trusted.Layer() + tuning.Layer() + cx.Layer() + halo.Layer()
}

/// Re-exported instance type: ordinary object.
export const InstanceOrdinary: u16 = cell.InstanceOrdinary

/// Re-exported instance type: Array.
export const InstanceArray: u16 = cell.InstanceArray

/// Re-exported instance type: ordinary function.
export const InstanceFunction: u16 = cell.InstanceFunction

/// Re-exported instance type: SharedStruct.
export const InstanceSharedStruct: u16 = cell.InstanceSharedStruct

/// Instance type: SharedArray.
export const InstanceSharedArray: u16 = 50

/// Instance type: Atomics.Mutex.
export const InstanceMutex: u16 = 51

/// Instance type: Atomics.Condition.
export const InstanceCondition: u16 = 52

/// Fixed internal words for SharedStruct (64-bit lock word + 32-bit identity hash word).
export const SharedStructFixedInternalWords: u8 = 2

/// Fixed internal words for SharedArray (lock word + identity hash word + length word).
export const SharedArrayFixedInternalWords: u8 = 3

/// Fixed internal words for Atomics.Mutex (lock word + identity hash word).
export const MutexFixedInternalWords: u8 = 2

/// Fixed internal words for Atomics.Condition (lock word + identity hash word + sequence word).
export const ConditionFixedInternalWords: u8 = 3

/// Returns true for shared immutable types (cluster-shared, never transition).
export IsSharedImmutableType(t: u16): bool {
    return t == InstanceSharedStruct || t == InstanceSharedArray || t == InstanceMutex || t == InstanceCondition
}

/// Maximum inline property slot capacity per object shape.
export const MaxInlineCap: u8 = tuning.MaxInlineCap

/// Shape flag: the object is extensible.
export const ShapeFlagExtensible: u16 = 1 << 0

/// Shape flag: sealed (S10).
export const ShapeFlagSealed: u16 = 1 << 1

/// Shape flag: frozen (S10).
export const ShapeFlagFrozen: u16 = 1 << 2

/// Shape flag: the object is in dictionary mode (S18).
export const ShapeFlagDictionary: u16 = 1 << 3

/// Shape flag: the object is a prototype (VC3).
export const ShapeFlagIsPrototype: u16 = 1 << 4

/// Shape flag: a private name is among the keys (PN2).
export const ShapeFlagHasPrivate: u16 = 1 << 5

/// Shape flag: a descriptor is watched (S11, VC6).
export const ShapeFlagHasWatched: u16 = 1 << 6

/// Shape flag: the object has `[[Call]]` (3.1).
export const ShapeFlagCallable: u16 = 1 << 7

/// Shape flag: the object has `[[Construct]]` (3.1).
export const ShapeFlagConstructor: u16 = 1 << 8

/// Shape flag: integer-indexed exotic, the typed arrays (EX6).
export const ShapeFlagIntegerIndexed: u16 = 1 << 9

/// Shape flag: exotic get, so no plain shape-keyed property IC (PR4).
export const ShapeFlagExoticGet: u16 = 1 << 10

/// Shape flag: made under the shape stress mode (S16).
export const ShapeFlagUnstable: u16 = 1 << 11

/// Shape flag: `[[IsHTMLDDA]]` (S10).
export const ShapeFlagIsHtmlDda: u16 = 1 << 12

/// Shape flag: an array's `length` is non-writable (E10: its attribute lives in the shape, so a length store guarded
/// on the shape id needs no attribute load). A frozen array's length is non-writable whatever this flag says (S10).
export const ShapeFlagLengthReadOnly: u16 = 1 << 13

/// Shape flag: cluster-shared immutable declaration shape that never transitions.
export const ShapeFlagNoTransitions: u16 = 1 << 14

/// Shape flag: immutable prototype exotic object (`%Object.prototype%`, ECMA-262 10.4.7).
export const ShapeFlagImmutableProto: u16 = 1 << 15

/// Property attribute: writable.
export const AttrWritable: u8 = 1 << 0

/// Property attribute: enumerable (S13).
export const AttrEnumerable: u8 = 1 << 1

/// Property attribute: configurable (S13).
export const AttrConfigurable: u8 = 1 << 2

/// Property attribute: an accessor property (S13, PR2).
export const AttrAccessor: u8 = 1 << 3

/// Property attribute: watched by a protector (S11, VC6).
export const AttrWatched: u8 = 1 << 4

/// Property attribute: the key is a private name (PN2).
export const AttrPrivate: u8 = 1 << 5

/// Attributes of an ordinary data property: writable, enumerable, configurable.
export const AttrDefaultData: u8 = AttrWritable | AttrEnumerable | AttrConfigurable

/// Edge kind of a root shape, which has no parent (S11).
export const EdgeNone: u8 = 0

/// Edge kind: add a data property (S11).
export const EdgeAddData: u8 = 1

/// Edge kind: add an accessor property (S11).
export const EdgeAddAccessor: u8 = 2

/// Edge kind: add a private name (S11, PN2).
export const EdgeAddPrivate: u8 = 3

/// Edge kind: change the attributes of the last-added property (S11).
export const EdgeChangeAttrs: u8 = 4

/// Edge kind: `prevent-extensions` (S10, S11).
export const EdgePreventExtensions: u8 = 5

/// Edge kind: `seal` (S10, S11).
export const EdgeSeal: u8 = 6

/// Edge kind: `freeze` (S10, S11).
export const EdgeFreeze: u8 = 7

/// Edge kind: change the prototype; the key is the new prototype word (S11).
export const EdgeChangeProto: u8 = 8

/// Edge kind: migrate to a larger inline capacity; the key is the new capacity (S11, S19).
export const EdgeChangeCapacity: u8 = 9

/// Edge kind: an array's `length` becomes non-writable (E10; ArraySetLength steps 18.b.ii and 19); no key. Kind 10 is
/// `EdgeToDictionary` (dictionary.mk).
export const EdgeLengthReadOnly: u8 = 11

/// True when an array of shape flags `flags` has a writable `length` (E10, S10).
export LengthWritable(flags: u16): bool {
    return (flags & (ShapeFlagLengthReadOnly | ShapeFlagFrozen)) == 0
}

/// Returns true for the kinds that add a property and so a descriptor.
export IsAddEdge(kind: u8): bool {
    return kind == EdgeAddData || kind == EdgeAddAccessor || kind == EdgeAddPrivate
}

/// Packs an 8-byte S13 descriptor: key (32 bits), attributes (8 bits), slot (24 bits).
export PackDescriptor(key: u32, attrs: u8, slot: u32): u64 {
    return u64(key) | (u64(attrs) << 32) | (u64(slot & 0x00FF_FFFF) << 40)
}

/// Returns a descriptor's key.
export DescriptorKey(desc: u64): u32 {
    return Trunc[u32](desc)
}

/// Returns a descriptor's attributes.
export DescriptorAttrs(desc: u64): u8 {
    return Trunc[u8](desc >> 32)
}

/// Returns a descriptor's slot number (O7).
export DescriptorSlot(desc: u64): u32 {
    return Trunc[u32](desc >> 40) & 0x00FF_FFFF
}

/// An own property found in a shape.
export struct PropertyDescriptor {
    /// The key's cage index (an atom, a symbol or a private name).
    export key: u32
    /// Attributes, with the shape's integrity level applied (S10).
    export attrs: u8
    /// The slot number, global per object (O7).
    export slot: u32
}

/// Returns `attrs` as an object of a shape with `flags` has them: sealed and frozen shapes clear configurable, and
/// frozen ones writable on data properties (S10: integrity levels are shape flags, so the descriptors stay shared).
/// A private field keeps its attributes: freeze and seal skip private names (PN2).
export EffectiveAttrs(flags: u16, attrs: u8): u8 {
    if (attrs & AttrPrivate) != 0 {
        return attrs
    }
    var a := attrs
    if (flags & (ShapeFlagSealed | ShapeFlagFrozen)) != 0 {
        a = a & ~AttrConfigurable
    }
    if (flags & ShapeFlagFrozen) != 0 && (a & AttrAccessor) == 0 {
        a = a & ~AttrWritable
    }
    return a
}

/// Where a property slot lives.
export struct SlotLocation {
    /// True when the slot is inline (`slot < inline capacity`).
    export is_inline: bool
    /// Byte offset from the cell start when inline: `16 + 8 * (internal words + slot)`.
    export inline_byte_offset: u64
    /// Index into the overflow store otherwise: `slot - inline capacity`.
    export overflow_slot_index: u32
}

/// Resolves slot `slot` of an object of shape `rec` to an inline offset or an overflow index (O7).
export ResolveSlot(rec: &trusted.ShapeRecord, slot: u32): SlotLocation {
    return ResolveLayoutSlot(u32(rec.internal_words), u32(rec.inline_cap), slot)
}

/// Resolve an already checked slot when only the object's layout is needed.
export ResolveLayoutSlot(internal_words: u32, cap: u32, slot: u32): SlotLocation {
    if slot < cap {
        return SlotLocation(
            is_inline: true,
            inline_byte_offset: cell.InlineSlotOffset(internal_words, slot),
            overflow_slot_index: 0,
        )
    }
    return SlotLocation(is_inline: false, inline_byte_offset: 0, overflow_slot_index: slot -% cap)
}

/// A root shape's key: instance type, prototype, inline capacity, internal words (the
/// capture count of a function type included, CL1), realm subspace, the owner whose table holds it, for a bound
/// function or a Proxy whether its target is a constructor, which decides its `[[Construct]]`, and
/// whether its objects have `[[IsHTMLDDA]]`, which no edge sets or clears.
export struct RootShapeKey {
    export instance_type: u16
    export inline_cap: u8
    export internal_words: u8
    export realm_subspace: u16
    export owner: u32
    export prototype: u64
    export target_constructs: bool
    export target_callable: bool
    export html_dda: bool
    export immutable_proto: bool
}

/// Returns true for the instance types whose `[[Construct]]` follows their target's (a root-key bit):
/// the bound function (ECMA-262 BoundFunctionCreate, esid sec-boundfunctioncreate, step 5) and the Proxy (ProxyCreate,
/// esid sec-proxycreate, step 7.b).
export ConstructsByTarget(t: u16): bool {
    return t == cell.InstanceBoundFunction || t == cell.InstanceProxy
}

/// `self` for an object whose target is a constructor; refused by GetOrCreateRootShape unless the
/// instance type is one of ConstructsByTarget's.
export RootShapeKey.WithConstructorTarget(&self): RootShapeKey {
    var k := *self
    k.target_constructs = true
    return k
}

/// `self` for a Proxy whose target is callable but not a constructor (ECMA-262 10.5.15 ProxyCreate step 7.a).
/// Refused by GetOrCreateRootShape unless `instance_type == cell.InstanceProxy`.
export RootShapeKey.WithCallableTarget(&self): RootShapeKey {
    var k := *self
    k.target_callable = true
    return k
}

/// `self` for the objects of a native class with the `is_htmldda` option: its root, and every shape reached
/// from it, has the is-htmldda flag (S10). Making the agent's first such object is what breaks `protector.NoHtmlDdaCell`.
export RootShapeKey.WithHtmlDda(&self): RootShapeKey {
    var k := *self
    k.html_dda = true
    return k
}

/// True when shape flags `flags` mark an `[[IsHTMLDDA]]` object (S10, ECMA-262 B.3.6): its `typeof` is "undefined",
/// `ToBoolean` gives false, and it is loosely equal to `undefined` and `null`.
export IsHtmlDda(flags: u16): bool {
    return (flags & ShapeFlagIsHtmlDda) != 0
}

/// `self` for an immutable prototype exotic object (`%Object.prototype%`, ECMA-262 10.4.7).
export RootShapeKey.WithImmutableProto(&self): RootShapeKey {
    var k := *self
    k.immutable_proto = true
    return k
}

/// True when shape flags `flags` mark an immutable prototype exotic object (ECMA-262 10.4.7).
export IsImmutableProto(flags: u16): bool {
    return (flags & ShapeFlagImmutableProto) != 0
}

/// The root key of `rec`'s current fields: its own root's key for a root, and for any other shape the
/// key of the root its fields would have now, an `EdgeChangeProto` or `EdgeChangeCapacity` included, which is the root
/// S18's dictionary shape hangs off. The target bits come from the callable/constructor flags, which no edge sets or clears.
RootKeyOf(rec: &trusted.ShapeRecord): RootShapeKey {
    return RootShapeKey(
        instance_type: rec.instance_type,
        inline_cap: rec.inline_cap,
        internal_words: rec.internal_words,
        realm_subspace: rec.realm_subspace,
        owner: rec.owner,
        prototype: rec.prototype,
        target_constructs: ConstructsByTarget(rec.instance_type) && (rec.flags & ShapeFlagConstructor) != 0,
        target_callable: rec.instance_type == cell.InstanceProxy && (rec.flags & ShapeFlagCallable) != 0 && (rec.flags & ShapeFlagConstructor) == 0,
        html_dda: IsHtmlDda(rec.flags),
        immutable_proto: IsImmutableProto(rec.flags),
    )
}

/// Builds a root-shape key (S9). An object prototype must already be public or pinned by the caller (S12).
/// A key derived from a published shape inherits its prototype's stable index.
export MakeRootShapeKey(
    instance_type: u16,
    prototype: u64,
    inline_cap: u8,
    internal_words: u8,
    realm_subspace: u16,
    owner: u32,
): RootShapeKey {
    return RootShapeKey(
        instance_type: instance_type,
        inline_cap: inline_cap,
        internal_words: internal_words,
        realm_subspace: realm_subspace,
        owner: owner,
        prototype: prototype,
        target_constructs: false,
        target_callable: false,
        html_dda: false,
        immutable_proto: false,
    )
}

/// Bit of a root key's layout word holding `target_constructs`, above the 48 bits of the other layout fields.
const RootWordTargetConstructs: u64 = 1 << 48

/// Bit of a root key's layout word holding `html_dda`.
const RootWordHtmlDda: u64 = 1 << 49

/// Bit of a root key's layout word holding `target_callable` (callable non-constructor Proxy, `O07B`).
const RootWordTargetCallable: u64 = 1 << 50

/// Bit of a root key's layout word holding `immutable_proto` (`ECMA-262 10.4.7`).
const RootWordImmutableProto: u64 = 1 << 51

/// A root key as the two words its table compares; the owner selects the table, so it is not one of them.
struct RootWords {
    layout: u64
    prototype: u64
}

RootShapeKey.Words(&self): RootWords {
    var layout := u64(self.instance_type) | (u64(self.inline_cap) << 16) | (u64(self.internal_words) << 24) | (u64(self.realm_subspace) << 32)
    if self.target_constructs {
        layout = layout | RootWordTargetConstructs
    }
    if self.target_callable {
        layout = layout | RootWordTargetCallable
    }
    if self.html_dda {
        layout = layout | RootWordHtmlDda
    }
    if self.immutable_proto {
        layout = layout | RootWordImmutableProto
    }
    return RootWords(layout: layout, prototype: self.prototype)
}

HashRootWords(k: RootWords): u64 {
    return trusted.Mix64(k.layout ^ trusted.Mix64(k.prototype))
}

EqRootWords(a: RootWords, b: RootWords): bool {
    return a.layout == b.layout && a.prototype == b.prototype
}

/// The edge key an agent's overlay files an edge from a cluster parent under (S11).
OverlayWords(parent_id: u32, e: trusted.ShapeEdge): RootWords {
    return RootWords(layout: u64(parent_id) | (u64(e.kind) << 32) | (u64(e.attrs) << 40), prototype: e.key)
}

/// An agent's shape state: its slot index, and its root-shape table and transition overlay, whose trusted addresses
/// it keeps current in the agent's object-state record.
export linear view struct AgentShapes {
    maps: trusted.AgentShapeMaps
    alloc: &trusted.AgentTrustedAlloc
    object_protos: Cell[ObjectProtoList]
    state: &halo.AgentObjectState
}

/// Creates agent `agent_id`'s shape state over its trusted allocator and object-state record (agent ids are never 0).
export AgentShapes.New(
    alloc: &trusted.AgentTrustedAlloc,
    state: &halo.AgentObjectState,
    agent_id: u32,
): vm.Error!AgentShapes from alloc, state {
    if agent_id == 0 {
        fail vm.RangeError
    }
    return AgentShapes(
        maps: trusted.AgentShapeMaps.New(alloc, agent_id),
        alloc: alloc,
        object_protos: Cell[ObjectProtoList].New(ObjectProtoList(addr: 0, len: 0, cap: 0)),
        state: state,
    )
}

/// Creates shape state bound directly to `agent_cx.agent_id` (`A-07`, `S12`).
export AgentShapes.NewFromCx(
    alloc: &trusted.AgentTrustedAlloc,
    state: &halo.AgentObjectState,
    agent_cx: &cx.Cx,
): vm.Error!AgentShapes from alloc, state {
    return try AgentShapes.New(alloc, state, agent_cx.agent_id)
}

/// Returns the agent's slot index, the owner of its agent-local shapes (S12).
export AgentShapes.Id(&self): u32 {
    return self.maps.AgentId()
}

/// Returns true iff this shape state's owner equals `agent_cx.agent_id` (`A-07`, `S12`).
export AgentShapes.MatchesCx(&self, agent_cx: &cx.Cx): bool {
    return self.maps.AgentId() == agent_cx.agent_id
}

AgentShapes.FindRoot(&self, k: RootWords): ?u32 {
    return self.maps.FindRoot(k.layout, k.prototype)
}

AgentShapes.AddRoot(&self, k: RootWords, id: u32): OutOfMemory!void {
    try self.maps.AddRoot(k.layout, k.prototype, id)
    _ = self.state.SetRootShapeTableAddr(self.maps.RootTableAddr())
}

AgentShapes.FindEdge(&self, k: RootWords): ?u32 {
    return self.maps.FindEdge(k.layout, k.prototype)
}

AgentShapes.AddEdge(&self, k: RootWords, id: u32): OutOfMemory!void {
    try self.maps.AddEdge(k.layout, k.prototype, id)
    _ = self.state.SetTransitionOverlayAddr(self.maps.EdgeTableAddr())
}

/// Frees the agent's tables and clears their addresses in its object-state record.
export AgentShapes.Release(self) {
    AgentShapes(maps, alloc, object_protos, state) := self
    list := object_protos.Load()
    if list.addr != 0 {
        _ = alloc.FreeBytes(list.addr, u64(list.cap) << 3, 8)
    }
    _ = state.SetRootShapeTableAddr(0)
    _ = state.SetTransitionOverlayAddr(0)
    maps.Release()
}
