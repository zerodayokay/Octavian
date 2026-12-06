// Why: Tier 0 Ray needs per-agent inline caches for globals, named properties, and keyed elements that never break under moving nursery GC.
// What: GlobalIcEntry, PropIcEntry, PropIcSite, KeyedIcEntry, KeyedIcSite, RayIcCache, SiteSlot, and cache slot/attach methods.
// How: direct-mapped tables indexed by Fibonacci hash of (fn_index, pc) store only non-moving trusted-space IDs (shape IDs, realm IDs, atom IDs, slot offsets, proto versions, element kinds) with 4-arm polymorphism before megamorphic fallback.

// Per-agent zero-heap-reference Inline Cache tables for Tier 0 Ray.
// Every field stores only non-moving trusted-space IDs (shape IDs, realm IDs, atom IDs, slot offsets,
// proto versions, element kinds) — NEVER heap `word.Value` or cage object indices — so moving nursery GC
// never needs to scan or fix up these tables.

/// Direct-mapped GlobalCell IC table size (power of two).
export const GlobalIcCap: int = 2048
const GlobalIcMask: u32 = 2047

/// Direct-mapped Property IC table size (power of two).
export const PropIcCap: int = 2048
const PropIcMask: u32 = 2047

/// Direct-mapped Keyed-Element IC table size (power of two).
export const KeyedIcCap: int = 1024
const KeyedIcMask: u32 = 1023

/// Maximum polymorphic shapes tracked at one Ray property or keyed site before going megamorphic (CT7.3).
export const RayIcPolyMax: int = 4

/// Maximum prototype-chain hops guarded inline inside a Ray property IC entry.
export const MaxRayProtoHops: int = 4

/// Empty property IC entry kind (unpopulated).
export const PropKindEmpty: u8 = 0
/// Property IC entry kind: own inline data property.
export const PropKindOwnInline: u8 = 1
/// Property IC entry kind: own overflow data property.
export const PropKindOwnOverflow: u8 = 2
/// Property IC entry kind: prototype-chain inline data property.
export const PropKindProtoInline: u8 = 3
/// Property IC entry kind: prototype-chain overflow data property.
export const PropKindProtoOverflow: u8 = 4
/// Property IC entry kind: SharedStruct inline read with A9 acquire fence.
export const PropKindSharedStruct: u8 = 5
/// Property IC entry kind: WindowProxy forwarding with AccessCheckHooks guard.
export const PropKindWindowProxy: u8 = 6
/// Property IC entry kind: inline property addition transition (`SetNamed`).
export const PropKindAddInline: u8 = 7
/// Property IC entry kind: absent own + prototype chain property (`GetNamed` -> `undefined`).
export const PropKindAbsent: u8 = 8
/// Property IC entry kind: primitive String `.length` (`GetNamed` -> `StringLength`).
export const PropKindStringLength: u8 = 9
/// Property IC entry kind: inline data-property addition transition (`DefineNamed`, ignores prototypes).
export const PropKindDefineInline: u8 = 10

/// Direct-mapped Megamorphic Property Cache size (power of two).
export const MegaPropCap: int = 2048
const MegaPropMask: u32 = 2047

/// Direct-mapped `NewObject` settled root-shape IC table size (power of two).
export const NewObjIcCap: int = 512
const NewObjIcMask: u32 = 511

/// Monomorphic `GetGlobal` / `SetGlobal` IC entry referencing an EX8 `GlobalCellTable` slot.
export struct GlobalIcEntry {
    export valid: bool
    export is_scope: bool
    export writable: bool
    export fn_index: u32
    export pc: u32
    export realm_id: u32
    export key_atom: u32
    export cell_slot: u32
    export scope_len: u32
}

/// Default empty `GlobalIcEntry` initializer.
export const EmptyGlobalIcEntry: GlobalIcEntry = GlobalIcEntry(
    valid: false,
    is_scope: false,
    writable: false,
    fn_index: 0,
    pc: 0,
    realm_id: 0,
    key_atom: 0,
    cell_slot: 0,
    scope_len: 0,
)

/// One polymorphic arm of a Ray `GetNamed` / `GetNamedOpt` / `SetNamed` IC site.
/// Stores zero heap pointers: only immutable shape IDs, byte/overflow offsets, and realm `proto_version`.
export struct PropIcEntry {
    export kind: u8
    export holder_hops: u8
    export chain_len: u8
    export writable: bool
    export shape_id: u32
    export cell_size: u32
    export byte_off: u32
    export overflow_idx: u32
    export target_shape_id: u32
    export win_shape_id: u32
    export win_cell_size: u32
    export win_byte_off: u32
    export proto_intrinsic: u16
    export proto_version: u64
    export proto_shapes: [MaxRayProtoHops]u32
}

/// Default empty `PropIcEntry` initializer.
export const EmptyPropIcEntry: PropIcEntry = PropIcEntry(
    kind: PropKindEmpty,
    holder_hops: 0,
    chain_len: 0,
    writable: false,
    shape_id: 0,
    cell_size: 0,
    byte_off: 0,
    overflow_idx: 0,
    target_shape_id: 0,
    win_shape_id: 0,
    win_cell_size: 0,
    win_byte_off: 0,
    proto_intrinsic: 0,
    proto_version: 0,
    proto_shapes: [0; MaxRayProtoHops],
)

/// Monomorphic + 4-shape polymorphic Ray property IC site.
export struct PropIcSite {
    export fn_index: u32
    export pc: u32
    export key_atom: u32
    export realm_id: u32
    export count: u8
    export megamorphic: bool
    export entries: [RayIcPolyMax]PropIcEntry
}

/// Default empty `PropIcSite` initializer.
export const EmptyPropIcSite: PropIcSite = PropIcSite(
    fn_index: 0,
    pc: 0,
    key_atom: 0,
    realm_id: 0,
    count: 0,
    megamorphic: false,
    entries: [EmptyPropIcEntry; RayIcPolyMax],
)

/// One polymorphic arm of a Ray dense-array `GetKeyed` / `SetKeyed` IC site.
export struct KeyedIcEntry {
    export shape_id: u32
    export elem_kind: u8
    export is_array: bool
    export writable: bool
}

/// Default empty `KeyedIcEntry` initializer.
export const EmptyKeyedIcEntry: KeyedIcEntry = KeyedIcEntry(
    shape_id: 0,
    elem_kind: 0,
    is_array: false,
    writable: false,
)

/// Monomorphic + 4-shape polymorphic Ray dense-element IC site.
export struct KeyedIcSite {
    export fn_index: u32
    export pc: u32
    export count: u8
    export megamorphic: bool
    export entries: [RayIcPolyMax]KeyedIcEntry
}

/// Default empty `KeyedIcSite` initializer.
export const EmptyKeyedIcSite: KeyedIcSite = KeyedIcSite(
    fn_index: 0,
    pc: 0,
    count: 0,
    megamorphic: false,
    entries: [EmptyKeyedIcEntry; RayIcPolyMax],
)

/// One direct-mapped entry in the zero-heap-ref Megamorphic Property Cache (`O12B`).
export struct MegaPropEntry {
    export shape_id: u32
    export key_atom: u32
    export realm_id: u32
    export kind: u8
    export writable: bool
    export cell_size: u32
    export byte_off: u32
    export overflow_idx: u32
}

/// Empty sentinel for an unoccupied megamorphic property cache slot (`O12B`).
export const EmptyMegaPropEntry: MegaPropEntry = MegaPropEntry(
    shape_id: 0,
    key_atom: 0,
    realm_id: 0,
    kind: PropKindEmpty,
    writable: false,
    cell_size: 0,
    byte_off: 0,
    overflow_idx: 0,
)

/// Direct-mapped `NewObject` settled root-shape entry keyed by `(fn_index, pc, realm_id)` (`O12B`).
export struct NewObjIcEntry {
    export fn_index: u32
    export pc: u32
    export realm_id: u32
    export shape_id: u32
}

/// Empty sentinel for an unoccupied `NewObject` settled root-shape cache slot (`O12B`).
export const EmptyNewObjIcEntry: NewObjIcEntry = NewObjIcEntry(
    fn_index: 0,
    pc: 0,
    realm_id: 0,
    shape_id: 0,
)

/// Per-agent live Ray Inline Cache store: lazily sized on first probe in the agent's arena.
/// Contains ZERO heap `word.Value` or cage object indices.
export view struct RayIcCache {
    export globals: List[GlobalIcEntry]
    export props: List[PropIcSite]
    export keyed: List[KeyedIcSite]
    export mega_props: List[MegaPropEntry]
    export new_objs: List[NewObjIcEntry]
    export global_hits: u64
    export global_misses: u64
    export prop_hits: u64
    export prop_misses: u64
    export keyed_hits: u64
    export keyed_misses: u64
    export inline_calls: u64
    export inline_returns: u64
    export last_alloc_site: u32
    export has_last_alloc: bool
}

/// Creates an empty, zero-allocation `RayIcCache` bound to arena `a`.
export RayIcCache.New(a: &Arena): RayIcCache from a {
    return RayIcCache(
        globals: List[GlobalIcEntry].New(a),
        props: List[PropIcSite].New(a),
        keyed: List[KeyedIcSite].New(a),
        mega_props: List[MegaPropEntry].New(a),
        new_objs: List[NewObjIcEntry].New(a),
        global_hits: 0,
        global_misses: 0,
        prop_hits: 0,
        prop_misses: 0,
        keyed_hits: 0,
        keyed_misses: 0,
        inline_calls: 0,
        inline_returns: 0,
        last_alloc_site: 0,
        has_last_alloc: false,
    )
}

/// Fibonacci hash mapping `(fn_index, pc)` to a direct-mapped IC table slot.
export SiteSlot(fn_index: u32, pc: u32, mask: u32): int {
    h := ((u64(fn_index) << 32) | u64(pc)) *% 0x9E37_79B9_7F4A_7C15
    return Cast[int](Trunc[u32](h >> 32) & mask)
}

/// Ensures the GlobalCell IC table is allocated and returns the slot index for `(fn_index, pc)`, or `-1` on OOM.
export RayIcCache.GlobalSlot(mut self, fn_index: u32, pc: u32): int {
    if self.globals.Len() == 0 {
        self.globals.Resize(GlobalIcCap, EmptyGlobalIcEntry) else {
            return -1
        }
    }
    return SiteSlot(fn_index, pc, GlobalIcMask)
}

/// Ensures the Property IC table is allocated and returns the slot index for `(fn_index, pc)`, or `-1` on OOM.
export RayIcCache.PropSlot(mut self, fn_index: u32, pc: u32): int {
    if self.props.Len() == 0 {
        self.props.Resize(PropIcCap, EmptyPropIcSite) else {
            return -1
        }
    }
    return SiteSlot(fn_index, pc, PropIcMask)
}

/// Ensures the Keyed-Element IC table is allocated and returns the slot index for `(fn_index, pc)`, or `-1` on OOM.
export RayIcCache.KeyedSlot(mut self, fn_index: u32, pc: u32): int {
    if self.keyed.Len() == 0 {
        self.keyed.Resize(KeyedIcCap, EmptyKeyedIcSite) else {
            return -1
        }
    }
    return SiteSlot(fn_index, pc, KeyedIcMask)
}

/// Appends or replaces a polymorphic arm in `PropIcSite` at `slot`, transitioning to megamorphic past `RayIcPolyMax`.
export RayIcCache.AttachPropEntry(
    mut self,
    slot: int,
    fn_index: u32,
    pc: u32,
    key_atom: u32,
    realm_id: u32,
    entry: PropIcEntry,
) {
    self.AttachPropEntryReplacing(slot, fn_index, pc, key_atom, realm_id, entry, 0)
}

/// Appends or replaces a polymorphic arm in `PropIcSite` at `slot`. When `replace_shape_id != 0` and
/// `entry.shape_id` is not already present, evicts the stale entry matching `replace_shape_id` in place
/// (used when `SlackTracker` settles pre-slack shapes so sites stay monomorphic/polymorphic instead of
/// blowing up to megamorphic at call #8).
export RayIcCache.AttachPropEntryReplacing(
    mut self,
    slot: int,
    fn_index: u32,
    pc: u32,
    key_atom: u32,
    realm_id: u32,
    entry: PropIcEntry,
    replace_shape_id: u32,
) {
    if slot < 0 || slot >= self.props.Len() {
        return
    }
    sites := self.props.ItemsMut()
    var site := sites[slot]
    if site.fn_index != fn_index || site.pc != pc || site.key_atom != key_atom || site.realm_id != realm_id {
        site = EmptyPropIcSite
        site.fn_index = fn_index
        site.pc = pc
        site.key_atom = key_atom
        site.realm_id = realm_id
    }
    if site.megamorphic {
        return
    }
    n := Cast[int](site.count)
    for i in 0..n {
        if site.entries[i].shape_id == entry.shape_id {
            site.entries[i] = entry
            sites[slot] = site
            return
        }
    }
    if replace_shape_id != 0 {
        for i in 0..n {
            if site.entries[i].shape_id == replace_shape_id {
                site.entries[i] = entry
                sites[slot] = site
                return
            }
        }
    }
    if n >= RayIcPolyMax {
        site.megamorphic = true
        sites[slot] = site
        return
    }
    site.entries[n] = entry
    site.count = site.count +% 1
    sites[slot] = site
}

/// Appends or replaces a polymorphic arm in `KeyedIcSite` at `slot`, transitioning to megamorphic past `RayIcPolyMax`.
export RayIcCache.AttachKeyedEntry(
    mut self,
    slot: int,
    fn_index: u32,
    pc: u32,
    entry: KeyedIcEntry,
) {
    if slot < 0 || slot >= self.keyed.Len() {
        return
    }
    sites := self.keyed.ItemsMut()
    var site := sites[slot]
    if site.fn_index != fn_index || site.pc != pc {
        site = EmptyKeyedIcSite
        site.fn_index = fn_index
        site.pc = pc
    }
    if site.megamorphic {
        return
    }
    n := Cast[int](site.count)
    for i in 0..n {
        if site.entries[i].shape_id == entry.shape_id && site.entries[i].elem_kind == entry.elem_kind {
            site.entries[i] = entry
            sites[slot] = site
            return
        }
    }
    if n >= RayIcPolyMax {
        site.megamorphic = true
        sites[slot] = site
        return
    }
    site.entries[n] = entry
    site.count = site.count +% 1
    sites[slot] = site
}

/// Fibonacci hash mapping `(shape_id, key_atom)` to a direct-mapped Megamorphic Property Cache slot.
export MegaPropSlot(shape_id: u32, key_atom: u32): int {
    h := ((u64(shape_id) << 32) | u64(key_atom)) *% 0x9E37_79B9_7F4A_7C15
    return Cast[int](Trunc[u32](h >> 32) & MegaPropMask)
}

/// Looks up `(shape_id, key_atom, realm_id)` in the O(1) Megamorphic Property Cache.
export RayIcCache.LookupMegaProp(&self, shape_id: u32, key_atom: u32, realm_id: u32): ?MegaPropEntry {
    items := self.mega_props.Items()
    if items.Len() == 0 || shape_id == 0 {
        return none
    }
    ent := items[MegaPropSlot(shape_id, key_atom)]
    if ent.kind == PropKindEmpty || ent.shape_id != shape_id || ent.key_atom != key_atom || ent.realm_id != realm_id {
        return none
    }
    return some(ent)
}

/// Stores `ent` into the O(1) Megamorphic Property Cache (lazily allocating the table on first use).
export RayIcCache.StoreMegaProp(mut self, ent: MegaPropEntry) {
    if ent.shape_id == 0 || ent.key_atom == 0 || ent.kind == PropKindEmpty {
        return
    }
    if self.mega_props.Len() == 0 {
        self.mega_props.Resize(MegaPropCap, EmptyMegaPropEntry) else {
            return
        }
    }
    self.mega_props.ItemsMut()[MegaPropSlot(ent.shape_id, ent.key_atom)] = ent
}

/// Records the active `NewObject` root `shape_id` for `(fn_index, pc, realm_id)` (`O12B`).
export RayIcCache.RecordNewObjShape(mut self, fn_index: u32, pc: u32, realm_id: u32, shape_id: u32) {
    if shape_id == 0 {
        return
    }
    if self.new_objs.Len() == 0 {
        self.new_objs.Resize(NewObjIcCap, EmptyNewObjIcEntry) else {
            return
        }
    }
    slot := SiteSlot(fn_index, pc, NewObjIcMask)
    self.new_objs.ItemsMut()[slot] = NewObjIcEntry(
        fn_index: fn_index,
        pc: pc,
        realm_id: realm_id,
        shape_id: shape_id,
    )
}

/// Looks up the recorded `NewObject` root shape for `(fn_index, pc, realm_id)` (`O12B`).
export RayIcCache.LookupNewObjShape(&self, fn_index: u32, pc: u32, realm_id: u32): ?u32 {
    items := self.new_objs.Items()
    if items.Len() == 0 {
        return none
    }
    ent := items[SiteSlot(fn_index, pc, NewObjIcMask)]
    if ent.shape_id == 0 || ent.fn_index != fn_index || ent.pc != pc || ent.realm_id != realm_id {
        return none
    }
    return some(ent.shape_id)
}
