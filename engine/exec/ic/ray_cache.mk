// Per-agent zero-heap-reference Inline Cache tables for Tier 0 Ray (`X14`, moving-GC safe).
// Every field stores only non-moving trusted-space IDs (shape IDs, realm IDs, atom IDs, slot offsets,
// proto versions, element kinds) — NEVER heap `word.Value` or cage object indices — so moving nursery GC
// never needs to scan or fix up these tables.

/// Direct-mapped GlobalCell IC table size (power of two).
export const GlobalIcCap: int = 2048
const GlobalIcMask: u32 = 2047

/// Direct-mapped Property IC table size (power of two): the default and the largest an
/// embedder may ask for (`RayIcCache.SetPropCapacity`).
export const PropIcCap: int = 16384

/// Smallest Property IC table an embedder may ask for.
export const MinPropIcCap: int = 256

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
/// Property IC entry kind: `InstanceNativeClass` non-weak `BrandSlot` prototype accessor.
export const PropKindBrandSlot: u8 = 11
/// Built-in TypedArray getter. The property slot is checked again on each hit.
export const PropKindViewGetter: u8 = 12
/// String primitive, live own data slot on the active realm's String.prototype.
export const PropKindStringProto: u8 = 13
/// A new own data property fits the receiver's existing overflow store.
export const PropKindAddOverflow: u8 = 14
/// Ordinary own descriptor present, independent of value or attributes.
export const PropKindOwnPresent: u8 = 15
/// Ordinary own descriptor missing. Inherited keys do not count.
export const PropKindOwnMissing: u8 = 16
/// A checked Map or Set size getter on a prototype.
export const PropKindCollectionSize: u8 = 17
/// Current accessor pair at an inline slot. A nonzero hop count identifies its holder.
export const PropKindGetterInline: u8 = 18
/// Current accessor pair in the holder's overflow store.
export const PropKindGetterOverflow: u8 = 19

/// Number of 2-way sets in the Megamorphic Property Cache (power of two; 2 ways * 32B = 64B cache line per set).
export const MegaPropSets: int = 2048
/// Set-index mask for the 2-way Megamorphic Property Cache (`MegaPropSets - 1`).
export const MegaPropSetMask: u32 = 2047
/// Total entry capacity of the 2-way Megamorphic Property Cache (`2048 * 2 = 4096` entries = 128 KiB).
export const MegaPropCap: int = 4096
/// 32-bit Fibonacci hash multiplier applied to `shape_id` by both Ray and inline Helios `LoadPropMega`.
export const MegaPropHashShapeMul: u32 = 0x7F4A_7C15
/// 32-bit Fibonacci hash multiplier applied to `key_atom` by both Ray and inline Helios `LoadPropMega`.
export const MegaPropHashKeyMul: u32 = 0x9E37_79B9

/// Direct-mapped `NewObject` settled root-shape IC table size (power of two).
export const NewObjIcCap: int = 512
const NewObjIcMask: u32 = 511

/// Monomorphic `GetGlobal` / `SetGlobal` IC entry referencing an EX8 `GlobalCellTable` slot .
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

/// Default empty `GlobalIcEntry` initializer .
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

/// One polymorphic arm of a Ray `GetNamed` / `GetNamedOpt` / `SetNamed` IC site .
/// Stores zero heap pointers: only immutable shape IDs, byte/overflow offsets, and realm `proto_version`.
export struct PropIcEntry {
    export kind: u8
    export holder_hops: u8
    export chain_len: u8
    export writable: bool
    export shape_id: u32
    export cell_size: u32
    export byte_off: u32
    /// Overflow index for data properties or accessor slot for a view getter.
    export overflow_idx: u32
    /// Shape of the transition target, or the viewed buffer for a view getter.
    export target_shape_id: u32
    export win_shape_id: u32
    export win_cell_size: u32
    export win_byte_off: u32
    export proto_intrinsic: u16
    /// Set only on a compiler's feedback copy when the shape holds the holder directly.
    export object_proto: bool
    export proto_version: u64
    export proto_shapes: [MaxRayProtoHops]u32
    /// Inclusive lower bound of native `BrandSlot` DFS class id range (`PropKindBrandSlot`).
    export brand_min: u32
    /// Inclusive upper bound of native `BrandSlot` DFS class id range (`PropKindBrandSlot`).
    export brand_max: u32
}

/// Default empty `PropIcEntry` initializer .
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
    object_proto: false,
    proto_version: 0,
    proto_shapes: [0; MaxRayProtoHops],
    brand_min: 0,
    brand_max: 0,
)

/// Monomorphic + 4-shape polymorphic Ray property IC site .
export struct PropIcSite {
    export fn_index: u32
    export pc: u32
    export key_atom: u32
    export realm_id: u32
    export count: u8
    export megamorphic: bool
    export entries: [RayIcPolyMax]PropIcEntry
}

/// Default empty `PropIcSite` initializer .
export const EmptyPropIcSite: PropIcSite = PropIcSite(
    fn_index: 0,
    pc: 0,
    key_atom: 0,
    realm_id: 0,
    count: 0,
    megamorphic: false,
    entries: [EmptyPropIcEntry; RayIcPolyMax],
)

/// One polymorphic arm of a Ray dense-array `GetKeyed` / `SetKeyed` IC site .
export struct KeyedIcEntry {
    export shape_id: u32
    export elem_kind: u8
    export is_array: bool
    export writable: bool
}

/// Default empty `KeyedIcEntry` initializer .
export const EmptyKeyedIcEntry: KeyedIcEntry = KeyedIcEntry(
    shape_id: 0,
    elem_kind: 0,
    is_array: false,
    writable: false,
)

/// Sentinel `ta_byte_off` marking a polymorphic/ineligible TypedArray buffer feedback site.
export const KeyedIcNoByteOff: u32 = 0xFFFF_FFFF
/// Maximum TypedArray `byteOffset` recorded on `KeyedIcSite` for unshared `ArrayBuffer` lowering (`<= 1 GiB - 1`).
export const KeyedIcMaxByteOff: u64 = 0x3FFF_FFFF

/// Monomorphic + 4-shape polymorphic Ray dense-element IC site .
export struct KeyedIcSite {
    export fn_index: u32
    export pc: u32
    export count: u8
    export megamorphic: bool
    export entries: [RayIcPolyMax]KeyedIcEntry
    /// A packed append observed an ordinary chain with empty indexed stores.
    export append_array_proto: u32
    /// Terminal object prototype of the same chain.
    export append_object_proto: u32
    /// Observed backing `ArrayBuffer` shape id for monomorphic unshared TypedArray sites (`0` = none/poly).
    export buf_shape_id: u32
    /// Observed `OffTaByteOffset` for monomorphic unshared TypedArray sites (`0xFFFF_FFFF` = polymorphic/invalid).
    export ta_byte_off: u32
}

/// Default empty `KeyedIcSite` initializer .
export const EmptyKeyedIcSite: KeyedIcSite = KeyedIcSite(
    fn_index: 0,
    pc: 0,
    count: 0,
    megamorphic: false,
    entries: [EmptyKeyedIcEntry; RayIcPolyMax],
    append_array_proto: 0,
    append_object_proto: 0,
    buf_shape_id: 0,
    ta_byte_off: 0,
)

/// One 32-byte entry in the 2-way set-associative zero-heap-ref Megamorphic Property Cache .
/// `align(8)` pads the 28-byte payload to exact 32 bytes so two ways fit one 64-byte cache line with zero caller churn.
export align(8) struct MegaPropEntry {
    export shape_id: u32
    export key_atom: u32
    export realm_id: u32
    export kind: u8
    export writable: bool
    export cell_size: u32
    export byte_off: u32
    /// Overflow index for data properties or accessor slot for a view getter.
    export overflow_idx: u32
}

/// Empty sentinel for an unoccupied megamorphic property cache slot .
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

/// Direct-mapped `NewObject` settled root-shape entry keyed by `(fn_index, pc, realm_id)` .
export struct NewObjIcEntry {
    export fn_index: u32
    export pc: u32
    export realm_id: u32
    export shape_id: u32
}

/// Empty sentinel for an unoccupied `NewObject` settled root-shape cache slot .
export const EmptyNewObjIcEntry: NewObjIcEntry = NewObjIcEntry(
    fn_index: 0,
    pc: 0,
    realm_id: 0,
    shape_id: 0,
)

/// A recent successful one-argument Array.push. Only immutable shape IDs
/// and an element representation. No object addresses survive a safepoint.
export struct PackedPush {
    export realm_id: u32
    export sid: u32
    export array_proto: u32
    export object_proto: u32
    export kind: u8
}

/// Per-agent live Ray Inline Cache store : lazily sized on first probe in the agent's arena.
/// Contains ZERO heap `word.Value` or cage object indices (safe across moving nursery GC).
export view struct RayIcCache {
    export push: ?PackedPush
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
    /// Sites the Property IC table gets when first probed: a power of two from
    /// `MinPropIcCap` to `PropIcCap`. Every reader masks with the table's own length.
    export prop_cap: int
}

/// Creates an empty, zero-allocation `RayIcCache` bound to arena `a`.
export RayIcCache.New(a: &Arena): RayIcCache from a {
    return RayIcCache(
        push: none,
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
        prop_cap: PropIcCap,
    )
}

/// Sizes the Property IC table before its first probe: `cap` sites, a power of
/// two from `MinPropIcCap` to `PropIcCap`. Returns false, changing nothing, once the table exists
/// (JIT code may hold its slot indices) or for any other `cap`. The default `PropIcCap` table
/// (~300 B a site, ~4.7 MiB) is zero-filled whole on first use; an app with a few hundred
/// property sites can ask for a table a sixteenth of that.
export RayIcCache.SetPropCapacity(mut self, cap: int): bool {
    if self.props.Len() != 0 || cap < MinPropIcCap || cap > PropIcCap || (cap & (cap - 1)) != 0 {
        return false
    }
    self.prop_cap = cap
    return true
}

/// Multiplicative hash used by both the IC and native keyed probes.
export const SiteSlotMultiplier: u64 = 0x9E37_79B9_7F4A_7C15

/// Fibonacci hash mapping `(fn_index, pc)` to a direct-mapped IC table slot.
export SiteSlot(fn_index: u32, pc: u32, mask: u32): int {
    h := ((u64(fn_index) << 32) | u64(pc)) *% SiteSlotMultiplier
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
        self.props.Resize(self.prop_cap, EmptyPropIcSite) else {
            return -1
        }
    }
    return SiteSlot(fn_index, pc, Trunc[u32](self.props.Len() - 1))
}

// The low bit picks the preferred slot of a two-way set. The mask is
// always at least MinPropIcCap - 1, so toggling that bit stays in range.
MatchesPropSlot(site: &PropIcSite, fn_index: u32, pc: u32, realm_id: u32, dynamic_key: u32): bool {
    return site.fn_index == fn_index && site.pc == pc && site.realm_id == realm_id && site.count != 0 &&
        (dynamic_key == 0 || site.key_atom == dynamic_key)
}

/// Find an existing property site in either slot. Named accesses use
/// zero for dynamic_key. Computed accesses require the exact atom.
export LookupPropSlot(sites: []PropIcSite, fn_index: u32, pc: u32, realm_id: u32, dynamic_key: u32): int {
    if sites.Len() < 2 || (sites.Len() & 1) != 0 { return -1 }
    slot := SiteSlot(fn_index, pc ^ dynamic_key, Trunc[u32](sites.Len() - 1))
    if MatchesPropSlot(&sites[slot], fn_index, pc, realm_id, dynamic_key) { return slot }
    if MatchesPropSlot(&sites[slot ^ 1], fn_index, pc, realm_id, dynamic_key) { return slot ^ 1 }
    return -1
}

/// Reuse an exact site or a vacant neighbor before evicting a live one.
/// Entries never move, so native callers can guard the preferred slot
/// directly and recover a collision on the runtime path.
export RayIcCache.ReservePropSlot(mut self, fn_index: u32, pc: u32, realm_id: u32, dynamic_key: u32): int {
    slot := self.PropSlot(fn_index, pc ^ dynamic_key)
    if slot < 0 { return -1 }
    sites := self.props.Items()
    if MatchesPropSlot(&sites[slot], fn_index, pc, realm_id, dynamic_key) { return slot }
    other := slot ^ 1
    if MatchesPropSlot(&sites[other], fn_index, pc, realm_id, dynamic_key) { return other }
    if sites[slot].count != 0 && sites[other].count == 0 && !sites[other].megamorphic {
        return other
    }
    return slot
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
        site.buf_shape_id = 0
        site.ta_byte_off = KeyedIcNoByteOff
        sites[slot] = site
        return
    }
    site.entries[n] = entry
    site.count = site.count +% 1
    if site.count > 1 {
        site.buf_shape_id = 0
        site.ta_byte_off = KeyedIcNoByteOff
    }
    sites[slot] = site
}

/// Records monomorphic unshared `ArrayBuffer` backing feedback (`buf_shape_id`, `ta_byte_off`) on `KeyedIcSite`
///. Mismatched shapes or byte offsets poison the site to `(0, KeyedIcNoByteOff)` so polymorphic sites
/// stay generic without deopt loops.
export RayIcCache.AttachTypedArrayBuffer(
    mut self,
    slot: int,
    fn_index: u32,
    pc: u32,
    buf_shape_id: u32,
    ta_byte_off: u32,
) {
    if slot < 0 || slot >= self.keyed.Len() {
        return
    }
    sites := self.keyed.ItemsMut()
    var site := sites[slot]
    if site.fn_index != fn_index || site.pc != pc || site.megamorphic || site.count != 1 {
        return
    }
    if site.ta_byte_off == KeyedIcNoByteOff {
        return
    }
    if buf_shape_id == 0 || ta_byte_off == KeyedIcNoByteOff {
        site.buf_shape_id = 0
        site.ta_byte_off = KeyedIcNoByteOff
        sites[slot] = site
        return
    }
    if site.buf_shape_id == 0 {
        site.buf_shape_id = buf_shape_id
        site.ta_byte_off = ta_byte_off
        sites[slot] = site
        return
    }
    if site.buf_shape_id != buf_shape_id || site.ta_byte_off != ta_byte_off {
        site.buf_shape_id = 0
        site.ta_byte_off = KeyedIcNoByteOff
        sites[slot] = site
    }
}

/// Ensures the 2-way Megamorphic Property Cache backing slice is allocated (`MegaPropCap` entries).
export RayIcCache.EnsureMegaProps(mut self): bool {
    if self.mega_props.Len() == 0 {
        self.mega_props.Resize(MegaPropCap, EmptyMegaPropEntry) else {
            return false
        }
    }
    return self.mega_props.Len() == MegaPropCap
}

/// Fibonacci hash mapping `(shape_id, key_atom)` to a 2-way Megamorphic Property Cache set index (`0..MegaPropSets`).
/// Matches the inline x64 sequence `imul r, sid, 0x7F4A7C15; add r, key_atom*0x9E3779B9; and r, 2047` bit-for-bit.
export MegaPropSet(shape_id: u32, key_atom: u32): int {
    h := ((shape_id *% MegaPropHashShapeMul) +% (key_atom *% MegaPropHashKeyMul)) & MegaPropSetMask
    return Cast[int](h)
}

/// First slot index (`set * 2`) of `(shape_id, key_atom)`'s 2-way set in `mega_props`.
export MegaPropSlot(shape_id: u32, key_atom: u32): int {
    return MegaPropSet(shape_id, key_atom) * 2
}

/// Looks up `(shape_id, key_atom, realm_id)` across both ways of the 2-way Megamorphic Property Cache.
export RayIcCache.LookupMegaProp(&self, shape_id: u32, key_atom: u32, realm_id: u32): ?MegaPropEntry {
    items := self.mega_props.Items()
    if items.Len() < MegaPropCap || shape_id == 0 {
        return none
    }
    base := MegaPropSet(shape_id, key_atom) * 2
    e0 := items[base]
    if e0.kind != PropKindEmpty && e0.shape_id == shape_id && e0.key_atom == key_atom && e0.realm_id == realm_id {
        return some(e0)
    }
    e1 := items[base + 1]
    if e1.kind != PropKindEmpty && e1.shape_id == shape_id && e1.key_atom == key_atom && e1.realm_id == realm_id {
        return some(e1)
    }
    return none
}

/// Stores `ent` into the 2-way MRU Megamorphic Property Cache (lazily allocating the table on first use).
export RayIcCache.StoreMegaProp(mut self, ent: MegaPropEntry) {
    if ent.shape_id == 0 || ent.key_atom == 0 || ent.kind == PropKindEmpty {
        return
    }
    if !self.EnsureMegaProps() {
        return
    }
    base := MegaPropSet(ent.shape_id, ent.key_atom) * 2
    items := self.mega_props.ItemsMut()
    e0 := items[base]
    if e0.kind != PropKindEmpty && e0.shape_id == ent.shape_id && e0.key_atom == ent.key_atom && e0.realm_id == ent.realm_id {
        items[base] = ent
        return
    }
    e1 := items[base + 1]
    if e1.kind != PropKindEmpty && e1.shape_id == ent.shape_id && e1.key_atom == ent.key_atom && e1.realm_id == ent.realm_id {
        items[base + 1] = e0
        items[base] = ent
        return
    }
    items[base + 1] = e0
    items[base] = ent
}

/// Records the active `NewObject` root `shape_id` for `(fn_index, pc, realm_id)` .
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

/// Looks up the recorded `NewObject` root shape for `(fn_index, pc, realm_id)` .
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

/// Clears all shape-keyed inline caches (`push`, `props`, `keyed`, `mega_props`, `new_objs`) in place when
/// quiescent cluster shape reclamation frees and recycles cluster shape IDs, retaining allocated capacity.
export RayIcCache.ClearShapeCaches(mut self) {
    self.push = none
    ps := self.props.ItemsMut()
    for i in 0..ps.Len() {
        ps[i] = EmptyPropIcSite
    }
    ks := self.keyed.ItemsMut()
    for i in 0..ks.Len() {
        ks[i] = EmptyKeyedIcSite
    }
    ms := self.mega_props.ItemsMut()
    for i in 0..ms.Len() {
        ms[i] = EmptyMegaPropEntry
    }
    ns := self.new_objs.ItemsMut()
    for i in 0..ns.Len() {
        ns[i] = EmptyNewObjIcEntry
    }
}
