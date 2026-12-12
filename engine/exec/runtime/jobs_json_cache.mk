import oct_heap.halo
import oct_object.realm

// Agent-local persistent JSON.parse and JSON.stringify metadata caches , stored on `JobQueue`.
// Zero GC roots are needed: cached key atoms are pinned public T14 strings, and cached shape IDs are validated
// against `(realm_id, realm_subspace, pub_shape_epoch)` (plus prototype cleanliness on stringify) so cross-realm
// calls, `Object.prototype` mutations, and S20 public shape sweeps never observe stale entries.

/// Direct-mapped persistent JSON key-intern cache capacity (256 entries).
export const JsonKeyCacheSize: int = 256
/// Bitmask for `JsonKeyCacheSize`.
export const JsonKeyCacheMask: u32 = 255
/// Byte cap for cached raw JSON object key bytes persisted across `JSON.parse` calls (16 KiB).
export const JsonKeyCacheMaxBytes: int = 16384

/// Direct-mapped persistent JSON shape-sequence cache capacity (128 entries).
export const JsonShapeCacheSize: int = 128
/// Bitmask for `JsonShapeCacheSize`.
export const JsonShapeCacheMask: u32 = 127

/// 2-way set-associative predictive `JsonShapeTemplate` cache capacity (128 buckets x 2 ways = 256 entries).
export const JsonShapeTplCount: int = 256
/// Bucket bitmask for `JsonShapeTplCount`.
export const JsonShapeTplBucketMask: u32 = 127
/// Byte cap on raw key bytes stored inside persistent `JsonShapeTemplate` cache (32 KiB).
export const JsonMaxTplBytes: int = 32768
/// Byte cap for frame-reused `JSON.parse` flattened-input scratch buffers (`<= Arena MaxChunk/2 - header`; ).
export const JsonInputFrameMaxBytes: int = 524000

/// 2-way set-associative persistent `JsonCleanShapeMeta` cache capacity (128 buckets x 2 ways = 256 entries).
export const JsonCleanShapeCacheSize: int = 256
/// Bucket bitmask for `JsonCleanShapeCacheSize`.
export const JsonCleanShapeBucketMask: u32 = 127
/// Byte cap on pre-quoted key bytes cached across compact `JSON.stringify` calls (64 KiB).
export const JsonMaxCleanKeyBytes: int = 65536

/// One persistent mapping from raw JSON key bytes (stored in `JsonParseCache.key_bytes`) to its pinned T14 atom.
export struct JsonKeyCacheEntry {
    /// Non-cryptographic fast key hash.
    export hash: u32
    /// Starting byte offset inside `JsonParseCache.key_bytes`.
    export off: u32
    /// Byte length of the key inside `JsonParseCache.key_bytes`.
    export len: u32
    /// Pinned cluster T14 atom cell index (0 = empty slot).
    export atom: u32
    /// True iff the atom has `string.FlagArrayIndex`.
    export is_index: bool
}

/// One persistent mapping from a key-atom sequence hash + count to its final ordinary-object shape id.
export struct JsonShapeCacheEntry {
    /// Sequence hash of the ordered property key atoms.
    export seq_hash: u32
    /// Number of own enumerable data properties.
    export prop_count: u16
    /// Target shape id (0 = empty slot).
    export shape_id: u32
}

/// One persistent predictive schema template keyed by `first_atom` (property 0's atom).
export struct JsonShapeTemplate {
    /// Atom index of property 0 (0 = empty slot).
    export first_atom: u32
    /// Target final shape id (0 = empty slot).
    export shape_id: u32
    /// Total number of properties in the template.
    export prop_count: u16
    /// Starting index in `JsonParseCache.tpl_atoms` (`prop_count` atoms).
    export atoms_base: u32
    /// Starting index in `JsonParseCache.tpl_offs` (`prop_count` byte offsets into `tpl_bytes`).
    export offs_base: u32
}

const EmptyKeyEntry: JsonKeyCacheEntry = JsonKeyCacheEntry(hash: 0, off: 0, len: 0, atom: 0, is_index: false)
const EmptyShapeEntry: JsonShapeCacheEntry = JsonShapeCacheEntry(seq_hash: 0, prop_count: 0, shape_id: 0)
const EmptyShapeTpl: JsonShapeTemplate = JsonShapeTemplate(first_atom: 0, shape_id: 0, prop_count: 0, atoms_base: 0, offs_base: 0)

/// Agent-local persistent cache for `JSON.parse` (lazily populated on first parse; zero startup footprint).
export view struct JsonParseCache {
    /// True once fixed-size hash tables (`key_cache`, `shape_cache`, `tpls`) have been lazily sized.
    export initialized: bool
    /// True once `key_bytes`/`tpl_*` pools have been pre-reserved so LIFO `Arena.NewIn(env.scratch.Alloc)` frames rewind cleanly .
    export pools_reserved: bool
    /// Realm id currently bound to the shape tables (`InvalidRealmId` until first prepare).
    export realm_id: u32
    /// Realm subspace currently bound to the shape tables.
    export realm_subspace: u16
    /// Last observed `OldCycle.PublicShapeEpoch` so S20 public shape sweeps invalidate shape entries.
    export pub_shape_epoch: u32
    /// Re-entrancy nesting count so `ClearShapes` never truncates template buffers during an active parse.
    export active_parses: u32
    /// Cached ordinary-object root shapes for inline capacity buckets `4, 8, 16, 32, 64`.
    export obj_roots: [5]u32
    /// Cached Array root shape for the bound realm.
    export arr_root: u32
    /// Direct-mapped 256-entry key-intern table.
    export key_cache: List[JsonKeyCacheEntry]
    /// Arena-backed raw key byte pool referenced by `key_cache` (bounded by `JsonKeyCacheMaxBytes`).
    export key_bytes: List[u8]
    /// Direct-mapped 128-entry key-sequence-to-shape table.
    export shape_cache: List[JsonShapeCacheEntry]
    /// 2-way 256-entry predictive `JsonShapeTemplate` table.
    export tpls: List[JsonShapeTemplate]
    /// Raw unescaped key bytes for template keys `1..prop_count-1` (bounded by `JsonMaxTplBytes`).
    export tpl_bytes: List[u8]
    /// Flat atom pool referenced by `tpls[i].atoms_base`.
    export tpl_atoms: List[u32]
    /// Flat byte-offset pool referenced by `tpls[i].offs_base`.
    export tpl_offs: List[u32]
    /// Agent-local shape-keyed `for..in` enumerable key cache (, lazily allocated on first `for..in`).
    export forin_cache: ForInEnumCache
}

/// Creates an empty, unallocated `JsonParseCache` backed by arena `a`.
export JsonParseCache.New(a: &Arena): JsonParseCache from a {
    return JsonParseCache(
        initialized: false,
        pools_reserved: false,
        realm_id: realm.InvalidRealmId,
        realm_subspace: 0,
        pub_shape_epoch: 0,
        active_parses: 0,
        obj_roots: [0; 5],
        arr_root: 0,
        key_cache: List[JsonKeyCacheEntry].New(a),
        key_bytes: List[u8].New(a),
        shape_cache: List[JsonShapeCacheEntry].New(a),
        tpls: List[JsonShapeTemplate].New(a),
        tpl_bytes: List[u8].New(a),
        tpl_atoms: List[u32].New(a),
        tpl_offs: List[u32].New(a),
        forin_cache: ForInEnumCache.New(a),
    )
}

/// Clears all realm/shape-dependent parse cache entries while keeping cluster-wide pinned key atoms.
export JsonParseCache.ClearShapes(mut self) {
    sh := self.shape_cache.ItemsMut()
    for i in 0..sh.Len() {
        sh[i] = EmptyShapeEntry
    }
    tp := self.tpls.ItemsMut()
    for i in 0..tp.Len() {
        tp[i] = EmptyShapeTpl
    }
    self.tpl_bytes.Clear()
    self.tpl_atoms.Clear()
    self.tpl_offs.Clear()
    self.obj_roots = [0; 5]
    self.arr_root = 0
}

/// Clears the bounded key-intern cache when `key_bytes` reaches `JsonKeyCacheMaxBytes`.
export JsonParseCache.ClearKeys(mut self) {
    kc := self.key_cache.ItemsMut()
    for i in 0..kc.Len() {
        kc[i] = EmptyKeyEntry
    }
    self.key_bytes.Clear()
}

/// Lazily initializes tables and invalidates shape caches on realm, subspace, or public shape-sweep epoch changes.
/// Returns `false` (after clearing cached shapes) during `PubPhaseSweeping` or `PublicShapeEpochUncacheable`.
export JsonParseCache.Prepare(mut self, realm_id: u32, subspace: u16, pub_shape_epoch: u32): bool {
    if pub_shape_epoch == halo.PublicShapeEpochUncacheable || (pub_shape_epoch & 7) == halo.PubPhaseSweeping {
        if self.initialized && self.active_parses == 0 {
            self.ClearShapes()
        }
        self.pub_shape_epoch = halo.PublicShapeEpochUncacheable
        return false
    }
    if !self.initialized {
        self.key_cache.Resize(JsonKeyCacheSize, EmptyKeyEntry) else {
            return false
        }
        self.shape_cache.Resize(JsonShapeCacheSize, EmptyShapeEntry) else {
            return false
        }
        self.tpls.Resize(JsonShapeTplCount, EmptyShapeTpl) else {
            return false
        }
        self.initialized = true
        self.realm_id = realm_id
        self.realm_subspace = subspace
        self.pub_shape_epoch = pub_shape_epoch
        return true
    }
    if self.realm_id != realm_id || self.realm_subspace != subspace || self.pub_shape_epoch != pub_shape_epoch {
        if self.active_parses != 0 {
            return false
        }
        self.ClearShapes()
        self.realm_id = realm_id
        self.realm_subspace = subspace
        self.pub_shape_epoch = pub_shape_epoch
        return true
    }
    if self.active_parses == 0 && self.tpl_bytes.Len() >= JsonMaxTplBytes {
        self.ClearShapes()
    }
    return true
}

/// Pre-reserves bounded `key_bytes`/`tpl_*` capacities once before a large `JSON.parse` call so `ParseTextRun`
/// allocates zero bytes from `env.scratch` while a LIFO `Arena.NewIn(env.scratch.Alloc)` frame is live .
/// Preserves existing cached bytes and returns `false` cleanly on OOM (e.g. tight fixed-heap fuzz harnesses).
export JsonParseCache.PrepareLargeInput(mut self): bool {
    if !self.initialized {
        return false
    }
    if self.pools_reserved {
        return true
    }
    kb_len := self.key_bytes.Len()
    if kb_len < JsonKeyCacheMaxBytes {
        self.key_bytes.Resize(JsonKeyCacheMaxBytes, 0) else {
            return false
        }
        self.key_bytes.Truncate(kb_len)
    }
    tb_len := self.tpl_bytes.Len()
    tb_cap := JsonMaxTplBytes + 4096
    if tb_len < tb_cap {
        self.tpl_bytes.Resize(tb_cap, 0) else {
            return false
        }
        self.tpl_bytes.Truncate(tb_len)
    }
    ta_len := self.tpl_atoms.Len()
    if ta_len < 8192 {
        self.tpl_atoms.Resize(8192, 0) else {
            return false
        }
        self.tpl_atoms.Truncate(ta_len)
    }
    to_len := self.tpl_offs.Len()
    if to_len < 8192 {
        self.tpl_offs.Resize(8192, 0) else {
            return false
        }
        self.tpl_offs.Truncate(to_len)
    }
    self.pools_reserved = true
    return true
}

/// Cached metadata for one verified plain, `toJSON`-free, all-enumerable-data-property shape with pre-quoted keys.
/// Compact entries store `,"<key>":` per property in `clean_bytes` (skip byte 0 for the first emitted member);
/// scratch pretty-printed entries store `"<key>": `.
export struct JsonCleanShapeMeta {
    /// Cached shape id (0 = empty slot).
    export shape_id: u32
    /// Number of own enumerable string data properties.
    export prop_count: u16
    /// Inline property slot capacity of the shape.
    export inline_cap: u16
    /// Byte offset of inline slot 0 inside the object cell.
    export base_off: u16
    /// Total object cell byte size.
    export obj_size: u16
    /// Starting index in `clean_offs` (`prop_count + 1` byte offsets into `clean_bytes`).
    export offs_base: u32
    /// Starting index in `clean_slots` (`prop_count` slot indices).
    export slots_base: u32
    /// Total pre-quoted key bytes across all `prop_count` properties (for one-shot `out.Ensure`).
    export total_key_bytes: u32
    /// True iff all pre-quoted key bytes are pure ASCII.
    export key_ascii: bool
    /// True iff every descriptor `i` maps directly to inline/overflow slot `i` (skips `clean_slots` lookup).
    export slots_identity: bool
    /// True iff the shape has `prototype == ProtoNull` (independent of `%Object.prototype%` cleanliness).
    export proto_is_null: bool
}

/// Empty sentinel `JsonCleanShapeMeta`.
export const EmptyCleanShapeMeta: JsonCleanShapeMeta = JsonCleanShapeMeta(
    shape_id: 0,
    prop_count: 0,
    inline_cap: 0,
    base_off: 0,
    obj_size: 0,
    offs_base: 0,
    slots_base: 0,
    total_key_bytes: 0,
    key_ascii: true,
    slots_identity: true,
    proto_is_null: false,
)

/// Agent-local persistent cache for compact (`!has_gap`) `JSON.stringify` clean shapes and output-size EMA.
export view struct JsonStringifyCache {
    /// True once `clean_meta` (256 entries) has been lazily allocated.
    export initialized: bool
    /// Realm id currently bound to `clean_meta`.
    export realm_id: u32
    /// Realm subspace currently bound to `clean_meta`.
    export subspace: u16
    /// Encoded `%Object.prototype%` cage-index word currently bound to `clean_meta`.
    export obj_proto_obj: u64
    /// Last observed `OldCycle.PublicShapeEpoch` so S20 public shape sweeps invalidate cached shapes.
    export pub_shape_epoch: u32
    /// Exponential moving average of recent `JSON.stringify` output byte lengths for `JsonBuf` pre-sizing.
    export ema_out_len: u32
    /// Shapes with no toJSON descriptor. Neither ID refers to a moving object.
    export object_proto_sid: u32
    export array_proto_sid: u32
    /// 2-way 256-entry table of verified compact clean shapes.
    export clean_meta: List[JsonCleanShapeMeta]
    /// Pre-quoted compact key bytes (`,"<key>":`) referenced by `clean_meta` (bounded by `JsonMaxCleanKeyBytes`).
    export clean_bytes: List[u8]
    /// Flat byte-offset pool referenced by `clean_meta[i].offs_base`.
    export clean_offs: List[u32]
    /// Flat property-slot pool referenced by `clean_meta[i].slots_base`.
    export clean_slots: List[u16]
}

/// Creates an empty, unallocated `JsonStringifyCache` backed by arena `a`.
export JsonStringifyCache.New(a: &Arena): JsonStringifyCache from a {
    return JsonStringifyCache(
        initialized: false,
        realm_id: realm.InvalidRealmId,
        subspace: 0,
        obj_proto_obj: 0,
        pub_shape_epoch: 0,
        ema_out_len: 0,
        object_proto_sid: 0,
        array_proto_sid: 0,
        clean_meta: List[JsonCleanShapeMeta].New(a),
        clean_bytes: List[u8].New(a),
        clean_offs: List[u32].New(a),
        clean_slots: List[u16].New(a),
    )
}

/// Clears all cached compact clean-shape metadata while preserving `ema_out_len`.
export JsonStringifyCache.ClearShapes(mut self) {
    self.object_proto_sid = 0
    self.array_proto_sid = 0
    cm := self.clean_meta.ItemsMut()
    for i in 0..cm.Len() {
        cm[i] = EmptyCleanShapeMeta
    }
    self.clean_bytes.Clear()
    self.clean_offs.Clear()
    self.clean_slots.Clear()
}

/// Lazily initializes `clean_meta` and invalidates cached shapes on realm, prototype, epoch, or cap change.
/// Returns `false` (after clearing cached shapes) during `PubPhaseSweeping` or `PublicShapeEpochUncacheable`.
export JsonStringifyCache.Prepare(mut self, realm_id: u32, subspace: u16, obj_proto_obj: u64, pub_shape_epoch: u32): bool {
    if pub_shape_epoch == halo.PublicShapeEpochUncacheable || (pub_shape_epoch & 7) == halo.PubPhaseSweeping {
        if self.initialized {
            self.ClearShapes()
        }
        self.pub_shape_epoch = halo.PublicShapeEpochUncacheable
        return false
    }
    if !self.initialized {
        self.clean_meta.Resize(JsonCleanShapeCacheSize, EmptyCleanShapeMeta) else {
            return false
        }
        self.initialized = true
        self.realm_id = realm_id
        self.subspace = subspace
        self.obj_proto_obj = obj_proto_obj
        self.pub_shape_epoch = pub_shape_epoch
        return true
    }
    if self.realm_id != realm_id ||
        self.subspace != subspace ||
        self.obj_proto_obj != obj_proto_obj ||
        self.pub_shape_epoch != pub_shape_epoch ||
        self.clean_bytes.Len() >= JsonMaxCleanKeyBytes {
        self.ClearShapes()
        self.realm_id = realm_id
        self.subspace = subspace
        self.obj_proto_obj = obj_proto_obj
        self.pub_shape_epoch = pub_shape_epoch
    }
    return true
}

/// Updates the agent-local EMA of `JSON.stringify` output byte lengths (clamped to `1 MiB`).
export JsonStringifyCache.RecordOutLen(mut self, out_len: int) {
    if out_len <= 0 {
        return
    }
    capped := if out_len > (1 << 20) { u32(1 << 20) } else { Trunc[u32](Cast[u64](out_len)) }
    if self.ema_out_len == 0 {
        self.ema_out_len = capped
    } else {
        self.ema_out_len = ((self.ema_out_len *% 3) +% capped) >> 2
    }
}

/// Direct-mapped `for..in` shape-keyed enum cache capacity (64 entries; ).
export const ForInCacheSize: int = 64
/// Bitmask for `ForInCacheSize`.
export const ForInCacheMask: u32 = 63
/// Maximum enumerable own string keys cached per fast shape in `ForInEnumCache`.
export const ForInMaxCachedKeys: int = 64
/// Maximum total pinned public key atoms stored across all `ForInEnumCache` entries.
export const ForInMaxAtomPool: int = 2048

/// `ForInCacheEntry.proto_kind`: `Object.create(null)` (`prototype == ProtoNull`).
export const ForInProtoNull: u8 = 0
/// `ForInCacheEntry.proto_kind`: 1-hop clean intrinsic prototype (`%Object.prototype%` -> `null`).
export const ForInProtoIntrinsic: u8 = 1
/// `ForInCacheEntry.proto_kind`: clean user prototype object (`p_idx`) whose prototype is `null` or `%Object.prototype%`.
export const ForInProtoObject: u8 = 2

/// One cached enumerable own-string-key list for a verified element-free ordinary fast shape .
/// Zero GC roots: `atoms` holds pinned public T14 string cell indices; every hit re-verifies prototype shapes
/// and zero prototype elements (`OffElements == 0`) to stay 100% sound under both named and indexed prototype mutations.
export struct ForInCacheEntry {
    /// Receiver shape id (0 = empty slot).
    export shape_id: u32
    /// Prototype chain kind (`ForInProtoNull`, `ForInProtoIntrinsic`, `ForInProtoObject`).
    export proto_kind: u8
    /// Intrinsic index when `proto_kind == ForInProtoIntrinsic`.
    export proto_intr: u16
    /// Pinned prototype cage index when `proto_kind == ForInProtoObject`.
    export proto_idx: u32
    /// Expected prototype shape id when `proto_kind != ForInProtoNull` (0 enumerable keys & 0 elements).
    export proto_shape_id: u32
    /// Expected `%Object.prototype%` shape id when `proto_kind == ForInProtoObject` (0 if prototype's proto is `null`).
    export grand_proto_sid: u32
    /// Starting index in `ForInEnumCache.atoms`.
    export atoms_base: u32
    /// Number of enumerable own string keys (`0..ForInMaxCachedKeys`).
    export key_count: u16
}

/// Empty sentinel entry for `ForInEnumCache`.
export const EmptyForInCacheEntry: ForInCacheEntry = ForInCacheEntry(
    shape_id: 0,
    proto_kind: ForInProtoNull,
    proto_intr: 0,
    proto_idx: 0,
    proto_shape_id: 0,
    grand_proto_sid: 0,
    atoms_base: 0,
    key_count: 0,
)

/// Agent-local shape-keyed `for..in` enumerable-key cache (lazily allocated on first `for..in`).
export view struct ForInEnumCache {
    /// True once `entries` (64 slots) has been lazily sized.
    export initialized: bool
    /// Bound realm id.
    export realm_id: u32
    /// Bound realm subspace.
    export realm_subspace: u16
    /// Last observed `OldCycle.PublicShapeEpoch` (invalidated on S20 public shape sweeps).
    export pub_shape_epoch: u32
    /// Last observed `Realm.ProtoVersion` (invalidated on prototype-chain mutations).
    export proto_version: u64
    /// Cached Array root shape for fast `KindPackedAny` state array allocation.
    export arr_root: u32
    /// Direct-mapped 64-entry shape table.
    export entries: List[ForInCacheEntry]
    /// Flat pool of pinned public T14 string key atoms referenced by `entries[i].atoms_base`.
    export atoms: List[u32]
    /// Lifetime cache-hit counter (for diagnostics & unit tests).
    export hits: u64
    /// Lifetime cache-fill counter (for diagnostics & unit tests).
    export fills: u64
}

/// Creates an empty, unallocated `ForInEnumCache` backed by arena `a`.
export ForInEnumCache.New(a: &Arena): ForInEnumCache from a {
    return ForInEnumCache(
        initialized: false,
        realm_id: realm.InvalidRealmId,
        realm_subspace: 0,
        pub_shape_epoch: 0,
        proto_version: 0,
        arr_root: 0,
        entries: List[ForInCacheEntry].New(a),
        atoms: List[u32].New(a),
        hits: 0,
        fills: 0,
    )
}

/// Clears all cached `for..in` shape entries and atom pool while retaining allocated list capacity.
export ForInEnumCache.Clear(mut self) {
    es := self.entries.ItemsMut()
    for i in 0..es.Len() {
        es[i] = EmptyForInCacheEntry
    }
    self.atoms.Clear()
    self.arr_root = 0
}

/// Lazily sizes `entries` and invalidates on realm, subspace, public shape epoch, or prototype-version changes.
/// Returns `false` during `PubPhaseSweeping` or `PublicShapeEpochUncacheable`.
export ForInEnumCache.Prepare(mut self, realm_id: u32, subspace: u16, pub_shape_epoch: u32, proto_version: u64): bool {
    if pub_shape_epoch == halo.PublicShapeEpochUncacheable || (pub_shape_epoch & 7) == halo.PubPhaseSweeping {
        if self.initialized {
            self.Clear()
        }
        self.pub_shape_epoch = halo.PublicShapeEpochUncacheable
        return false
    }
    if !self.initialized {
        self.entries.Resize(ForInCacheSize, EmptyForInCacheEntry) else {
            return false
        }
        self.initialized = true
        self.realm_id = realm_id
        self.realm_subspace = subspace
        self.pub_shape_epoch = pub_shape_epoch
        self.proto_version = proto_version
        return true
    }
    if self.realm_id != realm_id ||
        self.realm_subspace != subspace ||
        self.pub_shape_epoch != pub_shape_epoch ||
        self.proto_version != proto_version {
        self.Clear()
        self.realm_id = realm_id
        self.realm_subspace = subspace
        self.pub_shape_epoch = pub_shape_epoch
        self.proto_version = proto_version
    }
    return true
}
