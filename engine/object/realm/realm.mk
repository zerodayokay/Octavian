import exotic
import oct_base.hash
import oct_heap.cage
import oct_heap.cx
import oct_heap.data
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import protector
import shape
import string
import tuning

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + protector.Layer() + shape.Layer() + exotic.Layer() + tuning.Layer()
}

/// Sentinel invalid realm identifier inside `Realm.subspace_realms`.
export const InvalidRealmId: u32 = 0xFFFF_FFFF

/// No optional or experimental ECMAScript proposals enabled (`10-scope.md` SC2, SC3).
export const ProposalNone: u32 = 0

/// Enables the Stage 2.7 `ShadowRealm` global, intrinsics, and wrapped functions (`10-scope.md` SC3).
export const ProposalShadowRealm: u32 = 1 << 0

/// Host hook status: initialization succeeded (`06-embedding.md` 6.3, `L8-26`).
export const HostShadowRealmOk: u32 = 0
/// Host hook status: host explicitly requested a caller-realm `TypeError` (`06-embedding.md` 6.3, `L8-26`).
export const HostShadowRealmThrowTypeError: u32 = 1
/// Host hook status: host hit an allocation failure during initialization (`06-embedding.md` 6.3, `L8-26`).
export const HostShadowRealmOutOfMemory: u32 = 2
/// Host hook status: host hook raised or observed an abrupt pending exception (`06-embedding.md` 6.3, `L8-26`).
export const HostShadowRealmExc: u32 = 3

/// Host hook invoked by `HostInitializeShadowRealm` (`06-embedding.md` 6.3, `L8-26`).
/// Receives `(ctx, new_realm_id, realm_mgr)`. Returns a `HostShadowRealm*` status code.
export type HostShadowRealmFn = fn(u64, u32, mut Realm): u32

/// Host access-check hook invoked when a `WindowProxy` access crosses realms with unequal `origin_key`s (`06-embedding.md` 11.3, `BW5`).
/// Receives `(ctx, caller_realm_id, target_realm_id, proxy_val, target_val)`. Returns `true` iff access is permitted.
export type AccessCheckFn = fn(u64, u32, u32, word.Value, word.Value): bool

/// Host access-check hook slot declared on `Realm` (`06-embedding.md` 11.3, `L8-27`, exposed to hosts in `L8-08`).
export struct AccessCheckHooks {
    /// Host callback invoked when caller and target `origin_key`s differ (`none` denies cross-origin access by default).
    export check: ?AccessCheckFn
    /// Opaque host context word passed as the first argument to `check`.
    export ctx: u64
}

/// Default empty `AccessCheckHooks` (unequal origin keys are denied until a host installs an access-check callback).
export const NoAccessCheckHooks: AccessCheckHooks = AccessCheckHooks(check: none, ctx: 0)

/// Borrowed heap & shape context passed to `RealmInstallFn` so secondary realms install
/// builtins without an upward dependency (`CS41`, `L8-26`).
export view struct RealmInstallCtx {
    export s: mut string.StrHeap
    export ss: &shape.ShapeSpace
    export atoms: &string.AtomTable
    export types: &trusted.InstanceTypeTable
    export natives_base: u32
    export length_atom: u32
    export name_atom: u32
    export well_known: [15]u32
}

/// Callback registered by `builtins/install` to populate intrinsics & globals on secondary realms.
export type RealmInstallFn = fn(mut RealmInstallCtx, mut Realm): vm.Error!void

/// Parses a comma-separated list of proposal names (`"ShadowRealm"` etc.) into a `Proposal*` bitmask (`10-scope.md` SC2, SC3).
export ParseProposalsMask(csv: str): u32 {
    bs := csv.AsBytes()
    var mask: u32 = ProposalNone
    var i := 0
    for i < bs.Len() {
        for i < bs.Len() && (bs[i] == b',' || bs[i] == b' ' || bs[i] == b'\t' || bs[i] == b'\r' || bs[i] == b'\n') {
            i += 1
        }
        start := i
        for i < bs.Len() && bs[i] != b',' {
            i += 1
        }
        var end := i
        for end > start && (bs[end - 1] == b' ' || bs[end - 1] == b'\t' || bs[end - 1] == b'\r' || bs[end - 1] == b'\n') {
            end -= 1
        }
        tok := csv[start..end]
        if tok == "ShadowRealm" {
            mask = mask | ProposalShadowRealm
        }
    }
    return mask
}

/// Realm cells a realm's assumption table reserves: protectors, chain cells, global property cells and prototype infos.
const RealmMaxCells: u32 = 1 << 20

/// An intrinsic prototype is the reserved tag (word.TagReserved, 0xFFFF) over the intrinsic number, so no value
/// predicate, and no tracer of S12's prototype root slots, takes it for a reference (S3).
const IntrinsicProtoTagHi: u64 = 0xFFFF_0000_0000_0000
const IntrinsicProtoTagMask: u64 = 0xFFFF_FFFF_0000_0000

/// Null prototype sentinel for shapes with `null` `[[Prototype]]` (S3).
export const ProtoNull: u64 = word.Null

/// Encodes an intrinsic number into a shape's 64-bit `prototype` field (`S3`, distinct from object refs and `ProtoNull`).
export EncodeIntrinsicProto(id: IntrinsicId): u64 {
    return IntrinsicProtoTagHi | u64(u32(id))
}

/// Decodes an intrinsic number from a shape's 64-bit `prototype` field (`none` if object ref or null).
export DecodeIntrinsicProto(proto: u64): ?IntrinsicId {
    if (proto & IntrinsicProtoTagMask) != IntrinsicProtoTagHi {
        return none
    }
    return IntrinsicFromIndex(Trunc[u32](proto & 0xFFFF_FFFF))
}

/// Encodes a public or private object cage index into a shape's 64-bit `prototype` field (`S3`, `S12`).
export EncodeObjectProto(cage_idx: u32): u64 {
    return word.EncodeObjectUnchecked(cage_idx)
}

/// Returns true iff `proto` encodes a tagged heap object reference rather than an intrinsic number or `null`.
export IsObjectProto(proto: u64): bool {
    return word.IsObject(proto)
}

/// Single entry in the per-realm S15 prototype lookup cache (`01-values-objects.md` S15, §3.2).
/// Valid only while `chain_cell` remains valid (`CellValid`) in the prototype's realm.
export struct ProtoCacheEntry {
    /// True iff this slot holds a populated entry.
    export valid: bool
    /// True if lookup found the property on holder; false caches confirmed absence up the chain.
    export found: bool
    /// Shape id of the receiver.
    export shape_id: u32
    /// Property key searched for.
    export key: u32
    /// Chain validity-cell number guarding the prototype chain at insert time (VC3, S15).
    export chain_cell: u32
    /// Number of prototype hops from receiver to holder (`0` = own, `1` = direct proto, ...).
    export holder_depth: u16
    /// Descriptor array index on the holder shape (`0` when `found == false`).
    export desc_idx: u16
}

const EmptyProtoCacheEntry: ProtoCacheEntry = ProtoCacheEntry(
    valid: false,
    found: false,
    shape_id: 0,
    key: 0,
    chain_cell: protector.InvalidCellId,
    holder_depth: 0,
    desc_idx: 0,
)

/// Per-realm storage swapped atomically inside `Realm` when entering a secondary realm (`04 13.2`).
linear struct RealmCore {
    realm_id: u32
    subspace_id: u16
    owner_agent_id: u32
    /// Per-realm 32-bit origin-domain key (`06-embedding.md` 11.3, `oct_realm_set_origin_key`).
    origin_key: u32
    rec: vm.TrustedTable[u64]
    subspace_records: vm.TrustedTable[u64]
    subspace_realms: vm.TrustedTable[u32]
    subspace_realms_len: u32
    deps: protector.DepTable
    assumptions: protector.AssumptionTable
    /// The state words' committed length the record's `cells_mask` was last published for (SyncCellsMask).
    cells_len: u32
    protectors: protector.ProtectorRegistry
    global_object: exotic.GlobalObject
    intrinsics_sealed: bool
    intrinsics_frozen: bool
    proto_cache: [tuning.ProtoLookupCacheCap]ProtoCacheEntry
    /// Live realm prototype-chain validity cell, allocated lazily on first prototype IC/cache store .
    proto_chain_cell: u32
    /// Cached native `fn_index` of `%RegExp.prototype%.exec` (0 until populated).
    regexp_exec_fn_index: u32
    /// Cached native `fn_index` of `%RegExp.prototype%.test` (0 until populated).
    regexp_test_fn_index: u32
    regexp_history: RegExpHistory
}

/// VH B10 ECMAScript Realm record (`01-values-objects.md` VC2, S3, S4, S5, S15).
/// Holds all owned `RealmCore` entries (`peers[0]` = primary realm, `peers[1..]` = secondary agent realms,
/// `04-agents.md` 13.2, `13-builtins.md` 21) and tracks `active_idx`, switching `active_idx` without moving cores.
export linear view struct Realm {
    arena: &Arena
    alloc: &Alloc
    peers: HeapList[RealmCore]
    active_idx: int
    primary_id: u32
    next_realm_id: u32
    next_subspace_id: u16
    /// Shared backing-store table attached by `octavian.Cluster.Enter` (`none` when unattached in low-level tests).
    stores: ?mut data.Stores
    /// Shared cluster-wide backing-store table attached as `&data.Stores` (`none` when unattached).
    shared_stores: ?&data.Stores
    /// Optional owned shared backing-store table (for single-realm tests; released in `Realm.Release`).
    owned_stores: ?data.Stores
    /// Cluster `shared_memory` flag (`SX18`): when false, `SharedArrayBuffer` must not be exposed.
    shared_memory: bool
    /// Atomics coordination hook slots installed by `octavian` (`L6-04`).
    atomics_hooks: cx.AtomicsHooks
    /// Optional per-agent SharedArrayBuffer reservation cap in bytes (`04 14.2`, `RangeError` if exceeded).
    sab_budget_limit: ?u64
    /// Bytes reserved by `SharedArrayBuffer` creations charged to this agent (`04 14.2`).
    sab_reserved: u64
    /// Optional explicit HTML cross-origin-isolation bit (`06 6.5`; `none` defaults to `shared_memory`).
    cross_origin_isolated: ?bool
    /// Optional HTML agent cluster key used by `SZ5` SharedArrayBuffer structured cloning (`06 10`, `L6-14`).
    html_cluster_key: u64
    /// Cluster-wide publish upward hook slots installed by `octavian` (`L6-14`, `SZ8`).
    publish_hooks: cx.PublishHooks
    /// Enabled optional ECMAScript proposals bitmask (`10-scope.md` SC2, SC3).
    proposals_mask: u32
    /// Optional `HostInitializeShadowRealm` callback (`06-embedding.md` 6.3).
    shadow_realm_init_fn: ?HostShadowRealmFn
    /// Opaque context word passed to `shadow_realm_init_fn`.
    shadow_realm_init_ctx: u64
    /// Builtin installer function set by `builtins/install` for secondary realms (`L8-26`).
    install_fn: ?RealmInstallFn
    /// Host same-origin access-check hook slot for `WindowProxy` / cross-origin objects (`06 11.3`, `L8-27`).
    access_check_hooks: AccessCheckHooks
    /// Host `HostPromiseRejectionTracker` hook slot (`ECMA-262 27.5.1.9`, /).
    promise_rejection_hooks: PromiseRejectionHooks
    /// Whether `experimental_structs` is enabled (`10-scope.md` SC4, `L6-28`).
    experimental_structs: bool
}

RealmCore.New(
    a: &Arena,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    realm_id: u32,
    subspace_id: u16,
    agent_id: u32,
    host_global_proto: u64,
    secret: hash.Secret,
): vm.Error!RealmCore {
    if realm_id == InvalidRealmId {
        fail vm.RangeError
    }
    var subspaces := try vm.TrustedTable[u32].New(SubspaceMax, SubspaceInit, InvalidRealmId)
    onerr subspaces.Release()
    try CoverSubspace(&subspaces, subspace_id)
    _ = subspaces.Set(u32(subspace_id), realm_id)
    deps := try protector.DepTable.New(trusted.DefaultCodeTableMaxEntries, 256)
    onerr deps.Release()
    assumptions := try protector.AssumptionTable.New(a, RealmMaxCells, 512)
    onerr assumptions.Release()
    cells_len := assumptions.CommittedLen()
    gobj_owner := if agent.IsNone() { u32(0) } else { agent_id }
    gobj := try exotic.GlobalObject.New(a, ss, agent, host_global_proto, subspace_id, gobj_owner, secret)
    onerr gobj.Release()
    rec := try NewRecordWithGlobals(realm_id, deps.BaseAddr(), assumptions.StatesBase(), cells_len, gobj.DictBaseAddr(), gobj.ScopeBaseAddr())
    onerr rec.Release()
    subs := try vm.TrustedTable[u64].New(SubspaceMax, SubspaceInit, 0)
    onerr subs.Release()
    // This realm routes its own subspace to itself, and a primary realm is its own `primary` (A-23).
    try CoverSubspaceRecords(&subs, subspace_id)
    self_addr := rec.EntryAddr(0)
    _ = subs.Set(u32(subspace_id), self_addr)
    PublishSubspaces(&rec, &subs)
    if subspace_id == 0 {
        _ = rec.Set(WordPrimary, self_addr)
    }
    protectors := try protector.ProtectorRegistry.New(a)
    onerr protectors.Release()
    return RealmCore(
        realm_id: realm_id,
        subspace_id: subspace_id,
        owner_agent_id: agent_id,
        origin_key: 0,
        rec: rec,
        subspace_records: subs,
        subspace_realms: subspaces,
        subspace_realms_len: u32(subspace_id) +% 1,
        deps: deps,
        assumptions: assumptions,
        cells_len: cells_len,
        protectors: protectors,
        global_object: gobj,
        intrinsics_sealed: false,
        intrinsics_frozen: false,
        proto_cache: [EmptyProtoCacheEntry; tuning.ProtoLookupCacheCap],
        proto_chain_cell: protector.InvalidCellId,
        regexp_exec_fn_index: 0,
        regexp_test_fn_index: 0,
        regexp_history: EmptyRegExpHistory,
    )
}

/// Creates realm `realm_id` of subspace `subspace_id` in agent `agent_id` (VH B10; S3, S4, VC2): every intrinsic slot
/// `undefined` until the installer fills it, `subspace_realms` naming this realm for its own subspace, a dependency
/// table as large as the code table's index space (CT12.2), its assumption table and protector registry, its global
/// object with prototype `host_global_proto` (EX8), and an empty S15 cache. `agent` is the agent's shapes when the
/// global object's prototype is private, so its shape is agent-local (S12).
export Realm.New(
    a: &Arena,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    realm_id: u32,
    subspace_id: u16,
    agent_id: u32,
    host_global_proto: u64,
    secret: hash.Secret,
): vm.Error!Realm from a {
    core := try RealmCore.New(a, ss, agent, realm_id, subspace_id, agent_id, host_global_proto, secret)
    next_rid := if realm_id +% 1 == InvalidRealmId { InvalidRealmId } else { realm_id +% 1 }
    alloc := a.Alloc()
    var peers := HeapList[RealmCore].New(alloc)
    peers.Push(alloc, core) else err {
        core.Release()
        peers.FreeEmpty(alloc)
        fail err
    }
    return Realm(
        arena: a,
        alloc: alloc,
        peers: peers,
        active_idx: 0,
        primary_id: realm_id,
        next_realm_id: next_rid,
        next_subspace_id: subspace_id +% 1,
        stores: none,
        shared_stores: none,
        owned_stores: none,
        shared_memory: false,
        atomics_hooks: cx.NoAtomicsHooks,
        sab_budget_limit: none,
        sab_reserved: 0,
        cross_origin_isolated: none,
        html_cluster_key: 0,
        publish_hooks: cx.NoPublishHooks,
        proposals_mask: ProposalNone,
        shadow_realm_init_fn: none,
        shadow_realm_init_ctx: 0,
        install_fn: none,
        access_check_hooks: NoAccessCheckHooks,
        promise_rejection_hooks: NoPromiseRejectionHooks,
        experimental_structs: false,
    )
}

/// Creates a realm owning a `data.Stores` instance over `c` (`max_stores` entries), released in `Realm.Release` (for tests).
export Realm.NewWithStores(
    a: &Arena,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    id_realm: u32,
    id_subspace: u16,
    id_agent: u32,
    host_global_proto: u64,
    secret: hash.Secret,
    c: &cage.Cage,
    max_stores: u32,
): vm.Error!Realm from a {
    r := try Realm.New(a, ss, agent, id_realm, id_subspace, id_agent, host_global_proto, secret)
    st := data.Stores.New(a, c, max_stores) else err {
        r.Release()
        fail err
    }
    return AttachOwnedStores(r, st)
}

/// Creates a realm owning an isolated data-cage `data.Stores` window (`[start_page, start_page + window_pages)`) (`L6-06`).
export Realm.NewWithStoresRange(
    a: &Arena,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    id_realm: u32,
    id_subspace: u16,
    id_agent: u32,
    host_global_proto: u64,
    secret: hash.Secret,
    c: &cage.Cage,
    start_page: u32,
    window_pages: u32,
    max_stores: u32,
): vm.Error!Realm from a {
    r := try Realm.New(a, ss, agent, id_realm, id_subspace, id_agent, host_global_proto, secret)
    st := data.Stores.NewRange(a, c, start_page, window_pages, max_stores) else err {
        r.Release()
        fail err
    }
    return AttachOwnedStores(r, st)
}

AttachOwnedStores(r: Realm, st: data.Stores): Realm from r, st {
    Realm(
        arena,
        alloc,
        peers,
        active_idx,
        primary_id,
        next_realm_id,
        next_subspace_id,
        stores,
        shared_stores,
        owned_stores,
        shared_memory,
        atomics_hooks,
        sab_budget_limit,
        sab_reserved,
        cross_origin_isolated,
        html_cluster_key,
        publish_hooks,
        proposals_mask,
        shadow_realm_init_fn,
        shadow_realm_init_ctx,
        install_fn,
        access_check_hooks,
        promise_rejection_hooks,
        experimental_structs,
    ) := r
    if prev := owned_stores {
        prev.Close()
    }
    return Realm(
        arena: arena,
        alloc: alloc,
        peers: peers,
        active_idx: active_idx,
        primary_id: primary_id,
        next_realm_id: next_realm_id,
        next_subspace_id: next_subspace_id,
        stores: stores,
        shared_stores: shared_stores,
        owned_stores: some(st),
        shared_memory: shared_memory,
        atomics_hooks: atomics_hooks,
        sab_budget_limit: sab_budget_limit,
        sab_reserved: sab_reserved,
        cross_origin_isolated: cross_origin_isolated,
        html_cluster_key: html_cluster_key,
        publish_hooks: publish_hooks,
        proposals_mask: proposals_mask,
        shadow_realm_init_fn: shadow_realm_init_fn,
        shadow_realm_init_ctx: shadow_realm_init_ctx,
        install_fn: install_fn,
        access_check_hooks: access_check_hooks,
        promise_rejection_hooks: promise_rejection_hooks,
        experimental_structs: experimental_structs,
    )
}

Realm.Active(&self): &RealmCore from self {
    return &self.peers.Items()[self.active_idx]
}

Realm.ActiveMut(mut self): mut RealmCore from self {
    return mut self.peers.ItemsMut()[self.active_idx]
}

/// The address of this realm's record, the word `cx.realm` holds while the realm is current (CT12.1; Q1): fixed
/// from `New` to `Release`, never stored in a cage (C15).
export Realm.RecordAddr(&self): u64 {
    return self.Active().rec.EntryAddr(0)
}

/// The record word at `byte_off` (a `RealmRecord` offset; masked into the record), as generated code reads it: for
/// tests and the checking bins.
export Realm.RecordWord(&self, byte_off: int): u64 {
    return self.Active().rec.Get(Trunc[u32](byte_off >> 3))
}

/// Returns this realm's numeric identifier.
export Realm.Id(&self): u32 {
    return self.Active().realm_id
}

/// Returns this realm's S4 subspace number (`0` for the agent's primary realm).
export Realm.Subspace(&self): u16 {
    return self.Active().subspace_id
}

/// Returns the owning agent slot id.
export Realm.AgentId(&self): u32 {
    return self.Active().owner_agent_id
}

/// Attaches the cluster's shared backing-store table to this realm for `SharedArrayBuffer` (`L6-04`).
export Realm.AttachStores(mut self, stores: mut data.Stores into self) {
    self.stores = some(stores)
}

/// Detaches the shared backing-store table before the owning `Cluster` tears down `Stores`.
export Realm.DetachStores(mut self) {
    self.stores = none
}

/// True when a shared backing-store table is attached to or owned by this realm.
export Realm.HasStores(&self): bool {
    return self.stores.IsSome() || self.shared_stores.IsSome() || self.owned_stores.IsSome()
}

/// Enables or disables exposing `SharedArrayBuffer` in this realm (`SX18`).
export Realm.SetSharedMemory(mut self, enabled: bool) {
    self.shared_memory = enabled
}

/// True when the cluster `shared_memory` flag allows `SharedArrayBuffer` (`SX18`).
export Realm.SharedMemory(&self): bool {
    return self.shared_memory
}

/// Sets this realm's explicit HTML cross-origin-isolation state (`06 6.5`, `SZ5`).
export Realm.SetCrossOriginIsolated(mut self, isolated: bool) {
    self.cross_origin_isolated = some(isolated)
}

/// True when this realm is cross-origin isolated (`06 6.5`, `SZ5`; defaults to `shared_memory` when unset).
export Realm.CrossOriginIsolated(&self): bool {
    if iso := self.cross_origin_isolated {
        return iso
    }
    return self.shared_memory
}

/// Sets this realm's HTML agent cluster key used by `SZ5` SharedArrayBuffer structured serialization (`L6-14`).
export Realm.SetHtmlClusterKey(mut self, key: u64) {
    self.html_cluster_key = key
}

/// Returns this realm's HTML agent cluster key (`0` when unset).
export Realm.HtmlClusterKey(&self): u64 {
    return self.html_cluster_key
}

/// Installs the cluster-wide `PublishHooks` slots on this realm (`L6-14`, `SZ8`).
export Realm.SetPublishHooks(mut self, hooks: cx.PublishHooks) {
    self.publish_hooks = hooks
}

/// Reads this realm's `PublishHooks` slots (`L6-14`, `SZ8`).
export Realm.PublishHooks(&self): &cx.PublishHooks from self {
    return &self.publish_hooks
}

/// Installs the `Atomics` coordination hook slots on this realm (`L6-04`).
export Realm.SetAtomicsHooks(mut self, hooks: cx.AtomicsHooks) {
    self.atomics_hooks = hooks
}

/// Reads this realm's `Atomics` coordination hook slots.
export Realm.AtomicsHooks(&self): &cx.AtomicsHooks from self {
    return &self.atomics_hooks
}

/// Mutable view of this realm's `Atomics` coordination hook slots (used by `Atomics.pause` to update `pause_flag`).
export Realm.AtomicsHooksMut(mut self): mut cx.AtomicsHooks from self {
    return mut self.atomics_hooks
}

/// Sets the per-agent reservation limit (in bytes) for `SharedArrayBuffer` allocations (`none` removes the explicit cap).
export Realm.SetSabBudgetLimit(mut self, limit: ?u64) {
    self.sab_budget_limit = limit
}

/// Returns this realm's optional `SharedArrayBuffer` reservation limit in bytes.
export Realm.SabBudgetLimit(&self): ?u64 {
    return self.sab_budget_limit
}

/// Returns total bytes reserved by `SharedArrayBuffer` creations charged to this agent.
export Realm.SabReserved(&self): u64 {
    return self.sab_reserved
}

/// Charges external guarded linear-memory bytes (e.g. `WebAssembly.Memory`) against `sab_reserved` (`[B-6]`).
export Realm.ChargeSabReserved(mut self, bytes: u64) {
    self.sab_reserved = self.sab_reserved +% bytes
}

/// Releases external guarded linear-memory bytes from `sab_reserved` (`[B-6]`).
export Realm.ReleaseSabReserved(mut self, bytes: u64) {
    if self.sab_reserved >= bytes {
        self.sab_reserved = self.sab_reserved -% bytes
    } else {
        self.sab_reserved = 0
    }
}

/// Checks whether reserving `reservation_bytes` for a new `SharedArrayBuffer` would exceed this agent's budget (`04 14.2`).
export Realm.CanReserveSab(&self, reservation_bytes: u64): bool {
    if limit := self.sab_budget_limit {
        if reservation_bytes > limit || self.sab_reserved > limit - reservation_bytes {
            return false
        }
    }
    return true
}

/// Allocates a shared backing store charged to this agent's reservation budget (`04 14.2`, `02 7`).
/// Reserves `max_len` against `sab_budget_limit` (when set) before calling `Stores.AllocateWith`.
export Realm.AllocateSharedStore(mut self, c: &cage.Cage, rt: &vm.ReservationTable, byte_len: u64, max_len: u64, flags: u8): vm.Error!trusted.StoreIndex {
    if !self.CanReserveSab(max_len) {
        fail vm.RangeError
    }
    owner_agent_id := self.Active().owner_agent_id
    if s := mut self.stores {
        idx := try s.AllocateWith(c, rt, owner_agent_id, byte_len, max_len, flags)
        self.sab_reserved = self.sab_reserved + max_len
        return idx
    }
    if s := self.shared_stores {
        idx := try s.AllocateWith(c, rt, owner_agent_id, byte_len, max_len, flags)
        self.sab_reserved = self.sab_reserved + max_len
        return idx
    }
    if s := mut self.owned_stores {
        idx := try s.AllocateWith(c, rt, owner_agent_id, byte_len, max_len, flags)
        self.sab_reserved = self.sab_reserved + max_len
        return idx
    }
    fail vm.Unsupported
}

/// Grows a growable shared backing store via `Stores.Resize` (`04 14.6`).
export Realm.ResizeSharedStore(mut self, c: &cage.Cage, rt: &vm.ReservationTable, idx: trusted.StoreIndex, new_len: u64): vm.Error!void {
    if s := mut self.stores {
        try s.Resize(c, rt, idx, new_len)
        return
    }
    if s := self.shared_stores {
        try s.Resize(c, rt, idx, new_len)
        return
    }
    if s := mut self.owned_stores {
        try s.Resize(c, rt, idx, new_len)
        return
    }
    fail vm.Unsupported
}

/// Reads the current byte length of a shared backing store using SeqCst ordering (`04 14.6`, `13 12`).
export Realm.SharedStoreByteLength(&self, idx: trusted.StoreIndex): u64 {
    if s := &self.stores {
        return s.Table().ByteLength(idx)
    }
    if s := self.shared_stores {
        return s.Table().ByteLength(idx)
    }
    if s := &self.owned_stores {
        return s.Table().ByteLength(idx)
    }
    return 0
}

/// Reads the `StoreView` (`offset` Relaxed, `byte_len` Acquire) of a shared backing store (`04 14.3`).
export Realm.SharedStoreView(&self, idx: trusted.StoreIndex): trusted.StoreView {
    if s := &self.stores {
        return s.Table().View(idx)
    }
    if s := self.shared_stores {
        return s.Table().View(idx)
    }
    if s := &self.owned_stores {
        return s.Table().View(idx)
    }
    return trusted.StoreView(offset: 0, byte_len: 0)
}

/// Reads the immutable maximum byte length of a shared backing store.
export Realm.SharedStoreMaxByteLength(&self, idx: trusted.StoreIndex): u64 {
    if s := &self.stores {
        return s.Table().MaxByteLength(idx)
    }
    if s := self.shared_stores {
        return s.Table().MaxByteLength(idx)
    }
    if s := &self.owned_stores {
        return s.Table().MaxByteLength(idx)
    }
    return 0
}

/// Reads the data-cage flags of a shared backing store (`StoreFlagShared`, `StoreFlagResizable`).
export Realm.SharedStoreFlags(&self, idx: trusted.StoreIndex): u8 {
    if s := &self.stores {
        return s.Table().Flags(idx)
    }
    if s := self.shared_stores {
        return s.Table().Flags(idx)
    }
    if s := &self.owned_stores {
        return s.Table().Flags(idx)
    }
    return 0
}

/// Reads the generation of a shared backing store.
export Realm.SharedStoreGeneration(&self, idx: trusted.StoreIndex): u32 {
    if s := &self.stores {
        return s.Table().Generation(idx)
    }
    if s := self.shared_stores {
        return s.Table().Generation(idx)
    }
    if s := &self.owned_stores {
        return s.Table().Generation(idx)
    }
    return 0
}

/// Increments the reference count on live shared backing store `idx` (`XM2`, `SZ5`).
export Realm.RetainSharedStore(mut self, idx: trusted.StoreIndex): bool {
    if s := mut self.stores {
        return s.Retain(idx)
    }
    if s := self.shared_stores {
        return s.Retain(idx)
    }
    if s := mut self.owned_stores {
        return s.Retain(idx)
    }
    return false
}

/// Drops one reference to shared backing store `idx`, freeing it when the count reaches 0 (`XM2`, `SZ5`).
export Realm.ReleaseSharedStore(mut self, c: &cage.Cage, rt: &vm.ReservationTable, idx: trusted.StoreIndex): bool {
    if s := mut self.stores {
        return s.ReleaseShared(c, rt, idx)
    }
    if s := self.shared_stores {
        return s.ReleaseShared(c, rt, idx)
    }
    if s := mut self.owned_stores {
        return s.ReleaseShared(c, rt, idx)
    }
    return false
}

/// Validates that `idx` names a live, non-detached, shared backing store whose generation matches `expected_gen`.
export Realm.IsValidLiveSharedStore(&self, idx: trusted.StoreIndex, expected_gen: u32): bool {
    if s := &self.stores {
        if e := s.Table().GetExact(idx) {
            return (e.flags & trusted.StoreFlagLive) != 0 &&
                (e.flags & trusted.StoreFlagDetached) == 0 &&
                (e.flags & trusted.StoreFlagShared) != 0 &&
                e.refs > 0 &&
                e.generation == expected_gen
        }
        return false
    }
    if s := self.shared_stores {
        if e := s.Table().GetExact(idx) {
            return (e.flags & trusted.StoreFlagLive) != 0 &&
                (e.flags & trusted.StoreFlagDetached) == 0 &&
                (e.flags & trusted.StoreFlagShared) != 0 &&
                e.refs > 0 &&
                e.generation == expected_gen
        }
        return false
    }
    if s := &self.owned_stores {
        if e := s.Table().GetExact(idx) {
            return (e.flags & trusted.StoreFlagLive) != 0 &&
                (e.flags & trusted.StoreFlagDetached) == 0 &&
                (e.flags & trusted.StoreFlagShared) != 0 &&
                e.refs > 0 &&
                e.generation == expected_gen
        }
        return false
    }
    return false
}

/// Installs an intrinsic in its record word (CT12.1), before the moving nursery attaches.
export Realm.SetIntrinsic(mut self, id: IntrinsicId, val: word.Value): bool {
    c := self.ActiveMut()
    if c.intrinsics_sealed {
        return false
    }
    return c.rec.Set(IntrinsicWord(u32(id)), val)
}

/// Refuses subsequent intrinsic installation when the agent attaches its moving nursery ( (5)).
export Realm.SealIntrinsics(mut self) {
    self.ActiveMut().intrinsics_sealed = true
}

/// Marks whether `FreezeIntrinsics()` has been applied to this realm.
export Realm.SetIntrinsicsFrozen(mut self, frozen: bool) {
    self.ActiveMut().intrinsics_frozen = frozen
}

/// Returns true iff `FreezeIntrinsics()` is active on the current realm.
export Realm.IntrinsicsFrozen(&self): bool {
    return self.Active().intrinsics_frozen
}

/// Collector only: rewrites an intrinsic word to name the same object after relocation.
export Realm.RewriteIntrinsic(mut self, id: IntrinsicId, val: word.Value) {
    _ = self.ActiveMut().rec.Set(IntrinsicWord(u32(id)), val)
}

/// True if the primary realm's routing table contains only itself.
export Realm.IsSoleRealm(&self): bool {
    c := self.Active()
    return self.peers.Len() == 1 && c.subspace_id == 0 && c.subspace_realms_len == 1 && c.subspace_realms.Get(0) == c.realm_id
}

/// Resolves an intrinsic number in this realm's own intrinsic table, the record's words (`CT12.1`, `S3`). Every
/// u8 number is inside the record, so the table's mask never moves it.
export Realm.GetIntrinsic(&self, id: IntrinsicId): word.Value {
    return self.Active().rec.Get(IntrinsicWord(u32(id)))
}

/// Lengthens `realms` to hold an entry for `subspace`, the new entries naming no realm (S4, VC2; ruling Q7).
/// A subspace is 16 bits, so the table never passes 65,536 entries.
CoverSubspace(realms: &vm.TrustedTable[u32], subspace: u16): OutOfMemory!void {
    for u32(subspace) >= realms.CommittedLen() {
        _ = realms.Grow(InvalidRealmId) else {
            fail OutOfMemory
        }
    }
}

/// Lengthens the trusted subspace table to hold an entry for `subspace`, by doubling (as CoverSubspace; S4, VC2): the
/// new entries read 0, no realm. A commit the OS refuses is out of memory; the table's maximum covers every subspace.
CoverSubspaceRecords(subs: &vm.TrustedTable[u64], subspace: u16): OutOfMemory!void {
    for u32(subspace) >= subs.CommittedLen() {
        _ = subs.GrowZeroed() else {
            fail OutOfMemory
        }
    }
}

/// Publishes the subspace table's base and mask in the record, after every growth (SX8: the mask is the committed
/// length's, so a subspace past it masks to a committed entry).
PublishSubspaces(rec: &vm.TrustedTable[u64], subs: &vm.TrustedTable[u64]) {
    _ = rec.Set(WordSubspaceBase, subs.EntryAddr(0))
    _ = rec.Set(WordSubspaceMask, u64(subs.CommittedLen() -% 1))
}

RealmCore.RegisterSubspaceRealm(mut self, subspace: u16, target_realm_id: u32, target_record: u64): OutOfMemory!void {
    try CoverSubspace(&self.subspace_realms, subspace)
    try CoverSubspaceRecords(&self.subspace_records, subspace)
    _ = self.subspace_realms.Set(u32(subspace), target_realm_id)
    if u32(subspace) +% 1 > self.subspace_realms_len {
        self.subspace_realms_len = u32(subspace) +% 1
    }
    _ = self.subspace_records.Set(u32(subspace), target_record)
    PublishSubspaces(&self.rec, &self.subspace_records)
    if subspace == 0 {
        _ = self.rec.Set(WordPrimary, target_record)
    }
}

LinkPeerCore(a: mut RealmCore, b: mut RealmCore): OutOfMemory!void {
    try a.RegisterSubspaceRealm(b.subspace_id, b.realm_id, b.rec.EntryAddr(0))
    try b.RegisterSubspaceRealm(a.subspace_id, a.realm_id, a.rec.EntryAddr(0))
}

/// Registers realm `target_realm_id`, whose record is at `target_record`, at `subspace` in both routing tables,
/// growing them (S4, VC2); subspace 0's record becomes this realm's `primary` (A-23). Both tables grow before either
/// is written, so a failure leaves them agreeing: the new entries name no realm in either.
export Realm.RegisterSubspaceRealm(mut self, subspace: u16, target_realm_id: u32, target_record: u64): OutOfMemory!void {
    c := self.ActiveMut()
    try c.RegisterSubspaceRealm(subspace, target_realm_id, target_record)
}

/// Bidirectional wiring between two realms in the same agent (`self` and `other`), linking both subspaces
/// into each realm's routing tables so either realm resolves shapes of both subspaces (S3, S4, VC2).
export Realm.LinkPeerRealm(mut self, other: mut Realm): OutOfMemory!void {
    try LinkPeerCore(self.ActiveMut(), other.ActiveMut())
}

/// Looks up the target realm id responsible for `shape_subspace` via `self.subspace_realms[s]` (S4, VC2): one bounded
/// load, and no realm for a subspace past the table.
export Realm.SubspaceRealmId(&self, shape_subspace: u16): u32 {
    c := self.Active()
    if u32(shape_subspace) >= c.subspace_realms_len {
        return InvalidRealmId
    }
    return c.subspace_realms.Get(u32(shape_subspace))
}

/// Resolves shape `rec`'s prototype as seen from this realm, the current one (S3, S4, CT12.1, VC2): an intrinsic number
/// resolves in the realm of the shape's subspace, `self.subspace_realms[s]`, which the caller passes as `subspace_realm`
/// (none if that is not it); an object prototype is itself; anything else is null.
export Realm.ResolveShapePrototype(&self, rec: &trusted.ShapeRecord, subspace_realm: &Realm): ?word.Value {
    if intr_id := DecodeIntrinsicProto(rec.prototype) {
        if self.SubspaceRealmId(rec.realm_subspace) != subspace_realm.Active().realm_id {
            return none
        }
        return some(subspace_realm.GetIntrinsic(intr_id))
    }
    if IsObjectProto(rec.prototype) {
        return some(rec.prototype)
    }
    return some(word.Null)
}

/// Resolves shape `rec`'s prototype across any realm owned by this agent (`self` or its secondary peers, `04 13.2`).
export Realm.ResolveShapePrototypeOwned(&self, rec: &trusted.ShapeRecord): ?word.Value {
    if intr_id := DecodeIntrinsicProto(rec.prototype) {
        target_id := self.SubspaceRealmId(rec.realm_subspace)
        if target_id == InvalidRealmId {
            return none
        }
        return self.GetIntrinsicIn(target_id, intr_id)
    }
    if IsObjectProto(rec.prototype) {
        return some(rec.prototype)
    }
    return some(word.Null)
}

/// Returns the S15 cache slot of `(shape_id, key)`: a cache index needs spreading, not flood resistance, since a
/// collision only evicts.
ProtoCacheSlot(shape_id: u32, key: u32): int {
    return Cast[int](trusted.Mix64((u64(shape_id) << 32) | u64(key)) & u64(tuning.ProtoLookupCacheCap - 1))
}

/// Probes this realm's S15 cache for `(shape_id, key)` (S5, S15). An entry counts only while its chain cell holds in
/// `chain_realm`, the realm of the receiver shape's subspace (VC2), which may be this realm itself.
export Realm.LookupProtoCache(&self, shape_id: u32, key: u32, chain_realm: &Realm): ?ProtoCacheEntry {
    ent := self.Active().proto_cache[ProtoCacheSlot(shape_id, key)]
    if !ent.valid || ent.shape_id != shape_id || ent.key != key || !chain_realm.Active().assumptions.IsValid(ent.chain_cell) {
        return none
    }
    return some(ent)
}

/// Inserts or overwrites an entry in this realm's S15 prototype lookup cache (`S5`, `S15`).
export Realm.StoreProtoCache(
    mut self,
    shape_id: u32,
    key: u32,
    chain_cell: u32,
    holder_depth: u16,
    desc_idx: u16,
    found: bool,
) {
    self.ActiveMut().proto_cache[ProtoCacheSlot(shape_id, key)] = ProtoCacheEntry(
        valid: true,
        found: found,
        shape_id: shape_id,
        key: key,
        chain_cell: chain_cell,
        holder_depth: holder_depth,
        desc_idx: desc_idx,
    )
}

/// Drops all S15 prototype lookup cache entries across every realm owned by this agent (shape reclamation).
export Realm.ClearAllProtoCaches(mut self) {
    ps := self.peers.ItemsMut()
    for i in 0..ps.Len() {
        ps[i].proto_cache = [EmptyProtoCacheEntry; tuning.ProtoLookupCacheCap]
    }
}

/// Drops all S15 prototype lookup cache entries guarded by `broken_chain_cell` (S15: "dropped when cell is replaced").
export Realm.DropProtoCacheForCell(mut self, broken_chain_cell: u32): u32 {
    return self.ActiveMut().DropProtoCacheForCellCore(broken_chain_cell)
}

RealmCore.DropProtoCacheForCellCore(mut self, broken_chain_cell: u32): u32 {
    var dropped: u32 = 0
    for i in 0..tuning.ProtoLookupCacheCap {
        if self.proto_cache[i].valid && self.proto_cache[i].chain_cell == broken_chain_cell {
            self.proto_cache[i] = EmptyProtoCacheEntry
            dropped = dropped +% 1
        }
    }
    return dropped
}

/// Ensures code dependency byte for `code_index` is committed in this realm's `DepTable`.
export Realm.EnsureCodeDepCommitted(mut self, code_index: u32): vm.Error!void {
    try self.ActiveMut().deps.EnsureCommitted(code_index)
}

/// Reads this realm's dependency byte for `code_index` (`DepUnvalidated`, `DepValid`, or `DepInvalid`).
export Realm.ReadCodeDep(&self, code_index: u32): u8 {
    return self.Active().deps.Get(code_index)
}

/// Republishes the record's `cells_mask` when the state words grew (VC1's mask). Every method that lends
/// `self.assumptions` mutably calls it on every exit, failures included: a mask left below the committed length would
/// alias a new cell's number onto an older cell's state word, so a guard could read a broken cell as valid.
RealmCore.SyncCellsMask(mut self) {
    len := self.assumptions.CommittedLen()
    if len != self.cells_len {
        self.cells_len = len
        _ = self.rec.Set(WordCellsMask, u64(len -% 1))
    }
}

RealmCore.ValidateCodeCore(mut self, code_index: u32, cell_ids: []u32): vm.Error!bool {
    defer self.SyncCellsMask()
    return try self.assumptions.ValidateCode(mut self.deps, code_index, self.realm_id, cell_ids)
}

RealmCore.InvalidateAssumptionCore(mut self, cell_id: u32, current_epoch: u64): bool {
    defer self.SyncCellsMask()
    _ = self.DropProtoCacheForCellCore(cell_id)
    return self.assumptions.InvalidateCell(cell_id, &self.deps, current_epoch)
}

RealmCore.OnDefineWatchedPropertyCore(mut self, target_id: u64, key: u32, current_epoch: u64): u32 {
    defer self.SyncCellsMask()
    return self.protectors.OnDefineProperty(target_id, key, mut self.assumptions, &self.deps, current_epoch)
}

RealmCore.OnDefineWatchedIndexCore(mut self, target_id: u64, current_epoch: u64): u32 {
    defer self.SyncCellsMask()
    return self.protectors.OnDefineIndexedProperty(target_id, mut self.assumptions, &self.deps, current_epoch)
}

RealmCore.DefineGlobalPropertyCore(mut self, key: u32, val: word.Value, attrs: u8, obj_shape: u32, current_epoch: u64): vm.Error!?protector.GlobalCellLookup {
    defer self.SyncCellsMask()
    return try self.global_object.DefineGlobalProperty(key, val, attrs, obj_shape, mut self.assumptions, &self.deps, current_epoch)
}

RealmCore.SetGlobalBindingCore(mut self, key: u32, val: word.Value, obj_shape: u32, create_if_missing: bool, current_epoch: u64): vm.Error!exotic.GlobalWriteResult {
    defer self.SyncCellsMask()
    return try self.global_object.SetBinding(key, val, obj_shape, create_if_missing, mut self.assumptions, &self.deps, current_epoch)
}

RealmCore.DeclareScriptLexicalCore(mut self, key: u32, is_const: bool): vm.Error!bool {
    defer self.SyncCellsMask()
    return try self.global_object.DeclareScriptLexical(key, is_const, mut self.assumptions)
}

RealmCore.InitializeScriptLexicalCore(mut self, key: u32, val: word.Value, obj_shape: u32, current_epoch: u64): vm.Error!?u32 {
    defer self.SyncCellsMask()
    return try self.global_object.InitializeScriptLexical(key, val, obj_shape, mut self.assumptions, &self.deps, current_epoch)
}

/// Validates `code_index` against validity cells `cell_ids` in this realm's assumption & dependency tables.
export Realm.ValidateCode(mut self, code_index: u32, cell_ids: []u32): vm.Error!bool {
    return try self.ActiveMut().ValidateCodeCore(code_index, cell_ids)
}

/// Breaks validity cell `cell_id` in this realm (`deps` + `proto_cache` invalidated).
export Realm.InvalidateAssumption(mut self, cell_id: u32, current_epoch: u64): bool {
    return self.ActiveMut().InvalidateAssumptionCore(cell_id, current_epoch)
}

/// Checks whether VC6 protector `protector_id` holds in this realm.
export Realm.IsProtectorIntact(&self, protector_id: u32): bool {
    return protector.IsProtectorIntact(&self.Active().assumptions, protector_id)
}

/// Checks whether validity cell `cell_id` (protector, intrinsic chain cell, or dynamic cell) holds in this realm .
export Realm.IsAssumptionValid(&self, cell_id: u32): bool {
    return self.Active().assumptions.IsValid(cell_id)
}

/// Returns the active realm's monotonic prototype-chain version .
export Realm.ProtoVersion(&self): u64 {
    return self.Active().rec.Get(WordProtoVersion)
}

/// Returns the cached native `fn_index` of `%RegExp.prototype%.exec` for the active realm (`0` if uncached).
export Realm.RegExpExecFnIndex(&self): u32 {
    return self.Active().regexp_exec_fn_index
}

/// Records the cached native `fn_index` of `%RegExp.prototype%.exec` for the active realm .
export Realm.SetRegExpExecFnIndex(mut self, fn_index: u32) {
    self.ActiveMut().regexp_exec_fn_index = fn_index
}

/// Returns the cached native `fn_index` of `%RegExp.prototype%.test` for the active realm (`0` if uncached).
export Realm.RegExpTestFnIndex(&self): u32 {
    return self.Active().regexp_test_fn_index
}

/// Records the cached native `fn_index` of `%RegExp.prototype%.test` for the active realm .
export Realm.SetRegExpTestFnIndex(mut self, fn_index: u32) {
    self.ActiveMut().regexp_test_fn_index = fn_index
}

/// Returns a live prototype-chain validity cell for the active realm, allocating one lazily if needed .
export Realm.EnsureProtoChainCell(mut self): ?u32 {
    core := self.ActiveMut()
    if core.proto_chain_cell != protector.InvalidCellId && core.assumptions.IsValid(core.proto_chain_cell) {
        return some(core.proto_chain_cell)
    }
    fresh := core.assumptions.AllocCell() else {
        return none
    }
    core.proto_chain_cell = fresh
    core.SyncCellsMask()
    return some(fresh)
}

/// Invalidates the active realm's prototype-chain validity cell, drops dependent `proto_cache` entries, and bumps
/// `proto_version` . Called on any prototype layout or `[[Prototype]]` mutation.
export Realm.InvalidateProtoChain(mut self, current_epoch: u64): bool {
    core := self.ActiveMut()
    _ = core.rec.Set(WordProtoVersion, core.rec.Get(WordProtoVersion) +% 1)
    if core.proto_chain_cell == protector.InvalidCellId {
        return false
    }
    old := core.proto_chain_cell
    core.proto_chain_cell = protector.InvalidCellId
    return core.InvalidateAssumptionCore(old, current_epoch)
}

/// Registers a global VC6 watched key in this realm's protector registry.
export Realm.RegisterWatchedKey(mut self, key: u32, protector_id: u32): OutOfMemory!bool {
    return try self.ActiveMut().protectors.RegisterWatchedKey(key, protector_id)
}

/// Registers a specific VC6 watched descriptor rule in this realm's protector registry.
export Realm.RegisterWatchedProperty(mut self, target_id: u64, key: u32, protector_id: u32): OutOfMemory!bool {
    return try self.ActiveMut().protectors.RegisterWatchedProperty(target_id, key, protector_id)
}

/// Triggers VC6 watch checks when a property is defined inside this realm.
export Realm.OnDefineWatchedProperty(mut self, target_id: u64, key: u32, current_epoch: u64): u32 {
    return self.ActiveMut().OnDefineWatchedPropertyCore(target_id, key, current_epoch)
}

/// Triggers VC6 `no-elements` watch check when an indexed property is defined inside this realm.
export Realm.OnDefineWatchedIndex(mut self, target_id: u64, current_epoch: u64): u32 {
    return self.ActiveMut().OnDefineWatchedIndexCore(target_id, current_epoch)
}

/// The EX8 global object, including its dictionary and script scope.
export Realm.GlobalObject(&self): &exotic.GlobalObject from self {
    return &self.Active().global_object
}

/// The EX8 global object for the collector's value rewrites.
export Realm.GlobalObjectMut(mut self): mut exotic.GlobalObject from self {
    return mut self.ActiveMut().global_object
}

/// Defines a named global property on this realm's EX8 global object. A caller storing a nursery reference must
/// register the returned root slot (CT6.3a).
export Realm.DefineGlobalProperty(
    mut self,
    key: u32,
    val: word.Value,
    attrs: u8,
    obj_shape: u32,
    current_epoch: u64,
): vm.Error!?protector.GlobalCellLookup {
    return try self.ActiveMut().DefineGlobalPropertyCore(key, val, attrs, obj_shape, current_epoch)
}

/// Deletes a configurable named global property from this realm's EX8 global object .
export Realm.DeleteGlobalProperty(mut self, key: u32, current_epoch: u64): bool {
    core := self.ActiveMut()
    defer core.SyncCellsMask()
    return core.global_object.DeleteGlobalProperty(key, mut core.assumptions, &core.deps, current_epoch)
}

/// Trusted-space base address of the active realm's `global_dict` cell table (`RealmRecord.dict_base`).
export Realm.GlobalDictBaseAddr(&self): u64 {
    return self.Active().global_object.DictBaseAddr()
}

/// Trusted-space base address of the active realm's `script_scope` cell table (`RealmRecord.scope_base`).
export Realm.ScriptScopeBaseAddr(&self): u64 {
    return self.Active().global_object.ScopeBaseAddr()
}

/// Fast-path direct GlobalCell IC read : checks active realm id and reads slot in one call.
export Realm.FastReadGlobalCell(&self, expected_realm_id: u32, is_scope: bool, slot: u32, expected_key: u32, expected_scope_len: u32): ?word.Value {
    core := self.Active()
    if core.realm_id != expected_realm_id {
        return none
    }
    return core.global_object.FastReadSlot(is_scope, slot, expected_key, expected_scope_len)
}

/// Fast-path direct GlobalCell IC write : checks active realm id and writes slot with VC7 generalization.
export Realm.FastWriteGlobalCell(
    mut self,
    expected_realm_id: u32,
    is_scope: bool,
    slot: u32,
    expected_key: u32,
    expected_scope_len: u32,
    val: word.Value,
    obj_shape: u32,
    current_epoch: u64,
): ?exotic.GlobalWriteResult {
    core := self.ActiveMut()
    if core.realm_id != expected_realm_id {
        return none
    }
    defer core.SyncCellsMask()
    return core.global_object.FastWriteSlot(is_scope, slot, expected_key, expected_scope_len, val, obj_shape, mut core.assumptions, &core.deps, current_epoch)
}

/// Resolves a live, initialized global binding slot for monomorphic GlobalCell IC attachment .
export Realm.LookupGlobalCellSlot(&self, key: u32): ?(is_scope: bool, slot: u32, writable: bool, scope_len: u32) {
    return self.Active().global_object.LookupGlobalSlot(key)
}

/// Reads a global binding in this realm (`script_scope` consulted before `global_dict`, EX8).
export Realm.GetGlobalBinding(&self, key: u32): exotic.GlobalReadResult {
    return self.Active().global_object.GetBinding(key)
}

/// Writes a global binding in this realm (`script_scope` consulted before `global_dict`, EX8 / VC7). A caller storing
/// a nursery reference must use the successful result's binding kind and slot to register the root (CT6.3a).
export Realm.SetGlobalBinding(
    mut self,
    key: u32,
    val: word.Value,
    obj_shape: u32,
    create_if_missing: bool,
    current_epoch: u64,
): vm.Error!exotic.GlobalWriteResult {
    return try self.ActiveMut().SetGlobalBindingCore(key, val, obj_shape, create_if_missing, current_epoch)
}

/// False when GlobalDeclarationInstantiation step 3 would refuse top-level lexical name `key` (16.1.7: a lexical
/// binding of that name exists, or a non-configurable global property), so a script can check every name before it
/// creates any binding.
export Realm.CanDeclareScriptLexical(&self, key: u32): bool {
    return self.Active().global_object.CanDeclareLexical(key)
}

/// Declares top-level lexical binding `key` (let, const or class) in the script scope, uninitialized (16.1.7
/// step 15.b); false when GlobalDeclarationInstantiation step 3 refuses the name.
export Realm.DeclareScriptLexical(mut self, key: u32, is_const: bool): vm.Error!bool {
    return try self.ActiveMut().DeclareScriptLexicalCore(key, is_const)
}

/// Initializes script-scope binding `key` to `val` (InitializeReferencedBinding), returning its root slot.
/// Returns none when it is not an uninitialized lexical binding. A caller storing a nursery reference must
/// register the returned slot (CT6.3a).
export Realm.InitializeScriptLexical(
    mut self,
    key: u32,
    val: word.Value,
    obj_shape: u32,
    current_epoch: u64,
): vm.Error!?u32 {
    return try self.ActiveMut().InitializeScriptLexicalCore(key, val, obj_shape, current_epoch)
}

/// Returns the EX8 global object's exotic shape id.
export Realm.GlobalShapeId(&self): u32 {
    return self.Active().global_object.ShapeId()
}

/// Returns the enabled proposal bitmask (`Proposal*`, `10-scope.md` SC2, SC3).
export Realm.ProposalsMask(&self): u32 {
    return self.proposals_mask
}

/// Sets the enabled proposal bitmask (`10-scope.md` SC2, SC3).
export Realm.SetProposalsMask(mut self, mask: u32) {
    self.proposals_mask = mask
}

/// True iff the `ShadowRealm` proposal is enabled (`10-scope.md` SC3).
export Realm.ShadowRealmEnabled(&self): bool {
    return (self.proposals_mask & ProposalShadowRealm) != 0
}

/// Enables or disables the `ShadowRealm` proposal bit on this realm.
export Realm.SetShadowRealmEnabled(mut self, enabled: bool) {
    mask := if enabled { self.proposals_mask | ProposalShadowRealm } else { self.proposals_mask & ~ProposalShadowRealm }
    self.proposals_mask = mask
}

/// Enables or disables `experimental_structs` on this realm (`10-scope.md` SC4, `L6-28`).
export Realm.SetExperimentalStructs(mut self, enabled: bool) {
    self.experimental_structs = enabled
}

/// True iff `experimental_structs` is enabled on this realm (`10-scope.md` SC4, `L6-28`).
export Realm.ExperimentalStructs(&self): bool {
    return self.experimental_structs
}

/// Returns the active realm's 32-bit origin-domain key (`06-embedding.md` 11.3, `L8-27`).
export Realm.OriginKey(&self): u32 {
    return self.Active().origin_key
}

/// Updates the active realm's 32-bit origin-domain key (`06-embedding.md` 11.3, `oct_realm_set_origin_key`).
export Realm.SetOriginKey(mut self, key: u32) {
    self.ActiveMut().origin_key = key
}

/// Reads the 32-bit origin-domain key of owned realm `realm_id`, or `none` if not owned by this agent.
export Realm.OriginKeyIn(&self, realm_id: u32): ?u32 {
    items := self.peers.Items()
    for i in 0..items.Len() {
        if items[i].realm_id == realm_id {
            return some(items[i].origin_key)
        }
    }
    return none
}

/// Sets the 32-bit origin-domain key of owned realm `realm_id` (`false` if not owned by this agent).
export Realm.SetOriginKeyIn(mut self, realm_id: u32, key: u32): bool {
    items := self.peers.ItemsMut()
    for i in 0..items.Len() {
        if items[i].realm_id == realm_id {
            items[i].origin_key = key
            return true
        }
    }
    return false
}

/// Installs the host `AccessCheckHooks` slot on this realm (`06-embedding.md` 11.3, `L8-27`).
export Realm.SetAccessCheckHooks(mut self, hooks: AccessCheckHooks) {
    self.access_check_hooks = hooks
}

/// Installs or clears the host same-origin access-check callback (`06-embedding.md` 11.3, `BW5`).
export Realm.SetAccessCheckHook(mut self, check: ?AccessCheckFn, ctx: u64) {
    self.access_check_hooks = AccessCheckHooks(check: check, ctx: ctx)
}

/// Reads this realm's `AccessCheckHooks` slot (`06-embedding.md` 11.3).
export Realm.AccessCheckHooks(&self): &AccessCheckHooks from self {
    return &self.access_check_hooks
}

/// Enforces `06-embedding.md` 11.3 same-origin comparison between the caller/active realm's `origin_key` and
/// `target_origin_key`: equal keys pass immediately; unequal keys invoke the host `access_check_hooks.check` callback
/// (`false` if no hook is installed).
export Realm.CheckSameOriginAccess(
    &self,
    target_realm_id: u32,
    target_origin_key: u32,
    proxy_val: word.Value,
    target_val: word.Value,
): bool {
    caller := self.Active()
    if caller.origin_key == target_origin_key {
        return true
    }
    if f := self.access_check_hooks.check {
        return f(self.access_check_hooks.ctx, caller.realm_id, target_realm_id, proxy_val, target_val)
    }
    return false
}

/// Resolves the realm owning `target_subspace` via `subspace_realms` and enforces `CheckSameOriginAccess` (`06 11.3`,
/// `BW5`). If `target_subspace` does not map to a known local peer realm, invokes the host access-check hook (or
/// returns `false` when unset).
export Realm.CheckSubspaceAccess(&self, target_subspace: u16, proxy_val: word.Value, target_val: word.Value): bool {
    caller := self.Active()
    target_id := self.SubspaceRealmId(target_subspace)
    if target_id != InvalidRealmId {
        if target_key := self.OriginKeyIn(target_id) {
            return self.CheckSameOriginAccess(target_id, target_key, proxy_val, target_val)
        }
    }
    if f := self.access_check_hooks.check {
        return f(self.access_check_hooks.ctx, caller.realm_id, target_id, proxy_val, target_val)
    }
    return false
}

/// Installs or clears the secondary-realm installer callback (`L8-26`).
export Realm.SetInstallFn(mut self, f: ?RealmInstallFn) {
    self.install_fn = f
}

/// Returns the registered secondary-realm installer callback, if any.
export Realm.InstallFn(&self): ?RealmInstallFn {
    return self.install_fn
}

/// Installs the optional `HostInitializeShadowRealm` hook (`06-embedding.md` 6.3).
export Realm.SetHostShadowRealmHook(mut self, hook: ?HostShadowRealmFn, ctx: u64) {
    self.shadow_realm_init_fn = hook
    self.shadow_realm_init_ctx = ctx
}

/// Runs `HostInitializeShadowRealm` if a hook is installed (`HostShadowRealmOk` otherwise).
export Realm.RunHostInitializeShadowRealm(mut self, target_realm_id: u32): u32 {
    if f := self.shadow_realm_init_fn {
        return f(self.shadow_realm_init_ctx, target_realm_id, self)
    }
    return HostShadowRealmOk
}

/// Returns the agent's primary realm identifier.
export Realm.PrimaryRealmId(&self): u32 {
    return self.primary_id
}

/// Number of secondary peer realms currently held by this agent's realm manager.
export Realm.SecondaryRealmCount(&self): int {
    return if self.peers.Len() > 0 { self.peers.Len() - 1 } else { 0 }
}

/// Returns the realm identifier of secondary peer slot `idx` (`InvalidRealmId` out of bounds).
export Realm.SecondaryRealmIdAt(&self, idx: int): u32 {
    items := self.peers.Items()
    slot := idx + 1
    if idx < 0 || slot >= items.Len() {
        return InvalidRealmId
    }
    return items[slot].realm_id
}

/// True iff `realm_id` is owned by this agent.
export Realm.HasRealm(&self, realm_id: u32): bool {
    items := self.peers.Items()
    for i in 0..items.Len() {
        if items[i].realm_id == realm_id {
            return true
        }
    }
    return false
}

/// Returns the trusted `RealmRecord` address of owned realm `realm_id`, or none.
export Realm.RealmRecordAddr(&self, realm_id: u32): ?u64 {
    items := self.peers.Items()
    for i in 0..items.Len() {
        if items[i].realm_id == realm_id {
            return some(items[i].rec.EntryAddr(0))
        }
    }
    return none
}

/// Returns the subspace id of owned realm `realm_id`, or none.
export Realm.RealmSubspaceId(&self, realm_id: u32): ?u16 {
    items := self.peers.Items()
    for i in 0..items.Len() {
        if items[i].realm_id == realm_id {
            return some(items[i].subspace_id)
        }
    }
    return none
}

/// Reads intrinsic `id` from owned realm `realm_id` without switching active realms.
export Realm.GetIntrinsicIn(&self, realm_id: u32, id: IntrinsicId): ?word.Value {
    items := self.peers.Items()
    for i in 0..items.Len() {
        if items[i].realm_id == realm_id {
            return some(items[i].rec.Get(IntrinsicWord(u32(id))))
        }
    }
    return none
}

/// Creates a new secondary realm belonging to this agent (`04-agents.md` 13.2, `13-builtins.md` 21),
/// bidirectionally linking its subspace with the active realm and all existing peers, and returns its `realm_id`.
export Realm.CreateSecondaryRealm(
    mut self,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    host_global_proto: u64,
    secret: hash.Secret,
): vm.Error!u32 {
    if self.next_realm_id == InvalidRealmId || self.next_subspace_id == 0 {
        fail vm.RangeError
    }
    rid := self.next_realm_id
    sid := self.next_subspace_id
    owner_agent_id := self.Active().owner_agent_id
    var sec := try RealmCore.New(self.arena, ss, agent, rid, sid, owner_agent_id, host_global_proto, secret)
    onerr {
        sec.Release()
    }

    peer_items := self.peers.ItemsMut()
    for i in 0..peer_items.Len() {
        try LinkPeerCore(mut peer_items[i], mut sec)
    }
    try self.peers.Push(self.alloc, sec)
    self.next_realm_id = if rid +% 1 == InvalidRealmId { InvalidRealmId } else { rid +% 1 }
    self.next_subspace_id = sid +% 1
    return rid
}

/// Switches `active_idx` in place to owned realm `target_id` and returns the previously active realm id.
export Realm.SwitchActiveRealm(mut self, target_id: u32): ?u32 {
    items := self.peers.Items()
    prev := items[self.active_idx].realm_id
    if prev == target_id {
        return some(prev)
    }
    for i in 0..items.Len() {
        if items[i].realm_id == target_id {
            self.active_idx = i
            return some(prev)
        }
    }
    return none
}

/// Releases all linear resources owned by this `Realm`, its record's reservation among them.
///
/// RR1 ( Q2): call it only when no `cx.realm`, no Lumen frame's cell 4 and no entry record's `caller_realm` names
/// this realm's record. Those words are trusted-space addresses (`RecordAddr`), which the type system does not tie to
/// the Realm: a word left naming a released record lets generated code read its dependency bytes and intrinsics from
/// whatever reservation later takes that address, a type confusion reachable from script. Today the one Realm octavian
/// makes is released after its agent's body returns, when no frame is live; the batch that lets a realm die while its
/// agent runs must first find every such word: the agent's `cx.realm`, cell 4 of every Lumen frame on its VM stack and
/// `caller_realm` of every entry record on `cx.entry_top`'s list.
export Realm.Release(self) {
    _ = self.ReleaseWithDataOpt(none, none)
}

/// Releases all linear resources owned by this `Realm` and decommits its owned non-shared `data.Stores` window (`L6-06`).
/// Returns `true` iff no live `StoreFlagShared` store prevented recycling the data-cage window.
export Realm.ReleaseWithData(self, c: &cage.Cage, rt: &vm.ReservationTable): bool {
    return self.ReleaseWithDataOpt(some(c), some(rt))
}

RealmCore.Release(self) {
    RealmCore(
        realm_id,
        subspace_id,
        owner_agent_id,
        origin_key,
        rec,
        subspace_records,
        subspace_realms,
        subspace_realms_len,
        deps,
        assumptions,
        cells_len,
        protectors,
        global_object,
        intrinsics_sealed,
        intrinsics_frozen,
        proto_cache,
        proto_chain_cell,
        regexp_exec_fn_index,
        regexp_test_fn_index,
        regexp_history,
    ) := self
    _ = realm_id
    _ = subspace_id
    _ = owner_agent_id
    _ = origin_key
    _ = subspace_realms_len
    _ = cells_len
    _ = proto_cache
    _ = proto_chain_cell
    _ = regexp_exec_fn_index
    _ = regexp_test_fn_index
    _ = regexp_history
    _ = intrinsics_sealed
    _ = intrinsics_frozen
    global_object.Release()
    protectors.Release()
    assumptions.Release()
    subspace_realms.Release()
    deps.Release()
    subspace_records.Release()
    rec.Release()
}

Realm.ReleaseWithDataOpt(self, c_opt: ?&cage.Cage, rt_opt: ?&vm.ReservationTable): bool {
    Realm(
        arena,
        alloc,
        peers,
        active_idx,
        primary_id,
        next_realm_id,
        next_subspace_id,
        stores,
        shared_stores,
        owned_stores,
        shared_memory,
        atomics_hooks,
        sab_budget_limit,
        sab_reserved,
        cross_origin_isolated,
        html_cluster_key,
        publish_hooks,
        proposals_mask,
        shadow_realm_init_fn,
        shadow_realm_init_ctx,
        install_fn,
        access_check_hooks,
        promise_rejection_hooks,
        experimental_structs,
    ) := self
    _ = arena
    _ = active_idx
    _ = primary_id
    _ = next_realm_id
    _ = next_subspace_id
    _ = cross_origin_isolated
    _ = html_cluster_key
    _ = publish_hooks
    _ = proposals_mask
    _ = shadow_realm_init_fn
    _ = shadow_realm_init_ctx
    _ = install_fn
    _ = access_check_hooks
    _ = promise_rejection_hooks
    _ = experimental_structs
    _ = stores
    _ = shared_stores
    _ = shared_memory
    _ = atomics_hooks
    _ = sab_budget_limit
    _ = sab_reserved
    var data_clean := true
    if os := owned_stores {
        var st := os
        if c := c_opt {
            if rt := rt_opt {
                data_clean = st.ReleaseAll(c, rt)
            }
        }
        st.Close()
    }
    var mut_peers := peers
    for p := mut_peers.Pop() {
        p.Release()
    }
    mut_peers.FreeEmpty(alloc)
    return data_clean
}
