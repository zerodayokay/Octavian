// Why: the cluster owns a central ShapeSpace managing shape tables, root tables, transition locks, trusted allocation budgets, and shape verification hooks.
// What: ShapeSpace (New, Release, GetShape, IsExoticGet, Table, VerifyCtx, PlantFlagsForTest, PlantDescriptorForTest), ComputeShapeChecksum, and ShapeChecksumHook.
// How: backs shape descriptors and transition tables with a TrustedPool tracked for leak exclusion and records immutable-field SipHash checksums for heap verification.

import oct_base.bits
import oct_base.hash
import oct_heap.cx
import oct_heap.trusted
import oct_platform.vm

/// The cluster's shape space: the shape table (whose transition
/// tables also count each parent's children, S18's trigger), the cluster's root-shape table, the transition stripes,
/// and the store its descriptor arrays and transition and own-key tables come from: the cluster's trusted allocator,
/// under its trusted-byte cap. Replaced tables stay in the store, since readers take no lock
/// on reads; the space reports them on release (`Release`).
export linear view struct ShapeSpace {
    shapes: trusted.ShapeTable
    roots: trusted.ConcurrentTable[RootWords, u32]
    shared_decls: trusted.ConcurrentTable[SharedDeclKey, u32]
    stripes: trusted.ShapeStripes
    store: trusted.ShapeStore
    pool: &trusted.TrustedPool
    checks: cx.ChecksHooks
    feedback_bytes: FeedbackBytes
}

/// Creates a shape space of `max_shapes` ids (a power of two, at least one segment) committing `init_shapes` entries,
/// its tables allocated from `store`, the cluster's trusted allocator (ML3). `checks` holds the S1 recorder that the
/// checking builds install, `cx.NoChecksHooks` elsewhere.
export ShapeSpace.New(
    pool: &trusted.TrustedPool,
    store: &trusted.ClusterTrustedAlloc,
    max_shapes: u32,
    init_shapes: u32,
    checks: cx.ChecksHooks,
): vm.Error!ShapeSpace from pool, store {
    shapes := try trusted.ShapeTable.New(max_shapes, init_shapes)
    onerr shapes.Release()
    roots := try trusted.ConcurrentTable[RootWords, u32].New(pool, 64, HashRootWords, EqRootWords)
    onerr roots.Release(pool)
    shared_decls := try trusted.ConcurrentTable[SharedDeclKey, u32].New(pool, 32, HashSharedDeclKey, EqSharedDeclKey)
    onerr shared_decls.Release(pool)
    stripes := try trusted.ShapeStripes.New(pool)
    onerr stripes.Release(pool)
    feedback_bytes := try FeedbackBytes.New()
    return ShapeSpace(
        shapes: shapes,
        roots: roots,
        shared_decls: shared_decls,
        stripes: stripes,
        store: trusted.ShapeStore.New(store),
        pool: pool,
        checks: checks,
        feedback_bytes: feedback_bytes,
    )
}

/// Releases the stripes, the root table and the shape table, and returns what the space keeps in the cluster's store:
/// every descriptor array and table it allocated, which stay alive until shape recycling. The cluster's release
/// subtracts it from its leak census (`trusted.LeakCensus.Excluding`).
export ShapeSpace.Release(self): trusted.StoreRetained {
    ShapeSpace(shapes, roots, shared_decls, stripes, store, pool, checks, feedback_bytes) := self
    _ = checks
    feedback_bytes.Release()
    stripes.Release(pool)
    shared_decls.Release(pool)
    roots.Release(pool)
    shapes.Release()
    return store.Retained()
}

/// Reads `shape_id`'s record after TrustedTable.Get's mask: a corrupted id reads some valid shape or the invalid one,
/// never memory outside the table.
export ShapeSpace.GetShape(&self, shape_id: u32): trusted.ShapeRecord {
    return self.shapes.Get(shape_id)
}

/// PR4: true when shape `shape_id` has the exotic-get flag (3.1), read from the lookup view's two words rather than the
/// whole record (after the same mask as GetShape).
export ShapeSpace.IsExoticGet(&self, shape_id: u32): bool {
    return (self.shapes.Ref(shape_id).LookupView().flags & ShapeFlagExoticGet) != 0
}

/// Returns the shape table, for the checks that read it through a VerifyHooks context.
export ShapeSpace.Table(&self): &trusted.ShapeTable from self {
    return &self.shapes
}

/// Returns the opaque context word of the shape hooks, `ShapeChecksumHook` and `VerifyShapeS13Hook`.
export ShapeSpace.VerifyCtx(&self): uint {
    return self.shapes.VerifyCtx()
}

/// Domain-separation key of S1's checksum: a fixed key, since the checksum guards against corruption, not an attacker
/// who chooses records.
const S1ChecksumKey: hash.Secret = hash.Secret(k0: 0x5331_4348_4B53_554D, k1: 0x4C55_5853_4841_5045)

/// Computes the shape checksum over every immutable field of `rec`. The transitions and the own-key
/// table, written after publication, live outside the record and so outside the checksum.
export ComputeShapeChecksum(rec: &trusted.ShapeRecord): u64 {
    var buf: [48]u8 = [0; 48]
    b := mut buf[0..48]
    _ = bits.WriteU32LE(b, 0, u32(rec.instance_type) | (u32(rec.flags) << 16))
    _ = bits.WriteU32LE(b, 4, u32(rec.inline_cap) | (u32(rec.internal_words) << 8) | (u32(rec.prop_count) << 16))
    _ = bits.WriteU32LE(b, 8, rec.owner)
    _ = bits.WriteU32LE(b, 12, rec.parent)
    _ = bits.WriteU64LE(b, 16, rec.prototype)
    _ = bits.WriteU64LE(b, 24, rec.transition_key)
    _ = bits.WriteU32LE(b, 32, u32(rec.transition_kind) | (u32(rec.transition_attrs) << 8) | (u32(rec.realm_subspace) << 16))
    _ = bits.WriteU32LE(b, 36, rec.field_feedback)
    _ = bits.WriteU64LE(b, 40, rec.descriptors.Token())
    return hash.Sip13Bytes64(buf[0..48], S1ChecksumKey)
}

/// VerifyHooks.shape_checksum: recomputes S1's checksum of `shape_id` through `ctx` (`ShapeSpace.VerifyCtx`); 0 for
/// the invalid shape.
export ShapeChecksumHook(ctx: uint, shape_id: u32): u64 {
    rec := trusted.VerifyReadShape(ctx, shape_id)
    if !rec.IsValid() {
        return 0
    }
    return ComputeShapeChecksum(&rec)
}

/// Files an agent-local shape's object prototype for marking, then records the checksum if configured
/// by the shape hooks.
ShapeSpace.Published(&self, agent: ?&AgentShapes, shape_id: u32, rec: &trusted.ShapeRecord) {
    NoteObjectProto(agent, shape_id, rec)
    if self.checks.record_shape_checksum.IsNone() {
        return
    }
    self.checks.Record(shape_id, ComputeShapeChecksum(rec))
}

/// Overwrites a published shape's flags to plant an S1 violation for the checksum tests; refused in Release builds.
export ShapeSpace.PlantFlagsForTest(&self, shape_id: u32, bad_flags: u16): bool {
    return self.shapes.PlantFlagsForTest(shape_id, bad_flags)
}

/// Overwrites descriptor `i` of a published shape's array to plant an S13 violation; refused in Release builds.
export ShapeSpace.PlantDescriptorForTest(&self, shape_id: u32, i: u32, bad_desc: u64): bool {
    return self.shapes.Get(shape_id).descriptors.PlantForTest(i, bad_desc)
}
