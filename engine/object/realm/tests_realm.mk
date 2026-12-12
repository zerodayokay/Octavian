import oct_base.hash
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import protector
import shape
import std.dyn

test "L1-26 the intrinsic enum is dense, its tags are its indexes, and its prototype encoding is no value" {
    Assert(Layer() >= 9)
    Assert(protector.ChainCellBase +% IntrinsicCount <= protector.DynamicCellBase)
    // The last variant's tag is IntrinsicCount - 1, so every index below IntrinsicCount names a variant.
    Assert(IntrinsicIndex(IntrinsicId.PromiseProto) == 103)
    Assert(IntrinsicIndex(IntrinsicId.Promise) == 104)
    Assert(IntrinsicIndex(IntrinsicId.PromiseInternal) == 105)
    Assert(IntrinsicIndex(IntrinsicId.Proxy) == 106)
    Assert(IntrinsicIndex(IntrinsicId.ProxyRevoke) == 107)
    Assert(IntrinsicIndex(IntrinsicId.Iterator) == 108)
    Assert(IntrinsicIndex(IntrinsicId.IteratorHelperProto) == 109)
    Assert(IntrinsicIndex(IntrinsicId.WrapForValidIteratorProto) == 110)
    Assert(IntrinsicIndex(IntrinsicId.Atomics) == 111)
    Assert(IntrinsicIndex(IntrinsicId.SuppressedErrorProto) == 112)
    Assert(IntrinsicIndex(IntrinsicId.SuppressedError) == 113)
    Assert(IntrinsicIndex(IntrinsicId.DisposableStackProto) == 114)
    Assert(IntrinsicIndex(IntrinsicId.DisposableStack) == 115)
    Assert(IntrinsicIndex(IntrinsicId.AsyncDisposableStackProto) == 116)
    Assert(IntrinsicIndex(IntrinsicId.AsyncDisposableStack) == 117)
    Assert(IntrinsicIndex(IntrinsicId.DisposeInternal) == 118)
    Assert(IntrinsicIndex(IntrinsicId.Temporal) == 119)
    Assert(IntrinsicIndex(IntrinsicId.TemporalNow) == 120)
    Assert(IntrinsicIndex(IntrinsicId.TemporalInstantProto) == 121)
    Assert(IntrinsicIndex(IntrinsicId.TemporalInstant) == 122)
    Assert(IntrinsicIndex(IntrinsicId.TemporalDurationProto) == 123)
    Assert(IntrinsicIndex(IntrinsicId.TemporalDuration) == 124)
    Assert(IntrinsicIndex(IntrinsicId.TemporalPlainTimeProto) == 125)
    Assert(IntrinsicIndex(IntrinsicId.TemporalPlainTime) == 126)
    Assert(IntrinsicIndex(IntrinsicId.TemporalPlainDateProto) == 127)
    Assert(IntrinsicIndex(IntrinsicId.TemporalPlainDate) == 128)
    Assert(IntrinsicIndex(IntrinsicId.TemporalPlainDateTimeProto) == 129)
    Assert(IntrinsicIndex(IntrinsicId.TemporalPlainDateTime) == 130)
    Assert(IntrinsicIndex(IntrinsicId.TemporalPlainYearMonthProto) == 131)
    Assert(IntrinsicIndex(IntrinsicId.TemporalPlainYearMonth) == 132)
    Assert(IntrinsicIndex(IntrinsicId.TemporalPlainMonthDayProto) == 133)
    Assert(IntrinsicIndex(IntrinsicId.TemporalPlainMonthDay) == 134)
    Assert(IntrinsicIndex(IntrinsicId.TemporalZonedDateTimeProto) == 135)
    Assert(IntrinsicIndex(IntrinsicId.TemporalZonedDateTime) == 136)
    Assert(IntrinsicIndex(IntrinsicId.ShadowRealmProto) == 137)
    Assert(IntrinsicIndex(IntrinsicId.ShadowRealm) == 138)
    Assert(IntrinsicIndex(IntrinsicId.WrappedFunctionCall) == 139)
    Assert(IntrinsicIndex(IntrinsicId.SharedArray) == 140)
    Assert(IntrinsicIndex(IntrinsicId.WebAssembly) == 141)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyModuleProto) == 142)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyModule) == 143)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyInstanceProto) == 144)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyInstance) == 145)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyMemoryProto) == 146)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyMemory) == 147)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyTableProto) == 148)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyTable) == 149)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyGlobalProto) == 150)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyGlobal) == 151)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyCompileErrorProto) == 152)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyCompileError) == 153)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyLinkErrorProto) == 154)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyLinkError) == 155)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyRuntimeErrorProto) == 156)
    Assert(IntrinsicIndex(IntrinsicId.WebAssemblyRuntimeError) == 157)
    Assert(IntrinsicIndex(IntrinsicId.Escape) == 158)
    Assert(IntrinsicIndex(IntrinsicId.Unescape) == 159)
    Assert(IntrinsicIndex(IntrinsicId.ArrayIteratorNext) == 160)
    Assert(IntrinsicIndex(IntrinsicId.MapIteratorNext) == 161)
    Assert(IntrinsicIndex(IntrinsicId.SetIteratorNext) == 162 && IntrinsicIndex(IntrinsicId.SetIteratorNext) == IntrinsicCount - 1)
    for i in 0..IntrinsicCount {
        id := IntrinsicFromIndex(i).Must()
        Assert(IntrinsicIndex(id) == i && ChainCellForIntrinsic(id) == protector.ChainCellBase +% i)
        enc := EncodeIntrinsicProto(id)
        Assert(IntrinsicIndex(DecodeIntrinsicProto(enc).Must()) == i)
        // S12's tracer reads prototype words as roots: an intrinsic number must not look like any reference.
        Assert(!word.IsReference(enc) && !word.IsObject(enc) && !word.IsString(enc) && !word.IsSymbol(enc) && !word.IsBigInt(enc))
        Assert(!word.IsNumber(enc) && !word.IsSpecial(enc) && !word.IsSentinel(enc))
    }
    Assert(IntrinsicFromIndex(IntrinsicCount).IsNone() && IntrinsicFromIndex(0xFFFF_FFFF).IsNone())
    Assert(DecodeIntrinsicProto(ProtoNull).IsNone() && DecodeIntrinsicProto(EncodeObjectProto(42)).IsNone())
    Assert(IsObjectProto(EncodeObjectProto(42)))
}

test "L1-26 S3 S4 S5 S15: two realms, each its own intrinsics; a shape's prototype resolves in its subspace's realm" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    secret := hash.Secret.New(0x0102_0304_0506_0708, 0x1112_1314_1516_1718)

    // Agent 1's primary realm r0 (subspace 0) and a secondary realm r1 (subspace 1).
    var r0 := try Realm.New(&a, &ss, none, 1, 0, 1, 0x8000_0001, secret)
    defer r0.Release()
    var r1 := try Realm.New(&a, &ss, none, 2, 1, 1, 0x8000_0002, secret)
    defer r1.Release()
    try r0.LinkPeerRealm(mut r1)
    Assert(r0.SubspaceRealmId(0) == r0.Id() && r0.SubspaceRealmId(1) == r1.Id())
    Assert(r1.SubspaceRealmId(0) == r0.Id() && r1.SubspaceRealmId(1) == r1.Id())

    // Each realm has a slot for every intrinsic number; they hold distinct objects.
    for i in 0..IntrinsicCount {
        id := IntrinsicFromIndex(i).Must()
        Assert(r0.GetIntrinsic(id) == word.Undefined)
        Assert(r0.SetIntrinsic(id, word.EncodeObjectUnchecked(1000 +% i)))
        Assert(r1.SetIntrinsic(id, word.EncodeObjectUnchecked(2000 +% i)))
    }
    for i in 0..IntrinsicCount {
        id := IntrinsicFromIndex(i).Must()
        Assert(r0.GetIntrinsic(id) == word.EncodeObjectUnchecked(1000 +% i))
        Assert(r1.GetIntrinsic(id) == word.EncodeObjectUnchecked(2000 +% i))
    }

    // S3: a subspace-0 shape's intrinsic prototype resolves in r0, seen from r0 or from r1 (S4, VC2).
    s_pub := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(shape.InstanceOrdinary, EncodeIntrinsicProto(IntrinsicId.ObjectProto), 8, 0, 0, 0))
    rec_pub := ss.GetShape(s_pub)
    Assert(r0.ResolveShapePrototype(&rec_pub, &r0).Must() == r0.GetIntrinsic(IntrinsicId.ObjectProto))
    Assert(r1.ResolveShapePrototype(&rec_pub, &r0).Must() == r0.GetIntrinsic(IntrinsicId.ObjectProto))
    Assert(r1.ResolveShapePrototype(&rec_pub, &r1).IsNone())

    // S4: a subspace-1 shape's resolves in r1 from both.
    s_sec := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(shape.InstanceArray, EncodeIntrinsicProto(IntrinsicId.ArrayProto), 4, 1, 1, 0))
    rec_sec := ss.GetShape(s_sec)
    Assert(r0.ResolveShapePrototype(&rec_sec, &r1).Must() == r1.GetIntrinsic(IntrinsicId.ArrayProto))
    Assert(r1.ResolveShapePrototype(&rec_sec, &r1).Must() == r1.GetIntrinsic(IntrinsicId.ArrayProto))
    Assert(r0.ResolveShapePrototype(&rec_sec, &r0).IsNone())

    // An object prototype is itself, a null prototype null.
    rec_obj := ss.GetShape(try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(shape.InstanceOrdinary, EncodeObjectProto(777), 8, 0, 0, 0)))
    Assert(r0.ResolveShapePrototype(&rec_obj, &r0).Must() == word.EncodeObjectUnchecked(777))
    rec_null := ss.GetShape(try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(shape.InstanceOrdinary, ProtoNull, 8, 0, 0, 0)))
    Assert(r0.ResolveShapePrototype(&rec_null, &r0).Must() == word.Null)

    // S5, S15: the prototype lookup cache is in the realm record; an entry counts while its chain cell holds in the
    // chain's realm, and breaking the cell drops it. Each realm's cells and dependency bytes are its own (CT12.4).
    chain := ChainCellForIntrinsic(IntrinsicId.ObjectProto)
    cells := [chain]
    Assert(try r0.ValidateCode(5, cells[0..1]))
    Assert(try r1.ValidateCode(5, cells[0..1]))
    // Code indexes reach far past the first committed block of the dependency bytes (F12).
    Assert(try r0.ValidateCode(500_000, cells[0..1]))
    Assert(r0.ReadCodeDep(500_000) == protector.DepValid)
    r0.StoreProtoCache(s_pub, 500, chain, 1, 2, true)
    r0.StoreProtoCache(s_pub, 501, chain, 0, 0, false)
    hit := r0.LookupProtoCache(s_pub, 500, &r0).Must()
    Assert(hit.found && hit.holder_depth == 1 && hit.desc_idx == 2)
    Assert(!r0.LookupProtoCache(s_pub, 501, &r0).Must().found)
    Assert(r0.LookupProtoCache(s_pub, 502, &r0).IsNone() && r1.LookupProtoCache(s_pub, 500, &r1).IsNone())
    Assert(r0.InvalidateAssumption(chain, 1))
    Assert(r0.LookupProtoCache(s_pub, 500, &r0).IsNone() && r0.LookupProtoCache(s_pub, 501, &r0).IsNone())
    Assert(r0.ReadCodeDep(5) == protector.DepInvalid && r0.ReadCodeDep(500_000) == protector.DepInvalid)
    Assert(r1.ReadCodeDep(5) == protector.DepValid)
}

test "objects-core Q7, S4 VC2: a realm's subspace table grows to the 16-bit field's last subspace, with no fixed count" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    secret := hash.Secret.New(0x0102_0304_0506_0708, 0x1112_1314_1516_1718)
    var r0 := try Realm.New(&a, &ss, none, 1, 0, 1, 0x8000_0001, secret)
    defer r0.Release()
    // Past the old cap of 16, up to the last 16-bit subspace; an unregistered subspace names no realm.
    var mid := try Realm.New(&a, &ss, none, 2, 17, 1, 0x8000_0002, secret)
    defer mid.Release()
    var far := try Realm.New(&a, &ss, none, 3, 0xFFFF, 1, 0x8000_0003, secret)
    defer far.Release()
    Assert(r0.SubspaceRealmId(17) == InvalidRealmId && r0.SubspaceRealmId(0xFFFF) == InvalidRealmId)
    try r0.LinkPeerRealm(mut mid)
    try r0.LinkPeerRealm(mut far)
    Assert(r0.SubspaceRealmId(0) == r0.Id() && r0.SubspaceRealmId(17) == mid.Id() && r0.SubspaceRealmId(0xFFFF) == far.Id())
    Assert(r0.SubspaceRealmId(16) == InvalidRealmId && r0.SubspaceRealmId(18) == InvalidRealmId)
    Assert(far.SubspaceRealmId(0) == r0.Id() && far.SubspaceRealmId(0xFFFF) == far.Id() && far.SubspaceRealmId(17) == InvalidRealmId)
    Assert(mid.SubspaceRealmId(17) == mid.Id() && mid.SubspaceRealmId(0xFFFF) == InvalidRealmId)

    // L6-04: shared_memory flag, AtomicsHooks slots, and SAB reservation budget defaults/updates.
    Assert(!r0.SharedMemory() && !r0.HasStores() && r0.SabBudgetLimit().IsNone() && r0.SabReserved() == 0)
    Assert(!r0.CrossOriginIsolated() && r0.HtmlClusterKey() == 0)
    Assert(r0.PublishHooks().InvokePublishCell(1) == 0)
    r0.SetSharedMemory(true)
    Assert(r0.SharedMemory() && r0.CrossOriginIsolated())
    r0.SetCrossOriginIsolated(false)
    Assert(!r0.CrossOriginIsolated())
    r0.SetHtmlClusterKey(0xCAFE_BABE)
    Assert(r0.HtmlClusterKey() == 0xCAFE_BABE)
    r0.SetSabBudgetLimit(some(u64(4096)))
    Assert(r0.CanReserveSab(4096) && !r0.CanReserveSab(4097))
    Assert(r0.AtomicsHooks().InvokeWait(1, 0, false, 0, false, 0.0) == cx.AtomicsTypeError)
    r0.AtomicsHooksMut().SetPauseFlag(true)
    Assert(r0.AtomicsHooks().pause_flag)
}

TestShadowRealmInitOk(ctx: u64, rid: u32, r: mut Realm): u32 {
    _ = rid
    _ = r
    return if ctx == 0x1234 { HostShadowRealmOk } else { HostShadowRealmThrowTypeError }
}

test "L8-26: proposal gating flags, secondary realm creation/switching, and HostInitializeShadowRealm hook" (sys: &System) {
    Assert(ParseProposalsMask("") == ProposalNone)
    Assert(ParseProposalsMask(" , unknown , ") == ProposalNone)
    Assert(ParseProposalsMask("ShadowRealm") == ProposalShadowRealm)
    Assert(ParseProposalsMask("foo, ShadowRealm , bar") == ProposalShadowRealm)
    Assert(ParseProposalsMask("shadowrealm") == ProposalNone)

    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    secret := hash.Secret.New(0x0102_0304_0506_0708, 0x1112_1314_1516_1718)
    var r := try Realm.New(&a, &ss, none, 1, 0, 1, 0x8000_0001, secret)
    defer r.Release()

    Assert(r.IsSoleRealm())
    Assert(!r.ShadowRealmEnabled())
    r.SetProposalsMask(ParseProposalsMask("ShadowRealm"))
    Assert(r.ShadowRealmEnabled())
    r.SetHostShadowRealmHook(some(TestShadowRealmInitOk), 0x1234)
    r.SetSharedMemory(true)

    rid2 := try r.CreateSecondaryRealm(&ss, none, 0x8000_0002, secret)
    rid3 := try r.CreateSecondaryRealm(&ss, none, 0x8000_0003, secret)
    Assert(!r.IsSoleRealm())
    Assert(r.SecondaryRealmCount() == 2)
    Assert(r.PrimaryRealmId() == 1)
    Assert(r.HasRealm(1) && r.HasRealm(rid2) && r.HasRealm(rid3))
    Assert(r.RunHostInitializeShadowRealm(rid2) == HostShadowRealmOk)

    // Switch to rid2, verify inherited flags and independent intrinsics, then restore primary.
    prev := r.SwitchActiveRealm(rid2).Must()
    Assert(prev == 1)
    Assert(r.Id() == rid2 && r.Subspace() == 1)
    Assert(r.ShadowRealmEnabled() && r.SharedMemory())
    Assert(r.SetIntrinsic(IntrinsicId.ShadowRealm, word.EncodeObjectUnchecked(222)))
    // Primary realm subspace 0 resolves through GetIntrinsicIn / ResolveShapePrototypeOwned.
    Assert(r.GetIntrinsicIn(1, IntrinsicId.ShadowRealm).IsSome())
    Assert(r.SubspaceRealmId(0) == 1 && r.SubspaceRealmId(1) == rid2 && r.SubspaceRealmId(2) == rid3)

    s0 := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(shape.InstanceOrdinary, EncodeIntrinsicProto(IntrinsicId.ObjectProto), 8, 0, 0, 0))
    s2 := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(shape.InstanceOrdinary, EncodeIntrinsicProto(IntrinsicId.ObjectProto), 8, 0, 2, 0))
    _ = r.SwitchActiveRealm(1).Must()
    Assert(r.Id() == 1 && r.Subspace() == 0)
    Assert(r.SetIntrinsic(IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(111)))
    _ = r.SwitchActiveRealm(rid3).Must()
    Assert(r.SetIntrinsic(IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(333)))
    _ = r.SwitchActiveRealm(1).Must()

    rec0 := ss.GetShape(s0)
    rec2 := ss.GetShape(s2)
    Assert(r.ResolveShapePrototypeOwned(&rec0).Must() == word.EncodeObjectUnchecked(111))
    Assert(r.ResolveShapePrototypeOwned(&rec2).Must() == word.EncodeObjectUnchecked(333))

    // Hook denial path.
    r.SetHostShadowRealmHook(some(TestShadowRealmInitOk), 0x9999)
    Assert(r.RunHostInitializeShadowRealm(rid2) == HostShadowRealmThrowTypeError)
}

TestAccessCheckHook(ctx: u64, caller_realm: u32, target_realm: u32, proxy_val: word.Value, target_val: word.Value): bool {
    _ = proxy_val
    _ = target_val
    if caller_realm == target_realm {
        return false
    }
    return ctx == 0xA110
}

test "L8-27 and L6-28: origin_key, access-check hook, CheckSubspaceAccess, and ExperimentalStructs flag" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    secret := hash.Secret.New(0x0102_0304_0506_0708, 0x1112_1314_1516_1718)
    var r := try Realm.New(&a, &ss, none, 1, 0, 1, 0x8000_0001, secret)
    defer r.Release()

    // L6-28: experimental_structs flag defaults to false and toggles cleanly.
    Assert(!r.ExperimentalStructs())
    r.SetExperimentalStructs(true)
    Assert(r.ExperimentalStructs())
    r.SetExperimentalStructs(false)
    Assert(!r.ExperimentalStructs())

    // L8-27: origin_key defaults to 0 on primary and newly created secondary realms; changing it triggers access check.
    rid2 := try r.CreateSecondaryRealm(&ss, none, 0x8000_0002, secret)
    sub2 := r.RealmSubspaceId(rid2).Must()
    Assert(r.OriginKey() == 0)
    Assert(r.OriginKeyIn(rid2).Must() == 0)
    Assert(r.OriginKeyIn(9999).IsNone())

    wp := word.EncodeObjectUnchecked(101)
    win := word.EncodeObjectUnchecked(202)

    // Same origin_key passes even with a denying hook installed (hook is not consulted on same-origin).
    r.SetAccessCheckHook(some(TestAccessCheckHook), 0xDEAD)
    Assert(r.CheckSameOriginAccess(rid2, r.OriginKeyIn(rid2).Must(), wp, win))
    Assert(r.CheckSubspaceAccess(sub2, wp, win))

    // Changing origin_key causes CheckSameOriginAccess / CheckSubspaceAccess to invoke the hook.
    Assert(r.SetOriginKeyIn(rid2, 42))
    Assert(!r.SetOriginKeyIn(9999, 42))
    Assert(r.OriginKeyIn(rid2).Must() == 42)
    Assert(!r.CheckSameOriginAccess(rid2, 42, wp, win))
    Assert(!r.CheckSubspaceAccess(sub2, wp, win))

    // Allowing hook approves cross-origin check; equalized origin key passes without hook.
    r.SetAccessCheckHook(some(TestAccessCheckHook), 0xA110)
    Assert(r.CheckSubspaceAccess(sub2, wp, win))
    r.SetOriginKey(42)
    r.SetAccessCheckHook(none, 0)
    Assert(r.CheckSubspaceAccess(sub2, wp, win))

    // Unknown subspace with no hook denies, with allowing hook delegates.
    Assert(!r.CheckSubspaceAccess(99, wp, win))
    r.SetAccessCheckHook(some(TestAccessCheckHook), 0xA110)
    Assert(r.CheckSubspaceAccess(99, wp, win))

    // Symmetric cross-realm check after switching active realm to secondary rid2 targeting primary subspace 0.
    _ = r.SwitchActiveRealm(rid2).Must()
    Assert(r.OriginKey() == 42)
    r.SetAccessCheckHook(none, 0)
    Assert(r.CheckSubspaceAccess(0, wp, win))
    Assert(r.SetOriginKeyIn(1, 7))
    Assert(!r.CheckSubspaceAccess(0, wp, win))
    r.SetAccessCheckHook(some(TestAccessCheckHook), 0xA110)
    Assert(r.CheckSubspaceAccess(0, wp, win))
    _ = r.SwitchActiveRealm(1).Must()

    // O01 shared contracts: multi-realm peer root iteration accessors (`O03`) and PromiseRejectionHooks (`O13`/`O14`).
    Assert(r.PeerCount() == 2)
    Assert(r.PeerIdAt(0) == 1 && r.PeerIdAt(1) == rid2 && r.PeerIdAt(-1) == InvalidRealmId && r.PeerIdAt(2) == InvalidRealmId)
    p0_obj := word.EncodeObjectUnchecked(555)
    p1_obj := word.EncodeObjectUnchecked(666)
    r.RewritePeerIntrinsicAt(0, IntrinsicId.ObjectProto, p0_obj)
    r.RewritePeerIntrinsicAt(1, IntrinsicId.ObjectProto, p1_obj)
    Assert(r.PeerIntrinsicAt(0, IntrinsicId.ObjectProto) == p0_obj)
    Assert(r.PeerIntrinsicAt(1, IntrinsicId.ObjectProto) == p1_obj)
    Assert(r.PeerIntrinsicAt(2, IntrinsicId.ObjectProto) == word.Undefined)
    Assert(r.PeerGlobalObjectAt(0).IsSome() && r.PeerGlobalObjectAt(1).IsSome() && r.PeerGlobalObjectAt(2).IsNone())
    Assert(r.PeerGlobalObjectMutAt(0).IsSome() && r.PeerGlobalObjectMutAt(1).IsSome() && r.PeerGlobalObjectMutAt(2).IsNone())

    Assert(r.PromiseRejectionHooks().track.IsNone() && r.PromiseRejectionHooks().ctx == 0)
    r.NotifyPromiseRejection(wp, RejectionOpReject)
    r.SetPromiseRejectionHook(some(TestPromiseRejectionHook), 0xBEEF)
    Assert(r.PromiseRejectionHooks().track.IsSome() && r.PromiseRejectionHooks().ctx == 0xBEEF)
    r.NotifyPromiseRejection(wp, RejectionOpReject)
    r.NotifyPromiseRejection(wp, RejectionOpHandle)
    r.SetPromiseRejectionHooks(NoPromiseRejectionHooks)
    Assert(r.PromiseRejectionHooks().track.IsNone())
}

TestPromiseRejectionHook(host: ?dyn.SharedRef, ctx: u64, realm_id: u32, promise_val: word.Value, op: u8) {
    _ = host
    _ = ctx
    _ = realm_id
    _ = promise_val
    _ = op
}
