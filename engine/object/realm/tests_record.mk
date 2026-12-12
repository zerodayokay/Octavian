// Why: RealmRecord field offsets and word indices must match the ABI expected by compiled code and stay pinned across table growth.
// What: tests verifying RealmRecord byte offsets, multi-realm record isolation, subspace table record addresses, and dynamic cell mask growth.
// How: inspects mem.OffsetOf on RealmRecord and verifies word values written by Realm methods match direct record reads.

import oct_base.hash
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import protector
import shape
import std.mem

test "RL1: RealmRecord's offsets are the frozen ones, its word numbers agree, and it fits its one page" {
    Assert(mem.OffsetOf[RealmRecord]("deps_base") == 0 && mem.OffsetOf[RealmRecord]("index") == 8)
    Assert(mem.OffsetOf[RealmRecord]("primary") == 16 && mem.OffsetOf[RealmRecord]("subspace_base") == 24)
    Assert(mem.OffsetOf[RealmRecord]("subspace_mask") == 32 && mem.OffsetOf[RealmRecord]("cells_base") == 40)
    Assert(mem.OffsetOf[RealmRecord]("cells_mask") == 48 && mem.OffsetOf[RealmRecord]("dict_base") == 56)
    Assert(mem.OffsetOf[RealmRecord]("scope_base") == 64 && mem.OffsetOf[RealmRecord]("proto_version") == 72)
    Assert(mem.OffsetOf[RealmRecord]("reserved") == 80)
    Assert(mem.OffsetOf[RealmRecord]("intrinsics") == 128)
    words: [11]u32 = [WordDepsBase, WordIndex, WordPrimary, WordSubspaceBase, WordSubspaceMask, WordCellsBase, WordCellsMask,
        WordDictBase, WordScopeBase, WordProtoVersion, WordIntrinsic0]
    offs: [11]int = [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 128]
    for i in 0..11 {
        Assert(Cast[int](words[i]) * 8 == offs[i])
    }
    // Every u8 intrinsic number has its word inside the record, and the record is one power-of-two page.
    Assert(SizeOf[RealmRecord]() == 128 + 8 * 256 && SizeOf[RealmRecord]() <= 8 * Cast[int](RecordWords))
    Assert(IntrinsicWord(255) < RecordWords && IntrinsicCount <= 256 && RecordWords * 8 == 4096)
}

test "RL1: a realm's record holds its dependency base, number, cells and intrinsics, and two realms' records differ" (sys: &System) {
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
    var r1 := try Realm.New(&a, &ss, none, 7, 1, 1, 0x8000_0002, secret)
    defer r1.Release()

    // The header: 3.9's base is the table's, its index the realm's number; dict_base & scope_base (56, 64) hold the
    // live GlobalCellTable bases, reserved words 80..127 are zero, and intrinsics are undefined until installed.
    Assert(r0.RecordAddr() != r1.RecordAddr() && r0.RecordAddr() != 0 && r0.RecordAddr() % 4096 == 0)
    Assert(r0.RecordWord(0) == r0.Active().deps.BaseAddr() && r1.RecordWord(0) == r1.Active().deps.BaseAddr())
    Assert(r0.RecordWord(8) == 1 && r1.RecordWord(8) == 7)
    Assert(r0.RecordWord(40) == r0.Active().assumptions.StatesBase() && r0.RecordWord(48) == u64(r0.Active().assumptions.CommittedLen() - 1))
    Assert(r0.RecordWord(56) == r0.GlobalDictBaseAddr() && r0.RecordWord(56) != 0)
    Assert(r0.RecordWord(64) == r0.ScriptScopeBaseAddr() && r0.RecordWord(64) != 0)
    Assert(r1.RecordWord(56) == r1.GlobalDictBaseAddr() && r1.RecordWord(56) != r0.RecordWord(56))
    Assert(r1.RecordWord(64) == r1.ScriptScopeBaseAddr() && r1.RecordWord(64) != r0.RecordWord(64))
    Assert(r0.RecordWord(72) == 1 && r1.RecordWord(72) == 1)
    _ = r0.InvalidateProtoChain(0)
    Assert(r0.RecordWord(72) == 2 && r0.ProtoVersion() == 2 && r1.RecordWord(72) == 1)
    var w := 80
    for w < 128 {
        Assert(r0.RecordWord(w) == 0)
        w += 8
    }
    for i in 0..256 {
        Assert(r0.RecordWord(128 + 8 * i) == word.Undefined)
    }
    // The words past the intrinsics, to the page's end, are zero.
    var spare := 128 + 8 * 256
    for spare < 8 * Cast[int](RecordWords) {
        Assert(r0.RecordWord(spare) == 0)
        spare += 8
    }

    // A second committed block of dependency bytes leaves the base word as it was, and 3.9's byte is ReadCodeDep's.
    base := r0.RecordWord(0)
    try r0.EnsureCodeDepCommitted(500_000)
    chain := [ChainCellForIntrinsic(IntrinsicId.ObjectProto)]
    Assert(try r0.ValidateCode(500_000, chain[0..1]))
    // (protector's base test checks that base + i is entry i's address.)
    Assert(r0.RecordWord(0) == base && r0.Active().deps.BaseAddr() == base && r0.ReadCodeDep(500_000) == protector.DepValid)

    // An intrinsic's word is what GetIntrinsic reads, for the first and the last number; the other realm's is untouched.
    first := IntrinsicFromIndex(0).Must()
    last := IntrinsicFromIndex(IntrinsicCount - 1).Must()
    Assert(r0.SetIntrinsic(first, word.EncodeObjectUnchecked(11)))
    Assert(r0.SetIntrinsic(last, word.EncodeObjectUnchecked(12)))
    Assert(r0.RecordWord(128) == word.EncodeObjectUnchecked(11) && r0.GetIntrinsic(first) == word.EncodeObjectUnchecked(11))
    at_last := 128 + 8 * Cast[int](IntrinsicCount - 1)
    Assert(r0.RecordWord(at_last) == word.EncodeObjectUnchecked(12) && r0.GetIntrinsic(last) == word.EncodeObjectUnchecked(12))
    Assert(r1.GetIntrinsic(first) == word.Undefined && r1.RecordWord(at_last) == word.Undefined)

    // VC1's mask follows the state words past their 512 first cells: each script lexical takes a cell.
    cells := r0.RecordWord(40)
    for k in 0..600 {
        Assert(try r0.DeclareScriptLexical(Trunc[u32](10_000 + k), false))
    }
    Assert(r0.Active().assumptions.CommittedLen() >= 1024 && r0.RecordWord(40) == cells)
    Assert(r0.RecordWord(48) == u64(r0.Active().assumptions.CommittedLen() - 1))
}

test "RL1: the subspace table holds record addresses, a primary realm is its own primary, and the mask follows growth" (sys: &System) {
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
    var mid := try Realm.New(&a, &ss, none, 2, 17, 1, 0x8000_0002, secret)
    defer mid.Release()
    var far := try Realm.New(&a, &ss, none, 3, 0xFFFF, 1, 0x8000_0003, secret)
    defer far.Release()

    // A primary realm is its own primary; a secondary one has none until linked (A-23).
    Assert(r0.RecordWord(16) == r0.RecordAddr() && mid.RecordWord(16) == 0 && far.RecordWord(16) == 0)
    Assert(r0.RecordWord(24) == r0.Active().subspace_records.EntryAddr(0) && r0.Active().subspace_records.Get(0) == r0.RecordAddr())
    Assert(r0.RecordWord(32) == u64(SubspaceInit - 1) && far.RecordWord(32) == 0xFFFF)
    Assert(far.Active().subspace_records.Get(0xFFFF) == far.RecordAddr() && far.Active().subspace_records.Get(0) == 0)

    try r0.LinkPeerRealm(mut mid)
    try r0.LinkPeerRealm(mut far)
    // Each entry is the other realm's record, the ids agree, and an entry no realm registered reads 0.
    Assert(r0.Active().subspace_records.Get(17) == mid.RecordAddr() && r0.Active().subspace_records.Get(0xFFFF) == far.RecordAddr())
    Assert(r0.Active().subspace_records.Get(16) == 0 && r0.Active().subspace_records.Get(18) == 0 && r0.SubspaceRealmId(17) == mid.Id())
    Assert(mid.Active().subspace_records.Get(0) == r0.RecordAddr() && mid.Active().subspace_records.Get(17) == mid.RecordAddr())
    Assert(mid.RecordWord(16) == r0.RecordAddr() && far.RecordWord(16) == r0.RecordAddr())
    // r0's table grew to cover subspace 0xFFFF: the mask is the committed length's, and the base did not move.
    Assert(r0.RecordWord(32) == 0xFFFF && r0.Active().subspace_records.CommittedLen() == 0x1_0000)
    Assert(r0.RecordWord(24) == r0.Active().subspace_records.EntryAddr(0))
    Assert(mid.RecordWord(32) == u64(SubspaceInit - 1) && mid.Active().subspace_records.Get(0xFFFF) != far.RecordAddr())
}
