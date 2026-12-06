// Why: cx.realm must track the active realm record address across EnterRealm and nested
// PushFrame/PopFrame realm switches.
// What: unit test verifying EnterRealm, RealmMatches, and cell-4 realm save/restore.
// How: creates two test realms, pushes a frame targeting the second realm, and asserts
// cx.realm updates on push and restores the caller's record address on pop.

import oct_base.hash
import oct_heap.cx
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.realm
import oct_object.shape
import oct_platform.vm

test "RL1: EnterRealm names the realm's record; a push keeps the caller's record in cell 4 and the pop restores it" (sys: &System) {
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
    var r0 := try realm.Realm.New(&a, &ss, none, 1, 0, 1, 0x8000_0001, secret)
    defer r0.Release()
    var r1 := try realm.Realm.New(&a, &ss, none, 2, 1, 1, 0x8000_0002, secret)
    defer r1.Release()

    var ct := trusted.CodeTable.New(8, 8).Must()
    defer ct.Release()
    f00 := ct.AllocRayFunction(0, 0).Must()
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    defer vs.Release()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    pk_c := c.AgentPoke()
    Assert(StartAgentLimits(c.CxMut(), pk_c, &vs))

    // Test 8: the match holds for the realm entered only, never for the other realm or for no realm.
    Assert(!RealmMatches(c.Cx(), &r0))
    EnterRealm(c.CxMut(), &r0)
    Assert(u64(c.Cx().realm) == r0.RecordAddr() && c.Cx().realm != 0)
    Assert(RealmMatches(c.Cx(), &r0) && !RealmMatches(c.Cx(), &r1))

    // Test 7: a call into r1's function: cell 4 is r0's record address, whole (its high bits included), and
    // `cx.realm` is r1's until the pop.
    var h := roots.Heap.Of(mut c)
    fp := h.Cx().vm_sp
    f := CallFrame(
        fn_index: f00,
        arity: 0,
        regs: 0,
        argc: 0,
        return_state: 9,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: Trunc[uint](r1.RecordAddr()),
    )
    Assert(PushFrame(mut h, mut vs, &f) == word.Undefined)
    Assert(vs.ReadFrameCell(fp, stack.CellCallerRealm) == r0.RecordAddr())
    Assert(RealmMatches(h.Cx(), &r1) && !RealmMatches(h.Cx(), &r0))
    Assert(PopFrame(h.CxMut(), &vs, fp) == 0)
    Assert(RealmMatches(h.Cx(), &r0) && h.Cx().vm_sp == fp)
}
