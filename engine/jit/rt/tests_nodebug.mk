// Why: Private NoDebug staging needs unit tests confirming table-image binding, dependency transitions, and cross-table/realm refusal.
// What: Test for StageNoDebug, CompileFold, CompileBlindedFold, Register, Break, and Close.
// How: Stages a verified Ray function in an isolated CodeTable and asserts exact dependency byte transitions and invalidation cleanup.

import glint
import oct_base.hash
import oct_front.lumen
import oct_heap.trusted
import oct_object.protector
import oct_platform.vm
import masm_x64

NoDebugStageRefused(a: &Arena, table: mut trusted.CodeTable, fn_index: u32, image: trusted.ImageRef,
    realm_id: u32): bool {
    return match StageNoDebug(a, mut *table, fn_index, image, realm_id) {
        ok(stage) {
            _ = stage.Close(0)
            false
        }
        err(e) {
            match e {
                vm.RangeError { true }
                _ { false }
            }
        }
    }
}

test "J32 staged NoDebug owns the exact table image and committed realm byte" (sys: &System) {
    a := sys.arena
    var reservations := vm.ReservationTable.New(a)
    defer reservations.Close()
    var space := trusted.TrustedSpace.New(a, mut reservations, 41, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut space, &reservations)
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewPreparedWithVerifyCap(32, 2).Must()
    (table: other_table, cap: other_cap) := trusted.CodeTable.NewPreparedWithVerifyCap(32, 1).Must()
    var ct := table
    var other := other_table
    rec := glint.DrvVerifiedFunction(a, "'use strict'; function fold() { return 17 + 19 }").Must()
    index := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
    unverified := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
    alien := lumen.MakeFunction(mut other, &alloc, a, &rec).Must()
    Assert(index == alien)
    Assert(FirstGlintTestVerify(a, &ct, &cap, index))
    Assert(FirstGlintTestVerify(a, &other, &other_cap, alien))
    img := ct.States().Verified(index).Must().Ref()
    other_img := other.States().Verified(alien).Must().Ref()
    before := ct.AllocatedCount()
    Assert(NoDebugStageRefused(a, mut ct, index, other_img, 7))
    Assert(NoDebugStageRefused(a, mut other, alien, img, 7))
    Assert(NoDebugStageRefused(a, mut ct, unverified, img, 7))
    Assert(NoDebugStageRefused(a, mut ct, 0xFFFF_FFFF, img, 7))
    Assert(NoDebugStageRefused(a, mut ct, index, img, 0xFFFF_FFFF))
    Assert(before == ct.AllocatedCount() && before == ct.CommittedLen())

    var stage := StageNoDebug(a, mut ct, index, img, 7).Must()
    var sibling := StageNoDebug(a, mut other, alien, other_img, 7).Must()
    slot := stage.Index()
    Assert(slot == before && stage.table.GetCodeObject(slot).IsNone())
    folded := stage.CompileFold(a).Must()
    Assert(folded.FunctionIndex() == index && folded.Image().Addr() == img.Addr())
    Assert(folded.Reservation().Index() == slot && folded.StillPending(stage.table))
    Assert(!folded.StillPending(sibling.table))
    masked := stage.CompileBlindedFold(a, hash.Secret.New(17, 19)).Must()
    candidate := masked.Fold()
    Assert(candidate.FunctionIndex() == index && candidate.Image().Addr() == img.Addr())
    Assert(candidate.Reservation().Index() == slot && candidate.StillPending(stage.table))
    Assert(!candidate.StillPending(sibling.table))
    Assert(candidate.Native().Storage().Len() > candidate.Native().Bytes().Len())
    base: u64 = 0x10_0000
    reach := masm_x64.Reach(chunk: base, chunk_len: 4096, far: false)
    relocated := masked.Relocate(a, base, 0xF_0000, 0x11_0000, &reach).Must()
    Assert(relocated.Artifact().Fold().Reservation().Index() == slot)
    Assert(relocated.Storage().Len() == candidate.Native().Storage().Len())
    Assert(stage.table.GetCodeObject(slot).IsNone())
    Assert(stage.DepState().Must() == protector.DepUnvalidated)
    Assert(stage.Register().Must())
    Assert(stage.DepState().Must() == protector.DepValid)
    Assert(!stage.Register().Must())
    Assert(sibling.Register().Must())
    Assert(stage.Break(1))
    Assert(stage.DepState().Must() == protector.DepInvalid)
    Assert(sibling.DepState().Must() == protector.DepValid)
    Assert(!stage.Break(2) && !stage.Register().Must())
    Assert(stage.Close(3))
    Assert(sibling.Close(3))

    var next := StageNoDebug(a, mut ct, index, img, 7).Must()
    new_slot := next.Index()
    Assert(new_slot != slot && next.Register().Must())
    Assert(next.DepState().Must() == protector.DepValid)
    Assert(next.Close(4))
    Assert(ct.GetFunction(index).Must().Kind() == trusted.CodeKindRay)
    Assert(ct.GetCodeObject(slot).IsNone() && ct.GetCodeObject(new_slot).IsNone())
    Assert(ct.FreeImages(&alloc) == 2 && other.FreeImages(&alloc) == 1)
    ct.ReleaseWithVerifyCap(cap)
    other.ReleaseWithVerifyCap(other_cap)
    Assert(alloc.Release().leaked_blocks == 0)
    pool.Close()
    Assert(space.Teardown(mut reservations) == 0)
}
