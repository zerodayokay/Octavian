// Why: per-cluster JIT hash entropy binding must be single-assignment per issuing CodeTable and original Cage reservation without leaking across cage reuse.
// What: unit tests verifying BindClusterJitEntropy single assignment, VerifyCap ownership checks, and replacement-cage isolation.
// How: reserves and releases cages across epochs and checks that foreign capabilities, legacy tables, and replacement cages cannot read or overwrite bound entropy.

import cage
import oct_base.hash
import oct_platform.vm

test "L-504 code entropy is single assignment for the original cage and issuer" (sys: &System) {
    var reservations := vm.ReservationTable.New(sys.arena)
    defer reservations.Close()
    var owner := try cage.Cage.Reserve(mut reservations, 1, vm.ClusterPreset.Compact, 0)
    defer owner.Release(mut reservations)
    var foreign := try cage.Cage.Reserve(mut reservations, 1, vm.ClusterPreset.Compact, 0)
    defer foreign.Release(mut reservations)
    (table, cap) := try CodeTable.NewPreparedWithVerifyCap(16, 16)
    var issuing := table
    defer issuing.ReleaseWithVerifyCap(cap)
    (table: other, cap: other_cap) := try CodeTable.NewPreparedWithVerifyCap(16, 16)
    var stranger := other
    defer stranger.ReleaseWithVerifyCap(other_cap)

    (table: legacy_table, cap: legacy_cap) := try CodeTable.NewWithVerifyCap(16, 16)
    var legacy := legacy_table
    defer legacy.ReleaseWithVerifyCap(legacy_cap)

    seed := hash.Secret.New(1, 2)
    Assert(!legacy.BindClusterJitEntropy(&legacy_cap, mut owner, some(seed)))
    Assert(!issuing.BindClusterJitEntropy(&other_cap, mut owner, some(seed)))
    Assert(issuing.ClusterJitSeed(&owner).IsNone())
    Assert(issuing.BindClusterJitEntropy(&cap, mut owner, some(seed)))
    Assert(!stranger.BindClusterJitEntropy(&other_cap, mut owner, some(seed)))
    Assert(!issuing.BindClusterJitEntropy(&cap, mut owner, some(hash.Secret.New(3, 4))))
    restored := issuing.ClusterJitSeed(&owner).Must()
    Assert(restored.k0 == seed.k0 && restored.k1 == seed.k1)
    Assert(issuing.ClusterJitSeed(&foreign).IsNone())

    Assert(stranger.BindClusterJitEntropy(&other_cap, mut foreign, none))
    Assert(!stranger.BindClusterJitEntropy(&other_cap, mut foreign, some(seed)))
    Assert(stranger.ClusterJitSeed(&foreign).IsNone() && stranger.ClusterJitSeed(&owner).IsNone())
}

test "L-504 a replacement cage cannot inherit an issuer's entropy" (sys: &System) {
    var reservations := vm.ReservationTable.New(sys.arena)
    defer reservations.Close()
    (table, cap) := try CodeTable.NewPreparedWithVerifyCap(16, 16)
    var issuer := table
    defer issuer.ReleaseWithVerifyCap(cap)

    var original := try cage.Cage.Reserve(mut reservations, 1, vm.ClusterPreset.Compact, 0)
    old := original.ObjHandle()
    seed := hash.Secret.New(1, 2)
    Assert(issuer.BindClusterJitEntropy(&cap, mut original, some(seed)))
    Assert(issuer.ClusterJitSeed(&original).IsSome())
    original.Release(mut reservations)

    var replacement := try cage.Cage.Reserve(mut reservations, 1, vm.ClusterPreset.Compact, 0)
    defer replacement.Release(mut reservations)
    fresh := replacement.ObjHandle()
    Assert(old.slot == fresh.slot && old.cluster_id == fresh.cluster_id && old.epoch != fresh.epoch)
    Assert(issuer.ClusterJitSeed(&replacement).IsNone())
    Assert(!issuer.BindClusterJitEntropy(&cap, mut replacement, some(seed)))

    (table: fresh_table, cap: fresh_cap) := try CodeTable.NewPreparedWithVerifyCap(16, 16)
    var fresh_issuer := fresh_table
    defer fresh_issuer.ReleaseWithVerifyCap(fresh_cap)
    Assert(fresh_issuer.BindClusterJitEntropy(&fresh_cap, mut replacement, some(hash.Secret.New(0, 0))))
    Assert(fresh_issuer.ClusterJitSeed(&replacement).IsNone())
    Assert(!fresh_issuer.BindClusterJitEntropy(&fresh_cap, mut replacement, some(seed)))
}
