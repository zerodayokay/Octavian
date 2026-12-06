// Why: generic 64-bit and 32-bit cross-thread users-count protocols must catch concurrent slot reuse and drain cleanly before close.
// What: CountedSync (instrumented Sync adapter), AcquireWorker32, and two tests covering UsersWord step interleavings and 32-bit contention.
// How: drives UsersWord and AcquireUser32With step-by-step under CountedSync and multi-task EngineSync contention.

import oct_base.sync
import std.atomic

// Simulated `sync.Sync` instance used in `engine/exec/agents` tests
// verifying every single-step and full operation on `UsersWord` and `AcquireUser32With`.
struct CountedSync {
    eng: sync.EngineSync
    ops: u64
}

CountedSync.New(): CountedSync {
    return CountedSync(eng: sync.EngineSync.New(), ops: 0)
}

impl sync.Sync for CountedSync {
    Load(mut self, a: &atomic.Atomic[u64], const o: atomic.Order): u64 {
        self.ops = self.ops +% 1
        return self.eng.Load(a, o)
    }

    Store(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order) {
        self.ops = self.ops +% 1
        self.eng.Store(a, x, o)
    }

    Swap(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        self.ops = self.ops +% 1
        return self.eng.Swap(a, x, o)
    }

    CompareExchange(
        mut self,
        a: &atomic.Atomic[u64],
        old: u64,
        new: u64,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u64) {
        self.ops = self.ops +% 1
        return self.eng.CompareExchange(a, old, new, success, failure)
    }

    CompareExchangeWeak(
        mut self,
        a: &atomic.Atomic[u64],
        old: u64,
        new: u64,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u64) {
        self.ops = self.ops +% 1
        return self.eng.CompareExchange(a, old, new, success, failure)
    }

    FetchAdd(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        self.ops = self.ops +% 1
        return self.eng.FetchAdd(a, x, o)
    }

    FetchSub(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        self.ops = self.ops +% 1
        return self.eng.FetchSub(a, x, o)
    }

    FetchAnd(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        self.ops = self.ops +% 1
        return self.eng.FetchAnd(a, x, o)
    }

    FetchOr(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        self.ops = self.ops +% 1
        return self.eng.FetchOr(a, x, o)
    }

    FetchXor(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        self.ops = self.ops +% 1
        return self.eng.FetchXor(a, x, o)
    }

    Load32(mut self, a: &atomic.Atomic[u32], const o: atomic.Order): u32 {
        self.ops = self.ops +% 1
        return self.eng.Load32(a, o)
    }

    Store32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order) {
        self.ops = self.ops +% 1
        self.eng.Store32(a, x, o)
    }

    Swap32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        self.ops = self.ops +% 1
        return self.eng.Swap32(a, x, o)
    }

    CompareExchange32(
        mut self,
        a: &atomic.Atomic[u32],
        old: u32,
        new: u32,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u32) {
        self.ops = self.ops +% 1
        return self.eng.CompareExchange32(a, old, new, success, failure)
    }

    CompareExchangeWeak32(
        mut self,
        a: &atomic.Atomic[u32],
        old: u32,
        new: u32,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u32) {
        self.ops = self.ops +% 1
        return self.eng.CompareExchange32(a, old, new, success, failure)
    }

    FetchAdd32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        self.ops = self.ops +% 1
        return self.eng.FetchAdd32(a, x, o)
    }

    FetchSub32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        self.ops = self.ops +% 1
        return self.eng.FetchSub32(a, x, o)
    }

    FetchAnd32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        self.ops = self.ops +% 1
        return self.eng.FetchAnd32(a, x, o)
    }

    FetchOr32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        self.ops = self.ops +% 1
        return self.eng.FetchOr32(a, x, o)
    }

    FetchXor32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        self.ops = self.ops +% 1
        return self.eng.FetchXor32(a, x, o)
    }

    Fence(mut self, const o: atomic.Order) {
        self.ops = self.ops +% 1
        self.eng.Fence(o)
    }

    Spin[T](mut self, s: &atomic.Spin[T]): atomic.SpinGuard[T] from self, s {
        self.ops = self.ops +% 1
        return self.eng.Spin(s)
    }
}

test "L6-06 A24 generic UsersWord: simulated sync.Sync step interleavings, reuse detection, close/drain" (sys: &System) {
    _ = sys
    var uw := UsersWord.New()
    var sim := CountedSync.New()

    sig1 := MakeSignifier(1, 0)
    sig2 := MakeSignifier(2, 0)
    // Reopen RMW chain and publish sig1.
    _ = uw.ReopenWith(mut sim)
    uw.PublishSignifierWith(mut sim, sig1)
    Assert(uw.StepLoadSignifier(mut sim) == sig1)
    Assert(!uw.IsClosedWith(mut sim) && uw.IsDrainedWith(mut sim))

    // Normal acquire & release via generic sync.Sync.
    Assert(!uw.TryAcquireWith(mut sim, 0))
    Assert(!uw.TryAcquireWith(mut sim, sig2))
    Assert(uw.TryAcquireWith(mut sim, sig1))
    Assert(!uw.IsDrainedWith(mut sim))
    Assert(uw.StepLoadUsers(mut sim) == 1)
    _ = uw.ReleaseWith(mut sim)
    Assert(uw.IsDrainedWith(mut sim))

    // Interleaving 1: step-by-step acquire races with slot reuse before CAS, then post-inc re-check catches reuse!
    // Thread A loads users == 0 and signifier == sig1.
    cur_a := uw.StepLoadUsers(mut sim)
    Assert((cur_a & Users64ClosedBit) == 0)
    Assert(uw.StepLoadSignifier(mut sim) == sig1)
    // Meanwhile, occupant 1 closes, clears signifier, and occupant 2 reopens and publishes sig2!
    uw.CloseAndDrainWith(mut sim)
    Assert(uw.ClearSignifierWith(mut sim, sig1))
    Assert(!uw.ClearSignifierWith(mut sim, sig1))
    _ = uw.ReopenWith(mut sim)
    uw.PublishSignifierWith(mut sim, sig2)
    // Thread A executes its delayed CAS 0 -> 1, succeeds, then re-checks signifier != sig1 and rolls back!
    cas := uw.StepTryInc(mut sim, cur_a)
    Assert(cas.ok)
    Assert(uw.StepLoadSignifier(mut sim) != sig1)
    _ = uw.ReleaseWith(mut sim)
    Assert(uw.IsDrainedWith(mut sim))

    // Interleaving 2: CloseWith sets Users64ClosedBit while count > 0, refusing new acquires until drained.
    Assert(uw.TryAcquireWith(mut sim, sig2))
    prev := uw.CloseWith(mut sim)
    Assert(prev == 1)
    Assert(uw.IsClosedWith(mut sim))
    Assert(!uw.TryAcquireWith(mut sim, sig2))
    Assert(!uw.IsDrainedWith(mut sim))
    _ = uw.ReleaseWith(mut sim)
    Assert(uw.IsDrainedWith(mut sim))
    Assert(sim.ops > 0)
}

AcquireWorker32(users: &atomic.Atomic[u32], sig: &atomic.Atomic[u64], target: u64, hits: &atomic.Atomic[u32]) {
    var s := sync.EngineSync.New()
    for _ in 0..500 {
        if AcquireUser32With(mut s, users, sig, target) {
            _ = hits.FetchAdd(1, atomic.Relaxed)
            _ = ReleaseUser32With(mut s, users)
        } else {
            break
        }
    }
}

test "L6-06 A24 generic 32-bit users count matches EngineSync & simulated Sync race" (sys: &System) {
    var users := atomic.Atomic[u32].New(0)
    var sig := atomic.Atomic[u64].New(MakeSignifier(1, 3))
    var eng := sync.EngineSync.New()
    var sim := CountedSync.New()

    Assert(AcquireUser32With(mut sim, &users, &sig, MakeSignifier(1, 3)))
    Assert(!AcquireUser32With(mut eng, &users, &sig, MakeSignifier(2, 3)))
    Assert((eng.Load32(&users, atomic.Acquire) & Users32CountMask) == 1)
    _ = ReleaseUser32With(mut sim, &users)
    Assert((eng.Load32(&users, atomic.Acquire) & Users32CountMask) == 0)

    // Multi-task contention over generic EngineSync: 4 workers + 1 closer.
    _ = ReopenUsers32With(mut eng, &users)
    sig.Store(MakeSignifier(5, 3), atomic.Release)
    target := MakeSignifier(5, 3)
    var hits := atomic.Atomic[u32].New(0)
    scope sc := sys.io.Scope() {
        for _ in 0..4 {
            sc.go AcquireWorker32(&users, &sig, target, &hits)
        }
        var c := sync.EngineSync.New()
        CloseAndDrain32With(mut c, &users)
    }
    Assert((eng.Load32(&users, atomic.Acquire) & Users32ClosedBit) != 0)
    Assert((eng.Load32(&users, atomic.Acquire) & Users32CountMask) == 0)
    _ = hits.Load(atomic.Relaxed)
}
