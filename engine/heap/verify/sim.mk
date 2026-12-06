// Why: protocol simulations must intercept every shared-memory operation to enforce single-operation step granularity while running the same generic engine code.
// What: `SimSync` (`New`, `StepOps`, `TotalOps`, `BeginStep`) implementing `oct_base.sync.Sync`.
// How: wraps `std.atomic.Atomic` with sequentially consistent operations and counts ops per step so the scheduler detects coarse multi-op steps.

import oct_base.sync
import std.atomic

/// Simulated `sync.Sync`: sequentially consistent, one counted operation per call.
export struct SimSync {
    eng: sync.EngineSync
    ops_in_step: u32
    ops_total: u64
}

/// Returns a simulated instance with no operation counted.
export SimSync.New(): SimSync {
    return SimSync(eng: sync.EngineSync.New(), ops_in_step: 0, ops_total: 0)
}

/// Shared-memory operations of the current step.
export SimSync.StepOps(&self): u32 {
    return self.ops_in_step
}

/// Shared-memory operations since `New`.
export SimSync.TotalOps(&self): u64 {
    return self.ops_total
}

/// Starts a step: the scheduler calls it before each `Protocol.Step`.
export SimSync.BeginStep(mut self) {
    self.ops_in_step = 0
}

SimSync.Count(mut self) {
    self.ops_in_step = self.ops_in_step +% 1
    self.ops_total = self.ops_total +% 1
}

// Every method forwards to the engine instance under the caller's order: one task runs at a time, so the order changes
// nothing the simulation observes, and forwarding keeps the order checks of `sync`'s wrappers meaningful.
impl sync.Sync for SimSync {
    Load(mut self, a: &atomic.Atomic[u64], const o: atomic.Order): u64 {
        self.Count()
        return self.eng.Load(a, o)
    }

    Store(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order) {
        self.Count()
        self.eng.Store(a, x, o)
    }

    Swap(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        self.Count()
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
        self.Count()
        return self.eng.CompareExchange(a, old, new, success, failure)
    }

    // Never fails spuriously: a spurious failure is a retry the protocol's next step makes anyway.
    CompareExchangeWeak(
        mut self,
        a: &atomic.Atomic[u64],
        old: u64,
        new: u64,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u64) {
        self.Count()
        return self.eng.CompareExchange(a, old, new, success, failure)
    }

    FetchAdd(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        self.Count()
        return self.eng.FetchAdd(a, x, o)
    }

    FetchSub(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        self.Count()
        return self.eng.FetchSub(a, x, o)
    }

    FetchAnd(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        self.Count()
        return self.eng.FetchAnd(a, x, o)
    }

    FetchOr(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        self.Count()
        return self.eng.FetchOr(a, x, o)
    }

    FetchXor(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        self.Count()
        return self.eng.FetchXor(a, x, o)
    }

    Load32(mut self, a: &atomic.Atomic[u32], const o: atomic.Order): u32 {
        self.Count()
        return self.eng.Load32(a, o)
    }

    Store32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order) {
        self.Count()
        self.eng.Store32(a, x, o)
    }

    Swap32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        self.Count()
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
        self.Count()
        return self.eng.CompareExchange32(a, old, new, success, failure)
    }

    // Never fails spuriously, as CompareExchangeWeak.
    CompareExchangeWeak32(
        mut self,
        a: &atomic.Atomic[u32],
        old: u32,
        new: u32,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u32) {
        self.Count()
        return self.eng.CompareExchange32(a, old, new, success, failure)
    }

    FetchAdd32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        self.Count()
        return self.eng.FetchAdd32(a, x, o)
    }

    FetchSub32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        self.Count()
        return self.eng.FetchSub32(a, x, o)
    }

    FetchAnd32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        self.Count()
        return self.eng.FetchAnd32(a, x, o)
    }

    FetchOr32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        self.Count()
        return self.eng.FetchOr32(a, x, o)
    }

    FetchXor32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        self.Count()
        return self.eng.FetchXor32(a, x, o)
    }

    Fence(mut self, const o: atomic.Order) {
        self.Count()
        self.eng.Fence(o)
    }

    // A lock taken and released inside one step is one operation; a step never holds a guard past its end, since the
    // guard borrows this instance. One task runs at a time, so the lock is always free here.
    Spin[T](mut self, s: &atomic.Spin[T]): atomic.SpinGuard[T] from self, s {
        self.Count()
        return self.eng.Spin(s)
    }
}
