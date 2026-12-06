// Why: Abstracts atomic memory operations and spinlocks behind an interface so concurrent engine protocols run identically on real hardware atomics and deterministic interleaving simulators.
// What: `Layer`, `Sync` interface, `EngineSync`, and compile-time order-checked free wrappers (`Load`, `Store`, `Swap`, `CompareExchange`, `CompareExchangeWeak`, `Fetch*`, `*32` variants, and `Fence`).
// How: `EngineSync` delegates directly to `std.atomic` with zero overhead, while `requires` clauses enforce valid `atomic.Order` parameters at compile time (`E0706`).

import bits
import std.atomic

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer()
}

/// Atomics and spinlock interface for engine concurrency protocols.
/// Protocols are written generic over `S: Sync` so production code runs over
/// `EngineSync` (zero-cost `std.atomic`) and deterministic interleaving simulators
/// interleave steps through a simulated instance.
///
/// Use the free generic wrapper functions (`Load`, `Load32`, `Store`, `Store32`,
/// etc.) for compile-time `atomic.Order` checking (`E0706`).
export interface Sync {
    /// Atomically loads the current 64-bit value of `a` with memory order `o`.
    Load(mut self, a: &atomic.Atomic[u64], const o: atomic.Order): u64
    /// Atomically stores 64-bit `x` into `a` with memory order `o`.
    Store(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order)
    /// Atomically replaces the 64-bit value of `a` with `x` and returns the previous value.
    Swap(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64
    /// Atomically compares 64-bit `a` against `old` and, if equal, replaces it with `new`.
    CompareExchange(
        mut self,
        a: &atomic.Atomic[u64],
        old: u64,
        new: u64,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u64)
    /// Weak 64-bit compare-and-exchange that may fail spuriously for retry loops.
    CompareExchangeWeak(
        mut self,
        a: &atomic.Atomic[u64],
        old: u64,
        new: u64,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u64)
    /// Atomically adds `x` (wrapping) to 64-bit `a` and returns the previous value.
    FetchAdd(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64
    /// Atomically subtracts `x` (wrapping) from 64-bit `a` and returns the previous value.
    FetchSub(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64
    /// Atomically performs bitwise AND of 64-bit `a` with `x` and returns the previous value.
    FetchAnd(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64
    /// Atomically performs bitwise OR of 64-bit `a` with `x` and returns the previous value.
    FetchOr(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64
    /// Atomically performs bitwise XOR of 64-bit `a` with `x` and returns the previous value.
    FetchXor(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64

    /// Atomically loads the current 32-bit value of `a` with memory order `o`.
    Load32(mut self, a: &atomic.Atomic[u32], const o: atomic.Order): u32
    /// Atomically stores 32-bit `x` into `a` with memory order `o`.
    Store32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order)
    /// Atomically replaces the 32-bit value of `a` with `x` and returns the previous value.
    Swap32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32
    /// Atomically compares 32-bit `a` against `old` and, if equal, replaces it with `new`.
    CompareExchange32(
        mut self,
        a: &atomic.Atomic[u32],
        old: u32,
        new: u32,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u32)
    /// Weak 32-bit compare-and-exchange that may fail spuriously for retry loops.
    CompareExchangeWeak32(
        mut self,
        a: &atomic.Atomic[u32],
        old: u32,
        new: u32,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u32)
    /// Atomically adds `x` (wrapping) to 32-bit `a` and returns the previous value.
    FetchAdd32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32
    /// Atomically subtracts `x` (wrapping) from 32-bit `a` and returns the previous value.
    FetchSub32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32
    /// Atomically performs bitwise AND of 32-bit `a` with `x` and returns the previous value.
    FetchAnd32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32
    /// Atomically performs bitwise OR of 32-bit `a` with `x` and returns the previous value.
    FetchOr32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32
    /// Atomically performs bitwise XOR of 32-bit `a` with `x` and returns the previous value.
    FetchXor32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32

    /// Emits a standalone memory fence with order `o`.
    Fence(mut self, const o: atomic.Order)
    /// Acquires `s` and returns its linear guard.
    Spin[T](mut self, s: &atomic.Spin[T]): atomic.SpinGuard[T] from self, s
}

/// Hardware-backed `Sync` implementation delegating directly to `std.atomic`.
export struct EngineSync {
    unused: u8
}

/// Returns a stateless `EngineSync` instance.
export EngineSync.New(): EngineSync {
    return EngineSync(unused: 0)
}

Cas64WithFailure(
    a: &atomic.Atomic[u64],
    old: u64,
    new: u64,
    const success: atomic.Order,
    const failure: atomic.Order,
    weak: bool,
): (ok: bool, value: u64)
    // INVARIANT sync-order: success order must be a valid RMW order (CanModify)
    requires success.CanModify()
{
    if !failure.CanStore() {
        if weak {
            // success/acquire; pairs with release/acq_rel/seq_cst writes on the same word
            return a.CompareExchangeWeak(old, new, success, atomic.Acquire)
        }
        // success/acquire; pairs with release/acq_rel/seq_cst writes on the same word
        return a.CompareExchange(old, new, success, atomic.Acquire)
    }
    if failure.CanFence() {
        if weak {
            // success/seq_cst; pairs with seq_cst operations in the total order
            return a.CompareExchangeWeak(old, new, success, atomic.SeqCst)
        }
        // success/seq_cst; pairs with seq_cst operations in the total order
        return a.CompareExchange(old, new, success, atomic.SeqCst)
    }
    if weak {
        // success/relaxed; pairs with atomic accesses on the same word
        return a.CompareExchangeWeak(old, new, success, atomic.Relaxed)
    }
    // success/relaxed; pairs with atomic accesses on the same word
    return a.CompareExchange(old, new, success, atomic.Relaxed)
}

Cas64Dispatch(
    a: &atomic.Atomic[u64],
    old: u64,
    new: u64,
    const success: atomic.Order,
    const failure: atomic.Order,
    weak: bool,
): (ok: bool, value: u64) {
    if !success.CanModify() || !failure.CanLoad() || !failure.CanModify() {
        if weak {
            // seq_cst/seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the wrapper
            return a.CompareExchangeWeak(old, new, atomic.SeqCst, atomic.SeqCst)
        }
        // seq_cst/seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
        // defensive fallback when the impl is called directly, bypassing the wrapper
        return a.CompareExchange(old, new, atomic.SeqCst, atomic.SeqCst)
    }
    if !success.CanFence() {
        return Cas64WithFailure(a, old, new, atomic.Relaxed, failure, weak)
    }
    if !success.CanLoad() && !success.CanStore() {
        return Cas64WithFailure(a, old, new, atomic.AcqRel, failure, weak)
    }
    if !success.CanStore() {
        return Cas64WithFailure(a, old, new, atomic.Acquire, failure, weak)
    }
    if !success.CanLoad() {
        return Cas64WithFailure(a, old, new, atomic.Release, failure, weak)
    }
    return Cas64WithFailure(a, old, new, atomic.SeqCst, failure, weak)
}

Cas32WithFailure(
    a: &atomic.Atomic[u32],
    old: u32,
    new: u32,
    const success: atomic.Order,
    const failure: atomic.Order,
    weak: bool,
): (ok: bool, value: u32)
    // INVARIANT sync-order: success order must be a valid RMW order (CanModify)
    requires success.CanModify()
{
    if !failure.CanStore() {
        if weak {
            // success/acquire; pairs with release/acq_rel/seq_cst writes on the same word
            return a.CompareExchangeWeak(old, new, success, atomic.Acquire)
        }
        // success/acquire; pairs with release/acq_rel/seq_cst writes on the same word
        return a.CompareExchange(old, new, success, atomic.Acquire)
    }
    if failure.CanFence() {
        if weak {
            // success/seq_cst; pairs with seq_cst operations in the total order
            return a.CompareExchangeWeak(old, new, success, atomic.SeqCst)
        }
        // success/seq_cst; pairs with seq_cst operations in the total order
        return a.CompareExchange(old, new, success, atomic.SeqCst)
    }
    if weak {
        // success/relaxed; pairs with atomic accesses on the same word
        return a.CompareExchangeWeak(old, new, success, atomic.Relaxed)
    }
    // success/relaxed; pairs with atomic accesses on the same word
    return a.CompareExchange(old, new, success, atomic.Relaxed)
}

Cas32Dispatch(
    a: &atomic.Atomic[u32],
    old: u32,
    new: u32,
    const success: atomic.Order,
    const failure: atomic.Order,
    weak: bool,
): (ok: bool, value: u32) {
    if !success.CanModify() || !failure.CanLoad() || !failure.CanModify() {
        if weak {
            // seq_cst/seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the wrapper
            return a.CompareExchangeWeak(old, new, atomic.SeqCst, atomic.SeqCst)
        }
        // seq_cst/seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
        // defensive fallback when the impl is called directly, bypassing the wrapper
        return a.CompareExchange(old, new, atomic.SeqCst, atomic.SeqCst)
    }
    if !success.CanFence() {
        return Cas32WithFailure(a, old, new, atomic.Relaxed, failure, weak)
    }
    if !success.CanLoad() && !success.CanStore() {
        return Cas32WithFailure(a, old, new, atomic.AcqRel, failure, weak)
    }
    if !success.CanStore() {
        return Cas32WithFailure(a, old, new, atomic.Acquire, failure, weak)
    }
    if !success.CanLoad() {
        return Cas32WithFailure(a, old, new, atomic.Release, failure, weak)
    }
    return Cas32WithFailure(a, old, new, atomic.SeqCst, failure, weak)
}

impl Sync for EngineSync {
    Load(mut self, a: &atomic.Atomic[u64], const o: atomic.Order): u64 {
        if !o.CanLoad() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the Load wrapper
            return a.Load(atomic.SeqCst)
        }
        if !o.CanStore() {
            // acquire; pairs with a release or seq_cst store on the same word
            return a.Load(atomic.Acquire)
        }
        if !o.CanModify() {
            // unordered; pairs with unordered/atomic writes with no ordering edge
            return a.Load(atomic.Unordered)
        }
        if o.CanFence() {
            // seq_cst; pairs with seq_cst operations in the total order
            return a.Load(atomic.SeqCst)
        }
        // relaxed; pairs with atomic writes to the same word (single modification order)
        return a.Load(atomic.Relaxed)
    }

    Store(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order) {
        if !o.CanStore() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the Store wrapper
            a.Store(x, atomic.SeqCst)
            return
        }
        if !o.CanLoad() {
            // release; pairs with an acquire or seq_cst load on the same word
            a.Store(x, atomic.Release)
            return
        }
        if !o.CanModify() {
            // unordered; pairs with unordered/atomic reads with no ordering edge
            a.Store(x, atomic.Unordered)
            return
        }
        if o.CanFence() {
            // seq_cst; pairs with seq_cst operations in the total order
            a.Store(x, atomic.SeqCst)
            return
        }
        // relaxed; pairs with atomic reads of the same word (single modification order)
        a.Store(x, atomic.Relaxed)
    }

    Swap(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        if !o.CanModify() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the Swap wrapper
            return a.Swap(x, atomic.SeqCst)
        }
        if !o.CanFence() {
            // relaxed; pairs with atomic accesses on the same word
            return a.Swap(x, atomic.Relaxed)
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release writes and acquire reads on the same word
            return a.Swap(x, atomic.AcqRel)
        }
        if !o.CanStore() {
            // acquire; pairs with release or seq_cst writes on the same word
            return a.Swap(x, atomic.Acquire)
        }
        if !o.CanLoad() {
            // release; pairs with acquire or seq_cst reads on the same word
            return a.Swap(x, atomic.Release)
        }
        // seq_cst; pairs with seq_cst operations in the total order
        return a.Swap(x, atomic.SeqCst)
    }

    CompareExchange(
        mut self,
        a: &atomic.Atomic[u64],
        old: u64,
        new: u64,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u64) {
        return Cas64Dispatch(a, old, new, success, failure, false)
    }

    CompareExchangeWeak(
        mut self,
        a: &atomic.Atomic[u64],
        old: u64,
        new: u64,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u64) {
        return Cas64Dispatch(a, old, new, success, failure, true)
    }

    FetchAdd(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        if !o.CanModify() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the FetchAdd wrapper
            return a.FetchAdd(x, atomic.SeqCst)
        }
        if !o.CanFence() {
            // relaxed; pairs with atomic accesses on the same word
            return a.FetchAdd(x, atomic.Relaxed)
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release writes and acquire reads on the same word
            return a.FetchAdd(x, atomic.AcqRel)
        }
        if !o.CanStore() {
            // acquire; pairs with release or seq_cst writes on the same word
            return a.FetchAdd(x, atomic.Acquire)
        }
        if !o.CanLoad() {
            // release; pairs with acquire or seq_cst reads on the same word
            return a.FetchAdd(x, atomic.Release)
        }
        // seq_cst; pairs with seq_cst operations in the total order
        return a.FetchAdd(x, atomic.SeqCst)
    }

    FetchSub(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        if !o.CanModify() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the FetchSub wrapper
            return a.FetchSub(x, atomic.SeqCst)
        }
        if !o.CanFence() {
            // relaxed; pairs with atomic accesses on the same word
            return a.FetchSub(x, atomic.Relaxed)
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release writes and acquire reads on the same word
            return a.FetchSub(x, atomic.AcqRel)
        }
        if !o.CanStore() {
            // acquire; pairs with release or seq_cst writes on the same word
            return a.FetchSub(x, atomic.Acquire)
        }
        if !o.CanLoad() {
            // release; pairs with acquire or seq_cst reads on the same word
            return a.FetchSub(x, atomic.Release)
        }
        // seq_cst; pairs with seq_cst operations in the total order
        return a.FetchSub(x, atomic.SeqCst)
    }

    FetchAnd(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        if !o.CanModify() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the FetchAnd wrapper
            return a.FetchAnd(x, atomic.SeqCst)
        }
        if !o.CanFence() {
            // relaxed; pairs with atomic accesses on the same word
            return a.FetchAnd(x, atomic.Relaxed)
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release writes and acquire reads on the same word
            return a.FetchAnd(x, atomic.AcqRel)
        }
        if !o.CanStore() {
            // acquire; pairs with release or seq_cst writes on the same word
            return a.FetchAnd(x, atomic.Acquire)
        }
        if !o.CanLoad() {
            // release; pairs with acquire or seq_cst reads on the same word
            return a.FetchAnd(x, atomic.Release)
        }
        // seq_cst; pairs with seq_cst operations in the total order
        return a.FetchAnd(x, atomic.SeqCst)
    }

    FetchOr(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        if !o.CanModify() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the FetchOr wrapper
            return a.FetchOr(x, atomic.SeqCst)
        }
        if !o.CanFence() {
            // relaxed; pairs with atomic accesses on the same word
            return a.FetchOr(x, atomic.Relaxed)
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release writes and acquire reads on the same word
            return a.FetchOr(x, atomic.AcqRel)
        }
        if !o.CanStore() {
            // acquire; pairs with release or seq_cst writes on the same word
            return a.FetchOr(x, atomic.Acquire)
        }
        if !o.CanLoad() {
            // release; pairs with acquire or seq_cst reads on the same word
            return a.FetchOr(x, atomic.Release)
        }
        // seq_cst; pairs with seq_cst operations in the total order
        return a.FetchOr(x, atomic.SeqCst)
    }

    FetchXor(mut self, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64 {
        if !o.CanModify() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the FetchXor wrapper
            return a.FetchXor(x, atomic.SeqCst)
        }
        if !o.CanFence() {
            // relaxed; pairs with atomic accesses on the same word
            return a.FetchXor(x, atomic.Relaxed)
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release writes and acquire reads on the same word
            return a.FetchXor(x, atomic.AcqRel)
        }
        if !o.CanStore() {
            // acquire; pairs with release or seq_cst writes on the same word
            return a.FetchXor(x, atomic.Acquire)
        }
        if !o.CanLoad() {
            // release; pairs with acquire or seq_cst reads on the same word
            return a.FetchXor(x, atomic.Release)
        }
        // seq_cst; pairs with seq_cst operations in the total order
        return a.FetchXor(x, atomic.SeqCst)
    }

    Load32(mut self, a: &atomic.Atomic[u32], const o: atomic.Order): u32 {
        if !o.CanLoad() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the Load32 wrapper
            return a.Load(atomic.SeqCst)
        }
        if !o.CanStore() {
            // acquire; pairs with a release or seq_cst store on the same word
            return a.Load(atomic.Acquire)
        }
        if !o.CanModify() {
            // unordered; pairs with unordered/atomic writes with no ordering edge
            return a.Load(atomic.Unordered)
        }
        if o.CanFence() {
            // seq_cst; pairs with seq_cst operations in the total order
            return a.Load(atomic.SeqCst)
        }
        // relaxed; pairs with atomic writes to the same word (single modification order)
        return a.Load(atomic.Relaxed)
    }

    Store32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order) {
        if !o.CanStore() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the Store32 wrapper
            a.Store(x, atomic.SeqCst)
            return
        }
        if !o.CanLoad() {
            // release; pairs with an acquire or seq_cst load on the same word
            a.Store(x, atomic.Release)
            return
        }
        if !o.CanModify() {
            // unordered; pairs with unordered/atomic reads with no ordering edge
            a.Store(x, atomic.Unordered)
            return
        }
        if o.CanFence() {
            // seq_cst; pairs with seq_cst operations in the total order
            a.Store(x, atomic.SeqCst)
            return
        }
        // relaxed; pairs with atomic reads of the same word (single modification order)
        a.Store(x, atomic.Relaxed)
    }

    Swap32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        if !o.CanModify() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the Swap32 wrapper
            return a.Swap(x, atomic.SeqCst)
        }
        if !o.CanFence() {
            // relaxed; pairs with atomic accesses on the same word
            return a.Swap(x, atomic.Relaxed)
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release writes and acquire reads on the same word
            return a.Swap(x, atomic.AcqRel)
        }
        if !o.CanStore() {
            // acquire; pairs with release or seq_cst writes on the same word
            return a.Swap(x, atomic.Acquire)
        }
        if !o.CanLoad() {
            // release; pairs with acquire or seq_cst reads on the same word
            return a.Swap(x, atomic.Release)
        }
        // seq_cst; pairs with seq_cst operations in the total order
        return a.Swap(x, atomic.SeqCst)
    }

    CompareExchange32(
        mut self,
        a: &atomic.Atomic[u32],
        old: u32,
        new: u32,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u32) {
        return Cas32Dispatch(a, old, new, success, failure, false)
    }

    CompareExchangeWeak32(
        mut self,
        a: &atomic.Atomic[u32],
        old: u32,
        new: u32,
        const success: atomic.Order,
        const failure: atomic.Order,
    ): (ok: bool, value: u32) {
        return Cas32Dispatch(a, old, new, success, failure, true)
    }

    FetchAdd32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        if !o.CanModify() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the FetchAdd32 wrapper
            return a.FetchAdd(x, atomic.SeqCst)
        }
        if !o.CanFence() {
            // relaxed; pairs with atomic accesses on the same word
            return a.FetchAdd(x, atomic.Relaxed)
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release writes and acquire reads on the same word
            return a.FetchAdd(x, atomic.AcqRel)
        }
        if !o.CanStore() {
            // acquire; pairs with release or seq_cst writes on the same word
            return a.FetchAdd(x, atomic.Acquire)
        }
        if !o.CanLoad() {
            // release; pairs with acquire or seq_cst reads on the same word
            return a.FetchAdd(x, atomic.Release)
        }
        // seq_cst; pairs with seq_cst operations in the total order
        return a.FetchAdd(x, atomic.SeqCst)
    }

    FetchSub32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        if !o.CanModify() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the FetchSub32 wrapper
            return a.FetchSub(x, atomic.SeqCst)
        }
        if !o.CanFence() {
            // relaxed; pairs with atomic accesses on the same word
            return a.FetchSub(x, atomic.Relaxed)
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release writes and acquire reads on the same word
            return a.FetchSub(x, atomic.AcqRel)
        }
        if !o.CanStore() {
            // acquire; pairs with release or seq_cst writes on the same word
            return a.FetchSub(x, atomic.Acquire)
        }
        if !o.CanLoad() {
            // release; pairs with acquire or seq_cst reads on the same word
            return a.FetchSub(x, atomic.Release)
        }
        // seq_cst; pairs with seq_cst operations in the total order
        return a.FetchSub(x, atomic.SeqCst)
    }

    FetchAnd32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        if !o.CanModify() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the FetchAnd32 wrapper
            return a.FetchAnd(x, atomic.SeqCst)
        }
        if !o.CanFence() {
            // relaxed; pairs with atomic accesses on the same word
            return a.FetchAnd(x, atomic.Relaxed)
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release writes and acquire reads on the same word
            return a.FetchAnd(x, atomic.AcqRel)
        }
        if !o.CanStore() {
            // acquire; pairs with release or seq_cst writes on the same word
            return a.FetchAnd(x, atomic.Acquire)
        }
        if !o.CanLoad() {
            // release; pairs with acquire or seq_cst reads on the same word
            return a.FetchAnd(x, atomic.Release)
        }
        // seq_cst; pairs with seq_cst operations in the total order
        return a.FetchAnd(x, atomic.SeqCst)
    }

    FetchOr32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        if !o.CanModify() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the FetchOr32 wrapper
            return a.FetchOr(x, atomic.SeqCst)
        }
        if !o.CanFence() {
            // relaxed; pairs with atomic accesses on the same word
            return a.FetchOr(x, atomic.Relaxed)
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release writes and acquire reads on the same word
            return a.FetchOr(x, atomic.AcqRel)
        }
        if !o.CanStore() {
            // acquire; pairs with release or seq_cst writes on the same word
            return a.FetchOr(x, atomic.Acquire)
        }
        if !o.CanLoad() {
            // release; pairs with acquire or seq_cst reads on the same word
            return a.FetchOr(x, atomic.Release)
        }
        // seq_cst; pairs with seq_cst operations in the total order
        return a.FetchOr(x, atomic.SeqCst)
    }

    FetchXor32(mut self, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32 {
        if !o.CanModify() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the FetchXor32 wrapper
            return a.FetchXor(x, atomic.SeqCst)
        }
        if !o.CanFence() {
            // relaxed; pairs with atomic accesses on the same word
            return a.FetchXor(x, atomic.Relaxed)
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release writes and acquire reads on the same word
            return a.FetchXor(x, atomic.AcqRel)
        }
        if !o.CanStore() {
            // acquire; pairs with release or seq_cst writes on the same word
            return a.FetchXor(x, atomic.Acquire)
        }
        if !o.CanLoad() {
            // release; pairs with acquire or seq_cst reads on the same word
            return a.FetchXor(x, atomic.Release)
        }
        // seq_cst; pairs with seq_cst operations in the total order
        return a.FetchXor(x, atomic.SeqCst)
    }

    Fence(mut self, const o: atomic.Order) {
        if !o.CanFence() {
            // seq_cst; pairs with what the caller's order pairs with (seq_cst is as strong as any order);
            // defensive fallback when the impl is called directly, bypassing the Fence wrapper
            atomic.Fence(atomic.SeqCst)
            return
        }
        if !o.CanLoad() && !o.CanStore() {
            // acq_rel; pairs with release/acquire operations across threads
            atomic.Fence(atomic.AcqRel)
            return
        }
        if !o.CanStore() {
            // acquire; pairs with preceding relaxed loads and remote release stores/fences
            atomic.Fence(atomic.Acquire)
            return
        }
        if !o.CanLoad() {
            // release; pairs with subsequent relaxed stores and remote acquire loads/fences
            atomic.Fence(atomic.Release)
            return
        }
        // seq_cst; pairs with seq_cst fences and operations in the total order
        atomic.Fence(atomic.SeqCst)
    }

    Spin[T](mut self, s: &atomic.Spin[T]): atomic.SpinGuard[T] from self, s {
        // acquire; pairs with release store in SpinGuard.Unlock
        return s.Lock()
    }
}

/// Compile-time-checked 64-bit atomic load through a `Sync` backend (`E0706` on invalid load orders).
export Load[S: Sync](s: mut S, a: &atomic.Atomic[u64], const o: atomic.Order): u64
    // INVARIANT sync-order: Load requires a valid load order (Relaxed, Acquire, SeqCst, Unordered)
    requires o.CanLoad()
{
    return s.Load(a, o)
}

/// Compile-time-checked 64-bit atomic store through a `Sync` backend (`E0706` on invalid store orders).
export Store[S: Sync](s: mut S, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order)
    // INVARIANT sync-order: Store requires a valid store order (Relaxed, Release, SeqCst, Unordered)
    requires o.CanStore()
{
    s.Store(a, x, o)
}

/// Compile-time-checked 64-bit atomic swap through a `Sync` backend (`E0706` on Unordered).
export Swap[S: Sync](s: mut S, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64
    // INVARIANT sync-order: Swap requires a valid RMW order (any order except Unordered)
    requires o.CanModify()
{
    return s.Swap(a, x, o)
}

/// Compile-time-checked strong 64-bit compare-and-exchange through a `Sync` backend.
export CompareExchange[S: Sync](
    s: mut S,
    a: &atomic.Atomic[u64],
    old: u64,
    new: u64,
    const success: atomic.Order,
    const failure: atomic.Order,
): (ok: bool, value: u64)
    // INVARIANT sync-order: CompareExchange success order must be a valid RMW order
    requires success.CanModify()
    // INVARIANT sync-order: CompareExchange failure order must be a valid non-releasing load order
    requires failure.CanLoad() && failure.CanModify()
{
    return s.CompareExchange(a, old, new, success, failure)
}

/// Compile-time-checked weak 64-bit compare-and-exchange through a `Sync` backend.
export CompareExchangeWeak[S: Sync](
    s: mut S,
    a: &atomic.Atomic[u64],
    old: u64,
    new: u64,
    const success: atomic.Order,
    const failure: atomic.Order,
): (ok: bool, value: u64)
    // INVARIANT sync-order: CompareExchangeWeak success order must be a valid RMW order
    requires success.CanModify()
    // INVARIANT sync-order: CompareExchangeWeak failure order must be a valid non-releasing load order
    requires failure.CanLoad() && failure.CanModify()
{
    return s.CompareExchangeWeak(a, old, new, success, failure)
}

/// Compile-time-checked 64-bit atomic wrapping fetch-add through a `Sync` backend.
export FetchAdd[S: Sync](s: mut S, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64
    // INVARIANT sync-order: FetchAdd requires a valid RMW order (any order except Unordered)
    requires o.CanModify()
{
    return s.FetchAdd(a, x, o)
}

/// Compile-time-checked 64-bit atomic wrapping fetch-sub through a `Sync` backend.
export FetchSub[S: Sync](s: mut S, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64
    // INVARIANT sync-order: FetchSub requires a valid RMW order (any order except Unordered)
    requires o.CanModify()
{
    return s.FetchSub(a, x, o)
}

/// Compile-time-checked 64-bit atomic fetch-and through a `Sync` backend.
export FetchAnd[S: Sync](s: mut S, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64
    // INVARIANT sync-order: FetchAnd requires a valid RMW order (any order except Unordered)
    requires o.CanModify()
{
    return s.FetchAnd(a, x, o)
}

/// Compile-time-checked 64-bit atomic fetch-or through a `Sync` backend.
export FetchOr[S: Sync](s: mut S, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64
    // INVARIANT sync-order: FetchOr requires a valid RMW order (any order except Unordered)
    requires o.CanModify()
{
    return s.FetchOr(a, x, o)
}

/// Compile-time-checked 64-bit atomic fetch-xor through a `Sync` backend.
export FetchXor[S: Sync](s: mut S, a: &atomic.Atomic[u64], x: u64, const o: atomic.Order): u64
    // INVARIANT sync-order: FetchXor requires a valid RMW order (any order except Unordered)
    requires o.CanModify()
{
    return s.FetchXor(a, x, o)
}

/// Compile-time-checked 32-bit atomic load through a `Sync` backend (`E0706` on invalid load orders).
export Load32[S: Sync](s: mut S, a: &atomic.Atomic[u32], const o: atomic.Order): u32
    // INVARIANT sync-order: Load32 requires a valid load order (Relaxed, Acquire, SeqCst, Unordered)
    requires o.CanLoad()
{
    return s.Load32(a, o)
}

/// Compile-time-checked 32-bit atomic store through a `Sync` backend (`E0706` on invalid store orders).
export Store32[S: Sync](s: mut S, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order)
    // INVARIANT sync-order: Store32 requires a valid store order (Relaxed, Release, SeqCst, Unordered)
    requires o.CanStore()
{
    s.Store32(a, x, o)
}

/// Compile-time-checked 32-bit atomic swap through a `Sync` backend (`E0706` on Unordered).
export Swap32[S: Sync](s: mut S, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32
    // INVARIANT sync-order: Swap32 requires a valid RMW order (any order except Unordered)
    requires o.CanModify()
{
    return s.Swap32(a, x, o)
}

/// Compile-time-checked strong 32-bit compare-and-exchange through a `Sync` backend.
export CompareExchange32[S: Sync](
    s: mut S,
    a: &atomic.Atomic[u32],
    old: u32,
    new: u32,
    const success: atomic.Order,
    const failure: atomic.Order,
): (ok: bool, value: u32)
    // INVARIANT sync-order: CompareExchange32 success order must be a valid RMW order
    requires success.CanModify()
    // INVARIANT sync-order: CompareExchange32 failure order must be a valid non-releasing load order
    requires failure.CanLoad() && failure.CanModify()
{
    return s.CompareExchange32(a, old, new, success, failure)
}

/// Compile-time-checked weak 32-bit compare-and-exchange through a `Sync` backend.
export CompareExchangeWeak32[S: Sync](
    s: mut S,
    a: &atomic.Atomic[u32],
    old: u32,
    new: u32,
    const success: atomic.Order,
    const failure: atomic.Order,
): (ok: bool, value: u32)
    // INVARIANT sync-order: CompareExchangeWeak32 success order must be a valid RMW order
    requires success.CanModify()
    // INVARIANT sync-order: CompareExchangeWeak32 failure order must be a valid non-releasing load order
    requires failure.CanLoad() && failure.CanModify()
{
    return s.CompareExchangeWeak32(a, old, new, success, failure)
}

/// Compile-time-checked 32-bit atomic wrapping fetch-add through a `Sync` backend.
export FetchAdd32[S: Sync](s: mut S, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32
    // INVARIANT sync-order: FetchAdd32 requires a valid RMW order (any order except Unordered)
    requires o.CanModify()
{
    return s.FetchAdd32(a, x, o)
}

/// Compile-time-checked 32-bit atomic wrapping fetch-sub through a `Sync` backend.
export FetchSub32[S: Sync](s: mut S, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32
    // INVARIANT sync-order: FetchSub32 requires a valid RMW order (any order except Unordered)
    requires o.CanModify()
{
    return s.FetchSub32(a, x, o)
}

/// Compile-time-checked 32-bit atomic fetch-and through a `Sync` backend.
export FetchAnd32[S: Sync](s: mut S, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32
    // INVARIANT sync-order: FetchAnd32 requires a valid RMW order (any order except Unordered)
    requires o.CanModify()
{
    return s.FetchAnd32(a, x, o)
}

/// Compile-time-checked 32-bit atomic fetch-or through a `Sync` backend.
export FetchOr32[S: Sync](s: mut S, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32
    // INVARIANT sync-order: FetchOr32 requires a valid RMW order (any order except Unordered)
    requires o.CanModify()
{
    return s.FetchOr32(a, x, o)
}

/// Compile-time-checked 32-bit atomic fetch-xor through a `Sync` backend.
export FetchXor32[S: Sync](s: mut S, a: &atomic.Atomic[u32], x: u32, const o: atomic.Order): u32
    // INVARIANT sync-order: FetchXor32 requires a valid RMW order (any order except Unordered)
    requires o.CanModify()
{
    return s.FetchXor32(a, x, o)
}

/// Compile-time-checked memory fence through a `Sync` backend (`E0706` on Relaxed/Unordered).
export Fence[S: Sync](s: mut S, const o: atomic.Order)
    // INVARIANT sync-order: Fence requires Acquire, Release, AcqRel, or SeqCst
    requires o.CanFence()
{
    s.Fence(o)
}
