// Why: Verifies `EngineSync` and the generic `Sync` wrapper functions across all valid 32-bit/64-bit atomic memory orders and spinlocks.
// What: Unit tests for `Layer`, 64-bit and 32-bit `Load`/`Store`/`Swap`/`CompareExchange`/`CompareExchangeWeak`/`Fetch*`, `Fence`, `Spin`, and `PokeProtocol[S: Sync]`.
// How: Exercises every valid memory-order combination on `EngineSync` and checks protocol sequencing through `PokeProtocol[S: Sync]`.

import std.atomic

// Protocol helper generic over Sync: exercises interrupt flag + limit poke and Spin.
PokeProtocol[S: Sync](
    s: mut S,
    interrupt: &atomic.Atomic[u32],
    limit: &atomic.Atomic[u64],
    lock: &atomic.Spin[i32],
    bits: u32,
): u32 {
    var g := s.Spin(lock)
    *g.Mut() = 777
    g.Unlock()
    _ = FetchOr32(mut *s, interrupt, bits, atomic.Release)
    Store(mut *s, limit, 0xFFFF_FFFF_FFFF_FFFF, atomic.Relaxed)
    Fence(mut *s, atomic.SeqCst)
    got := Swap32(mut *s, interrupt, 0, atomic.Acquire)
    return got
}

test "sync layer and 64-bit Load Store across all valid orders" {
    Assert(Layer() == 2)

    var eng := EngineSync.New()
    w := atomic.Atomic[u64].New(10)

    Assert(Load(mut eng, &w, atomic.Unordered) == 10)
    Assert(Load(mut eng, &w, atomic.Relaxed) == 10)
    Assert(Load(mut eng, &w, atomic.Acquire) == 10)
    Assert(Load(mut eng, &w, atomic.SeqCst) == 10)

    Store(mut eng, &w, 20, atomic.Unordered)
    Assert(Load(mut eng, &w, atomic.Relaxed) == 20)
    Store(mut eng, &w, 30, atomic.Relaxed)
    Assert(Load(mut eng, &w, atomic.Acquire) == 30)
    Store(mut eng, &w, 40, atomic.Release)
    Assert(Load(mut eng, &w, atomic.Acquire) == 40)
    Store(mut eng, &w, 50, atomic.SeqCst)
    Assert(Load(mut eng, &w, atomic.SeqCst) == 50)
}

test "sync 64-bit Swap CompareExchange CompareExchangeWeak and Fetch ops" {
    var eng := EngineSync.New()
    w := atomic.Atomic[u64].New(1)

    Assert(Swap(mut eng, &w, 2, atomic.Relaxed) == 1)
    Assert(Swap(mut eng, &w, 3, atomic.Acquire) == 2)
    Assert(Swap(mut eng, &w, 4, atomic.Release) == 3)
    Assert(Swap(mut eng, &w, 5, atomic.AcqRel) == 4)
    Assert(Swap(mut eng, &w, 6, atomic.SeqCst) == 5)

    r_fail := CompareExchange(mut eng, &w, 99, 100, atomic.SeqCst, atomic.Relaxed)
    Assert(!r_fail.ok && r_fail.value == 6)

    Assert(CompareExchange(mut eng, &w, 6, 7, atomic.Relaxed, atomic.Relaxed).ok)
    Assert(CompareExchange(mut eng, &w, 7, 8, atomic.Acquire, atomic.Acquire).ok)
    Assert(CompareExchange(mut eng, &w, 8, 9, atomic.Release, atomic.Relaxed).ok)
    Assert(CompareExchange(mut eng, &w, 9, 10, atomic.AcqRel, atomic.Acquire).ok)
    Assert(CompareExchange(mut eng, &w, 10, 11, atomic.SeqCst, atomic.SeqCst).ok)
    Assert(Load(mut eng, &w, atomic.SeqCst) == 11)

    for {
        rw := CompareExchangeWeak(mut eng, &w, 11, 12, atomic.AcqRel, atomic.Acquire)
        if rw.ok {
            break
        }
        Assert(rw.value == 11)
    }
    Assert(FetchAdd(mut eng, &w, 8, atomic.AcqRel) == 12)
    Assert(FetchSub(mut eng, &w, 5, atomic.Release) == 20)
    Assert(FetchAnd(mut eng, &w, 0x0F, atomic.Acquire) == 15)
    Assert(FetchOr(mut eng, &w, 0x30, atomic.Relaxed) == 15)
    Assert(FetchXor(mut eng, &w, 0x05, atomic.SeqCst) == 0x3F)
    Assert(Load(mut eng, &w, atomic.SeqCst) == 0x3A)
}

test "sync 32-bit Load32 Store32 Swap32 CAS32 and Fetch ops across orders" {
    var eng := EngineSync.New()
    w := atomic.Atomic[u32].New(10)

    Assert(Load32(mut eng, &w, atomic.Unordered) == 10)
    Assert(Load32(mut eng, &w, atomic.Relaxed) == 10)
    Assert(Load32(mut eng, &w, atomic.Acquire) == 10)
    Assert(Load32(mut eng, &w, atomic.SeqCst) == 10)

    Store32(mut eng, &w, 1, atomic.Unordered)
    Store32(mut eng, &w, 1, atomic.Release)
    Assert(Swap32(mut eng, &w, 2, atomic.Relaxed) == 1)
    Assert(Swap32(mut eng, &w, 3, atomic.Acquire) == 2)
    Assert(Swap32(mut eng, &w, 4, atomic.Release) == 3)
    Assert(Swap32(mut eng, &w, 5, atomic.AcqRel) == 4)
    Assert(Swap32(mut eng, &w, 6, atomic.SeqCst) == 5)

    r_fail := CompareExchange32(mut eng, &w, 99, 100, atomic.SeqCst, atomic.Relaxed)
    Assert(!r_fail.ok && r_fail.value == 6)
    Assert(CompareExchange32(mut eng, &w, 6, 10, atomic.AcqRel, atomic.Acquire).ok)
    for {
        rw := CompareExchangeWeak32(mut eng, &w, 10, 10, atomic.Release, atomic.SeqCst)
        if rw.ok {
            break
        }
    }

    Assert(FetchAdd32(mut eng, &w, 5, atomic.Relaxed) == 10)
    Assert(FetchAdd32(mut eng, &w, 5, atomic.Acquire) == 15)
    Assert(FetchAdd32(mut eng, &w, 5, atomic.Release) == 20)
    Assert(FetchAdd32(mut eng, &w, 5, atomic.AcqRel) == 25)
    Assert(FetchAdd32(mut eng, &w, 5, atomic.SeqCst) == 30)
    Assert(Load32(mut eng, &w, atomic.Relaxed) == 35)

    Assert(FetchSub32(mut eng, &w, 5, atomic.Relaxed) == 35)
    Assert(FetchSub32(mut eng, &w, 5, atomic.Acquire) == 30)
    Assert(FetchSub32(mut eng, &w, 5, atomic.Release) == 25)
    Assert(FetchSub32(mut eng, &w, 5, atomic.AcqRel) == 20)
    Assert(FetchSub32(mut eng, &w, 5, atomic.SeqCst) == 15)
    Assert(Load32(mut eng, &w, atomic.Relaxed) == 10)

    Store32(mut eng, &w, 0xFF, atomic.SeqCst)
    Assert(FetchAnd32(mut eng, &w, 0x0F, atomic.Relaxed) == 0xFF)
    Assert(FetchAnd32(mut eng, &w, 0x07, atomic.Acquire) == 0x0F)
    Assert(FetchAnd32(mut eng, &w, 0x03, atomic.Release) == 0x07)
    Assert(FetchAnd32(mut eng, &w, 0x01, atomic.AcqRel) == 0x03)
    Assert(FetchAnd32(mut eng, &w, 0x01, atomic.SeqCst) == 0x01)

    Assert(FetchOr32(mut eng, &w, 0x02, atomic.Relaxed) == 0x01)
    Assert(FetchOr32(mut eng, &w, 0x04, atomic.Acquire) == 0x03)
    Assert(FetchOr32(mut eng, &w, 0x08, atomic.Release) == 0x07)
    Assert(FetchOr32(mut eng, &w, 0x10, atomic.AcqRel) == 0x0F)
    Assert(FetchOr32(mut eng, &w, 0x20, atomic.SeqCst) == 0x1F)
    Assert(Load32(mut eng, &w, atomic.Relaxed) == 0x3F)

    Assert(FetchXor32(mut eng, &w, 0x01, atomic.Relaxed) == 0x3F)
    Assert(FetchXor32(mut eng, &w, 0x02, atomic.Acquire) == 0x3E)
    Assert(FetchXor32(mut eng, &w, 0x04, atomic.Release) == 0x3C)
    Assert(FetchXor32(mut eng, &w, 0x08, atomic.AcqRel) == 0x38)
    Assert(FetchXor32(mut eng, &w, 0x10, atomic.SeqCst) == 0x30)
    Assert(Load32(mut eng, &w, atomic.SeqCst) == 0x20)
}

test "sync Fence Spin and generic protocol function" {
    var eng := EngineSync.New()

    Fence(mut eng, atomic.Acquire)
    Fence(mut eng, atomic.Release)
    Fence(mut eng, atomic.AcqRel)
    Fence(mut eng, atomic.SeqCst)

    lock := atomic.Spin[i32].New(100)
    var g := eng.Spin(&lock)
    Assert(*g.Ref() == 100)
    *g.Mut() = 250
    g.Unlock()

    interrupt := atomic.Atomic[u32].New(0)
    limit := atomic.Atomic[u64].New(0x1000)
    got := PokeProtocol(mut eng, &interrupt, &limit, &lock, 0x05)
    Assert(got == 0x05)
    Assert(Load32(mut eng, &interrupt, atomic.Acquire) == 0)
    Assert(Load(mut eng, &limit, atomic.Relaxed) == 0xFFFF_FFFF_FFFF_FFFF)
    Assert(lock.Into() == 777)
}
