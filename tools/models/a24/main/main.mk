// Why: Codegen probe verifying zero-cost abstraction of `oct_base.sync` compared with direct `std.atomic.Atomic[T]`.
// What: `Words`, `PokeViaSync`, `PokeDirect`, `TakeViaSync`, `TakeDirect`, and `Main`.
// How: Instantiates interrupt poke/take steps both over generic `sync.Sync` and directly on `Atomic[T]`, dispatched through a table so release instruction counts match.

import oct_base.sync
import std.atomic

const PokedLimit: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// The two atomic interrupt/limit words shared between coordinator and execution context.
export struct Words {
    export interrupt: atomic.Atomic[u32]
    export native_limit: atomic.Atomic[u64]
    export stack_limit: u64
}

Poke[S: sync.Sync](s: mut S, w: &Words, bits: u32): u32 {
    prev := sync.FetchOr32(mut *s, &w.interrupt, bits, atomic.SeqCst)
    sync.Store(mut *s, &w.native_limit, PokedLimit, atomic.SeqCst)
    return bits & ~prev
}

Take[S: sync.Sync](s: mut S, w: &Words): u32 {
    sync.Store(mut *s, &w.native_limit, w.stack_limit, atomic.SeqCst)
    return sync.Swap32(mut *s, &w.interrupt, 0, atomic.SeqCst)
}

/// The poke over the interface, instantiated with the engine instance.
export PokeViaSync(w: &Words, bits: u32): u32 {
    var s := sync.EngineSync.New()
    return Poke(mut s, w, bits)
}

/// The poke over `Atomic[T]`.
export PokeDirect(w: &Words, bits: u32): u32 {
    prev := w.interrupt.FetchOr(bits, atomic.SeqCst)
    w.native_limit.Store(PokedLimit, atomic.SeqCst)
    return bits & ~prev
}

/// The take over the interface, instantiated with the engine instance.
export TakeViaSync(w: &Words, bits: u32): u32 {
    _ = bits
    var s := sync.EngineSync.New()
    return Take(mut s, w)
}

/// The take over `Atomic[T]`.
export TakeDirect(w: &Words, bits: u32): u32 {
    _ = bits
    w.native_limit.Store(w.stack_limit, atomic.SeqCst)
    return w.interrupt.Swap(0, atomic.SeqCst)
}

// Called through a table so each step keeps its own out-of-line body, which the counter finds by name.
const Steps: [4]fn(&Words, u32): u32 = [PokeViaSync, PokeDirect, TakeViaSync, TakeDirect]

export Main(sys: &System) {
    w := Words(interrupt: atomic.Atomic[u32].New(0), native_limit: atomic.Atomic[u64].New(0), stack_limit: 4096)
    var acc: u32 = 0
    for i in 0..sys.args.Len() {
        acc = acc ^ Steps[i & 3](&w, Trunc[u32](Cast[u64](i)))
    }
    sys.Print("{a}\n", (a: acc)) else {}
}
