// Why: CPU feature probing must occur once per Engine on its root task and propagate to every cluster.
// What: test verifying FeatureReads == 1 across sequential engines and matching cluster feature sets.
// How: creates two engines in turn, spawns two clusters inside the first, and checks e.Features() and e.FeatureReads().

import oct_platform.cpu
import std.atomic

// What the body checks, and the arena its clusters live in.
view struct FeatureCase {
    probe: &Probe
    a: &Arena
    // The set the engine read, as its tag, for the test to compare with the machine's.
    set: atomic.Atomic[u32]
}

// octavian.Run's body: one read before the body runs, two clusters that record the engine's set, and no read after them.
FeaturesBody(e: mut Engine, sc: &Scope, c: &FeatureCase into sc) {
    _ = sc
    c.probe.That(e.FeatureReads() == 1)
    // relaxed; read after octavian.Run returns, which joins every task
    c.set.Store(u32(u8(e.Features())), atomic.Relaxed)
    for _ in 0..2 {
        cl := e.NewCluster(c.a, ClusterOptions.Default()) else {
            c.probe.That(false)
            return
        }
        c.probe.That(cl.Features() == e.Features())
        cl.Close(e)
    }
    c.probe.That(e.FeatureReads() == 1)
}

test "octavian: two engines in turn read the CPU's features once each, and each cluster records the set (L-258)" (sys: &System) {
    for _ in 0..2 {
        probe := Probe(
            seen: atomic.Atomic[u32].New(0),
            failed: atomic.Atomic[u32].New(0),
            census_blocks: atomic.Atomic[u64].New(0),
        )
        c := FeatureCase(probe: &probe, a: sys.arena, set: atomic.Atomic[u32].New(0xFF))
        Run[&FeatureCase](sys.arena, sys.io, Options.Default(), &c, FeaturesBody) else {
            Assert(false)
            return
        }
        Assert(probe.AllHeld())
        // The engine's set is the machine's.
        // relaxed; octavian.Run has joined the body
        Assert(c.set.Load(atomic.Relaxed) == u32(u8(cpu.Read())))
    }
}
