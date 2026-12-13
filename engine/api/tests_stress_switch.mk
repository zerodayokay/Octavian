// Why: A test may start allocating in ordinary mode and enable stress later.
// What: Switch stress options during a live entry and verify that the very
// next allocations and safepoints honor them.
// How: Update both the nursery cursor and the post-collection verifier.

import oct_heap.halo

SetTestStress(w: mut Inside, flags: u32) {
    w.env.s.nursery.SetStress(w.env.s.c, mut *w.env.s.agent_cx, flags)
    w.env.after_collect = AfterCollectCheck(flags)
}

SwitchStressBody(w: mut Inside, p: mut &Probe) {
    p.That(w.env.s.nursery.Attached() && w.env.after_collect.IsNone())
    p.That(Prints(w, "var kept = { x: 42 };", ""))
    before := w.CollectionCount()
    SetTestStress(w, halo.StressGcEveryN | halo.StressVerifyHeap | halo.StressEvacuateAll)
    p.That(w.env.after_collect.IsSome())
    p.That(Prints(w, "for (var i = 0; i < 256; ++i) kept = {x: kept.x}; print(kept.x);", "42\n"))
    p.That(w.CollectionCount() > before && !w.HeapLost())
    SetTestStress(w, 0)
    p.That(w.env.after_collect.IsNone() && Prints(w, "print(kept.x);", "42\n"))
}

test "switch allocation stress on an attached nursery with a live cursor" (sys: &System) {
    Assert(RunInsideWith(sys, OptionsWith(0, 0), SwitchStressBody))
}
