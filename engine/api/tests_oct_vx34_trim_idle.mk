// `Inside.TrimIdle()` gives an idle agent's free committed memory back to the OS: a full collection, then
// every committed free run of the large-object cache and every free old-space block decommitted now, not after OS12's
// two idle cycles. A script promotes 200,000 small objects to old space and allocates 64 large arrays, then drops
// both; after a full collection the agent holds free committed bytes (`Inside.IdleCommittedBytes`, the engine's own
// count: free old blocks still committed plus the large cache's committed free runs). `TrimIdle` must collect, report
// what it decommitted from both, leave none held, and leave a heap that verifies and that the same script then fills
// and checks again (each decommitted block is committed again on its next use); trimming the live heap again leaves
// nothing held and the data intact. When the trim cannot collect, it must clear the retry request it armed itself and
// keep one armed before the call (allocation pressure), which the next collection takes: both where the safepoint
// returns before taking the request (an integrity-flagged agent) and where it takes it without collecting (a
// no-collect window).

import oct_heap.cx
import oct_heap.word

// `CollectGcKind`'s full collection.
const I34FullGc: u32 = 2

const I34Fill: str = """
(function () {
    globalThis.__keep = [];
    for (let i = 0; i < 200000; i++) globalThis.__keep.push({ i, s: "v" + i });
    globalThis.__big = [];
    for (let k = 0; k < 64; k++) globalThis.__big.push(new Array(8192).fill(k));
    return 1;
})()
"""

// Collections while the data is live, so the small objects are promoted.
const I34Churn: str = """
(function () {
    let n = 0;
    for (let r = 0; r < 20; r++) { const junk = []; for (let i = 0; i < 20000; i++) junk.push({ r, i }); n += junk.length; }
    return n;
})()
"""

const I34Drop: str = "globalThis.__keep = null; globalThis.__big = null; 1"

// 1 when the refilled data holds what the script wrote.
const I34Check: str = """
(function () {
    const a = globalThis.__keep, b = globalThis.__big;
    if (a.length !== 200000 || b.length !== 64) return -1;
    for (let i = 0; i < a.length; i += 997) { if (a[i].i !== i || a[i].s !== "v" + i) return -2; }
    for (let k = 0; k < 64; k++) { if (b[k].length !== 8192 || b[k][8191] !== k) return -3; }
    return 1;
})()
"""

I34Int(w: mut Inside, name: str, src: str): i32 {
    v := w.Eval(name, src) else { return 0 }
    return if word.IsInt32(v) { word.UnboxInt32(v) } else { 0 }
}

I34Body(w: mut Inside, p: mut &Probe) {
    p.That(I34Int(w, "i34f.js", I34Fill) == 1)
    p.That(I34Int(w, "i34c.js", I34Churn) > 0)
    w.CollectGcKind(I34FullGc)
    p.That(I34Int(w, "i34d.js", I34Drop) == 1)
    w.CollectGcKind(I34FullGc)
    held := w.IdleCommittedBytes() else {
        p.That(false)
        return
    }
    // The dropped data left free committed memory behind (OS12 keeps a block two cycles, the large cache 10 MiB).
    p.That(held > 0)

    s := w.TrimIdle() else {
        p.That(false)
        return
    }
    p.That(s.collected)
    p.That(s.held_before == held)
    p.That(s.decommitted_blocks > 0)
    p.That(s.large_pages_released > 0)
    p.That(s.held_after == 0)
    after := w.IdleCommittedBytes() else { 1 }
    p.That(after == 0)
    hv := w.VerifyHeap() else { 1 }
    p.That(hv == 0)

    // The heap still works: the same data again, checked, then verified.
    p.That(I34Int(w, "i34f.js", I34Fill) == 1)
    p.That(I34Int(w, "i34c.js", I34Churn) > 0)
    p.That(I34Int(w, "i34k.js", I34Check) == 1)
    hv2 := w.VerifyHeap() else { 1 }
    p.That(hv2 == 0)

    // Trimming the live heap leaves nothing held and the data intact.
    s2 := w.TrimIdle() else {
        p.That(false)
        return
    }
    p.That(s2.collected && s2.held_after == 0)
    p.That(I34Int(w, "i34k.js", I34Check) == 1)
    hv3 := w.VerifyHeap() else { 1 }
    p.That(hv3 == 0)
}

test "Inside.TrimIdle decommits the free old blocks and the large cache now and leaves a working heap" (sys: &System) {
    Assert(RunInside(sys, I34Body))
}

I34RetryBody(w: mut Inside, p: mut &Probe) {
    // The flag makes `Safepoint` return before it takes the request (OS11 Refusal).
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags | cx.FlagIntegrity
    // The trim's own request does not outlive it.
    s := w.TrimIdle() else {
        p.That(false)
        return
    }
    p.That(!s.collected && !w.env.s.chunks.GcRetryRequested())
    // A request armed before the trim does.
    w.env.s.chunks.RequestGcRetry()
    s2 := w.TrimIdle() else {
        p.That(false)
        return
    }
    p.That(!s2.collected && w.env.s.chunks.GcRetryRequested())
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags & ~cx.FlagIntegrity
    // The same under `FlagNoCollect`, where `Safepoint` takes the request and cannot collect.
    _ = w.env.s.chunks.TakeGcRetryRequest()
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags | cx.FlagNoCollect
    n := w.TrimIdle() else {
        p.That(false)
        return
    }
    p.That(!n.collected && !w.env.s.chunks.GcRetryRequested())
    w.env.s.chunks.RequestGcRetry()
    n2 := w.TrimIdle() else {
        p.That(false)
        return
    }
    p.That(!n2.collected && w.env.s.chunks.GcRetryRequested())
    w.env.s.agent_cx.flags = w.env.s.agent_cx.flags & ~cx.FlagNoCollect
    // Once the safepoint may collect again, the next trim's collection takes it.
    s3 := w.TrimIdle() else {
        p.That(false)
        return
    }
    p.That(s3.collected && !w.env.s.chunks.GcRetryRequested())
}

test "Inside.TrimIdle whose safepoint cannot collect clears only the retry request it armed" (sys: &System) {
    Assert(RunInside(sys, I34RetryBody))
}
