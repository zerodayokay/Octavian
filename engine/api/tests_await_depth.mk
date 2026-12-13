// Why: The embedder can lower the JS depth budget before a checkpoint.
// What: A consumed await must settle its promise even when it cannot enter JS.
// How: Leave room only for the job's root frame, then inspect all pending
// promises after restoring the original limit.

AwaitDepthBody(w: mut Inside, p: mut &Probe) {
    src := "var a = (async function() { await 0; return 1; })();var g = (async function*() { await 0; yield 2; })();var b = g.next(), c = g.next();"
    if !Prints(w, src, "") {
        p.That(false)
        return
    }
    prior := w.env.s.agent_cx.js_depth_limit
    w.env.s.agent_cx.js_depth_limit = 1
    w.MicrotaskCheckpoint() else {
        w.env.s.agent_cx.js_depth_limit = prior
        p.That(false)
        return
    }
    w.env.s.agent_cx.js_depth_limit = prior
    p.That(w.env.s.agent_cx.js_depth == 0)
    check := "Promise.allSettled([a, b, c]).then(([f, first, rest]) => print(f.reason instanceof RangeError, first.reason instanceof RangeError, rest.value.done));"
    if !Prints(w, check, "") {
        p.That(false)
        return
    }
    w.MicrotaskCheckpoint() else {
        p.That(false)
        return
    }
    got := str.From(w.Output()) else {
        p.That(false)
        return
    }
    p.That(got == "true true true\n")
}

test "await restore respects the host depth budget and settles every request" (sys: &System) {
    Assert(RunInside(sys, AwaitDepthBody))
}
