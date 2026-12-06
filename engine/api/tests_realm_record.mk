// Why: every entered agent must keep cx.realm synchronized with env.realm across calls and uncaught throws.
// What: test checking Runtime RealmMatches before, after normal eval, and after an uncaught JS exception.
// How: evaluates script functions and throws inside Cluster.Enter and verifies cx.realm restores cleanly.

import oct_exec.runtime

// True iff the agent's `cx.realm` is nonzero and names `env.realm`'s record.
RealmIsCurrent(w: &Inside): bool {
    return w.env.s.agent_cx.realm != 0 && runtime.RealmMatches(&*w.env.s.agent_cx, &*w.env.realm)
}

RealmRecordBody(w: mut Inside, p: mut &Probe) {
    p.That(RealmIsCurrent(&*w))
    v := w.Eval("t.js", "function f(x) { return x + 1; } f(41);") else {
        p.That(false)
        return
    }
    p.That(RealmIsCurrent(&*w))
    _ = v
    // An uncaught throw out of a nested call unwinds through every pop and leaves the realm as it was.
    _ = w.Eval("t.js", "function g() { throw 7; } g();") else {}
    _ = w.TakeException()
    p.That(RealmIsCurrent(&*w))
}

test "RL1: every agent's cx.realm names its realm's record, before and after script runs and throws (CT12.1, CT12.5)" (sys: &System) {
    Assert(RunInside(sys, RealmRecordBody))
}
