// Why: PromiseHost defaults, reaction job queues, and capability settlement must drain
// in strict FIFO order and preserve heap references across nursery collections.
// What: unit tests for PromiseHost.Default, DrainJobs, and resolving functions.
// How: enqueues jobs and reactions, triggers nursery moves during draining, and checks
// once-only settlement, self-resolution rejection, and throwing `then` getters.

import oct_heap.word
import oct_object.closure
import oct_object.realm
import oct_object.string
import oct_platform.vm

EnqueueBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    host := PromiseHost.Default()
    for i in 0..3 {
        host.Enqueue(env, word.BoxInt32(Cast[i32](i) +% 10)) else {
            ck.That(false)
            return
        }
    }
    ck.That(env.jobs.Len() == 3)
    items := env.jobs.jobs.Items()
    ck.That(items[0] == word.BoxInt32(10) && items[1] == word.BoxInt32(11) && items[2] == word.BoxInt32(12))
}

test "L3-38 PromiseHost default enqueues on the agent's queue in FIFO order (06 6.1, 9.5.5)" (sys: &System) {
    Assert(WithEnv(sys, EnqueueBody).Must())
}

const QueueTestBacklog: int = 7
const QueueTestTurns: int = 1024
const QueueTestMaxSlots: int = 128

// A producer maintaining a fixed backlog must pay for the live jobs only.
// Each turn also gives the next job a distinct AsyncContext snapshot.
RollingQueueBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    for i in 0..QueueTestTurns {
        EnqueueJob(env, word.BoxInt32(Cast[i32](i))) else {
            ck.That(false)
            return
        }
        env.jobs.SetLastJobAsyncContext(Cast[u64](i + 1))
        if i >= QueueTestBacklog {
            ck.That(env.jobs.job_meta.Items()[env.jobs.head].token == Cast[u64](i - QueueTestBacklog + 1))
            job := PopNextJob(env) else {
                ck.That(false)
                return
            }
            ck.That(job == word.BoxInt32(Cast[i32](i - QueueTestBacklog)))
            FinishJobTurn(env)
        }
    }
    ck.That(env.jobs.Len() == QueueTestBacklog && env.jobs.jobs.Len() <= QueueTestMaxSlots)
    ck.That(env.jobs.job_meta.Len() == env.jobs.jobs.Len())
    for i in (QueueTestTurns - QueueTestBacklog)..QueueTestTurns {
        job := PopNextJob(env) else {
            ck.That(false)
            return
        }
        ck.That(job == word.BoxInt32(Cast[i32](i)))
        FinishJobTurn(env)
    }
    ck.That(env.jobs.Len() == 0 && env.jobs.jobs.Len() == 0)
}

test "a rolling microtask queue releases completed jobs and preserves FIFO context tokens" (sys: &System) {
    Assert(WithEnv(sys, RollingQueueBody).Must())
}

// Only the last position contains a young reference. After compaction, the
// original remembered position lies past RangeLen and cannot keep it alive.
CheckMovedJob(env: mut Env, ck: mut string.Checks): vm.Error!void {
    env.call = Call
    handler := try ReviewFunction(env, TestPromiseLog, &[word.BoxInt32(1)])
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    for _ in 0..JobPrefixThreshold {
        try EnqueueJob(env, word.Undefined)
    }
    young := try YoungClone(env, handler)
    try EnqueueJob(env, word.EncodeObjectUnchecked(young))
    for _ in 0..JobPrefixThreshold {
        _ = PopNextJob(env) else { fail vm.RangeError }
        FinishJobTurn(env)
    }
    ck.That(env.jobs.head == 0 && env.jobs.Len() == 1)
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    ck.That(!env.s.bt.HasStartBit(young))
    ck.That(word.RefIndex(env.jobs.jobs.Items()[0]) != young)
    DrainJobs(env) else { fail vm.RangeError }
    ck.That(env.out.Len() == 1 && env.out.Items()[0] == 1)
}

MovedJobBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    CheckMovedJob(env, ck) else { ck.That(false) }
}

test "a queued nursery function survives a prefix move and collection at its new slot" (sys: &System) {
    Assert(WithEnv(sys, MovedJobBody).Must())
}

// Reusing the same short queue thousands of times should register its
// root positions once, then rewrite the current job on collection.
CheckRollingJobRoots(env: mut Env, ck: mut string.Checks): vm.Error!void {
    env.call = Call
    handler := try ReviewFunction(env, TestPromiseLog, &[word.BoxInt32(1)])
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    young := try YoungClone(env, handler)
    before := env.trusted_rem.Len()
    try EnqueueJob(env, word.EncodeObjectUnchecked(young))
    for _ in 0..QueueTestTurns {
        next := PopNextJob(env) else { fail vm.RangeError }
        try EnqueueJob(env, next)
        FinishJobTurn(env)
    }
    bound := (JobPrefixThreshold + 1) * int(JobRootStride)
    ck.That(env.trusted_rem.Len() <= before + bound && !env.trusted_rem.ScansWhole(RangeJobs))
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    ck.That(env.jobs.Len() == 1 && word.RefIndex(env.jobs.jobs.Items()[env.jobs.head]) != young)
    DrainJobs(env) else { fail vm.RangeError }
    ck.That(env.out.Len() == 1 && env.out.Items()[0] == 1)
}

RollingJobRootsBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    CheckRollingJobRoots(env, ck) else { ck.That(false) }
}

test "a rolling young job reuses a bounded set of remembered root positions" (sys: &System) {
    Assert(WithEnv(sys, RollingJobRootsBody).Must())
}

// These native callbacks return directly, with no Ray entry poll.
RequestCollectionAfterCall(env: mut Env, f: word.Value, this: word.Value, args: []word.Value): word.Value {
    res := Call(env, f, this, args)
    if word.IsSentinel(res) { return res }
    env.s.agent_cx.collect_due = 1
    return word.Undefined
}

CheckTurnCollections(env: mut Env, ck: mut string.Checks): vm.Error!void {
    env.call = RequestCollectionAfterCall
    first := try ReviewFunction(env, TestPromiseLog, &[word.BoxInt32(1)])
    next := try ReviewFunction(env, TestPromiseLog, &[word.BoxInt32(2)])
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    try EnqueueJob(env, word.EncodeObjectUnchecked(first))
    young := try YoungClone(env, next)
    try EnqueueJob(env, word.EncodeObjectUnchecked(young))
    before := env.s.nursery.CollectionCount()
    DrainJobs(env) else { fail vm.RangeError }
    ck.That(env.s.nursery.CollectionCount() == before +% 2)
    ck.That(env.out.Len() == 2 && env.out.Items()[0] == 1 && env.out.Items()[1] == 2)
}

TurnCollectionBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    CheckTurnCollections(env, ck) else { ck.That(false) }
}

test "microtask boundaries service nursery requests from short native callbacks" (sys: &System) {
    Assert(WithEnv(sys, TurnCollectionBody).Must())
}

StopAfterCall(env: mut Env, f: word.Value, this: word.Value, args: []word.Value): word.Value {
    res := Call(env, f, this, args)
    if word.IsSentinel(res) { return res }
    RaiseTermForTest(&*env)
    return word.Undefined
}

TurnInterruptBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    env.call = StopAfterCall
    fn_idx := ReviewFunction(env, TestPromiseLog, &[word.BoxInt32(1)]) else {
        ck.That(false)
        return
    }
    for _ in 0..2 {
        EnqueueJob(env, word.EncodeObjectUnchecked(fn_idx)) else {
            ck.That(false)
            return
        }
    }
    DrainJobs(env) else err {
        match err {
            ScriptTerminated { ck.That(env.out.Len() == 1 && env.jobs.Len() == 1) }
            _ { ck.That(false) }
        }
        return
    }
    ck.That(false)
}

test "a pending termination stops before the next native microtask" (sys: &System) {
    Assert(WithEnv(sys, TurnInterruptBody).Must())
}

/// HostPromiseRejectionTracker's default tracks nothing: neither operation leaves a pending value, writes output or
/// runs anything (06 6.1; the shell's recording tracker is octavian's, AP1a).
TrackBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    host := PromiseHost.Default()
    before := env.out.Len()
    host.Track(env, word.BoxInt32(7), RejectionOp.Reject)
    host.Track(env, word.BoxInt32(7), RejectionOp.Handle)
    ck.That(env.s.agent_cx.pending == word.Undefined && env.out.Len() == before)
}

test "L3-38 PromiseHost default rejection tracker tracks nothing (06 6.1, 27.5.1.9)" (sys: &System) {
    Assert(WithEnv(sys, TrackBody).Must())
}

const TestPromiseInternal: u32 = 15
const TestPromiseLog: u32 = 16

RecordPromiseValue(env: mut Env, fp: u64): word.Value {
    v := Arg(&*env, fp, 0)
    n := if word.IsInt32(v) { Trunc[u8](word.UnboxInt32(v)) } else { 0 }
    offset := Trunc[u8](word.UnboxInt32(PromiseSlot(env, fp, 0)))
    env.out.Push(n +% offset) else {
        return InternalIn(env)
    }
    if n == 8 {
        // Queue work created by an executing job belongs behind the jobs already waiting.
        done := EnqueuePromiseJob(env, CalleeArg(&*env, fp))
        if word.IsSentinel(done) {
            return done
        }
    }
    return Arg(&*env, fp, 0)
}

// The fixture supplies native indices explicitly until the realm's promise intrinsics are registered.
ReviewFunction(env: mut Env, native: u32, captures: []word.Value): vm.Error!u32 {
    sid := try PromiseFnRoot(env, Cast[u32](captures.Len()), 0)
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    return try closure.NewFunction(mut h, sid, &rec, env.natives.Index(native), word.Undefined, captures)
}

ReviewReaction(env: mut Env, handler: u32, cap: word.Value): vm.Error!u32 {
    f := word.EncodeObjectUnchecked(handler)
    return try ReviewFunction(env, TestPromiseInternal, &[word.BoxInt32(KindReaction), word.Undefined, cap, word.Undefined, word.Undefined, f, f])
}

CheckedPromiseJobs(env: mut Env, ck: mut string.Checks): vm.Error!void {
    env.call = Call
    handler := try ReviewFunction(env, TestPromiseLog, &[word.BoxInt32(0)])
    other_handler := try ReviewFunction(env, TestPromiseLog, &[word.BoxInt32(1)])
    first := try NewPromiseWithPrototype(env, realm.ProtoNull, 0)
    second := try NewPromiseWithPrototype(env, realm.ProtoNull, 0)
    derived := try NewPromiseWithPrototype(env, realm.ProtoNull, 0)
    r0 := try ReviewReaction(env, handler, word.EncodeObjectUnchecked(derived))
    r1 := try ReviewReaction(env, other_handler, word.Undefined)
    r2 := try ReviewReaction(env, handler, word.Undefined)
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    young := try YoungClone(env, r0)
    ck.That(AppendReaction(env, first, word.EncodeObjectUnchecked(young)))
    ck.That(AppendReaction(env, first, word.EncodeObjectUnchecked(r1)))
    ck.That(AppendReaction(env, second, word.EncodeObjectUnchecked(r2)))
    ck.That(FulfillPromise(env, first, word.BoxInt32(8)) == word.Undefined)
    ck.That(RejectPromise(env, second, word.BoxInt32(4)) == word.Undefined)
    ck.That(PromiseStateOf(env, derived) == PromisePending && env.jobs.Len() == 3 && env.out.Len() == 0)
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    ck.That(!env.s.bt.HasStartBit(young) && env.jobs.Len() == 3 && word.RefIndex(env.jobs.jobs.Items()[0]) != young)
    DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(PromiseStateOf(env, derived) == PromiseFulfilled && PromiseResultOf(env, derived) == word.BoxInt32(8))
    expected: [5]u8 = [8, 9, 4, 0, 1]
    ck.That(env.jobs.Len() == 0 && env.out.Len() == expected.Len())
    for i in 0..env.out.Len() {
        ck.That(i < expected.Len() && env.out.Items()[i] == expected[i])
    }
}

PromiseJobsBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    CheckedPromiseJobs(env, ck) else {
        ck.That(false)
    }
}

test "L3-38 reactions survive nursery moves and drain in FIFO order with newly enqueued work" (sys: &System) {
    Assert(WithEnv(sys, PromiseJobsBody).Must())
}

ResolutionCell(env: mut Env, p: u32): vm.Error!u32 {
    return try closure.NewCell(mut HeapOf(mut *env.s), word.EncodeObjectUnchecked(p))
}

ReviewResolver(env: mut Env, kind: i32, cell: u32): vm.Error!u32 {
    return try ReviewFunction(env, TestPromiseInternal, &[word.BoxInt32(kind), closure.CellCapture(cell)])
}

CheckedResolveEdges(env: mut Env, ck: mut string.Checks): string.HeapError!void {
    env.call = Call
    first := try NewPromiseWithPrototype(env, realm.ProtoNull, 0)
    guard := try ResolutionCell(env, first)
    resolve := try ReviewResolver(env, KindResolve, guard)
    reject := try ReviewResolver(env, KindReject, guard)
    ck.That(Call(env, word.EncodeObjectUnchecked(resolve), word.Undefined, &[word.BoxInt32(7)]) == word.Undefined)
    ck.That(Call(env, word.EncodeObjectUnchecked(reject), word.Undefined, &[word.BoxInt32(8)]) == word.Undefined)
    ck.That(PromiseStateOf(env, first) == PromiseFulfilled && PromiseResultOf(env, first) == word.BoxInt32(7))

    cycle := try NewPromiseWithPrototype(env, realm.ProtoNull, 0)
    ck.That(ResolvePromise(env, cycle, word.EncodeObjectUnchecked(cycle)) == word.Undefined)
    ck.That(PromiseStateOf(env, cycle) == PromiseRejected && word.IsObject(PromiseResultOf(env, cycle)))

    target := try NewPromiseWithPrototype(env, realm.ProtoNull, 0)
    thenable := try NewObj(env)
    then_key := try Key(env, "then")
    getter := AccessorDescriptor(Builtin(env, 3, false), word.Undefined, 0)
    ck.That(DefineOwnProperty(env, thenable, then_key, &getter) == word.True)
    ck.That(ResolvePromise(env, target, word.EncodeObjectUnchecked(thenable)) == word.Undefined)
    ck.That(PromiseStateOf(env, target) == PromiseRejected && word.IsObject(PromiseResultOf(env, target)))
    ck.That(env.jobs.Len() == 0 && env.s.agent_cx.pending == word.Undefined)
}

ResolveEdgesBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    CheckedResolveEdges(env, ck) else {
        ck.That(false)
    }
}

test "L3-38 resolving functions settle once, reject self resolution and capture a throwing then getter" (sys: &System) {
    Assert(WithEnv(sys, ResolveEdgesBody).Must())
}

// Move all three job roots across compaction before the debugger asks
// for a callable. No live slot has its original index after the move.
CheckedCompactReaction(env: mut Env, ck: mut string.Checks): vm.Error!void {
    env.call = Call
    native := try ReviewFunction(env, TestPromiseInternal, &[word.BoxInt32(KindReactionJob)])
    ck.That(env.realm.SetIntrinsic(realm.IntrinsicId.PromiseInternal, word.EncodeObjectUnchecked(native)))
    handler := try ReviewFunction(env, TestPromiseLog, &[word.BoxInt32(1)])
    source := try NewPromiseWithPrototype(env, realm.ProtoNull, 0)
    child := try NewPromiseWithPrototype(env, realm.ProtoNull, 0)
    ck.That(FulfillPromise(env, source, word.BoxInt32(42)) == word.Undefined)
    for _ in 0..JobPrefixThreshold { try EnqueueJob(env, word.Undefined) }
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    h := try YoungClone(env, handler)
    s := try YoungClone(env, source)
    c := try YoungClone(env, child)
    entry := JobMeta(token: 0, kind: JobKind.Settled, handler: word.EncodeObjectUnchecked(h), derived: word.EncodeObjectUnchecked(c))
    try PushJob(env, word.EncodeObjectUnchecked(s), entry)
    for _ in 0..JobPrefixThreshold {
        _ = PopNextJob(env) else { fail vm.RangeError }
        FinishJobTurn(env)
    }
    ck.That(env.jobs.head == 0 && env.jobs.Len() == 1)
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    moved := env.jobs.job_meta.Items()[0]
    ck.That(word.RefIndex(moved.handler) != h && word.RefIndex(moved.derived) != c)
    ck.That(word.RefIndex(env.jobs.jobs.Items()[0]) != s)
    job := PopNextJob(env) else { fail vm.RangeError }
    ck.That(IsReactionJob(env, job))
    ck.That(env.jobs.job_meta.Items()[0].derived == word.Undefined)
    ck.That(CallFunction(env, job, word.Undefined, &[]) == word.Undefined)
    ck.That(env.out.Len() == 1 && env.out.Items()[0] == 43)
    FinishJobTurn(env)
}

CompactReactionBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    CheckedCompactReaction(env, ck) else { ck.That(false) }
}

test "promise queue traces a moved callback and child through debug handoff" (sys: &System) {
    Assert(WithEnv(sys, CompactReactionBody).Must())
}

// A compact await can be queued before the debugger starts. Move both
// words in a minor collection and force PopNextJob's callable handoff.
CheckAwaitHandoff(env: mut Env, ck: mut string.Checks): vm.Error!void {
    env.call = Call
    native := try ReviewFunction(env, TestPromiseInternal, &[word.BoxInt32(KindReactionJob)])
    ck.That(env.realm.SetIntrinsic(realm.IntrinsicId.PromiseInternal, word.EncodeObjectUnchecked(native)))
    generator := AllocGeneratorObj(env, GenKindAsyncFn, word.Undefined, 0)
    if !word.IsObject(generator) { fail vm.RangeError }
    target := word.RefIndex(generator)
    payload := try NewPromiseWithPrototype(env, realm.ProtoNull, 0)
    for _ in 0..JobPrefixThreshold { try EnqueueJob(env, word.Undefined) }
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    g := try YoungClone(env, target)
    v := try YoungClone(env, payload)
    ck.That(QueueAwait(env, word.EncodeObjectUnchecked(g), word.EncodeObjectUnchecked(v)) == word.Undefined)
    for _ in 0..JobPrefixThreshold {
        _ = PopNextJob(env) else { fail vm.RangeError }
        FinishJobTurn(env)
    }
    ck.That(env.jobs.head == 0 && env.jobs.Len() == 1)
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    owner := word.RefIndex(env.jobs.jobs.Items()[0])
    arg := word.RefIndex(env.jobs.job_meta.Items()[0].handler)
    ck.That(owner != g && arg != v)
    job := PopNextJob(env) else { fail vm.RangeError }
    ck.That(env.jobs.job_meta.Items()[0].kind == JobKind.Reaction)
    record := env.s.bt.ReadCell(env.s.c, word.RefIndex(job), ReactionBytes()) else { fail vm.RangeError }
    ck.That(ReactionField(&record, 0) == word.BoxInt32(KindAwaitValue))
    ck.That(ReactionField(&record, AwaitGenerator) == word.EncodeObjectUnchecked(owner))
    ck.That(ReactionField(&record, ReactionLink) == word.EncodeObjectUnchecked(arg))
    FinishJobTurn(env)
}

AwaitHandoffBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    CheckAwaitHandoff(env, ck) else { ck.That(false) }
}

test "compact await jobs keep both moved roots through debug handoff" (sys: &System) {
    Assert(WithEnv(sys, AwaitHandoffBody).Must())
}
