// Why: A chain of Promise reactions can keep producing work without ever emptying the queue.
// What: RetireJob and CompactJobs release finished tasks and bound storage by the live backlog.
// How: Keep the active job rooted through callbacks. At the outer boundary, move a short live
// suffix with its context tokens and re-register moved nursery roots at their new indices.

import oct_heap.halo
import oct_heap.word

// The job root is a callable for ordinary jobs. A settled reaction
// keeps the parent there and the handler and derived promise here. An
// await keeps the generator there and the value in the handler field.
// RangeJobs traces all three, including while a handler is executing.
const JobRootStride: u32 = 3
const JobHandlerRoot: u32 = 1
const JobDerivedRoot: u32 = 2
const MaxQueueEntries: int = 0xFFFF_FFFF / 3
enum JobKind: u8 {
    Callable
    Reaction
    Settled
    AwaitValue
}

struct JobMeta {
    token: u64
    kind: JobKind
    handler: word.Value
    derived: word.Value
}

const EmptyJobMeta: JobMeta = JobMeta(token: 0, kind: JobKind.Callable, handler: word.Undefined, derived: word.Undefined)

/// A host timeout names a pinned callback or a pinned list containing the callback
/// and its arguments. The scheduler never holds a raw heap word over a collection.
export struct HostTimer {
    export id: u64
    export deadline_ns: u64
    export pin: u32
    export argc: u32
}

// Allow a short consumed prefix to avoid shifting a small queue on every turn.
// Waiting until the prefix is at least as long as the suffix amortizes the move.
const JobPrefixThreshold: int = 64
// With a backlog below the threshold, the next append can be at
// threshold + backlog - 1 immediately before compaction.
const CompactJobSlots: u32 = 2 * u32(JobPrefixThreshold)

RetireJob(env: mut Env, idx: int) {
    if idx >= 0 && idx < env.jobs.jobs.Len() {
        env.jobs.jobs.ItemsMut()[idx] = word.Undefined
        env.jobs.job_meta.ItemsMut()[idx] = EmptyJobMeta
    }
    CompactJobs(env)
}

CompactJobs(env: mut Env) {
    // A reentrant checkpoint must preserve every outer callback's root slot.
    if env.jobs.executing {
        return
    }
    head := env.jobs.head
    pending := env.jobs.jobs.Len() - head
    if pending == 0 {
        env.jobs.jobs.Clear()
        env.jobs.job_meta.Clear()
        env.jobs.head = 0
        return
    }
    if head < JobPrefixThreshold || head < pending {
        return
    }
    for i in 0..pending {
        v := env.jobs.jobs.Items()[head + i]
        meta := env.jobs.job_meta.Items()[head + i]
        env.jobs.jobs.ItemsMut()[i] = v
        env.jobs.job_meta.ItemsMut()[i] = meta
        // Stale indices beyond RangeLen are ignored by TrustedRemembered.
        RememberJobRoots(env, Trunc[u32](i))
    }
    env.jobs.jobs.Truncate(pending)
    env.jobs.job_meta.Truncate(pending)
    env.jobs.head = 0
}

RememberJobRoots(env: mut Env, index: u32) {
    // During a drain, a rolling queue keeps reusing the same positions.
    // Register their three root numbers once per nursery cycle. Backlogs
    // beyond the compact prefix retain the sparse young-reference path.
    if index < CompactJobSlots && env.jobs.head != 0 {
        env.trusted_rem.AddPrefix(RangeJobs, (index +% 1) *% JobRootStride)
        return
    }
    // A full remembered list already schedules all three words of every
    // job for the next nursery scan. The collector resets this on rebuild.
    if env.trusted_rem.ScansWhole(RangeJobs) { return }
    job := env.jobs.jobs.Items()[Cast[int](index)]
    meta := env.jobs.job_meta.Items()[Cast[int](index)]
    start := index *% JobRootStride
    if halo.NamesNursery(&*env.s.bt, job) { env.trusted_rem.Add(RangeJobs, start) }
    if meta.kind != JobKind.Settled && meta.kind != JobKind.AwaitValue { return }
    if halo.NamesNursery(&*env.s.bt, meta.handler) { env.trusted_rem.Add(RangeJobs, start +% JobHandlerRoot) }
    if halo.NamesNursery(&*env.s.bt, meta.derived) { env.trusted_rem.Add(RangeJobs, start +% JobDerivedRoot) }
}
