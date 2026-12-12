// Why: A chain of Promise reactions can keep producing work without ever emptying the queue.
// What: RetireJob and CompactJobs release finished tasks and bound storage by the live backlog.
// How: Keep the active job rooted through callbacks. At the outer boundary, move a short live
// suffix with its context tokens and re-register moved nursery roots at their new indices.

import oct_heap.halo
import oct_heap.word

// Non-GC metadata moves in lockstep with the traced job queue.
struct JobMeta {
    token: u64
    reaction: bool
}

const EmptyJobMeta: JobMeta = JobMeta(token: 0, reaction: false)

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
        if halo.NamesNursery(&*env.s.bt, v) {
            // Stale positions beyond the shortened RangeLen are ignored by
            // TrustedRemembered.Scan. A new position needs its own entry.
            env.trusted_rem.Add(RangeJobs, if i > Cast[int](halo.RootIndexMask) { halo.RootIndexMask +% 1 } else { Trunc[u32](i) })
        }
    }
    env.jobs.jobs.Truncate(pending)
    env.jobs.job_meta.Truncate(pending)
    env.jobs.head = 0
}
