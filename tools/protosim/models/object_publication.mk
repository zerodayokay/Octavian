// Why: Readers of a shared object must agree on its first identity hash and see the data behind published metadata.
// What: HashRace and PublicationRace, plus constructors that can plant an incorrectly ordered operation.
// How: Step one load, store or CAS at a time. GenMC checks the corresponding memory orders under RC11.

import oct_base.sync
import oct_heap.verify
import std.atomic

const FirstHash: u32 = 0x1001

// Two agents race to initialize the same pinned overflow store as in PinnedObjectIdentityHash.
view struct HashRace {
    word: atomic.Atomic[u32]
    seen: [2]u32
    loaded: [2]bool
    broken: bool
}

NewHashRace(broken: bool): HashRace {
    return HashRace(word: atomic.Atomic[u32].New(0), seen: [0, 0], loaded: [false, false], broken: broken)
}

impl verify.Protocol for HashRace {
    Tasks(&self): u32 {
        return 2
    }

    Reset(mut self) {
        // relaxed, reset runs before the first task
        self.word.Store(0, atomic.Relaxed)
        self.seen = [0, 0]
        self.loaded = [false, false]
    }

    Step(mut self, s: mut verify.SimSync, task: u32): bool {
        i := Cast[int](task)
        if !self.loaded[i] {
            self.loaded[i] = true
            // acquire, pairs with publication by the winning agent
            self.seen[i] = sync.Load32(mut *s, &self.word, atomic.Acquire)
            return self.seen[i] != 0
        }
        candidate := FirstHash +% task
        if self.broken {
            // release, pairs with the initial acquire but can overwrite another winner
            sync.Store32(mut *s, &self.word, candidate, atomic.Release)
            self.seen[i] = candidate
        } else {
            // acq_rel/acquire, pairs with the competing CAS to keep the winner's hash
            cas := sync.CompareExchange32(mut *s, &self.word, 0, candidate, atomic.AcqRel, atomic.Acquire)
            self.seen[i] = if cas.ok { candidate } else { cas.value }
        }
        return true
    }

    Check(&self): u32 {
        // relaxed, both tasks have finished
        final := self.word.Load(atomic.Relaxed)
        return if final != 0 && self.seen[0] == final && self.seen[1] == final { u32(0) } else { u32(1) }
    }
}

const IntSeen: u32 = 1
const DoubleSeen: u32 = 1 << 1
const CrumbStride: u32 = 64

// The owner installs a string index and then generalizes a field under the code lock.
// A second agent may observe either publication. Each flag has its own prerequisite.
view struct PublicationRace {
    crumb: atomic.Atomic[u32]
    published: atomic.Atomic[u32]
    invalidated: atomic.Atomic[u32]
    feedback: atomic.Atomic[u32]
    step: [2]u32
    visited: bool
    bad: bool
    broken: bool
}

NewPublicationRace(broken: bool): PublicationRace {
    return PublicationRace(
        crumb: atomic.Atomic[u32].New(0),
        published: atomic.Atomic[u32].New(0),
        invalidated: atomic.Atomic[u32].New(0),
        feedback: atomic.Atomic[u32].New(IntSeen),
        step: [0, 0],
        visited: false,
        bad: false,
        broken: broken,
    )
}

PublicationRace.Write(mut self, s: mut verify.SimSync, pc: u32): bool {
    if pc == 0 {
        // relaxed, the publication flag orders the index contents
        sync.Store32(mut *s, &self.crumb, CrumbStride, atomic.Relaxed)
    } else if pc == 1 {
        // release, pairs with the acquire read of the published index
        sync.Store32(mut *s, &self.published, 1, atomic.Release)
    } else if (pc == 2) != self.broken {
        // relaxed, the new feedback must publish this invalidation
        sync.Store32(mut *s, &self.invalidated, 1, atomic.Relaxed)
    } else {
        // release, pairs with the reader's acquire load of feedback
        sync.Store32(mut *s, &self.feedback, IntSeen | DoubleSeen, atomic.Release)
    }
    return pc == 3
}

PublicationRace.Read(mut self, s: mut verify.SimSync, pc: u32): bool {
    if pc == 0 {
        // acquire, pairs with the publication of the breadcrumb table
        self.visited = sync.Load32(mut *s, &self.published, atomic.Acquire) != 0
    } else if pc == 1 {
        // relaxed, ordered by the acquired flag
        if self.visited && sync.Load32(mut *s, &self.crumb, atomic.Relaxed) != CrumbStride {
            self.bad = true
        }
    } else if pc == 2 {
        // acquire, pairs with publication after dependent code was invalidated
        bits := sync.Load32(mut *s, &self.feedback, atomic.Acquire)
        if (bits & IntSeen) == 0 {
            self.bad = true
        }
        return (bits & DoubleSeen) == 0
    } else {
        // relaxed, ordered by the acquired feedback
        if sync.Load32(mut *s, &self.invalidated, atomic.Relaxed) == 0 {
            self.bad = true
        }
        return true
    }
    return false
}

impl verify.Protocol for PublicationRace {
    Tasks(&self): u32 {
        return 2
    }

    Reset(mut self) {
        // relaxed, reset runs with no active tasks
        self.crumb.Store(0, atomic.Relaxed)
        // relaxed, reset runs with no active tasks
        self.published.Store(0, atomic.Relaxed)
        // relaxed, reset runs with no active tasks
        self.invalidated.Store(0, atomic.Relaxed)
        // relaxed, reset runs with no active tasks
        self.feedback.Store(IntSeen, atomic.Relaxed)
        self.step = [0, 0]
        self.visited = false
        self.bad = false
    }

    Step(mut self, s: mut verify.SimSync, task: u32): bool {
        i := Cast[int](task)
        pc := self.step[i]
        self.step[i] = pc +% 1
        return if task == 0 { self.Write(mut *s, pc) } else { self.Read(mut *s, pc) }
    }

    Check(&self): u32 {
        return if self.bad { u32(1) } else { u32(0) }
    }
}
