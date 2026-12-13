// Why: key and descriptor walks can call arbitrary code before using
// their saved values. Values must remain traced and preserve their type.
// What: a scoped, append-only list of JS words.
// How: use stack temporaries first, then pin any overflow in the job queue.

import oct_heap.word

/// Small lists use the VM stack. Larger lists spill to generation-checked
/// pins so the native temporary limit is not a JS limit.
export view struct RootedWords {
    slots: Temps
    pins: List[u64]
    count: u64
}

/// Reserves a traced scratch list with room for count entries.
export ReserveRootedWords(env: mut Env, a: &Arena, count: u64): ?RootedWords from a {
    n := if count <= MaxTemps { count } else { MaxTemps }
    slots := ReserveTop(env, n) else { return none }
    return some(RootedWords(slots: slots, pins: List[u64].New(a), count: 0))
}

/// Appends the next word, retaining it across script calls and moving collections.
export RootedWords.AppendRoot(mut self, env: mut Env, v: word.Value): bool {
    i := self.count
    if i < self.slots.count {
        self.slots.Store(mut *env.vs, i, v)
        self.count += 1
        return true
    }
    pin := PinJobRootGen(env, v) else { return false }
    self.pins.Push(pin) else {
        _ = UnpinJobRootGen(env, pin)
        return false
    }
    self.count += 1
    return true
}

/// Reads a previously appended word, following any relocation.
export RootedWords.RootAt(&self, env: &Env, i: u64): word.Value {
    if i < self.slots.count {
        return self.slots.Load(&*env.vs, i)
    }
    return GetPinnedJobRootGen(env, self.pins.Items()[Cast[int](i - self.slots.count)])
}

/// Releases spill pins and restores the previous stack top.
export RootedWords.ReleaseRoots(mut self, env: mut Env) {
    for p in self.pins.Items() {
        _ = UnpinJobRootGen(env, p)
    }
    Release(env, self.slots)
}
