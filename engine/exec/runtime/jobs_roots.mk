import oct_heap.halo
import oct_heap.trusted
import oct_heap.word

// The agent's strong pinned job roots (`L6-08`, generation-tagged handles `[B-9]`) and its `isolated(f)` identity cache
// (`04 4`, `A11`), both held on `Env.jobs` (jobs.mk) so the collector's root source reaches them.

// Advances a slot generation counter, skipping 0 so every valid generation tag is non-zero (`[B-9]`).
BumpPinGen(g: u32): u32 {
    next := g +% 1
    return if next == 0 { u32(1) } else { next }
}

/// Pins a JS value in `JobQueue.pinned_roots` (strong GC root) and returns its slot index (`L6-08`).
export PinJobRoot(env: mut Env, val: word.Value): ?u32 {
    var pins := PinWriter(jobs: mut *env.jobs, bt: &*env.s.bt, rem: mut *env.trusted_rem)
    return pins.AddSlot(val)
}

/// A non-collecting writer for the agent's strong roots. Native metadata
/// may grow, but no JS allocation, VM frame or script entry is possible.
export view struct PinWriter {
    export jobs: mut JobQueue
    export bt: &trusted.BlockTable
    export rem: mut halo.TrustedRemembered
}

PinWriter.AddSlot(mut self, v: word.Value): ?u32 {
    young := halo.NamesNursery(&*self.bt, v)
    for {
        free_idx := self.jobs.pinned_free.Pop() else { break }
        at := Cast[int](free_idx)
        if at >= 0 && at < self.jobs.pinned_roots.Len() && at < self.jobs.pinned_active.Len() && at < self.jobs.pinned_gens.Len() && !self.jobs.pinned_active.Items()[at] {
            self.jobs.pinned_roots.ItemsMut()[at] = v
            self.jobs.pinned_active.ItemsMut()[at] = true
            if self.jobs.pinned_gens.Items()[at] == 0 {
                self.jobs.pinned_gens.ItemsMut()[at] = 1
            }
            if young {
                rem_i := if free_idx > halo.RootIndexMask { halo.RootIndexMask +% 1 } else { free_idx }
                self.rem.Add(RangeAgentPinned, rem_i)
            }
            return some(free_idx)
        }
    }
    idx := Trunc[u32](self.jobs.pinned_roots.Len())
    self.jobs.pinned_roots.Push(v) else {
        return none
    }
    self.jobs.pinned_active.Push(true) else {
        _ = self.jobs.pinned_roots.Pop()
        return none
    }
    self.jobs.pinned_gens.Push(1) else {
        _ = self.jobs.pinned_active.Pop()
        _ = self.jobs.pinned_roots.Pop()
        return none
    }
    if young {
        rem_i := if idx > halo.RootIndexMask { halo.RootIndexMask +% 1 } else { idx }
        self.rem.Add(RangeAgentPinned, rem_i)
    }
    return some(idx)
}

/// Reads a strongly-pinned value from `JobQueue.pinned_roots` (`L6-08`).
export GetPinnedJobRoot(env: &Env, idx: u32): word.Value {
    items := env.jobs.pinned_roots.Items()
    at := Cast[int](idx)
    return if at < items.Len() { items[at] } else { word.Undefined }
}

/// Rewrites (or clears to `undefined`) a strongly-pinned value in `JobQueue.pinned_roots` (`L6-08`).
export SetPinnedJobRoot(env: mut Env, idx: u32, val: word.Value) {
    t := ReserveTopWith(env, &[val]) else { return }
    defer Release(env, t)
    v := t.Load(&*env.vs, 0)
    at := Cast[int](idx)
    if at < env.jobs.pinned_roots.Len() {
        items := env.jobs.pinned_roots.ItemsMut()
        items[at] = v
        if at < env.jobs.pinned_active.Len() {
            env.jobs.pinned_active.ItemsMut()[at] = true
        }
        if halo.NamesNursery(&*env.s.bt, v) {
            rem_i := if idx > halo.RootIndexMask { halo.RootIndexMask +% 1 } else { idx }
            env.trusted_rem.Add(RangeAgentPinned, rem_i)
        }
    }
}

/// Clears a strongly-pinned root slot to `undefined`, advances its generation, and recycles its index (`L6-08`, `[B-9]`).
export UnpinJobRoot(env: mut Env, idx: u32) {
    at := Cast[int](idx)
    if at >= 0 && at < env.jobs.pinned_roots.Len() {
        env.jobs.pinned_roots.ItemsMut()[at] = word.Undefined
        if at < env.jobs.pinned_active.Len() && env.jobs.pinned_active.Items()[at] {
            env.jobs.pinned_active.ItemsMut()[at] = false
            if at < env.jobs.pinned_gens.Len() {
                env.jobs.pinned_gens.ItemsMut()[at] = BumpPinGen(env.jobs.pinned_gens.Items()[at])
            }
            env.jobs.pinned_free.Push(idx) else {}
        }
    }
}

/// Pins `val` in `JobQueue.pinned_roots` and returns a generation-tagged `u64` handle `(gen << 32) | idx` (`[B-9]`).
/// Recycled slots advance their generation so stale/double-released handles across Mk or C-ABI FFI cannot corrupt live pins.
export PinJobRootGen(env: mut Env, val: word.Value): ?u64 {
    var pins := PinWriter(jobs: mut *env.jobs, bt: &*env.s.bt, rem: mut *env.trusted_rem)
    return pins.Hold(0, val)
}

/// Replaces an existing pin, or creates one if the caller has no handle.
/// An unchanged value already has the required remembered-set entry.
export PinWriter.Hold(mut self, handle: u64, val: word.Value): ?u64 {
    if handle != 0 {
        if self.UpdateSlot(handle, val) {
            return some(handle)
        }
        return none
    }
    idx := self.AddSlot(val) else { return none }
    return some((u64(self.jobs.pinned_gens.Items()[Cast[int](idx)]) << 32) | u64(idx))
}

/// Reads a generation-tagged pinned root handle `(gen << 32) | idx`, returning `undefined` on stale/invalid handle (`[B-9]`).
export GetPinnedJobRootGen(env: &Env, handle: u64): word.Value {
    slot_gen := Trunc[u32](handle >> 32)
    idx := Trunc[u32](handle)
    at := Cast[int](idx)
    if slot_gen == 0 || at < 0 || at >= env.jobs.pinned_roots.Len() || at >= env.jobs.pinned_active.Len() || at >= env.jobs.pinned_gens.Len() {
        return word.Undefined
    }
    if !env.jobs.pinned_active.Items()[at] || env.jobs.pinned_gens.Items()[at] != slot_gen {
        return word.Undefined
    }
    return env.jobs.pinned_roots.Items()[at]
}

/// Updates a generation-tagged pinned root handle `(gen << 32) | idx`; returns `false` without mutating on stale handle (`[B-9]`).
export SetPinnedJobRootGen(env: mut Env, handle: u64, val: word.Value): bool {
    var pins := PinWriter(jobs: mut *env.jobs, bt: &*env.s.bt, rem: mut *env.trusted_rem)
    return pins.UpdateSlot(handle, val)
}

PinWriter.UpdateSlot(mut self, handle: u64, v: word.Value): bool {
    slot_gen := Trunc[u32](handle >> 32)
    idx := Trunc[u32](handle)
    at := Cast[int](idx)
    if slot_gen == 0 || at < 0 || at >= self.jobs.pinned_roots.Len() || at >= self.jobs.pinned_active.Len() || at >= self.jobs.pinned_gens.Len() {
        return false
    }
    if !self.jobs.pinned_active.Items()[at] || self.jobs.pinned_gens.Items()[at] != slot_gen {
        return false
    }
    if self.jobs.pinned_roots.Items()[at] == v {
        return true
    }
    self.jobs.pinned_roots.ItemsMut()[at] = v
    if halo.NamesNursery(&*self.bt, v) {
        rem_i := if idx > halo.RootIndexMask { halo.RootIndexMask +% 1 } else { idx }
        self.rem.Add(RangeAgentPinned, rem_i)
    }
    return true
}

/// Unpins a generation-tagged pinned root handle `(gen << 32) | idx`, bumping its slot generation; stale/double unpin is a safe no-op (`[B-9]`).
export UnpinJobRootGen(env: mut Env, handle: u64): bool {
    var pins := PinWriter(jobs: mut *env.jobs, bt: &*env.s.bt, rem: mut *env.trusted_rem)
    return pins.DropPin(handle)
}

/// Releases only a live pin with exactly the supplied generation.
export PinWriter.DropPin(mut self, handle: u64): bool {
    slot_gen := Trunc[u32](handle >> 32)
    idx := Trunc[u32](handle)
    at := Cast[int](idx)
    if slot_gen == 0 || at < 0 || at >= self.jobs.pinned_roots.Len() || at >= self.jobs.pinned_active.Len() || at >= self.jobs.pinned_gens.Len() {
        return false
    }
    if !self.jobs.pinned_active.Items()[at] || self.jobs.pinned_gens.Items()[at] != slot_gen {
        return false
    }
    self.jobs.pinned_roots.ItemsMut()[at] = word.Undefined
    self.jobs.pinned_active.ItemsMut()[at] = false
    self.jobs.pinned_gens.ItemsMut()[at] = BumpPinGen(slot_gen)
    self.jobs.pinned_free.Push(idx) else {}
    return true
}

/// Looks up a cached isolated function for `orig` in this agent's identity cache (`04 4`, `A11`).
export LookupIsolatedCache(env: &Env, orig: word.Value): ?word.Value {
    ks := env.jobs.isolated_cache_keys.Items()
    vs := env.jobs.isolated_cache_vals.Items()
    for i in 0..ks.Len() {
        if ks[i] == orig {
            return some(vs[i])
        }
    }
    return none
}

/// Records `orig -> iso` in this agent's identity cache (`04 4`, `A11`).
export StoreIsolatedCache(env: mut Env, orig: word.Value, iso: word.Value) {
    env.jobs.isolated_cache_misses = env.jobs.isolated_cache_misses +% 1
    t := ReserveTopWith(env, &[orig, iso]) else { return }
    defer Release(env, t)
    idx := Trunc[u32](env.jobs.isolated_cache_keys.Len())
    env.jobs.isolated_cache_keys.Push(t.Load(&*env.vs, 0)) else { return }
    env.jobs.isolated_cache_vals.Push(t.Load(&*env.vs, 1)) else { return }
    if halo.NamesNursery(&*env.s.bt, t.Load(&*env.vs, 0)) {
        env.trusted_rem.Add(RangeIsolatedCacheKeys, idx)
    }
}
