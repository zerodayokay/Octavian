// Why: heap profilers need low-overhead exponential allocation sampling triggered from the nursery slow path without slowing down the bump fast path.
// What: AllocSample, AllocSampleFn, AllocSampleStackFn, AllocSamplingStats, and Nursery sampling methods (EnableSampling, EnableSamplingWithSeed, DisableSampling, SamplingEnabled, SamplingStats, RecordExternalAllocationSample).
// How: clamps Cx.alloc_limit to the next exponentially distributed byte threshold within the open nursery block, fires observers on slow-path crossings, and short-circuits with zero overhead when disabled.

import cage
import cx
import std.math

// Allocation sampling in Halo's nursery allocation slow path.
// When enabled with a mean interval M > 0, the sampler lowers `cx.alloc_limit` to the next exponentially
// distributed byte threshold within the open nursery block so the fast path (`BumpChecked`) remains untouched.
// On entering the slow path (`Request`, `AllocSlow`, or `Bump`), the sampler accounts for fast-path bytes bumped
// since the last synchronization plus the slow-path allocation, fires the sample observer (and optional stack
// walk hook) for each crossed threshold, draws the next Exp(1/M) byte interval, and re-clamps `cx.alloc_limit`.
// When disabled, all hot-path and slow-path checks short-circuit on `!self.sampling.enabled` with zero interference.

/// Metadata delivered to an allocation-sampling observer when an allocation crosses a sample threshold (HW4).
export struct AllocSample {
    /// Byte size of the allocation that hit the slow path.
    export size_bytes: u64
    /// Byte interval threshold attributed to this sample arrival.
    export sampled_bytes: u64
    /// Shape or layout ID of the allocated cell (0 if assigned by caller after `Nursery.Request`).
    export shape_id: u32
    /// Cage index of the allocated cell (0 if spilled to old space before placement).
    export cell_idx: u32
    /// Snapshot of `cx.lumen_fp` at the sample point.
    export lumen_fp: u64
    /// Snapshot of `cx.vm_sp` at the sample point.
    export vm_sp: u64
    /// Snapshot of `cx.entry_top` for native CT1.4 frame walking.
    export entry_top: uint
}

/// Sample observer callback invoked when HW4 allocation sampling records a sample.
export type AllocSampleFn = fn(uint, &cx.Cx, &AllocSample): void

/// Optional stack-walk callback invoked alongside `AllocSampleFn` at a sample point (CT1.4).
export type AllocSampleStackFn = fn(uint, &cx.Cx): void

/// Cumulative counters for HW4 allocation sampling.
export struct AllocSamplingStats {
    /// Total samples fired.
    export samples: u64
    /// Total sampled bytes attributed across fired samples.
    export sampled_bytes: u64
    /// Total mutator bytes observed by the sampler.
    export total_bytes: u64
    /// Total slow-path entries observed while sampling was enabled.
    export slow_hits: u64
}

const EmptySamplingStats: AllocSamplingStats = AllocSamplingStats(
    samples: 0,
    sampled_bytes: 0,
    total_bytes: 0,
    slow_hits: 0,
)

/// Default non-zero PRNG seed for exponential sample intervals.
const DefaultSampleSeed: u64 = 0x243F_6A88_85A3_08D3

/// Per-nursery HW4 allocation sampler state.
struct AllocSampler {
    enabled: bool
    mean_interval: u64
    rng_state: u64
    cur_interval: u64
    remaining: u64
    has_cursor: bool
    cursor_base: uint
    ctx: uint
    on_sample: ?AllocSampleFn
    on_stack: ?AllocSampleStackFn
    stats: AllocSamplingStats
}

DisabledSampler(): AllocSampler {
    return AllocSampler(
        enabled: false,
        mean_interval: 0,
        rng_state: DefaultSampleSeed,
        cur_interval: 0,
        remaining: 0,
        has_cursor: false,
        cursor_base: 0,
        ctx: 0,
        on_sample: none,
        on_stack: none,
        stats: EmptySamplingStats,
    )
}

/// SplitMix64 step returning `(next_state, random_u64)`.
NextSampleRand64(state: u64): (next: u64, val: u64) {
    s := state +% 0x9E37_79B9_7F4A_7C15
    var z := s
    z = (z ^ (z >> 30)) *% 0xBF58_476D_1CE4_E5B9
    z = (z ^ (z >> 27)) *% 0x94D0_49BB_1331_11EB
    z = z ^ (z >> 31)
    return (next: s, val: z)
}

/// Draws an exponentially distributed byte count with mean `self.mean_interval` (at least 1 byte).
AllocSampler.DrawInterval(mut self): u64 {
    r := NextSampleRand64(self.rng_state)
    self.rng_state = r.next
    u53 := r.val >> 11
    u := (Cast[f64](u53) + 0.5) / 9007199254740992.0
    neg_ln := -math.Log(u)
    raw := Cast[f64](self.mean_interval) * neg_ln
    if raw < 1.0 {
        return 1
    }
    rounded_f := raw + 0.5
    // Clamp below 2^64 in f64 (largest f64 < 2^64 is 0xFFFF_FFFF_FFFF_F800) to avoid fptoui UB.
    if !(rounded_f < 18446744073709549568.0) {
        return 0xFFFF_FFFF_FFFF_F800
    }
    rounded := Cast[u64](rounded_f)
    return if rounded == 0 { 1 } else { rounded }
}

/// Lowers `agent_cx.alloc_limit` to `min(block_end, alloc_top + (remaining - 1))` when sampling is active.
AllocSampler.ApplyLimit(&self, block_end: u64, agent_cx: mut cx.Cx) {
    if !self.enabled {
        return
    }
    top := u64(agent_cx.alloc_top)
    if top == 0 || top > block_end {
        return
    }
    room := block_end -% top
    step_room := if self.remaining > 1 { self.remaining -% 1 } else { u64(0) }
    eff_room := if step_room < room { step_room } else { room }
    agent_cx.alloc_limit = Trunc[uint](top +% eff_room)
}

/// Accounts for `bumped + size_bytes` allocated bytes and fires observers for every crossed sample point.
AllocSampler.RecordStep(
    mut self,
    agent_cx: &cx.Cx,
    bumped: u64,
    size_bytes: u64,
    shape_id: u32,
    cell_idx: u32,
) {
    if !self.enabled {
        return
    }
    var step := bumped +% size_bytes
    self.stats.slow_hits = self.stats.slow_hits +% 1
    self.stats.total_bytes = self.stats.total_bytes +% step
    for step >= self.remaining {
        thresh := self.remaining
        completed := self.cur_interval
        step = step -% thresh
        self.stats.samples = self.stats.samples +% 1
        self.stats.sampled_bytes = self.stats.sampled_bytes +% completed
        if cb := self.on_sample {
            sample := AllocSample(
                size_bytes: size_bytes,
                sampled_bytes: completed,
                shape_id: shape_id,
                cell_idx: cell_idx,
                lumen_fp: agent_cx.lumen_fp,
                vm_sp: agent_cx.vm_sp,
                entry_top: agent_cx.entry_top,
            )
            cb(self.ctx, agent_cx, &sample)
        }
        if scb := self.on_stack {
            scb(self.ctx, agent_cx)
        }
        next_iv := self.DrawInterval()
        self.cur_interval = next_iv
        self.remaining = next_iv
    }
    self.remaining = self.remaining -% step
}

/// Computes fast-path bytes bumped in the open nursery block since `cursor_base` was recorded.
Nursery.FastPathBumped(&self, c: &cage.Cage, agent_cx: &cx.Cx): u64 {
    if !self.sampling.enabled || self.open == 0 || !self.sampling.has_cursor {
        return 0
    }
    top := u64(agent_cx.alloc_top)
    base := u64(self.sampling.cursor_base)
    block_start := c.ObjBase() +% (u64(self.open) *% cage.BlockSize)
    block_end := block_start +% cage.BlockSize
    if agent_cx.cage_base != c.ObjBase() || top < base || base < block_start || top > block_end {
        return 0
    }
    return top -% base
}

/// Records the current `alloc_top` as the sampling cursor base and lowers `alloc_limit` for the next sample.
Nursery.SyncSampleCursor(mut self, c: &cage.Cage, agent_cx: mut cx.Cx) {
    if !self.sampling.enabled {
        return
    }
    if self.open == 0 || agent_cx.alloc_top == 0 {
        self.sampling.has_cursor = false
        return
    }
    self.sampling.cursor_base = agent_cx.alloc_top
    self.sampling.has_cursor = true
    block_end := c.ObjBase() +% ((u64(self.open) +% 1) *% cage.BlockSize)
    self.sampling.ApplyLimit(block_end, mut *agent_cx)
}

/// Accounts for fast-path bytes plus `size_bytes` on a slow path and updates `cursor_base` and sample limit.
Nursery.FinishSlowPathSample(
    mut self,
    c: &cage.Cage,
    agent_cx: mut cx.Cx,
    bumped: u64,
    size_bytes: u64,
    shape_id: u32,
    cell_idx: u32,
) {
    if !self.sampling.enabled {
        return
    }
    self.sampling.RecordStep(&*agent_cx, bumped, size_bytes, shape_id, cell_idx)
    self.SyncSampleCursor(c, mut *agent_cx)
}

/// Restores sampling cursor tracking after an aborted slow path without billing a zero-byte `slow_hit`.
Nursery.RecoverSampleCursor(mut self, c: &cage.Cage, agent_cx: mut cx.Cx, bumped: u64) {
    if !self.sampling.enabled {
        return
    }
    if bumped != 0 {
        self.sampling.RecordStep(&*agent_cx, bumped, 0, 0, 0)
    }
    self.SyncSampleCursor(c, mut *agent_cx)
}

/// Enables HW4 allocation sampling with default seed and `mean_interval` bytes; returns false if `mean_interval == 0`.
export Nursery.EnableSampling(
    mut self,
    c: &cage.Cage,
    agent_cx: mut cx.Cx,
    mean_interval: u64,
    ctx: uint,
    on_sample: ?AllocSampleFn,
    on_stack: ?AllocSampleStackFn,
): bool {
    return self.EnableSamplingWithSeed(c, mut *agent_cx, mean_interval, DefaultSampleSeed, ctx, on_sample, on_stack)
}

/// Enables HW4 allocation sampling with an explicit PRNG `seed` and `mean_interval` bytes; returns false if `mean_interval == 0`.
export Nursery.EnableSamplingWithSeed(
    mut self,
    c: &cage.Cage,
    agent_cx: mut cx.Cx,
    mean_interval: u64,
    seed: u64,
    ctx: uint,
    on_sample: ?AllocSampleFn,
    on_stack: ?AllocSampleStackFn,
): bool {
    if mean_interval == 0 {
        return false
    }
    self.sampling.enabled = true
    self.sampling.mean_interval = mean_interval
    self.sampling.rng_state = if seed == 0 { DefaultSampleSeed } else { seed }
    self.sampling.ctx = ctx
    self.sampling.on_sample = on_sample
    self.sampling.on_stack = on_stack
    self.sampling.stats = EmptySamplingStats
    init_iv := self.sampling.DrawInterval()
    self.sampling.cur_interval = init_iv
    self.sampling.remaining = init_iv
    self.RestoreCursorLimit(c, mut *agent_cx)
    self.SyncSampleCursor(c, mut *agent_cx)
    self.Clamp(mut *agent_cx)
    return true
}

/// Disables HW4 allocation sampling and restores `cx.alloc_limit` to the open block end (or stress clamp).
export Nursery.DisableSampling(mut self, c: &cage.Cage, agent_cx: mut cx.Cx) {
    self.sampling.enabled = false
    self.sampling.cur_interval = 0
    self.sampling.remaining = 0
    self.sampling.has_cursor = false
    self.sampling.on_sample = none
    self.sampling.on_stack = none
    self.RestoreCursorLimit(c, mut *agent_cx)
    self.Clamp(mut *agent_cx)
}

/// True when HW4 allocation sampling is active on this nursery.
export Nursery.SamplingEnabled(&self): bool {
    return self.sampling.enabled
}

/// Returns cumulative HW4 allocation sampling counters.
export Nursery.SamplingStats(&self): AllocSamplingStats {
    return self.sampling.stats
}

/// Feeds an allocation outside the nursery bump path (e.g., direct old/large placement) into the active sampler.
export Nursery.RecordExternalAllocationSample(
    mut self,
    agent_cx: &cx.Cx,
    size_bytes: u64,
    shape_id: u32,
    cell_idx: u32,
) {
    self.sampling.RecordStep(agent_cx, 0, size_bytes, shape_id, cell_idx)
}
