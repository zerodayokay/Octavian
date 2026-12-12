import std.mem
import word

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + word.Layer()
}

/// Bit 0 of Cx.flags: integrity flag (02-heap.md BR2 (d), ).
export const FlagIntegrity: u32 = 1 << 0

/// Bit 1 of Cx.flags: no-collect flag (03-execution.md, ).
export const FlagNoCollect: u32 = 1 << 1

/// Bit 2 of Cx.flags: reserved and always zero .
export const FlagReserved2: u32 = 1 << 2

/// Bit 3 of Cx.flags: checking bins bit enabling force_tier and tier_roulette checks .
export const FlagChecking: u32 = 1 << 3

/// The latest object allocation site still needs property-count feedback.
export const FlagTrackSlack: u32 = 1 << 4

/// Upward heap hooks filled by octavian (and oct_capi for trace_c_host) at cluster creation .
/// Every entry signature uses only plain words and an opaque context word so layers from
/// oct_heap.trusted upward call through it without importing higher layers.
export struct HeapHooks {
    /// Opaque cluster context word passed as the first argument to heap hooks.
    export ctx: uint
    /// Commits a new index block in every live realm's dependency table .
    export on_index_block: ?fn(uint, u32): bool
    /// Starts helper tasks requested by Halo using the waiting agent's Io .
    export run_helpers: ?fn(uint, u32): void
    /// Hands a flushed bytecode record to code GC's epoch list .
    export retire_code: ?fn(uint, u32): void
    /// Invokes a C host class's trace callback during marking .
    export trace_c_host: ?fn(uint, u32, uint): void
    /// Describes a cell's edge names and class for heap walks .
    export describe_cell: ?fn(uint, u32, uint): void
}

/// The code a `VerifyHooks` check returns when every check it runs passes .
export const CheckPassed: u32 = 0

/// The nonzero code a `VerifyHooks` check returns for a failed invariant: the invariant's letter and number, as
/// `InvariantCode('S', 13)` for S13, so a report names the invariant without a shared table of codes .
export InvariantCode(letter: u8, number: u8): u32 {
    return (u32(letter) << 8) | u32(number)
}

/// Upward verifier hooks filled by octavian at cluster creation . Each check takes the opaque context
/// word and an id and returns `CheckPassed`, or an `InvariantCode` naming the first invariant that failed. The
/// object-side checks of later rows (E3, O4, AL7, CL4's `DynEnv` kind, T9 to T14) all sit behind `check_object`.
export struct VerifyHooks {
    /// Opaque cluster context word passed as the first argument to verifier hooks.
    export ctx: uint
    /// Recomputes a shape's S1 checksum for HV1-lite's comparison with the side table .
    export shape_checksum: ?fn(uint, u32): u64
    /// Runs the object-side checks on the cell at a cage index .
    export check_object: ?fn(uint, u32): u32
    /// Runs S13 on a shape id of the live shape table .
    export check_shape: ?fn(uint, u32): u32
}

/// Verifier hooks with no entry installed: a walk runs only the heap-side checks.
export const NoVerifyHooks: VerifyHooks = VerifyHooks(ctx: 0, shape_checksum: none, check_object: none, check_shape: none)

/// Invokes the registered shape-checksum hook for `shape_id` if installed .
export VerifyHooks.InvokeShapeChecksum(&self, shape_id: u32): ?u64 {
    if f := self.shape_checksum {
        return some(f(self.ctx, shape_id))
    }
    return none
}

/// Runs the object-side checks on cell `cell_idx`; `CheckPassed` when no hook is installed .
export VerifyHooks.InvokeCheckObject(&self, cell_idx: u32): u32 {
    if f := self.check_object {
        return f(self.ctx, cell_idx)
    }
    return CheckPassed
}

/// Runs S13 on shape `shape_id`; `CheckPassed` when no hook is installed .
export VerifyHooks.InvokeCheckShape(&self, shape_id: u32): u32 {
    if f := self.check_shape {
        return f(self.ctx, shape_id)
    }
    return CheckPassed
}

/// The checking bins' hooks that shape publication calls : the S1 recorder that stores each published
/// shape's checksum in `oct_heap.verify`'s side table. A shape space holds its copy (`ShapeSpace.New`); from L1-111
/// the hooks block's `checks` word holds this record's trusted-space address (review Q-B).
export struct ChecksHooks {
    /// Opaque context word passed as the first argument to the recorder.
    export ctx: uint
    /// Records S1's checksum of a shape at its publication.
    export record_shape_checksum: ?fn(uint, u32, u64): void
}

/// Checks hooks with no recorder: publication records nothing.
export const NoChecksHooks: ChecksHooks = ChecksHooks(ctx: 0, record_shape_checksum: none)

/// Records `checksum` for `shape_id` if a recorder is installed.
export ChecksHooks.Record(&self, shape_id: u32, checksum: u64) {
    if f := self.record_shape_checksum {
        f(self.ctx, shape_id, checksum)
    }
}

/// Status codes returned by Atomics wait / notify / waitAsync host hooks (AES S10, L6-04).
/// Atomics wait/notify completed cleanly (`"ok"` or count).
export const AtomicsOk: u32 = 0
/// Atomics wait observed an unequal value (`"not-equal"`).
export const AtomicsNotEqual: u32 = 1
/// Atomics wait timed out (`"timed-out"`).
export const AtomicsTimedOut: u32 = 2
/// Atomics wait/notify/waitAsync feature is not enabled on this cluster (`TypeError`).
export const AtomicsTypeError: u32 = 3
/// Agent termination requested while waiting (`word.Term`).
export const AtomicsTerm: u32 = 4
/// Pending JS exception raised inside wait/notify hook (`word.Exc`).
export const AtomicsExc: u32 = 5
/// Mutex/condition hook failed due to parking-table capacity or range limit (`RangeError`).
export const AtomicsRangeError: u32 = 6
/// Mutex/condition hook interrupted by `InterruptSoftBit` (`RangeError`, `A43`).
export const AtomicsSoftRangeError: u32 = 7

/// SvcPipe opcode: park a waiter on `Atomics.Mutex` (`L6-12`).
export const AtomicsSvcOpMutexParkPrepare: u32 = 22
/// SvcPipe opcode: remove or inspect a timed-out `Atomics.Mutex` waiter (`L6-12`).
export const AtomicsSvcOpMutexParkTimeout: u32 = 23
/// SvcPipe opcode: cancel a parked `Atomics.Mutex` waiter on termination (`L6-12`).
export const AtomicsSvcOpMutexParkCancel: u32 = 24
/// SvcPipe opcode: unlock a contended `Atomics.Mutex` and wake next waiter (`L6-12`).
export const AtomicsSvcOpMutexUnlock: u32 = 25
/// SvcPipe opcode: append overflow held `Atomics.Mutex` index (`L6-12`).
export const AtomicsSvcOpMutexRecordHeld: u32 = 26
/// SvcPipe opcode: remove overflow held `Atomics.Mutex` index (`L6-12`).
export const AtomicsSvcOpMutexUnrecordHeld: u32 = 27
/// SvcPipe opcode: drain overflow held `Atomics.Mutex` list for step-5 teardown (`L6-12`).
export const AtomicsSvcOpMutexDrainHeld: u32 = 28
/// SvcPipe opcode: enqueue a waiter on `Atomics.Condition` (`L6-12`).
export const AtomicsSvcOpCondPrepare: u32 = 29
/// SvcPipe opcode: remove timed-out `Atomics.Condition` waiter (`L6-12`).
export const AtomicsSvcOpCondTimeout: u32 = 30
/// SvcPipe opcode: cancel `Atomics.Condition` waiter on termination (`L6-12`).
export const AtomicsSvcOpCondCancel: u32 = 31
/// SvcPipe opcode: bump `Atomics.Condition` sequence and wake up to `count` waiters (`L6-12`).
export const AtomicsSvcOpCondNotify: u32 = 32
/// SvcPipe opcode: inspect `AgentSlot.ReadWait` and write 64-bit ack word without waking `ParkWaker` (`L6-12`).
export const AtomicsSvcOpMutexParkCheck: u32 = 33
/// SvcPipe opcode: query overflow held-mutex list for an active `(mutex_idx, token_seq)` entry (`L6-12`).
export const AtomicsSvcOpMutexHasHeldSeq: u32 = 34

/// Maximum inline held `Atomics.Mutex` cage indexes tracked directly on `AtomicsHooks` before overflowing to `SvcPipe`.
export const HeldMutexInlineCap: int = 32

/// Result of calling the `Atomics.notify` hook slot.
export struct AtomicsNotifyResult {
    export status: u32
    export woken: u64
}

/// Result of calling the `Atomics.waitAsync` hook slot.
export struct AtomicsWaitAsyncResult {
    export status: u32
    export token: u64
}

/// Atomics blocking/coordination hook slots filled by `octavian` (`engine docs` 5.2 & 15, , , L6-04, L6-12).
/// `octavian` installs default stubs that return `AtomicsTypeError` for `wait`, `notify`, and `wait_async`
/// until the futex/worker scheduler lanes (`L6-10` / `L6-13`) wire the real implementations.
export struct AtomicsHooks {
    /// Opaque context word passed as the first argument to each hook.
    export ctx: uint
    /// Hook for `Atomics.wait` (returns one of `Atomics*` status codes).
    export wait: ?fn(uint, u32, u64, bool, i64, bool, f64): u32
    /// Hook for `Atomics.notify` (returns status + woken waiter count).
    export notify: ?fn(uint, u32, u64, u64): AtomicsNotifyResult
    /// Hook for `Atomics.waitAsync` (returns status + async token).
    export wait_async: ?fn(uint, u32, u64, bool, i64, bool, f64): AtomicsWaitAsyncResult
    /// Spin-wait hint flag updated on `Atomics.pause` (AES S10).
    export pause_flag: bool
    /// Optional callback invoked when `Atomics.pause` toggles/observes the pause flag.
    export on_pause: ?fn(uint, bool): void
    /// Hook for `Atomics.Mutex.lock` (`(ctx, mutex_idx) -> Atomics*` status, `L6-12`).
    export mutex_lock: ?fn(uint, u32): u32
    /// Hook for `Atomics.Mutex.lockIfAvailable` (`(ctx, mutex_idx, has_timeout, timeout_ns) -> Atomics*` status, `L6-12`).
    export mutex_try_lock: ?fn(uint, u32, bool, f64): u32
    /// Hook for `Atomics.Mutex.unlock` (`(ctx, mutex_idx) -> Atomics*` status, `L6-12`).
    export mutex_unlock: ?fn(uint, u32): u32
    /// Hook for `Atomics.Condition.wait` / `waitFor` (`(ctx, cond_idx, mutex_idx, has_timeout, timeout_ns) -> Atomics*` status, `L6-12`).
    export cond_wait: ?fn(uint, u32, u32, bool, f64): u32
    /// Hook for `Atomics.Condition.notify` (`(ctx, cond_idx, count) -> AtomicsNotifyResult`, `L6-12`).
    export cond_notify: ?fn(uint, u32, u64): AtomicsNotifyResult
    /// Cluster `mutex_policy`: `0` = Barging (default), `1` = Fifo (`04 5.2`, , `L6-12`).
    export mutex_policy: u32
    /// Inline fast-path tracking of held `Atomics.Mutex` cage indexes for teardown step 5 (`04 17 step 5`, ).
    export held_mutex_inline: [32]u32
    /// Parallel acquisition sequence numbers for `held_mutex_inline` entries so stale `UnlockToken` objects
    /// cannot unlock a later acquisition (`04 5.2`, `L6-12`).
    export held_token_seq_inline: [32]u32
    /// Number of valid entries in `held_mutex_inline` / `held_token_seq_inline`.
    export held_mutex_len: u32
    /// Number of additional held mutex entries spilled into the cluster supervisor overflow list.
    export held_overflow_count: u32
    /// Monotonic non-zero token sequence generator (`L6-12`).
    export next_token_seq: u32
    /// `true` once `InterruptSoftBit` (`A43`) has thrown its catchable `RangeError` during a blocking park.
    export soft_exc_thrown: bool
    /// 1-based `JobQueue.pinned_roots` slot for `%UnlockToken.prototype%`, or `0` when unset (`L6-12`).
    export unlock_token_proto_pin: u32
    /// Cage index of the per-agent 64-bit seq-cst wait-slot ack `Condition` cell, or `0` when unallocated (`L6-12`).
    export park_ack_idx: u32
    /// 1-based `JobQueue.pinned_roots` slot keeping `park_ack_idx` alive across public GC, or `0` when unset (`L6-12`).
    export park_ack_pin: u32
}

/// Atomics hooks with no entries: `wait`/`notify`/`wait_async` and mutex/condition hooks report `AtomicsTypeError`.
export const NoAtomicsHooks: AtomicsHooks = AtomicsHooks(
    ctx: 0,
    wait: none,
    notify: none,
    wait_async: none,
    pause_flag: false,
    on_pause: none,
    mutex_lock: none,
    mutex_try_lock: none,
    mutex_unlock: none,
    cond_wait: none,
    cond_notify: none,
    mutex_policy: 0,
    held_mutex_inline: [0; 32],
    held_token_seq_inline: [0; 32],
    held_mutex_len: 0,
    held_overflow_count: 0,
    next_token_seq: 1,
    soft_exc_thrown: false,
    unlock_token_proto_pin: 0,
    park_ack_idx: 0,
    park_ack_pin: 0,
)

/// Invokes the `wait` hook, or returns `AtomicsTypeError` when unset.
export AtomicsHooks.InvokeWait(&self, store_idx: u32, byte_off: u64, is_i64: bool, expected: i64, has_timeout: bool, timeout_ns: f64): u32 {
    if f := self.wait {
        return f(self.ctx, store_idx, byte_off, is_i64, expected, has_timeout, timeout_ns)
    }
    return AtomicsTypeError
}

/// Invokes the `notify` hook, or returns `AtomicsTypeError` when unset.
export AtomicsHooks.InvokeNotify(&self, store_idx: u32, byte_off: u64, count: u64): AtomicsNotifyResult {
    if f := self.notify {
        return f(self.ctx, store_idx, byte_off, count)
    }
    return AtomicsNotifyResult(status: AtomicsTypeError, woken: 0)
}

/// Invokes the `wait_async` hook, or returns `AtomicsTypeError` when unset.
export AtomicsHooks.InvokeWaitAsync(&self, store_idx: u32, byte_off: u64, is_i64: bool, expected: i64, has_timeout: bool, timeout_ns: f64): AtomicsWaitAsyncResult {
    if f := self.wait_async {
        return f(self.ctx, store_idx, byte_off, is_i64, expected, has_timeout, timeout_ns)
    }
    return AtomicsWaitAsyncResult(status: AtomicsTypeError, token: 0)
}

/// Marks the `pause` hint flag and notifies `on_pause` if installed (AES S10).
export AtomicsHooks.SetPauseFlag(mut self, spinning: bool) {
    self.pause_flag = spinning
    if f := self.on_pause {
        f(self.ctx, spinning)
    }
}

/// Invokes the `mutex_lock` hook, or returns `AtomicsTypeError` when unset (`L6-12`).
export AtomicsHooks.InvokeMutexLock(&self, mutex_idx: u32): u32 {
    if f := self.mutex_lock {
        return f(self.ctx, mutex_idx)
    }
    return AtomicsTypeError
}

/// Invokes the `mutex_try_lock` hook, or returns `AtomicsTypeError` when unset (`L6-12`).
export AtomicsHooks.InvokeMutexTryLock(&self, mutex_idx: u32, has_timeout: bool, timeout_ns: f64): u32 {
    if f := self.mutex_try_lock {
        return f(self.ctx, mutex_idx, has_timeout, timeout_ns)
    }
    return AtomicsTypeError
}

/// Invokes the `mutex_unlock` hook, or returns `AtomicsTypeError` when unset (`L6-12`).
export AtomicsHooks.InvokeMutexUnlock(&self, mutex_idx: u32): u32 {
    if f := self.mutex_unlock {
        return f(self.ctx, mutex_idx)
    }
    return AtomicsTypeError
}

/// Invokes the `cond_wait` hook, or returns `AtomicsTypeError` when unset (`L6-12`).
export AtomicsHooks.InvokeCondWait(&self, cond_idx: u32, mutex_idx: u32, has_timeout: bool, timeout_ns: f64): u32 {
    if f := self.cond_wait {
        return f(self.ctx, cond_idx, mutex_idx, has_timeout, timeout_ns)
    }
    return AtomicsTypeError
}

/// Invokes the `cond_notify` hook, or returns `AtomicsTypeError` when unset (`L6-12`).
export AtomicsHooks.InvokeCondNotify(&self, cond_idx: u32, count: u64): AtomicsNotifyResult {
    if f := self.cond_notify {
        return f(self.ctx, cond_idx, count)
    }
    return AtomicsNotifyResult(status: AtomicsTypeError, woken: 0)
}

/// Returns the next non-zero token sequence ID (`1..u32::MAX`) for an `UnlockToken` acquisition (`L6-12`).
export AtomicsHooks.NextTokenSeq(mut self): u32 {
    seq := if self.next_token_seq == 0 { 1 } else { self.next_token_seq }
    nxt := seq +% 1
    self.next_token_seq = if nxt == 0 { 1 } else { nxt }
    return seq
}

/// Appends `(mutex_idx, token_seq)` to the inline held-mutex list if space remains; returns `false` if full (`04 17 step 5`).
export AtomicsHooks.PushHeldMutexWithSeq(mut self, mutex_idx: u32, token_seq: u32): bool {
    n := Cast[int](self.held_mutex_len)
    if n < 0 || n >= HeldMutexInlineCap {
        return false
    }
    self.held_mutex_inline[n] = mutex_idx
    self.held_token_seq_inline[n] = token_seq
    self.held_mutex_len = self.held_mutex_len +% 1
    return true
}

/// Appends `mutex_idx` to the inline held-mutex list if space remains; returns `false` if full (`04 17 step 5`).
export AtomicsHooks.PushHeldMutex(mut self, mutex_idx: u32): bool {
    return self.PushHeldMutexWithSeq(mutex_idx, 0)
}

/// Removes one occurrence of `(mutex_idx, token_seq)` (or any seq when `token_seq == 0`) from the inline list.
export AtomicsHooks.RemoveHeldMutexWithSeq(mut self, mutex_idx: u32, token_seq: u32): bool {
    n := Cast[int](self.held_mutex_len)
    if n <= 0 || n > HeldMutexInlineCap {
        return false
    }
    var i := n - 1
    for i >= 0 {
        if self.held_mutex_inline[i] == mutex_idx && (token_seq == 0 || self.held_token_seq_inline[i] == token_seq) {
            last := n - 1
            if i != last {
                self.held_mutex_inline[i] = self.held_mutex_inline[last]
                self.held_token_seq_inline[i] = self.held_token_seq_inline[last]
            }
            self.held_mutex_inline[last] = 0
            self.held_token_seq_inline[last] = 0
            self.held_mutex_len = Trunc[u32](last)
            return true
        }
        i -= 1
    }
    return false
}

/// Removes one occurrence of `mutex_idx` from the inline held-mutex list; returns `false` if absent (`04 17 step 5`).
export AtomicsHooks.RemoveHeldMutex(mut self, mutex_idx: u32): bool {
    return self.RemoveHeldMutexWithSeq(mutex_idx, 0)
}

/// Returns `true` if `(mutex_idx, token_seq)` is currently present in the inline held-mutex list (`L6-12`).
export AtomicsHooks.HasHeldMutexSeq(&self, mutex_idx: u32, token_seq: u32): bool {
    n := self.HeldMutexCount()
    var i := 0
    for i < n {
        if self.held_mutex_inline[i] == mutex_idx && self.held_token_seq_inline[i] == token_seq {
            return true
        }
        i += 1
    }
    return false
}

/// Returns the number of held mutexes tracked inline (`0..HeldMutexInlineCap`).
export AtomicsHooks.HeldMutexCount(&self): int {
    n := Cast[int](self.held_mutex_len)
    if n < 0 {
        return 0
    }
    if n > HeldMutexInlineCap {
        return HeldMutexInlineCap
    }
    return n
}

/// Returns held mutex cage index at `i`, or `0` if out of bounds.
export AtomicsHooks.HeldMutexAt(&self, i: int): u32 {
    if i < 0 || i >= self.HeldMutexCount() {
        return 0
    }
    return self.held_mutex_inline[i]
}

/// Clears the inline held-mutex list after teardown step 5.
export AtomicsHooks.ClearHeldMutexes(mut self) {
    for i in 0..HeldMutexInlineCap {
        self.held_mutex_inline[i] = 0
        self.held_token_seq_inline[i] = 0
    }
    self.held_mutex_len = 0
    self.held_overflow_count = 0
}

/// Upward publish hooks filled by `octavian` for structured serialization `SZ8` (`L6-14`, , , ).
/// Allows sharing immutable large strings and BigInts via `TagPublicRef` without `oct_exec.serialize`
/// importing `oct_exec.agents`. `publish_cell` returns the published public cell index, or `0` on failure/unset.
export struct PublishHooks {
    export ctx: uint
    export publish_cell: ?fn(uint, u32): u32
}

/// Sentinel empty PublishHooks value with no handler installed.
export const NoPublishHooks: PublishHooks = PublishHooks(
    ctx: 0,
    publish_cell: none,
)

/// Invokes the `publish_cell` hook for `cell_idx`, or returns `0` when unset.
export PublishHooks.InvokePublishCell(&self, cell_idx: u32): u32 {
    if f := self.publish_cell {
        return f(self.ctx, cell_idx)
    }
    return 0
}

/// Per-agent context record in trusted space reached by JIT code via r15 (engine docs CT1).
/// Exact layout is 232 bytes. Agent caches follow the frozen 208-byte prefix.
/// Generated code reaches offsets -128..127 from r15 with a 1-byte displacement and the rest with 4 bytes (12-jit.md
/// 3.3), so the fields it reads on hot paths (prologues, calls, budgets, the barrier's SATB append) sit below 128 and
/// the cold ones above (L4-11's re-layout). The two words another task writes are not here: they are the poke record
/// right before the Cx in the agent's block (`oct_heap.trusted.Poke`, ), so no reference to the Cx ever covers
/// them (cx-poke-split C1).
export struct Cx {
    /// Offset 0: copy of the cluster's object-cage base address; Mk-compiled code reads it at every cage access.
    export cage_base: u64
    /// Offset 8: trusted-space address of the current realm record (CT12).
    export realm: uint
    /// Offset 16: VM stack top as a byte offset from vm_base.
    export vm_sp: u64
    /// Offset 24: committed end of VM stack minus reserve, as a byte offset from vm_base (CT1.7, ).
    export vm_limit: u64
    /// Offset 32: current JavaScript call depth counter, read and written by every JS prologue and epilogue (CT1.6).
    export js_depth: u32
    /// Offset 36: JavaScript call depth budget settable by embedder, compared by every JS prologue (CT1.7).
    export js_depth_limit: u32
    /// Offset 40: trusted-space address of the VM stack's first cell: every VM-offset-to-address, Glint's `rbx` reload.
    export vm_base: uint
    /// Offset 48: innermost exit record frame pointer (CT1.4).
    export exit_fp: uint
    /// Offset 56: innermost exit record return pc (CT1.4).
    export exit_pc: uint
    /// Offset 64: trusted-space base address of the agent's 16-byte-entry tier-budget table, read by every budget
    /// decrement of Glint and Helios O1 (, 12-jit.md 8.1).
    export tier_budget: uint
    /// Offset 72: next free entry address in the agent's current SATB buffer, read and written by every barrier's
    /// inline append while marking (BR1, CT6.2).
    export satb_cursor: uint
    /// Offset 80: nursery bump allocation cursor address (AL1).
    export alloc_top: uint
    /// Offset 88: nursery bump allocation limit address (AL1).
    export alloc_limit: uint
    /// Offset 96: plain marking-in-progress state written only by this agent at safepoints (CT6, ).
    export barrier_state: u32
    /// Offset 100: the innermost Ray frame's suspended bytecode offset, stored before every step that may throw, run
    /// script or walk; every other frame's pc is in its child frame's cell 2 (CT1, CT3.7, RY1; RQ1, ).
    export lumen_pc: u32
    /// Offset 104: trusted-space base address of the code table (CT8).
    export code_table: uint
    /// Offset 112: trusted-space base address of the shape table.
    export shape_table: uint
    /// Offset 120: innermost Lumen frame of any tier as a byte offset from vm_base (A-06).
    export lumen_fp: u64
    /// Offset 128: end address of the agent's current SATB buffer, one compare after an append (BR1, CT6.2).
    export satb_limit: uint
    /// Offset 136: real native stack limit, never poked (CT1.7, CT1.8).
    export stack_limit: u64
    /// Offset 144: address of the innermost entry record, written only by the entry stub (CT1.4).
    export entry_top: uint
    /// Offset 152: pending exception value word, traced as a root; read and written on throw and catch paths (CT9).
    export pending: word.Value
    /// Offset 160: the collection-due word ( (D9)): nonzero when the agent's nursery has a collection due. The
    /// nursery's request path and the stress modes set it; the frame loop's safepoint (oct_exec.runtime's drive.mk)
    /// tests it with one load and one branch and the collection clears it; generated code's polls may test it too.
    export collect_due: u64
    /// Offset 168: base address of the agent's 2-way Megamorphic Property Cache (`RayIcCache.mega_props`, 0 until allocated; CT1, ).
    export mega_prop_table: uint
    /// Offset 176: 32-bit agent slot index (, CT4.5).
    export agent_id: u32
    /// Offset 180: agent flags (bit 0 integrity, bit 1 no-collect, bit 2 reserved 0, bit 3 checking, bit 4 tracking slack).
    export flags: u32
    /// Offset 184: checking bins stress-mode bitmask read on slow paths only .
    export stress: u32
    /// Offset 188: trusted-space offset of the agent's object-state record .
    export object_state: u32
    /// Offset 192: trusted-space address of the cluster's HooksBlock .
    export hooks: uint
    /// Offset 200: address of the running Lumen frame's code array for Ray T4 handlers .
    export code: uint
    /// Offset 208: this entry's fixed-size Ray property table, zero outside native execution.
    export ray_props: uint
    /// Offset 216: mask for this table's power-of-two site count.
    export ray_prop_mask: u32
    /// Offset 220: atom for the lazy function 'prototype' property.
    export prototype_atom: u32
    /// Address of the active agent's traced one-character string table during native execution.
    export ascii_units: uint
    // Zero bytes: a raw pointer type keeps the Cx, and every reference to it, on the agent's task (K6, ).
    nosend: [0]*u8
}

/// Returns a zero-initialized Cx with pending set to Undefined.
export NewCx(): Cx {
    return Cx(
        cage_base: 0,
        realm: 0,
        vm_sp: 0,
        vm_limit: 0,
        js_depth: 0,
        js_depth_limit: 0,
        vm_base: 0,
        exit_fp: 0,
        exit_pc: 0,
        tier_budget: 0,
        satb_cursor: 0,
        alloc_top: 0,
        alloc_limit: 0,
        barrier_state: 0,
        lumen_pc: 0,
        code_table: 0,
        shape_table: 0,
        lumen_fp: 0,
        satb_limit: 0,
        stack_limit: 0,
        entry_top: 0,
        pending: word.Undefined,
        collect_due: 0,
        mega_prop_table: 0,
        agent_id: 0,
        flags: 0,
        stress: 0,
        object_state: 0,
        hooks: 0,
        code: 0,
        ray_props: 0,
        ray_prop_mask: 0,
        prototype_atom: 0,
        ascii_units: 0,
        nosend: [],
    )
}

/// Total size in bytes of Cx (232 bytes, CT1).
export const CxSize: int = SizeOf[Cx]()

/// Byte offset of Cx.cage_base (0).
export const OffCageBase: int = mem.OffsetOf[Cx]("cage_base")

/// Byte offset of Cx.realm (8).
export const OffRealm: int = mem.OffsetOf[Cx]("realm")

/// Byte offset of Cx.vm_sp (16).
export const OffVmSp: int = mem.OffsetOf[Cx]("vm_sp")

/// Byte offset of Cx.vm_limit (24).
export const OffVmLimit: int = mem.OffsetOf[Cx]("vm_limit")

/// Byte offset of Cx.js_depth (32).
export const OffJsDepth: int = mem.OffsetOf[Cx]("js_depth")

/// Byte offset of Cx.js_depth_limit (36).
export const OffJsDepthLimit: int = mem.OffsetOf[Cx]("js_depth_limit")

/// Byte offset of Cx.vm_base (40).
export const OffVmBase: int = mem.OffsetOf[Cx]("vm_base")

/// Byte offset of Cx.exit_fp (48).
export const OffExitFp: int = mem.OffsetOf[Cx]("exit_fp")

/// Byte offset of Cx.exit_pc (56).
export const OffExitPc: int = mem.OffsetOf[Cx]("exit_pc")

/// Byte offset of Cx.tier_budget (64).
export const OffTierBudget: int = mem.OffsetOf[Cx]("tier_budget")

/// Byte offset of Cx.satb_cursor (72).
export const OffSatbCursor: int = mem.OffsetOf[Cx]("satb_cursor")

/// Byte offset of Cx.alloc_top (80).
export const OffAllocTop: int = mem.OffsetOf[Cx]("alloc_top")

/// Byte offset of Cx.alloc_limit (88).
export const OffAllocLimit: int = mem.OffsetOf[Cx]("alloc_limit")

/// Byte offset of Cx.barrier_state (96).
export const OffBarrierState: int = mem.OffsetOf[Cx]("barrier_state")

/// Byte offset of Cx.lumen_pc (100), in the padding after `barrier_state` (RQ1, ).
export const OffLumenPc: int = mem.OffsetOf[Cx]("lumen_pc")

/// Byte offset of Cx.code_table (104).
export const OffCodeTable: int = mem.OffsetOf[Cx]("code_table")

/// Byte offset of Cx.shape_table (112).
export const OffShapeTable: int = mem.OffsetOf[Cx]("shape_table")

/// Byte offset of Cx.lumen_fp (120).
export const OffLumenFp: int = mem.OffsetOf[Cx]("lumen_fp")

/// Byte offset of Cx.satb_limit (128).
export const OffSatbLimit: int = mem.OffsetOf[Cx]("satb_limit")

/// Byte offset of Cx.stack_limit (136).
export const OffStackLimit: int = mem.OffsetOf[Cx]("stack_limit")

/// Byte offset of Cx.entry_top (144).
export const OffEntryTop: int = mem.OffsetOf[Cx]("entry_top")

/// Byte offset of Cx.pending (152).
export const OffPending: int = mem.OffsetOf[Cx]("pending")

/// Byte offset of Cx.collect_due (160).
export const OffCollectDue: int = mem.OffsetOf[Cx]("collect_due")

/// Byte offset of Cx.mega_prop_table (168).
export const OffMegaPropTable: int = mem.OffsetOf[Cx]("mega_prop_table")

/// Byte offset of Cx.agent_id (176).
export const OffAgentId: int = mem.OffsetOf[Cx]("agent_id")

/// Byte offset of Cx.flags (180).
export const OffFlags: int = mem.OffsetOf[Cx]("flags")

/// Byte offset of Cx.stress (184).
export const OffStress: int = mem.OffsetOf[Cx]("stress")

/// Byte offset of Cx.object_state (188).
export const OffObjectState: int = mem.OffsetOf[Cx]("object_state")

/// Byte offset of Cx.hooks (192).
export const OffHooks: int = mem.OffsetOf[Cx]("hooks")

/// Byte offset of Cx.code (200).
export const OffCode: int = mem.OffsetOf[Cx]("code")

/// Byte offset of Cx.ray_props (208).
export const OffRayProps: int = mem.OffsetOf[Cx]("ray_props")

/// Byte offset of Cx.ray_prop_mask (216).
export const OffRayPropMask: int = mem.OffsetOf[Cx]("ray_prop_mask")

/// Byte offset of Cx.prototype_atom (220).
export const OffPrototypeAtom: int = mem.OffsetOf[Cx]("prototype_atom")

/// Number of one-byte ASCII characters in the agent's string table.
export const AsciiUnitCount: int = 128

/// Byte offset of Cx.ascii_units (224).
export const OffAsciiUnits: int = mem.OffsetOf[Cx]("ascii_units")
