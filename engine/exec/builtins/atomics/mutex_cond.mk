// Why: Implements `Atomics.Mutex`, `Atomics.Condition`, and `UnlockToken` constructors, validation helpers, fast-path CAS acquisition/release, and hook-dispatched blocking/notification.
// What: `ValidateMutexArg`, `ValidateConditionArg`, `RequireCanBlock`, `ParseOptionalTimeoutMs`, `ParseNotifyCount`, `CreateUnlockTokenWithSeq`, `CreateUnlockToken`, `InspectAndDisarmUnlockToken`, `ExtractMutexForCondWait`, `PackU64ToTemps`, `UnpackU64FromTemps`, `GetOrCreateParkAckCell`, `AtomicsMutexConstructor`, `AtomicsConditionConstructor`, `FastAcquireMutexDirect`, `FastUnlockMutexDirect`, `AtomicsMutexLock`, `AtomicsMutexLockIfAvailable`, `AtomicsMutexUnlock`, `AtomicsUnlockTokenUnlock`, `AtomicsConditionWait`, `AtomicsConditionWaitFor`, `AtomicsConditionNotify`, `InstallMutexAndCondition`.
// How: Mirrors lock-word bits without importing `agents`, performs uncontended fast-path atomic CAS directly on the lock word, dispatches contended park/wait/notify through `cx.AtomicsHooks` or host natives, and stores transient values in `runtime.Temps`.

import builtins.object
import oct_heap.cage
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.value
import oct_platform.native
import oct_platform.vm
import runtime
import std.math

/// Instance type tag for `UnlockToken` private objects (`InstanceGenerator`: 40 bytes, 3 internal words).
const UnlockTokenInstanceType: u16 = cell.InstanceGenerator

/// Byte size of an `UnlockToken` cell (`16 + 3 * 8 = 40`).
const UnlockTokenCellBytes: u64 = 40

/// Word 0 (`+16`, `FieldKindRaw`): 64-bit magic (`MagicUnlockToken`) | armed bit (`TokenStateArmed`).
const OffTokenTag: u64 = 16

/// Word 1 (`+24`, `FieldKindValue`): GC-traced reference to the guarded `Atomics.Mutex` object.
const OffTokenMutex: u64 = 24

/// Word 2 (`+32`, `FieldKindRef32Lo` + aux32): 0.
const OffTokenRef: u64 = 32
const OffTokenAux32: u64 = 36

const TokenMagicMask: u64 = 0xFFFF_FFFF_FFFF_FFFE
const MagicUnlockToken: u64 = 0x4F43_5454_4F4B_4E00
const TokenStateDisarmed: u64 = 0
const TokenStateArmed: u64 = 1

/// Lock-word bits mirrored from `agents.mutex_cond` without importing `agents`.
const FastLockBitLocked: u64 = 1 << 0
const FastLockBitParked: u64 = 1 << 1
const FastLockOwnerShift: u64 = 32

MakeFastOwnerBits(slot: u32): u64 {
    return u64(slot & 0xFFFF) << FastLockOwnerShift
}

/// Computes `Atomics.Mutex` lock-word owner slot from bits 32..47.
FastLockOwner(lock_word: u64): u32 {
    return Trunc[u32]((lock_word >> FastLockOwnerShift) & 0xFFFF)
}

EncodeTokenTag(armed: bool): u64 {
    return MagicUnlockToken | (if armed { TokenStateArmed } else { TokenStateDisarmed })
}

MatchUnlockTokenTag(env: &runtime.Env, v: word.Value): ?u64 {
    if !word.IsObject(v) {
        return none
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.CellHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        return none
    }
    rec := env.ss.GetShape(sid)
    if rec.instance_type != UnlockTokenInstanceType || rec.internal_words != 3 {
        return none
    }
    tag := env.s.bt.CellLoadValue(env.s.c, idx, UnlockTokenCellBytes, OffTokenTag)
    if (tag & TokenMagicMask) != MagicUnlockToken {
        return none
    }
    return some(tag)
}

/// Validates that `v` is an `Atomics.Mutex` instance, returning its cage index or throwing `TypeError`.
export ValidateMutexArg(env: mut runtime.Env, v: word.Value): ?u32 {
    if !word.IsObject(v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Expected an Atomics.Mutex")
        return none
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.CellHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Expected an Atomics.Mutex")
        return none
    }
    if env.ss.GetShape(sid).instance_type != exotic.InstanceMutex {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Expected an Atomics.Mutex")
        return none
    }
    return some(idx)
}

/// Validates that `v` is an `Atomics.Condition` instance, returning its cage index or throwing `TypeError`.
export ValidateConditionArg(env: mut runtime.Env, v: word.Value): ?u32 {
    if !word.IsObject(v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Expected an Atomics.Condition")
        return none
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.CellHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Expected an Atomics.Condition")
        return none
    }
    if env.ss.GetShape(sid).instance_type != exotic.InstanceCondition {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Expected an Atomics.Condition")
        return none
    }
    return some(idx)
}

/// Checks `[[CanBlock]]`; throws `TypeError` and returns `false` if blocking is forbidden.
export RequireCanBlock(env: mut runtime.Env, op_name: str): bool {
    if !env.jobs.CanBlock() {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, op_name)
        return false
    }
    return true
}

/// Coerces an optional millisecond timeout (`lockIfAvailable`, `Condition.wait`, `Condition.waitFor`).
/// When `default_zero` is true (`lockIfAvailable`), `undefined` yields `timeout_ns = 0.0` (`has_timeout = true`).
/// When `default_zero` is false (`Condition.wait`/`waitFor`), `undefined` or `+Infinity` yields `has_timeout = false`.
/// Returns `none` with an exception/termination pending on `env`.
export ParseOptionalTimeoutMs(env: mut runtime.Env, timeout_val: word.Value, default_zero: bool): ?(has_timeout: bool, timeout_ns: f64) {
    if word.IsUndefined(timeout_val) {
        return some((has_timeout: default_zero, timeout_ns: 0.0))
    }
    n := runtime.ToNumber(env, timeout_val)
    if word.IsSentinel(n) {
        return none
    }
    f := value.NumberValue(n)
    if math.IsNan(f) {
        return some((has_timeout: true, timeout_ns: 0.0))
    }
    if f <= 0.0 {
        return some((has_timeout: true, timeout_ns: 0.0))
    }
    if math.IsInf(f) {
        return some((has_timeout: false, timeout_ns: 0.0))
    }
    ns := f * 1_000_000.0
    if ns >= 9.0e18 {
        return some((has_timeout: false, timeout_ns: 0.0))
    }
    return some((has_timeout: true, timeout_ns: ns))
}

/// Coerces optional `count` for `Atomics.Condition.notify(cv, count)`.
/// Returns `none` with an exception/termination pending on `env`.
export ParseNotifyCount(env: mut runtime.Env, count_val: word.Value): ?u64 {
    if word.IsUndefined(count_val) {
        return some(0xFFFF_FFFF_FFFF_FFFF)
    }
    c := runtime.ToIntegerOrInfinity(env, count_val) else {
        return none
    }
    if c <= 0.0 {
        return some(0)
    }
    if math.IsInf(c) || c >= 4294967295.0 {
        return some(0xFFFF_FFFF_FFFF_FFFF)
    }
    return some(Cast[u64](c))
}

/// Returns `%UnlockToken.prototype%` if pinned on `env.jobs`, falling back to `%Object.prototype%`.
UnlockTokenProtoObject(env: &runtime.Env): word.Value {
    pin := env.realm.AtomicsHooks().unlock_token_proto_pin
    if pin > 0 {
        v := runtime.GetPinnedJobRoot(env, pin -% 1)
        if word.IsObject(v) {
            return v
        }
    }
    return env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
}

/// Allocates a fresh armed `UnlockToken` object wrapping `t.Load(mutex_slot)` and acquisition `token_seq`.
export CreateUnlockTokenWithSeq(env: mut runtime.Env, t: &runtime.Temps, mutex_slot: u64, token_seq: u32): word.Value {
    var key := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
    var owner: u32 = 0
    proto_val := UnlockTokenProtoObject(&*env)
    if word.IsObject(proto_val) {
        proto_idx := word.RefIndex(proto_val)
        var h := runtime.HeapOf(mut *env.s)
        info := runtime.PrototypeKey(mut h, env.ss, proto_idx) else {
            return runtime.InternalIn(env)
        }
        key = info.key
        if info.private {
            owner = env.realm.AgentId()
        }
    }
    owner_agent := if owner != 0 { env.agent } else { none }
    sid := env.ss.GetOrCreateRootShape(owner_agent, shape.MakeRootShapeKey(UnlockTokenInstanceType, key, 0, 3, env.realm.Subspace(), owner)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h2 := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h2, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return runtime.InternalIn(env)
    }
    mval := t.Load(&*env.vs, mutex_slot)
    if !h2.StoreRaw64(o.idx, o.size, OffTokenTag, EncodeTokenTag(true)) ||
        !h2.InitValue(o.idx, o.size, OffTokenMutex, mval) ||
        !h2.StoreRaw32(o.idx, o.size, OffTokenRef, 0) ||
        !h2.StoreRaw32(o.idx, o.size, OffTokenAux32, token_seq) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o.idx)
}

/// Allocates a fresh armed `UnlockToken` object without a tracked sequence ID (`token_seq = 0`).
export CreateUnlockToken(env: mut runtime.Env, t: &runtime.Temps, mutex_slot: u64): word.Value {
    return CreateUnlockTokenWithSeq(env, t, mutex_slot, 0)
}

/// If `v` is an `UnlockToken`, disarms it (returning `(mutex_idx, token_seq, true)` if armed or `(0, 0, false)` if already
/// disarmed). Returns `none` when `v` is not an `UnlockToken`.
export InspectAndDisarmUnlockToken(env: mut runtime.Env, v: word.Value): ?(mutex_idx: u32, token_seq: u32, was_armed: bool) {
    tag := MatchUnlockTokenTag(&*env, v) else {
        return none
    }
    if (tag & TokenStateArmed) == 0 {
        return some((mutex_idx: 0, token_seq: 0, was_armed: false))
    }
    idx := word.RefIndex(v)
    var h := runtime.HeapOf(mut *env.s)
    mval := h.LoadValue(idx, UnlockTokenCellBytes, OffTokenMutex)
    token_seq := h.LoadU32(idx, UnlockTokenCellBytes, OffTokenAux32)
    _ = h.StoreRaw64(idx, UnlockTokenCellBytes, OffTokenTag, EncodeTokenTag(false))
    if !word.IsObject(mval) {
        return some((mutex_idx: 0, token_seq: 0, was_armed: false))
    }
    return some((mutex_idx: word.RefIndex(mval), token_seq: token_seq, was_armed: true))
}

/// Extracts `(mutex_idx, token_seq, needs_overflow_check, from_token)` from either an armed `UnlockToken` or an
/// `Atomics.Mutex` held by this agent, for `Atomics.Condition.wait` and `waitFor`. Throws `TypeError` otherwise.
export ExtractMutexForCondWait(
    env: mut runtime.Env,
    lock_arg: word.Value,
): ?(mutex_idx: u32, token_seq: u32, needs_overflow_check: bool, from_token: bool) {
    has_mock_hook := env.realm.AtomicsHooks().cond_wait.IsSome()
    my_slot := env.jobs.SelfId().slot
    if tag := MatchUnlockTokenTag(&*env, lock_arg) {
        if (tag & TokenStateArmed) == 0 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "UnlockToken is already disarmed")
            return none
        }
        lock_idx := word.RefIndex(lock_arg)
        var h := runtime.HeapOf(mut *env.s)
        mval := h.LoadValue(lock_idx, UnlockTokenCellBytes, OffTokenMutex)
        tok_seq := h.LoadU32(lock_idx, UnlockTokenCellBytes, OffTokenAux32)
        midx := ValidateMutexArg(env, mval) else {
            return none
        }
        var needs_ov := false
        if !has_mock_hook {
            lw := env.s.c.LoadAlignedWordSeqCst(midx, exotic.MutexCellSize, exotic.OffSharedLockWord)
            if !lw.ok || (lw.val & FastLockBitLocked) == 0 || FastLockOwner(lw.val) != my_slot {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Condition wait requires mutex held by caller")
                return none
            }
            if tok_seq != 0 && !env.realm.AtomicsHooks().HasHeldMutexSeq(midx, tok_seq) {
                if env.realm.AtomicsHooks().held_overflow_count > 0 {
                    needs_ov = true
                } else {
                    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "UnlockToken is no longer valid for held mutex")
                    return none
                }
            }
        }
        return some((mutex_idx: midx, token_seq: tok_seq, needs_overflow_check: needs_ov, from_token: true))
    }
    midx := ValidateMutexArg(env, lock_arg) else {
        return none
    }
    // Verify current agent actually owns this mutex before releasing it in Condition.wait.
    lw := env.s.c.LoadAlignedWordSeqCst(midx, exotic.MutexCellSize, exotic.OffSharedLockWord)
    if !lw.ok || (lw.val & FastLockBitLocked) == 0 || FastLockOwner(lw.val) != my_slot {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Condition wait requires mutex held by caller")
        return none
    }
    return some((mutex_idx: midx, token_seq: 0, needs_overflow_check: false, from_token: false))
}

/// Packs a 64-bit unsigned integer into two GC-safe `BoxInt32` temporary stack slots.
export PackU64ToTemps(env: mut runtime.Env, t: &runtime.Temps, hi_slot: u64, lo_slot: u64, v: u64) {
    hi := Trunc[i32](v >> 32)
    lo := Trunc[i32](v & 0xFFFF_FFFF)
    t.Store(mut *env.vs, hi_slot, word.BoxInt32(hi))
    t.Store(mut *env.vs, lo_slot, word.BoxInt32(lo))
}

/// Unpacks a 64-bit unsigned integer stored via `PackU64ToTemps`.
export UnpackU64FromTemps(env: &runtime.Env, t: &runtime.Temps, hi_slot: u64, lo_slot: u64): u64 {
    hi_i := Cast[i64](word.UnboxInt32(t.Load(&*env.vs, hi_slot))) & 0xFFFF_FFFF
    lo_i := Cast[i64](word.UnboxInt32(t.Load(&*env.vs, lo_slot))) & 0xFFFF_FFFF
    return (Cast[u64](hi_i) << 32) | Cast[u64](lo_i)
}

/// Allocates/reuses the per-agent pinned 64-bit wait-ack `Condition` cell in `Cage`.
/// Returns its cage index, or `0` on OOM/error.
export GetOrCreateParkAckCell(env: mut runtime.Env): u32 {
    existing := env.realm.AtomicsHooks().park_ack_idx
    if existing != 0 {
        return existing
    }
    sid := env.ss.GetOrCreateConditionShape(realm.ProtoNull) else {
        return 0
    }
    rec := env.ss.GetShape(sid)
    idx := exotic.ConditionCreate(
        mut *env.s.public,
        env.s.c,
        env.s.tbl,
        env.s.pool,
        mut *env.s.bt,
        mut *env.s.chunks,
        &*env.s.agent_cx,
        sid,
        &rec,
    ) else {
        return 0
    }
    val := word.EncodeObjectUnchecked(idx)
    pin := runtime.PinJobRoot(env, val) else {
        return 0
    }
    hooks := env.realm.AtomicsHooksMut()
    hooks.park_ack_idx = idx
    hooks.park_ack_pin = pin +% 1
    return idx
}

/// Translates `cx.Atomics*` return status from `AtomicsHooks` into a JS return or exception.
MapHookStatus(env: mut runtime.Env, status: u32, msg: str): ?bool {
    if status == cx.AtomicsOk {
        return some(true)
    }
    if status == cx.AtomicsTimedOut || status == cx.AtomicsNotEqual {
        return some(false)
    }
    if status == cx.AtomicsTerm {
        return none
    }
    if status == cx.AtomicsSoftRangeError {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "soft deadline passed")
        return none
    }
    if status == cx.AtomicsRangeError {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, msg)
        return none
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
    return none
}

// ---- Constructors ----

// `new Atomics.Mutex()`
/// Constructor for `Atomics.Mutex`. Throws `TypeError` when called without `new`.
export AtomicsMutexConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if !env.jobs.ExperimentalStructs() {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Mutex is not enabled")
    }
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Atomics.Mutex requires 'new'")
    }
    sid := env.ss.GetOrCreateMutexShape(realm.ProtoNull) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    idx := exotic.MutexCreate(
        mut *env.s.public,
        env.s.c,
        env.s.tbl,
        env.s.pool,
        mut *env.s.bt,
        mut *env.s.chunks,
        &*env.s.agent_cx,
        sid,
        &rec,
    ) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Out of memory allocating Atomics.Mutex")
    }
    _ = env.s.c.StoreAlignedWordSeqCst(idx, exotic.MutexCellSize, exotic.OffSharedLockWord, 0)
    return word.EncodeObjectUnchecked(idx)
}

// `new Atomics.Condition()`
/// Constructor for `Atomics.Condition`. Throws `TypeError` when called without `new`.
export AtomicsConditionConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if !env.jobs.ExperimentalStructs() {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Condition is not enabled")
    }
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Atomics.Condition requires 'new'")
    }
    sid := env.ss.GetOrCreateConditionShape(realm.ProtoNull) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    idx := exotic.ConditionCreate(
        mut *env.s.public,
        env.s.c,
        env.s.tbl,
        env.s.pool,
        mut *env.s.bt,
        mut *env.s.chunks,
        &*env.s.agent_cx,
        sid,
        &rec,
    ) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Out of memory allocating Atomics.Condition")
    }
    _ = env.s.c.StoreAlignedWordSeqCst(idx, exotic.ConditionCellSize, exotic.OffConditionSeq, 0)
    return word.EncodeObjectUnchecked(idx)
}

// ---- Fallback / Hook-dispatched Static & Prototype Natives ----

const McArg0: u64 = 0
const McArg1: u64 = 1
const McArg2: u64 = 2
const McCells: u64 = 3

/// Uncontended seq-cst fast acquire helper (directly on `Cage` + `AtomicsHooks` held-list).
export FastAcquireMutexDirect(env: mut runtime.Env, mutex_idx: u32, my_slot: u32): bool {
    var lw := env.s.c.LoadAlignedWordSeqCst(mutex_idx, exotic.MutexCellSize, exotic.OffSharedLockWord)
    if !lw.ok {
        return false
    }
    var cur := lw.val
    for (cur & FastLockBitLocked) == 0 {
        desired := (cur & FastLockBitParked) | FastLockBitLocked | MakeFastOwnerBits(my_slot)
        cas := env.s.c.CompareExchangeAlignedWordSeqCst(
            mutex_idx,
            exotic.MutexCellSize,
            exotic.OffSharedLockWord,
            cur,
            desired,
        )
        if !cas.ok {
            return false
        }
        if cas.swapped {
            return true
        }
        cur = cas.prev
    }
    return false
}

/// Fast uncontended release helper (directly on `Cage`, only when `LockBitParked == 0`).
export FastUnlockMutexDirect(env: mut runtime.Env, mutex_idx: u32, my_slot: u32): (handled: bool, ok: bool) {
    expected := FastLockBitLocked | MakeFastOwnerBits(my_slot)
    cas := env.s.c.CompareExchangeAlignedWordSeqCst(
        mutex_idx,
        exotic.MutexCellSize,
        exotic.OffSharedLockWord,
        expected,
        0,
    )
    if !cas.ok {
        return (handled: true, ok: false)
    }
    if cas.swapped {
        return (handled: true, ok: true)
    }
    if (cas.prev & FastLockBitLocked) == 0 || FastLockOwner(cas.prev) != my_slot {
        return (handled: true, ok: false)
    }
    // Waiters are parked (`LockBitParked != 0`): caller must go through parking table.
    return (handled: false, ok: false)
}

MutexLockIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, McArg0, runtime.Arg(&*env, fp, 0))
    if ValidateMutexArg(env, t.Load(&*env.vs, McArg0)).IsNone() {
        return word.Exc
    }
    if !RequireCanBlock(env, "Atomics.Mutex.lock cannot block on agent with [[CanBlock]] false") {
        return word.Exc
    }
    mutex_idx := word.RefIndex(t.Load(&*env.vs, McArg0))
    if env.realm.AtomicsHooks().mutex_lock.IsSome() {
        st := env.realm.AtomicsHooks().InvokeMutexLock(mutex_idx)
        ok := MapHookStatus(env, st, "Atomics.Mutex.lock failed") else {
            return if st == cx.AtomicsTerm { word.Term } else { word.Exc }
        }
        if !ok {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Mutex.lock failed")
        }
        return CreateUnlockToken(env, t, McArg0)
    }
    my_slot := env.jobs.SelfId().slot
    if FastAcquireMutexDirect(env, mutex_idx, my_slot) {
        seq := env.realm.AtomicsHooksMut().NextTokenSeq()
        _ = env.realm.AtomicsHooksMut().PushHeldMutexWithSeq(word.RefIndex(t.Load(&*env.vs, McArg0)), seq)
        return CreateUnlockTokenWithSeq(env, t, McArg0, seq)
    }
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Mutex.lock would deadlock without cluster parking hook")
}

/// `Atomics.Mutex.lock(mutex)`.
export AtomicsMutexLock(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, McCells, MutexLockIn)
}

MutexLockIfAvailableIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, McArg0, runtime.Arg(&*env, fp, 0))
    if ValidateMutexArg(env, t.Load(&*env.vs, McArg0)).IsNone() {
        return word.Exc
    }
    t.Store(mut *env.vs, McArg1, runtime.Arg(&*env, fp, 1))
    parsed := ParseOptionalTimeoutMs(env, t.Load(&*env.vs, McArg1), true) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    t.Store(mut *env.vs, McArg1, if parsed.has_timeout { value.FromNumber(parsed.timeout_ns) } else { word.Undefined })
    // lockIfAvailable with positive or infinite timeout requires [[CanBlock]] == true.
    tw := t.Load(&*env.vs, McArg1)
    needs_block := word.IsUndefined(tw) || value.NumberValue(tw) > 0.0
    if needs_block {
        if !RequireCanBlock(env, "Atomics.Mutex.lockIfAvailable with positive timeout cannot block on agent with [[CanBlock]] false") {
            return word.Exc
        }
    }
    mutex_idx := word.RefIndex(t.Load(&*env.vs, McArg0))
    tw2 := t.Load(&*env.vs, McArg1)
    has_to := !word.IsUndefined(tw2)
    to_ns := if has_to { value.NumberValue(tw2) } else { 0.0 }
    if env.realm.AtomicsHooks().mutex_try_lock.IsSome() {
        st := env.realm.AtomicsHooks().InvokeMutexTryLock(mutex_idx, has_to, to_ns)
        acquired := MapHookStatus(env, st, "Atomics.Mutex.lockIfAvailable failed") else {
            return if st == cx.AtomicsTerm { word.Term } else { word.Exc }
        }
        if !acquired {
            return word.Undefined
        }
        return CreateUnlockToken(env, t, McArg0)
    }
    my_slot := env.jobs.SelfId().slot
    if FastAcquireMutexDirect(env, mutex_idx, my_slot) {
        seq := env.realm.AtomicsHooksMut().NextTokenSeq()
        _ = env.realm.AtomicsHooksMut().PushHeldMutexWithSeq(word.RefIndex(t.Load(&*env.vs, McArg0)), seq)
        return CreateUnlockTokenWithSeq(env, t, McArg0, seq)
    }
    return word.Undefined
}

/// `Atomics.Mutex.lockIfAvailable(mutex, timeoutMs)`.
export AtomicsMutexLockIfAvailable(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, McCells, MutexLockIfAvailableIn)
}

UnlockByHookOrDirect(env: mut runtime.Env, mutex_idx: u32, token_seq: u32): word.Value {
    if token_seq != 0 && !env.realm.AtomicsHooks().HasHeldMutexSeq(mutex_idx, token_seq) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Mutex.unlock: mutex is not held by caller")
    }
    if env.realm.AtomicsHooks().mutex_unlock.IsSome() {
        st := env.realm.AtomicsHooks().InvokeMutexUnlock(mutex_idx)
        ok := MapHookStatus(env, st, "Atomics.Mutex.unlock: mutex is not held by caller") else {
            return if st == cx.AtomicsTerm { word.Term } else { word.Exc }
        }
        if !ok {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Mutex.unlock: mutex is not held by caller")
        }
        _ = env.realm.AtomicsHooksMut().RemoveHeldMutexWithSeq(mutex_idx, token_seq)
        return word.Undefined
    }
    my_slot := env.jobs.SelfId().slot
    rel := FastUnlockMutexDirect(env, mutex_idx, my_slot)
    if rel.handled {
        if !rel.ok {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Mutex.unlock: mutex is not held by caller")
        }
        _ = env.realm.AtomicsHooksMut().RemoveHeldMutexWithSeq(mutex_idx, token_seq)
        return word.Undefined
    }
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Mutex.unlock requires cluster parking hook while waiters are parked")
}

MutexUnlockIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, McArg0, runtime.Arg(&*env, fp, 0))
    if tok := InspectAndDisarmUnlockToken(env, t.Load(&*env.vs, McArg0)) {
        if !tok.was_armed {
            return word.Undefined
        }
        return UnlockByHookOrDirect(env, tok.mutex_idx, tok.token_seq)
    }
    mutex_idx := ValidateMutexArg(env, t.Load(&*env.vs, McArg0)) else {
        return word.Exc
    }
    return UnlockByHookOrDirect(env, mutex_idx, 0)
}

/// `Atomics.Mutex.unlock(mutexOrToken)`.
export AtomicsMutexUnlock(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, McCells, MutexUnlockIn)
}

UnlockTokenUnlockIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    this_v := runtime.ThisArg(&*env, fp)
    t.Store(mut *env.vs, McArg0, this_v)
    tok := InspectAndDisarmUnlockToken(env, t.Load(&*env.vs, McArg0)) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method Atomics.UnlockToken.prototype.unlock called on incompatible receiver")
    }
    if !tok.was_armed {
        return word.Undefined
    }
    return UnlockByHookOrDirect(env, tok.mutex_idx, tok.token_seq)
}

/// `UnlockToken.prototype.unlock()` and `[Symbol.dispose]()`.
export AtomicsUnlockTokenUnlock(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, McCells, UnlockTokenUnlockIn)
}

CondWaitIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, McArg0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, McArg1, runtime.Arg(&*env, fp, 1))
    t.Store(mut *env.vs, McArg2, runtime.Arg(&*env, fp, 2))
    if ValidateConditionArg(env, t.Load(&*env.vs, McArg0)).IsNone() {
        return word.Exc
    }
    // Check [[CanBlock]] cleanly before inspecting/releasing lock state.
    if !RequireCanBlock(env, "Atomics.Condition.wait cannot block on agent with [[CanBlock]] false") {
        return word.Exc
    }
    lock_target := ExtractMutexForCondWait(env, t.Load(&*env.vs, McArg1)) else {
        return word.Exc
    }
    t.Store(mut *env.vs, McArg1, word.EncodeObjectUnchecked(lock_target.mutex_idx))
    parsed := ParseOptionalTimeoutMs(env, t.Load(&*env.vs, McArg2), false) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    has_to := parsed.has_timeout
    to_ns := parsed.timeout_ns
    cond_idx := word.RefIndex(t.Load(&*env.vs, McArg0))
    mutex_idx := word.RefIndex(t.Load(&*env.vs, McArg1))
    if env.realm.AtomicsHooks().cond_wait.IsSome() {
        st := env.realm.AtomicsHooks().InvokeCondWait(cond_idx, mutex_idx, has_to, to_ns)
        notified := MapHookStatus(env, st, "Atomics.Condition.wait failed") else {
            return if st == cx.AtomicsTerm { word.Term } else { word.Exc }
        }
        if !word.IsUndefined(t.Load(&*env.vs, McArg2)) {
            return word.BoxBool(notified)
        }
        return word.Undefined
    }
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Condition.wait requires cluster parking hook")
}

/// `Atomics.Condition.wait(cv, tokenOrMutex, timeoutMs)`.
export AtomicsConditionWait(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, McCells, CondWaitIn)
}

const WfCv: u64 = 0
const WfLock: u64 = 1
const WfPred: u64 = 2
const WfHasTo: u64 = 3
const WfStartHi: u64 = 4
const WfStartLo: u64 = 5
const WfTotalHi: u64 = 6
const WfTotalLo: u64 = 7
const WfCells: u64 = 8

CondWaitForIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, WfCv, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, WfLock, runtime.Arg(&*env, fp, 1))
    t.Store(mut *env.vs, WfPred, runtime.Arg(&*env, fp, 2))
    t.Store(mut *env.vs, WfHasTo, runtime.Arg(&*env, fp, 3))

    if ValidateConditionArg(env, t.Load(&*env.vs, WfCv)).IsNone() {
        return word.Exc
    }
    if !runtime.IsCallable(env, t.Load(&*env.vs, WfPred)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Condition.waitFor predicate is not a function")
    }
    if !RequireCanBlock(env, "Atomics.Condition.waitFor cannot block on agent with [[CanBlock]] false") {
        return word.Exc
    }
    if ExtractMutexForCondWait(env, t.Load(&*env.vs, WfLock)).IsNone() {
        return word.Exc
    }
    parsed := ParseOptionalTimeoutMs(env, t.Load(&*env.vs, WfHasTo), false) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    has_to_init := parsed.has_timeout
    total_ns: u64 = if has_to_init && parsed.timeout_ns > 0.0 { Cast[u64](parsed.timeout_ns) } else { 0 }
    t.Store(mut *env.vs, WfHasTo, word.BoxBool(has_to_init))
    PackU64ToTemps(env, t, WfStartHi, WfStartLo, native.MonotonicNowNs())
    PackU64ToTemps(env, t, WfTotalHi, WfTotalLo, total_ns)

    var no_args: [0]word.Value = []
    for {
        if runtime.TermPending(&*env) {
            return word.Term
        }
        res := runtime.CallFunction(env, t.Load(&*env.vs, WfPred), word.Undefined, no_args[..])
        if word.IsSentinel(res) {
            return res
        }
        done := runtime.ToBoolean(env, res)
        if word.IsSentinel(done) {
            return done
        }
        if done == word.True {
            return word.True
        }
        lock_target := ExtractMutexForCondWait(env, t.Load(&*env.vs, WfLock)) else {
            return word.Exc
        }
        mutex_idx := lock_target.mutex_idx
        has_to := t.Load(&*env.vs, WfHasTo) == word.True
        var rem_ns := 0.0
        if has_to {
            start := UnpackU64FromTemps(&*env, t, WfStartHi, WfStartLo)
            tot := UnpackU64FromTemps(&*env, t, WfTotalHi, WfTotalLo)
            elapsed := native.MonotonicNowNs() -% start
            if elapsed >= tot {
                return word.False
            }
            rem_ns = Cast[f64](tot -% elapsed)
        }
        if env.realm.AtomicsHooks().cond_wait.IsNone() {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Condition.waitFor requires cluster parking hook")
        }
        cond_idx := word.RefIndex(t.Load(&*env.vs, WfCv))
        st := env.realm.AtomicsHooks().InvokeCondWait(cond_idx, mutex_idx, has_to, rem_ns)
        notified := MapHookStatus(env, st, "Atomics.Condition.waitFor failed") else {
            return if st == cx.AtomicsTerm { word.Term } else { word.Exc }
        }
        if !notified {
            // Re-check predicate once after timeout before returning false.
            res2 := runtime.CallFunction(env, t.Load(&*env.vs, WfPred), word.Undefined, no_args[..])
            if word.IsSentinel(res2) {
                return res2
            }
            return runtime.ToBoolean(env, res2)
        }
    }
}

/// `Atomics.Condition.waitFor(cv, tokenOrMutex, predicate, timeoutMs)`.
export AtomicsConditionWaitFor(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 4, WfCells, CondWaitForIn)
}

CondNotifyIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, McArg0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, McArg1, runtime.Arg(&*env, fp, 1))
    if ValidateConditionArg(env, t.Load(&*env.vs, McArg0)).IsNone() {
        return word.Exc
    }
    count := ParseNotifyCount(env, t.Load(&*env.vs, McArg1)) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    cond_idx := word.RefIndex(t.Load(&*env.vs, McArg0))
    if env.realm.AtomicsHooks().cond_notify.IsSome() {
        res := env.realm.AtomicsHooks().InvokeCondNotify(cond_idx, count)
        if res.status == cx.AtomicsTerm {
            return word.Term
        }
        if res.status != cx.AtomicsOk {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Condition.notify failed")
        }
        return value.FromNumber(Cast[f64](res.woken))
    }
    // Single-agent / no-hook fallback: bump condition sequence word, 0 waiters woken.
    cur := env.s.c.LoadAlignedWordSeqCst(cond_idx, exotic.ConditionCellSize, exotic.OffConditionSeq)
    if cur.ok {
        _ = env.s.c.StoreAlignedWordSeqCst(cond_idx, exotic.ConditionCellSize, exotic.OffConditionSeq, cur.val +% 1)
    }
    return value.FromNumber(0.0)
}

/// `Atomics.Condition.notify(cv, count)`.
export AtomicsConditionNotify(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, McCells, CondNotifyIn)
}

// ---- Dynamic Installation onto `%Atomics%` (`experimental_structs` gated) ----

DefinePropWithAttrs(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, name: str, val_slot: u64, attrs: u8): vm.Error!void {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        fail OutOfMemory
    }
    key := prop.AtomPropertyKey(env.s.Cells(), atom)
    desc := runtime.DataDescriptor(t.Load(&*env.vs, val_slot), attrs)
    r := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), key, &desc)
    if word.IsSentinel(r) || r == word.False {
        fail vm.RangeError
    }
}

DefineSymPropWithAttrs(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, sym_id: u32, val_slot: u64, attrs: u8): vm.Error!void {
    if sym_id == 0 {
        return
    }
    key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), sym_id))
    desc := runtime.DataDescriptor(t.Load(&*env.vs, val_slot), attrs)
    r := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), key, &desc)
    if word.IsSentinel(r) || r == word.False {
        fail vm.RangeError
    }
}

DefineMethodNative(
    env: mut runtime.Env,
    t: &runtime.Temps,
    holder_slot: u64,
    tmp_slot: u64,
    fn_idx: u32,
    name: str,
    length: u32,
): vm.Error!void {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        fail OutOfMemory
    }
    fn_val := try runtime.NewBuiltinFunction(env, fn_idx, atom, length, false)
    t.Store(mut *env.vs, tmp_slot, fn_val)
    try DefinePropWithAttrs(env, t, holder_slot, name, tmp_slot, shape.AttrWritable | shape.AttrConfigurable)
}

/// Installs `Atomics.Mutex`, `Atomics.Condition`, and `%UnlockToken.prototype%` on `%Atomics%` when
/// `experimental_structs` is `true`.
/// Calling with `NativeFn` indexes resolved by `octavian` (`host.mk`) keeps `builtins/atomics` below `agents`.
export InstallMutexAndCondition(
    env: mut runtime.Env,
    fn_mutex_ctor: u32,
    fn_mutex_lock: u32,
    fn_mutex_try_lock: u32,
    fn_mutex_unlock: u32,
    fn_token_unlock: u32,
    fn_cond_ctor: u32,
    fn_cond_wait: u32,
    fn_cond_wait_for: u32,
    fn_cond_notify: u32,
): vm.Error!void {
    atomics_obj := env.realm.GetIntrinsic(realm.IntrinsicId.Atomics)
    if !word.IsObject(atomics_obj) {
        return
    }
    // Slots: 0=atomics, 1=ctor, 2=proto, 3=tmp
    t := runtime.ReserveTopWith(env, [atomics_obj, word.Undefined, word.Undefined, word.Undefined][..]) else {
        fail OutOfMemory
    }
    defer runtime.Release(env, t)

    // 1. %UnlockToken.prototype% (pinned on env.jobs so CreateUnlockToken inherits unlock & [Symbol.dispose]).
    tok_proto := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(tok_proto) {
        fail vm.RangeError
    }
    t.Store(mut *env.vs, 2, tok_proto)
    try DefineMethodNative(env, &t, 2, 3, fn_token_unlock, "unlock", 0)
    if env.names.dispose != 0 {
        disp_atom := env.s.InternBytes(env.atoms, b"[Symbol.dispose]") else {
            fail OutOfMemory
        }
        disp_fn := try runtime.NewBuiltinFunction(env, fn_token_unlock, disp_atom, 0, false)
        t.Store(mut *env.vs, 3, disp_fn)
        try DefineSymPropWithAttrs(env, &t, 2, env.names.dispose, 3, shape.AttrWritable | shape.AttrConfigurable)
    }
    tag_tok := object.AtomString(env, "Atomics.UnlockToken")
    if word.IsSentinel(tag_tok) {
        fail vm.RangeError
    }
    t.Store(mut *env.vs, 3, tag_tok)
    try DefineSymPropWithAttrs(env, &t, 2, env.names.to_string_tag, 3, shape.AttrConfigurable)
    tok_pin := runtime.PinJobRoot(env, t.Load(&*env.vs, 2)) else {
        fail OutOfMemory
    }
    env.realm.AtomicsHooksMut().unlock_token_proto_pin = tok_pin +% 1

    // 2. Atomics.Mutex + Atomics.Mutex.prototype + static methods (lock, lockIfAvailable, unlock).
    m_name := env.s.InternBytes(env.atoms, b"Mutex") else {
        fail OutOfMemory
    }
    m_ctor := try runtime.NewBuiltinFunction(env, fn_mutex_ctor, m_name, 0, true)
    t.Store(mut *env.vs, 1, m_ctor)
    m_proto := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(m_proto) {
        fail vm.RangeError
    }
    t.Store(mut *env.vs, 2, m_proto)
    try DefinePropWithAttrs(env, &t, 2, "constructor", 1, shape.AttrWritable | shape.AttrConfigurable)
    tag_m := object.AtomString(env, "Atomics.Mutex")
    if word.IsSentinel(tag_m) {
        fail vm.RangeError
    }
    t.Store(mut *env.vs, 3, tag_m)
    try DefineSymPropWithAttrs(env, &t, 2, env.names.to_string_tag, 3, shape.AttrConfigurable)
    try DefinePropWithAttrs(env, &t, 1, "prototype", 2, 0)
    try DefineMethodNative(env, &t, 1, 3, fn_mutex_lock, "lock", 1)
    try DefineMethodNative(env, &t, 1, 3, fn_mutex_try_lock, "lockIfAvailable", 1)
    try DefineMethodNative(env, &t, 1, 3, fn_mutex_unlock, "unlock", 1)
    try DefinePropWithAttrs(env, &t, 0, "Mutex", 1, shape.AttrWritable | shape.AttrConfigurable)

    // 3. Atomics.Condition + Atomics.Condition.prototype + static methods (wait, waitFor, notify).
    c_name := env.s.InternBytes(env.atoms, b"Condition") else {
        fail OutOfMemory
    }
    c_ctor := try runtime.NewBuiltinFunction(env, fn_cond_ctor, c_name, 0, true)
    t.Store(mut *env.vs, 1, c_ctor)
    c_proto := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(c_proto) {
        fail vm.RangeError
    }
    t.Store(mut *env.vs, 2, c_proto)
    try DefinePropWithAttrs(env, &t, 2, "constructor", 1, shape.AttrWritable | shape.AttrConfigurable)
    tag_c := object.AtomString(env, "Atomics.Condition")
    if word.IsSentinel(tag_c) {
        fail vm.RangeError
    }
    t.Store(mut *env.vs, 3, tag_c)
    try DefineSymPropWithAttrs(env, &t, 2, env.names.to_string_tag, 3, shape.AttrConfigurable)
    try DefinePropWithAttrs(env, &t, 1, "prototype", 2, 0)
    try DefineMethodNative(env, &t, 1, 3, fn_cond_wait, "wait", 2)
    try DefineMethodNative(env, &t, 1, 3, fn_cond_wait_for, "waitFor", 3)
    try DefineMethodNative(env, &t, 1, 3, fn_cond_notify, "notify", 2)
    try DefinePropWithAttrs(env, &t, 0, "Condition", 1, shape.AttrWritable | shape.AttrConfigurable)
}
