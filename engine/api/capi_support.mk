// Why: oct_capi needs safe Mk primitives on Engine and Inside without violating package layering or using unsafe.
// What: CapiKind* constants, CapiWatchSlot, CapiSlots, CapiWtf8Result, CapiStrView, thread helpers, and Inside methods for eval, calls, strings, errors, comparisons, symbols, BigInts, and conversions.
// How: exposes VM-stack-rooted CapiSlots, CapiWatchSlot deadline poking, and UTF-8/WTF-8/UTF-16 string codecs directly over octavian.

import oct_base.sync
import oct_exec.agents
import oct_exec.builtins.bigint
import oct_exec.runtime
import oct_heap.cx
import oct_heap.halo
import oct_heap.word
import obj_bigint = oct_object.bigint
import oct_object.realm
import oct_object.string
import oct_object.symbol
import oct_platform.native
import oct_platform.vm
import std.atomic
import stdrt = std.runtime
import std.time

/// Value kind tags matching `oct_kind` in `octavian.h`.
export const CapiValueUndefined: word.Value = word.Undefined
/// `oct_kind` tag for `undefined`.
export const CapiKindUndefined: i32 = 0
/// `oct_kind` tag for `null`.
export const CapiKindNull: i32 = 1
/// `oct_kind` tag for `boolean`.
export const CapiKindBoolean: i32 = 2
/// `oct_kind` tag for `number`.
export const CapiKindNumber: i32 = 3
/// `oct_kind` tag for `bigint`.
export const CapiKindBigInt: i32 = 4
/// `oct_kind` tag for `string`.
export const CapiKindString: i32 = 5
/// `oct_kind` tag for `symbol`.
export const CapiKindSymbol: i32 = 6
/// `oct_kind` tag for `object`.
export const CapiKindObject: i32 = 7
/// `oct_kind` tag for callable `function`.
export const CapiKindFunction: i32 = 8

/// Dedicated watchdog slot for a C API agent entered via `Cluster.EnterWithSlot`.
export view struct CapiWatchSlot {
    slot: agents.AgentSlot
    active_sig: atomic.Atomic[u64]
    hard_ns: atomic.Atomic[u64]
    soft_ns: atomic.Atomic[u64]
    hard_fired: atomic.Atomic[u32]
    stop: atomic.Atomic[u32]
    wake: stdrt.Waker
}

/// Creates an inactive CapiWatchSlot.
export CapiWatchSlot.New(): CapiWatchSlot {
    return CapiWatchSlot(
        slot: agents.AgentSlot.New(),
        active_sig: atomic.Atomic[u64].New(0),
        hard_ns: atomic.Atomic[u64].New(0),
        soft_ns: atomic.Atomic[u64].New(0),
        hard_fired: atomic.Atomic[u32].New(0),
        stop: atomic.Atomic[u32].New(0),
        wake: stdrt.Waker.New(),
    )
}

/// Returns the underlying `AgentSlot` for `Cluster.EnterWithSlot`.
export CapiWatchSlot.AgentSlot(&self): &agents.AgentSlot from self {
    return &self.slot
}

/// Arms active signifier and initial deadlines when an agent enters.
export CapiWatchSlot.Activate(&self, slot_gen: u64, hard_abs_ns: u64, soft_abs_ns: u64) {
    sig := agents.MakeSignifier(slot_gen, 0)
    // release; pairs with HardFired acquire load.
    self.hard_fired.Store(0, atomic.Release)
    // release; pairs with TakeCapiDue acquire load.
    self.hard_ns.Store(hard_abs_ns, atomic.Release)
    // release; pairs with TakeCapiDue acquire load.
    self.soft_ns.Store(soft_abs_ns, atomic.Release)
    // release; pairs with FireDeadlines acquire load.
    self.active_sig.Store(sig, atomic.Release)
    self.wake.Wake()
}

/// Updates armed deadlines (absolute monotonic ns, 0 for none) only while `expected_slot_gen` owns the slot.
export CapiWatchSlot.ArmDeadlines(&self, expected_slot_gen: u64, hard_abs_ns: u64, soft_abs_ns: u64): bool {
    if expected_slot_gen == 0 {
        return false
    }
    sig := agents.MakeSignifier(expected_slot_gen, 0)
    // acquire; pairs with Activate/Deactivate release stores.
    if self.active_sig.Load(atomic.Acquire) != sig {
        return false
    }
    count := self.slot.TryAcquireUser(sig) else {
        return false
    }
    defer count.Release()
    // acquire; pairs with Activate/Deactivate release stores.
    if self.active_sig.Load(atomic.Acquire) != sig {
        return false
    }
    // release; pairs with TakeCapiDue acquire load.
    self.hard_ns.Store(hard_abs_ns, atomic.Release)
    // release; pairs with TakeCapiDue acquire load.
    self.soft_ns.Store(soft_abs_ns, atomic.Release)
    self.wake.Wake()
    return true
}

/// Immediately fires termination interrupt on the agent owning `expected_slot_gen`.
export CapiWatchSlot.PokeTerm(&self, expected_slot_gen: u64): bool {
    if expected_slot_gen == 0 {
        return false
    }
    sig := agents.MakeSignifier(expected_slot_gen, 0)
    // acquire; pairs with Activate/Deactivate release stores.
    if self.active_sig.Load(atomic.Acquire) != sig {
        return false
    }
    count := self.slot.TryAcquireUser(sig) else {
        return false
    }
    defer count.Release()
    // acquire; pairs with Activate/Deactivate release stores.
    if self.active_sig.Load(atomic.Acquire) != sig {
        return false
    }
    // release; pairs with HardFired acquire load.
    self.hard_fired.Store(1, atomic.Release)
    // release; pairs with TakeCapiDue acquire load.
    self.hard_ns.Store(1, atomic.Release)
    var sy := sync.EngineSync.New()
    _ = self.slot.Gate().Poke(mut sy, sig, agents.InterruptTermBit)
    self.wake.Wake()
    return true
}

/// Immediately fires a host-interrupt bit (`HOST`) on the agent owning `expected_slot_gen`.
export CapiWatchSlot.PokeHost(&self, expected_slot_gen: u64): bool {
    if expected_slot_gen == 0 {
        return false
    }
    sig := agents.MakeSignifier(expected_slot_gen, 0)
    // acquire; pairs with Activate/Deactivate release stores.
    if self.active_sig.Load(atomic.Acquire) != sig {
        return false
    }
    count := self.slot.TryAcquireUser(sig) else {
        return false
    }
    defer count.Release()
    // acquire; pairs with Activate/Deactivate release stores.
    if self.active_sig.Load(atomic.Acquire) != sig {
        return false
    }
    var sy := sync.EngineSync.New()
    _ = self.slot.Gate().Poke(mut sy, sig, agents.InterruptHostBit)
    self.wake.Wake()
    return true
}

/// Returns true if the hard deadline fired for the current or just-exited agent.
export CapiWatchSlot.HardFired(&self): bool {
    // acquire; pairs with FireDeadlines release store.
    return self.hard_fired.Load(atomic.Acquire) != 0
}

/// Deactivates the slot on agent exit.
export CapiWatchSlot.Deactivate(&self) {
    // release; pairs with FireDeadlines acquire load.
    self.active_sig.Store(0, atomic.Release)
    // release; pairs with TakeCapiDue acquire load.
    self.hard_ns.Store(0, atomic.Release)
    // release; pairs with TakeCapiDue acquire load.
    self.soft_ns.Store(0, atomic.Release)
}

/// Signals the CAPI watchdog task to exit during `octavian.Run` teardown.
export CapiWatchSlot.RequestStop(&self) {
    // release; pairs with RunCapiWatchdog acquire load.
    self.stop.Store(1, atomic.Release)
    self.wake.Wake()
}

TakeCapiDue(w: &atomic.Atomic[u64], now_ns: u64): (fired: bool, left: ?u64) {
    // acquire; pairs with ArmDeadlines/Activate release stores.
    at := w.Load(atomic.Acquire)
    if at == 0 {
        return (fired: false, left: none)
    }
    if at > now_ns {
        return (fired: false, left: some(at))
    }
    // acq_rel; pairs with ArmDeadlines release stores so a concurrent re-arm is kept.
    cas := w.CompareExchange(at, 0, atomic.AcqRel, atomic.Acquire)
    if cas.ok {
        return (fired: true, left: none)
    }
    return (fired: false, left: if cas.value == 0 { none } else { some(cas.value) })
}

CapiWatchSlot.FireDeadlines(&self, now_ns: u64): ?u64 {
    // acquire; pairs with Activate/Deactivate release stores.
    sig := self.active_sig.Load(atomic.Acquire)
    if sig == 0 {
        return none
    }
    count := self.slot.TryAcquireUser(sig) else {
        return none
    }
    defer count.Release()

    soft := TakeCapiDue(&self.soft_ns, now_ns)
    hard := TakeCapiDue(&self.hard_ns, now_ns)
    if hard.fired {
        // release; pairs with HardFired acquire load.
        self.hard_fired.Store(1, atomic.Release)
        var sy := sync.EngineSync.New()
        _ = self.slot.Gate().Poke(mut sy, sig, agents.InterruptTermBit)
    }
    if soft.fired {
        var sy := sync.EngineSync.New()
        _ = self.slot.Gate().Poke(mut sy, sig, agents.InterruptSoftBit)
    }
    return agents.EarlierNs(soft.left, hard.left)
}

// Runs on the watchdog's dedicated carrier, sleeping until the next armed deadline or wakeup.
RunCapiWatchdog(io: Io, cw: &CapiWatchSlot) {
    for {
        // acquire; pairs with RequestStop release store.
        if cw.stop.Load(atomic.Acquire) != 0 {
            break
        }
        next := cw.FireDeadlines(native.MonotonicNowNs())
        // acquire; pairs with RequestStop release store.
        if cw.stop.Load(atomic.Acquire) != 0 {
            break
        }
        if dl := next {
            now := native.MonotonicNowNs()
            if dl <= now {
                continue
            }
            diff := dl -% now
            max_i64: u64 = 0x7FFF_FFFF_FFFF_FFFF
            dur_ns: i64 = if diff > max_i64 { Trunc[i64](max_i64) } else { Trunc[i64](diff) }
            var cancelled := false
            scope s := io.Scope() {
                s.CancelAfter(time.Nanos(dur_ns))
                cw.wake.Wait(io) else {
                    if !s.Expired() {
                        cancelled = true
                    }
                }
            }
            if cancelled {
                break
            }
        } else {
            cw.wake.Wait(io) else {
                break
            }
        }
    }
}

/// Returns the Arena bound to `self` for temporary Inside allocations.
export Inside.Arena(&self): &Arena from self {
    return self.a
}

/// Rooted C handle / global area slot reservation on the entered agent's VM stack.
export linear struct CapiSlots {
    inner: runtime.Temps
}

/// Reserves `n` VM-stack value slots scanned and rewritten by moving GC.
export Inside.ReserveCapiSlots(mut self, n: u64): ?CapiSlots {
    t := runtime.ReserveTop(mut self.env, n) else {
        return none
    }
    return some(CapiSlots(inner: t))
}

/// Releases a previously reserved `CapiSlots` frame.
export Inside.ReleaseCapiSlots(mut self, s: CapiSlots) {
    CapiSlots(inner) := s
    runtime.Release(mut self.env, inner)
}

/// Loads the value word at slot `i` from `self`'s VM stack (rewritten on GC).
export CapiSlots.Load(&self, w: &Inside, i: u64): word.Value {
    return self.inner.Load(&*w.env.vs, i)
}

/// Stores a value word into slot `i` of `self`'s VM stack.
export CapiSlots.Store(&self, w: mut Inside, i: u64, v: word.Value) {
    self.inner.Store(mut *w.env.vs, i, v)
}

/// Handle to a background foreign OS thread running the C API engine root task.
export type EngineThreadHandle = native.ForeignThread

/// Spawns the engine host thread running `entry(arg)` outside Mk carrier tasks (`oct_engine_main`).
export SpawnEngineThread(entry: fn(u64), arg: u64): EngineThreadHandle {
    return native.SpawnForeignThread(entry, arg)
}

JoinForeignThreadBlocking(ft: native.ForeignThread): native.ForeignThread {
    joined := native.JoinForeignThread(ft)
    return native.ForeignThread(ok: joined, handle: 0, os_err: ft.os_err)
}

/// Joins and closes a background engine thread off carriers via `runtime.Blocking`.
export JoinEngineThread(io: Io, t: EngineThreadHandle): bool {
    if !t.ok {
        return false
    }
    res := stdrt.Blocking[native.ForeignThread](io, t, JoinForeignThreadBlocking) else {
        return native.JoinForeignThread(t)
    }
    return res.ok
}

/// Runs `entry` on a dedicated OS thread via `std.runtime.Thread` and joins it cleanly without double-acquiring
/// `vm.TryAcquireEngine` (backing `BridgeEngineMain` while `octavian.Run` enforces the one-engine guard).
export RunEngineThread(io: Io, entry: fn(Io)) {
    j := stdrt.Thread(io, entry)
    JoinThread(j, io)
}

/// Returns true when `w` is a NaN-boxed reference (Object, String, Symbol, BigInt).
export IsWordRef(w: word.Value): bool {
    return word.IsReference(w)
}

/// Returns true when `w` is a String reference.
export IsWordString(w: word.Value): bool {
    return word.IsString(w)
}

/// Returns true when `w` is a valid V1 boxed double (finite, Inf or canonical quiet NaN).
export IsValidWordDouble(w: word.Value): bool {
    return word.IsValidBoxedDouble(w)
}

/// Maps an `EvalError` to its C ABI status code (1=THROWN, 2=TERMINATED, 9=UNSUPPORTED, 4=OUT_OF_MEMORY).
export EvalErrorToCapiStatus(e: EvalError): i32 {
    return match e {
        runtime.ScriptThrow(phase: _) { 1 }
        runtime.ScriptTerminated { 2 }
        runtime.ScriptRefused(why: _) { 9 }
        OutOfMemory { 4 }
    }
}

/// Returns true when an `EngineError` from `NewCluster` reflects invalid region/space sizing.
export IsClusterInvalidSizeError(e: EngineError): bool {
    return match e {
        vm.Misaligned { true }
        vm.RangeError { true }
        _ { false }
    }
}

/// Classifies `w` into a `CapiKind*` tag, checking `IsCallable` for objects.
export Inside.ValueKind(mut self, w: word.Value): i32 {
    if word.IsUndefined(w) {
        return CapiKindUndefined
    }
    if word.IsNull(w) {
        return CapiKindNull
    }
    if w == word.True || w == word.False {
        return CapiKindBoolean
    }
    if word.IsNumber(w) {
        return CapiKindNumber
    }
    if word.IsBigInt(w) {
        return CapiKindBigInt
    }
    if word.IsString(w) {
        return CapiKindString
    }
    if word.IsSymbol(w) {
        return CapiKindSymbol
    }
    if word.IsObject(w) {
        return if runtime.IsCallable(mut self.env, w) { CapiKindFunction } else { CapiKindObject }
    }
    return -1
}

/// Evaluates classic script `src` and clears any pending exception if terminated.
export Inside.EvalScript(mut self, name: str, src: str): EvalError!word.Value {
    var sc := self.a.Sub() else {
        fail OutOfMemory
    }
    defer sc.Free()
    res := runtime.ScriptEvaluation(mut self.env, &self.code, &sc, name, src) else err {
        match err {
            runtime.ScriptTerminated {
                self.env.s.agent_cx.pending = word.Undefined
            }
            _ {}
        }
        fail err
    }
    return res
}

/// Invokes JS callable `f` with `this_val` and `args`, mapping EXC/TERM to `EvalError`.
export Inside.CallValue(mut self, f: word.Value, this_val: word.Value, args: []word.Value): EvalError!word.Value {
    res := runtime.Call(mut self.env, f, this_val, args)
    if res == word.Exc {
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    if res == word.Term {
        self.env.s.agent_cx.pending = word.Undefined
        fail runtime.ScriptTerminated
    }
    return res
}

/// Result of creating a string from WTF-8 input bytes.
export enum CapiWtf8Result {
    Ok(val: word.Value)
    Invalid
    Oom
}

/// Result of viewing a JS string as UTF-8 bytes (`06`).
export enum CapiStrView {
    /// Direct borrow into a flat valid-UTF-8 cell inside the cage (zero-copy).
    Borrowed(bytes: []u8)
    /// Copied valid-UTF-8 buffer allocated in `copy_arena`.
    Copied(bytes: []u8)
}

PushReplacementUtf8(out: mut List[u8]): OutOfMemory!void {
    try out.Push(0xEF)
    try out.Push(0xBF)
    try out.Push(0xBD)
}

// Appends WTF-8/UTF-8 bytes of Unicode scalar value `cp` into `out`.
PushWtf8Cp(out: mut List[u8], cp: u32): OutOfMemory!void {
    if cp < 0x80 {
        try out.Push(Trunc[u8](cp))
    } else if cp < 0x800 {
        try out.Push(Trunc[u8](0xC0 | (cp >> 6)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else if cp < 0x10000 {
        try out.Push(Trunc[u8](0xE0 | (cp >> 12)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else {
        try out.Push(Trunc[u8](0xF0 | (cp >> 18)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 12) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    }
}

IsValidStrictUtf8(b: []u8): bool {
    var i := 0
    for i < b.Len() {
        b0 := b[i]
        if b0 < 0x80 {
            i += 1
        } else if b0 >= 0xC2 && b0 <= 0xDF {
            if i + 1 >= b.Len() || (b[i + 1] & 0xC0) != 0x80 {
                return false
            }
            i += 2
        } else if b0 >= 0xE0 && b0 <= 0xEF {
            if i + 2 >= b.Len() {
                return false
            }
            b1 := b[i + 1]
            b2 := b[i + 2]
            if (b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80 {
                return false
            }
            if (b0 == 0xE0 && b1 < 0xA0) || (b0 == 0xED && b1 >= 0xA0) {
                return false
            }
            i += 3
        } else if b0 >= 0xF0 && b0 <= 0xF4 {
            if i + 3 >= b.Len() {
                return false
            }
            b1 := b[i + 1]
            b2 := b[i + 2]
            b3 := b[i + 3]
            if (b1 & 0xC0) != 0x80 || (b2 & 0xC0) != 0x80 || (b3 & 0xC0) != 0x80 {
                return false
            }
            if (b0 == 0xF0 && b1 < 0x90) || (b0 == 0xF4 && b1 > 0x8F) {
                return false
            }
            i += 4
        } else {
            return false
        }
    }
    return true
}

/// Allocates a String from UTF-8 bytes, replacing invalid sequences and encoded surrogates with U+FFFD.
export Inside.NewStringUtf8(mut self, b: []u8): OutOfMemory!word.Value {
    if IsValidStrictUtf8(b) {
        idx := self.env.s.NewFlat(b) else {
            fail OutOfMemory
        }
        return word.EncodeStringUnchecked(idx)
    }
    var sc := try self.a.Sub()
    defer sc.Free()
    var out := List[u8].New(&sc)
    var i := 0
    for i < b.Len() {
        b0 := b[i]
        if b0 < 0x80 {
            try out.Push(b0)
            i += 1
        } else if b0 >= 0xC2 && b0 <= 0xDF {
            if i + 1 < b.Len() && (b[i + 1] & 0xC0) == 0x80 {
                try out.Push(b0)
                try out.Push(b[i + 1])
                i += 2
            } else {
                try PushReplacementUtf8(mut out)
                i += 1
            }
        } else if b0 >= 0xE0 && b0 <= 0xEF {
            if i + 1 < b.Len() && (b[i + 1] & 0xC0) == 0x80 && !(b0 == 0xE0 && b[i + 1] < 0xA0) && !(b0 == 0xED && b[i + 1] >= 0xA0) {
                if i + 2 < b.Len() && (b[i + 2] & 0xC0) == 0x80 {
                    try out.Push(b0)
                    try out.Push(b[i + 1])
                    try out.Push(b[i + 2])
                    i += 3
                } else {
                    try PushReplacementUtf8(mut out)
                    i += 2
                }
            } else {
                try PushReplacementUtf8(mut out)
                i += 1
            }
        } else if b0 >= 0xF0 && b0 <= 0xF4 {
            if i + 1 < b.Len() && (b[i + 1] & 0xC0) == 0x80 && !(b0 == 0xF0 && b[i + 1] < 0x90) && !(b0 == 0xF4 && b[i + 1] > 0x8F) {
                if i + 2 < b.Len() && (b[i + 2] & 0xC0) == 0x80 {
                    if i + 3 < b.Len() && (b[i + 3] & 0xC0) == 0x80 {
                        try out.Push(b0)
                        try out.Push(b[i + 1])
                        try out.Push(b[i + 2])
                        try out.Push(b[i + 3])
                        i += 4
                    } else {
                        try PushReplacementUtf8(mut out)
                        i += 3
                    }
                } else {
                    try PushReplacementUtf8(mut out)
                    i += 2
                }
            } else {
                try PushReplacementUtf8(mut out)
                i += 1
            }
        } else {
            try PushReplacementUtf8(mut out)
            i += 1
        }
    }
    idx := self.env.s.NewFlat(out.Items()) else {
        fail OutOfMemory
    }
    return word.EncodeStringUnchecked(idx)
}

/// Allocates a String from canonical WTF-8 bytes (preserving lone surrogates).
export Inside.NewStringWtf8(mut self, b: []u8): CapiWtf8Result {
    if !string.Valid(b) {
        return CapiWtf8Result.Invalid
    }
    idx := self.env.s.NewFlat(b) else {
        return CapiWtf8Result.Oom
    }
    return CapiWtf8Result.Ok(val: word.EncodeStringUnchecked(idx))
}

/// Allocates a String from UTF-16 code units (round-tripping lone surrogates via WTF-8).
export Inside.NewStringUtf16(mut self, units: []u16): OutOfMemory!word.Value {
    var sc := try self.a.Sub()
    defer sc.Free()
    var out := List[u8].New(&sc)
    var i := 0
    for i < units.Len() {
        u := u32(units[i])
        if u >= 0xD800 && u <= 0xDBFF && i + 1 < units.Len() {
            u2 := u32(units[i + 1])
            if u2 >= 0xDC00 && u2 <= 0xDFFF {
                cp := 0x10000 +% ((u -% 0xD800) << 10) +% (u2 -% 0xDC00)
                try PushWtf8Cp(mut out, cp)
                i += 2
                continue
            }
        }
        try PushWtf8Cp(mut out, u)
        i += 1
    }
    idx := self.env.s.NewFlat(out.Items()) else {
        fail OutOfMemory
    }
    return word.EncodeStringUnchecked(idx)
}

/// Returns the UTF-16 unit length of string `v`, or none if `v` is not a String.
export Inside.StringLength(&self, v: word.Value): ?u64 {
    if !word.IsString(v) {
        return none
    }
    return some(u64(self.env.s.Cells().Units(word.RefIndex(v))))
}

/// Returns a UTF-8 view of string `v` (`Borrowed` on flat valid UTF-8, `Copied` in `copy_arena` otherwise).
export Inside.StringViewBytes(&self, v: word.Value, copy_arena: &Arena): OutOfMemory!?CapiStrView from self, copy_arena {
    if !word.IsString(v) {
        return none
    }
    cl := self.env.s.Cells()
    s := cl.Resolve(word.RefIndex(v))
    utf8 := (cl.Flags(s.idx) & string.FlagUtf8) != 0
    if utf8 {
        if span := cl.SpanIn(s) {
            if b := cl.SpanBytes(span) {
                if IsValidStrictUtf8(b) {
                    return some(CapiStrView.Borrowed(bytes: b))
                }
            }
        }
    }
    n := Cast[int](cl.ByteLen(s.idx))
    out := try copy_arena.Slice[u8](n)
    var at := 0
    var leaves := string.NewLeaves(s.idx)
    for {
        span := leaves.Next(cl) else {
            break
        }
        k := Cast[int](span.len)
        cl.ReadBytes(span.idx, span.size, span.off, mut out[at..at + k])
        at += k
    }
    var i := 0
    for i + 2 < at {
        if out[i] == 0xED && out[i + 1] >= 0xA0 {
            out[i] = 0xEF
            out[i + 1] = 0xBF
            out[i + 2] = 0xBD
            i += 3
        } else {
            i += 1
        }
    }
    return some(CapiStrView.Copied(bytes: out[0..at]))
}

/// Copies up to `dst.Len` UTF-16 code units of `v` into `dst` and returns total UTF-16 units.
export Inside.StringCopyUtf16(&self, v: word.Value, dst: mut []u16): ?u64 {
    if !word.IsString(v) {
        return none
    }
    cl := self.env.s.Cells()
    idx := word.RefIndex(v)
    total := u64(cl.Units(idx))
    if dst.Len() == 0 {
        return some(total)
    }
    var wrote := 0
    var leaves := string.NewLeaves(idx)
    for wrote < dst.Len() {
        span := leaves.Next(cl) else {
            break
        }
        b := cl.SpanBytes(span) else {
            break
        }
        var p := string.Pos(byte: 0, odd: false)
        for Cast[int](p.byte) < b.Len() && wrote < dst.Len() {
            unit := string.UnitAt(b, p) else {
                break
            }
            dst[wrote] = unit
            wrote += 1
            p = string.Advance(b, p, 1)
        }
    }
    return some(total)
}

/// Invokes JS constructor `ctor` with `args` and optional `new_target` (`word.Undefined` defaults to `ctor`).
export Inside.ConstructValue(mut self, ctor: word.Value, args: []word.Value, new_target: word.Value): EvalError!word.Value {
    nt := if word.IsUndefined(new_target) { ctor } else { new_target }
    res := runtime.Construct(mut self.env, ctor, args, nt)
    if res == word.Exc {
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    if res == word.Term {
        self.env.s.agent_cx.pending = word.Undefined
        fail runtime.ScriptTerminated
    }
    return res
}

/// Sets `v` as the pending exception on `self` (`oct_throw`).
export Inside.SetPendingException(mut self, v: word.Value) {
    self.env.s.agent_cx.pending = v
}

/// Returns `true` when an unhandled exception is pending on `self` (`oct_exception_pending`).
export Inside.HasPendingException(&self): bool {
    return !word.IsUndefined(self.env.s.agent_cx.pending)
}

/// Allocates a native JS Error object of `kind` (`0=Error, 1=EvalError, 2=RangeError, 3=ReferenceError,
/// 4=SyntaxError, 5=TypeError, 6=URIError, 7=AggregateError`) with message `msg`.
export Inside.NewErrorValue(mut self, kind: u32, msg: []u8): EvalError!word.Value {
    if kind == 7 {
        ctor := self.env.realm.GetIntrinsic(realm.IntrinsicId.AggregateError)
        if !word.IsObject(ctor) {
            fail OutOfMemory
        }
        t := runtime.ReserveTopWith(mut self.env, [ctor, word.Undefined, word.Undefined][..]) else { fail OutOfMemory }
        defer runtime.Release(mut self.env, t)
        arr := try self.NewArrayValue(0)
        t.Store(mut *self.env.vs, 1, arr)
        msg_s := try self.NewStringUtf8(msg)
        t.Store(mut *self.env.vs, 2, msg_s)
        var args: [2]word.Value = [t.Load(&*self.env.vs, 1), t.Load(&*self.env.vs, 2)]
        return try self.ConstructValue(t.Load(&*self.env.vs, 0), args[..], t.Load(&*self.env.vs, 0))
    }
    ek := match kind {
        1 { runtime.ErrorKind.EvalError }
        2 { runtime.ErrorKind.RangeError }
        3 { runtime.ErrorKind.ReferenceError }
        4 { runtime.ErrorKind.SyntaxError }
        5 { runtime.ErrorKind.TypeError }
        6 { runtime.ErrorKind.UriError }
        _ { runtime.ErrorKind.Internal }
    }
    made := runtime.NewError(mut self.env, ek, msg) else { fail OutOfMemory }
    val := made else { fail OutOfMemory }
    return val
}

/// Formats a human-readable description of JS error/value `v` into `a` (`oct_error_message`).
export Inside.FormatErrorMessage(mut self, a: &Arena, v: word.Value): OutOfMemory!str from a {
    info := try self.Describe(a, v)
    if info.error_type.Len() == 0 {
        return info.message
    }
    if info.message.Len() == 0 {
        return info.error_type
    }
    return try a.Fmt("{t}: {m}", (t: info.error_type, m: info.message))
}

/// Performs ECMA-262 `SameValue(a, b)`.
export Inside.SameValueBool(mut self, a: word.Value, b: word.Value): OutOfMemory!bool {
    return try runtime.SameValue(mut *self.env.s, a, b)
}

CheckCapiSentinel(env: mut runtime.Env, v: word.Value): EvalError!word.Value {
    if v == word.Exc {
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    if v == word.Term {
        env.s.agent_cx.pending = word.Undefined
        fail runtime.ScriptTerminated
    }
    return v
}

/// Performs ECMA-262 `IsStrictlyEqual(a, b)`.
export Inside.StrictEqualsBool(mut self, a: word.Value, b: word.Value): EvalError!bool {
    r := try CheckCapiSentinel(mut self.env, runtime.IsStrictlyEqual(mut self.env, a, b))
    return r == word.True
}

/// Performs ECMA-262 `IsLooselyEqual(a, b)`.
export Inside.LooseEqualsBool(mut self, a: word.Value, b: word.Value): EvalError!bool {
    r := try CheckCapiSentinel(mut self.env, runtime.IsLooselyEqual(mut self.env, a, b))
    return r == word.True
}

/// Creates a new unique JS Symbol with optional description (`word.Undefined` for no description).
export Inside.NewSymbolValue(mut self, desc: word.Value): EvalError!word.Value {
    t := runtime.ReserveTopWith(mut self.env, [desc][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    var d_str: word.Value = word.Undefined
    if !word.IsUndefined(t.Load(&*self.env.vs, 0)) {
        d_str = try CheckCapiSentinel(mut self.env, runtime.ToString(mut self.env, t.Load(&*self.env.vs, 0)))
    }
    t.Store(mut *self.env.vs, 0, d_str)
    hg := self.env.hash_gen else { fail OutOfMemory }
    if ps := mut self.env.pinned_syms {
        sid := symbol.NewSymbol(mut *self.env.s, mut **ps, hg, t.Load(&*self.env.vs, 0)) else { fail OutOfMemory }
        return word.EncodeSymbolUnchecked(sid)
    }
    fail OutOfMemory
}

/// Creates a JS BigInt from sign (`< 0` negative, `>= 0` non-negative) and little-endian `limbs`.
export Inside.NewBigIntValue(mut self, sign: i32, limbs: []u64): EvalError!word.Value {
    var top := limbs.Len()
    for top > 0 && limbs[top - 1] == 0 {
        top -= 1
    }
    neg := sign < 0 && top > 0
    return try CheckCapiSentinel(mut self.env, bigint.NewBigIntWord(mut self.env, neg, limbs[0..top]))
}

/// Reads sign (`-1`, `0`, `1`) and copies up to `dst.Len` little-endian u64 limbs of BigInt `v`, returning total limb count.
export Inside.ReadBigIntValue(&self, v: word.Value, dst: mut []u64): ?(sign: i32, total_limbs: u64) {
    if !word.IsBigInt(v) {
        return none
    }
    idx := word.RefIndex(v)
    cells := obj_bigint.Cells(c: self.env.s.c, bt: &*self.env.s.bt)
    if !cells.IsBigInt(idx) {
        return none
    }
    n := cells.LimbCount(idx)
    neg := cells.IsNegative(idx)
    sign: i32 = if n == 0 { 0 } else if neg { -1 } else { 1 }
    copy_n := if Cast[u64](dst.Len()) < n { Cast[u64](dst.Len()) } else { n }
    var i: u64 = 0
    for i < copy_n {
        dst[Cast[int](i)] = cells.Limb(idx, n, i)
        i = i +% 1
    }
    return some((sign: sign, total_limbs: n))
}

/// ECMA-262 `ToString` conversion exposed for `oct_to_string`.
export Inside.ToStringVal(mut self, v: word.Value): EvalError!word.Value {
    return try CheckCapiSentinel(mut self.env, runtime.ToString(mut self.env, v))
}

/// ECMA-262 `ToNumber` conversion exposed for `oct_to_number`.
export Inside.ToNumberVal(mut self, v: word.Value): EvalError!word.Value {
    return try CheckCapiSentinel(mut self.env, runtime.ToNumber(mut self.env, v))
}

/// ECMA-262 `ToBigInt` conversion exposed for `oct_to_bigint`.
export Inside.ToBigIntVal(mut self, v: word.Value): EvalError!word.Value {
    return try CheckCapiSentinel(mut self.env, bigint.ToBigInt(mut self.env, v))
}

/// ECMA-262 `ToObject` conversion exposed for `oct_to_object`.
export Inside.ToObjectVal(mut self, v: word.Value): EvalError!word.Value {
    return try CheckCapiSentinel(mut self.env, runtime.ToObject(mut self.env, v))
}

/// ECMA-262 `ToPropertyKey` conversion exposed for `oct_to_property_key`.
export Inside.ToPropertyKeyVal(mut self, v: word.Value): EvalError!word.Value {
    pk := try CheckCapiSentinel(mut self.env, runtime.ToPropertyKey(mut self.env, v))
    if word.IsSymbol(pk) || word.IsString(pk) {
        return pk
    }
    return try CheckCapiSentinel(mut self.env, runtime.ToString(mut self.env, pk))
}

/// ECMA-262 `ToBoolean` conversion exposed for `oct_to_boolean`.
export Inside.ToBooleanVal(mut self, v: word.Value): bool {
    return runtime.ToBoolean(mut self.env, v) == word.True
}

// Exact ECMA-262 7.1.6 ToInt32 on IEEE-754 f64 using bit extraction (zero UB on out-of-range floats).
DoubleToInt32Exact(d: f64): i32 {
    bits := d.Bits()
    sign := (bits >> 63) != 0
    exp := Cast[i32]((bits >> 52) & 0x7FF) - 1023
    if exp < 0 || exp >= 84 {
        return 0
    }
    mant := (bits & 0x000F_FFFF_FFFF_FFFF) | 0x0010_0000_0000_0000
    var mag: u32 = 0
    if exp <= 52 {
        mag = Trunc[u32](mant >> Cast[u32](52 - exp))
    } else {
        mag = Trunc[u32](mant << Cast[u32](exp - 52))
    }
    res_u := if sign { 0 -% mag } else { mag }
    if res_u >= 0x8000_0000 {
        return Cast[i32](Cast[i64](res_u) - 0x1_0000_0000)
    }
    return Cast[i32](res_u)
}

/// Performs ECMA-262 `ToInt32(v)`.
export Inside.ToInt32Val(mut self, v: word.Value): EvalError!i32 {
    n := try CheckCapiSentinel(mut self.env, runtime.ToNumber(mut self.env, v))
    if word.IsInt32(n) {
        return word.UnboxInt32(n)
    }
    return DoubleToInt32Exact(word.UnboxDouble(n))
}

/// Triggers a safepoint GC (0=nursery, 1=full, 2=evacuate) on `self` (`oct_agent_gc`).
export Inside.TriggerGcKind(mut self, kind: u32): bool {
    if !self.env.pk.Pairs(&*self.env.s.agent_cx) || halo.Flagged(&*self.env.s.agent_cx) {
        return false
    }
    if kind == 0 {
        self.env.s.agent_cx.collect_due = 1
        runtime.Safepoint(mut self.env)
    } else if kind == 2 {
        saved := self.env.s.agent_cx.stress
        self.env.s.agent_cx.stress = saved | halo.StressEvacuateAll
        runtime.RequestFullCollection(&self.env)
        runtime.Safepoint(mut self.env)
        self.env.s.agent_cx.stress = saved
    } else {
        runtime.RequestFullCollection(&self.env)
        runtime.Safepoint(mut self.env)
    }
    _ = self.PollBufferFinalizers()
    return (self.env.s.agent_cx.flags & cx.FlagIntegrity) == 0
}
