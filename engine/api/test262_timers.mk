// Why: A timeout is a host task. Polling a settled Promise can starve real waitAsync inbox deliveries.
// What: One-shot callbacks and cancellation for asynchronous Test262 evaluations only.
// How: Pin callbacks until delivery or cancellation, park on the agent waker until the earliest deadline,
// and run one timer per turn with a complete microtask checkpoint before the next task.

import oct_exec.agents
import oct_exec.runtime
import oct_heap.word
import oct_object.elements
import oct_object.value
import oct_platform.vm

const NativeTest262SetTimeout: u32 = 51
const NativeTest262ClearTimeout: u32 = 52
const TimerArgumentsStart: u32 = 2
const TimerNanosPerMillis: u64 = 1_000_000
const TimerMaxDelayMs: f64 = 2_147_483_647.0
const TimerMaxId: u64 = 0x1f_ffff_ffff_ffff

InstallTest262Timers(env: mut runtime.Env): vm.Error!void {
    try DefineHostGlobal(env, "setTimeout", NativeTest262SetTimeout, 1)
    try DefineHostGlobal(env, "clearTimeout", NativeTest262ClearTimeout, 0)
}

// Keep a common no-argument timeout to one pin. Extra arguments are copied into
// a private, rooted array, so a getter on the callback or Array.prototype is never run.
TimerPayload(env: mut runtime.Env, fp: u64, argc: u32): word.Value {
    if argc == 0 {
        return runtime.Arg(&*env, fp, 0)
    }
    t := runtime.ReserveTopWith(env, &[word.Undefined]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    if !runtime.NewListIn(env, &t, 0) || !runtime.SetItemIn(env, &t, 0, 0, runtime.Arg(&*env, fp, 0)) {
        return word.Exc
    }
    for i in 0..argc {
        if !runtime.SetItemIn(env, &t, 0, i +% 1, runtime.Arg(&*env, fp, i +% TimerArgumentsStart)) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, 0)
}

HostTest262SetTimeout(env: mut runtime.Env, fp: u64): word.Value {
    if !runtime.IsCallable(env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "setTimeout requires a callable")
    }
    delay := runtime.ToNumber(env, runtime.Arg(&*env, fp, 1))
    if word.IsSentinel(delay) {
        return delay
    }
    ms := value.NumberValue(delay)
    ticks := if ms > 0.0 && ms <= TimerMaxDelayMs { Cast[u64](ms) } else { u64(0) }
    n := runtime.ArgCount(&*env, fp)
    argc := if n > TimerArgumentsStart { n -% TimerArgumentsStart } else { u32(0) }
    payload := TimerPayload(env, fp, argc)
    if word.IsSentinel(payload) {
        return payload
    }
    pin := runtime.PinJobRoot(env, payload) else {
        return runtime.InternalIn(env)
    }
    hooks := agents.SchedulerHooks.Default()
    deadline := hooks.now_fn(hooks.ctx) +% ticks *% TimerNanosPerMillis
    id := env.jobs.next_timer_id
    timer := runtime.HostTimer(id: id, deadline_ns: deadline, pin: pin, argc: argc)
    env.jobs.timers.Push(timer) else {
        runtime.UnpinJobRoot(env, pin)
        return runtime.InternalIn(env)
    }
    env.jobs.next_timer_id = if id >= TimerMaxId { u64(1) } else { id +% 1 }
    return value.FromNumber(Cast[f64](id))
}

HostTest262ClearTimeout(env: mut runtime.Env, fp: u64): word.Value {
    id := runtime.ToNumber(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(id) {
        return id
    }
    target := value.NumberValue(id)
    for i in 0..env.jobs.timers.Len() {
        if target == Cast[f64](env.jobs.timers.Items()[i].id) {
            cancelled := env.jobs.timers.Remove(i)
            runtime.UnpinJobRoot(env, cancelled.pin)
            break
        }
    }
    return word.Undefined
}

CancelTest262Timers(env: mut runtime.Env) {
    for env.jobs.timers.Len() > 0 {
        entry := env.jobs.timers.Pop() else { break }
        runtime.UnpinJobRoot(env, entry.pin)
    }
}

// The completion print is sticky after a checkpoint. An outstanding watchdog
// timer must not keep a completed test alive. Real inbox work still drains.
NextEvalTimer(w: &Inside): ?int {
    timers := w.env.jobs.timers.Items()
    if timers.Len() == 0 || w.env.out.Len() > 0 {
        return none
    }
    var next := 0
    for i in 1..timers.Len() {
        if timers[i].deadline_ns < timers[next].deadline_ns ||
            (timers[i].deadline_ns == timers[next].deadline_ns && timers[i].id < timers[next].id) {
            next = i
        }
    }
    return some(next)
}

NextEvalDeadline(w: &Inside): ?u64 {
    i := NextEvalTimer(w) else { return none }
    return some(w.env.jobs.timers.Items()[i].deadline_ns)
}

HasEvalWork(w: &Inside): bool {
    return w.env.jobs.HasPendingAsyncWork() || NextEvalTimer(w).IsSome()
}

CallTest262Timer(env: mut runtime.Env, entry: runtime.HostTimer): word.Value {
    defer runtime.UnpinJobRoot(env, entry.pin)
    if entry.argc == 0 {
        var empty: [0]word.Value = []
        return runtime.CallFunction(env, runtime.GetPinnedJobRoot(&*env, entry.pin), word.Undefined, &empty)
    }
    var sc := env.scratch.Sub() else { return runtime.InternalIn(env) }
    defer sc.Free()
    args := sc.Slice[word.Value](Cast[int](entry.argc)) else {
        return runtime.InternalIn(env)
    }
    // The private payload remains pinned until the call returns. Read it without
    // any allocation or script entry between these loads and the call frame.
    pinned := [runtime.GetPinnedJobRoot(&*env, entry.pin)]
    t := runtime.ReserveTopWith(env, &pinned) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    var heap := runtime.HeapOf(mut *env.s)
    payload := word.RefIndex(t.Load(&*env.vs, 0))
    for i in 0..entry.argc {
        args[Cast[int](i)] = elements.GetElement(&heap, payload, i +% 1) else {
            return runtime.InternalIn(env)
        }
    }
    callback := elements.GetElement(&heap, payload, 0) else {
        return runtime.InternalIn(env)
    }
    return runtime.CallFunction(env, callback, word.Undefined, args[..])
}

RunEvalTurn(w: mut Inside): EvalError!void {
    if i := NextEvalTimer(&*w) {
        hooks := agents.SchedulerHooks.Default()
        if w.env.jobs.timers.Items()[i].deadline_ns <= hooks.now_fn(hooks.ctx) {
            entry := w.env.jobs.timers.Remove(i)
            result := CallTest262Timer(mut w.env, entry)
            if result == word.Exc {
                fail runtime.ScriptThrow(phase: Phase.Runtime)
            }
            if result == word.Term {
                fail runtime.ScriptTerminated
            }
        }
    }
    try w.MicrotaskCheckpoint()
}
