// Why: async module evaluation can outlive parsing, linking and the host
// call. Imports must wait for dependencies and preserve rejection identity.
// What: module evaluation continuations and dynamic import fulfillment.
// How: the linked record owns the completion promise and dependency count.
// Reactions capture only a verified function index, never graph scratch.

import oct_heap.word

const KindModuleReady: i32 = 42
const KindModuleFailed: i32 = 43
const KindModuleUnhandled: i32 = 44

// The first three slots hold an internal promise capability. The next
// three form PerformPromiseThen's source, fulfillment and rejection block.
const ModuleCap: u64 = 0
const ModuleSource: u64 = 3
const ModuleOnReady: u64 = 4
const ModuleOnError: u64 = 5
const ModulePayload: u64 = 6
const ModuleReactionSlots: u64 = 7

// An evaluation exception is part of a module's state, even if the
// exception was undefined. Subsequent imports of the cycle reuse it.
RememberModuleError(env: mut Env, pin: u64) {
    if RecordValue(&*env, pin, ModSlotStatus) == ModuleFailed {
        return
    }
    wait := RecordValue(&*env, pin, ModSlotCompletion)
    if word.IsObject(wait) {
        // An import issued by the body itself is already waiting.
        _ = RejectPromise(env, word.RefIndex(wait), env.s.agent_cx.pending)
    }
    _ = StoreModuleState(env, pin, ModSlotCompletion, env.s.agent_cx.pending)
    _ = StoreModuleState(env, pin, ModSlotStatus, ModuleFailed)
}

CachedModuleError(env: &Env, mr: word.Value): ?word.Value {
    root := CaptureListAtIn(env, word.RefIndex(mr), ModRecLen, ModSlotCycleRoot)
    if word.IsUndefined(root) {
        return none
    }
    pin := env.jobs.CachedModRecPin(Trunc[u32](UnboxU64Num(root))) else {
        return none
    }
    if RecordValue(env, pin, ModSlotStatus) != ModuleFailed {
        return none
    }
    return some(RecordValue(env, pin, ModSlotCompletion))
}

// Keep the abrupt completion on the active DFS path. Siblings later in
// the walk have only been instantiated and still need evaluation.
LinkGraph.AbortEvaluation(&self, env: mut Env, idx: int, thrown: bool): word.Value {
    failure := self.nodes.Items()[idx]
    if thrown {
        var pos := idx
        for pos != MissingNode {
            node := self.nodes.Items()[pos]
            RememberModuleError(env, node.record)
            pos = node.parent
        }
    }
    for j in self.order.Items() {
        entry := self.nodes.Items()[j]
        if entry.position >= failure.position && RecordValue(&*env, entry.record, ModSlotStatus) != ModuleFailed {
            ClearModIdCache(env, entry.id)
        }
    }
    return if thrown { word.Exc } else { word.Term }
}

// Source modules cache a record pin. JSON and synthetic modules can
// supply the namespace directly and are already evaluated.
ModuleCompletionById(env: mut Env, id: u32): word.Value {
    if id == 0 {
        return word.Undefined
    }
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    key := RealmCacheKey(&sc, "__modid_", id) else {
        return Fault(env, OutOfMemory)
    }
    cached := InternalRegGetBytes(env, key)
    if word.IsSentinel(cached) {
        return cached
    }
    if !word.IsInt32(cached) {
        return word.Undefined
    }
    mr := GetPinnedJobRoot(&*env, Trunc[u32](word.UnboxInt32(cached)))
    if !word.IsObject(mr) {
        return word.Undefined
    }
    root := CaptureListAtIn(&*env, word.RefIndex(mr), ModRecLen, ModSlotCycleRoot)
    if word.IsUndefined(root) {
        return word.Undefined
    }
    fn_idx := Trunc[u32](UnboxU64Num(root))
    pin := env.jobs.CachedModRecPin(fn_idx) else {
        return InternalIn(env)
    }
    if RecordValue(&*env, pin, ModSlotStatus) == ModuleFailed {
        env.s.agent_cx.pending = RecordValue(&*env, pin, ModSlotCompletion)
        env.jobs.mod_link_runtime_throw = true
        return word.Exc
    }
    // A recursive import can see the record before the body reaches
    // its first await. Create a capability only on that re-entrant path.
    if RecordValue(&*env, pin, ModSlotStatus) == ModuleLinked {
        return EnsureModulePromise(env, pin)
    }
    return RecordValue(&*env, pin, ModSlotCompletion)
}

EnsureModulePromise(env: mut Env, pin: u64): word.Value {
    prior := RecordValue(&*env, pin, ModSlotCompletion)
    if !word.IsUndefined(prior) {
        return prior
    }
    promise := NewPromiseValue(env, word.Undefined)
    if word.IsSentinel(promise) {
        return promise
    }
    if !StoreModuleState(env, pin, ModSlotCompletion, promise) {
        return InternalIn(env)
    }
    return RecordValue(&*env, pin, ModSlotCompletion)
}

/// Check a named entry module after the last microtask checkpoint.
/// An embedder with pending I/O can continue driving the event loop.
export ModulePending(env: mut Env, id: u32): ScriptError!bool {
    result := ModuleCompletionById(env, id)
    if result == word.Term { fail ScriptTerminated }
    if result == word.Exc { fail ScriptThrow(phase: Phase.Runtime) }
    return word.IsObject(result) && PromiseStateOf(env, word.RefIndex(result)) == PromisePending
}

ModuleNamespaceCompletion(env: mut Env, ns: word.Value): word.Value {
    if !word.IsObject(ns) || !IsModuleNamespaceObj(&*env, word.RefIndex(ns)) {
        return word.Undefined
    }
    hdr := env.s.bt.CellLoadValue(env.s.c, word.RefIndex(ns), ModNsCellBytes, OffModNsHeader)
    return ModuleCompletionById(env, Trunc[u32](hdr))
}

// ECMA-262 16.2.1.5.3 FinishLoadingImportedModule
// Return the requested namespace only after successful evaluation. Use
// the original capability so thenable exports are assimilated exactly once.
ResolveAsyncNamespace(env: mut Env, outer: &Temps, completion: word.Value): word.Value {
    init := [
        outer.Load(&*env.vs, 0), outer.Load(&*env.vs, 1), outer.Load(&*env.vs, 2),
        completion, word.Undefined, word.Undefined, outer.Load(&*env.vs, 3),
    ]
    t := ReserveTopWith(env, &init) else {
        return word.Exc
    }
    defer Release(env, t)
    thunk := NewPromiseFunction(env, KindValueThunk, 0, 2, &t, ModulePayload)
    if word.IsSentinel(thunk) {
        return thunk
    }
    t.Store(mut *env.vs, ModuleOnReady, thunk)
    return PerformPromiseThen(env, &t, ModuleSource, ModuleCap)
}

// Dependencies inside a cycle wait only for completed DFS descendants.
// An importer outside it waits for the entire component's root.
LinkGraph.Dependency(&self, env: mut Env, owner: LinkNode, target: int): word.Value {
    child := self.nodes.Items()[target]
    if child.record == NoBindingPin {
        return ModuleCompletionById(env, child.id)
    }
    if owner.component != child.component {
        return RecordValue(&*env, self.nodes.Items()[child.component].record, ModSlotCompletion)
    }
    if child.position >= owner.position {
        return word.Undefined
    }
    return RecordValue(&*env, child.record, ModSlotCompletion)
}

// Register reactions only on unfinished dependencies. Synchronous modules
// allocate no Promise or native continuation.
LinkGraph.WaitForImports(&self, env: mut Env, node: LinkNode): word.Value {
    var pending: u32 = 0
    for i in node.first_request..node.end_request {
        target := self.edges.Items()[i].target
        result := self.Dependency(env, node, target)
        if word.IsSentinel(result) {
            return result
        }
        if word.IsUndefined(result) {
            continue
        }
        st := WaitForModule(env, node, result, pending == 0)
        if word.IsSentinel(st) {
            return st
        }
        if st == word.True {
            pending += 1
        }
    }
    if pending == 0 {
        return word.True
    }
    if !StoreModuleState(env, node.record, ModSlotPending, BoxU64Num(u64(pending))) ||
        !StoreModuleState(env, node.record, ModSlotStatus, ModuleStarted) {
        return InternalIn(env)
    }
    return word.False
}

WaitForModule(env: mut Env, node: LinkNode, completion: word.Value, first: bool): word.Value {
    init := [
        word.Undefined, word.Undefined, word.Undefined, completion,
        word.Undefined, word.Undefined, BoxU64Num(u64(node.root)),
    ]
    t := ReserveTopWith(env, &init) else { return word.Exc }
    defer Release(env, t)
    if PromiseStateOf(env, TempIndex(&*env, &t, ModuleSource)) == PromiseFulfilled {
        return word.False
    }
    if first {
        promise := EnsureModulePromise(env, node.record)
        if word.IsSentinel(promise) {
            return promise
        }
    }
    on_ready := NewPromiseFunction(env, KindModuleReady, 1, 2, &t, ModulePayload)
    if word.IsSentinel(on_ready) {
        return on_ready
    }
    t.Store(mut *env.vs, ModuleOnReady, on_ready)
    on_error := NewPromiseFunction(env, KindModuleFailed, 1, 2, &t, ModulePayload)
    if word.IsSentinel(on_error) {
        return on_error
    }
    t.Store(mut *env.vs, ModuleOnError, on_error)
    st := PerformPromiseThen(env, &t, ModuleSource, ModuleCap)
    return if word.IsSentinel(st) { st } else { word.True }
}

// Every reaction consumes one dependency. The final fulfillment executes
// the body once. A rejection prevents all subsequent attempts to start it.
ModuleDependencySettled(env: mut Env, fp: u64, reject: bool): word.Value {
    fn_idx := Trunc[u32](UnboxU64Num(PromiseSlot(env, fp, 1)))
    return ResumeModule(env, fp, fn_idx, reject)
}

PendingModuleDependencies(env: &Env, pin: u64): u64 {
    return UnboxU64Num(RecordValue(env, pin, ModSlotPending))
}

ResumeModule(env: mut Env, fp: u64, fn_idx: u32, reject: bool): word.Value {
    pin := env.jobs.CachedModRecPin(fn_idx) else {
        return InternalIn(env)
    }
    if RecordValue(&*env, pin, ModSlotStatus) == ModuleFailed {
        return word.Undefined
    }
    t := ReserveTop(env, ModuleReactionSlots) else { return word.Exc }
    defer Release(env, t)
    t.Store(mut *env.vs, ModuleCap, RecordValue(&*env, pin, ModSlotCompletion))
    if PromiseStateOf(env, TempIndex(&*env, &t, ModuleCap)) != PromisePending {
        return word.Undefined
    }
    if reject {
        return CapReject(env, &t, ModuleCap, Arg(&*env, fp, 0))
    }
    pending := PendingModuleDependencies(&*env, pin)
    if pending == 0 {
        return word.Undefined
    }
    if !StoreModuleState(env, pin, ModSlotPending, BoxU64Num(pending - 1)) {
        return InternalIn(env)
    }
    if pending != 1 {
        return word.Undefined
    }
    result := RunModuleFrame(env, fn_idx, false) else err {
        st := ModuleLoadFailure(env, err)
        if st == word.Term {
            return st
        }
        reason := TakePending(env)
        return CapReject(env, &t, ModuleCap, reason)
    }
    t.Store(mut *env.vs, ModuleSource, result)
    if word.IsObject(result) && IsPromise(env, t.Load(&*env.vs, ModuleSource)) {
        linked := PerformPromiseThen(env, &t, ModuleSource, ModuleCap)
        return if word.IsSentinel(linked) { linked } else { word.Undefined }
    }
    return CapResolve(env, &t, ModuleCap, word.Undefined)
}

// A direct host entry reports an uncaught async error at its checkpoint.
// Dynamic import instead returns the rejection through its own capability.
StartModule(env: mut Env, fn_idx: u32, observe: bool): ScriptError!word.Value {
    var runner := DefaultScriptRunner()
    return try StartModuleWith(env, fn_idx, observe, mut runner)
}

StartModuleWith[R: ScriptRunner](env: mut Env, fn_idx: u32, observe: bool, runner: mut R): ScriptError!word.Value {
    pin := env.jobs.CachedModRecPin(fn_idx) else {
        _ = InternalIn(env)
        fail ScriptThrow(phase: Phase.Runtime)
    }
    status := RecordValue(&*env, pin, ModSlotStatus)
    if status == ModuleFailed {
        env.s.agent_cx.pending = RecordValue(&*env, pin, ModSlotCompletion)
        fail ScriptThrow(phase: Phase.Runtime)
    }
    if status == ModuleLinked {
        result := RunScriptFrameWith(env, fn_idx, true, false, runner) else err {
            match err {
                ScriptThrow(phase: _) { RememberModuleError(env, pin) }
                _ {}
            }
            fail err
        }
        completed := FinishModuleBody(env, pin, result)
        if completed == word.Term { fail ScriptTerminated }
        if completed == word.Exc { fail ScriptThrow(phase: Phase.Runtime) }
    }
    if word.IsUndefined(RecordValue(&*env, pin, ModSlotCompletion)) {
        return word.Undefined
    }
    if observe {
        st := ObserveModule(env, RecordValue(&*env, pin, ModSlotCompletion))
        if st == word.Term { fail ScriptTerminated }
        if st == word.Exc { fail ScriptThrow(phase: Phase.Runtime) }
    }
    return RecordValue(&*env, pin, ModSlotCompletion)
}

MarkModuleStarted(env: mut Env, pin: u64): word.Value {
    if !StoreModuleState(env, pin, ModSlotStatus, ModuleStarted) {
        return InternalIn(env)
    }
    return word.Undefined
}

// Publish the result of the first frame. Ordinarily an awaiting frame
// supplies its own promise and a synchronous frame needs no allocation.
FinishModuleBody(env: mut Env, pin: u64, result: word.Value): word.Value {
    if word.IsUndefined(result) && word.IsUndefined(RecordValue(&*env, pin, ModSlotCompletion)) {
        return MarkModuleStarted(env, pin)
    }
    init := [
        RecordValue(&*env, pin, ModSlotCompletion), word.Undefined, word.Undefined,
        result, word.Undefined, word.Undefined,
    ]
    t := ReserveTopWith(env, &init) else { return word.Exc }
    defer Release(env, t)
    st := MarkModuleStarted(env, pin)
    if word.IsSentinel(st) {
        return st
    }
    awaiting := IsPromise(env, t.Load(&*env.vs, ModuleSource))
    if word.IsUndefined(t.Load(&*env.vs, ModuleCap)) {
        if awaiting && !StoreModuleState(env, pin, ModSlotCompletion, t.Load(&*env.vs, ModuleSource)) {
            return InternalIn(env)
        }
        return word.Undefined
    }
    if awaiting {
        return PerformPromiseThen(env, &t, ModuleSource, ModuleCap)
    }
    return CapResolve(env, &t, ModuleCap, word.Undefined)
}

ObserveModule(env: mut Env, completion: word.Value): word.Value {
    init := [
        word.Undefined, word.Undefined, word.Undefined, completion,
        word.Undefined, word.Undefined,
    ]
    t := ReserveTopWith(env, &init) else { return word.Exc }
    defer Release(env, t)
    notify := NewPromiseFunction(env, KindModuleUnhandled, 1, 1, &t, 0)
    if word.IsSentinel(notify) {
        return notify
    }
    t.Store(mut *env.vs, ModuleOnError, notify)
    return PerformPromiseThen(env, &t, ModuleSource, ModuleCap)
}

ReportModuleRejection(env: mut Env, fp: u64): word.Value {
    init := [Arg(&*env, fp, 0)]
    t := ReserveTopWith(env, &init) else { return word.Exc }
    defer Release(env, t)
    job := NewPromiseFunction(env, KindThrower, 0, 2, &t, 0)
    if word.IsSentinel(job) {
        return job
    }
    return EnqueuePromiseJob(env, job)
}
