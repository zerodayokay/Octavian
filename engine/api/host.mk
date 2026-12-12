// Why: entered realms need core host natives (print, $262, Atomics, native-class, agent) and dynamic host-function tables.
// What: HostNatives, HostFnTable, InstallHost, Inside.{CaptureTest262Print, Test262Completion, DefineGlobalValue, DefineHostFunction, DefineSyncHostFunction}.
// How: registers HostNatives at cluster entry and uses a lazily grown HostFnTable to support arbitrary numbers of dynamically bound host functions.

import oct_exec.builtins.atomics
import oct_exec.builtins.install
import oct_exec.builtins.table
import oct_exec.runtime
import oct_heap.halo
import oct_heap.roots
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm
import std.simd

// OCT: built-in host natives (`print`, `$262`) use runtime.NativeFn until bound host wrappers are used.

/// The host's native functions, registered after the builtins' (enter.mk): function entry
/// `natives.Index(HostNative(i))` calls HostNatives[i].
export const HostNatives: [53]runtime.NativeFn = [
    HostPrint,
    HostEvalScript,
    HostGc,
    HostTest262Print,
    HostOctAgentsSpawn,
    HostOctAgentsPost,
    HostOctAgentsCall,
    HostOctAgentsTerminate,
    HostOctAgentsClosedGet,
    HostOctAgentsSelfClose,
    HostOctAgentsSelfOnmessageGet,
    HostOctAgentsSelfOnmessageSet,
    HostOctAgentsHardwareConcurrency,
    HostOctAgentsIsShared,
    HostOctAgentsShare,
    HostOctAgentsIsolated,
    HostOctAgentsScope,
    HostOctAgentsScopeRun,
    HostOctAgentsCallAsyncResolve,
    HostOctAgentsCallAsyncReject,
    HostOctAgentsScopeThenResolve,
    HostOctAgentsScopeThenReject,
    HostOctAgentsScopeRunDone,
    HostAtomicsMutexCtor,
    HostAtomicsMutexLock,
    HostAtomicsMutexLockIfAvailable,
    HostAtomicsMutexUnlock,
    HostAtomicsUnlockTokenUnlock,
    HostAtomicsConditionCtor,
    HostAtomicsConditionWait,
    HostAtomicsConditionWaitFor,
    HostAtomicsConditionNotify,
    HostAtomicsWait,
    HostAtomicsNotify,
    HostAtomicsWaitAsync,
    HostAtomicsPause,
    HostDynamicNative,
    HostBrandSlotGet,
    HostBrandSlotSet,
    HostDetachArrayBuffer,
    HostCreateRealm,
    HostIsHtmlDda,
    HostEvalScriptRealm,
    HostTest262AgentStart,
    HostTest262AgentBroadcast,
    HostTest262AgentReceiveBroadcast,
    HostTest262AgentReport,
    HostTest262AgentGetReport,
    HostTest262AgentLeaving,
    HostTest262AgentSleep,
    HostTest262AgentMonotonicNow,
    HostTest262SetTimeout,
    HostTest262ClearTimeout,
]

// HostNatives' indexes, offset in the cluster's native table by HostNative.
const NativePrint: u32 = 0
const NativeEvalScript: u32 = 1
const NativeGc: u32 = 2
const NativeTest262Print: u32 = 3
const NativeDynamicHost: u32 = 36
const NativeBrandSlotGet: u32 = 37
const NativeBrandSlotSet: u32 = 38

// `print(...args)`: the String of each argument (ToString), separated by spaces, then a newline, appended to
// the agent's output (`Env.out`), which `octavian` writes to standard output after each evaluation.
HostPrint(env: mut runtime.Env, fp: u64): word.Value {
    n := runtime.ArgCount(&*env, fp)
    for i in 0..n {
        if i > 0 && !Put(env, 0x20) {
            return runtime.InternalIn(env)
        }
        s := runtime.ToString(env, runtime.Arg(&*env, fp, i))
        if word.IsSentinel(s) {
            return s
        }
        if !PutString(env, s) {
            return runtime.InternalIn(env)
        }
    }
    if !Put(env, 0x0A) {
        return runtime.InternalIn(env)
    }
    return word.Undefined
}

const Test262Success: u8 = 1
const Test262Failure: u8 = 2
const Test262FailurePrefix: []u8 = b"Test262:AsyncTestFailure:"

/// Opts this fresh realm's `print` into test262 async completion capture, instead of collecting ordinary output.
export Inside.CaptureTest262Print(mut self): vm.Error!void {
    try DefineHostGlobal(mut self.env, "print", NativeTest262Print, 1)
}

/// The async print result after CaptureTest262Print. A failure is sticky and counts as completion.
export Inside.Test262Completion(&self, a: &Arena): OutOfMemory!(done: bool, failure: ?str) from a {
    out := self.env.out.Items()
    if out.Len() == 0 {
        return (done: false, failure: none)
    }
    if out[0] == Test262Failure {
        message := str.From(out[1..]) else { "invalid UTF-8 in $DONE failure" }
        return (done: true, failure: some(try a.Dup(message)))
    }
    return (done: out[0] == Test262Success, failure: none)
}

// Capture at the call boundary, before print coercion or joining can manufacture a marker.
HostTest262Print(env: mut runtime.Env, fp: u64): word.Value {
    n := runtime.ArgCount(&*env, fp)
    for i in 0..n {
        arg := runtime.Arg(&*env, fp, i)
        if n == 1 && word.IsString(arg) {
            CaptureTest262String(env, arg) else { return runtime.InternalIn(env) }
            return word.Undefined
        }
        // Even though the worker discards ordinary output, its conversions can run JS or throw.
        s := runtime.ToString(env, arg)
        if word.IsSentinel(s) {
            return s
        }
    }
    return word.Undefined
}

CaptureTest262String(env: mut runtime.Env, s: word.Value): vm.Error!void {
    if env.out.Len() > 0 && env.out.Items()[0] == Test262Failure {
        return
    }
    flat := try env.s.Flatten(word.RefIndex(s))
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else { fail vm.RangeError }
    bytes := cl.SpanBytes(span) else { fail vm.RangeError }
    if env.out.Len() == 0 && simd.Equal(bytes, b"Test262:AsyncTestComplete") {
        try env.out.Push(Test262Success)
        return
    }
    prefix := Test262FailurePrefix
    if bytes.Len() >= prefix.Len() && simd.Equal(bytes[..prefix.Len()], prefix) {
        try StoreTest262Failure(env, flat)
    }
}

// Use the host string view's UTF-8 conversion so a lone JS surrogate cannot erase the rest of the diagnostic.
StoreTest262Failure(env: mut runtime.Env, flat: u32): vm.Error!void {
    cells := string.Cells(c: env.s.c, bt: &*env.s.bt)
    heap := roots.Heap.New(mut *env.s.agent_cx, env.pk) else { fail vm.RangeError }
    text := try string.View(roots.MakeRef[roots.StrTag](&heap, flat), cells, env.scratch)
    if text.Len() < Test262FailurePrefix.Len() {
        fail vm.RangeError
    }
    message := text.AsBytes()[Test262FailurePrefix.Len()..]
    // Output-list operations cannot collect the JS heap.
    out := mut *env.out
    out.Clear()
    try out.Push(Test262Failure)
    for b in message {
        try out.Push(b)
    }
}

// Appends byte `b` to the agent's output; false when memory ran out.
Put(env: mut runtime.Env, b: u8): bool {
    env.out.Push(b) else {
        return false
    }
    return true
}

// Appends String `s`'s WTF-8 bytes to the agent's output; false when memory ran out.
PutString(env: mut runtime.Env, s: word.Value): bool {
    flat := env.s.Flatten(word.RefIndex(s)) else {
        return false
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return false
    }
    bytes := cl.SpanBytes(span) else {
        return false
    }
    for b in bytes {
        env.out.Push(b) else {
            return false
        }
    }
    return true
}

// `$262.evalScript(source)` (INTERPRETING.md): evaluates `source` as a classic script in the current realm,
// returning the completion value or propagating the throw.
HostEvalScript(env: mut runtime.Env, fp: u64): word.Value {
    sc := env.script else {
        return runtime.InternalIn(env)
    }
    v := runtime.Arg(&*env, fp, 0)
    if !word.IsString(v) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "evalScript expects a string")
    }
    return runtime.EvalScriptString(env, &sc.code, v)
}

// String `v`'s text as UTF-8 in `a`; none when it holds a lone surrogate or memory ran out.
CopyText(env: mut runtime.Env, a: &Arena, v: word.Value): ?str from a {
    flat := env.s.Flatten(word.RefIndex(v)) else {
        return none
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return none
    }
    var buf := a.Slice[u8](Cast[int](span.len)) else {
        return none
    }
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[..])
    t := str.From(buf[..]) else {
        return none
    }
    return some(t)
}

// `$262.gc`: request a full collection at the next frame-loop safepoint.
HostGc(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    runtime.RequestFullCollection(&*env)
    return word.Undefined
}

// A host function's property attributes: writable and configurable, not enumerable (ECMA-262 clause 17's default).
const HostAttrs: u8 = shape.AttrWritable | shape.AttrConfigurable

/// Installs the host's functions into the environment's realm: `print` and `$262` (with `evalScript`, `gc` and
/// `global`) as properties of its global object, each function a builtin function object naming `natives`' entry
/// (natives made by RegisterNatives over HostNatives).
/// OCT: `$262.global` is undefined until the global object is a heap cell.
export InstallHost(env: mut runtime.Env): vm.Error!void {
    try DefineHostGlobal(env, "print", NativePrint, 1)
    _ = try InstallTest262Object(env, env.realm.Id())
    try InstallAtomicsWaitHost(env)
    if env.jobs.ExperimentalStructs() {
        try atomics.InstallMutexAndCondition(
            env,
            HostNative(23),
            HostNative(24),
            HostNative(25),
            HostNative(26),
            HostNative(27),
            HostNative(28),
            HostNative(29),
            HostNative(30),
            HostNative(31),
        )
    }
}

// The cluster's native number of HostNatives[i]: the host's follow the builtin table's.
HostNative(i: u32): u32 {
    return Trunc[u32](Cast[u64](install.Natives.Len())) +% i
}

// The builtin function object of host native `i`, named by atom `name`, with `length` `length`, not a constructor.
HostFunction(env: mut runtime.Env, i: u32, name: u32, length: u32): vm.Error!word.Value {
    return try runtime.NewBuiltinFunction(env, env.natives.Index(HostNative(i)), name, length, false)
}

// Defines global `name` as host native `i`'s function object: the atom first, the function last, so no value word
// waits across an allocation.
DefineHostGlobal(env: mut runtime.Env, name: str, i: u32, length: u32): vm.Error!void {
    atom := try Atom(env, name)
    try DefineGlobal(env, atom, try HostFunction(env, i, atom, length))
}

// Defines `name` as host native `i`'s function object on the object in temporary 0 of `t`, read after the function is
// made.
DefineHostOn(env: mut runtime.Env, t: &runtime.Temps, name: str, i: u32, length: u32): vm.Error!void {
    atom := try Atom(env, name)
    f := try HostFunction(env, i, atom, length)
    try DefineOn(env, t.Load(&*env.vs, 0), atom, f)
}

// The agent's atom of `name`.
Atom(env: mut runtime.Env, name: str): vm.Error!u32 {
    return env.s.InternBytes(env.atoms, name.AsBytes()) else {
        fail OutOfMemory
    }
}

// Defines global property `name` (an atom) with value `v` (ECMA-262 9.3.3 SetDefaultGlobalBindings' attributes for a
// host function) on the realm's global object.
DefineGlobal(env: mut runtime.Env, name: u32, v: word.Value): vm.Error!void {
    young := halo.NamesNursery(&*env.s.bt, v)
    made := try env.realm.DefineGlobalProperty(name, v, HostAttrs, 0, 0)
    cell_ref := made else {
        fail vm.RangeError
    }
    if young {
        env.trusted_rem.Add(runtime.RangeGlobalDict, cell_ref.slot)
    }
}

// Defines data property `name` (an atom) with value `v` on object `o`.
DefineOn(env: mut runtime.Env, o: word.Value, name: u32, v: word.Value): vm.Error!void {
    if word.IsSentinel(runtime.GenericDefineNamed(env, o, name, v)) {
        fail vm.RangeError
    }
}

/// Defines global property `name` on this agent's global object with value `val`.
export Inside.DefineGlobalValue(mut self, name: str, val: word.Value): vm.Error!void {
    t := runtime.ReserveTopWith(mut self.env, &[val]) else {
        fail OutOfMemory
    }
    defer runtime.Release(mut self.env, t)
    atom := try Atom(mut self.env, name)
    try DefineGlobal(mut self.env, atom, t.Load(&*self.env.vs, 0))
}

/// Number of builtin natives preceding `HostNatives`.
HostNativeBase(): u32 {
    return Trunc[u32](Cast[u64](install.Natives.Len()))
}

const HostFnTableMax: u32 = 65536
const HostFnTableInit: u32 = 64

NoOpHostNative(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.Undefined
}

const EmptyHostFnBinding: HostFnBinding = HostFnBinding(
    name_bytes: [0; 64],
    name_len: 0,
    arity: 0,
    blocking: false,
    may_throw: false,
    may_collect: false,
    may_run_script: false,
    fast_ok: false,
    arg_guards: 0,
    slow: NoOpHostNative,
    fast_call: none,
    blocking_work: none,
)

/// Dynamic, lazily-committed host-function binding table without a fixed cap.
/// Supports up to `65,536` bound host functions per cluster with zero OS commits when empty (`0` unsafe).
export linear struct HostFnTable {
    tbl: ?vm.TrustedTable[HostFnBinding]
    len: u32
}

/// Creates an empty `HostFnTable` (zero OS allocations until first `Push`).
export HostFnTable.New(): HostFnTable {
    return HostFnTable(tbl: none, len: 0)
}

/// Releases the backing `TrustedTable`, if allocated.
export HostFnTable.Close(self) {
    HostFnTable(tbl, len: _) := self
    if t := tbl {
        t.Release()
    }
}

/// Returns the number of registered host functions.
export HostFnTable.Len(&self): u32 {
    return self.len
}

/// Appends `binding`, lazily allocating and growing the backing `TrustedTable` up to `65,536` entries.
export HostFnTable.Push(mut self, binding: HostFnBinding): bool {
    if self.len >= HostFnTableMax {
        return false
    }
    var has_tbl := false
    if t_chk := &self.tbl {
        _ = t_chk
        has_tbl = true
    }
    if !has_tbl {
        fresh := vm.TrustedTable[HostFnBinding].New(HostFnTableMax, HostFnTableInit, EmptyHostFnBinding) else {
            return false
        }
        var opt_new: ?vm.TrustedTable[HostFnBinding] = some(fresh)
        Swap(mut self.tbl, mut opt_new)
        if prev := opt_new {
            prev.Release()
        }
    }
    if t := &self.tbl {
        if self.len >= t.CommittedLen() {
            _ = t.GrowZeroed() else { return false }
        }
        if !t.Set(self.len, binding) {
            return false
        }
        self.len = self.len +% 1
        return true
    }
    return false
}

/// Reads the registered `HostFnBinding` at `idx`, or `none` if out of bounds.
export HostFnTable.Get(&self, idx: u32): ?HostFnBinding {
    if idx >= self.len {
        return none
    }
    if t := &self.tbl {
        return some(t.Get(idx))
    }
    return none
}

// The installer and fast path share the same generated native numbering.
// A missing intrinsic must fail the build rather than bind a different function.
const ViewLengthOrdinal = table.NativeOrdinalOfGetter(realm.IntrinsicId.TypedArrayProto, "length").Must() fuel 4_000_000
const ViewByteLengthOrdinal = table.NativeOrdinalOfGetter(realm.IntrinsicId.TypedArrayProto, "byteLength").Must() fuel 4_000_000
const ViewByteOffsetOrdinal = table.NativeOrdinalOfGetter(realm.IntrinsicId.TypedArrayProto, "byteOffset").Must() fuel 4_000_000
const ViewBufferOrdinal = table.NativeOrdinalOfGetter(realm.IntrinsicId.TypedArrayProto, "buffer").Must() fuel 4_000_000

/// Registers cluster `BrandSlot` native indices and `fast_ok` host metadata onto `jobs`.
RegisterHostJobMeta(jobs: mut runtime.JobQueue, natives: runtime.NativeTable, host_fns: &HostFnTable) {
    jobs.view_getters = some(runtime.ViewGetters(
        length: natives.Index(ViewLengthOrdinal),
        byte_length: natives.Index(ViewByteLengthOrdinal),
        byte_offset: natives.Index(ViewByteOffsetOrdinal),
        buffer: natives.Index(ViewBufferOrdinal),
    ))
    jobs.SetBrandSlotNatives(
        natives.Index(HostNative(NativeBrandSlotGet)),
        natives.Index(HostNative(NativeBrandSlotSet)),
    )
    n := host_fns.Len()
    var native_idx := Trunc[u32](HostNatives.Len())
    var i: u32 = 0
    for i < n {
        if hb := host_fns.Get(i) {
            if hb.fast_ok && !hb.blocking && !hb.may_collect && !hb.may_run_script {
                if fast_fn := hb.fast_call {
                    var flags: u8 = 0
                    if hb.may_throw {
                        flags = flags | runtime.HostFastFlagMayThrow
                    }
                    _ = jobs.RegisterHostFast(runtime.HostFastMeta(
                        fn_index: natives.Index(HostNative(native_idx)),
                        arity: Trunc[u8](hb.arity),
                        flags: flags,
                        arg_guards: hb.arg_guards,
                        fast_fn: fast_fn,
                    ))
                }
            }
            native_idx = native_idx +% 1
        }
        i = i +% 1
    }
}

/// Installs cluster-registered bound host functions (`HostFnBinding`) onto `env`'s global object.
InstallClusterHostBindings(env: mut runtime.Env, host_fns: &HostFnTable): vm.Error!void {
    n := host_fns.Len()
    var native_idx := Trunc[u32](HostNatives.Len())
    var i: u32 = 0
    for i < n {
        if hb := host_fns.Get(i) {
            var len := Cast[int](hb.name_len)
            if len > 64 {
                len = 64
            }
            name := str.From(hb.name_bytes[0..len]) else { "" }
            if name.Len() > 0 {
                try DefineHostGlobal(env, name, native_idx, hb.arity)
            }
            native_idx = native_idx +% 1
        }
        i = i +% 1
    }
}

// Creates a built-in function object backed by host native `host_native_idx` with inline capture values.
NewCapturedHostFunction(
    env: mut runtime.Env,
    host_native_idx: u32,
    name: u32,
    length: u32,
    constructor: bool,
    captures: []word.Value,
): vm.Error!word.Value {
    t_root := runtime.ReserveTop(env, 1) else { fail OutOfMemory }
    defer runtime.Release(env, t_root)
    k := Trunc[u32](captures.Len())
    t := if constructor { cell.InstanceFunction } else { cell.InstanceMethodFunction }
    proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto)
    root := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, proto, 2, Trunc[u8](closure.FunctionInternalWords(k)), env.realm.Subspace(), 0))
    with_length := try env.ss.AddDataProperty(root, env.names.length, shape.AttrConfigurable)
    sid := try env.ss.AddDataProperty(with_length, env.names.name, shape.AttrConfigurable)
    rec := env.ss.GetShape(sid)
    words := u32(rec.internal_words)
    size := closure.FunctionCellSize(k, u32(rec.inline_cap))
    var h := runtime.HeapOf(mut *env.s)
    f := try closure.NewFunction(mut h, sid, &rec, env.natives.Index(HostNative(host_native_idx)), word.Undefined, captures)
    fv := word.EncodeObject(f) else {
        fail vm.RangeError
    }
    t_root.Store(mut *env.vs, 0, fv)
    if !closure.InitFunctionRealm(mut h, word.RefIndex(t_root.Load(&*env.vs, 0)), size, k, env.realm.Id()) {
        fail vm.RangeError
    }
    if !h.InitValue(word.RefIndex(t_root.Load(&*env.vs, 0)), size, cell.InlineSlotOffset(words, 0), word.BoxInt32(Cast[i32](length))) {
        fail vm.RangeError
    }
    if !h.InitValue(word.RefIndex(t_root.Load(&*env.vs, 0)), size, cell.InlineSlotOffset(words, 1), word.EncodeStringUnchecked(name)) {
        fail vm.RangeError
    }
    return t_root.Load(&*env.vs, 0)
}

// Dispatches a dynamically registered host function or native-class constructor/method via capture slot 0.
HostDynamicNative(env: mut runtime.Env, fp: u64): word.Value {
    callee := runtime.CalleeArg(&*env, fp)
    if !word.IsObject(callee) {
        return runtime.InternalIn(env)
    }
    idx := word.RefIndex(callee)
    fn_size := closure.FunctionCellSize(1, 2)
    cap0 := env.s.bt.CellLoadValue(env.s.c, idx, fn_size, closure.CaptureOffset(0))
    if !word.IsInt32(cap0) {
        return runtime.InternalIn(env)
    }
    raw_id := word.UnboxInt32(cap0)
    if raw_id < 0 {
        return runtime.InternalIn(env)
    }
    target := env.jobs.DynamicNative(Cast[u32](raw_id)) else {
        return runtime.InternalIn(env)
    }
    return target(env, fp)
}

/// Registers and defines a bound host function dynamically inside an entered agent (zero fixed cap).
export Inside.DefineHostFunction(mut self, name: str, binding: HostFnBinding): vm.Error!void {
    dyn_id := self.env.jobs.RegisterDynamicNative(binding.slow) else {
        fail OutOfMemory
    }
    atom := try Atom(mut self.env, name)
    var caps: [1]word.Value = [word.BoxInt32(Cast[i32](dyn_id))]
    f := try NewCapturedHostFunction(mut self.env, NativeDynamicHost, atom, binding.arity, false, &caps)
    t := runtime.ReserveTopWith(mut self.env, &[f]) else {
        fail OutOfMemory
    }
    defer runtime.Release(mut self.env, t)
    try DefineGlobal(mut self.env, atom, t.Load(&*self.env.vs, 0))
}

/// Registers and defines a synchronous `SyncHostFnBinding` dynamically on this agent's global object.
export Inside.DefineSyncHostFunction(mut self, binding: SyncHostFnBinding): vm.Error!void {
    try self.DefineHostFunction(binding.desc.name, binding.ToBinding())
}
