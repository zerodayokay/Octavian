// Why: Test262 scripts require the $262 global host harness object, secondary realm creation, and scriptArgs.
// What: Test262 host natives ($262.{global, evalScript, detachArrayBuffer, gc, createRealm, IsHTMLDDA, AbstractModuleSource}) and Inside.SetScriptArgs.
// How: binds realm-scoped native captures onto $262 and installs $262.agent bindings when shared_memory is enabled.

import oct_exec.builtins.buffer
import oct_exec.runtime
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_platform.vm

// HostNatives indices appended after existing 0..38 (never renumber 0..38!).
const NativeDetachArrayBuffer: u32 = 39
const NativeCreateRealm: u32 = 40
const NativeIsHtmlDda: u32 = 41
const NativeEvalScriptRealm: u32 = 42
const NativeTest262AgentStart: u32 = 43
const NativeTest262AgentBroadcast: u32 = 44
const NativeTest262AgentReceiveBroadcast: u32 = 45
const NativeTest262AgentReport: u32 = 46
const NativeTest262AgentGetReport: u32 = 47
const NativeTest262AgentLeaving: u32 = 48
const NativeTest262AgentSleep: u32 = 49
const NativeTest262AgentMonotonicNow: u32 = 50

// `$262.detachArrayBuffer(ab)` (ECMA-262 25.1.3.5 DetachArrayBuffer).
HostDetachArrayBuffer(env: mut runtime.Env, fp: u64): word.Value {
    v := runtime.Arg(&*env, fp, 0)
    if !buffer.IsArrayBufferObj(&*env, v) || buffer.IsSharedArrayBufferObj(&*env, v) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "detachArrayBuffer expects a non-shared ArrayBuffer")
    }
    if !buffer.DetachArrayBuffer(env, word.RefIndex(v)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "detachArrayBuffer failed")
    }
    return word.Undefined
}

// `$262.IsHTMLDDA(...)` (INTERPRETING.md): callable [[IsHTMLDDA]] object returning `null`.
HostIsHtmlDda(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.Null
}

// Allocates a callable `[[IsHTMLDDA]]` function object in the active realm (typeof === "undefined", === null).
AllocTest262HtmlDda(env: mut runtime.Env): vm.Error!word.Value {
    t_root := runtime.ReserveTop(env, 1) else { fail OutOfMemory }
    defer runtime.Release(env, t_root)
    name := try Atom(env, "IsHTMLDDA")
    proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto)
    root := try env.ss.GetOrCreateRootShape(
        env.agent,
        shape.MakeRootShapeKey(
            cell.InstanceMethodFunction,
            proto,
            2,
            Trunc[u8](closure.FunctionInternalWords(0)),
            env.realm.Subspace(),
            0,
        ).WithHtmlDda(),
    )
    with_length := try env.ss.AddDataProperty(root, env.names.length, shape.AttrConfigurable)
    sid := try env.ss.AddDataProperty(with_length, env.names.name, shape.AttrConfigurable)
    rec := env.ss.GetShape(sid)
    words := u32(rec.internal_words)
    size := closure.FunctionCellSize(0, u32(rec.inline_cap))
    var h := runtime.HeapOf(mut *env.s)
    var no_caps: [0]word.Value = []
    f := try closure.NewFunction(mut h, sid, &rec, env.natives.Index(HostNative(NativeIsHtmlDda)), word.Undefined, no_caps[..])
    fv := word.EncodeObject(f) else { fail vm.RangeError }
    t_root.Store(mut *env.vs, 0, fv)
    if !h.InitValue(word.RefIndex(t_root.Load(&*env.vs, 0)), size, cell.InlineSlotOffset(words, 0), word.BoxInt32(0)) {
        fail vm.RangeError
    }
    if !h.InitValue(word.RefIndex(t_root.Load(&*env.vs, 0)), size, cell.InlineSlotOffset(words, 1), word.EncodeStringUnchecked(name)) {
        fail vm.RangeError
    }
    return t_root.Load(&*env.vs, 0)
}

// `$262.evalScript(source)` bound to the owning realm captured in capture slot 0.
HostEvalScriptRealm(env: mut runtime.Env, fp: u64): word.Value {
    sc := env.script else {
        return runtime.InternalIn(env)
    }
    arg0 := runtime.Arg(&*env, fp, 0)
    t := runtime.ReserveTopWith(env, [arg0][..]) else {
        return runtime.InternalIn(env)
    }
    defer runtime.Release(env, t)

    if !word.IsString(t.Load(&*env.vs, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "evalScript expects a string")
    }
    // Determine target realm id from callee capture slot 0 (defaults to active realm).
    var target_rid := env.realm.Id()
    callee := runtime.CalleeArg(&*env, fp)
    if word.IsObject(callee) {
        idx := word.RefIndex(callee)
        fn_size := closure.FunctionCellSize(1, 2)
        cap0 := env.s.bt.CellLoadValue(env.s.c, idx, fn_size, closure.CaptureOffset(0))
        if word.IsInt32(cap0) {
            raw_rid := word.UnboxInt32(cap0)
            if raw_rid > 0 {
                target_rid = Cast[u32](raw_rid)
            }
        }
    }

    prev_rid := env.realm.Id()
    var switched := false
    if target_rid != prev_rid && env.realm.HasRealm(target_rid) {
        if prev := env.realm.SwitchActiveRealm(target_rid) {
            _ = prev
            runtime.EnterRealm(mut *env.s.agent_cx, &*env.realm)
            runtime.SyncEnvGlobalObject(env)
            switched = true
        }
    }
    defer {
        if switched {
            _ = env.realm.SwitchActiveRealm(prev_rid)
            runtime.EnterRealm(mut *env.s.agent_cx, &*env.realm)
            runtime.SyncEnvGlobalObject(env)
        }
    }

    text := CopyText(env, sc.a, t.Load(&*env.vs, 0)) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid or unexpected token")
    }

    return runtime.ScriptEvaluation(env, &sc.code, sc.a, "evalScript", text) else err {
        match err {
            OutOfMemory { runtime.InternalIn(env) }
            runtime.ScriptTerminated { word.Term }
            runtime.ScriptRefused(why: _) { runtime.InternalIn(env) }
            _ { word.Exc }
        }
    }
}

// Creates a new secondary ECMAScript realm in `env`, installs full builtins/intrinsics on it, and returns its realm id.
CreateSecondaryRealmOnEnv(env: mut runtime.Env): vm.Error!u32 {
    if env.realm.Subspace() == 0 {
        runtime.AttachPrimaryRealm(env)
    }
    sec_id := env.realm.CreateSecondaryRealm(
        env.ss,
        env.agent,
        realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto),
        env.s.secret,
    ) else { fail OutOfMemory }

    prev_id := env.realm.SwitchActiveRealm(sec_id) else { fail OutOfMemory }
    runtime.EnterRealm(mut *env.s.agent_cx, &*env.realm)
    runtime.SyncEnvGlobalObject(env)
    defer {
        _ = env.realm.SwitchActiveRealm(prev_id)
        runtime.EnterRealm(mut *env.s.agent_cx, &*env.realm)
        runtime.SyncEnvGlobalObject(env)
    }

    if install_fn := env.realm.InstallFn() {
        wk: [15]u32 = [
            env.names.async_iterator,
            env.names.has_instance,
            env.names.is_concat_spreadable,
            env.names.iterator,
            env.names.match_,
            env.names.match_all,
            env.names.replace,
            env.names.search,
            env.names.species,
            env.names.split,
            env.names.to_primitive,
            env.names.to_string_tag,
            env.names.unscopables,
            env.names.dispose,
            env.names.async_dispose,
        ]
        var ictx := realm.RealmInstallCtx(
            s: mut *env.s,
            ss: env.ss,
            atoms: env.atoms,
            types: env.types,
            natives_base: env.natives.Index(0),
            length_atom: env.names.length,
            name_atom: env.names.name,
            well_known: wk,
        )
        install_fn(mut ictx, mut *env.realm) else {
            fail OutOfMemory
        }
    }
    runtime.SyncEnvGlobalObject(env)
    return sec_id
}

// `$262.createRealm` (INTERPRETING.md): creates a fresh ECMAScript realm, installs `print` + full `$262`
// on its global object, and returns the new realm's `$262` object.
HostCreateRealm(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    sec_id := CreateSecondaryRealmOnEnv(env) else {
        return runtime.InternalIn(env)
    }
    prev_id := env.realm.SwitchActiveRealm(sec_id) else {
        return runtime.InternalIn(env)
    }
    runtime.EnterRealm(mut *env.s.agent_cx, &*env.realm)
    runtime.SyncEnvGlobalObject(env)

    t := runtime.ReserveTop(env, 1) else {
        _ = env.realm.SwitchActiveRealm(prev_id)
        runtime.EnterRealm(mut *env.s.agent_cx, &*env.realm)
        runtime.SyncEnvGlobalObject(env)
        return runtime.InternalIn(env)
    }
    defer {
        runtime.Release(env, t)
        _ = env.realm.SwitchActiveRealm(prev_id)
        runtime.EnterRealm(mut *env.s.agent_cx, &*env.realm)
        runtime.SyncEnvGlobalObject(env)
    }

    DefineHostGlobal(env, "print", NativePrint, 1) else {
        return runtime.InternalIn(env)
    }
    obj262 := InstallTest262Object(env, sec_id) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, 0, obj262)
    return t.Load(&*env.vs, 0)
}

// Installs the `$262.agent` object with all host methods onto `$262` (`t[0]`).
InstallTest262AgentObj(env: mut runtime.Env, t: &runtime.Temps): vm.Error!void {
    ag := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(ag) {
        fail vm.RangeError
    }
    ta := runtime.ReserveTopWith(env, [ag][..]) else {
        fail vm.RangeError
    }
    defer runtime.Release(env, ta)
    try DefineHostOn(env, &ta, "start", NativeTest262AgentStart, 1)
    try DefineHostOn(env, &ta, "broadcast", NativeTest262AgentBroadcast, 2)
    try DefineHostOn(env, &ta, "receiveBroadcast", NativeTest262AgentReceiveBroadcast, 1)
    try DefineHostOn(env, &ta, "report", NativeTest262AgentReport, 1)
    try DefineHostOn(env, &ta, "getReport", NativeTest262AgentGetReport, 0)
    try DefineHostOn(env, &ta, "leaving", NativeTest262AgentLeaving, 0)
    try DefineHostOn(env, &ta, "sleep", NativeTest262AgentSleep, 1)
    try DefineHostOn(env, &ta, "monotonicNow", NativeTest262AgentMonotonicNow, 0)
    ag_atom := try Atom(env, "agent")
    try DefineOn(env, t.Load(&*env.vs, 0), ag_atom, ta.Load(&*env.vs, 0))
}

// Builds and defines `$262` on the current realm (`realm_id`) and returns the rooted `$262` object word.
InstallTest262Object(env: mut runtime.Env, realm_id: u32): vm.Error!word.Value {
    host := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(host) {
        fail vm.RangeError
    }
    t := runtime.ReserveTopWith(env, [host, word.Undefined][..]) else {
        fail vm.RangeError
    }
    defer runtime.Release(env, t)

    // `evalScript`: realm-bound captured function so `other.evalScript(...)` always evaluates in `other`'s realm!
    es_atom := try Atom(env, "evalScript")
    var rid_caps: [1]word.Value = [word.BoxInt32(Cast[i32](realm_id))]
    es_fn := try NewCapturedHostFunction(env, NativeEvalScriptRealm, es_atom, 1, false, rid_caps[..])
    t.Store(mut *env.vs, 1, es_fn)
    try DefineOn(env, t.Load(&*env.vs, 0), es_atom, t.Load(&*env.vs, 1))

    try DefineHostOn(env, &t, "gc", NativeGc, 0)
    try DefineHostOn(env, &t, "detachArrayBuffer", NativeDetachArrayBuffer, 1)
    try DefineHostOn(env, &t, "createRealm", NativeCreateRealm, 0)

    // `global`: the realm's real `globalThis` object.
    g_obj := runtime.EnsureGlobalObject(env)
    if word.IsSentinel(g_obj) {
        fail vm.RangeError
    }
    t.Store(mut *env.vs, 1, g_obj)
    global_atom := try Atom(env, "global")
    try DefineOn(env, t.Load(&*env.vs, 0), global_atom, t.Load(&*env.vs, 1))

    // `IsHTMLDDA`: callable [[IsHTMLDDA]] object returning `null`.
    dda := try AllocTest262HtmlDda(env)
    t.Store(mut *env.vs, 1, dda)
    dda_atom := try Atom(env, "IsHTMLDDA")
    try DefineOn(env, t.Load(&*env.vs, 0), dda_atom, t.Load(&*env.vs, 1))

    // `agent`: full Test262 multi-agent object.
    try InstallTest262AgentObj(env, &t)

    name := try Atom(env, "$262")
    try DefineGlobal(env, name, t.Load(&*env.vs, 0))
    return t.Load(&*env.vs, 0)
}

/// Defines global `scriptArgs` as a JS Array of UTF-8 Strings forwarded from CLI positional arguments.
export Inside.SetScriptArgs(mut self, args: []str): EvalError!void {
    arr := runtime.NewArrayIn(mut self.env)
    if arr == word.Term {
        fail runtime.ScriptTerminated
    }
    if word.IsSentinel(arr) {
        fail OutOfMemory
    }
    t := runtime.ReserveTopWith(mut self.env, [arr, word.Undefined][..]) else {
        fail OutOfMemory
    }
    defer runtime.Release(mut self.env, t)
    for i in 0..args.Len() {
        s_idx := self.env.s.NewFlat(args[i].AsBytes()) else { fail OutOfMemory }
        t.Store(mut *self.env.vs, 1, word.EncodeStringUnchecked(s_idx))
        var h := runtime.HeapOf(mut *self.env.s)
        _ = exotic.ArraySetIndex(
            mut h,
            word.RefIndex(t.Load(&*self.env.vs, 0)),
            Trunc[u32](Cast[u64](i)),
            t.Load(&*self.env.vs, 1),
            true,
        ) else { fail OutOfMemory }
    }
    atom := self.env.s.InternBytes(self.env.atoms, "scriptArgs".AsBytes()) else { fail OutOfMemory }
    DefineGlobal(mut self.env, atom, t.Load(&*self.env.vs, 0)) else { fail OutOfMemory }
}
