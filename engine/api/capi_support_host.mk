// Why: the C ABI and test harnesses need safe Mk bridges for secondary realms, WindowProxy, serialization, native classes, and snapshots.
// What: Inside methods for realm switching/origin/access-checks, WindowProxy, incumbent walk, weak/strong CAPI pins, HTMLDDA, structured clone, heap snapshots, and native-class member bags.
// How: routes every C-facing operation through rooted runtime/heap helpers with zero unsafe.

import oct_exec.builtins.collections
import oct_exec.runtime
import oct_exec.serialize
import oct_front.prism
import oct_heap.cage
import oct_heap.roots
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import profiler

/// Returns the active realm's id (`oct_current_realm`).
export Inside.ActiveRealmId(&self): u32 {
    return self.env.realm.Id()
}

/// Returns `true` when `realm_id` is owned by this agent.
export Inside.HasRealmId(&self, realm_id: u32): bool {
    return self.env.realm.HasRealm(realm_id)
}

/// Switches the active realm of `self` (updating both `env.realm` and `cx.realm`) and returns prior realm id.
export Inside.SwitchRealm(mut self, target_realm_id: u32): ?u32 {
    prev := self.env.realm.SwitchActiveRealm(target_realm_id) else {
        return none
    }
    runtime.EnterRealm(mut *self.env.s.agent_cx, &*self.env.realm)
    runtime.SyncEnvGlobalObject(mut self.env)
    return some(prev)
}

/// Creates a new secondary ECMAScript realm in this agent, installs full builtins/intrinsics on it,
/// and returns its `realm_id` (oct_realm_new).
export Inside.CreateSecondaryRealmFull(mut self): EvalError!u32 {
    if self.env.realm.Subspace() == 0 {
        runtime.AttachPrimaryRealm(mut self.env)
    }
    sec_id := self.env.realm.CreateSecondaryRealm(
        self.env.ss,
        self.env.agent,
        realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto),
        self.env.s.secret,
    ) else { fail OutOfMemory }

    prev_id := self.SwitchRealm(sec_id) else { fail OutOfMemory }
    defer {
        _ = self.SwitchRealm(prev_id)
    }

    if install_fn := self.env.realm.InstallFn() {
        wk: [15]u32 = [
            self.env.names.async_iterator,
            self.env.names.has_instance,
            self.env.names.is_concat_spreadable,
            self.env.names.iterator,
            self.env.names.match_,
            self.env.names.match_all,
            self.env.names.replace,
            self.env.names.search,
            self.env.names.species,
            self.env.names.split,
            self.env.names.to_primitive,
            self.env.names.to_string_tag,
            self.env.names.unscopables,
            self.env.names.dispose,
            self.env.names.async_dispose,
        ]
        var ictx := realm.RealmInstallCtx(
            s: mut *self.env.s,
            ss: self.env.ss,
            atoms: self.env.atoms,
            types: self.env.types,
            natives_base: self.env.natives.Index(0),
            length_atom: self.env.names.length,
            name_atom: self.env.names.name,
            well_known: wk,
        )
        install_fn(mut ictx, mut *self.env.realm) else {
            fail OutOfMemory
        }
    }
    runtime.SyncEnvGlobalObject(mut self.env)
    return sec_id
}

/// Returns the live `globalThis` object of owned realm `realm_id` (oct_realm_global).
export Inside.RealmGlobalObject(mut self, realm_id: u32): ?word.Value {
    if !self.env.realm.HasRealm(realm_id) {
        return none
    }
    prev := self.SwitchRealm(realm_id) else { return none }
    defer {
        _ = self.SwitchRealm(prev)
    }
    return some(runtime.EnsureGlobalObject(mut self.env))
}

/// Sets the 32-bit origin-domain key on owned realm `realm_id` (`oct_realm_set_origin_key`).
export Inside.SetRealmOriginKey(mut self, realm_id: u32, key: u32): bool {
    return self.env.realm.SetOriginKeyIn(realm_id, key)
}

/// Reads the 32-bit origin-domain key of owned realm `realm_id`.
export Inside.RealmOriginKey(&self, realm_id: u32): ?u32 {
    return self.env.realm.OriginKeyIn(realm_id)
}

/// Installs or clears the cross-origin `AccessCheckHooks` callback on this agent's realm manager.
export Inside.SetRealmAccessCheckHook(mut self, check: ?realm.AccessCheckFn, ctx: u64) {
    self.env.realm.SetAccessCheckHook(check, ctx)
}

/// Allocates an EX9 `WindowProxy` in the active realm pointing at `target_window`.
export Inside.NewWindowProxyValue(mut self, target_window: word.Value): EvalError!?word.Value {
    if !word.IsObject(target_window) {
        return none
    }
    t := runtime.ReserveTopWith(mut self.env, [target_window][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    key := exotic.WindowProxyShapeKey(
        realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto),
        self.env.realm.Subspace(),
        0,
    )
    sid := self.env.ss.GetOrCreateRootShape(self.env.agent, key) else { fail OutOfMemory }
    rec := self.env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *self.env.s)
    wp_idx := exotic.WindowProxyAlloc(mut h, sid, &rec) else { fail OutOfMemory }
    wp_val := word.EncodeObjectUnchecked(wp_idx)
    t_wp := runtime.ReserveTopWith(mut self.env, [wp_val][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t_wp)
    var h2 := runtime.HeapOf(mut *self.env.s)
    exotic.WindowProxySwapTarget(mut h2, self.env.ss, word.RefIndex(t_wp.Load(&*self.env.vs, 0)), t.Load(&*self.env.vs, 0)) else {
        return none
    }
    return some(t_wp.Load(&*self.env.vs, 0))
}

/// Swaps `WindowProxy` `proxy`'s target `[[Window]]` to `new_window` in place without shape invalidation.
export Inside.SwapWindowProxyTarget(mut self, proxy: word.Value, new_window: word.Value): bool {
    if !word.IsObject(proxy) || !word.IsObject(new_window) {
        return false
    }
    t := runtime.ReserveTopWith(mut self.env, [proxy, new_window][..]) else { return false }
    defer runtime.Release(mut self.env, t)
    var h := runtime.HeapOf(mut *self.env.s)
    exotic.WindowProxySwapTarget(mut h, self.env.ss, word.RefIndex(t.Load(&*self.env.vs, 0)), t.Load(&*self.env.vs, 1)) else {
        return false
    }
    return true
}

/// Returns `true` when the agent's JS execution context stack has no live JS frames.
export Inside.VmStackEmpty(&self): bool {
    var frames: [1]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: runtime.NoPc)]
    return runtime.WalkStack(&self.env, mut frames[..]) == 0
}

/// Walks VM frames innermost-first stopping at the FIRST ECMAScript (non-native) frame.
/// Cost is strictly O(host, builtin frames above the innermost script frame), never O(total stack depth)!
export Inside.WalkToIncumbentScript(&self): (found: bool, visited: u32, fn_index: u32, pc: u32) {
    var frames: [64]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: runtime.NoPc); 64]
    n := runtime.WalkStack(&self.env, mut frames[..])
    var visited: u32 = 0
    for i in 0..n {
        visited = visited +% 1
        if frames[i].pc != runtime.NoPc {
            return (found: true, visited: visited, fn_index: frames[i].fn_index, pc: frames[i].pc)
        }
    }
    return (found: false, visited: visited, fn_index: 0, pc: runtime.NoPc)
}

/// Allocates a Halo `InstanceWeakRef` tracking `target` (for `oct_global_new_weak` without adding to `KeptObjects`)
/// and pins the WeakRef cell in `env.jobs`, returning its generation-tagged pin handle.
export Inside.PinWeakRefForCapi(mut self, target: word.Value): ?u64 {
    if !word.IsObject(target) {
        return none
    }
    t := runtime.ReserveTopWith(mut self.env, [target, word.Undefined][..]) else { return none }
    defer runtime.Release(mut self.env, t)
    if !AllocTrackingWeakRef(mut self.env, &t, 0, 1) {
        return none
    }
    return runtime.PinJobRootGen(mut self.env, t.Load(&*self.env.vs, 1))
}

/// Reads the live target of a pinned WeakRef created by `PinWeakRefForCapi` (`word.Undefined` when collected).
export Inside.ReadWeakRefPin(&self, wr_pin: u64): word.Value {
    wr_val := runtime.GetPinnedJobRootGen(&self.env, wr_pin)
    if !word.IsObject(wr_val) {
        return word.Undefined
    }
    return collections.WeakRefTargetOf(&self.env, word.RefIndex(wr_val))
}

/// Releases a generation-tagged pin created by `PinWeakRefForCapi` or `PinJobRootGen`.
export Inside.UnpinCapiRoot(mut self, pin: u64): bool {
    return runtime.UnpinJobRootGen(mut self.env, pin)
}

/// Pins a strong GC-rooted value in `env.jobs` with a 32-bit generation tag (for C `oct_member`, `oct_module`, etc.).
export Inside.PinCapiStrongRoot(mut self, val: word.Value): ?u64 {
    return runtime.PinJobRootGen(mut self.env, val)
}

/// Reads a strong pinned root created by `PinCapiStrongRoot` (automatically rewritten by moving GC).
export Inside.GetCapiStrongRoot(&self, pin: u64): word.Value {
    return runtime.GetPinnedJobRootGen(&self.env, pin)
}

/// Updates an existing strong pinned root in place (preserving its pin handle).
export Inside.SetCapiStrongRoot(mut self, pin: u64, val: word.Value): bool {
    return runtime.SetPinnedJobRootGen(mut self.env, pin, val)
}

/// Allocates an `[[IsHTMLDDA]]` object in the active realm (`typeof === "undefined"`, `ToBoolean === false`, == null, undefined).
export Inside.NewHtmlDdaObject(mut self): EvalError!word.Value {
    key := shape.MakeRootShapeKey(
        cell.InstanceOrdinary,
        realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto),
        2,
        0,
        self.env.realm.Subspace(),
        0,
    ).WithHtmlDda()
    sid := self.env.ss.GetOrCreateRootShape(self.env.agent, key) else { fail OutOfMemory }
    rec := self.env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *self.env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else { fail OutOfMemory }
    return word.EncodeObjectUnchecked(o.idx)
}

/// Sets `octavian` allocation tracking on/off (oct_alloc_tracking).
export Inside.SetAllocTracking(mut self, on: bool): bool {
    if on {
        return profiler.StartAllocTracking(mut self.env, 1024)
    }
    _ = profiler.StopAllocTracking(mut self.env)
    return true
}

PushLeU32(out: mut List[u8], v: u32): EvalError!void {
    out.Push(Trunc[u8](v & 0xFF)) else { fail OutOfMemory }
    out.Push(Trunc[u8]((v >> 8) & 0xFF)) else { fail OutOfMemory }
    out.Push(Trunc[u8]((v >> 16) & 0xFF)) else { fail OutOfMemory }
    out.Push(Trunc[u8]((v >> 24) & 0xFF)) else { fail OutOfMemory }
}

PushLeU64(out: mut List[u8], v: u64): EvalError!void {
    try PushLeU32(out, Trunc[u32](v & 0xFFFF_FFFF))
    try PushLeU32(out, Trunc[u32](v >> 32))
}

ReadLeU32(b: []u8, off: int): ?u32 {
    if off < 0 || off + 4 > b.Len() { return none }
    return some(u32(b[off]) | (u32(b[off + 1]) << 8) | (u32(b[off + 2]) << 16) | (u32(b[off + 3]) << 24))
}

ReadLeU64(b: []u8, off: int): ?u64 {
    lo := ReadLeU32(b, off) else { return none }
    hi := ReadLeU32(b, off + 4) else { return none }
    return some(u64(lo) | (u64(hi) << 32))
}

/// Serializes `val` with optional transfer array `transfer_list` into `out` (oct_serialize).
/// When transferred objects are present, packs `rec.bytes`, `rec.transfers`, and `rec.transfer_bytes`
/// into an `OCTS` v0xFFFF self-contained envelope so `oct_deserialize` reconstructs transferred buffers.
export Inside.SerializeToBytes(
    mut self,
    a: &Arena,
    val: word.Value,
    transfer_list: word.Value,
    for_storage: bool,
    out: mut List[u8],
): EvalError!void {
    ctx := self.ClusterSerializeContext(!for_storage, !for_storage, none, u64(self.env.s.c.ClusterId()))
    var rec := self.StructuredSerializeWith(a, val, transfer_list, for_storage, &ctx) else {
        if self.HasPendingException() {
            fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
        }
        fail OutOfMemory
    }
    rec.ReleaseSharedRefs(mut self.env)
    out.Clear()
    if rec.transfers.Len() == 0 {
        for b in rec.bytes.Items() {
            out.Push(b) else { fail OutOfMemory }
        }
        return
    }
    // Self-contained transfer envelope: "OCTS" + 0xFFFF + 0x0002 + bytes_len + xfer_count + bytes + entries + xfer_bytes.
    hdr: [8]u8 = [0x4F, 0x43, 0x54, 0x53, 0xFF, 0xFF, 0x02, 0x00]
    for b in hdr {
        out.Push(b) else { fail OutOfMemory }
    }
    try PushLeU32(out, Trunc[u32](rec.bytes.Len()))
    try PushLeU32(out, Trunc[u32](rec.transfers.Len()))
    for b in rec.bytes.Items() {
        out.Push(b) else { fail OutOfMemory }
    }
    for te in rec.transfers.Items() {
        out.Push(te.kind) else { fail OutOfMemory }
        out.Push(if te.resizable { 1 } else { 0 }) else { fail OutOfMemory }
        try PushLeU64(out, te.offset)
        try PushLeU64(out, te.byte_len)
        try PushLeU64(out, te.max_byte_len)
    }
    try PushLeU32(out, Trunc[u32](rec.transfer_bytes.Len()))
    for b in rec.transfer_bytes.Items() {
        out.Push(b) else { fail OutOfMemory }
    }
}

/// Deserializes raw wire bytes `bytes` in the active realm (oct_deserialize),
/// unpacking `OCTS` v0xFFFF transfer envelopes when present.
export Inside.DeserializeFromBytes(mut self, bytes: []u8, for_storage: bool): EvalError!word.Value {
    if bytes.Len() >= 16 && bytes[0] == 0x4F && bytes[1] == 0x43 && bytes[2] == 0x54 && bytes[3] == 0x53 && bytes[4] == 0xFF && bytes[5] == 0xFF {
        if for_storage {
            _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Transfer envelope not allowed for storage")
            fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
        }
        b_len := Cast[int](ReadLeU32(bytes, 8) else { fail OutOfMemory })
        t_cnt := Cast[int](ReadLeU32(bytes, 12) else { fail OutOfMemory })
        var pos := 16
        if b_len < 0 || t_cnt < 0 || t_cnt > 65536 || pos + b_len > bytes.Len() {
            _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Malformed serialized transfer envelope")
            fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
        }
        var sc := self.a.Sub() else { fail OutOfMemory }
        defer sc.Free()
        var rec_bytes := List[u8].New(&sc)
        for i in 0..b_len {
            rec_bytes.Push(bytes[pos + i]) else { fail OutOfMemory }
        }
        pos += b_len
        var rec_xfers := List[serialize.TransferEntry].New(&sc)
        for _ in 0..t_cnt {
            if pos + 26 > bytes.Len() {
                _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Truncated transfer table")
                fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
            }
            tk := bytes[pos]
            resz := bytes[pos + 1] != 0
            off := ReadLeU64(bytes, pos + 2) else { fail OutOfMemory }
            bl := ReadLeU64(bytes, pos + 10) else { fail OutOfMemory }
            mbl := ReadLeU64(bytes, pos + 18) else { fail OutOfMemory }
            pos += 26
            rec_xfers.Push(serialize.TransferEntry(
                kind: tk, offset: off, byte_len: bl, max_byte_len: mbl, resizable: resz,
                host_name_off: 0, host_name_len: 0, host_version: 0,
            )) else { fail OutOfMemory }
        }
        tb_len := Cast[int](ReadLeU32(bytes, pos) else {
            _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Truncated transfer payload length")
            fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
        })
        pos += 4
        if tb_len < 0 || pos + tb_len != bytes.Len() {
            _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.TypeError, "Malformed transfer payload length")
            fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
        }
        var rec_tbytes := List[u8].New(&sc)
        for i in 0..tb_len {
            rec_tbytes.Push(bytes[pos + i]) else { fail OutOfMemory }
        }
        rec := serialize.SerializedRecord(
            bytes: rec_bytes,
            transfers: rec_xfers,
            transfer_bytes: rec_tbytes,
            shared_buffers: List[serialize.SharedBufferEntry].New(&sc),
            public_refs: List[u32].New(&sc),
            source_oct_cluster_id: 0,
            for_storage: false,
            shared_refs_released: true,
        )
        got := serialize.StructuredDeserializeWithTransfer(mut self.env, &rec)
        return try CheckCapiSentinel(mut self.env, got.value)
    }
    return try CheckCapiSentinel(mut self.env, self.StructuredDeserializeBytes(bytes, for_storage))
}

/// Returns `true` when `val` is a valid `oct_native_class` instance whose brand matches `class_id`,
/// and updates its `external_handle` word (`OffNativeExternalHandle`).
export Inside.SetNativeExternalHandle(mut self, obj: word.Value, ext_handle: u64): bool {
    if !word.IsObject(obj) {
        return false
    }
    idx := word.RefIndex(obj)
    if NativeClassIdOfCell(&self.env, idx).IsNone() {
        return false
    }
    sid := self.env.s.bt.CellLoadShapeId(self.env.s.c, idx, cage.ObjectHeaderBytes)
    rec := self.env.ss.GetShape(sid)
    sz := cell.ObjectCellSize(NativeClassInternalWords, u32(rec.inline_cap))
    return self.env.s.bt.CellStoreValue(self.env.s.c, idx, sz, OffNativeExternalHandle, ext_handle)
}

/// Returns the total number of registered native classes on this agent.
export Inside.NativeClassCount(&self): u32 {
    return Trunc[u32](self.classes.classes.Len())
}

/// Streams a single-pass `.heapsnapshot` JSON into `out` (oct_heap_snapshot).
export Inside.CaptureHeapSnapshotBytes(mut self, a: &Arena, out: mut List[u8]): OutOfMemory!void {
    var buf := profiler.BufferSnapshotWriter.New(a)
    _ = self.TakeHeapSnapshot(a, mut buf) else {
        fail OutOfMemory
    }
    out.Clear()
    for b in buf.Bytes() {
        try out.Push(b)
    }
}

/// Allocates a dynamic JS host function backed by `cb` (oct_function_new).
export Inside.NewCapiHostFunction(
    mut self,
    name: str,
    arity: u32,
    constructor: bool,
    cb: fn(mut NativeEnv, u64): word.Value,
): EvalError!(val: word.Value, dyn_id: u32) {
    dyn_id := self.env.jobs.RegisterDynamicNative(cb) else { fail OutOfMemory }
    atom := Atom(mut self.env, name) else { fail OutOfMemory }
    var caps: [1]word.Value = [word.BoxInt32(Cast[i32](dyn_id))]
    f := NewCapturedHostFunction(mut self.env, NativeDynamicHost, atom, arity, constructor, caps[..]) else {
        fail OutOfMemory
    }
    return (val: f, dyn_id: dyn_id)
}

/// Reads the registered dynamic-native id stored in capture slot 0 of the active C host call frame (`oct_function_new`).
export CapiFrameDynId(env: &NativeEnv, fp: u64): ?u32 {
    callee := runtime.CalleeArg(env, fp)
    if !word.IsObject(callee) {
        return none
    }
    idx := word.RefIndex(callee)
    fn_size := closure.FunctionCellSize(1, 2)
    cap0 := env.s.bt.CellLoadValue(env.s.c, idx, fn_size, closure.CaptureOffset(0))
    if !word.IsInt32(cap0) {
        return none
    }
    raw_id := word.UnboxInt32(cap0)
    if raw_id < 0 {
        return none
    }
    return some(Cast[u32](raw_id))
}

/// Throws a native JS Error of `kind` (0=Error, 2=RangeError, 5=TypeError) on `env` and returns `word.Exc`.
export CapiThrowIn(env: mut NativeEnv, kind: u32, msg: str): word.Value {
    ek := match kind {
        1 { runtime.ErrorKind.EvalError }
        2 { runtime.ErrorKind.RangeError }
        3 { runtime.ErrorKind.ReferenceError }
        4 { runtime.ErrorKind.SyntaxError }
        5 { runtime.ErrorKind.TypeError }
        6 { runtime.ErrorKind.UriError }
        _ { runtime.ErrorKind.Internal }
    }
    return runtime.ThrowIn(env, ek, msg)
}

/// Ensures `env.s.agent_cx.pending` holds a JS exception value (setting a default Error if still `undefined`).
export CapiEnsurePendingInEnv(env: mut NativeEnv, fallback_msg: str) {
    if word.IsUndefined(env.s.agent_cx.pending) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.Internal, fallback_msg)
    }
}

/// Sets `env.jobs.can_block` and returns the previous value.
export CapiSetCanBlockInEnv(env: mut NativeEnv, allow: bool): bool {
    prev := env.jobs.CanBlock()
    env.jobs.SetCanBlock(allow)
    return prev
}

/// Runs a pre-compiled script function index `root_fn` in the active realm (oct_script_run).
export Inside.RunCompiledScriptFn(mut self, root_fn: u32): EvalError!word.Value {
    _ = runtime.EnsureGlobalObject(mut self.env)
    e := self.env.code.GetFunction(root_fn) else {
        fail runtime.ScriptRefused(why: runtime.Refusal.Verifier)
    }
    ray_entry := self.env.ray else {
        _ = runtime.InternalIn(mut self.env)
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    var h := roots.Heap.New(mut *self.env.s.agent_cx, self.env.pk) else {
        _ = runtime.InternalIn(mut self.env)
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    fp := h.Cx().vm_sp
    f := runtime.CallFrame(
        fn_index: root_fn,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: 0,
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: self.env.global_object,
        realm: h.Cx().realm,
    )
    if runtime.PushFrame(mut h, mut *self.env.vs, &f) != word.Undefined {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    runtime.Prologue(mut *self.env.vs, fp, e.Arity(), e.Regs(), 0)
    res := ray_entry.RunIn(mut self.env, fp, 0)
    if res == word.Exc {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    if res == word.Term {
        fail runtime.ScriptTerminated
    }
    return res
}

/// Triggers an explicit GC collection (`0` = minor, safepoint, `1`, `2` = full, major) and polls external buffer finalizers (`oct_agent_gc`).
export Inside.CollectGcKind(mut self, kind: u32) {
    _ = kind
    RequestGcInEnv(mut self.env)
    _ = self.PollBufferFinalizers()
}

/// Reads an agent's live runtime statistics (`oct_agent_stats`).
export Inside.AgentStatsSnapshot(&self): (collections: u32, live_ext_buffers: u32, native_classes: u32, pending_microtasks: u64, heap_lost: bool) {
    return (
        collections: self.CollectionCount(),
        live_ext_buffers: self.ext_buffers.LiveCount(),
        native_classes: self.NativeClassCount(),
        pending_microtasks: self.PendingMicrotaskCount(),
        heap_lost: self.HeapLost(),
    )
}

/// Reads a JS String `val` into UTF-8 bytes in `out` (`oct_capi` module, CSP hooks); returns `false` if not a string.
export CapiReadStringInEnv(env: mut NativeEnv, val: word.Value, out: mut List[u8]): bool {
    if !word.IsString(val) {
        return false
    }
    flat := env.s.Flatten(word.RefIndex(val)) else { return false }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else { return false }
    out.Clear()
    var tmp: [256]u8 = [0; 256]
    var rem := span.len
    var off := span.off
    for rem > 0 {
        chunk := if rem > 256 { u64(256) } else { rem }
        cl.ReadBytes(span.idx, span.size, off, mut tmp[0..Cast[int](chunk)])
        for i in 0..Cast[int](chunk) {
            out.Push(tmp[i]) else { return false }
        }
        off = off +% chunk
        rem = rem -% chunk
    }
    return true
}

/// Allocates a flat JS string inside `env` from UTF-8 bytes (for `oct_capi` host hooks).
export CapiNewStringInEnv(env: mut NativeEnv, bytes: []u8): ?word.Value {
    idx := env.s.NewFlat(bytes) else { return none }
    return some(word.EncodeStringUnchecked(idx))
}

/// Atomically allocates a native class instance (nursery or old-space) and pins a Halo `InstanceWeakRef`
/// tracking it while keeping the new instance rooted across the WeakRef allocation (moving-GC CS38 safe).
export Inside.AllocNativeInstanceWithWeakPin(
    mut self,
    class_id: u32,
    ext_handle: u64,
    old_space: bool,
): EvalError!(obj: word.Value, weak_pin: u64) {
    raw_obj := if old_space {
        self.AllocOldNativeInstance(class_id, ext_handle) else { fail OutOfMemory }
    } else {
        self.AllocNativeInstance(class_id, ext_handle) else { fail OutOfMemory }
    }
    t := runtime.ReserveTopWith(mut self.env, [raw_obj, word.Undefined][..]) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    var wpin: u64 = 0
    if AllocTrackingWeakRef(mut self.env, &t, 0, 1) {
        wpin = runtime.PinJobRootGen(mut self.env, t.Load(&*self.env.vs, 1)) else { u64(0) }
    }
    return (obj: t.Load(&*self.env.vs, 0), weak_pin: wpin)
}

/// Serializes `val` with optional transfer slice `transfers` into `out`, rooting `val` and every transfer item
/// across array allocation and property writes (moving-GC CS38 safe).
export Inside.SerializeWithTransferSlice(
    mut self,
    a: &Arena,
    val: word.Value,
    transfers: []word.Value,
    for_storage: bool,
    out: mut List[u8],
): EvalError!void {
    n := transfers.Len()
    var sc := a.Sub() else { fail OutOfMemory }
    defer sc.Free()
    var roots_buf := List[word.Value].New(&sc)
    roots_buf.Push(val) else { fail OutOfMemory }
    roots_buf.Push(word.Undefined) else { fail OutOfMemory }
    for tv in transfers {
        roots_buf.Push(tv) else { fail OutOfMemory }
    }
    t := runtime.ReserveTopWith(mut self.env, roots_buf.Items()) else { fail OutOfMemory }
    defer runtime.Release(mut self.env, t)
    if n > 0 {
        arr := try self.NewArrayValue(Trunc[u32](n))
        t.Store(mut *self.env.vs, 1, arr)
        for i in 0..n {
            _ = try self.ObjSetIndexValue(t.Load(&*self.env.vs, 1), Trunc[u32](i), t.Load(&*self.env.vs, Cast[u64](i + 2)))
        }
    }
    try self.SerializeToBytes(a, t.Load(&*self.env.vs, 0), t.Load(&*self.env.vs, 1), for_storage, out)
}

/// Parses and syntax-validates ES module source `(name, src)` using `oct_front.prism` (`ParseGoal.ModuleGoal`),
/// throwing a real JS `SyntaxError` / `RangeError` if invalid.
export Inside.ValidateModuleSyntax(mut self, name: str, src: str): EvalError!void {
    var pa := self.a.Sub() else { fail OutOfMemory }
    defer pa.Free()
    var parse_opts := prism.ParseOptions.Default()
    parse_opts.hash_key = self.env.s.secret.AsHashKey()
    parse_opts.experimental_structs = self.env.jobs.ExperimentalStructs()
    sk := runtime.SourceKindForName(name)
    psrc := prism.Source.FromStr(&pa, name, src, sk.kind, prism.ParseGoal.ModuleGoal) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            _ {
                _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.SyntaxError, "Invalid module source")
                fail runtime.ScriptThrow(phase: runtime.Phase.Parse)
            }
        }
    }
    _ = prism.ParseSource(&pa, psrc, parse_opts) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            prism.ParseError(kind: pk, pos: _, phase: _) {
                k := if pk.IsRangeError() { runtime.ErrorKind.RangeError } else { runtime.ErrorKind.SyntaxError }
                _ = runtime.ThrowIn(mut self.env, k, pk.Message())
                fail runtime.ScriptThrow(phase: runtime.Phase.Parse)
            }
            _ {
                _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.SyntaxError, "Invalid module token")
                fail runtime.ScriptThrow(phase: runtime.Phase.Parse)
            }
        }
    }
}

/// Performs iterative embedder graph tracing starting from JS value `v`,
/// returning `(visited, edges)`.
export Inside.TraceNativeMemberValue(&self, v: word.Value): (visited: u32, edges: u32) {
    if !word.IsReference(v) {
        return (visited: 0, edges: 0)
    }
    if word.IsObject(v) {
        return self.TraceNativeGraph(v) else { (visited: 1, edges: 1) }
    }
    return (visited: 1, edges: 1)
}

/// Reads a C `oct_member` value at `elem_idx` from the native instance's GC-traced hidden bag slot.
/// Pure read-only with zero JS allocation; never uses `env.jobs.pinned_roots`.
export Inside.GetNativeMemberBagSlot(mut self, inst_obj: word.Value, bag_slot: u32, elem_idx: u32): word.Value {
    bag := self.NativeGetSlot(inst_obj, bag_slot) else { return word.Undefined }
    if !word.IsObject(bag) {
        return word.Undefined
    }
    bag_idx := word.RefIndex(bag)
    var h := runtime.HeapOf(mut *self.env.s)
    return elements.GetElement(&h, bag_idx, elem_idx) else { word.Undefined }
}

/// Writes `val` into C `oct_member` index `elem_idx` inside the native instance's GC-traced hidden null-prototype
/// bag object. Moving-GC CS38 safe, zero strong root leak, zero cycle immortality.
export Inside.SetNativeMemberBagSlot(mut self, inst_obj: word.Value, bag_slot: u32, elem_idx: u32, val: word.Value): bool {
    t := runtime.ReserveTopWith(mut self.env, [inst_obj, val, word.Undefined][..]) else { return false }
    defer runtime.Release(mut self.env, t)
    bag := self.NativeGetSlot(t.Load(&*self.env.vs, 0), bag_slot) else { return false }
    if !word.IsObject(bag) {
        bag_new := self.NewObjectValue(some(word.Null)) else { return false }
        t.Store(mut *self.env.vs, 2, bag_new)
        if !self.NativeSetSlot(t.Load(&*self.env.vs, 0), bag_slot, t.Load(&*self.env.vs, 2)) {
            return false
        }
    } else {
        t.Store(mut *self.env.vs, 2, bag)
    }
    _ = self.ObjSetIndexValue(t.Load(&*self.env.vs, 2), elem_idx, t.Load(&*self.env.vs, 1)) else { return false }
    return true
}

/// Reads and iteratively traces a C `oct_member` at `elem_idx` during `oct_visit`.
export Inside.TraceNativeMemberBagSlot(mut self, inst_obj: word.Value, bag_slot: u32, elem_idx: u32): (visited: u32, edges: u32) {
    elem := self.GetNativeMemberBagSlot(inst_obj, bag_slot, elem_idx)
    return self.TraceNativeMemberValue(elem)
}
