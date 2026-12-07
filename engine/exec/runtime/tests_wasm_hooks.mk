import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.string

// W1D tests for CS41 `WasmHooks` seam on `runtime.Env`, `CodeKindFnWasm` dispatch in `invoke.mk`,
// and B1 moving-GC rooting of direct & bound Wasm call arguments on `env.vs`.

const WasmHookTestCtx: uint = 0x100

WasmHookTestCompile(ctx: uint, env: mut Env, bytes: []u8): WasmCompileResult {
    _ = env
    if ctx != WasmHookTestCtx || bytes.Len() < 4 {
        return WasmCompileResult(ok: false, handle: 0)
    }
    return WasmCompileResult(ok: true, handle: Trunc[u32](Cast[u64](bytes.Len())) +% 10)
}

WasmHookTestCall(ctx: uint, env: mut Env, fn_index: u32, instance_id: u32, fp: u64): word.Value {
    var sum: i32 = Trunc[i32](ctx) +% Trunc[i32](fn_index) +% Trunc[i32](instance_id)
    argc := ArgCount(&*env, fp)
    var i: u32 = 0
    for i < argc {
        a := Arg(&*env, fp, i)
        if word.IsInt32(a) {
            sum = sum +% word.UnboxInt32(a)
        }
        i = i +% 1
    }
    return word.BoxInt32(sum)
}

WasmHookTestRead(ctx: uint, mem_id: u32, offset: u64, dst: mut []u8): bool {
    if ctx != WasmHookTestCtx || mem_id != 3 {
        return false
    }
    for i in 0..dst.Len() {
        dst[i] = Trunc[u8]((offset +% Cast[u64](i) +% 5) & 0xFF)
    }
    return true
}

WasmHookTestWrite(ctx: uint, mem_id: u32, offset: u64, src: []u8): bool {
    return ctx == WasmHookTestCtx && mem_id == 3 && offset == 8 && src.Len() == 2 && src[0] == 0xAA && src[1] == 0xBB
}

WasmHooksBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    ck.That(env.WasmHooks().IsNone())

    // 1. Create a WasmInstance cell carrying handle id 42 at OffWasmHandle (+16).
    inst_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceWasmInstance, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 2, env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    inst_rec := env.ss.GetShape(inst_sid)
    var h := HeapOf(mut *env.s)
    inst_o := closure.NewObjectCell(mut h, inst_sid, &inst_rec, elements.KindPackedAny, closure.NoSlots[..]) else {
        ck.That(false)
        return
    }
    ck.That(h.StoreRaw64(inst_o.idx, inst_o.size, cell.OffWasmHandle, 42))
    ck.That(h.InitValue(inst_o.idx, inst_o.size, cell.OffWasmRefSlot, word.Undefined))
    inst_w := word.EncodeObjectUnchecked(inst_o.idx)

    // 2. Create two CodeKindFnWasm function cells: one with InstanceWasmInstance in home_object, one with boxed id 77 in capture 0.
    ck.That(env.code.UpdateFunctionTier(TestRayIndex, trusted.CodeKindFnWasm, 0x2000, 0))
    fn_sid0 := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceMethodFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    fn_rec0 := env.ss.GetShape(fn_sid0)
    h = HeapOf(mut *env.s)
    f_home_idx := closure.NewFunction(mut h, fn_sid0, &fn_rec0, TestRayIndex, inst_w, closure.NoSlots[..]) else {
        ck.That(false)
        return
    }
    f_home := word.EncodeObjectUnchecked(f_home_idx)

    fn_sid1 := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceMethodFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(1)), env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    fn_rec1 := env.ss.GetShape(fn_sid1)
    h = HeapOf(mut *env.s)
    caps: [1]word.Value = [word.BoxInt32(77)]
    f_cap_idx := closure.NewFunction(mut h, fn_sid1, &fn_rec1, TestRayIndex, word.Undefined, caps[..]) else {
        ck.That(false)
        return
    }
    f_cap := word.EncodeObjectUnchecked(f_cap_idx)

    // Without WasmHooks installed, calling CodeKindFnWasm returns InternalIn without touching VM stack.
    top := TopOf(env)
    args: [2]word.Value = [word.BoxInt32(3), word.BoxInt32(5)]
    ck.That(Call(env, f_home, word.Undefined, args[..]) == word.Exc && IsInternal(env.s.agent_cx.pending))
    ck.That(SameTop(env, top))

    // 3. Install WasmHooks and verify CompileModule, MemRead, MemWrite, and CodeKindFnWasm dispatch.
    var hooks := WasmHooks.Default()
    hooks.ctx = WasmHookTestCtx
    hooks.compile_module_fn = WasmHookTestCompile
    hooks.call_wasm_fn = WasmHookTestCall
    hooks.mem_read_fn = WasmHookTestRead
    hooks.mem_write_fn = WasmHookTestWrite
    env.SetWasmHooks(some(hooks))
    installed := env.WasmHooks() else {
        ck.That(false)
        return
    }

    magic: [8]u8 = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
    cr := installed.CompileModule(env, magic[..])
    ck.That(cr.ok && cr.handle == 18)

    var rb: [3]u8 = [0; 3]
    ck.That(installed.MemRead(3, 10, mut rb[..]) && rb[0] == 15 && rb[1] == 16 && rb[2] == 17)
    wb: [2]u8 = [0xAA, 0xBB]
    ck.That(installed.MemWrite(3, 8, wb[..]))
    ck.That(!installed.MemWrite(3, 9, wb[..]))

    // Dispatch via home_object instance_id = 42: 0x100 (256) + TestRayIndex + 42 + 3 + 5.
    want_home := Trunc[i32](WasmHookTestCtx) +% Trunc[i32](TestRayIndex) +% 42 +% 8
    ck.That(Call(env, f_home, word.Undefined, args[..]) == word.BoxInt32(want_home))
    ck.That(SameTop(env, top))

    // Dispatch via capture 0 instance_id = 77: 256 + TestRayIndex + 77 + 3 + 5.
    want_cap := Trunc[i32](WasmHookTestCtx) +% Trunc[i32](TestRayIndex) +% 77 +% 8
    ck.That(Call(env, f_cap, word.Undefined, args[..]) == word.BoxInt32(want_cap))
    ck.That(SameTop(env, top))

    // Bound Wasm function flattens bound args + call args into rooted VM stack frame cleanly.
    b_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceBoundFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, 3, env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    b_rec := env.ss.GetShape(b_sid)
    h = HeapOf(mut *env.s)
    b_args: [1]word.Value = [word.BoxInt32(10)]
    b_idx := exotic.BoundFunctionCreate(mut h, b_sid, &b_rec, f_home, word.Undefined, b_args[..]) else {
        ck.That(false)
        return
    }
    b_fn := word.EncodeObjectUnchecked(b_idx)
    ck.That(Call(env, b_fn, word.Undefined, args[..]) == word.BoxInt32(want_home +% 10))
    ck.That(SameTop(env, top))

    // Construct on a Wasm function throws TypeError.
    ck.That(Construct(env, f_home, args[..], f_home) == word.Exc)
    pending := env.s.agent_cx.pending
    ck.That(word.IsObject(pending) && GetPrototypeOf(env, word.RefIndex(pending)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto))

    // Clearing WasmHooks restores InternalIn fallback.
    env.SetWasmHooks(none)
    ck.That(Call(env, f_home, word.Undefined, args[..]) == word.Exc && IsInternal(env.s.agent_cx.pending))
}

test "W1D CS41 WasmHooks seam dispatches CodeKindFnWasm with instance_id, bound args, and MemRead/MemWrite" (sys: &System) {
    Assert(try WithEnv(sys, WasmHooksBody))
}

// Helper verifying string word `w` equals UTF-8 bytes `want` without allocating.
WasmTestStrEq(env: &Env, w: word.Value, want: str): bool {
    if !word.IsString(w) {
        return false
    }
    cl := env.s.Cells()
    span := cl.SpanOf(cl.Unthin(word.RefIndex(w))) else {
        return false
    }
    wb := want.AsBytes()
    if span.len != Cast[u64](wb.Len()) {
        return false
    }
    var buf: [32]u8 = [0; 32]
    n := wb.Len()
    if n > 32 {
        return false
    }
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[0..n])
    for i in 0..n {
        if buf[i] != wb[i] {
            return false
        }
    }
    return true
}

// B1 GC-soundness hook: forces a real moving nursery GC, then reads all rooted args from `fp` and verifies
// every relocated String and Object matches expected payloads (returning boxed argc on success).
WasmGcCallHook(ctx: uint, env: mut Env, fn_index: u32, instance_id: u32, fp: u64): word.Value {
    _ = ctx
    _ = fn_index
    _ = instance_id
    before := env.s.nursery.CollectionCount()
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    if env.s.nursery.CollectionCount() <= before {
        return word.False
    }
    argc := ArgCount(&*env, fp)
    if argc == 2 {
        a0 := Arg(&*env, fp, 0)
        a1 := Arg(&*env, fp, 1)
        if !WasmTestStrEq(&*env, a0, "alpha") || !word.IsObject(a1) {
            return word.False
        }
        if (env.s.bt.CellLoadGc(env.s.c, word.RefIndex(a0), cage.ObjectHeaderBytes) & cage.GcForwarded) != 0 {
            return word.False
        }
        if GenericGetNamed(env, a1, env.names.message) != word.BoxInt32(777) {
            return word.False
        }
        return word.BoxInt32(2)
    }
    if argc == 3 {
        b0 := Arg(&*env, fp, 0)
        c0 := Arg(&*env, fp, 1)
        c1 := Arg(&*env, fp, 2)
        if !WasmTestStrEq(&*env, b0, "bound") || !WasmTestStrEq(&*env, c0, "alpha") || !word.IsObject(c1) {
            return word.False
        }
        if GenericGetNamed(env, c1, env.names.message) != word.BoxInt32(777) {
            return word.False
        }
        return word.BoxInt32(3)
    }
    return word.False
}

WasmGcRootingBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    ck.That(env.code.UpdateFunctionTier(TestRayIndex, trusted.CodeKindFnWasm, 0x2000, 0))
    var hooks := WasmHooks.Default()
    hooks.call_wasm_fn = WasmGcCallHook
    env.SetWasmHooks(some(hooks))
    defer env.SetWasmHooks(none)

    t := ReserveTop(env, 5) else {
        ck.That(false)
        return
    }
    defer Release(env, t)

    fn_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceMethodFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    fn_rec := env.ss.GetShape(fn_sid)
    var h := HeapOf(mut *env.s)
    f_idx := closure.NewFunction(mut h, fn_sid, &fn_rec, TestRayIndex, word.Undefined, closure.NoSlots[..]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(f_idx))

    // Allocate nursery-resident String ("alpha") and Object ({ message: 777 }).
    s0 := env.s.NewFlat("alpha".AsBytes()) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, word.EncodeStringUnchecked(s0))
    obj := OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    ck.That(word.IsObject(obj))
    t.Store(mut *env.vs, 2, obj)
    ck.That(!word.IsSentinel(GenericDefineNamed(env, t.Load(&*env.vs, 2), env.names.message, word.BoxInt32(777))))

    // 1. Direct CallWasm with nursery String + Object: both survive forced moving nursery GC via `fp`!
    d_args: [2]word.Value = [t.Load(&*env.vs, 1), t.Load(&*env.vs, 2)]
    ck.That(Call(env, t.Load(&*env.vs, 0), word.Undefined, d_args[..]) == word.BoxInt32(2))

    // 2. Bound CallWasm with nursery bound String ("bound") + fresh nursery String ("alpha") + Object: all 3 survive GC!
    sb := env.s.NewFlat("bound".AsBytes()) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 3, word.EncodeStringUnchecked(sb))
    b_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceBoundFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, 3, env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    b_rec := env.ss.GetShape(b_sid)
    h = HeapOf(mut *env.s)
    b_args: [1]word.Value = [t.Load(&*env.vs, 3)]
    b_idx := exotic.BoundFunctionCreate(mut h, b_sid, &b_rec, t.Load(&*env.vs, 0), word.Undefined, b_args[..]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 4, word.EncodeObjectUnchecked(b_idx))
    s_fresh := env.s.NewFlat("alpha".AsBytes()) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, word.EncodeStringUnchecked(s_fresh))
    c_args: [2]word.Value = [t.Load(&*env.vs, 1), t.Load(&*env.vs, 2)]
    ck.That(Call(env, t.Load(&*env.vs, 4), word.Undefined, c_args[..]) == word.BoxInt32(3))
}

test "W1D B1 CallWasm arguments stay rooted across moving nursery GC" (sys: &System) {
    Assert(try WithEnv(sys, WasmGcRootingBody))
}
