// Why: SharedStruct and SharedArray runtime dispatch must enforce constructor identity,
// public-atom keys, valid field types, and bytecode exit execution.
// What: integration tests for shared_struct.mk, access/define/generic, and PerformEnvExit.
// How: runs compiled CreateSharedStruct and NewSharedStruct bytecode alongside spoofed
// constructor, prototype immutability, and invalid-field TypeError checks.

import oct_front.lumen
import oct_front.lumen.verify
import oct_front.prism
import oct_front.spectrum.ops
import oct_heap.cage
import oct_heap.roots
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.value

IsSharedRuntimeExcKind(env: &Env, w: word.Value, want: ErrorKind): bool {
    if w != word.Exc {
        return false
    }
    pending := env.s.agent_cx.pending
    if k := PlaceholderKind(pending) {
        return k == want
    }
    if !word.IsObject(pending) {
        return false
    }
    want_proto := match want {
        ErrorKind.TypeError { realm.IntrinsicId.TypeErrorProto }
        ErrorKind.RangeError { realm.IntrinsicId.RangeErrorProto }
        ErrorKind.SyntaxError { realm.IntrinsicId.SyntaxErrorProto }
        ErrorKind.ReferenceError { realm.IntrinsicId.ReferenceErrorProto }
        ErrorKind.EvalError { realm.IntrinsicId.EvalErrorProto }
        ErrorKind.UriError { realm.IntrinsicId.UriErrorProto }
        ErrorKind.Internal { return false }
    }
    idx := word.RefIndex(pending)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        return false
    }
    return env.ss.GetShape(sid).prototype == realm.EncodeIntrinsicProto(want_proto)
}

BodyRuntimeSharedStructGlue(env: mut Env, fx: &Fixture, ck: mut string.Checks): void {
    // 1. ExperimentalStructs off: ScriptEvaluation refuses `shared struct` with SyntaxError (Parse phase).
    ck.That(!env.jobs.ExperimentalStructs())
    var ss_store := trusted.ClusterTrustedAlloc.New(env.s.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16) else {
        ck.That(false)
        return
    }
    defer table.ReleaseWithVerifyCap(cap)

    sc_off := ScriptCode(cap: &cap, store: &ss_store)
    _ = ScriptEvaluation(env, &sc_off, fx.a, "off.js", "shared struct P { x; }") else err {
        match err {
            ScriptThrow(phase) {
                ck.That(phase == Phase.Parse)
                ck.That(IsSharedRuntimeExcKind(&*env, word.Exc, ErrorKind.SyntaxError))
                _ = TakePending(env)
            }
            _ { ck.That(false) }
        }
    }

    // 2. Enable experimental_structs and test CreateSharedStructFromConst + NewSharedStructIn + Call/Construct.
    env.jobs.SetExperimentalStructs(true)
    temps_init: [6]word.Value = [word.Undefined; 6]
    t := ReserveTopWith(env, temps_init[..]) else {
        ck.That(false)
        return
    }
    defer Release(env, t)

    // Compile real JS `shared struct Box { val; tag; }` into an image and evaluate via CreateSharedStructFromConst.
    var popts := prism.ParseOptions.Default()
    popts.experimental_structs = true
    unit := prism.ParseScript(fx.a, "box.js", "shared struct Box { val; tag; }", popts) else {
        ck.That(false)
        return
    }
    ck.That(unit.canonical_error.IsNone())
    map := InternUnit(env, fx.a, &unit) else {
        ck.That(false)
        return
    }
    var cb_sink := SharedCaptureSink(a: fx.a, imgs: List[[]u8].New(fx.a))
    top_id := lumen.GenerateScriptWith(fx.a, &unit, mut cb_sink, &map) else {
        ck.That(false)
        return
    }
    img := cb_sink.imgs.Items()[Cast[int](top_id)]
    consts := RayRt.Consts(img)
    var bp_idx: u32 = 0xFFFF_FFFF
    var ci: int = 0
    for ci + lumen.ImageConstBytes <= consts.Len() {
        if consts[ci + 28] == lumen.ConstTagToU8(lumen.ConstTag.StructBlueprint) {
            bp_idx = Trunc[u32](Cast[u64](ci / lumen.ImageConstBytes))
            break
        }
        ci += lumen.ImageConstBytes
    }
    ck.That(bp_idx != 0xFFFF_FFFF)

    ctor := CreateSharedStructFromConst(env, img, bp_idx, word.Undefined, 0x7701)
    t.Store(mut *env.vs, 0, ctor)
    ck.That(SharedStructShapeOfCtor(&*env, t.Load(&*env.vs, 0)).IsSome())

    // Calling SharedStruct constructor WITHOUT `new` throws TypeError (never delegates to native index 0!).
    no_args: [0]word.Value = []
    ck.That(IsSharedRuntimeExcKind(&*env, Call(env, t.Load(&*env.vs, 0), word.Undefined, no_args[..]), ErrorKind.TypeError))
    _ = TakePending(env)

    // Calling via Construct (simulating `const C = Box; new C()`) constructs a public SharedStruct instance!
    inst := Construct(env, t.Load(&*env.vs, 0), no_args[..], t.Load(&*env.vs, 0))
    t.Store(mut *env.vs, 1, inst)
    ck.That(IsSharedStructOrArray(&*env, t.Load(&*env.vs, 1)))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(t.Load(&*env.vs, 1)), cage.CellHeaderBytes) & cage.GcPublic) != 0)

    // 3. GenericGetNamed / GenericSetNamed / GenericGetKeyed / GenericSetKeyed / SetProperty / GetProperty / Has / Delete / OwnKeys / Define.
    val_atom := Atom(env, "val") else {
        ck.That(false)
        return
    }
    tag_atom := Atom(env, "tag") else {
        ck.That(false)
        return
    }
    miss_atom := Atom(env, "missing") else {
        ck.That(false)
        return
    }

    ck.That(GenericGetNamed(env, t.Load(&*env.vs, 1), val_atom) == word.Undefined)
    ck.That(GenericSetNamed(env, t.Load(&*env.vs, 1), val_atom, word.BoxInt32(42), true) == word.BoxInt32(42))
    ck.That(GenericGetNamed(env, t.Load(&*env.vs, 1), val_atom) == word.BoxInt32(42))

    // Nursery string stored through GenericSetKeyed publishes to public space (`04 3.2`).
    ns := Str(env, "shared_val_str") else {
        ck.That(false)
        return
    }
    stored_str := GenericSetKeyed(env, t.Load(&*env.vs, 1), word.EncodeStringUnchecked(tag_atom), ns, true)
    ck.That(word.IsString(stored_str))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(stored_str), cage.CellHeaderBytes) & cage.GcPublic) != 0)
    ck.That(GenericGetKeyed(env, t.Load(&*env.vs, 1), word.EncodeStringUnchecked(tag_atom)) == stored_str)

    // A13: storing an ordinary object throws TypeError before store, leaving field untouched.
    plain := NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(plain))
    ck.That(IsSharedRuntimeExcKind(&*env, GenericSetNamed(env, t.Load(&*env.vs, 1), val_atom, t.Load(&*env.vs, 2), true), ErrorKind.TypeError))
    _ = TakePending(env)
    ck.That(IsSharedRuntimeExcKind(&*env, GenericSetKeyed(env, t.Load(&*env.vs, 1), word.EncodeStringUnchecked(tag_atom), t.Load(&*env.vs, 2), false), ErrorKind.TypeError))
    _ = TakePending(env)
    ck.That(GenericGetNamed(env, t.Load(&*env.vs, 1), val_atom) == word.BoxInt32(42))

    // SetProperty / GetProperty / ObjectHasProperty / DeleteProperty / DefineOwnProperty / OwnPropertyKeys delegation.
    inst_idx := word.RefIndex(t.Load(&*env.vs, 1))
    val_pk := prop.AtomPropertyKey(env.s.Cells(), val_atom)
    miss_pk := prop.AtomPropertyKey(env.s.Cells(), miss_atom)
    ck.That(ObjectHasProperty(env, inst_idx, val_pk) == word.True)
    ck.That(ObjectHasProperty(env, inst_idx, miss_pk) == word.False)
    ck.That(GetProperty(env, inst_idx, val_pk, t.Load(&*env.vs, 1)) == word.BoxInt32(42))
    ck.That(SetProperty(env, inst_idx, val_pk, word.BoxInt32(99), t.Load(&*env.vs, 1)) == word.True)
    ck.That(GenericGetNamed(env, t.Load(&*env.vs, 1), val_atom) == word.BoxInt32(99))
    ck.That(SetProperty(env, inst_idx, miss_pk, word.BoxInt32(1), t.Load(&*env.vs, 1)) == word.False)
    ck.That(IsSharedRuntimeExcKind(&*env, SetProperty(env, inst_idx, val_pk, t.Load(&*env.vs, 2), t.Load(&*env.vs, 1)), ErrorKind.TypeError))
    _ = TakePending(env)
    ck.That(DeleteProperty(env, inst_idx, val_pk) == word.False)
    got_own := GetOwnProperty(env, inst_idx, val_pk) else {
        ck.That(false)
        return
    }
    if desc_own := got_own {
        ck.That(desc_own.value == word.BoxInt32(99))
    } else {
        ck.That(false)
    }
    got_miss := GetOwnProperty(env, inst_idx, miss_pk) else {
        ck.That(false)
        return
    }
    ck.That(got_miss.IsNone())

    // SharedStruct is sealed/non-configurable: DefineOwnProperty rejects configurable:true or new property, accepts value update.
    bad_def := DataDescriptor(word.BoxInt32(5), shape.AttrDefaultData)
    ck.That(DefineOwnProperty(env, inst_idx, val_pk, &bad_def) == word.False)
    ck.That(DefineOwnProperty(env, inst_idx, miss_pk, &bad_def) == word.False)
    good_def := DataDescriptor(word.BoxInt32(77), shape.AttrWritable | shape.AttrEnumerable)
    ck.That(DefineOwnProperty(env, inst_idx, val_pk, &good_def) == word.True)
    ck.That(GenericGetNamed(env, t.Load(&*env.vs, 1), val_atom) == word.BoxInt32(77))

    var own_indexes := List[u32].New(fx.a)
    var own_names := List[word.Value].New(fx.a)
    OwnPropertyKeys(env, inst_idx, mut own_indexes, mut own_names) else {
        ck.That(false)
        return
    }
    ck.That(own_indexes.Len() == 0 && own_names.Len() == 2)
    ck.That(own_names.Items()[0] == word.EncodeStringUnchecked(val_atom) && own_names.Items()[1] == word.EncodeStringUnchecked(tag_atom))

    // 4. SharedArray instance directly through Generic* + access.mk / objects.mk / define.mk.
    sa_sid := env.ss.GetOrCreateSharedArrayShape(word.Null) else {
        ck.That(false)
        return
    }
    sa_rec := env.ss.GetShape(sa_sid)
    sa_idx := exotic.SharedArrayCreate(mut *env.s.public, env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &*env.s.agent_cx, sa_sid, &sa_rec, 2) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 3, word.EncodeObjectUnchecked(sa_idx))
    ck.That(GenericGetNamed(env, t.Load(&*env.vs, 3), env.names.length) == word.BoxInt32(2))
    ck.That(IsSharedRuntimeExcKind(&*env, GenericSetNamed(env, t.Load(&*env.vs, 3), env.names.length, word.BoxInt32(5), true), ErrorKind.TypeError))
    _ = TakePending(env)
    ck.That(GenericSetKeyed(env, t.Load(&*env.vs, 3), word.BoxInt32(1), word.Box(3.5), true) == word.Box(3.5))
    ck.That(GenericGetKeyed(env, t.Load(&*env.vs, 3), word.BoxInt32(1)) == word.Box(3.5))
    ck.That(IsSharedRuntimeExcKind(&*env, GenericSetKeyed(env, t.Load(&*env.vs, 3), word.BoxInt32(1), t.Load(&*env.vs, 2), true), ErrorKind.TypeError))
    _ = TakePending(env)

    var sa_indexes := List[u32].New(fx.a)
    var sa_names := List[word.Value].New(fx.a)
    OwnPropertyKeys(env, sa_idx, mut sa_indexes, mut sa_names) else {
        ck.That(false)
        return
    }
    ck.That(sa_indexes.Len() == 2 && sa_indexes.Items()[0] == 0 && sa_indexes.Items()[1] == 1)
    ck.That(sa_names.Len() == 1 && sa_names.Items()[0] == word.EncodeStringUnchecked(env.names.length))
}

view struct SharedCaptureSink {
    a: &Arena
    imgs: List[[]u8]
}

impl lumen.RecordSink for SharedCaptureSink {
    Make(mut self, rec: &lumen.CodeRecord): lumen.LumenError!u32 {
        img := try lumen.WriteImage(self.a, rec)
        self.imgs.Push(img) else {
            fail OutOfMemory
        }
        return Trunc[u32](self.imgs.Items().Len() - 1)
    }
}

BodyPerformSharedStructOps(env: mut Env, fx: &Fixture, ck: mut string.Checks): void {
    env.jobs.SetExperimentalStructs(true)

    // Compile a real Lumen function containing CreateSharedStruct and NewSharedStruct opcodes.
    var opts := prism.ParseOptions.Default()
    opts.experimental_structs = true
    unit := prism.ParseScript(fx.a, "ops.js", "shared struct Pair { a; b; } let p = new Pair();", opts) else {
        ck.That(false)
        return
    }
    ck.That(unit.canonical_error.IsNone())
    map := InternUnit(env, fx.a, &unit) else {
        ck.That(false)
        return
    }

    var pool := trusted.ClusterTrustedAlloc.New(env.s.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = pool.Release()
    }
    (table: table2, cap: cap2) := trusted.CodeTable.NewWithVerifyCap(16, 16) else {
        ck.That(false)
        return
    }
    var saved_ct := table2
    defer {
        _ = saved_ct.FreeImages(&pool)
        saved_ct.ReleaseWithVerifyCap(cap2)
    }
    var sink := ScriptSink(
        inner: lumen.TrustedSink(code_table: mut saved_ct, store: &pool, a: fx.a),
        made: List[u32].New(fx.a),
        cap_end: List[u32].New(fx.a),
        caps: List[lumen.CaptureDesc].New(fx.a),
    )
    fn_idx := lumen.GenerateScriptWith(fx.a, &unit, mut sink, &map) else {
        ck.That(false)
        return
    }
    var v := verify.Verifier.New(fx.a)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, fx.a, &cap2, sink.inner.code_table.States(), idx, &ScriptLimits, &sink) else {
            ck.That(false)
            return
        }
    }

    img := saved_ct.States().Verified(fn_idx) else {
        ck.That(false)
        return
    }
    code := CodeOf(img.Bytes())
    var create_pc: u32 = 0
    var new_pc: u32 = 0
    var saw_create := false
    var saw_new := false
    var pc: u32 = 0
    for Cast[int](pc) < code.Len() {
        ins := lumen.DecodeInstruction(code, pc) else {
            break
        }
        if ins.op == ops.Op.CreateSharedStruct {
            create_pc = pc
            saw_create = true
        } else if ins.op == ops.Op.NewSharedStruct {
            new_pc = pc
            saw_new = true
        }
        pc = pc +% ins.len
    }
    ck.That(saw_create && saw_new)

    e_fn := saved_ct.GetFunction(fn_idx) else {
        ck.That(false)
        return
    }
    var local_jobs := JobQueue.New(fx.a)
    local_jobs.SetExperimentalStructs(true)
    var local_env := Env(
        s: mut *env.s,
        pk: env.pk,
        cycle: mut *env.cycle,
        ss: env.ss,
        agent: env.agent,
        atoms: env.atoms,
        realm: mut *env.realm,
        names: env.names,
        call: env.call,
        vs: mut *env.vs,
        code: mut saved_ct,
        ray: env.ray,
        tier: env.tier,
        first_glint_budget: none,
        natives: env.natives,
        out: mut *env.out,
        script: env.script,
        scratch: env.scratch,
        jobs: mut local_jobs,
        trusted_rem: mut *env.trusted_rem,
        types: env.types,
        after_collect: env.after_collect,
        proxy: env.proxy,
        clock: none,
        symbol_reg: none,
        hash_gen: none,
        pinned_syms: none,
        random_state: RandomState.Default(),
        global_object: word.Undefined,
        root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks,
        host_event_loop: none,
        module_hooks: none,
    )
    var h := roots.Heap.New(mut *local_env.s.agent_cx, local_env.pk) else {
        ck.That(false)
        return
    }
    fp := h.Cx().vm_sp
    cf := CallFrame(
        fn_index: fn_idx,
        arity: e_fn.Arity(),
        regs: e_fn.Regs(),
        argc: 0,
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: h.Cx().realm,
    )
    ck.That(PushFrame(mut h, mut *local_env.vs, &cf) == word.Undefined)
    Prologue(mut *local_env.vs, fp, e_fn.Arity(), e_fn.Regs(), 0)

    // Execute CreateSharedStruct via PerformEnvExit!
    img_create := local_env.code.States().Verified(fn_idx) else {
        ck.That(false)
        return
    }
    ins_create := lumen.DecodeInstruction(CodeOf(img_create.Bytes()), create_pc) else {
        ck.That(false)
        return
    }
    r_create := PerformEnvExit(mut local_env, fp, create_pc)
    ck.That(r_create.raise == word.Undefined && r_create.pc == create_pc +% ins_create.len)
    ctor_reg := Trunc[u32](ins_create.operands[0].val)
    ctor_val := local_env.vs.ReadReg(fp, ctor_reg)
    ck.That(SharedStructShapeOfCtor(&local_env, ctor_val).IsSome())

    // Prepare constructor register for NewSharedStruct and execute NewSharedStruct via PerformEnvExit!
    img_new := local_env.code.States().Verified(fn_idx) else {
        ck.That(false)
        return
    }
    ins_new := lumen.DecodeInstruction(CodeOf(img_new.Bytes()), new_pc) else {
        ck.That(false)
        return
    }
    src_reg := Trunc[u32](ins_new.operands[1].val)
    local_env.vs.WriteReg(fp, src_reg, ctor_val)
    r_new := PerformEnvExit(mut local_env, fp, new_pc)
    ck.That(r_new.raise == word.Undefined && r_new.pc == new_pc +% ins_new.len)
    inst_reg := Trunc[u32](ins_new.operands[0].val)
    inst_val := local_env.vs.ReadReg(fp, inst_reg)
    ck.That(IsSharedStructOrArray(&local_env, inst_val))

    // Verify field access on the newly created instance via GenericSetNamed / GenericGetNamed + TypeError on object store.
    t := ReserveTopWith(mut local_env, [inst_val][..]) else {
        ck.That(false)
        return
    }
    a_atom := Atom(mut local_env, "a") else {
        ck.That(false)
        Release(mut local_env, t)
        return
    }
    ck.That(GenericSetNamed(mut local_env, t.Load(&*local_env.vs, 0), a_atom, word.BoxInt32(123), true) == word.BoxInt32(123))
    ck.That(GenericGetNamed(mut local_env, t.Load(&*local_env.vs, 0), a_atom) == word.BoxInt32(123))
    bad_obj := NewObj(mut local_env) else {
        ck.That(false)
        Release(mut local_env, t)
        return
    }
    ck.That(IsSharedRuntimeExcKind(&local_env, GenericSetNamed(mut local_env, t.Load(&*local_env.vs, 0), a_atom, word.EncodeObjectUnchecked(bad_obj), true), ErrorKind.TypeError))
    _ = TakePending(mut local_env)
    Release(mut local_env, t)

    _ = PopFrame(mut *local_env.s.agent_cx, &*local_env.vs, fp)
}

BodySharedStructAdversarial(env: mut Env, fx: &Fixture, ck: mut string.Checks): void {
    env.jobs.SetExperimentalStructs(true)

    temps_init: [7]word.Value = [word.Undefined; 7]
    t := ReserveTopWith(env, temps_init[..]) else {
        ck.That(false)
        return
    }
    defer Release(env, t)

    // 1. Build a real SharedStruct constructor and verify spoofed closures cannot impersonate it.
    var popts := prism.ParseOptions.Default()
    popts.experimental_structs = true
    unit := prism.ParseScript(fx.a, "adv.js", "shared struct Adv { a; b; }", popts) else {
        ck.That(false)
        return
    }
    ck.That(unit.canonical_error.IsNone())
    map := InternUnit(env, fx.a, &unit) else {
        ck.That(false)
        return
    }
    var cb_sink := SharedCaptureSink(a: fx.a, imgs: List[[]u8].New(fx.a))
    top_id := lumen.GenerateScriptWith(fx.a, &unit, mut cb_sink, &map) else {
        ck.That(false)
        return
    }
    img := cb_sink.imgs.Items()[Cast[int](top_id)]
    consts := RayRt.Consts(img)
    var bp_idx: u32 = 0xFFFF_FFFF
    var ci: int = 0
    for ci + lumen.ImageConstBytes <= consts.Len() {
        if consts[ci + 28] == lumen.ConstTagToU8(lumen.ConstTag.StructBlueprint) {
            bp_idx = Trunc[u32](Cast[u64](ci / lumen.ImageConstBytes))
            break
        }
        ci += lumen.ImageConstBytes
    }
    ck.That(bp_idx != 0xFFFF_FFFF)

    ctor := CreateSharedStructFromConst(env, img, bp_idx, word.Undefined, 0x8801)
    t.Store(mut *env.vs, 0, ctor)
    sid := SharedStructShapeOfCtor(&*env, t.Load(&*env.vs, 0)) else {
        ck.That(false)
        return
    }

    // Spoof A: regular JS closure (`fn_index != ScopeIndex()`) capturing `[SharedStructCtorTag, shape_id]`.
    fn_proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto)
    ctor_root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceFunction, fn_proto, 0, Trunc[u8](closure.FunctionInternalWords(2)), env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    ctor_rec := env.ss.GetShape(ctor_root)
    spoof_caps: [2]word.Value = [word.BoxInt32(SharedStructCtorTag), value.FromNumber(f64(sid))]
    spoof_js := closure.NewFunction(mut HeapOf(mut *env.s), ctor_root, &ctor_rec, env.natives.ScopeIndex() + 1, word.Undefined, spoof_caps[..]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(spoof_js))
    ck.That(SharedStructShapeOfCtor(&*env, t.Load(&*env.vs, 1)).IsNone())

    // Spoof B: closure with `ScopeIndex()` capturing `[SharedStructCtorTag, CanonicalNaN]`.
    nan_caps: [2]word.Value = [word.BoxInt32(SharedStructCtorTag), word.CanonicalNaN]
    spoof_nan := closure.NewFunction(mut HeapOf(mut *env.s), ctor_root, &ctor_rec, env.natives.ScopeIndex(), word.Undefined, nan_caps[..]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(spoof_nan))
    ck.That(SharedStructShapeOfCtor(&*env, t.Load(&*env.vs, 2)).IsNone())

    // Spoof C: closure with `ScopeIndex()` capturing fractional shape id (`sid + 0.5`).
    frac_caps: [2]word.Value = [word.BoxInt32(SharedStructCtorTag), value.FromNumber(f64(sid) + 0.5)]
    spoof_frac := closure.NewFunction(mut HeapOf(mut *env.s), ctor_root, &ctor_rec, env.natives.ScopeIndex(), word.Undefined, frac_caps[..]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 3, word.EncodeObjectUnchecked(spoof_frac))
    ck.That(SharedStructShapeOfCtor(&*env, t.Load(&*env.vs, 3)).IsNone())

    // Spoof D: arrow function cell with `ScopeIndex()` missing `ShapeFlagConstructor`.
    noconst_root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArrowFunction, fn_proto, 0, Trunc[u8](closure.FunctionInternalWords(2)), env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    noconst_rec := env.ss.GetShape(noconst_root)
    spoof_noconst := closure.NewFunction(mut HeapOf(mut *env.s), noconst_root, &noconst_rec, env.natives.ScopeIndex(), word.Undefined, spoof_caps[..]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 4, word.EncodeObjectUnchecked(spoof_noconst))
    ck.That(SharedStructShapeOfCtor(&*env, t.Load(&*env.vs, 4)).IsNone())

    no_args: [0]word.Value = []
    ck.That(IsSharedRuntimeExcKind(&*env, NewSharedStructIn(env, t.Load(&*env.vs, 1), no_args[..]), ErrorKind.TypeError))
    _ = TakePending(env)

    // 2. Public-atom validation rejects 0 and non-atom flat strings, accepts interned public atoms.
    a_atom := Atom(env, "a") else {
        ck.That(false)
        return
    }
    ns := Str(env, "not_an_atom_flat") else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 5, ns)
    ck.That(!IsPublicAtom(&*env, 0))
    ck.That(!IsPublicAtom(&*env, word.RefIndex(t.Load(&*env.vs, 5))))
    ck.That(IsPublicAtom(&*env, a_atom))

    // 3. Instantiate SharedStruct + SharedArray and test SetProperty receiver forwarding and proto walk.
    ss_val := NewSharedStructIn(env, t.Load(&*env.vs, 0), no_args[..])
    t.Store(mut *env.vs, 5, ss_val)
    ck.That(IsSharedStructOrArray(&*env, t.Load(&*env.vs, 5)))
    ss_idx := word.RefIndex(t.Load(&*env.vs, 5))

    plain_recv := NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 6, word.EncodeObjectUnchecked(plain_recv))
    a_pk := prop.AtomPropertyKey(env.s.Cells(), a_atom)

    // Receiver != obj: writes onto `plain_recv`, leaving SharedStruct `ss_idx.a` untouched (`undefined`).
    ck.That(SetProperty(env, ss_idx, a_pk, word.BoxInt32(55), t.Load(&*env.vs, 6)) == word.True)
    ck.That(GenericGetNamed(env, t.Load(&*env.vs, 5), a_atom) == word.Undefined)
    ck.That(GenericGetNamed(env, t.Load(&*env.vs, 6), a_atom) == word.BoxInt32(55))
    // Primitive receiver: refused (`False`), shared struct remains unchanged.
    ck.That(SetProperty(env, ss_idx, a_pk, word.BoxInt32(66), word.BoxInt32(9)) == word.False)
    ck.That(GenericGetNamed(env, t.Load(&*env.vs, 5), a_atom) == word.Undefined)

    // Object inheriting from SharedArray obeys read-only `length` and writable element `0` on receiver.
    sa_sid := env.ss.GetOrCreateSharedArrayShape(word.Null) else {
        ck.That(false)
        return
    }
    sa_rec := env.ss.GetShape(sa_sid)
    sa_idx := exotic.SharedArrayCreate(mut *env.s.public, env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &*env.s.agent_cx, sa_sid, &sa_rec, 2) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 4, word.EncodeObjectUnchecked(sa_idx))
    child := NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 3, word.EncodeObjectUnchecked(child))
    ck.That(SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 3)), t.Load(&*env.vs, 4)) == word.True)
    len_pk := prop.AtomPropertyKey(env.s.Cells(), env.names.length)
    ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 3)), len_pk, word.BoxInt32(99), t.Load(&*env.vs, 3)) == word.False)
    idx0_pk := prop.NumberPropertyKey(mut *env.s, env.atoms, 0.0) else {
        ck.That(false)
        return
    }
    ck.That(SetProperty(env, word.RefIndex(t.Load(&*env.vs, 3)), idx0_pk, word.BoxInt32(12), t.Load(&*env.vs, 3)) == word.True)
    ck.That(GenericGetKeyed(env, t.Load(&*env.vs, 4), word.BoxInt32(0)) == word.Undefined)
    ck.That(GenericGetKeyed(env, t.Load(&*env.vs, 3), word.BoxInt32(0)) == word.BoxInt32(12))

    // 4. PreventExtensions / ObjectIsExtensible / SetPrototypeOf on SharedStruct & SharedArray.
    ck.That(!ObjectIsExtensible(env, ss_idx))
    ck.That(!ObjectIsExtensible(env, sa_idx))
    ck.That(PreventExtensions(env, ss_idx) == word.True)
    ck.That(PreventExtensions(env, sa_idx) == word.True)
    ck.That(GetPrototypeOf(env, ss_idx) == word.Null)
    ck.That(SetPrototypeOf(env, ss_idx, word.Null) == word.True)
    ck.That(SetPrototypeOf(env, ss_idx, t.Load(&*env.vs, 6)) == word.False)
    ck.That(SetPrototypeOf(env, sa_idx, word.Null) == word.True)
    ck.That(SetPrototypeOf(env, sa_idx, t.Load(&*env.vs, 6)) == word.False)
}

test "L6-28 runtime glue: Generic*/Object internal methods and Construct/Call for SharedStruct & SharedArray" (sys: &System) {
    Assert(try WithEnv(sys, BodyRuntimeSharedStructGlue))
}

test "L6-28 runtime glue: PerformEnvExit dispatches CreateSharedStruct and NewSharedStruct from Lumen bytecode" (sys: &System) {
    Assert(try WithEnv(sys, BodyPerformSharedStructOps))
}

test "L6-28 runtime adversarial regressions: SharedStruct ctor spoofing, public atoms, receiver SetIn, proto immutability" (sys: &System) {
    Assert(try WithEnv(sys, BodySharedStructAdversarial))
}
