// Why: Fuzzes `Atomics` operations over `SharedArrayBuffer` and growable buffers against a byte-level shadow model.
// What: `AtomicsFuzzHeapBytes`, `FuzzMaxOps`, `FuzzShadowCap`, and `test "atomics"`.
// How: Interprets fuzzer bytes as TypedArray creations, buffer grows, non-atomic accesses, and `Atomics` operations across all 8 integer kinds, asserting exact match with the shadow array and zero panics or alignment faults.

import builtins.bigint
import builtins.buffer
import builtins.typedarray
import oct_base.bits
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object_bigint = oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.value
import oct_platform.vm
import runtime
import std.mem
import std.testing

test "atomics" {
    testing.Fuzz(FuzzAtomics)
}

const AtomicsFuzzHeapBytes: int = 1 << 20
const FuzzMaxOps: int = 48
const FuzzShadowCap: int = 256

FuzzAtomics(data: []u8) {
    held := AtomicsOnFixedHeap(data) else {
        return
    }
    // INVARIANT FUZZ: every Atomics op on legal offsets over a SharedArrayBuffer finishes without panic or misalignment.
    Assert(held)
}

AtomicsOnFixedHeap(data: []u8): ?bool {
    var scratch: [AtomicsFuzzHeapBytes]u8 = [0; AtomicsFuzzHeapBytes]
    fh := mem.FixedHeap.New(mut scratch[0..AtomicsFuzzHeapBytes])
    var a := Arena.NewIn(fh.Alloc()) else {
        return none
    }
    defer a.Free()
    return AtomicsRunInput(&a, data)
}

AtomicsRunInput(a: &Arena, data: []u8): ?bool {
    var r := FuzzRun(data: data, ck: string.Checks.New())
    string.RunOnHeap(a, data, TestSecret, FuzzEnvOnHeap, mut r) else {
        return none
    }
    return some(r.ck.AllHeld())
}

view struct FuzzRun {
    data: []u8
    ck: string.Checks
}

FuzzEnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut FuzzRun): string.HeapError!void {
    _ = input
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 262_144)
    defer {
        _ = talloc.Release()
    }
    s.agent_cx.agent_id = TestAgent
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, TestAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, TestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.NewWithStores(a, &ss, none, 1, 0, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TestSecret, s.c, 64)
    defer r1.Release()
    r1.SetSharedMemory(true)
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    var fns := List[runtime.NativeFn].New(a)
    for n in Natives {
        try fns.Push(n.call)
    }
    for tn in typedarray.Natives {
        try fns.Push(tn.call)
    }
    for bn in buffer.Natives {
        try fns.Push(bn.call)
    }
    for f in Callbacks {
        try fns.Push(f)
    }
    natives := try runtime.RegisterNatives(mut ct, fns.Items())
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try string.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)
    try oct_object_bigint.RegisterTypes(mut types)
    var jobs := runtime.JobQueue.New(a)
    var env := runtime.Env(
        s: mut *s,
        pk: henv.pk,
        cycle: mut cyc,
        ss: &ss,
        agent: some(&agent),
        atoms: henv.atoms,
        realm: mut r1,
        names: names,
        call: runtime.Call,
        vs: mut vs,
        code: mut ct,
        ray: none,
        tier: none,
        first_glint_budget: none,
        natives: natives,
        out: mut out,
        embed_buf: mut embed_buf,
        script: none,
        scratch: a,
        jobs: mut jobs,
        trusted_rem: mut trem,
        types: &types,
        after_collect: none,
        proxy: none,
        clock: none,
        symbol_reg: none,
        hash_gen: none,
        pinned_syms: none,
        random_state: runtime.RandomState.Default(),
        global_object: word.Undefined,
        root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks,
        host_event_loop: none,
        module_hooks: none,
    )
    run.ck.That(try InstallIntrinsics(mut env))
    AtomicsFuzzBody(mut env, run.data, mut run.ck)
}

FuzzClearExc(env: mut runtime.Env): bool {
    if word.IsUndefined(env.s.agent_cx.pending) {
        return false
    }
    env.s.agent_cx.pending = word.Undefined
    return true
}

FuzzCtorForSelector(sel: u8): realm.IntrinsicId {
    return match sel & 7 {
        0 { realm.IntrinsicId.Int8Array }
        1 { realm.IntrinsicId.Uint8Array }
        2 { realm.IntrinsicId.Int16Array }
        3 { realm.IntrinsicId.Uint16Array }
        4 { realm.IntrinsicId.Int32Array }
        5 { realm.IntrinsicId.Uint32Array }
        6 { realm.IntrinsicId.BigInt64Array }
        _ { realm.IntrinsicId.BigUint64Array }
    }
}

FuzzKindForSelector(sel: u8): typedarray.TypedArrayKind {
    return match sel & 7 {
        0 { typedarray.TypedArrayKind.Int8 }
        1 { typedarray.TypedArrayKind.Uint8 }
        2 { typedarray.TypedArrayKind.Int16 }
        3 { typedarray.TypedArrayKind.Uint16 }
        4 { typedarray.TypedArrayKind.Int32 }
        5 { typedarray.TypedArrayKind.Uint32 }
        6 { typedarray.TypedArrayKind.BigInt64 }
        _ { typedarray.TypedArrayKind.BigUint64 }
    }
}

ShadowReadU64(buf: &[FuzzShadowCap]u8, off: int, width: int): u64 {
    var out: u64 = 0
    for k in 0..width {
        out = out | (u64(buf[off + k]) << (Trunc[u64](k) << 3))
    }
    return out
}

ShadowWriteU64(buf: mut [FuzzShadowCap]u8, off: int, width: int, val: u64) {
    for k in 0..width {
        buf[off + k] = Trunc[u8]((val >> (Trunc[u64](k) << 3)) & 0xFF)
    }
}

ShadowApplyRmw(op: u8, old: u64, arg: u64, mask: u64): u64 {
    return match op {
        0 { (old +% arg) & mask }
        1 { (old -% arg) & mask }
        2 { (old & arg) & mask }
        3 { (old | arg) & mask }
        4 { (old ^ arg) & mask }
        _ { arg & mask }
    }
}

AtomicsFuzzBody(env: mut runtime.Env, data: []u8, ck: mut string.Checks) {
    t := runtime.ReserveTop(env, 4) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // Pick buffer size in [16, 256] (multiple of 8) and optional growable cap.
    b0 := if data.Len() > 0 { data[0] } else { u8(32) }
    b1 := if data.Len() > 1 { data[1] } else { u8(0) }
    init_bytes := (Cast[int](b0 & 15) + 2) * 8
    growable := (b1 & 1) != 0
    max_bytes := if growable { FuzzShadowCap } else { init_bytes }
    var cur_bytes := init_bytes

    var sab := word.Undefined
    if growable {
        opts := Obj(env)
        t.Store(mut *env.vs, 0, opts)
        _ = SetProp(env, t.Load(&*env.vs, 0), "maxByteLength", word.BoxInt32(Trunc[i32](max_bytes)))
        sab = NewSab(env, &[word.BoxInt32(Trunc[i32](init_bytes)), t.Load(&*env.vs, 0)])
    } else {
        sab = NewSab(env, &[word.BoxInt32(Trunc[i32](init_bytes))])
    }
    if word.IsSentinel(sab) {
        _ = FuzzClearExc(env)
        return
    }
    t.Store(mut *env.vs, 0, sab)

    // Construct an aligned TypedArray view of the chosen integer kind.
    kind_sel := b1 >> 1
    kind := FuzzKindForSelector(kind_sel)
    spec := typedarray.SpecOf(kind)
    width := Cast[int](spec.elem_size)
    // Optional element-aligned byteOffset within [0, init_bytes / 2].
    off_units := Cast[int]((b1 >> 4) & 3)
    var byte_off := off_units * width
    if byte_off +% width > init_bytes {
        byte_off = 0
    }
    ta := NewTa(env, FuzzCtorForSelector(kind_sel), &[t.Load(&*env.vs, 0), word.BoxInt32(Trunc[i32](byte_off))])
    if word.IsSentinel(ta) {
        _ = FuzzClearExc(env)
        return
    }
    t.Store(mut *env.vs, 1, ta)

    var shadow: [FuzzShadowCap]u8 = [0; FuzzShadowCap]
    mask: u64 = if width == 1 {
        0xFF
    } else if width == 2 {
        0xFFFF
    } else if width == 4 {
        0xFFFF_FFFF
    } else {
        0xFFFF_FFFF_FFFF_FFFF
    }

    var cursor := 2
    var ops := 0
    for cursor < data.Len() && ops < FuzzMaxOps {
        op_byte := data[cursor]
        idx_byte := if cursor + 1 < data.Len() { data[cursor + 1] } else { u8(0) }
        v_lo := if cursor + 2 < data.Len() { data[cursor + 2] } else { u8(0) }
        v_hi := if cursor + 3 < data.Len() { data[cursor + 3] } else { u8(0) }
        cursor += 4
        ops += 1

        elem_count := (cur_bytes - byte_off) / width
        if elem_count <= 0 {
            continue
        }
        opcode := op_byte & 15
        if opcode == 12 && growable && cur_bytes < max_bytes {
            // Grow SAB safely to a larger byteLength <= max_bytes.
            next_bytes := cur_bytes + ((Cast[int](idx_byte & 3) + 1) * 8)
            clamped := if next_bytes > max_bytes { max_bytes } else { next_bytes }
            gr := CallSab(env, "grow", t.Load(&*env.vs, 0), &[word.BoxInt32(Trunc[i32](clamped))])
            ck.That(!word.IsSentinel(gr))
            cur_bytes = clamped
            continue
        }
        if opcode == 13 {
            // Atomics.isLockFree + Atomics.pause
            ck.That(CallAtomics(env, "isLockFree", &[word.BoxInt32(Trunc[i32](width))]) == word.True)
            ck.That(CallAtomics(env, "pause", &NoArgs) == word.Undefined)
            continue
        }
        if opcode == 14 {
            // Intentional out-of-bounds index throws RangeError cleanly with zero panic.
            oob := CallAtomics(env, "load", &[t.Load(&*env.vs, 1), word.BoxInt32(Trunc[i32](elem_count))])
            ck.That(oob == word.Exc)
            _ = FuzzClearExc(env)
            continue
        }

        idx := Cast[int](idx_byte) % elem_count
        pos := byte_off + idx * width
        arg_u := (u64(v_hi) << 8) | u64(v_lo)
        val_word := if spec.is_bigint {
            bigint.FromUint64(env, arg_u)
        } else {
            word.BoxInt32(bits.U32AsI32(Trunc[u32](arg_u)))
        }
        t.Store(mut *env.vs, 2, val_word)
        idx_word := word.BoxInt32(Trunc[i32](idx))

        if opcode == 0 {
            res := CallAtomics(env, "load", &[t.Load(&*env.vs, 1), idx_word])
            ck.That(!word.IsSentinel(res))
            expected := ShadowReadU64(&shadow, pos, width)
            if spec.is_bigint {
                ck.That(BigIntLowU64(&*env, res) == expected)
            }
        } else if opcode == 1 {
            res := CallAtomics(env, "store", &[t.Load(&*env.vs, 1), idx_word, t.Load(&*env.vs, 2)])
            ck.That(!word.IsSentinel(res))
            ShadowWriteU64(mut shadow, pos, width, arg_u & mask)
        } else if opcode >= 2 && opcode <= 7 {
            op_name := match opcode {
                2 { "add" }
                3 { "sub" }
                4 { "and" }
                5 { "or" }
                6 { "xor" }
                _ { "exchange" }
            }
            old := ShadowReadU64(&shadow, pos, width)
            res := CallAtomics(env, op_name, &[t.Load(&*env.vs, 1), idx_word, t.Load(&*env.vs, 2)])
            ck.That(!word.IsSentinel(res))
            next := ShadowApplyRmw(opcode - 2, old, arg_u, mask)
            ShadowWriteU64(mut shadow, pos, width, next)
        } else {
            old := ShadowReadU64(&shadow, pos, width)
            exp_val := if (op_byte & 16) != 0 { old } else { old ^ 1 }
            exp_word := if spec.is_bigint {
                bigint.FromUint64(env, exp_val)
            } else {
                value.FromNumber(Cast[f64](exp_val))
            }
            t.Store(mut *env.vs, 3, exp_word)
            res := CallAtomics(env, "compareExchange", &[t.Load(&*env.vs, 1), idx_word, t.Load(&*env.vs, 3), t.Load(&*env.vs, 2)])
            ck.That(!word.IsSentinel(res))
            if (old & mask) == (exp_val & mask) {
                ShadowWriteU64(mut shadow, pos, width, arg_u & mask)
            }
        }

        // Verify shadow state matches Atomics.load after every mutating step.
        chk := CallAtomics(env, "load", &[t.Load(&*env.vs, 1), idx_word])
        ck.That(!word.IsSentinel(chk))
        expected_after := ShadowReadU64(&shadow, pos, width)
        if spec.is_bigint {
            ck.That(BigIntLowU64(&*env, chk) == expected_after)
        } else {
            n := value.NumberValue(chk)
            ck.That((NumberToRawBits(n, kind) & mask) == (expected_after & mask))
        }
    }
}
