import oct_heap.cage
import oct_heap.cx
import oct_heap.walk
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.string
import runtime

// W1D tests for non-moving InstanceArrayBuffer backing modes (DataCage DataStore and ExternalMem via WasmHooks),
// [[ArrayBufferDetachKey]] transfer rejection, DetachWasmArrayBuffer without decommitting pages, and HV1 walk.

const TestExtMemCtx: uint = 0x55AA
const TestExtMemId: u32 = 7
const TestExtMemLen: u64 = 128

ExtTestByte(ctx: uint, mem_id: u32, off: u64): u8 {
    return Trunc[u8]((u64(ctx) ^ u64(mem_id) +% off *% 3 +% 11) & 0xFF)
}

ExtTestMemRead(ctx: uint, mem_id: u32, offset: u64, dst: mut []u8): bool {
    if ctx != TestExtMemCtx || mem_id != TestExtMemId {
        return false
    }
    n := Cast[u64](dst.Len())
    if offset > TestExtMemLen || n > (TestExtMemLen -% offset) {
        return false
    }
    var i: u64 = 0
    for i < n {
        dst[Cast[int](i)] = ExtTestByte(ctx, mem_id, offset +% i)
        i = i +% 1
    }
    return true
}

ExtTestMemWrite(ctx: uint, mem_id: u32, offset: u64, src: []u8): bool {
    if ctx != TestExtMemCtx || mem_id != TestExtMemId {
        return false
    }
    n := Cast[u64](src.Len())
    if offset > TestExtMemLen || n > (TestExtMemLen -% offset) {
        return false
    }
    // Verify expected sentinel write `[0x78, 0x56, 0x34, 0x12]` at offset 16 (LE 0x12345678).
    if offset == 16 && n == 4 {
        return src[0] == 0x78 && src[1] == 0x56 && src[2] == 0x34 && src[3] == 0x12
    }
    return true
}

/// Allocates a TypedArray cell of `inst_type` viewing `ab_w` starting at `byte_offset` with `elem_len` elements.
MakeWasmTestTa(env: mut runtime.Env, inst_type: u16, ab_w: word.Value, byte_offset: u64, elem_len: u64): ?word.Value {
    t := runtime.ReserveTopWith(env, &[ab_w]) else {
        return none
    }
    defer runtime.Release(env, t)
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(inst_type, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 4, env.realm.Subspace(), 0)) else {
        return none
    }
    rec := env.ss.GetShape(sid)
    ek := elements.KindTypedFirst +% Trunc[u8](inst_type -% cell.InstanceInt8Array)
    var h := runtime.HeapOf(mut *env.s)
    ta := closure.NewObjectCell(mut h, sid, &rec, ek, &closure.NoSlots) else {
        return none
    }
    if !h.InitValue(ta.idx, ta.size, cage.ObjectHeaderBytes, t.Load(&*env.vs, 0)) {
        return none
    }
    shift := match inst_type {
        cell.InstanceInt8Array | cell.InstanceUint8Array | cell.InstanceUint8ClampedArray { u64(0) }
        cell.InstanceInt16Array | cell.InstanceUint16Array | cell.InstanceFloat16Array { u64(1) }
        cell.InstanceInt32Array | cell.InstanceUint32Array | cell.InstanceFloat32Array { u64(2) }
        _ { u64(3) }
    }
    if !h.StoreRaw64(ta.idx, ta.size, cage.ObjectHeaderBytes +% 8, byte_offset) ||
        !h.StoreRaw64(ta.idx, ta.size, cage.ObjectHeaderBytes +% 16, elem_len << shift) ||
        !h.StoreRaw64(ta.idx, ta.size, cage.ObjectHeaderBytes +% 24, elem_len) {
        return none
    }
    return some(word.EncodeObjectUnchecked(ta.idx))
}

BodyWasmDataStoreBacking(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    t := runtime.ReserveTop(env, 6) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 1. Allocate an unshared DataCage backing store (64 bytes) and wrap it as a Wasm-owned ArrayBuffer.
    store_idx := env.realm.AllocateSharedStore(env.s.c, env.s.tbl, 64, 64, 0) else {
        ck.That(false)
        return
    }
    ab := NewDataStoreArrayBuffer(env, store_idx, 64, 64, true, true)
    ck.That(IsArrayBufferObj(&*env, ab))
    t.Store(mut *env.vs, 0, ab)
    ab_idx := word.RefIndex(t.Load(&*env.vs, 0))
    ck.That(IsDataStoreBuffer(&*env, ab_idx) && HasFixedDetachKey(&*env, ab_idx) && IsWasmOwnedBuffer(&*env, ab_idx))
    ck.That(BufferDataStoreIdx(&*env, ab_idx).raw == store_idx.raw)
    ck.That(BufferStoreIdx(&*env, ab_idx) == 0)
    ck.That(CallAb(env, "get byteLength", t.Load(&*env.vs, 0), &None) == word.BoxInt32(64))
    ck.That(CallAb(env, "get maxByteLength", t.Load(&*env.vs, 0), &None) == word.BoxInt32(64))
    ck.That(CallAb(env, "get detached", t.Load(&*env.vs, 0), &None) == word.False)
    ck.That(CallAb(env, "get resizable", t.Load(&*env.vs, 0), &None) == word.False)

    // 2. Read/write via Uint8Array, Int32Array, Float64Array (runtime TypedArray element paths) and DataView.
    u8_ta := MakeWasmTestTa(env, cell.InstanceUint8Array, t.Load(&*env.vs, 0), 0, 64) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, u8_ta)
    i32_ta := MakeWasmTestTa(env, cell.InstanceInt32Array, t.Load(&*env.vs, 0), 0, 16) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 2, i32_ta)
    f64_ta := MakeWasmTestTa(env, cell.InstanceFloat64Array, t.Load(&*env.vs, 0), 8, 7) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 3, f64_ta)
    dv := NewDv(env, &[t.Load(&*env.vs, 0)])
    t.Store(mut *env.vs, 4, dv)

    // Write via Int32Array & Float64Array, read back through Uint8Array, DataView, and raw DataCage.
    ck.That(runtime.TypedArraySetElement(env, word.RefIndex(t.Load(&*env.vs, 2)), cell.InstanceInt32Array, 0.0, word.BoxInt32(0x1122_3344)) == word.True)
    ck.That(runtime.TypedArraySetElement(env, word.RefIndex(t.Load(&*env.vs, 3)), cell.InstanceFloat64Array, 0.0, word.Box(-12.75)) == word.True)
    ck.That(runtime.TypedArrayGetElement(env, word.RefIndex(t.Load(&*env.vs, 1)), cell.InstanceUint8Array, 0.0) == word.BoxInt32(0x44))
    ck.That(runtime.TypedArrayGetElement(env, word.RefIndex(t.Load(&*env.vs, 1)), cell.InstanceUint8Array, 3.0) == word.BoxInt32(0x11))
    ck.That(CallDv(env, "getInt32", t.Load(&*env.vs, 4), &[word.BoxInt32(0), word.True]) == word.BoxInt32(0x1122_3344))
    ck.That(CallDv(env, "getInt32", t.Load(&*env.vs, 4), &[word.BoxInt32(0), word.False]) == word.BoxInt32(0x4433_2211))
    ck.That(CallDv(env, "getFloat64", t.Load(&*env.vs, 4), &[word.BoxInt32(8), word.True]) == word.Box(-12.75))

    // Write through DataView and read back through TypedArray.
    _ = CallDv(env, "setInt32", t.Load(&*env.vs, 4), &[word.BoxInt32(4), word.BoxInt32(-98765), word.True])
    ck.That(runtime.TypedArrayGetElement(env, word.RefIndex(t.Load(&*env.vs, 2)), cell.InstanceInt32Array, 1.0) == word.BoxInt32(-98765))

    // 3. ArrayBuffer.prototype.slice copies bytes cleanly into a standard heap-backed ArrayBuffer.
    sl := CallAb(env, "slice", t.Load(&*env.vs, 0), &[word.BoxInt32(0), word.BoxInt32(16)])
    ck.That(IsArrayBufferObj(&*env, sl))
    t.Store(mut *env.vs, 5, sl)
    sl_dv := NewDv(env, &[t.Load(&*env.vs, 5)])
    ck.That(CallDv(env, "getInt32", sl_dv, &[word.BoxInt32(0), word.True]) == word.BoxInt32(0x1122_3344))
    ck.That(CallDv(env, "getFloat64", sl_dv, &[word.BoxInt32(8), word.True]) == word.Box(-12.75))

    // 4. Overlapping MoveArrayBufferBytes preserves bytes inside DataStore.
    ck.That(MoveArrayBufferBytes(&*env, word.RefIndex(t.Load(&*env.vs, 0)), 20, 0, 8) == word.True)
    ck.That(CallDv(env, "getInt32", t.Load(&*env.vs, 4), &[word.BoxInt32(20), word.True]) == word.BoxInt32(0x1122_3344))
    ck.That(CallDv(env, "getInt32", t.Load(&*env.vs, 4), &[word.BoxInt32(24), word.True]) == word.BoxInt32(-98765))

    // 5. transfer() and transferToFixedLength() throw TypeError when fixed_detach_key is set; buffer stays attached.
    ck.That(ThrewType(env, CallAb(env, "transfer", t.Load(&*env.vs, 0), &None)))
    ck.That(ThrewType(env, CallAb(env, "transferToFixedLength", t.Load(&*env.vs, 0), &None)))
    ck.That(!DetachArrayBuffer(env, word.RefIndex(t.Load(&*env.vs, 0))))
    ck.That(CallAb(env, "get detached", t.Load(&*env.vs, 0), &None) == word.False)
    ck.That(CallAb(env, "get byteLength", t.Load(&*env.vs, 0), &None) == word.BoxInt32(64))

    // 6. Halo moving nursery GC + HV1 walk verifies 32-byte InstanceArrayBuffer cells cleanly.
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    v := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    vh := cx.NoVerifyHooks
    hr := walk.Walk(a, &v, &vh) else {
        ck.That(false)
        return
    }
    ck.That(hr.Ok())

    // 7. DetachWasmArrayBuffer immediately detaches ab and all views WITHOUT freeing/decommitting DataCage pages.
    DetachWasmArrayBuffer(env, t.Load(&*env.vs, 0))
    ck.That(CallAb(env, "get detached", t.Load(&*env.vs, 0), &None) == word.True)
    ck.That(CallAb(env, "get byteLength", t.Load(&*env.vs, 0), &None) == word.BoxInt32(0))
    ck.That(CallDv(env, "get byteLength", t.Load(&*env.vs, 4), &None) == word.BoxInt32(0))
    ck.That(CallDv(env, "get byteOffset", t.Load(&*env.vs, 4), &None) == word.BoxInt32(0))
    ck.That(ThrewType(env, CallDv(env, "getUint8", t.Load(&*env.vs, 4), &[word.BoxInt32(0)])))
    ck.That(runtime.TypedArrayGetElement(env, word.RefIndex(t.Load(&*env.vs, 2)), cell.InstanceInt32Array, 0.0) == word.Undefined)

    // Underlying data.Stores bytes remain intact and committed!
    sv := env.realm.SharedStoreView(store_idx)
    ck.That(sv.byte_len == 64 && env.s.c.DataLoad32(sv.offset) == 0x1122_3344)
    ab2 := NewDataStoreArrayBuffer(env, store_idx, 64, 64, true, true)
    t.Store(mut *env.vs, 5, ab2)
    dv2 := NewDv(env, &[t.Load(&*env.vs, 5)])
    ck.That(CallDv(env, "getInt32", dv2, &[word.BoxInt32(0), word.True]) == word.BoxInt32(0x1122_3344))
    ck.That(CallDv(env, "getFloat64", dv2, &[word.BoxInt32(8), word.True]) == word.Box(-12.75))
}

BodyWasmExternalMemBacking(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    t := runtime.ReserveTop(env, 4) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    var wh := runtime.WasmHooks.Default()
    wh.ctx = TestExtMemCtx
    wh.mem_read_fn = ExtTestMemRead
    wh.mem_write_fn = ExtTestMemWrite
    env.SetWasmHooks(some(wh))
    defer env.SetWasmHooks(none)

    ab := NewExternalWasmArrayBuffer(env, TestExtMemId, TestExtMemLen, TestExtMemLen)
    ck.That(IsArrayBufferObj(&*env, ab))
    t.Store(mut *env.vs, 0, ab)
    ab_idx := word.RefIndex(t.Load(&*env.vs, 0))
    ck.That(IsExternalMemBuffer(&*env, ab_idx) && HasFixedDetachKey(&*env, ab_idx) && IsWasmOwnedBuffer(&*env, ab_idx))
    ck.That(BufferExternalMemId(&*env, ab_idx) == TestExtMemId)
    ck.That(CallAb(env, "get byteLength", t.Load(&*env.vs, 0), &None) == word.BoxInt32(128))

    // DataView & TypedArray reads delegate cleanly through WasmHooks.MemRead.
    dv := NewDv(env, &[t.Load(&*env.vs, 0)])
    t.Store(mut *env.vs, 1, dv)
    b0 := ExtTestByte(TestExtMemCtx, TestExtMemId, 0)
    b1 := ExtTestByte(TestExtMemCtx, TestExtMemId, 1)
    ck.That(CallDv(env, "getUint8", t.Load(&*env.vs, 1), &[word.BoxInt32(0)]) == word.BoxInt32(i32(b0)))
    ck.That(CallDv(env, "getUint16", t.Load(&*env.vs, 1), &[word.BoxInt32(0), word.True]) == word.BoxInt32(i32(u16(b0) | (u16(b1) << 8))))
    u8_ta := MakeWasmTestTa(env, cell.InstanceUint8Array, t.Load(&*env.vs, 0), 0, 128) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 2, u8_ta)
    ck.That(runtime.TypedArrayGetElement(env, word.RefIndex(t.Load(&*env.vs, 2)), cell.InstanceUint8Array, 5.0) == word.BoxInt32(i32(ExtTestByte(TestExtMemCtx, TestExtMemId, 5))))

    // Write delegates through WasmHooks.MemWrite (validated for LE 0x12345678 at offset 16).
    ck.That(CallDv(env, "setInt32", t.Load(&*env.vs, 1), &[word.BoxInt32(16), word.BoxInt32(0x1234_5678), word.True]) == word.Undefined)

    // slice() copies from ExternalMem into a normal ArrayBuffer; transfer() throws TypeError.
    sl := CallAb(env, "slice", t.Load(&*env.vs, 0), &[word.BoxInt32(4), word.BoxInt32(8)])
    t.Store(mut *env.vs, 3, sl)
    sl_dv := NewDv(env, &[t.Load(&*env.vs, 3)])
    ck.That(CallDv(env, "getUint8", sl_dv, &[word.BoxInt32(0)]) == word.BoxInt32(i32(ExtTestByte(TestExtMemCtx, TestExtMemId, 4))))
    ck.That(ThrewType(env, CallAb(env, "transfer", t.Load(&*env.vs, 0), &None)))

    // DetachWasmArrayBuffer detaches cleanly.
    DetachWasmArrayBuffer(env, t.Load(&*env.vs, 0))
    ck.That(CallAb(env, "get detached", t.Load(&*env.vs, 0), &None) == word.True)
    ck.That(CallAb(env, "get byteLength", t.Load(&*env.vs, 0), &None) == word.BoxInt32(0))

    // 2 GiB+ page-scaled external Wasm memory metadata encodes and decodes exact byte lengths.
    big := NewExternalWasmArrayBuffer(env, 9, 0x8000_0000, 0xC000_0000)
    ck.That(IsArrayBufferObj(&*env, big))
    big_idx := word.RefIndex(big)
    ck.That(ArrayBufferByteLength(&*env, big_idx) == 0x8000_0000)
    ck.That(ArrayBufferMaxByteLength(&*env, big_idx) == 0xC000_0000)
}

test "W1D DataStore-backed ArrayBuffer: TypedArray/DataView/slice/transfer-reject/DetachWasmArrayBuffer/HV1" (sys: &System) {
    Assert(try WithEnv(sys, BodyWasmDataStoreBacking))
}

test "W1D ExternalMem-backed ArrayBuffer via WasmHooks and 2 GiB+ page-scaled metadata" (sys: &System) {
    Assert(try WithEnv(sys, BodyWasmExternalMemBacking))
}
