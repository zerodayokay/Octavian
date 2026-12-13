// `WebAssembly.Module` constructor and static inspection methods (`exports`, `imports`, `customSections`).
// Stores validated module bytes inside `InstanceWasmModule`'s `OffElements` (`LayoutInt32Store`),
// exact byte length in `OffWasmHandle` low 32 bits, and optional `WasmHooks` backend handle in high 32 bits.

import builtins.buffer
import builtins.object
import front_wasm = oct_front.wasm
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import oct_object.shape
import runtime

/// Fixed byte size of an `InstanceWasmModule` cell with 0 inline property slots (16 + 8 = 24).
const WasmModuleCellBytes: u64 = cage.ObjectHeaderBytes +% 8

/// True iff `v` is a `WebAssembly.Module` object (`cell.InstanceWasmModule`).
IsWasmModuleObj(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    return env.ss.GetShape(sid).instance_type == cell.InstanceWasmModule
}

/// Checks `v` is a `WebAssembly.Module`, returning its cage index or `none` with `TypeError` pending.
RequireWasmModule(env: mut runtime.Env, v: word.Value, msg: str): ?u32 {
    if !IsWasmModuleObj(&*env, v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    return some(word.RefIndex(v))
}

/// Reads the validated Wasm binary bytes stored inside `InstanceWasmModule` cell `mod_idx` into `alloc`.
ReadWasmModuleBytes(env: &runtime.Env, alloc: &Alloc, mod_idx: u32): OutOfMemory!HeapList[u8] from alloc {
    handle := env.s.bt.CellLoadValue(env.s.c, mod_idx, WasmModuleCellBytes, cell.OffWasmHandle)
    byte_len := Trunc[u32](handle & 0xFFFF_FFFF)
    var out := HeapList[u8].New(alloc)
    onerr out.Free(alloc)
    if byte_len == 0 {
        return out
    }
    store_idx := env.s.bt.CellLoadRef32(env.s.c, mod_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store_idx == 0 {
        return out
    }
    store_size := buffer.BufferStoreSize(env, store_idx)
    try out.Reserve(alloc, Cast[int](byte_len))
    var i: u32 = 0
    for i < byte_len {
        try out.Push(alloc, buffer.ReadByte(env, store_idx, store_size, u64(i)))
        i = i +% 1
    }
    return out
}

/// Validates `t[src_slot]` (`BufferSource`), compiles via optional `env.WasmHooks()`, and allocates an
/// `InstanceWasmModule` rooted into `t[out_slot]` using `t[proto_slot]` (`new_target` or `word.Undefined`).
CompileModuleFromSource(
    env: mut runtime.Env,
    t: &runtime.Temps,
    out_slot: u64,
    proto_slot: u64,
    src_slot: u64,
): word.Value {
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    alloc := sc.Alloc()
    src_val := t.Load(&*env.vs, src_slot)
    var bytes := ExtractBufferSourceBytes(env, alloc, src_val) else {
        return word.Exc
    }
    defer bytes.Free(alloc)

    var validated := front_wasm.ValidateModule(alloc, bytes.Items()) else err {
        return ThrowCompileError(env, front_wasm.WasmErrorMessage(err))
    }
    validated.Free(alloc)

    // Notify optional JIT backend hook (CS41) if attached.
    var backend_handle: u32 = 0
    if hooks := env.WasmHooks() {
        cr := hooks.CompileModule(env, bytes.Items())
        if cr.ok {
            backend_handle = cr.handle
        }
    }

    nt := t.Load(&*env.vs, proto_slot)
    proto := if word.IsObject(nt) {
        runtime.IntrinsicConstructorPrototype(env, nt, realm.IntrinsicId.WebAssemblyModule, realm.IntrinsicId.WebAssemblyModuleProto)
    } else {
        word.Undefined
    }
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, proto_slot, proto)
    if !buffer.AllocWithProto(env, t, out_slot, proto_slot, cell.InstanceWasmModule, 1, realm.IntrinsicId.WebAssemblyModuleProto) {
        return word.Exc
    }

    blen := Cast[u64](bytes.Len())
    words := buffer.BufferStoreWords(blen)
    if words > 0 {
        var h := runtime.HeapOf(mut *env.s)
        sv := elements.NewLatticeStore(mut h, elements.KindPackedInt32, words, words, 0) else {
            return runtime.InternalIn(env)
        }
        var wi: u32 = 0
        for wi < words {
            _ = env.s.bt.CellStoreRef32(env.s.c, sv.idx, sv.size, elements.StoreHeaderBytes +% (u64(wi) << 2), 0)
            wi = wi +% 1
        }
        if !env.s.bt.CellWriteBytes(env.s.c, sv.idx, sv.size, elements.StoreHeaderBytes, bytes.Items()) {
            return runtime.InternalIn(env)
        }
        var h2 := runtime.HeapOf(mut *env.s)
        if !h2.StoreRef32(word.RefIndex(t.Load(&*env.vs, out_slot)), cage.ObjectHeaderBytes, cage.OffElements, sv.idx) {
            return runtime.InternalIn(env)
        }
    }
    packed := (blen & 0xFFFF_FFFF) | (u64(backend_handle) << 32)
    if !env.s.bt.CellStoreValue(env.s.c, word.RefIndex(t.Load(&*env.vs, out_slot)), WasmModuleCellBytes, cell.OffWasmHandle, packed) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, out_slot)
}

ModuleCtorBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly.Module must be invoked with 'new'")
    }
    t.Store(mut *env.vs, 1, nt)
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 0))
    return CompileModuleFromSource(env, t, 0, 1, 2)
}

/// The native of `new WebAssembly.Module(bytes)`.
export WebAssemblyModuleConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 3, ModuleCtorBody)
}

ExportKindStr(k: front_wasm.ExportKind): str {
    return match k {
        .Func { "function" }
        .Table { "table" }
        .Memory { "memory" }
        .Global { "global" }
    }
}

ImportDescKindStr(d: front_wasm.ImportDesc): str {
    return match d {
        .Func(type_idx: _) { "function" }
        .Table(table: _) { "table" }
        .Memory(mem: _) { "memory" }
        .Global(global: _) { "global" }
    }
}

ModuleExportsBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Temps: 0 module, 1 result Array, 2 entry object, 3 string value scratch.
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    _ = RequireWasmModule(env, t.Load(&*env.vs, 0), "WebAssembly.Module.exports requires a WebAssembly.Module") else {
        return word.Exc
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    alloc := sc.Alloc()
    var bytes := ReadWasmModuleBytes(&*env, alloc, word.RefIndex(t.Load(&*env.vs, 0))) else {
        return runtime.InternalIn(env)
    }
    defer bytes.Free(alloc)
    var m := front_wasm.DecodeModule(alloc, bytes.Items()) else {
        return runtime.InternalIn(env)
    }
    defer m.Free(alloc)

    arr := runtime.NewArrayIn(env)
    if word.IsSentinel(arr) {
        return arr
    }
    t.Store(mut *env.vs, 1, arr)

    for i in 0..m.exports.Len() {
        ex := &m.exports[i]
        entry := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
        if word.IsSentinel(entry) {
            return entry
        }
        t.Store(mut *env.vs, 2, entry)

        name_w := object.NewString(env, ex.name.Str().AsBytes())
        if word.IsSentinel(name_w) {
            return name_w
        }
        t.Store(mut *env.vs, 3, name_w)
        if !DefineDataProp(env, t, 2, "name", 3, shape.AttrDefaultData) {
            return word.Exc
        }

        kind_w := object.AtomString(env, ExportKindStr(ex.kind))
        if word.IsSentinel(kind_w) {
            return kind_w
        }
        t.Store(mut *env.vs, 3, kind_w)
        if !DefineDataProp(env, t, 2, "kind", 3, shape.AttrDefaultData) {
            return word.Exc
        }

        if !DefineArrayElem(env, t, 1, Trunc[u32](i), 2) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, 1)
}

/// The native of `WebAssembly.Module.exports(module)`.
export WebAssemblyModuleExports(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 4, ModuleExportsBody)
}

ModuleImportsBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Temps: 0 module, 1 result Array, 2 entry object, 3 string value scratch.
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    _ = RequireWasmModule(env, t.Load(&*env.vs, 0), "WebAssembly.Module.imports requires a WebAssembly.Module") else {
        return word.Exc
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    alloc := sc.Alloc()
    var bytes := ReadWasmModuleBytes(&*env, alloc, word.RefIndex(t.Load(&*env.vs, 0))) else {
        return runtime.InternalIn(env)
    }
    defer bytes.Free(alloc)
    var m := front_wasm.DecodeModule(alloc, bytes.Items()) else {
        return runtime.InternalIn(env)
    }
    defer m.Free(alloc)

    arr := runtime.NewArrayIn(env)
    if word.IsSentinel(arr) {
        return arr
    }
    t.Store(mut *env.vs, 1, arr)

    for i in 0..m.imports.Len() {
        imp := &m.imports[i]
        entry := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
        if word.IsSentinel(entry) {
            return entry
        }
        t.Store(mut *env.vs, 2, entry)

        mod_w := object.NewString(env, imp.module_name.Str().AsBytes())
        if word.IsSentinel(mod_w) {
            return mod_w
        }
        t.Store(mut *env.vs, 3, mod_w)
        if !DefineDataProp(env, t, 2, "module", 3, shape.AttrDefaultData) {
            return word.Exc
        }

        name_w := object.NewString(env, imp.name.Str().AsBytes())
        if word.IsSentinel(name_w) {
            return name_w
        }
        t.Store(mut *env.vs, 3, name_w)
        if !DefineDataProp(env, t, 2, "name", 3, shape.AttrDefaultData) {
            return word.Exc
        }

        kind_w := object.AtomString(env, ImportDescKindStr(imp.desc))
        if word.IsSentinel(kind_w) {
            return kind_w
        }
        t.Store(mut *env.vs, 3, kind_w)
        if !DefineDataProp(env, t, 2, "kind", 3, shape.AttrDefaultData) {
            return word.Exc
        }

        if !DefineArrayElem(env, t, 1, Trunc[u32](i), 2) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, 1)
}

/// The native of `WebAssembly.Module.imports(module)`.
export WebAssemblyModuleImports(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 4, ModuleImportsBody)
}

BytesEqual(a: []u8, b: []u8): bool {
    if a.Len() != b.Len() {
        return false
    }
    for i in 0..a.Len() {
        if a[i] != b[i] {
            return false
        }
    }
    return true
}

ModuleCustomSectionsBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Temps: 0 module, 1 sectionName, 2 result Array, 3 ArrayBuffer ctor, 4 ArrayBuffer out, 5 proto scratch.
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 1))
    _ = RequireWasmModule(env, t.Load(&*env.vs, 0), "WebAssembly.Module.customSections requires a WebAssembly.Module") else {
        return word.Exc
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    alloc := sc.Alloc()
    var want_name := CopyJsStringUtf8(env, t, 1, alloc) else {
        return word.Exc
    }
    defer want_name.Free(alloc)

    // Reload module index after ToString (CS38).
    var bytes := ReadWasmModuleBytes(&*env, alloc, word.RefIndex(t.Load(&*env.vs, 0))) else {
        return runtime.InternalIn(env)
    }
    defer bytes.Free(alloc)
    var m := front_wasm.DecodeModule(alloc, bytes.Items()) else {
        return runtime.InternalIn(env)
    }
    defer m.Free(alloc)

    arr := runtime.NewArrayIn(env)
    if word.IsSentinel(arr) {
        return arr
    }
    t.Store(mut *env.vs, 2, arr)
    t.Store(mut *env.vs, 3, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))

    var out_i: u32 = 0
    for i in 0..m.custom_sections.Len() {
        cs := &m.custom_sections[i]
        if BytesEqual(cs.name.Str().AsBytes(), want_name.Items()) {
            payload := cs.data.Items()
            ab := buffer.AllocateArrayBuffer(env, t, 3, 4, 5, Cast[u64](payload.Len()), false, 0)
            if word.IsSentinel(ab) {
                return ab
            }
            if payload.Len() > 0 {
                if !buffer.WriteArrayBufferSlice(&*env, word.RefIndex(t.Load(&*env.vs, 4)), 0, payload) {
                    return runtime.InternalIn(env)
                }
            }
            if !DefineArrayElem(env, t, 2, out_i, 4) {
                return word.Exc
            }
            out_i = out_i +% 1
        }
    }
    return t.Load(&*env.vs, 2)
}

/// The native of `WebAssembly.Module.customSections(module, sectionName)`.
export WebAssemblyModuleCustomSections(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 6, ModuleCustomSectionsBody)
}
