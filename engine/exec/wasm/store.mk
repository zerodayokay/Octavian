// Per-agent WebAssembly Core 2.0 + SIMD128 runtime store (`WasmStore`, `WasmMemory`, `WasmTable`,
// `WasmGlobal`, `WasmInstance`, `WasmFunc`, and `StoreExecHost` implementing `WasmHost`).
// 100% pure safe Mk (zero unsafe); backs linear memories with non-moving `cage.WasmLinearRegion`.

import front_wasm = oct_front.wasm
import oct_heap.cage

/// Owned WebAssembly linear memory backed by a non-moving `cage.WasmLinearRegion`.
export linear struct WasmMemory {
    /// Underlying OS virtual memory reservation (10 GiB guarded or exact explicit-bounds).
    export region: cage.WasmLinearRegion
    /// Initial page count requested at creation.
    export initial: u32
    /// Optional declared maximum page count (Core 2.0 caps all memories at 65,536 pages).
    export max: ?u32
    /// True iff this memory is declared shared.
    export shared: bool
}

impl Free for WasmMemory {
    Free(self, a: &Alloc) {
        _ = a
        WasmMemory(region, initial: _, max: _, shared: _) := self
        region.Release()
    }
}

/// Creates a new `WasmMemory` with `initial` pages and optional `max` pages.
/// When `prefer_guarded` is true, tries a 10 GiB hardware-guarded reservation first and falls back cleanly
/// to an exact unguarded reservation if OS virtual address space is exhausted.
export WasmMemory.New(initial: u32, max: ?u32, shared: bool, prefer_guarded: bool): WasmExecError!WasmMemory {
    eff_max := max else { cage.WasmMaxPages }
    if eff_max > cage.WasmMaxPages || initial > eff_max {
        fail WasmLinkError(message: "invalid memory limits")
    }
    var reg := if prefer_guarded {
        cage.NewWasmLinearRegion(initial, eff_max, true) else {
            cage.NewWasmLinearRegion(initial, eff_max, false) else {
                fail OutOfMemory
            }
        }
    } else {
        cage.NewWasmLinearRegion(initial, eff_max, false) else {
            fail OutOfMemory
        }
    }
    return WasmMemory(region: reg, initial: initial, max: max, shared: shared)
}

/// Returns the current page count of this linear memory.
export WasmMemory.Pages(&self): u32 {
    return self.region.Pages()
}

/// Returns the current committed byte length of this linear memory.
export WasmMemory.ByteLen(&self): u64 {
    return self.region.ByteLen()
}

/// Grows this linear memory by `delta` 64 KiB pages, returning `some(old_pages)` or `none`.
export WasmMemory.Grow(mut self, delta: u32): ?u32 {
    return self.region.Grow(delta)
}

/// Owned WebAssembly reference table (`funcref` or `externref`).
export linear struct WasmTable {
    /// Element reference type (`FuncRef` or `ExternRef`).
    export elem_type: front_wasm.RefType
    /// Initial declared element count.
    export min: u32
    /// Optional declared maximum element count.
    export max: ?u32
    /// Dense table elements.
    export elems: HeapList[WasmVal]
}

impl Free for WasmTable {
    Free(self, a: &Alloc) {
        WasmTable(elem_type: _, min: _, max: _, elems) := self
        elems.Free(a)
    }
}

/// Allocates a new `WasmTable` of `min` elements initialized to `init`.
export WasmTable.New(alloc: &Alloc, elem_type: front_wasm.RefType, min: u32, max: ?u32, init: WasmVal): WasmExecError!WasmTable from alloc {
    if m := max {
        if min > m {
            fail WasmLinkError(message: "table minimum exceeds maximum")
        }
    }
    if min > MaxTableSize {
        fail OutOfMemory
    }
    var elems := HeapList[WasmVal].New(alloc)
    onerr elems.Free(alloc)
    try elems.Reserve(alloc, Cast[int](min))
    var i: u32 = 0
    for i < min {
        try elems.Push(alloc, init)
        i = i +% 1
    }
    return WasmTable(elem_type: elem_type, min: min, max: max, elems: elems)
}

/// Returns the current element count of this table.
export WasmTable.Size(&self): u32 {
    return Trunc[u32](self.elems.Len())
}

/// Reads element `idx` from this table, or returns `none` if out of bounds.
export WasmTable.GetElem(&self, idx: u32): ?WasmVal {
    if Cast[int](idx) >= self.elems.Len() {
        return none
    }
    return some(self.elems[Cast[int](idx)])
}

/// Writes `val` to element `idx` of this table; returns false if out of bounds.
export WasmTable.SetElem(mut self, idx: u32, val: WasmVal): bool {
    if Cast[int](idx) >= self.elems.Len() {
        return false
    }
    self.elems[Cast[int](idx)] = val
    return true
}

/// Grows this table by `delta` elements initialized to `init`, returning `some(old_size)` or `none`.
export WasmTable.Grow(mut self, alloc: &Alloc, delta: u32, init: WasmVal): ?u32 {
    old := self.Size()
    if delta > MaxTableSize || old > MaxTableSize -% delta {
        return none
    }
    next := old +% delta
    if m := self.max {
        if next > m {
            return none
        }
    }
    self.elems.Reserve(alloc, Cast[int](next)) else {
        return none
    }
    var i: u32 = 0
    for i < delta {
        self.elems.Push(alloc, init) else {
            return none
        }
        i = i +% 1
    }
    return some(old)
}

/// Fills `n` elements starting at `dst` with `val`; returns false if out of bounds.
export WasmTable.Fill(mut self, dst: u32, val: WasmVal, n: u32): bool {
    sz := u64(self.Size())
    if u64(dst) > sz || u64(n) > (sz -% u64(dst)) {
        return false
    }
    var i: u32 = 0
    for i < n {
        self.elems[Cast[int](dst +% i)] = val
        i = i +% 1
    }
    return true
}

/// Overlap-safe copy of `n` elements within this table from `src` to `dst`; returns false if out of bounds.
export WasmTable.CopyWithin(mut self, dst: u32, src: u32, n: u32): bool {
    sz := u64(self.Size())
    if u64(dst) > sz || u64(n) > (sz -% u64(dst)) || u64(src) > sz || u64(n) > (sz -% u64(src)) {
        return false
    }
    if n == 0 || dst == src {
        return true
    }
    if dst <= src {
        var i: u32 = 0
        for i < n {
            self.elems[Cast[int](dst +% i)] = self.elems[Cast[int](src +% i)]
            i = i +% 1
        }
    } else {
        var i := n
        for i > 0 {
            i = i -% 1
            self.elems[Cast[int](dst +% i)] = self.elems[Cast[int](src +% i)]
        }
    }
    return true
}

/// Copies `n` elements from `src_tbl[src..src+n]` into `self[dst..dst+n]`; returns false if out of bounds.
export WasmTable.CopyFrom(mut self, src_tbl: &WasmTable, dst: u32, src: u32, n: u32): bool {
    dsz := u64(self.Size())
    ssz := u64(src_tbl.Size())
    if u64(dst) > dsz || u64(n) > (dsz -% u64(dst)) || u64(src) > ssz || u64(n) > (ssz -% u64(src)) {
        return false
    }
    var i: u32 = 0
    for i < n {
        self.elems[Cast[int](dst +% i)] = src_tbl.elems[Cast[int](src +% i)]
        i = i +% 1
    }
    return true
}

/// WebAssembly global variable entry.
export struct WasmGlobal {
    /// Declared value type and mutability.
    export ty: front_wasm.GlobalType
    /// Current runtime value.
    export val: WasmVal
}

/// Safe host function callback invoked by `WasmStore` when Wasm calls a registered host function.
/// Returns `none` on success (having written `results`), or `some(trap)` on trap/error.
export type HostFuncCallback = fn(uint, []WasmVal, mut []WasmVal): ?WasmTrap

/// Function implementation kind inside `WasmStore`.
export enum WasmFuncKind {
    /// Function defined by a module instance (`inst_id` and `mod_id` are 1-based handles; `def_idx` is 0-based in `codes`).
    Defined(inst_id: u32, mod_id: u32, def_idx: u32, type_idx: u32)
    /// Host callback registered via `WasmStore.AddHostFunc`.
    Host(cb: HostFuncCallback, ctx: uint)
}

/// Owned WebAssembly function instance inside `WasmStore`.
export linear struct WasmFunc {
    /// Defined Wasm body or host callback.
    export kind: WasmFuncKind
    /// Owned function signature for exact `call_indirect` and import-linking type checks.
    export sig: front_wasm.FuncType
}

impl Free for WasmFunc {
    Free(self, a: &Alloc) {
        WasmFunc(kind: _, sig) := self
        sig.Free(a)
    }
}

/// Validated `WasmModule` paired with its precomputed O(1) `ControlMap`s (one per defined function body).
export linear struct WasmCompiledModule {
    /// Decoded and validated WebAssembly Core 2.0 + SIMD128 module IR.
    export module: front_wasm.WasmModule
    /// Precomputed control-flow target maps indexed 1-to-1 with `module.codes`.
    export control_maps: HeapList[ControlMap]
}

impl Free for WasmCompiledModule {
    Free(self, a: &Alloc) {
        WasmCompiledModule(module, control_maps) := self
        module.Free(a)
        control_maps.Free(a)
    }
}

/// Builds one `ControlMap` per defined function body in validated module `m`.
export BuildModuleControlMaps(alloc: &Alloc, m: &front_wasm.WasmModule): OutOfMemory!HeapList[ControlMap] from alloc {
    var cmaps := HeapList[ControlMap].New(alloc)
    onerr cmaps.Free(alloc)
    try cmaps.Reserve(alloc, m.codes.Len())
    for i in 0..m.codes.Len() {
        cm := try BuildControlMap(alloc, m.codes[i].code.Items())
        onerr cm.Free(alloc)
        try cmaps.Push(alloc, cm)
    }
    return cmaps
}

/// Builds a `WasmCompiledModule` (precomputing all `ControlMap`s) from an already-validated `WasmModule`.
/// On `OutOfMemory`, `m` is left intact for the caller to free.
export PrepareCompiledModule(alloc: &Alloc, m: front_wasm.WasmModule): OutOfMemory!WasmCompiledModule from alloc, m {
    cmaps := try BuildModuleControlMaps(alloc, &m)
    return WasmCompiledModule(module: m, control_maps: cmaps)
}

/// Live WebAssembly module instance inside `WasmStore`.
export linear struct WasmInstance {
    /// 1-based module handle inside `WasmStore.modules`.
    export module_id: u32
    /// 1-based function addresses (`0..TotalFuncs`).
    export func_addrs: HeapList[u32]
    /// 1-based memory addresses (`0..TotalMemories`).
    export mem_addrs: HeapList[u32]
    /// 1-based table addresses (`0..TotalTables`).
    export table_addrs: HeapList[u32]
    /// 1-based global addresses (`0..TotalGlobals`).
    export global_addrs: HeapList[u32]
    /// Evaluated element segment payloads (evaluated at instantiation per Core 2.0 4.5.3).
    export elem_vals: HeapList[HeapList[WasmVal]]
    /// Dropped flags for element segments.
    export elem_dropped: HeapList[bool]
    /// Dropped flags for data segments.
    export data_dropped: HeapList[bool]
    /// Optional compiled JIT module/instance handle (0 in pure interpreter mode).
    export jit_handle: u32
}

impl Free for WasmInstance {
    Free(self, a: &Alloc) {
        WasmInstance(
            module_id: _,
            func_addrs,
            mem_addrs,
            table_addrs,
            global_addrs,
            elem_vals,
            elem_dropped,
            data_dropped,
            jit_handle: _,
        ) := self
        func_addrs.Free(a)
        mem_addrs.Free(a)
        table_addrs.Free(a)
        global_addrs.Free(a)
        elem_vals.Free(a)
        elem_dropped.Free(a)
        data_dropped.Free(a)
    }
}

/// Mutable runtime entity tables of `WasmStore`, separated from immutable `modules` to permit disjoint borrows.
export linear struct WasmRuntimeState {
    /// Owned linear memories (1-based handle = index + 1).
    export memories: HeapList[WasmMemory]
    /// Owned reference tables (1-based handle = index + 1).
    export tables: HeapList[WasmTable]
    /// Owned global variables (1-based handle = index + 1).
    export globals: HeapList[WasmGlobal]
    /// Owned functions (1-based handle = index + 1).
    export funcs: HeapList[WasmFunc]
    /// Owned module instances (1-based handle = index + 1).
    export instances: HeapList[WasmInstance]
}

impl Free for WasmRuntimeState {
    Free(self, a: &Alloc) {
        WasmRuntimeState(memories, tables, globals, funcs, instances) := self
        memories.Free(a)
        tables.Free(a)
        globals.Free(a)
        funcs.Free(a)
        instances.Free(a)
    }
}

/// Per-agent WebAssembly Core 2.0 + SIMD128 runtime store (pure safe Mk, zero global state).
export linear struct WasmStore {
    /// Registered validated modules with precomputed control-flow maps (1-based handle = index + 1).
    export modules: HeapList[WasmCompiledModule]
    /// Live memories, tables, globals, functions, and instances.
    export rt: WasmRuntimeState
}

impl Free for WasmStore {
    Free(self, a: &Alloc) {
        WasmStore(modules, rt) := self
        modules.Free(a)
        rt.Free(a)
    }
}

/// Creates a new empty `WasmStore` backed by allocator `alloc`.
export WasmStore.New(alloc: &Alloc): WasmStore from alloc {
    return WasmStore(
        modules: HeapList[WasmCompiledModule].New(alloc),
        rt: WasmRuntimeState(
            memories: HeapList[WasmMemory].New(alloc),
            tables: HeapList[WasmTable].New(alloc),
            globals: HeapList[WasmGlobal].New(alloc),
            funcs: HeapList[WasmFunc].New(alloc),
            instances: HeapList[WasmInstance].New(alloc),
        ),
    )
}

/// Decodes, validates, and registers a WebAssembly binary module, returning its 1-based `module_id`.
export WasmStore.AddModule(mut self, alloc: &Alloc into self, bytes: []u8): WasmExecError!u32 {
    var m := front_wasm.ValidateModule(alloc, bytes) else err {
        match err {
            front_wasm.WasmDecodeError(offset, message) { fail WasmDecodeFail(offset: offset, message: message) }
            front_wasm.WasmValidateError(offset, message) { fail WasmDecodeFail(offset: offset, message: message) }
            OutOfMemory { fail OutOfMemory }
        }
    }
    cmaps := BuildModuleControlMaps(alloc, &m) else err {
        m.Free(alloc)
        fail err
    }
    var cm := WasmCompiledModule(module: m, control_maps: cmaps)
    onerr cm.Free(alloc)
    try self.modules.Push(alloc, cm)
    return Trunc[u32](self.modules.Len())
}

/// Registers an already-prepared `WasmCompiledModule`, returning its 1-based `module_id`.
export WasmStore.AddCompiledModule(mut self, alloc: &Alloc into self, cm: WasmCompiledModule into self): WasmExecError!u32 {
    try self.modules.Push(alloc, cm)
    return Trunc[u32](self.modules.Len())
}

/// Allocates a standalone linear memory in `self`, returning its 1-based `mem_id`.
export WasmStore.AddMemory(mut self, alloc: &Alloc into self, initial: u32, max: ?u32, shared: bool, prefer_guarded: bool): WasmExecError!u32 {
    mem := try WasmMemory.New(initial, max, shared, prefer_guarded)
    onerr mem.Free(alloc)
    try self.rt.memories.Push(alloc, mem)
    return Trunc[u32](self.rt.memories.Len())
}

/// Allocates a standalone reference table in `self`, returning its 1-based `table_id`.
export WasmStore.AddTable(mut self, alloc: &Alloc into self, elem_type: front_wasm.RefType, min: u32, max: ?u32, init: WasmVal): WasmExecError!u32 {
    tbl := try WasmTable.New(alloc, elem_type, min, max, init)
    onerr tbl.Free(alloc)
    try self.rt.tables.Push(alloc, tbl)
    return Trunc[u32](self.rt.tables.Len())
}

/// Allocates a standalone global variable in `self`, returning its 1-based `global_id`.
export WasmStore.AddGlobal(mut self, alloc: &Alloc into self, ty: front_wasm.GlobalType, val: WasmVal): WasmExecError!u32 {
    try self.rt.globals.Push(alloc, WasmGlobal(ty: ty, val: val))
    return Trunc[u32](self.rt.globals.Len())
}

/// Registers a host function callback in `self`, returning its 1-based `func_addr`.
export WasmStore.AddHostFunc(
    mut self,
    alloc: &Alloc into self,
    params: []front_wasm.ValType,
    results: []front_wasm.ValType,
    cb: HostFuncCallback,
    ctx: uint,
): WasmExecError!u32 {
    ps := try CopyValTypes(alloc, params)
    onerr ps.Free(alloc)
    rs := try CopyValTypes(alloc, results)
    onerr rs.Free(alloc)
    var f := WasmFunc(kind: WasmFuncKind.Host(cb: cb, ctx: ctx), sig: front_wasm.FuncType(params: ps, results: rs))
    onerr f.Free(alloc)
    try self.rt.funcs.Push(alloc, f)
    return Trunc[u32](self.rt.funcs.Len())
}

/// Returns a shared reference to the `WasmMemory` for 1-based `mem_id`, or `none`.
export WasmStore.Memory(&self, mem_id: u32): ?&WasmMemory from self {
    if mem_id == 0 || Cast[int](mem_id) > self.rt.memories.Len() {
        return none
    }
    return some(&self.rt.memories[Cast[int](mem_id -% 1)])
}

/// Returns a mutable reference to the `WasmMemory` for 1-based `mem_id`, or `none`.
export WasmStore.MemoryMut(mut self, mem_id: u32): ?mut WasmMemory from self {
    if mem_id == 0 || Cast[int](mem_id) > self.rt.memories.Len() {
        return none
    }
    return some(mut self.rt.memories[Cast[int](mem_id -% 1)])
}

/// Returns a shared reference to the `WasmTable` for 1-based `table_id`, or `none`.
export WasmStore.Table(&self, table_id: u32): ?&WasmTable from self {
    if table_id == 0 || Cast[int](table_id) > self.rt.tables.Len() {
        return none
    }
    return some(&self.rt.tables[Cast[int](table_id -% 1)])
}

/// Returns a mutable reference to the `WasmTable` for 1-based `table_id`, or `none`.
export WasmStore.TableMut(mut self, table_id: u32): ?mut WasmTable from self {
    if table_id == 0 || Cast[int](table_id) > self.rt.tables.Len() {
        return none
    }
    return some(mut self.rt.tables[Cast[int](table_id -% 1)])
}

/// Reads the `WasmGlobal` for 1-based `global_id`, or returns `none`.
export WasmStore.Global(&self, global_id: u32): ?WasmGlobal {
    if global_id == 0 || Cast[int](global_id) > self.rt.globals.Len() {
        return none
    }
    return some(self.rt.globals[Cast[int](global_id -% 1)])
}

/// Writes `val` to mutable global `global_id`; returns false if immutable, type-mismatched, or invalid.
export WasmStore.SetGlobal(mut self, global_id: u32, val: WasmVal): bool {
    if global_id == 0 || Cast[int](global_id) > self.rt.globals.Len() {
        return false
    }
    g := mut self.rt.globals[Cast[int](global_id -% 1)]
    if !g.ty.mutable || g.ty.val_type != val.kind {
        return false
    }
    g.val = val
    return true
}

/// Looks up exported entity `name` on 1-based instance `inst_id`, returning its kind and 1-based store address.
export WasmStore.FindExport(&self, inst_id: u32, name: str): ?WasmExportVal {
    if inst_id == 0 || Cast[int](inst_id) > self.rt.instances.Len() {
        return none
    }
    inst := &self.rt.instances[Cast[int](inst_id -% 1)]
    if inst.module_id == 0 || Cast[int](inst.module_id) > self.modules.Len() {
        return none
    }
    m := &self.modules[Cast[int](inst.module_id -% 1)].module
    for i in 0..m.exports.Len() {
        ex := &m.exports[i]
        if ex.name.Str() == name {
            idx := Cast[int](ex.index)
            return match ex.kind {
                .Func {
                    if idx < inst.func_addrs.Len() { some(WasmExportVal(kind: WasmExternalKind.Func, addr: inst.func_addrs[idx])) } else { none }
                }
                .Table {
                    if idx < inst.table_addrs.Len() { some(WasmExportVal(kind: WasmExternalKind.Table, addr: inst.table_addrs[idx])) } else { none }
                }
                .Memory {
                    if idx < inst.mem_addrs.Len() { some(WasmExportVal(kind: WasmExternalKind.Memory, addr: inst.mem_addrs[idx])) } else { none }
                }
                .Global {
                    if idx < inst.global_addrs.Len() { some(WasmExportVal(kind: WasmExternalKind.Global, addr: inst.global_addrs[idx])) } else { none }
                }
            }
        }
    }
    return none
}

// Constant-expression evaluation context during `WasmStore.Instantiate`.
struct StoreConstCtx {
    globals: &HeapList[WasmGlobal]
    global_addrs: &HeapList[u32]
    func_addrs: &HeapList[u32]
}

impl ConstEvalCtx for StoreConstCtx {
    GetConstGlobal(mut self, global_idx: u32): WasmVal {
        gi := Cast[int](global_idx)
        if gi >= self.global_addrs.Len() {
            return WasmVal.I32(0)
        }
        addr := self.global_addrs[gi]
        if addr == 0 || Cast[int](addr) > self.globals.Len() {
            return WasmVal.I32(0)
        }
        return self.globals[Cast[int](addr -% 1)].val
    }

    GetConstFuncRef(mut self, func_idx: u32): WasmVal {
        fi := Cast[int](func_idx)
        if fi >= self.func_addrs.Len() {
            return WasmVal.NullFuncRef()
        }
        return WasmVal.FuncRef(u64(self.func_addrs[fi]))
    }
}

/// Instantiates module `module_id` against positional `imports` (matching `module.imports` in order) per Core 2.0 4.5.3.
/// Allocates module-local memories/tables/globals/functions, evaluates and applies active element & data segments,
/// invokes the `start` function if present, and returns the 1-based `inst_id`.
export WasmStore.Instantiate(mut self, alloc: &Alloc into self, module_id: u32, imports: []WasmImportVal): WasmExecError!u32 {
    if module_id == 0 || Cast[int](module_id) > self.modules.Len() {
        fail WasmLinkError(message: "invalid module handle")
    }
    m := &self.modules[Cast[int](module_id -% 1)].module
    if imports.Len() != m.imports.Len() {
        fail WasmLinkError(message: "import count mismatch")
    }

    var func_addrs := HeapList[u32].New(alloc)
    onerr func_addrs.Free(alloc)
    var mem_addrs := HeapList[u32].New(alloc)
    onerr mem_addrs.Free(alloc)
    var table_addrs := HeapList[u32].New(alloc)
    onerr table_addrs.Free(alloc)
    var global_addrs := HeapList[u32].New(alloc)
    onerr global_addrs.Free(alloc)

    // 1. Type-check and collect all imports.
    for i in 0..m.imports.Len() {
        imp := &m.imports[i]
        got := imports[i]
        match imp.desc {
            .Func(type_idx) {
                if got.kind != WasmExternalKind.Func || got.addr == 0 || Cast[int](got.addr) > self.rt.funcs.Len() {
                    fail WasmLinkError(message: "incompatible function import")
                }
                want_ft := &m.types[Cast[int](type_idx)]
                got_ft := &self.rt.funcs[Cast[int](got.addr -% 1)].sig
                if !FuncTypesEqual(want_ft, got_ft) {
                    fail WasmLinkError(message: "incompatible import function signature")
                }
                try func_addrs.Push(alloc, got.addr)
            }
            .Table(table: tt) {
                if got.kind != WasmExternalKind.Table || got.addr == 0 || Cast[int](got.addr) > self.rt.tables.Len() {
                    fail WasmLinkError(message: "incompatible table import")
                }
                tbl := &self.rt.tables[Cast[int](got.addr -% 1)]
                if tbl.elem_type != tt.elem_type || !LimitsMatch(tbl.Size(), tbl.max, tt.limits) {
                    fail WasmLinkError(message: "incompatible table import type or limits")
                }
                try table_addrs.Push(alloc, got.addr)
            }
            .Memory(mem: mt) {
                if got.kind != WasmExternalKind.Memory || got.addr == 0 || Cast[int](got.addr) > self.rt.memories.Len() {
                    fail WasmLinkError(message: "incompatible memory import")
                }
                mem := &self.rt.memories[Cast[int](got.addr -% 1)]
                if !LimitsMatch(mem.Pages(), mem.max, mt.limits) {
                    fail WasmLinkError(message: "incompatible memory import limits")
                }
                try mem_addrs.Push(alloc, got.addr)
            }
            .Global(global: gt) {
                if got.kind != WasmExternalKind.Global || got.addr == 0 || Cast[int](got.addr) > self.rt.globals.Len() {
                    fail WasmLinkError(message: "incompatible global import")
                }
                g := self.rt.globals[Cast[int](got.addr -% 1)]
                if g.ty.val_type != gt.val_type || g.ty.mutable != gt.mutable {
                    fail WasmLinkError(message: "incompatible global import type or mutability")
                }
                try global_addrs.Push(alloc, got.addr)
            }
        }
    }

    inst_id := Trunc[u32](self.rt.instances.Len()) +% 1

    // 2. Allocate defined functions.
    for def_i in 0..m.func_type_indices.Len() {
        ti := m.func_type_indices[def_i]
        sig := try CloneFuncType(alloc, &m.types[Cast[int](ti)])
        onerr sig.Free(alloc)
        var wf := WasmFunc(
            kind: WasmFuncKind.Defined(inst_id: inst_id, mod_id: module_id, def_idx: Trunc[u32](def_i), type_idx: ti),
            sig: sig,
        )
        onerr wf.Free(alloc)
        try self.rt.funcs.Push(alloc, wf)
        try func_addrs.Push(alloc, Trunc[u32](self.rt.funcs.Len()))
    }

    // 3. Allocate defined tables.
    for ti in 0..m.tables.Len() {
        tt := m.tables[ti]
        init := match tt.elem_type {
            .FuncRef { WasmVal.NullFuncRef() }
            .ExternRef { WasmVal.NullExternRef() }
        }
        tbl := try WasmTable.New(alloc, tt.elem_type, tt.limits.min, tt.limits.max, init)
        onerr tbl.Free(alloc)
        try self.rt.tables.Push(alloc, tbl)
        try table_addrs.Push(alloc, Trunc[u32](self.rt.tables.Len()))
    }

    // 4. Allocate defined memories (unguarded exact-bounds default in standalone store to stay light on VA in multi-instance tests).
    for mi in 0..m.memories.Len() {
        mt := m.memories[mi]
        mem := try WasmMemory.New(mt.limits.min, mt.limits.max, false, false)
        onerr mem.Free(alloc)
        try self.rt.memories.Push(alloc, mem)
        try mem_addrs.Push(alloc, Trunc[u32](self.rt.memories.Len()))
    }

    // 5. Evaluate and allocate defined globals.
    for gi in 0..m.globals.Len() {
        gd := &m.globals[gi]
        var cctx := StoreConstCtx(globals: &self.rt.globals, global_addrs: &global_addrs, func_addrs: &func_addrs)
        v := try EvalConstExpr(alloc, mut cctx, &gd.init)
        try self.rt.globals.Push(alloc, WasmGlobal(ty: gd.global_type, val: v))
        try global_addrs.Push(alloc, Trunc[u32](self.rt.globals.Len()))
    }

    // 6. Evaluate all element segments (Core 2.0 4.5.3).
    var elem_vals := HeapList[HeapList[WasmVal]].New(alloc)
    onerr elem_vals.Free(alloc)
    var elem_dropped := HeapList[bool].New(alloc)
    onerr elem_dropped.Free(alloc)
    var data_dropped := HeapList[bool].New(alloc)
    onerr data_dropped.Free(alloc)
    for ei in 0..m.elements.Len() {
        seg := &m.elements[ei]
        var vals := HeapList[WasmVal].New(alloc)
        onerr vals.Free(alloc)
        try vals.Reserve(alloc, seg.init_exprs.Len())
        var cctx := StoreConstCtx(globals: &self.rt.globals, global_addrs: &global_addrs, func_addrs: &func_addrs)
        for j in 0..seg.init_exprs.Len() {
            ev := try EvalConstExpr(alloc, mut cctx, &seg.init_exprs[j])
            try vals.Push(alloc, ev)
        }
        try elem_vals.Push(alloc, vals)
        try elem_dropped.Push(alloc, seg.mode == front_wasm.ElemModeKind.Declarative)
    }
    for _ in 0..m.data_segments.Len() {
        try data_dropped.Push(alloc, false)
    }

    var inst := WasmInstance(
        module_id: module_id,
        func_addrs: func_addrs,
        mem_addrs: mem_addrs,
        table_addrs: table_addrs,
        global_addrs: global_addrs,
        elem_vals: elem_vals,
        elem_dropped: elem_dropped,
        data_dropped: data_dropped,
        jit_handle: 0,
    )
    onerr inst.Free(alloc)
    try self.rt.instances.Push(alloc, inst)

    // 7. Apply active element segments (`table.init` + `elem.drop`).
    for ei in 0..m.elements.Len() {
        seg := &m.elements[ei]
        if seg.mode == front_wasm.ElemModeKind.Active {
            inst_ref := &self.rt.instances[Cast[int](inst_id -% 1)]
            var cctx := StoreConstCtx(globals: &self.rt.globals, global_addrs: &inst_ref.global_addrs, func_addrs: &inst_ref.func_addrs)
            off := (try EvalConstExpr(alloc, mut cctx, &seg.offset_expr)).AsU32()
            n := Trunc[u32](inst_ref.elem_vals[ei].Len())
            if !StoreTableInit(mut self.rt, inst_id, seg.table_idx, Trunc[u32](ei), off, 0, n) {
                fail WasmTrapError(trap: WasmTrap.OutOfBoundsTable)
            }
            self.rt.instances[Cast[int](inst_id -% 1)].elem_dropped[ei] = true
        }
    }

    // 8. Apply active data segments (`memory.init` + `data.drop`).
    for di in 0..m.data_segments.Len() {
        seg := &m.data_segments[di]
        if seg.mode == front_wasm.DataModeKind.Active {
            inst_ref := &self.rt.instances[Cast[int](inst_id -% 1)]
            var cctx := StoreConstCtx(globals: &self.rt.globals, global_addrs: &inst_ref.global_addrs, func_addrs: &inst_ref.func_addrs)
            off := u64((try EvalConstExpr(alloc, mut cctx, &seg.offset_expr)).AsU32())
            n := Cast[u64](seg.data.Len())
            if !StoreMemInit(&self.modules, mut self.rt, inst_id, seg.mem_idx, Trunc[u32](di), off, 0, n) {
                fail WasmTrapError(trap: WasmTrap.OutOfBoundsMemory)
            }
            self.rt.instances[Cast[int](inst_id -% 1)].data_dropped[di] = true
        }
    }

    // 9. Execute start function if present.
    if start_idx := m.start_func {
        start_addr := self.rt.instances[Cast[int](inst_id -% 1)].func_addrs[Cast[int](start_idx)]
        var empty_args: [0]WasmVal = []
        var res := try self.CallFunc(alloc, start_addr, empty_args[..])
        res.Free(alloc)
    }

    return inst_id
}

/// Invokes function `func_addr` (1-based) in `self` with `args`, returning its result list or `WasmExecError`.
export WasmStore.CallFunc(mut self, alloc: &Alloc into self, func_addr: u32, args: []WasmVal): WasmExecError!HeapList[WasmVal] from alloc {
    if func_addr == 0 || Cast[int](func_addr) > self.rt.funcs.Len() {
        fail WasmTrapError(trap: WasmTrap.IndirectCallNull)
    }
    param_n := self.rt.funcs[Cast[int](func_addr -% 1)].sig.params.Len()
    result_n := self.rt.funcs[Cast[int](func_addr -% 1)].sig.results.Len()
    if args.Len() != param_n {
        fail WasmLinkError(message: "argument count mismatch")
    }
    var out := HeapList[WasmVal].New(alloc)
    onerr out.Free(alloc)
    try out.Reserve(alloc, result_n)
    for i in 0..result_n {
        rt := self.rt.funcs[Cast[int](func_addr -% 1)].sig.results[i]
        try out.Push(alloc, WasmVal.DefaultFor(rt))
    }
    var host := StoreExecHost(modules: &self.modules, rt: mut self.rt, alloc: alloc)
    if trap := host.InvokeExternal(alloc, u64(func_addr), args, out.ItemsMut(), 0) {
        fail WasmTrapError(trap: trap)
    }
    return out
}

/// Invokes exported function `name` of 1-based instance `inst_id` with `args`, returning its results.
export WasmStore.CallExport(mut self, alloc: &Alloc into self, inst_id: u32, name: str, args: []WasmVal): WasmExecError!HeapList[WasmVal] from alloc {
    ex := self.FindExport(inst_id, name) else {
        fail WasmLinkError(message: "export not found")
    }
    if ex.kind != WasmExternalKind.Func {
        fail WasmLinkError(message: "export is not a function")
    }
    return try self.CallFunc(alloc, ex.addr, args)
}
