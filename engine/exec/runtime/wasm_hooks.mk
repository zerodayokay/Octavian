import oct_heap.word

// CS41 WebAssembly backend hooks seam on `runtime.Env` (W1D, L-677).
//
// `oct_exec` never imports `oct_jit` (`CS41`). Instead, the Wasm compiler/JIT backend installs a `WasmHooks`
// value into the agent's environment via `env.SetWasmHooks(...)`, matching the `TierHooks` pattern (`L-424`).
// Every callback is a plain safe Mk function pointer taking an opaque `ctx: uint` handle.

/// Result of compiling/registering a validated WebAssembly module binary in the backend.
export struct WasmCompileResult {
    /// True when compilation/registration succeeded and `handle` names the compiled module.
    export ok: bool
    /// Backend module handle (0 when `ok` is false).
    export handle: u32
}

/// Callback signature for compiling/registering a validated WebAssembly module binary.
export type WasmCompileModuleFn = fn(uint, mut Env, []u8): WasmCompileResult

/// Callback signature for invoking a compiled `CodeKindFnWasm` function.
/// Arguments are `(ctx, env, fn_index, instance_id, fp)`, where `fp` is the args-only VM stack frame base
/// holding all GC-rooted bound and call arguments (`ArgCount(&*env, fp)`, `Arg(&*env, fp, i)`).
export type WasmCallFn = fn(uint, mut Env, u32, u32, u64): word.Value

/// Callback signature for safe byte/slice reads from an external/guarded `WasmLinearRegion` backing memory.
export type WasmMemReadFn = fn(uint, u32, u64, mut []u8): bool

/// Callback signature for safe byte/slice writes to an external/guarded `WasmLinearRegion` backing memory.
export type WasmMemWriteFn = fn(uint, u32, u64, []u8): bool

/// Callback signature for releasing backend resources associated with a compiled WebAssembly module handle.
export type WasmDropModuleFn = fn(uint, u32): void

/// Callback signature for allocating a 10 GiB hardware-guarded `WasmLinearRegion` (`(ctx, initial_pages, max_pages) -> mem_id`, 0 on failure/cap).
export type WasmAllocMemFn = fn(uint, u32, u32): u32

/// Callback signature for growing a guarded `WasmLinearRegion` in place (`(ctx, mem_id, delta_pages) -> old_pages` or `-1` on failure).
export type WasmGrowMemFn = fn(uint, u32, u32): i64

/// Callback signature for querying the live byte length of a guarded `WasmLinearRegion` (`(ctx, mem_id) -> byte_len`, 0 if invalid).
export type WasmMemByteLenFn = fn(uint, u32): u64

/// Default no-op module compile callback returning failure.
export NoOpWasmCompileModule(ctx: uint, env: mut Env, bytes: []u8): WasmCompileResult {
    _ = ctx
    _ = env
    _ = bytes
    return WasmCompileResult(ok: false, handle: 0)
}

/// Default no-op Wasm invocation callback reporting an internal error.
export NoOpWasmCall(ctx: uint, env: mut Env, fn_index: u32, instance_id: u32, fp: u64): word.Value {
    _ = ctx
    _ = fn_index
    _ = instance_id
    _ = fp
    return InternalIn(env)
}

/// Default no-op external Wasm linear-memory read callback returning false.
export NoOpWasmMemRead(ctx: uint, mem_id: u32, offset: u64, dst: mut []u8): bool {
    _ = ctx
    _ = mem_id
    _ = offset
    _ = dst
    return false
}

/// Default no-op external Wasm linear-memory write callback returning false.
export NoOpWasmMemWrite(ctx: uint, mem_id: u32, offset: u64, src: []u8): bool {
    _ = ctx
    _ = mem_id
    _ = offset
    _ = src
    return false
}

/// Default no-op module drop callback.
export NoOpWasmDropModule(ctx: uint, handle: u32) {
    _ = ctx
    _ = handle
}

/// Default no-op guarded linear-memory allocation callback returning 0 (triggers DataStore fallback).
export NoOpWasmAllocMem(ctx: uint, initial_pages: u32, max_pages: u32): u32 {
    _ = ctx
    _ = initial_pages
    _ = max_pages
    return 0
}

/// Default no-op guarded linear-memory grow callback returning -1.
export NoOpWasmGrowMem(ctx: uint, mem_id: u32, delta_pages: u32): i64 {
    _ = ctx
    _ = mem_id
    _ = delta_pages
    return -1
}

/// Default no-op guarded linear-memory byte-length callback returning 0.
export NoOpWasmMemByteLen(ctx: uint, mem_id: u32): u64 {
    _ = ctx
    _ = mem_id
    return 0
}

/// CS41 hook block through which `oct_exec` invokes the WebAssembly compiler/runtime backend without importing `oct_jit`.
export struct WasmHooks {
    /// Opaque backend context pointer/handle passed back to every callback.
    export ctx: uint
    /// Compiles and registers a validated WebAssembly module binary.
    export compile_module_fn: WasmCompileModuleFn
    /// Invokes a compiled `CodeKindFnWasm` function on a Wasm instance.
    export call_wasm_fn: WasmCallFn
    /// Reads bytes safely from an external/guarded `WasmLinearRegion`.
    export mem_read_fn: WasmMemReadFn
    /// Writes bytes safely into an external/guarded `WasmLinearRegion`.
    export mem_write_fn: WasmMemWriteFn
    /// Releases backend state associated with a compiled Wasm module handle.
    export drop_module_fn: WasmDropModuleFn
    /// Allocates a 10 GiB hardware-guarded `WasmLinearRegion` returning a 1-based `mem_id` (0 on failure/cap).
    export alloc_mem_fn: WasmAllocMemFn
    /// Grows an allocated guarded `WasmLinearRegion` in place without moving its base address.
    export grow_mem_fn: WasmGrowMemFn
    /// Returns the current committed byte length of an allocated guarded `WasmLinearRegion`.
    export mem_byte_len_fn: WasmMemByteLenFn
}

/// Returns a `WasmHooks` table populated with safe no-op callbacks.
export WasmHooks.Default(): WasmHooks {
    return WasmHooks(
        ctx: 0,
        compile_module_fn: NoOpWasmCompileModule,
        call_wasm_fn: NoOpWasmCall,
        mem_read_fn: NoOpWasmMemRead,
        mem_write_fn: NoOpWasmMemWrite,
        drop_module_fn: NoOpWasmDropModule,
        alloc_mem_fn: NoOpWasmAllocMem,
        grow_mem_fn: NoOpWasmGrowMem,
        mem_byte_len_fn: NoOpWasmMemByteLen,
    )
}

/// Compiles/registers a validated Wasm module binary through the installed backend hook.
export WasmHooks.CompileModule(&self, env: mut Env, bytes: []u8): WasmCompileResult {
    f := self.compile_module_fn
    return f(self.ctx, env, bytes)
}

/// Invokes a compiled `CodeKindFnWasm` function through the installed backend hook with GC-rooted frame `fp`.
export WasmHooks.CallWasm(&self, env: mut Env, fn_index: u32, instance_id: u32, fp: u64): word.Value {
    f := self.call_wasm_fn
    return f(self.ctx, env, fn_index, instance_id, fp)
}

/// Reads `dst.Len()` bytes starting at `offset` from external/guarded Wasm memory `mem_id`.
export WasmHooks.MemRead(&self, mem_id: u32, offset: u64, dst: mut []u8): bool {
    f := self.mem_read_fn
    return f(self.ctx, mem_id, offset, dst)
}

/// Writes `src` bytes starting at `offset` into external/guarded Wasm memory `mem_id`.
export WasmHooks.MemWrite(&self, mem_id: u32, offset: u64, src: []u8): bool {
    f := self.mem_write_fn
    return f(self.ctx, mem_id, offset, src)
}

/// Releases backend state for compiled Wasm module `handle`.
export WasmHooks.DropModule(&self, handle: u32) {
    f := self.drop_module_fn
    f(self.ctx, handle)
}

/// Allocates a 10 GiB guarded `WasmLinearRegion` with `(initial_pages, max_pages)`, returning 1-based `mem_id` or 0.
export WasmHooks.AllocMem(&self, initial_pages: u32, max_pages: u32): u32 {
    f := self.alloc_mem_fn
    return f(self.ctx, initial_pages, max_pages)
}

/// Grows guarded `WasmLinearRegion` `mem_id` in place by `delta_pages`, returning `i64(old_pages)` or `-1` on failure.
export WasmHooks.GrowMem(&self, mem_id: u32, delta_pages: u32): i64 {
    f := self.grow_mem_fn
    return f(self.ctx, mem_id, delta_pages)
}

/// Returns the current committed byte length of guarded `WasmLinearRegion` `mem_id`, or `0` if invalid.
export WasmHooks.MemByteLen(&self, mem_id: u32): u64 {
    f := self.mem_byte_len_fn
    return f(self.ctx, mem_id)
}

/// Returns the installed WebAssembly backend hooks for `self`, or `none` when no Wasm backend is attached.
export Env.WasmHooks(&self): ?WasmHooks {
    return self.jobs.wasm_hooks
}

/// Installs or clears the WebAssembly backend hooks for `self` (CS41 seam).
export Env.SetWasmHooks(mut self, hooks: ?WasmHooks) {
    self.jobs.wasm_hooks = hooks
}
