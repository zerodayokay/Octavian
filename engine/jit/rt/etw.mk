// Why: Windows ETW profiling sessions need JIT method-load and method-unload events without C-ABI scheduler thunks or overhead when disabled.
// What: EtwMethodEventKind, EtwMethodEvent, EtwMethodSink, EtwEnableCallback, RegisterEtwProvider, UnregisterEtwProvider, query counters, and internal emission helpers.
// How: Passes EtwEnableCallback as a plain Win64 C-ABI function pointer, gates EventWrite behind atomic enabled/writer state, and drains in-flight writers before unregistering.

import oct_front.lumen
import oct_heap.cage
import oct_heap.trusted
import oct_object.string
import oct_platform.native
import oct_platform.vm
import std.atomic

type EtwEnableFn = fn(uint, u32, u8, u64, u64, uint, uint)

/// Kind of ETW JIT code lifecycle event.
export enum EtwMethodEventKind: u8 {
    Load
    Unload
}

/// Metadata emitted for one JIT code object installation or retirement.
export struct EtwMethodEvent {
    export kind: EtwMethodEventKind
    export code_addr: u64
    export code_size: u32
    export code_index: u32
    export fn_index: u32
    export code_kind: u8
    export name: str
}

/// Optional capture sink invoked alongside OS `EventWrite` for diagnostics and testing.
export type EtwMethodSink = fn(uint, &EtwMethodEvent): void

/// Win64 `PENABLECALLBACK` invoked by Windows ETW when a trace session enables, disables, or queries the Octavian
/// provider. Deliberately NOT `export extern` so Mk compiles it as a direct lock-free,
/// allocation-free, panic-free Win64 C-ABI function (`AddrTaken` / `fn(...)`) with no `RunFromC` scheduler thunk.
export EtwEnableCallback(
    source_id: uint,
    is_enabled: u32,
    level: u8,
    match_any: u64,
    match_all: u64,
    filter_data: uint,
    callback_ctx: uint,
) {
    _ = source_id
    _ = level
    _ = match_any
    _ = match_all
    _ = filter_data
    _ = callback_ctx
    vm.EtwSetEnabled(is_enabled != 0)
}

/// Registers the Octavian ETW provider once per process.
/// Safe and idempotent to call on first cluster creation and across multiple clusters/engines.
/// On Linux this transitions state idempotently as a no-op.
export RegisterEtwProvider(): bool {
    for {
        st := vm.EtwProviderState()
        if st == vm.EtwStatusRegistered {
            return true
        }
        if st == vm.EtwStatusUnregistered {
            if vm.EtwTryBeginRegister() {
                cb: EtwEnableFn = EtwEnableCallback
                cb_addr := EntBodyAddr(&cb)
                res := native.EtwRegister(Trunc[uint](cb_addr))
                if !res.ok {
                    vm.EtwAbortRegister()
                    return false
                }
                vm.EtwFinishRegister(res.handle)
                return true
            }
        } else {
            atomic.Pause()
        }
    }
}

/// Unregisters the Octavian ETW provider if currently registered. Safe and idempotent.
export UnregisterEtwProvider(): bool {
    for {
        st := vm.EtwProviderState()
        if st == vm.EtwStatusUnregistered {
            return true
        }
        if st == vm.EtwStatusRegistered {
            if h := vm.EtwTryBeginUnregister() {
                ok := if h != 0 { native.EtwUnregister(h) } else { true }
                vm.EtwFinishUnregister()
                return ok
            }
        } else {
            atomic.Pause()
        }
    }
}

/// Returns true iff the Octavian ETW provider is currently registered.
export EtwProviderRegistered(): bool {
    return vm.EtwProviderState() == vm.EtwStatusRegistered
}

/// Returns true iff an active trace session has enabled the Octavian ETW provider.
export EtwProviderEnabled(): bool {
    return vm.EtwIsEnabled()
}

/// Returns the process-wide count of OS `EventWrite` calls issued for ETW method events.
export EtwEventWriteCount(): u64 {
    return vm.EtwWriteCount()
}

/// Returns the process-wide count of OS `EventWrite` method-load calls issued.
export EtwMethodLoadCount(): u64 {
    return vm.EtwLoadCount()
}

/// Returns the process-wide count of OS `EventWrite` method-unload calls issued.
export EtwMethodUnloadCount(): u64 {
    return vm.EtwUnloadCount()
}

/// Emits an ETW method-load or method-unload event to any attached test sink and, iff the OS ETW provider is enabled,
/// to `advapi32!EventWrite`. When the provider is disabled, `EventWrite` is never called.
EtwEmitMethodEvent(
    sink: ?EtwMethodSink,
    sink_ctx: uint,
    kind: EtwMethodEventKind,
    code_addr: u64,
    code_size: u32,
    code_index: u32,
    fn_index: u32,
    code_kind: u8,
    name: str,
) {
    if code_addr == 0 || code_size == 0 {
        return
    }
    if s := sink {
        ev := EtwMethodEvent(
            kind: kind,
            code_addr: code_addr,
            code_size: code_size,
            code_index: code_index,
            fn_index: fn_index,
            code_kind: code_kind,
            name: name,
        )
        s(sink_ctx, &ev)
    }
    // Fast guard + writer guard: EventWrite is never called when disabled and never races Unregister.
    handle := vm.EtwBeginWrite()
    if handle == 0 {
        return
    }
    is_load := kind == EtwMethodEventKind.Load
    if native.EtwWriteMethod(handle, is_load, code_addr, code_size, code_index, name) >= 0 {
        vm.EtwRecordWrite(is_load)
    }
    vm.EtwEndWrite()
}

EtwEmitWithDefaultName(
    sink: ?EtwMethodSink,
    sink_ctx: uint,
    kind: EtwMethodEventKind,
    code_addr: u64,
    code_size: u32,
    code_index: u32,
    fn_index: u32,
    code_kind: u8,
    has_fn: bool,
) {
    // Fast skip when neither a capture sink nor an OS trace session is active.
    if sink.IsNone() && !vm.EtwIsEnabled() {
        return
    }
    var buf: [64]u8 = [0; 64]
    n := EtwFormatDefaultName(mut buf[..], code_kind, code_index, fn_index, has_fn)
    name := str.From(buf[0..n]) else { "oct:jit" }
    EtwEmitMethodEvent(sink, sink_ctx, kind, code_addr, code_size, code_index, fn_index, code_kind, name)
}

EtwAppendAscii(dst: mut []u8, at: int, s: str): int {
    bs := s.AsBytes()
    var pos := at
    for b in bs {
        if pos >= dst.Len() {
            break
        }
        dst[pos] = b
        pos += 1
    }
    return pos
}

EtwAppendDecU32(dst: mut []u8, at: int, v: u32): int {
    var tmp: [10]u8 = [0; 10]
    var k := 10
    var x := v
    for {
        k -= 1
        tmp[k] = 0x30 + Trunc[u8](x % 10)
        x = x / 10
        if x == 0 {
            break
        }
    }
    var pos := at
    for i in k..10 {
        if pos >= dst.Len() {
            break
        }
        dst[pos] = tmp[i]
        pos += 1
    }
    return pos
}

EtwFormatDefaultName(dst: mut []u8, code_kind: u8, code_index: u32, fn_index: u32, has_fn: bool): int {
    prefix := match code_kind {
        trusted.CodeKindGlintFn { "oct:glint#" }
        trusted.CodeKindHeliosFn { "oct:helios#" }
        trusted.CodeKindHeliosOsr { "oct:helios_osr#" }
        trusted.CodeKindIcStub { "oct:ic#" }
        trusted.CodeKindEntryStub { "oct:jit:EntryRoute#" }
        trusted.CodeKindExitContinuation { "oct:jit:ExitCont#" }
        trusted.CodeKindSharedStubs { "oct:jit:EnterRay#" }
        trusted.CodeKindRegex { "oct:regex#" }
        trusted.CodeKindWasmFn { "oct:wasm#" }
        _ { "oct:code#" }
    }
    var n := EtwAppendAscii(dst, 0, prefix)
    if has_fn {
        n = EtwAppendAscii(dst, n, "fn_")
        n = EtwAppendDecU32(dst, n, fn_index)
    } else {
        n = EtwAppendAscii(dst, n, "code_")
        n = EtwAppendDecU32(dst, n, code_index)
    }
    return n
}

EtwCopyNameBuf(dst: mut [64]u8, s: str): u8 {
    bs := s.AsBytes()
    limit := if bs.Len() < 64 { bs.Len() } else { 64 }
    for i in 0..limit {
        dst[i] = bs[i]
    }
    return Trunc[u8](limit)
}

EtwResolveImageFnNameBuf(cl: &string.Cells, img_bytes: []u8, fn_index: u32, dst: mut [64]u8): u8 {
    if info := lumen.ImageFunction(img_bytes) {
        if info.name_atom != 0 && info.name_atom != lumen.ImageNoAtom &&
            cl.bt.CheckCellAccess(info.name_atom, 0, 4, string.FixedCellBytes) == cage.Hv4Status.Ok &&
            string.IsStringForm(cl.Form(info.name_atom)) {
            if span := cl.SpanOf(info.name_atom) {
                if span.len > 0 && span.len <= 200 {
                    var raw_buf: [200]u8 = [0; 200]
                    take := Cast[int](span.len)
                    cl.ReadBytes(span.idx, span.size, span.off, mut raw_buf[0..take])
                    s := str.From(raw_buf[0..take]) else { "" }
                    if s.Len() > 0 {
                        return EtwCopyNameBuf(dst, s)
                    }
                }
            }
        }
        fb := match info.kind {
            lumen.FunctionKind.Script { "<script>" }
            lumen.FunctionKind.Eval { "<eval>" }
            lumen.FunctionKind.Module { "<module>" }
            _ { "" }
        }
        if fb.Len() > 0 {
            return EtwCopyNameBuf(dst, fb)
        }
    }
    var n := EtwAppendAscii(mut dst[..], 0, "<anonymous>#fn_")
    n = EtwAppendDecU32(mut dst[..], n, fn_index)
    return Trunc[u8](n)
}

EtwFormatRxNameBuf(pat_id: u32, dst: mut [64]u8): u8 {
    var n := EtwAppendAscii(mut dst[..], 0, "oct:regex#")
    n = EtwAppendDecU32(mut dst[..], n, pat_id)
    return Trunc[u8](n)
}
