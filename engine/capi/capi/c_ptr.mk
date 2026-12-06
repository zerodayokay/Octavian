// Why: Isolates every `unsafe` C pointer, raw memory access, function-pointer dispatch, and VM-backed arena allocation required by `oct_capi`.
// What: `VmPool`, pointer/slice/address helpers (`PtrAddr`, `NullPtr`, `AddrOf`, `ValidAlignedPtr`, `ReadAt`, `WriteAt`, `ConstSlice`, `MutSlice`, `RefFromAddr`, `CallMutFromAddr`, `FnCodeAddr`), and typed C callback dispatchers (`CallEngineMainAddr`, `CallRunFn`, `CallHostFn`, `CallTraceFn`, etc.).
// How: Funnels every raw C function-pointer call through a single audited `DispatchCAbiCallback` match table and backs `oct_capi` allocations with a 32 MiB `std.vm.Region` + `FixedHeap` so no `System.heap` is needed.

import std.mem
import std.raw
import std.vm

const VmSlabBytes: int = 32 * 1024 * 1024

/// Arena pool backed by a committed `std.vm.Region` and `std.mem.FixedHeap` so `oct_capi` needs no `System.heap`.
export linear mut view struct VmPool {
    reg: vm.Region
    heap: mem.FixedHeap
}

/// Allocates and initializes a 32 MiB VM-backed FixedHeap pool.
export VmPool.Init(): ?VmPool {
    unsafe "invariant: Reserve + Commit allocates a fresh RW 32 MiB vm.Region owned linearly by VmPool until Close; established by: PageSize alignment and Region ownership" {
        ps := vm.PageSize()
        sz := ((VmSlabBytes + ps - 1) / ps) * ps
        var r := vm.Reserve(sz, ps) else {
            return none
        }
        onerr r.Release()
        r.Commit(0, sz) else {
            r.Release()
            return none
        }
        buf := raw.SliceMut[u8](raw.FromAddr[u8](r.Base()), sz)
        return some(VmPool(reg: r, heap: mem.FixedHeap.New(buf)))
    }
}

/// Creates an `Alloc` backed by `self` (which must remain live and pinned for the Alloc's lifetime).
export VmPool.MakeAlloc(mut self): &Alloc from self {
    return self.heap.Alloc()
}

/// Releases the VM region owned by `self` after its Arena and FixedHeap have ended.
export VmPool.Close(self) {
    VmPool(reg, heap) := self
    _ = heap
    unsafe "invariant: reg is released only after Alloc and Arena borrowing VmPool have ended; established by: EngineThreadEntry teardown order" {
        reg.Release()
    }
}

/// Returns the numeric address of C pointer `p` (safe).
export PtrAddr(p: *u8): u64 {
    return u64(raw.Addr(p))
}

/// Returns a typed null C pointer (`*u8`).
export NullPtr(): *u8 {
    return raw.Null[u8]()
}

/// Returns the numeric address of borrowed `&T` (safe).
export AddrOf[T](r: &T): u64 {
    return u64(raw.Addr(raw.Of(r)))
}

/// Returns the numeric address of `mut T` (safe).
export AddrOfMut[T](r: mut T): u64 {
    return u64(raw.Addr(raw.OfMut(r)))
}

/// Reconstructs an opaque `*u8` from an address known to live (used for callback ctx).
export VoidFromAddr(addr: u64): *u8 {
    if addr == 0 {
        return raw.Null[u8]()
    }
    unsafe "invariant: addr was saved from a valid C void* ctx or opaque pointer; established by: oct_run_begin caller" {
        return raw.FromAddr[u8](Trunc[uint](addr))
    }
}

/// Checks non-null and power-of-two alignment of a C pointer without dereferencing it.
export ValidAlignedPtr(p: *u8, align: uint): bool {
    if raw.IsNull(p) {
        return false
    }
    if align <= 1 {
        return true
    }
    return (raw.Addr(p) & (align -% 1)) == 0
}

/// Reads a plain C value `T` at byte offset `off` from valid aligned struct/out pointer `p`.
export ReadAt[T](p: *u8, off: int): T {
    unsafe "invariant: p + off is valid and aligned for T; established by: caller size and alignment check" {
        tp := raw.PtrCast[u8, T](raw.Offset(p, off))
        return raw.Read[T](tp)
    }
}

/// Writes a plain C value `T` at byte offset `off` to valid aligned out pointer `p`.
export WriteAt[T](p: *u8, off: int, v: T) {
    unsafe "invariant: p + off is valid and aligned for T; established by: caller size and alignment check" {
        tp := raw.PtrCast[u8, T](raw.Offset(p, off))
        raw.Write[T](tp, v)
    }
}

/// Views `n` elements of `T` from non-null C buffer `p` (empty non-null dangling slice when `n == 0`, `p` is null, or `n > 0x7FFF_FFFF`).
export ConstSlice[T](p: *u8, n: uint): []T {
    unsafe "invariant: when n > 0 and n <= 0x7FFF_FFFF and !raw.IsNull(p), p points to at least n valid T elements for this call; empty slices use non-null aligned dangling address d because Mk loads slice data pointers as !nonnull (nonnull.go); established by: C ABI contract and bounds guard" {
        if n == 0 || raw.IsNull(p) || n > 0x7FFF_FFFF {
            a := AlignOf[T]()
            d: uint = if a > 1 { Cast[uint](a) } else { 1 }
            return raw.Slice[T](raw.FromAddr[T](d), 0)
        }
        return raw.Slice[T](raw.PtrCast[u8, T](p), Trunc[int](n))
    }
}

/// Mutable view of `n` elements of `T` into C output buffer `p` (empty non-null dangling slice when `n == 0`, `p` is null, or `n > 0x7FFF_FFFF`).
export MutSlice[T](p: *u8, n: uint): mut []T {
    unsafe "invariant: when n > 0 and n <= 0x7FFF_FFFF and !raw.IsNull(p), p points to at least n writable T elements for this call; empty slices use non-null aligned dangling address d because Mk loads slice data pointers as !nonnull (nonnull.go); established by: C ABI contract and bounds guard" {
        if n == 0 || raw.IsNull(p) || n > 0x7FFF_FFFF {
            a := AlignOf[T]()
            d: uint = if a > 1 { Cast[uint](a) } else { 1 }
            return raw.SliceMut[T](raw.FromAddr[T](d), 0)
        }
        return raw.SliceMut[T](raw.PtrCast[u8, T](p), Trunc[int](n))
    }
}

/// Returns the raw `*u8` pointer of a byte slice for returning read-only views to C (`oct_string_view`).
export SliceDataPtr(b: []u8): *u8 {
    return raw.Data[u8](b)
}

/// Converts a borrowed `&T` token slot into an opaque `*u8` pointer for C handle identity.
export RefToOpaquePtr[T](r: &T): *u8 {
    unsafe "invariant: r points to static storage whose address serves only as an opaque handle token; established by: module var storage" {
        return raw.PtrCast[T, u8](raw.Of(r))
    }
}

/// Reconstructs a shared borrow `&T` from an address protected by `GWatchUsers` active borrow count until `EngineRootBody` exits.
export RefFromAddr[T](addr: uint): &T {
    unsafe "invariant: addr is the live address of a CapiWatchSlot pinned on octavian.Run's frame while GWatchUsers holds a non-closed refcount > 0; established by: WatchAcquire/DrainActiveWatchOnShutdown protocol" {
        return &*raw.FromAddr[T](addr)
    }
}

/// Reconstructs a `mut T` borrow on the active task frame for `WithInside` after stack-bounds verification.
export CallMutFromAddr[T, A](addr: uint, arg: A, f: fn(mut T, A): i32): i32 {
    unsafe "invariant: addr points to a live InsideCtx pinned on AgentInsideBody's stack frame above the active synchronous callback; established by: GInCallback stack-bounds guard" {
        p := raw.FromAddr[T](addr)
        return f(mut *p, arg)
    }
}

/// Extracts the code address of a non-capturing Mk `fn` value.
export FnCodeAddr(f: fn(*u8): i32): u64 {
    unsafe "invariant: a non-capturing fn value in Mk is a single 8-byte code address; established by: Mk ABI (L-318)" {
        res := raw.Read[u64](raw.PtrCast[fn(*u8): i32, u64](raw.Of(&f)))
        _ = f
        return res
    }
}

const CbEngineMain: u32 = 1
const CbRun: u32 = 2
const CbDone: u32 = 3
const CbPost: u32 = 4
const CbCrash: u32 = 5
const CbHost: u32 = 6
const CbFree: u32 = 7
const CbWeak: u32 = 8
const CbTrace: u32 = 9
const CbClassFinalize: u32 = 10
const CbWriter: u32 = 11
const CbSend: u32 = 12
const CbPromiseRejection: u32 = 13
const CbCsp: u32 = 14
const CbModuleResolve: u32 = 15
const CbModuleLoad: u32 = 16
const CbEventLoop: u32 = 17
const CbAccessCheck: u32 = 18

struct CAbiCall {
    kind: u32
    fn_addr: u64
    p0: *u8
    p1: *u8
    p2: *u8
    p3: *u8
    u0: u64
    u1: u64
    u2: u64
    u3: u64
}

// Single audited C ABI function-pointer dispatch boundary for oct_capi.
DispatchCAbiCallback(c: CAbiCall): i32 {
    if c.fn_addr == 0 {
        return 0
    }
    addr := Trunc[uint](c.fn_addr)
    unsafe "invariant: c.fn_addr is a validated non-null C/extern function pointer whose ABI signature matches c.kind; established by: registration/entry non-null validation and typed wrapper constructors" {
        return match c.kind {
            CbEngineMain {
                f := raw.FnFromAddr[fn(*u8): i32](addr)
                f(raw.Null[u8]())
            }
            CbRun {
                f := raw.FnFromAddr[fn(*u8, *u8): i32](addr)
                f(c.p0, c.p1)
            }
            CbDone {
                f := raw.FnFromAddr[fn(*u8, i32): i32](addr)
                f(c.p0, Trunc[i32](c.u0))
            }
            CbPost {
                f := raw.FnFromAddr[fn(*u8, *u8): void](addr)
                f(c.p0, c.p1)
                0
            }
            CbCrash {
                f := raw.FnFromAddr[fn(*u8, u32, *u8, uint, u32, u32, *u8, uint): void](addr)
                f(c.p0, Trunc[u32](c.u0), c.p1, Trunc[uint](c.u1), Trunc[u32](c.u2 >> 32), Trunc[u32](c.u2), c.p2, Trunc[uint](c.u3))
                0
            }
            CbHost {
                f := raw.FnFromAddr[fn(*u8, *u8, u64, *u8, uint, *u8): i32](addr)
                f(c.p0, c.p1, c.u0, c.p2, Trunc[uint](c.u1), c.p3)
            }
            CbFree {
                f := raw.FnFromAddr[fn(*u8, *u8, uint): void](addr)
                f(c.p0, c.p1, Trunc[uint](c.u0))
                0
            }
            CbWeak {
                f := raw.FnFromAddr[fn(*u8, u64): void](addr)
                f(c.p0, c.u0)
                0
            }
            CbTrace {
                f := raw.FnFromAddr[fn(*u8, *u8): void](addr)
                f(c.p0, c.p1)
                0
            }
            CbClassFinalize {
                f := raw.FnFromAddr[fn(*u8, *u8): void](addr)
                f(c.p0, c.p1)
                0
            }
            CbWriter {
                f := raw.FnFromAddr[fn(*u8, *u8, uint): i32](addr)
                f(c.p0, c.p1, Trunc[uint](c.u0))
            }
            CbSend {
                f := raw.FnFromAddr[fn(*u8, *u8, uint): void](addr)
                f(c.p0, c.p1, Trunc[uint](c.u0))
                0
            }
            CbPromiseRejection {
                f := raw.FnFromAddr[fn(*u8, *u8, u64, u32): void](addr)
                f(c.p0, c.p1, c.u0, Trunc[u32](c.u1))
                0
            }
            CbCsp {
                f := raw.FnFromAddr[fn(*u8, *u8, *u8, uint, u32): i32](addr)
                f(c.p0, c.p1, c.p2, Trunc[uint](c.u0), Trunc[u32](c.u1))
            }
            CbModuleResolve {
                f := raw.FnFromAddr[fn(*u8, *u8, u32, *u8, uint, *u8, uint, *u8): i32](addr)
                f(c.p0, c.p1, Trunc[u32](c.u0), c.p2, Trunc[uint](c.u1), c.p3, Trunc[uint](c.u2), VoidFromAddr(c.u3))
            }
            CbModuleLoad {
                f := raw.FnFromAddr[fn(*u8, *u8, *u8, uint, *u8, uint, *u8): i32](addr)
                f(c.p0, c.p1, c.p2, Trunc[uint](c.u0), c.p3, Trunc[uint](c.u1), VoidFromAddr(c.u2))
            }
            CbEventLoop {
                f := raw.FnFromAddr[fn(*u8, *u8, u64): i32](addr)
                f(c.p0, c.p1, c.u0)
            }
            CbAccessCheck {
                f := raw.FnFromAddr[fn(*u8, u32, u32, u32): i32](addr)
                f(c.p0, Trunc[u32](c.u0), Trunc[u32](c.u1), Trunc[u32](c.u2))
            }
            _ { 0 }
        }
    }
}

/// Calls `oct_engine_main` by its code address on a foreign OS thread to enter via FromCNeeded.
export CallEngineMainAddr(addr: u64): i32 {
    return DispatchCAbiCallback(CAbiCall(
        kind: CbEngineMain, fn_addr: addr, p0: NullPtr(), p1: NullPtr(), p2: NullPtr(), p3: NullPtr(), u0: 0, u1: 0, u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_run_fn` callback `fn(ctx, agent)` on the agent's task stack.
export CallRunFn(fn_addr: u64, ctx: *u8, agent: *u8): i32 {
    return DispatchCAbiCallback(CAbiCall(
        kind: CbRun, fn_addr: fn_addr, p0: ctx, p1: agent, p2: NullPtr(), p3: NullPtr(), u0: 0, u1: 0, u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_done_fn` detach callback `on_done(ctx, status)` on the agent's task stack.
export CallDoneFn(fn_addr: u64, ctx: *u8, st: i32): i32 {
    st_u := if st < 0 { u64(StInvalidArgument) } else { Cast[u64](st) }
    return DispatchCAbiCallback(CAbiCall(
        kind: CbDone, fn_addr: fn_addr, p0: ctx, p1: NullPtr(), p2: NullPtr(), p3: NullPtr(), u0: st_u, u1: 0, u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_post_fn` callback `fn(ctx, agent)` posted via `oct_agent_post`.
export CallPostFn(fn_addr: u64, ctx: *u8, agent: *u8) {
    _ = DispatchCAbiCallback(CAbiCall(
        kind: CbPost, fn_addr: fn_addr, p0: ctx, p1: agent, p2: NullPtr(), p3: NullPtr(), u0: 0, u1: 0, u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_crash_fn` callback `fn(ctx, code, file, file_len, line, col, msg, msg_len)`.
export CallCrashFn(fn_addr: u64, ctx: *u8, code: u32, file: *u8, file_len: uint, line: u32, col: u32, msg: *u8, msg_len: uint) {
    lc := (u64(line) << 32) | u64(col)
    _ = DispatchCAbiCallback(CAbiCall(
        kind: CbCrash, fn_addr: fn_addr, p0: ctx, p1: file, p2: msg, p3: NullPtr(), u0: u64(code), u1: u64(file_len), u2: lc, u3: u64(msg_len),
    ))
}

/// Invokes a C `oct_host_fn` callback `fn(ctx, agent, this_val, args, argc, out_val)`.
export CallHostFn(fn_addr: u64, ctx: *u8, agent: *u8, this_val: u64, args: *u8, argc: uint, out_val: *u8): i32 {
    return DispatchCAbiCallback(CAbiCall(
        kind: CbHost, fn_addr: fn_addr, p0: ctx, p1: agent, p2: args, p3: out_val, u0: this_val, u1: u64(argc), u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_free_fn` / `oct_finalizer_fn` callback `fn(ctx, bytes, len)`.
export CallFreeFn(fn_addr: u64, ctx: *u8, bytes: *u8, len: uint) {
    _ = DispatchCAbiCallback(CAbiCall(
        kind: CbFree, fn_addr: fn_addr, p0: ctx, p1: bytes, p2: NullPtr(), p3: NullPtr(), u0: u64(len), u1: 0, u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_weak_fn` callback `fn(ctx, global_val)` when a weak global's target is collected.
export CallWeakFn(fn_addr: u64, ctx: *u8, g: u64) {
    _ = DispatchCAbiCallback(CAbiCall(
        kind: CbWeak, fn_addr: fn_addr, p0: ctx, p1: NullPtr(), p2: NullPtr(), p3: NullPtr(), u0: g, u1: 0, u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_trace_fn` callback `fn(visitor, external_data)` during GC tracing.
export CallTraceFn(fn_addr: u64, visitor: *u8, external_data: *u8) {
    _ = DispatchCAbiCallback(CAbiCall(
        kind: CbTrace, fn_addr: fn_addr, p0: visitor, p1: external_data, p2: NullPtr(), p3: NullPtr(), u0: 0, u1: 0, u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_finalize_fn` callback `fn(ctx, external_data)` on native class instance destruction.
export CallClassFinalizeFn(fn_addr: u64, ctx: *u8, external_data: *u8) {
    _ = DispatchCAbiCallback(CAbiCall(
        kind: CbClassFinalize, fn_addr: fn_addr, p0: ctx, p1: external_data, p2: NullPtr(), p3: NullPtr(), u0: 0, u1: 0, u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_writer` callback `fn(ctx, data, len)` returning `oct_status` (`0` = ok).
export CallWriterFn(fn_addr: u64, ctx: *u8, data: *u8, len: uint): i32 {
    return DispatchCAbiCallback(CAbiCall(
        kind: CbWriter, fn_addr: fn_addr, p0: ctx, p1: data, p2: NullPtr(), p3: NullPtr(), u0: u64(len), u1: 0, u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_send_fn` callback `fn(ctx, json, len)` for CDP inspector output.
export CallSendFn(fn_addr: u64, ctx: *u8, data: *u8, len: uint) {
    _ = DispatchCAbiCallback(CAbiCall(
        kind: CbSend, fn_addr: fn_addr, p0: ctx, p1: data, p2: NullPtr(), p3: NullPtr(), u0: u64(len), u1: 0, u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_promise_rejection_fn` callback `fn(ctx, agent, promise, operation)`.
export CallPromiseRejectionFn(fn_addr: u64, ctx: *u8, agent: *u8, promise: u64, op: u32) {
    _ = DispatchCAbiCallback(CAbiCall(
        kind: CbPromiseRejection, fn_addr: fn_addr, p0: ctx, p1: agent, p2: NullPtr(), p3: NullPtr(), u0: promise, u1: u64(op), u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_csp_fn` (`HostEnsureCanCompileStrings`) callback `fn(ctx, agent, src, len, kind)` -> `i32` (`0` allow, non-zero block).
export CallCspFn(fn_addr: u64, ctx: *u8, agent: *u8, src: *u8, len: uint, kind: u32): i32 {
    return DispatchCAbiCallback(CAbiCall(
        kind: CbCsp, fn_addr: fn_addr, p0: ctx, p1: agent, p2: src, p3: NullPtr(), u0: u64(len), u1: u64(kind), u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_module_resolve_fn` callback `fn(ctx, agent, ref_id, spec, spec_len, out_key, out_cap, out_len)` -> `oct_status`.
export CallModuleResolveFn(fn_addr: u64, ctx: *u8, agent: *u8, ref_id: u32, spec: *u8, spec_len: uint, out_key: *u8, out_cap: uint, out_len: *u8): i32 {
    return DispatchCAbiCallback(CAbiCall(
        kind: CbModuleResolve, fn_addr: fn_addr, p0: ctx, p1: agent, p2: spec, p3: out_key, u0: u64(ref_id), u1: u64(spec_len), u2: u64(out_cap), u3: PtrAddr(out_len),
    ))
}

/// Invokes a C `oct_module_load_fn` callback `fn(ctx, agent, key, key_len, out_src, out_cap, out_len)` -> `oct_status`.
export CallModuleLoadFn(fn_addr: u64, ctx: *u8, agent: *u8, key: *u8, key_len: uint, out_src: *u8, out_cap: uint, out_len: *u8): i32 {
    return DispatchCAbiCallback(CAbiCall(
        kind: CbModuleLoad, fn_addr: fn_addr, p0: ctx, p1: agent, p2: key, p3: out_src, u0: u64(key_len), u1: u64(out_cap), u2: PtrAddr(out_len), u3: 0,
    ))
}

/// Invokes a C `oct_event_loop_fn` callback `fn(ctx, agent, arg)` -> `oct_status`.
export CallEventLoopFn(fn_addr: u64, ctx: *u8, agent: *u8, arg: u64): i32 {
    return DispatchCAbiCallback(CAbiCall(
        kind: CbEventLoop, fn_addr: fn_addr, p0: ctx, p1: agent, p2: NullPtr(), p3: NullPtr(), u0: arg, u1: 0, u2: 0, u3: 0,
    ))
}

/// Invokes a C `oct_access_check_fn` callback `fn(ctx, caller_origin, target_origin, op)` -> `i32` (`1` allow, `0` deny).
export CallAccessCheckFn(fn_addr: u64, ctx: *u8, caller_origin: u32, target_origin: u32, op: u32): i32 {
    return DispatchCAbiCallback(CAbiCall(
        kind: CbAccessCheck, fn_addr: fn_addr, p0: ctx, p1: NullPtr(), p2: NullPtr(), p3: NullPtr(), u0: u64(caller_origin), u1: u64(target_origin), u2: u64(op), u3: 0,
    ))
}
