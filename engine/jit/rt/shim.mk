import helios
import helios_ir
import helios_x64
import layout
import oct_exec.builtins.regexp
import oct_exec.builtins.table
import oct_exec.ic
import oct_exec.regex
import oct_exec.runtime
import oct_front.spectrum.sem
import oct_heap.barrier
import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.shape
import oct_object.string
import masm
import stdmath = std.math
import std.raw
import std.simd

// J13: each table row binds its body to one concrete scalar-only C signature. Cx is always first.
type EntShimOne = fn(uint): u64
type EntShimTwo = fn(uint, u64): u64
type EntShimThree = fn(uint, u32, u32): u64
type EntShimBarrier = fn(uint, u32, u64, u32, u64): u64

/// Addresses of the Mk shim bodies, indexed by masm.ShimId.Slot. An unimplemented body has address 0.
export ShimBodyTable(): [masm.ShimCount]u64 {
    var addrs: [masm.ShimCount]u64 = [0; masm.ShimCount]
    intr: EntShimOne = EntInterrupt
    range: EntShimOne = EntRange
    frame: EntShimTwo = EntFramePush
    bar: EntShimBarrier = EntBarrierSlow
    generic: EntShimThree = EntGenericOp
    ray: EntShimTwo = AdpRunRay
    native: EntShimTwo = AdpCallNative
    addrs[masm.ShimId.Interrupt.Slot()] = EntBodyAddr(&intr)
    addrs[masm.ShimId.StackRangeError.Slot()] = EntBodyAddr(&range)
    addrs[masm.ShimId.DepthRangeError.Slot()] = EntBodyAddr(&range)
    addrs[masm.ShimId.FramePush.Slot()] = EntBodyAddr(&frame)
    addrs[masm.ShimId.BarrierSlow.Slot()] = EntBodyAddr(&bar)
    addrs[masm.ShimId.GenericOp.Slot()] = EntBodyAddr(&generic)
    addrs[masm.ShimId.RunRay.Slot()] = EntBodyAddr(&ray)
    addrs[masm.ShimId.CallNative.Slot()] = EntBodyAddr(&native)
    return addrs
}

/// Builds the complete region shim table for CodeInstaller.SetShims before the first region is made.
/// An incomplete table fails closed. Every body takes cx as its first scalar argument.
export BuildShimTable(): layout.CompileError![masm.ShimCount]u64 {
    addrs := ShimBodyTable()
    for addr in addrs {
        if addr == 0 {
            fail layout.CompileError.Internal()
        }
    }
    return addrs
}

// Shared audited read-only reference decoder for live runtime structures (entry records, hooks blocks,
// overlay slots, stack save words;). Callers establish non-zero, alignment, and lifetime invariants.
RtRef[T](addr: uint): &T {
    unsafe "invariant: addr is a nonzero AlignOf[T]()-aligned address of an initialized live T (entry record, HooksBlock, Cx, TierBudgetTable overlay slot, function word, or live task stack save slot); established by: caller non-zero, alignment, and activation/stack bounds checks" {
        return &*raw.FromAddr[T](addr)
    }
}

// P-REVPUN (L0-17): the fixed signature at each table row identifies an ordinary Mk function value.
EntBodyAddr[F](f: &F): u64 {
    if SizeOf[F]() != SizeOf[uint]() {
        return 0
    }
    return u64(*RtRef[uint](raw.Addr(raw.Of(f))))
}

// The live activation was linked by the entry stub before it called code. The checked call path must provide the
// pinned Cx of that activation as argument zero, and only CT2 route 3 may enter code that calls these bodies.
EntEnvAddr(cx_addr: uint): uint {
    entry := EntEntryAddr(cx_addr)
    if entry == 0 || (entry & 7) != 0 {
        return 0
    }
    return *RtRef[uint](entry +% Cast[uint](layout.EntryEnv))
}

EntEntryAddr(cx_addr: uint): uint {
    if cx_addr == 0 || (cx_addr & 7) != 0 {
        return 0
    }
    return *RtRef[uint](cx_addr +% Cast[uint](layout.CxEntryTop))
}

struct EntBarrierArgs {
    obj: u32
    bytes: u64
    val: u32
    off_flags: u64
}

// Single audited mutable raw-address callback decoder for live synchronous JIT activations and scoped
// TierHooks/LiveTierState owners. Callers establish non-zero, alignment, exclusivity,
// and lifetime invariants before calling.
RtWithMut[T, A](addr: uint, arg: A, body: fn(mut T, A)) {
    unsafe "invariant: addr is a nonzero AlignOf[T]()-aligned address of an initialized live T with exclusive mutable access for the synchronous duration of body; established by: caller validation (active CT2 entry record, matching env.tier.ctx witness scope, or LiveTierState state_lock)" {
        body(mut *raw.FromAddr[T](addr), arg)
    }
}

view struct EntMutCall[A] {
    cx_addr: uint
    arg: &A
    out: mut u64
    body: fn(mut runtime.Env, uint, &A): u64
}

// Live JIT shim activation decoder routing through shared `RtWithMut`.
EntWithEnv[A](env_addr: uint, cx_addr: uint, arg: &A, body: fn(mut runtime.Env, uint, &A): u64): u64 {
    if env_addr == 0 || (env_addr & 7) != 0 {
        return word.Exc
    }
    var out: u64 = word.Exc
    call := EntMutCall[A](cx_addr: cx_addr, arg: arg, out: mut out, body: body)
    RtWithMut[runtime.Env, EntMutCall[A]](env_addr, call, fn(env: mut runtime.Env, c: EntMutCall[A]) {
        EntMutCall(cx_addr: cx_a, arg: a, out: o, body: f) := c
        *o = f(env, cx_a, a)
    })
    return out
}

struct EntWrapArg[T: Plain] {
    arg: T
    body: fn(mut runtime.Env, T): u64
}

/// Resolves the active `runtime.Env` for `cx_addr` from the frame record and dispatches `body`.
EntDispatchEnv[A: Plain](cx_addr: uint, arg: A, body: fn(mut runtime.Env, A): u64): u64 {
    env_addr := EntEnvAddr(cx_addr)
    if env_addr == 0 || (env_addr & 7) != 0 {
        _ = arg
        return word.Exc
    }
    w := EntWrapArg[A](arg: arg, body: body)
    return EntWithEnv[EntWrapArg[A]](env_addr, cx_addr, &w, fn(env: mut runtime.Env, unused_cx: uint, wa: &EntWrapArg[A]): u64 {
        _ = unused_cx
        f := wa.body
        res := f(env, wa.arg)
        if halo.Flagged(&*env.s.agent_cx) && word.IsSentinel(res) {
            return word.Term
        }
        return res
    })
}

view struct EntMutU64Call {
    arg: u64
    out: mut u64
    body: fn(mut runtime.Env, u64): u64
}

/// Direct single-hop `runtime.Env` dispatch for hot `u64`-argument shims (`LiveShimCallNative`).
EntDispatchEnvU64(cx_addr: uint, arg: u64, body: fn(mut runtime.Env, u64): u64): u64 {
    env_addr := EntEnvAddr(cx_addr)
    if env_addr == 0 || (env_addr & 7) != 0 {
        return word.Exc
    }
    var out: u64 = word.Exc
    call := EntMutU64Call(arg: arg, out: mut out, body: body)
    RtWithMut[runtime.Env, EntMutU64Call](env_addr, call, fn(env: mut runtime.Env, c: EntMutU64Call) {
        EntMutU64Call(arg: a, out: o, body: f) := c
        *o = f(env, a)
    })
    return out
}

EntInterrupt(cx_addr: uint): u64 {
    return EntDispatchEnv[u64](cx_addr, 0, fn(env: mut runtime.Env, unused: u64): u64 {
        _ = unused
        return EntInterruptIn(env)
    })
}

EntInterruptIn(env: mut runtime.Env): u64 {
    if halo.Flagged(&*env.s.agent_cx) {
        return word.Term
    }
    hooks_addr := env.s.agent_cx.hooks
    if hooks_addr == 0 {
        return EntInternal(env)
    }
    hooks := RtRef[trusted.HooksBlock](hooks_addr).interrupt
    if hooks.handle.IsNone() {
        return EntInternal(env)
    }
    a := trusted.LendAgent(mut *env.s.agent_cx, env.pk) else {
        return EntInternal(env)
    }
    // The hook owns the CT11.7 poke/limit synchronization, including restoration of native_limit.
    r := hooks.Invoke(a)
    return if word.IsSentinel(r) || r == u64(masm.InterruptStep) { r } else { 0 }
}

EntRange(cx_addr: uint): u64 {
    return EntDispatchEnv[u64](cx_addr, 0, fn(env: mut runtime.Env, unused: u64): u64 {
        _ = unused
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    })
}

EntFramePush(cx_addr: uint, needed: u64): u64 {
    return EntDispatchEnv[u64](cx_addr, needed, fn(env: mut runtime.Env, n: u64): u64 {
        return runtime.GrowVmStackForEntry(env, n)
    })
}

EntBarrierSlow(cx_addr: uint, obj: u32, bytes: u64, val: u32, off_flags: u64): u64 {
    args := EntBarrierArgs(obj: obj, bytes: bytes, val: val, off_flags: off_flags)
    return EntDispatchEnv[EntBarrierArgs](cx_addr, args, fn(env: mut runtime.Env, b: EntBarrierArgs): u64 {
        EntBarrierIn(env, b.obj, b.bytes, b.val, b.off_flags)
        return 0
    })
}

EntBarrierIn(env: mut runtime.Env, obj: u32, bytes: u64, val: u32, off_flags: u64) {
    var sz := bytes
    if sz == 0 {
        hdr := env.s.bt.ReadCell(env.s.c, obj, cage.CellHeaderBytes) else { return }
        lays := halo.Layouts(shapes: env.ss.Table(), types: env.types)
        limit := halo.OldLimit(&*env.s.bt, obj)
        plan := lays.Plan(&hdr, obj, limit) else { return }
        sz = plan.bytes
    }
    s := mut *env.s
    barrier.BarrierSlow(s.c, mut *s.bt, mut *s.bctx, mut *s.agent_cx, obj, sz, val, off_flags)
}

// ---- Helios x64 `Abs64Cluster` Leaf & Call Helpers (`O12B`, 0 new `unsafe`) ----

type HeliosLeafTwo = fn(u64, u64): u64
type HeliosLeafCxOne = fn(uint, u64): u64
type HeliosLeafCxTwo = fn(uint, u64, u64): u64
type HeliosLeafHostFn = fn(uint, u32, uint, u32): u64
type HeliosLeafConstructFn = fn(uint, uint, u32): u64
type HeliosLeafGenericFn = fn(uint, u64, uint, u32): u64

HeliosLeafF64Mod(a_bits: u64, b_bits: u64): u64 {
    return word.Box(stdmath.Mod(f64.FromBits(a_bits), f64.FromBits(b_bits)))
}

// ECMA-262 6.1.6.1.3 Number::exponentiate.
HeliosLeafF64Pow(a_bits: u64, b_bits: u64): u64 {
    base := f64.FromBits(a_bits)
    exp := f64.FromBits(b_bits)
    if exp != exp {
        return word.CanonicalNaN
    }
    if exp == 0.0 {
        return word.Box(1.0)
    }
    if base != base {
        return word.CanonicalNaN
    }
    if stdmath.IsInf(exp) && (base == 1.0 || base == -1.0) {
        return word.CanonicalNaN
    }
    return word.Box(stdmath.Pow(base, exp))
}

HeliosLeafTypeOf(cx_addr: uint, val: u64): u64 {
    return EntDispatchEnv[u64](cx_addr, val, fn(env: mut runtime.Env, v: u64): u64 {
        name := if word.IsUndefined(v) {
            "undefined"
        } else if word.IsNull(v) {
            "object"
        } else if word.IsString(v) {
            "string"
        } else if word.IsSymbol(v) {
            "symbol"
        } else if v == word.True || v == word.False {
            "boolean"
        } else if word.IsNumber(v) {
            "number"
        } else if word.IsBigInt(v) {
            "bigint"
        } else if runtime.IsHtmlDdaObj(&*env, v) {
            "undefined"
        } else if runtime.IsCallable(env, v) {
            "function"
        } else {
            "object"
        }
        atom := env.s.InternBytes(env.atoms, name.AsBytes()) else { return EntInternal(env) }
        return word.EncodeStringUnchecked(atom)
    })
}

struct HeliosStrCuArg {
    str_idx: u32
    idx: u64
}

HeliosLeafStrCodeUnit(cx_addr: uint, str_idx: u64, idx: u64): u64 {
    arg := HeliosStrCuArg(str_idx: Trunc[u32](str_idx), idx: idx)
    return EntDispatchEnv[HeliosStrCuArg](cx_addr, arg, fn(env: mut runtime.Env, a: HeliosStrCuArg): u64 {
        // This leaf has no exception channel. A failed rope flatten must
        // still return the requested code unit, including a lone surrogate.
        cu := env.s.CharCodeAt(a.str_idx, a.idx) else {
            return u64(env.s.Cells().CodeUnitNoAlloc(a.str_idx, a.idx) else { 0 })
        }
        if v := cu {
            return u64(v)
        }
        return 0
    })
}

struct HeliosHostFastArg {
    host_idx: u32
    args_ptr: uint
    argc: u32
}

view struct HeliosRxDirectCall {
    callee: u64
    this_val: u64
    arg0: u64
    out: mut u64
}

type LiveExecRegexFn = fn(uint, mut trusted.CodeTable, []u8, u32, []u8, u64, bool, u64, bool, u64, mut []u32): u8

// In-module fast path for Helios O2 direct `RegExp.prototype.{exec,test}` (`W3B`):
// when `env.tier` is the live `LiveTierExecRegex` hook and the RegExp has cached `CodeTable` metadata over a pure-ASCII
// subject (`nvals <= 8`), runs `simd.IndexByte` + `LiveTierExecRegexMicroVals` + `TryStampMatchFromVals*` directly in
// `oct_jit.rt` (eliminating the 14-arg indirect `tier_hooks.ExecRegex` call, `[9]u32` stack buffer, and `ConvertCapturesAscii`).
TryDirectRegExpInModule(
    env: mut runtime.Env,
    re_word: word.Value,
    subj_word: word.Value,
    bool_only: bool,
): ?word.Value {
    tier_hooks := env.tier else { return none }
    live_fn: LiveExecRegexFn = LiveTierExecRegex
    if EntBodyAddr(&tier_hooks.exec_regex_fn) != EntBodyAddr(&live_fn) {
        return none
    }
    prep := regexp.TryPrepDirectRegExp(env, re_word, subj_word, bool_only)
    if prep.kind == 1 {
        return some(prep.imm_val)
    }
    if prep.kind != 2 {
        return none
    }
    subj_bytes := env.s.bt.CellBytes(env.s.c, prep.subj_span.idx, prep.subj_span.size, prep.subj_span.off, prep.subj_span.len) else {
        return none
    }
    var has_req_hit := false
    var req_hit_byte: u64 = 0
    if prep.has_required && subj_bytes.Len() - Cast[int](prep.last_index) <= regex.ScanWindow {
        if hit := simd.IndexByte(subj_bytes[Cast[int](prep.last_index)..], prep.req_byte) {
            if !prep.sticky {
                has_req_hit = true
                req_hit_byte = prep.last_index +% Cast[u64](hit)
            }
        } else {
            if prep.global || prep.sticky {
                if !regexp.StoreFastLastIndexDirect(env.s.c, &*env.s.bt, prep.re_idx, prep.re_size, 0) {
                    return none
                }
            }
            return some(if bool_only { word.False } else { word.Null })
        }
    }
    var vals_buf: [LiveRxValsMicroCap]u64 = [regex.NoLoc; LiveRxValsMicroCap]
    status := LiveTierExecRegexMicroVals(
        tier_hooks.ctx,
        &*env.code,
        prep.code_idx,
        prep.nslots,
        prep.nregs,
        subj_bytes,
        prep.last_index,
        prep.sticky,
        has_req_hit,
        req_hit_byte,
        mut vals_buf,
    )
    if status == 1 {
        if prep.global || prep.sticky {
            if !regexp.StoreFastLastIndexDirect(env.s.c, &*env.s.bt, prep.re_idx, prep.re_size, 0) {
                return none
            }
        }
        return some(if bool_only { word.False } else { word.Null })
    }
    if status != 0 {
        return none
    }
    if bool_only {
        if prep.global || prep.sticky {
            if !regexp.StoreFastLastIndexDirect(env.s.c, &*env.s.bt, prep.re_idx, prep.re_size, vals_buf[1] >> 1) {
                return none
            }
        }
        return FinishDirectMatch(env, word.EncodeStringUnchecked(prep.subj_idx), vals_buf[0..prep.nslots], word.True)
    }
    if arr := regexp.TryStampMatchFromValsBumpOnly(
        env.s.c,
        &*env.s.nursery,
        mut *env.s.agent_cx,
        env.ss,
        env.realm.Subspace(),
        env.names.empty,
        word.EncodeStringUnchecked(prep.subj_idx),
        prep.capture_count,
        prep.cached_sid,
        vals_buf[0..prep.nslots],
        prep.subj_span,
        subj_bytes,
        prep.subj_parent_uoff,
    ) {
        if prep.global || prep.sticky {
            if !regexp.StoreFastLastIndexDirect(env.s.c, &*env.s.bt, prep.re_idx, prep.re_size, vals_buf[1] >> 1) {
                return none
            }
        }
        return FinishDirectMatch(env, word.EncodeStringUnchecked(prep.subj_idx), vals_buf[0..prep.nslots], arr)
    }
    var rc := regexp.NurseryRefillCap(
        c: env.s.c,
        tbl: env.s.tbl,
        pool: env.s.pool,
        bt: mut *env.s.bt,
        chunks: mut *env.s.chunks,
        agent_cx: mut *env.s.agent_cx,
        nursery: mut *env.s.nursery,
    )
    arr := regexp.TryStampMatchFromValsRefill(
        mut rc,
        env.ss,
        env.realm.Subspace(),
        env.names.empty,
        word.EncodeStringUnchecked(prep.subj_idx),
        prep.capture_count,
        prep.cached_sid,
        vals_buf[0..prep.nslots],
        prep.subj_span,
        prep.subj_parent_uoff,
    ) else {
        return none
    }
    if prep.global || prep.sticky {
        if !regexp.StoreFastLastIndexDirect(env.s.c, &*env.s.bt, prep.re_idx, prep.re_size, vals_buf[1] >> 1) {
            return none
        }
    }
    return FinishDirectMatch(env, word.EncodeStringUnchecked(prep.subj_idx), vals_buf[0..prep.nslots], arr)
}

// Updating the traced subject and offsets here is non-collecting, just
// like stamping the array. The caller still holds raw direct-call words.
FinishDirectMatch(env: mut runtime.Env, subject: word.Value, vals: []u64, result: word.Value): ?word.Value {
    var pins := runtime.PinWriter(jobs: mut *env.jobs, bt: &*env.s.bt, rem: mut *env.trusted_rem)
    if !regexp.SaveDirectMatch(mut pins, env.realm.MatchHistoryMut(), subject, vals) {
        return some(runtime.InternalIn(env))
    }
    return some(result)
}

// Direct Helios O2 `RegExp.prototype.{exec,test}` fast dispatch (`W2C` / `W3B`): verifies `callee` is the
// same-realm intrinsic `%RegExp.prototype%.exec` or `%RegExp.prototype%.test` native method in a single
// 24-byte `ReadCell` (zero `Resize`), and runs `TryDirectRegExpInModule` / `regexp.TryFastExecDirect` with
// zero `VmStack` native-frame push, zero `EnterNative`, and zero scratch allocation. 100% non-collecting:
// returns `none` on any mismatch, Proxy/overwritten callee, or GC-due condition so callers fall back cleanly.
TryHeliosRegExpDirectWords(env: mut runtime.Env, callee: u64, this_val: u64, arg0: u64): ?word.Value {
    if !word.IsObject(callee) {
        return none
    }
    fn_idx_cell := word.RefIndex(callee)
    fr := env.s.bt.ReadCell(env.s.c, fn_idx_cell, closure.OffCaptureCount) else {
        return none
    }
    fn_sid := fr.U32(cage.OffShapeId)
    fn_rec := env.ss.GetShape(fn_sid)
    if fn_rec.instance_type != cell.InstanceMethodFunction ||
        fn_rec.realm_subspace != env.realm.Subspace() ||
        (fn_rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet)) != 0 {
        return none
    }
    fn_index := fr.U32(closure.OffFunctionIndex)
    exec_idx := env.realm.RegExpExecFnIndex()
    test_idx := env.realm.RegExpTestFnIndex()
    var bool_only := false
    if fn_index != 0 && fn_index == exec_idx {
        bool_only = false
    } else if fn_index != 0 && fn_index == test_idx {
        bool_only = true
    } else {
        nat := env.natives.Lookup(fn_index) else {
            return none
        }
        nat_addr := EntBodyAddr(&nat)
        exec_fn: runtime.NativeFn = regexp.RegExpProtoExec
        if nat_addr == EntBodyAddr(&exec_fn) {
            if fn_index != 0 && exec_idx == 0 {
                env.realm.SetRegExpExecFnIndex(fn_index)
            }
            bool_only = false
        } else {
            test_fn: runtime.NativeFn = regexp.RegExpProtoTest
            if nat_addr == EntBodyAddr(&test_fn) {
                if fn_index != 0 && test_idx == 0 {
                    env.realm.SetRegExpTestFnIndex(fn_index)
                }
                bool_only = true
            } else {
                return none
            }
        }
    }
    if fast := TryDirectRegExpInModule(env, this_val, arg0, bool_only) {
        return some(fast)
    }
    return regexp.TryFastExecDirect(env, this_val, arg0, bool_only)
}

TryHeliosRegExpDirect(env: mut runtime.Env, args_ptr: uint): ?word.Value {
    callee := *RtRef[word.Value](args_ptr)
    this_val := *RtRef[word.Value](args_ptr +% 8)
    arg0 := *RtRef[word.Value](args_ptr +% 16)
    return TryHeliosRegExpDirectWords(env, callee, this_val, arg0)
}

// Direct C-ABI leaf for `HeliosClusterRegExpDirect(cx, callee, this_val, arg0)` (`W3B`):
// bypasses `ctx.js_call_off` stack staging and `EntWithEnv` indirect dispatch, preserving Win64/SysV
// callee-saved non-reference registers in the caller.
HeliosLeafRegExpDirect(cx_addr: uint, callee: u64, this_val: u64, arg0: u64): u64 {
    env_addr := EntEnvAddr(cx_addr)
    if env_addr == 0 || (env_addr & 7) != 0 {
        return word.Exc
    }
    var out: u64 = word.Exc
    call := HeliosRxDirectCall(callee: callee, this_val: this_val, arg0: arg0, out: mut out)
    RtWithMut[runtime.Env, HeliosRxDirectCall](env_addr, call, fn(env: mut runtime.Env, c: HeliosRxDirectCall) {
        if fast := TryHeliosRegExpDirectWords(env, c.callee, c.this_val, c.arg0) {
            *c.out = fast
            return
        }
        // `TryHeliosRegExpDirectWords` is strictly non-collecting, so `c.callee`/`c.this_val`/`c.arg0` stay
        // valid and fall back cleanly to full `runtime.Call` (handles GC, Proxies, overwritten functions, etc.).
        arg0_fb: [1]word.Value = [c.arg0]
        *c.out = runtime.Call(env, c.callee, c.this_val, &arg0_fb)
    })
    return out
}

const HeliosHostFastFixedInputs: int = 2
const HeliosHostFastWordBytes: uint = Cast[uint](layout.FrameWordBytes)
const HeliosHostFastMaxArgs: int = Cast[int](runtime.HostFastMaxGuardedArgs)
const HeliosHostFastMaxStageCount: u32 = u32(masm.JsCallMaxArgs) +% u32(HeliosHostFastFixedInputs)

HeliosLeafHostFastIn(env: mut runtime.Env, a: &HeliosHostFastArg): u64 {
    if a.args_ptr == 0 || (a.args_ptr & (HeliosHostFastWordBytes -% 1)) != 0 ||
        a.argc < u32(HeliosHostFastFixedInputs) || a.argc > HeliosHostFastMaxStageCount {
        return EntInternal(env)
    }
    if a.host_idx == helios.LowHostStagedSet {
        if a.argc != u32(HeliosHostFastFixedInputs + 2) { return EntInternal(env) }
        callee := *RtRef[word.Value](a.args_ptr)
        receiver := *RtRef[word.Value](a.args_ptr +% HeliosHostFastWordBytes)
        key := *RtRef[word.Value](a.args_ptr +% HeliosHostFastWordBytes *% 2)
        value := *RtRef[word.Value](a.args_ptr +% HeliosHostFastWordBytes *% 3)
        if idx := BuiltinIndex(&*env, callee) {
            if ordinal := env.natives.OrdinalOf(idx) {
                if fast := table.CollectionLeaf(env, ordinal, receiver, 2, key, value) {
                    return fast
                }
            }
        }
        // No allocation or mutation on a miss. This site always has a stack
        // map, including for growth or a script replacing Map.prototype.set.
        args: [2]word.Value = [key, value]
        return runtime.Call(env, callee, receiver, &args)
    }
    if a.host_idx == helios.LowHostRegExpDirect && a.argc == u32(HeliosHostFastFixedInputs + 1) {
        if fast := TryHeliosRegExpDirect(env, a.args_ptr) {
            return fast
        }
        // Fallback re-reads from the Helios call-stage slot (CS38 clean) and uses full `runtime.Call`
        // so overwritten JS functions, Proxies, BoundFunctions, and non-callables preserve exact spec semantics.
        callee_fb := *RtRef[word.Value](a.args_ptr)
        this_fb := *RtRef[word.Value](a.args_ptr +% HeliosHostFastWordBytes)
        arg0_fb: [1]word.Value = [*RtRef[word.Value](a.args_ptr +% (HeliosHostFastWordBytes *% 2))]
        return runtime.Call(env, callee_fb, this_fb, &arg0_fb)
    }
    if (a.host_idx & helios.LowHostProtoBit) != 0 && a.argc == u32(HeliosHostFastFixedInputs) {
        ic_slot := a.host_idx & helios.LowHostProtoSlotMask
        recv := *RtRef[word.Value](a.args_ptr)
        key_atom := Trunc[u32](*RtRef[word.Value](a.args_ptr +% HeliosHostFastWordBytes))
        sites := env.jobs.ray_ic.props.Items()
        slot_i := Cast[int](ic_slot)
        if slot_i >= 0 && slot_i < sites.Len() {
            site := &sites[slot_i]
            // A keyed operation can evict this site and share its PC with a
            // different atom. A named re-probe must resolve to the same slot.
            if site.key_atom == key_atom && ic.LookupPropSlot(sites, site.fn_index, site.pc, env.realm.Id(), 0) == slot_i {
                if hit := runtime.RayEnvOps.FastGetNamedHit(env, site.fn_index, site.pc, recv, false) {
                    return hit
                }
            }
        }
        // Re-read `recv` from the Helios call-stage slot (CS38 clean) and run full `GenericGetKeyed`.
        recv_fb := *RtRef[word.Value](a.args_ptr)
        return runtime.GenericGetKeyed(env, recv_fb, word.EncodeStringUnchecked(key_atom))
    }
    this_val := *RtRef[word.Value](a.args_ptr +% HeliosHostFastWordBytes)
    nargs := Cast[int](a.argc) - HeliosHostFastFixedInputs
    // Direct zero-`VmStack` dispatch for registered `fast_ok` host functions.
    // Fail closed via `EntInternal` on any table/arity mismatch — never fall through to collecting `runtime.CallFunction`
    // because non-collecting `fast_ok` call sites carry no `StackMap` (`B-2`).
    meta := env.jobs.HostFastAt(a.host_idx) else {
        return EntInternal(env)
    }
    if nargs != Cast[int](meta.arity) || nargs > HeliosHostFastMaxArgs {
        return EntInternal(env)
    }
    var fast_args: [HeliosHostFastMaxArgs]word.Value = [0; HeliosHostFastMaxArgs]
    for i in 0..nargs {
        fast_args[i] = *RtRef[word.Value](a.args_ptr +% (Cast[uint](i + HeliosHostFastFixedInputs) *% HeliosHostFastWordBytes))
    }
    env.jobs.host_fast_calls = env.jobs.host_fast_calls +% 1
    return meta.fast_fn(env, this_val, fast_args[0..nargs])
}

HeliosLeafHostFast(cx_addr: uint, host_idx: u32, args_ptr: uint, argc: u32): u64 {
    arg := HeliosHostFastArg(host_idx: host_idx, args_ptr: args_ptr, argc: argc)
    return EntDispatchEnv[HeliosHostFastArg](cx_addr, arg, fn(env: mut runtime.Env, a: HeliosHostFastArg): u64 {
        return HeliosLeafHostFastIn(env, &a)
    })
}

struct HeliosConstructArg {
    stage_ptr: uint
    argc: u32
}

HeliosLeafConstructJs(cx_addr: uint, stage_ptr: uint, argc: u32): u64 {
    arg := HeliosConstructArg(stage_ptr: stage_ptr, argc: argc)
    return EntDispatchEnv[HeliosConstructArg](cx_addr, arg, fn(env: mut runtime.Env, a: HeliosConstructArg): u64 {
        if a.stage_ptr == 0 || (a.stage_ptr & 7) != 0 || a.argc > u32(masm.JsCallMaxArgs) {
            return EntInternal(env)
        }
        callee := *RtRef[word.Value](a.stage_ptr)
        new_target := *RtRef[word.Value](a.stage_ptr +% 8)
        nargs := Cast[int](a.argc)
        if nargs == 0 {
            return runtime.Construct(env, callee, &[], new_target)
        }
        if nargs <= 4 {
            var small4: [4]word.Value = [0; 4]
            for i in 0..nargs {
                small4[i] = *RtRef[word.Value](a.stage_ptr +% Cast[uint]((i + 2) * 8))
            }
            return runtime.Construct(env, callee, small4[0..nargs], new_target)
        }
        if nargs <= 16 {
            var small_args: [16]word.Value = [0; 16]
            for i in 0..nargs {
                small_args[i] = *RtRef[word.Value](a.stage_ptr +% Cast[uint]((i + 2) * 8))
            }
            return runtime.Construct(env, callee, small_args[0..nargs], new_target)
        }
        var sc := env.scratch.Sub() else { return EntInternal(env) }
        defer sc.Free()
        var args := sc.Slice[word.Value](nargs) else { return EntInternal(env) }
        for i in 0..nargs {
            args[i] = *RtRef[word.Value](a.stage_ptr +% Cast[uint]((i + 2) * 8))
        }
        return runtime.Construct(env, callee, args[..], new_target)
    })
}

HeliosLeafCallJs(cx_addr: uint, stage_ptr: uint, argc: u32): u64 {
    arg := HeliosConstructArg(stage_ptr: stage_ptr, argc: argc)
    return EntDispatchEnv[HeliosConstructArg](cx_addr, arg, fn(env: mut runtime.Env, a: HeliosConstructArg): u64 {
        if a.stage_ptr == 0 || (a.stage_ptr & 7) != 0 || a.argc > u32(masm.JsCallMaxArgs) {
            return EntInternal(env)
        }
        callee := *RtRef[word.Value](a.stage_ptr)
        this_val := *RtRef[word.Value](a.stage_ptr +% 8)
        nargs := Cast[int](a.argc)
        if nargs == 0 {
            return runtime.Call(env, callee, this_val, &[])
        }
        if nargs <= 4 {
            var small4: [4]word.Value = [0; 4]
            for i in 0..nargs {
                small4[i] = *RtRef[word.Value](a.stage_ptr +% Cast[uint]((i + 2) * 8))
            }
            return runtime.Call(env, callee, this_val, small4[0..nargs])
        }
        if nargs <= 16 {
            var small_args: [16]word.Value = [0; 16]
            for i in 0..nargs {
                small_args[i] = *RtRef[word.Value](a.stage_ptr +% Cast[uint]((i + 2) * 8))
            }
            return runtime.Call(env, callee, this_val, small_args[0..nargs])
        }
        var sc := env.scratch.Sub() else { return EntInternal(env) }
        defer sc.Free()
        var args := sc.Slice[word.Value](nargs) else { return EntInternal(env) }
        for i in 0..nargs {
            args[i] = *RtRef[word.Value](a.stage_ptr +% Cast[uint]((i + 2) * 8))
        }
        return runtime.Call(env, callee, this_val, args[..])
    })
}

// Direct C-ABI leaf for `HeliosClusterWasmDirect(cx, stage_ptr_or_inst, argc_or_trap)` (`W1L`):
//   - `(argc & 0x8000_0000) != 0`: inline x64 Wasm trap exit (`arg1 == inst_addr`) -> throws exact `WebAssembly.RuntimeError`.
//   - Otherwise attempts zero-alloc pure-Wasm `TryExecPureWasmDirect` directly over staged `arg1 + 16`,
//     falling back cleanly to full `runtime.Call` (handles polymorphic JS functions, Proxies, coercion,
//     stateful Wasm instances, missing args, and moving Halo GC with zero deopts).
HeliosLeafWasmDirect(cx_addr: uint, arg1: uint, argc: u32): u64 {
    env_addr := EntEnvAddr(cx_addr)
    if env_addr == 0 || (env_addr & 7) != 0 {
        return word.Exc
    }
    if (argc & 0x8000_0000) != 0 {
        return EntWithEnv[uint](env_addr, cx_addr, &arg1, fn(env: mut runtime.Env, unused_cx: uint, ia: &uint): u64 {
            _ = unused_cx
            return ThrowWasmDirectTrap(env, *ia, true)
        })
    }
    if arg1 == 0 || (arg1 & 7) != 0 || argc > u32(masm.JsCallMaxArgs) {
        return EntDispatchEnv[u64](cx_addr, 0, fn(env: mut runtime.Env, unused: u64): u64 {
            _ = unused
            return EntInternal(env)
        })
    }
    env_ro := RtRef[runtime.Env](env_addr)
    callee_w := *RtRef[word.Value](arg1)
    fast := TryExecPureWasmDirect(env_ro, callee_w, arg1 +% 16, argc)
    if fast.status == WasmDirectOk {
        return fast.val
    }
    if fast.status == WasmDirectTrap {
        ia := fast.inst_addr
        return EntWithEnv[uint](env_addr, cx_addr, &ia, fn(env: mut runtime.Env, unused_cx: uint, p: &uint): u64 {
            _ = unused_cx
            return ThrowWasmDirectTrap(env, *p, false)
        })
    }
    arg := HeliosConstructArg(stage_ptr: arg1, argc: argc)
    return EntWithEnv[HeliosConstructArg](env_addr, cx_addr, &arg, fn(env: mut runtime.Env, unused_cx: uint, a: &HeliosConstructArg): u64 {
        _ = unused_cx
        callee := *RtRef[word.Value](a.stage_ptr)
        this_val := *RtRef[word.Value](a.stage_ptr +% 8)
        nargs := Cast[int](a.argc)
        if nargs == 0 {
            return runtime.Call(env, callee, this_val, &[])
        }
        if nargs <= 4 {
            var small4: [4]word.Value = [0; 4]
            for i in 0..nargs {
                small4[i] = *RtRef[word.Value](a.stage_ptr +% Cast[uint]((i + 2) * 8))
            }
            return runtime.Call(env, callee, this_val, small4[0..nargs])
        }
        if nargs <= 16 {
            var small_args: [16]word.Value = [0; 16]
            for i in 0..nargs {
                small_args[i] = *RtRef[word.Value](a.stage_ptr +% Cast[uint]((i + 2) * 8))
            }
            return runtime.Call(env, callee, this_val, small_args[0..nargs])
        }
        var sc := env.scratch.Sub() else { return EntInternal(env) }
        defer sc.Free()
        var args := sc.Slice[word.Value](nargs) else { return EntInternal(env) }
        for i in 0..nargs {
            args[i] = *RtRef[word.Value](a.stage_ptr +% Cast[uint]((i + 2) * 8))
        }
        return runtime.Call(env, callee, this_val, args[..])
    })
}

struct HeliosStoreGlobalArg {
    slot: u32
    is_scope: bool
    val: u64
}

HeliosLeafStoreGlobalRef(cx_addr: uint, slot: u64, val: u64): u64 {
    is_scope := (slot & helios_ir.GlobalScopeSlotBit) != 0
    raw_slot := Trunc[u32](slot & ~helios_ir.GlobalScopeSlotBit)
    arg := HeliosStoreGlobalArg(slot: raw_slot, is_scope: is_scope, val: val)
    return EntDispatchEnv[HeliosStoreGlobalArg](cx_addr, arg, fn(env: mut runtime.Env, a: HeliosStoreGlobalArg): u64 {
        if a.is_scope {
            if (env.s.agent_cx.barrier_state & barrier.BarrierStateMarkingMask) != 0 {
                old_val := env.realm.GlobalObject().ScriptScope().ValueAt(a.slot)
                barrier.SatbLogValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, old_val)
            }
            _ = env.realm.GlobalObjectMut().ScriptScopeMut().RewriteValue(a.slot, a.val)
            if halo.NamesNursery(&*env.s.bt, a.val) {
                env.trusted_rem.Add(runtime.RangeScriptScope, a.slot)
            }
            return 0
        }
        if (env.s.agent_cx.barrier_state & barrier.BarrierStateMarkingMask) != 0 {
            old_val := env.realm.GlobalObject().Dict().ValueAt(a.slot)
            barrier.SatbLogValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, old_val)
        }
        _ = env.realm.GlobalObjectMut().DictMut().RewriteValue(a.slot, a.val)
        if halo.NamesNursery(&*env.s.bt, a.val) {
            env.trusted_rem.Add(runtime.RangeGlobalDict, a.slot)
        }
        return 0
    })
}

struct HeliosMegaGetArg {
    recv: word.Value
    key_atom: u32
}

HeliosLeafMegaGet(cx_addr: uint, recv: u64, key_atom: u64): u64 {
    arg := HeliosMegaGetArg(recv: recv, key_atom: Trunc[u32](key_atom))
    return EntDispatchEnv[HeliosMegaGetArg](cx_addr, arg, fn(env: mut runtime.Env, a: HeliosMegaGetArg): u64 {
        return runtime.MegaGetNamedFast(env, a.recv, a.key_atom)
    })
}

struct HeliosMegaSetArg {
    recv: word.Value
    val: word.Value
    key_atom: u32
    strict: bool
}

HeliosLeafMegaSet(cx_addr: uint, recv: u64, val: u64, packed_key: u64): u64 {
    arg := HeliosMegaSetArg(
        recv: recv,
        val: val,
        key_atom: Trunc[u32](packed_key & 0xFFFF_FFFF),
        strict: (packed_key >> 32) != 0,
    )
    return EntDispatchEnv[HeliosMegaSetArg](cx_addr, arg, fn(env: mut runtime.Env, a: HeliosMegaSetArg): u64 {
        return runtime.MegaSetNamedFast(env, a.recv, a.key_atom, a.val, a.strict)
    })
}

HeliosClusterHelperAddr(id: u32): u64 {
    if id == helios_x64.HeliosClusterF64Mod {
        f: HeliosLeafTwo = HeliosLeafF64Mod
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterF64Pow {
        f: HeliosLeafTwo = HeliosLeafF64Pow
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterTypeOf {
        f: HeliosLeafCxOne = HeliosLeafTypeOf
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterStrCodeUnit {
        f: HeliosLeafCxTwo = HeliosLeafStrCodeUnit
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterHostFastTable {
        f: HeliosLeafHostFn = HeliosLeafHostFast
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterConstructJs {
        f: HeliosLeafConstructFn = HeliosLeafConstructJs
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterStoreGlobalRef {
        f: HeliosLeafCxTwo = HeliosLeafStoreGlobalRef
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterGenericOp {
        f: HeliosLeafGenericFn = HeliosLeafGenericOp
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterCallJs {
        f: HeliosLeafConstructFn = HeliosLeafCallJs
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterCallRuntime {
        f: HeliosLeafRuntimeFn = HeliosLeafCallRuntime
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterMegaGet {
        f: HeliosLeafCxTwo = HeliosLeafMegaGet
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterMegaSet {
        f: HeliosLeafMegaSetFn = HeliosLeafMegaSet
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterRegExpDirect {
        f: HeliosLeafMegaSetFn = HeliosLeafRegExpDirect
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterWasmDirect {
        f: HeliosLeafConstructFn = HeliosLeafWasmDirect
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterCreateClosure {
        f: HeliosLeafHostFn = HeliosLeafCreateClosure
        return EntBodyAddr(&f)
    }
    if id == helios_x64.HeliosClusterLdModuleVar {
        f: HeliosLeafCxOne = HeliosLeafLdModuleVar
        return EntBodyAddr(&f)
    }
    return HeliosBuiltinLeafAddr(id)
}

struct HeliosCreateClosureArg {
    child_fn_index: u32
    caps_ptr: uint
    ncap: u32
}

// Direct C-ABI leaf for `HeliosClusterCreateClosure(cx, child_fn_index, caps_ptr, ncap)`:
// copies staged inline capture words and delegates to CS38-rooted `runtime.CreateClosureWithCaptures`.
HeliosLeafCreateClosure(cx_addr: uint, child_fn_index: u32, caps_ptr: uint, ncap: u32): u64 {
    arg := HeliosCreateClosureArg(child_fn_index: child_fn_index, caps_ptr: caps_ptr, ncap: ncap)
    return EntDispatchEnv[HeliosCreateClosureArg](cx_addr, arg, fn(env: mut runtime.Env, a: HeliosCreateClosureArg): u64 {
        if a.ncap > closure.MaxInlineCaptures {
            return EntInternal(env)
        }
        if a.ncap > 0 && (a.caps_ptr == 0 || (a.caps_ptr & 7) != 0) {
            return EntInternal(env)
        }
        var caps: [closure.MaxInlineCaptures]word.Value = [word.Undefined; closure.MaxInlineCaptures]
        n := Cast[int](a.ncap)
        for i in 0..n {
            caps[i] = *RtRef[word.Value](a.caps_ptr +% Cast[uint](i * layout.FrameWordBytes))
        }
        return runtime.CreateClosureWithCaptures(env, a.child_fn_index, caps[0..n])
    })
}

type HeliosLeafMegaSetFn = fn(uint, u64, u64, u64): u64
type HeliosLeafRuntimeFn = fn(uint, u64, u64, u32): u64

struct HeliosRuntimeArg {
    a: u64
    b: u64
    rt_idx: u32
}

// Dispatches Spectrum `CallRuntime` helpers from Helios (`O16`): `StringConcat`, `StringEq`, `StringNe`,
// `BigIntEq`, `BigIntNe`, and returns `sem.FallbackWord` for ropes / `StringCompare` / `BigInt*` so
// `LowEmitCall` branches cleanly to `LowGenBlock` (`CallGeneric`) with full safepoint & exact spec semantics.
HeliosLeafCallRuntime(cx_addr: uint, a: u64, b: u64, rt_idx: u32): u64 {
    arg := HeliosRuntimeArg(a: a, b: b, rt_idx: rt_idx)
    return EntDispatchEnv[HeliosRuntimeArg](cx_addr, arg, fn(env: mut runtime.Env, r: HeliosRuntimeArg): u64 {
        if Cast[int](r.rt_idx) >= sem.RtEffects.Len() {
            return sem.FallbackWord
        }
        name := sem.RtEffects[Cast[int](r.rt_idx)].name
        if name == "StringConcat" {
            var a_idx := Trunc[u32](r.a)
            var b_idx := Trunc[u32](r.b)
            if env.s.agent_cx.collect_due != 0 || env.cycle.FullRequested() {
                roots_buf: [2]word.Value = [word.EncodeStringUnchecked(a_idx), word.EncodeStringUnchecked(b_idx)]
                t := runtime.ReserveTopWith(env, &roots_buf) else {
                    return word.Exc
                }
                defer runtime.Release(env, t)
                runtime.SafepointIfDue(env)
                a_idx = word.RefIndex(t.Load(&*env.vs, 0))
                b_idx = word.RefIndex(t.Load(&*env.vs, 1))
            }
            joined := env.s.Concat(a_idx, b_idx) else err {
                return match err {
                    string.StringTooLong { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid string length") }
                    string.InvalidWtf8 { EntInternal(env) }
                    OutOfMemory { runtime.Fault(env, OutOfMemory) }
                }
            }
            return word.EncodeStringUnchecked(joined)
        }
        if name == "StringEq" || name == "StringNe" {
            // `EffReads` helper (no safepoint/StackMap): never allocate or flatten ropes; ropes fall back to `CallGeneric`.
            want_eq := name == "StringEq"
            cl := env.s.Cells()
            ua := cl.Unthin(Trunc[u32](r.a))
            ub := cl.Unthin(Trunc[u32](r.b))
            if ua == ub {
                return word.BoxBool(want_eq)
            }
            if cl.Units(ua) != cl.Units(ub) {
                return word.BoxBool(!want_eq)
            }
            if sa := cl.SpanOf(ua) {
                if sb := cl.SpanOf(ub) {
                    if ba := cl.SpanBytes(sa) {
                        if bb := cl.SpanBytes(sb) {
                            if ba.Len() != bb.Len() {
                                return word.BoxBool(!want_eq)
                            }
                            var eq := true
                            for i in 0..ba.Len() {
                                if ba[i] != bb[i] {
                                    eq = false
                                    break
                                }
                            }
                            return word.BoxBool(if want_eq { eq } else { !eq })
                        }
                    }
                }
            }
            return sem.FallbackWord
        }
        if name == "BigIntEq" || name == "BigIntNe" {
            if Trunc[u32](r.a) == Trunc[u32](r.b) {
                return word.BoxBool(name == "BigIntEq")
            }
            return sem.FallbackWord
        }
        return sem.FallbackWord
    })
}

struct EntGenericArgs {
    op: u32
    pc: u32
}

EntGenericOp(cx_addr: uint, op: u32, pc: u32): u64 {
    args := EntGenericArgs(op: op, pc: pc)
    return EntDispatchEnv[EntGenericArgs](cx_addr, args, fn(env: mut runtime.Env, a: EntGenericArgs): u64 {
        return runtime.ExecuteGlintGenericOp(env, env.s.agent_cx.lumen_fp, a.op, a.pc)
    })
}

EntInternal(env: mut runtime.Env): u64 {
    if halo.Flagged(&*env.s.agent_cx) {
        return word.Term
    }
    env.s.agent_cx.pending = runtime.PlaceholderError(runtime.ErrorKind.Internal)
    return word.Exc
}
