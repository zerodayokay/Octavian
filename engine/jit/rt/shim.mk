// Why: Compiled Glint and Helios machine code needs C-ABI shim bodies for safepoints, stack checks, write barriers, leaf math/string ops, and generic JS fallbacks.
// What: ShimBodyTable, BuildShimTable, Ent* runtime shims, and HeliosLeaf* / HeliosClusterHelperAddr dispatch helpers.
// How: Binds every shim slot to a fixed scalar signature taking Cx first, decodes the active Env synchronously, and temporarily promotes args-only Helios frames to full Lumen frames across GC-capable fallbacks.

import helios_x64
import layout
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.barrier
import oct_heap.cage
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.string
import masm
import stdmath = std.math
import std.raw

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
// overlay slots, stack save words; ``). Callers establish non-zero, alignment, and lifetime invariants.
RtRef[T](addr: uint): &T {
    unsafe "invariant: addr is a nonzero AlignOf[T]()-aligned address of an initialized live T (entry record, HooksBlock, Cx, TierBudgetTable overlay slot, function word, or live task stack save slot); established by: caller non-zero, alignment, and activation/stack bounds checks" {
        return &*raw.FromAddr[T](addr)
    }
}

// P-REVPUN: the fixed signature at each table row identifies an ordinary Mk function value.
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
        return f(env, wa.arg)
    })
}

EntInterrupt(cx_addr: uint): u64 {
    return EntDispatchEnv[u64](cx_addr, 0, fn(env: mut runtime.Env, unused: u64): u64 {
        _ = unused
        return EntInterruptIn(env)
    })
}

EntInterruptIn(env: mut runtime.Env): u64 {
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
        cu := env.s.CharCodeAt(a.str_idx, a.idx) else { return 0 }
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

HeliosLeafHostFast(cx_addr: uint, host_idx: u32, args_ptr: uint, argc: u32): u64 {
    arg := HeliosHostFastArg(host_idx: host_idx, args_ptr: args_ptr, argc: argc)
    return EntDispatchEnv[HeliosHostFastArg](cx_addr, arg, fn(env: mut runtime.Env, a: HeliosHostFastArg): u64 {
        _ = a.host_idx
        if a.args_ptr == 0 || (a.args_ptr & 7) != 0 || a.argc < 2 || a.argc > 258 {
            return EntInternal(env)
        }
        callee := *RtRef[word.Value](a.args_ptr)
        this_val := *RtRef[word.Value](a.args_ptr +% 8)
        nargs := Cast[int](a.argc) - 2
        var sc := env.scratch.Sub() else { return EntInternal(env) }
        defer sc.Free()
        var args := sc.Slice[word.Value](nargs) else { return EntInternal(env) }
        for i in 0..nargs {
            args[i] = *RtRef[word.Value](a.args_ptr +% Cast[uint]((i + 2) * 8))
        }
        return runtime.CallFunction(env, callee, this_val, args[..])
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
    val: u64
}

HeliosLeafStoreGlobalRef(cx_addr: uint, slot: u64, val: u64): u64 {
    arg := HeliosStoreGlobalArg(slot: Trunc[u32](slot), val: val)
    return EntDispatchEnv[HeliosStoreGlobalArg](cx_addr, arg, fn(env: mut runtime.Env, a: HeliosStoreGlobalArg): u64 {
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

struct HeliosGenericOpArg {
    op_code: u32
    fs_off: u32
    stage_ptr: uint
    nins: u32
}

// Executes a Helios `CallGeneric` / `CallStub` fallback bytecode op (`O12B`):
// 1. Resolves exact Spectrum instruction PC from `fs_off` (either exact PC for `no_next` ops or `NextPc` for fall-through ops).
// 2. If `lumen_fp` is a Helios `args_only` frame (CT1.1 / J43), temporarily promotes it via `runtime.Prologue` (preserving
//    any overwritten `this`/declared-arg cells in GC-rooted `pinned_roots`) so `WalkRoots` traces & relocates EVERY
//    staged local register across GC inside `ExecuteGlintGenericOp`, then restores exact `args_only` layout on exit.
// 3. Invokes `runtime.ExecuteGlintGenericOp(env, fp, op, ins_pc)` and returns the written destination register word (or sentinel).
FindGenericOpInst(code_bytes: []u8, op_code: u32, fs_off: u32): ?(pc: u32, dec: lumen.DecodedInstr) {
    var cur: u32 = 0
    var ins_pc: u32 = 0xFFFF_FFFF
    var found := false
    var out := lumen.DecodeInstruction(code_bytes, 0) else { return none }
    for cur < Trunc[u32](code_bytes.Len()) {
        d := lumen.DecodeInstruction(code_bytes, cur) else { break }
        next_pc := cur +% d.len
        op_match := (op_code == 0xFFFF_FFFF) || (u32(ops.OpCode(d.op)) == op_code)
        if op_match && (next_pc == fs_off || cur == fs_off) {
            ins_pc = cur
            out = d
            found = true
            if next_pc == fs_off {
                break
            }
        }
        cur = next_pc
    }
    if !found {
        return none
    }
    return some((pc: ins_pc, dec: out))
}

DecodeGenericOpTarget(bc: []u8, op_code: u32, fs_off: u32): ?(pc: u32, dec: lumen.DecodedInstr) {
    if (fs_off & 0x8000_0000) != 0 {
        direct_pc := fs_off & 0x7FFF_FFFF
        direct_dec := lumen.DecodeInstruction(bc, direct_pc) else { return none }
        return some((pc: direct_pc, dec: direct_dec))
    }
    return FindGenericOpInst(bc, op_code, fs_off)
}

HeliosLeafGenericOp(cx_addr: uint, packed: u64, stage_ptr: uint, nins: u32): u64 {
    arg := HeliosGenericOpArg(
        op_code: Trunc[u32](packed >> 32),
        fs_off: Trunc[u32](packed & 0xFFFF_FFFF),
        stage_ptr: stage_ptr,
        nins: nins,
    )
    return EntDispatchEnv[HeliosGenericOpArg](cx_addr, arg, fn(env: mut runtime.Env, a: HeliosGenericOpArg): u64 {
        fp := env.s.agent_cx.lumen_fp
        if fp == 0 || (a.nins > 0 && (a.stage_ptr == 0 || (a.stage_ptr & 7) != 0)) || a.nins > 256 {
            return EntInternal(env)
        }
        code_cell := env.vs.ReadFrameCell(fp, stack.CellCodeRecord)
        fn_idx := stack.DecodeFrameFnIndex(code_cell)
        was_args_only := stack.IsArgsOnlyCell(code_cell)
        fn_entry := env.code.GetFunction(fn_idx) else { return EntInternal(env) }
        arity := fn_entry.Arity()
        regs := fn_entry.Regs()
        argc := env.vs.ReadFrameCell(fp, stack.CellArgc)
        img := env.code.States().Verified(fn_idx) else { return EntInternal(env) }
        bc := runtime.CodeOf(img.Bytes())
        hit := DecodeGenericOpTarget(bc, a.op_code, a.fs_off) else { return EntInternal(env) }
        ins_pc := hit.pc
        dec := hit.dec
        meta := ops.OpMetaOf(dec.op)
        // Small fast staging buffer (avoids 3.3 KB stack zeroing on 99.9% of calls); scratch fallback for `nins > 8`.
        var small_regs: [8]u32 = [0; 8]
        var small_vals: [8]word.Value = [word.Undefined; 8]
        var sc := env.scratch.Sub() else { return EntInternal(env) }
        defer sc.Free()
        var stage_regs: mut []u32 = if a.nins > 8 {
            sc.Slice[u32](Cast[int](a.nins)) else { return EntInternal(env) }
        } else {
            mut small_regs[..]
        }
        var stage_vals: mut []word.Value = if a.nins > 8 {
            sc.Slice[word.Value](Cast[int](a.nins)) else { return EntInternal(env) }
        } else {
            mut small_vals[..]
        }
        var arg_k: u32 = 0
        var has_dest := false
        var dest_reg: u32 = 0
        for i in 0..int(dec.operand_count) {
            opr := dec.operands[i]
            match meta.operands[i] {
                .Reg {
                    if (meta.write_mask & (u8(1) << Trunc[u8](i))) == 0 {
                        if arg_k >= a.nins {
                            return EntInternal(env)
                        }
                        stage_regs[Cast[int](arg_k)] = Trunc[u32](opr.val)
                        stage_vals[Cast[int](arg_k)] = *RtRef[word.Value](a.stage_ptr +% Cast[uint](arg_k) * 8)
                        arg_k += 1
                    } else if !has_dest {
                        has_dest = true
                        dest_reg = Trunc[u32](opr.val)
                    }
                }
                .RegRun {
                    var r := Trunc[u32](opr.val)
                    end_r := r +% opr.count
                    for r < end_r {
                        if arg_k >= a.nins {
                            return EntInternal(env)
                        }
                        stage_regs[Cast[int](arg_k)] = r
                        stage_vals[Cast[int](arg_k)] = *RtRef[word.Value](a.stage_ptr +% Cast[uint](arg_k) * 8)
                        arg_k += 1
                        r = r +% 1
                    }
                }
                _ {}
            }
        }
        // If `fp` is an `args_only` Helios frame (CT1.1 / J43), promote it to a full traced Lumen frame for the duration
        // of `ExecuteGlintGenericOp` so `WalkRoots` visits & relocates all staged registers across GC!
        var saved_regs: [32]u32 = [0; 32]
        var saved_pins: [32]u32 = [0; 32]
        var saved_n := 0
        if was_args_only {
            full_bytes := stack.LumenFrameBytes(arity, regs, argc)
            if fp +% full_bytes > env.s.agent_cx.vm_sp {
                return EntInternal(env)
            }
            live_args := if argc < u64(arity) { argc } else { u64(arity) }
            // Preserve any original `this` (`r0`) or declared-argument (`r1..r_{live_args}`) cells overwritten below.
            var check_n := Cast[int](arg_k)
            for k in 0..(check_n + (if has_dest { 1 } else { 0 })) {
                r := if k < check_n { stage_regs[k] } else { dest_reg }
                if u64(r) <= live_args {
                    var dup := false
                    for si in 0..saved_n {
                        if saved_regs[si] == r {
                            dup = true
                            break
                        }
                    }
                    if !dup {
                        if saved_n >= 32 {
                            for ui in 0..saved_n {
                                runtime.UnpinJobRoot(env, saved_pins[ui])
                            }
                            return EntInternal(env)
                        }
                        pin := runtime.PinJobRoot(env, env.vs.ReadReg(fp, r)) else {
                            for ui in 0..saved_n {
                                runtime.UnpinJobRoot(env, saved_pins[ui])
                            }
                            return EntInternal(env)
                        }
                        saved_regs[saved_n] = r
                        saved_pins[saved_n] = pin
                        saved_n += 1
                    }
                }
            }
            runtime.Prologue(mut *env.vs, fp, arity, regs, Trunc[u32](argc))
        }
        for k in 0..Cast[int](arg_k) {
            env.vs.WriteReg(fp, stage_regs[k], stage_vals[k])
        }
        res := runtime.ExecuteGlintGenericOp(env, fp, u32(ops.OpCode(dec.op)), ins_pc)
        ret_val := if word.IsSentinel(res) {
            res
        } else if has_dest {
            env.vs.ReadReg(fp, dest_reg)
        } else {
            word.Undefined
        }
        if was_args_only {
            for si in 0..saved_n {
                env.vs.WriteReg(fp, saved_regs[si], runtime.GetPinnedJobRoot(&*env, saved_pins[si]))
                runtime.UnpinJobRoot(env, saved_pins[si])
            }
            if regs > 0 {
                a64 := u64(arity)
                r64 := u64(regs)
                var ov := a64
                for ov < argc {
                    env.vs.WriteFrameCell(fp, stack.CellArgsBase +% ov, env.vs.ReadFrameCell(fp, stack.CellArgsBase +% r64 +% ov))
                    ov = ov +% 1
                }
            }
            env.vs.WriteFrameCell(fp, stack.CellCodeRecord, stack.EncodeLumenCodeCell(fn_idx, true))
        }
        return ret_val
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
    return 0
}

type HeliosLeafMegaSetFn = fn(uint, u64, u64, u64): u64
type HeliosLeafRuntimeFn = fn(uint, u64, u64, u32): u64

struct HeliosRuntimeArg {
    a: u64
    b: u64
    rt_idx: u32
}

// Dispatches Spectrum `CallRuntime` helpers from Helios: `StringConcat`, `StringEq`, `StringNe`,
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
                t := runtime.ReserveTopWith(env, roots_buf[..]) else {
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
    env.s.agent_cx.pending = runtime.PlaceholderError(runtime.ErrorKind.Internal)
    return word.Exc
}
