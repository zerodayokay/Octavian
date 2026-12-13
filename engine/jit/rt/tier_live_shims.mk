import helios
import helios_ir
import helios_x64
import layout
import oct_exec.agents
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.barrier
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.string
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.protector
import oct_object.realm
import oct_object.shape
import oct_platform.vm
import masm
import std.atomic
import std.raw
import stdrt = std.runtime

// ---- Live Win64 Shims & Collect/Deopt Helpers ----

BuildLiveTierShimTable(): layout.CompileError![masm.ShimCount]u64 {
    var addrs := ShimBodyTable()
    intr: fn(uint): u64 = LiveShimInterrupt
    tier_chk: EntShimThree = LiveShimTierCheck
    val: fn(uint): u64 = LiveShimValidate
    osr_lu: EntShimThree = LiveShimOsrLookup
    exit: LiveShimExitFn = LiveShimExit
    resume: fn(uint): u64 = LiveShimResumeBaseline
    ic_miss: EntShimThree = LiveShimIcMiss
    ic_interp: EntShimThree = LiveShimIcInterpret
    alloc_slow: LiveShimAllocFn = LiveShimAllocSlow
    call_native: EntShimTwo = LiveShimCallNative
    addrs[masm.ShimId.Interrupt.Slot()] = EntBodyAddr(&intr)
    addrs[masm.ShimId.TierCheck.Slot()] = EntBodyAddr(&tier_chk)
    addrs[masm.ShimId.Validate.Slot()] = EntBodyAddr(&val)
    addrs[masm.ShimId.OsrLookup.Slot()] = EntBodyAddr(&osr_lu)
    addrs[masm.ShimId.Exit.Slot()] = EntBodyAddr(&exit)
    addrs[masm.ShimId.ResumeBaseline.Slot()] = EntBodyAddr(&resume)
    addrs[masm.ShimId.IcMiss.Slot()] = EntBodyAddr(&ic_miss)
    addrs[masm.ShimId.IcInterpret.Slot()] = EntBodyAddr(&ic_interp)
    addrs[masm.ShimId.AllocSlow.Slot()] = EntBodyAddr(&alloc_slow)
    addrs[masm.ShimId.CallNative.Slot()] = EntBodyAddr(&call_native)
    for id in LiveShimIds {
        if addrs[id.Slot()] == 0 {
            fail layout.CompileError.Internal()
        }
    }
    return addrs
}

struct LiveTierCheckArg {
    fn_index: u32
    pc: u32
}

const LiveMaxHeliosExits: u32 = 3
/// Free (uncounted) `SlackTracker`-settle Helios retirements allowed per function before further settle exits count
/// as Helios failures: a settle is meant to be one-time, so a repeat means recompiled code keeps baking
/// the pre-slack shape and would otherwise recompile without bound.
const LiveMaxSlackRetires: u8 = 2

// A large uncompiled body may expose many independent checks. Allow
// two extra retry budgets only while its speculation ledger is growing.
const LiveMaxTrainingRetires: u8 = 2 * LiveMaxCompileFailures

// Resolves a Glint `Op.Loop` backedge PC (`loop_ins_pc`) to its actual loop header bytecode PC .
LiveResolveLoopHeaderPc(code: &trusted.CodeTable, fn_index: u32, loop_ins_pc: u32): u32 {
    img := code.States().Verified(fn_index) else { return loop_ins_pc }
    bc := runtime.CodeOf(img.Bytes())
    dec := lumen.DecodeInstruction(bc, loop_ins_pc) else { return loop_ins_pc }
    if dec.op == ops.Op.Loop && dec.operand_count >= 1 {
        tgt := i64(loop_ins_pc) + dec.operands[0].val
        if tgt >= 0 && tgt < i64(bc.Len()) {
            return Trunc[u32](tgt)
        }
    }
    return loop_ins_pc
}

struct LiveDepRetireArg {
    fn_index: u32
    stale_code_index: u32
}

// Retires a specific `DepInvalid` cluster-wide Helios OSR entry (`stale_code_index`) for `fn_index` immediately
// under `state_lock` (`B1`, `B2`):
// - If `stale_code_index` is already retired, returns `0` without clearing or retiring newer entries.
// - Retires only cluster `rt.fns[fi]` entries whose `code_index == stale_code_index` or `ReadCodeDep == DepInvalid`.
// - Only clears/replaces the OSR slot if it still names `stale_code_index`.
// - Restores `CodeTable[fn_index]` to `CodeKindFnGlint` BEFORE publishing Glint OSR (`B1`), and only demotes to
// `CodeKindRay` when no live unretired Glint entry exists.
RetireDepInvalidOsrLocked(e: mut runtime.Env, rt: mut LiveTierState, fn_index: u32, stale_code_index: u32): u64 {
    if stale_code_index == 0 || rt.IsCodeRetiredLockFree(stale_code_index) {
        return 0
    }
    osr_owns_stale := rt.LookupOsrEntryLockFree(fn_index).code_index == stale_code_index
    for fi in 0..rt.fns.Len() {
        if rt.fns[fi].fn_index == fn_index && rt.fns[fi].owner_agent == 0 && !rt.fns[fi].retired {
            cidx := rt.fns[fi].code_index
            if cidx == stale_code_index || e.realm.ReadCodeDep(cidx) == protector.DepInvalid {
                rt.RetireFnIndex(fi)
            }
        }
    }
    rt.MarkCodeRetired(stale_code_index)

    var live_glint_code: u32 = 0
    var live_glint_start: u64 = 0
    var live_glint_osr: u64 = 0
    for gi in 0..rt.glint_fns.Len() {
        gf := &rt.glint_fns[gi]
        if gf.fn_index == fn_index && !gf.retired && !rt.IsCodeRetiredLockFree(gf.code_index) &&
            gf.range.start != 0 && gf.osr_entry != 0 {
            live_glint_code = gf.code_index
            live_glint_start = gf.range.start
            live_glint_osr = gf.osr_entry
            break
        }
    }

    var fn_is_stale_helios := false
    if cur := e.code.GetFunction(fn_index) {
        if cur.Kind() == trusted.CodeKindFnHeliosO1 || cur.Kind() == trusted.CodeKindFnHeliosO2 {
            cur_ci := cur.CodeIndex()
            if cur_ci == stale_code_index || rt.IsCodeRetiredLockFree(cur_ci) ||
                e.realm.ReadCodeDep(cur_ci) == protector.DepInvalid {
                fn_is_stale_helios = true
            }
        }
    }

    var restored_glint: u64 = 0
    if osr_owns_stale {
        if live_glint_osr != 0 {
            // B1: restore `CodeKindFnGlint` BEFORE publishing Glint OSR so `LiveTierEnter` Fast Path 1 matches.
            _ = e.code.UpdateFunctionTier(fn_index, trusted.CodeKindFnGlint, live_glint_start, live_glint_code)
            rt.PublishOsrEntry(fn_index, live_glint_code, live_glint_osr)
            restored_glint = live_glint_osr
        } else {
            rt.ClearOsrEntry(fn_index)
            if fn_is_stale_helios {
                ray_addr := if rt.ray_range.start != 0 { rt.ray_range.start } else { u64(0) }
                _ = e.code.UpdateFunctionTier(fn_index, trusted.CodeKindRay, ray_addr, 0)
            }
        }
    } else if fn_is_stale_helios {
        if live_glint_osr != 0 {
            _ = e.code.UpdateFunctionTier(fn_index, trusted.CodeKindFnGlint, live_glint_start, live_glint_code)
        } else {
            ray_addr := if rt.ray_range.start != 0 { rt.ray_range.start } else { u64(0) }
            _ = e.code.UpdateFunctionTier(fn_index, trusted.CodeKindRay, ray_addr, 0)
        }
    }

    if osr_owns_stale || fn_is_stale_helios {
        if hi := rt.FindOrAddHot(fn_index) {
            rt.hot_fns[hi].helios_tier = 0
            rt.hot_fns[hi].glint_refills = 0
            rt.hot_fns[hi].helios_entry_failed = false
        }
    }
    return restored_glint
}

// TierCheck shim called when a Glint invocation or backedge budget reaches negative (`12-jit.md` 8.1, ).
// Refills the budget entry, runs GC safepoint if due, notifies `TierHooks.OnBudget`, promotes hot Glint functions
// to Tier 2 Helios O1/O2, and upgrades hot Glint OSR loops directly into Helios O2 OSR !
LiveShimTierCheck(cx_addr: uint, fn_index: u32, pc: u32): u64 {
    arg := LiveTierCheckArg(fn_index: fn_index, pc: pc)
    return EntDispatchEnv[LiveTierCheckArg](cx_addr, arg, fn(env: mut runtime.Env, a: LiveTierCheckArg): u64 {
        runtime.SafepointIfDue(env)
        // Refill agent-local budget entry so Glint does not re-enter TierCheck on every single iteration.
        if env.s.agent_cx.tier_budget != 0 {
            _ = AgentBudgetRefill(&*env.s.agent_cx, env.pk, a.fn_index, 1000)
        }
        tier := env.tier else { return 0 }
        tier.OnBudget(mut *env.s.agent_cx, a.fn_index)
        header_pc := if a.pc != masm.TierCheckInvocationPc {
            LiveResolveLoopHeaderPc(&*env.code, a.fn_index, a.pc)
        } else {
            masm.TierCheckInvocationPc
        }
        req := LiveTierCheckArg(fn_index: a.fn_index, pc: header_pc)
        // Promote hot Glint functions (or upgrade hot Glint loops via Helios O2 OSR) under lock, then execute OSR outside lock!
        up_out := WithLiveTierRuntimeEnv[LiveTierCheckArg](tier.ctx, env, &req,
            fn(e: mut runtime.Env, st: mut LiveTierState, ta: &LiveTierCheckArg): LiveHookOut {
                if st.tier_mode == TierMode.RayOnly || st.tier_mode == TierMode.GlintFirst {
                    return LiveHookOut.Addr(v: 0)
                }
                hi := st.FindOrAddHot(ta.fn_index) else { return LiveHookOut.Addr(v: 0) }
                st.hot_fns[hi].glint_refills +%= 1
                need_refills := if st.tier_mode == TierMode.Default { u32(2) } else { u32(1) }
                if st.hot_fns[hi].glint_refills < need_refills || st.hot_fns[hi].helios_failures >= LiveMaxCompileFailures {
                    return LiveHookOut.Addr(v: 0)
                }
                h_mode := if st.tier_mode == TierMode.HeliosO1Forced { helios.PipelineMode.O1 } else { helios.PipelineMode.O2 }
                tier_tag := if h_mode == helios.PipelineMode.O2 { u8(2) } else { u8(1) }
                if ta.pc != masm.TierCheckInvocationPc {
                    // Hot Glint loop backedge: reuse existing Helios OSR entry for `(fn_index, header_pc)` or compile one now .
                    // If the existing Helios OSR code object's realm dep is already `DepInvalid`, retire it immediately
                    // (without bumping `helios_failures`) and recompile fresh .
                    var hosr: u64 = 0
                    existing := st.LookupOsrEntryAtLockFree(ta.fn_index, ta.pc)
                    if existing.osr_addr != 0 && existing.code_index != 0 {
                        if ce := e.code.GetCodeObject(existing.code_index) {
                            if ce.Kind() == trusted.CodeKindHeliosFn && ce.EntryAddr() == existing.osr_addr {
                                if e.realm.ReadCodeDep(existing.code_index) == protector.DepInvalid {
                                    _ = RetireDepInvalidOsrLocked(e, st, ta.fn_index, existing.code_index)
                                } else {
                                    hosr = existing.osr_addr
                                }
                            }
                        }
                    }
                    if hosr == 0 {
                        hosr = st.TierUpAndInstallHeliosOsr(e, ta.fn_index, ta.pc, h_mode) else {
                            st.hot_fns[hi].helios_failures += 1
                            return LiveHookOut.Addr(v: 0)
                        }
                    }
                    // U1: Also install the Helios function entry so calls #2..N enter Helios directly on iter 0!
                    st.TryInstallHeliosEntryFromOsr(e, hi, ta.fn_index, h_mode)
                    return LiveHookOut.Addr(v: Trunc[uint](hosr))
                }
                if st.hot_fns[hi].helios_tier != 0 {
                    return LiveHookOut.Addr(v: 0)
                }
                empty_p: [0]helios.SiteProfile = []
                _ = st.TierUpAndInstallHelios(e, ta.fn_index, h_mode, &empty_p, protector.InvalidCellId) else {
                    st.hot_fns[hi].helios_failures += 1
                    return LiveHookOut.Addr(v: 0)
                }
                st.hot_fns[hi].helios_tier = tier_tag
                return LiveHookOut.Addr(v: 0)
        }) else { return 0 }
        osr_addr := match up_out {
            .Addr(v) { v }
            _ { uint(0) }
        }
        if osr_addr == 0 || header_pc == masm.TierCheckInvocationPc || !IsJsJitSupported() {
            return 0
        }
        if env.s.agent_cx.lumen_fp >= env.s.agent_cx.vm_sp ||
            env.s.agent_cx.js_depth + 2 >= env.s.agent_cx.js_depth_limit {
            return 0
        }
        st_ro := RtRef[LiveTierState](tier.ctx)
        env.s.agent_cx.code_table = Trunc[uint](env.code.TableBase())
        env.s.agent_cx.shape_table = Trunc[uint](env.ss.Table().TableBase())
        env.s.agent_cx.lumen_pc = header_pc
        // relaxed; monotonic telemetry counter read by LiveTierState.Stats
        _ = st_ro.osr_entries.FetchAdd(1, atomic.Relaxed)
        // Return the Helios O2 OSR entry address directly to Glint (`EmitGlintLoop` executes `call rax; jmp exit`),
        // keeping CT1.2's 1:1 `NativeMarker` <-> `EntryRecord` invariant intact across moving nursery collections.
        return u64(osr_addr)
    })
}

struct LiveAllocSlowArg {
    kind: u32
    arg1: u32
    arg2: u64
}

// `ShimId.AllocSlow(cx, kind, arg1, arg2)` : slow-path allocation for inline bump-pointer nursery misses
// (`AllocObject`, `AllocCell`, `AllocArray`, `AllocArguments`). Returns Index32 in low 32 bits, or `word.Exc` on OOM/throw.
LiveShimAllocSlow(cx_addr: uint, kind: u32, arg1: u32, arg2: u64): u64 {
    arg := LiveAllocSlowArg(kind: kind, arg1: arg1, arg2: arg2)
    return EntDispatchEnv[LiveAllocSlowArg](cx_addr, arg, fn(env: mut runtime.Env, a: LiveAllocSlowArg): u64 {
        runtime.SafepointIfDue(env)
        if a.kind == helios_x64.HeliosAllocKindObject {
            rec := env.ss.GetShape(a.arg1)
            if !rec.IsValid() {
                return EntInternal(env)
            }
            var h := runtime.HeapOf(mut *env.s)
            o := closure.NewObjectCell(mut h, a.arg1, &rec, elements.KindPackedInt32, &closure.NoSlots) else err {
                return runtime.Fault(env, err)
            }
            return u64(o.idx)
        }
        if a.kind == helios_x64.HeliosAllocKindCell {
            var h := runtime.HeapOf(mut *env.s)
            c := closure.NewCell(mut h, word.Undefined) else err {
                return runtime.Fault(env, err)
            }
            return u64(c)
        }
        if a.kind == helios_x64.HeliosAllocKindArray {
            elem_kind := Trunc[u8](a.arg1)
            arr_len := a.arg2
            key := shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto), 0, 1, env.realm.Subspace(), 0)
            sid := env.ss.GetOrCreateRootShape(none, key) else err {
                return runtime.Fault(env, err)
            }
            rec := env.ss.GetShape(sid)
            var h := runtime.HeapOf(mut *env.s)
            arr := exotic.ArrayCreate(mut h, sid, &rec, arr_len) else err {
                return runtime.Fault(env, err)
            }
            if arr_len > 0 && arr_len <= 0xFFFF_FFFF && elements.IsLatticeKind(elem_kind) {
                // : root `arr` on `VmStack` across `elements.NewLatticeStore` so moving nursery GC updates `arr`
                // and CS38 sees zero raw value words held across collecting calls.
                arr_w := word.EncodeObjectUnchecked(arr)
                t := runtime.ReserveTopWith(env, &[arr_w]) else {
                    return EntInternal(env)
                }
                defer runtime.Release(env, t)
                len32 := Trunc[u32](arr_len)
                // Allocate and initialize a valid E3/AL7 dense backing store matching `elem_kind` so `LowEmitNewArrayFromRun`
                // and `StoreElement` write directly into `[elems + ElemsHeaderBytes + i*stride]` cleanly!
                var sv := if true {
                    var h2 := runtime.HeapOf(mut *env.s)
                    s_tmp := elements.NewLatticeStore(mut h2, elem_kind, len32, 0, 0) else err {
                        return runtime.Fault(env, err)
                    }
                    s_tmp
                } else {
                    return EntInternal(env)
                }
                var h3 := runtime.HeapOf(mut *env.s)
                if !elements.SetStoreLength(&h3, mut sv, len32) {
                    return EntInternal(env)
                }
                is_packed := elem_kind == elements.KindPackedInt32 || elem_kind == elements.KindPackedDouble || elem_kind == elements.KindPackedAny
                if is_packed {
                    init_v := match elements.CellOf(elem_kind) {
                        elements.CellInt32 { word.BoxInt32(0) }
                        elements.CellDouble { word.Box(0.0) }
                        _ { word.Undefined }
                    }
                    for si in 0..Cast[int](len32) {
                        _ = elements.WriteSlot(mut h3, &sv, Trunc[u32](si), init_v, true)
                    }
                }
                if !elements.InstallStore(mut h3, word.RefIndex(t.Load(&*env.vs, 0)), &sv) {
                    return EntInternal(env)
                }
                return u64(word.RefIndex(t.Load(&*env.vs, 0)))
            }
            return u64(arr)
        }
        if a.kind == helios_x64.HeliosAllocKindArguments {
            empty_cells: [0]u32 = []
            w := runtime.CreateArgumentsObject(env, env.s.agent_cx.lumen_fp, false, &empty_cells)
            if word.IsSentinel(w) {
                return w
            }
            return u64(word.RefIndex(w))
        }
        return EntInternal(env)
    })
}

LiveShimOsrLookup(cx_addr: uint, fn_index: u32, pc: u32): u64 {
    arg := LiveTierCheckArg(fn_index: fn_index, pc: pc)
    return EntDispatchEnv[LiveTierCheckArg](cx_addr, arg, fn(env: mut runtime.Env, a: LiveTierCheckArg): u64 {
        runtime.SafepointIfDue(env)
        if tier := env.tier {
            return u64(tier.OsrEntry(&*env.s.agent_cx, a.fn_index, a.pc))
        }
        return 0
    })
}

LiveShimIcMiss(cx_addr: uint, op: u32, pc: u32): u64 {
    arg := LiveTierCheckArg(fn_index: op, pc: pc)
    return EntDispatchEnv[LiveTierCheckArg](cx_addr, arg, fn(env: mut runtime.Env, a: LiveTierCheckArg): u64 {
        fp := env.s.agent_cx.lumen_fp
        res := runtime.ExecuteGlintGenericOp(env, fp, a.fn_index, a.pc)
        if word.IsSentinel(res) {
            return res
        }
        if res == 0 && fp != 0 {
            if tier := env.tier {
                fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
                ic_arg := LiveTierCheckArg(fn_index: fn_idx, pc: a.pc)
                _ = WithLiveTierRuntimeEnv[LiveTierCheckArg](tier.ctx, env, &ic_arg,
                    fn(e: mut runtime.Env, st: mut LiveTierState, ic_a: &LiveTierCheckArg): LiveHookOut {
                        st.AttachGlobalIcAt(e, ic_a.fn_index, ic_a.pc)
                        return LiveHookOut.Ok(v: true)
                })
            }
            return 0
        }
        return res
    })
}

LiveShimIcInterpret(cx_addr: uint, op: u32, pc: u32): u64 {
    arg := LiveTierCheckArg(fn_index: op, pc: pc)
    return EntDispatchEnv[LiveTierCheckArg](cx_addr, arg, fn(env: mut runtime.Env, a: LiveTierCheckArg): u64 {
        return runtime.ExecuteGlintGenericOp(env, env.s.agent_cx.lumen_fp, a.fn_index, a.pc)
    })
}

LiveTierState.FindFnByCodeIndex(&self, code_index: u32): ?int {
    for i, f in self.fns.Items() {
        if f.code_index == code_index {
            return some(i)
        }
    }
    return none
}

LiveCollectNursery(env: mut runtime.Env): bool {
    if !env.realm.IsSoleRealm() || !env.s.nursery.Attached() ||
        halo.Flagged(&*env.s.agent_cx) || !barrier.MayCollect(&*env.s.agent_cx) {
        return false
    }
    var sc := env.scratch.Sub() else { return false }
    defer sc.Free()
    stats := runtime.CollectNursery(&sc, env) else {
        return false
    }
    if check := env.after_collect {
        check(env, true)
    }
    return !halo.Flagged(&*env.s.agent_cx) && stats.unsized == 0
}

LiveShimCallNative(cx_addr: uint, fp: u64): u64 {
    return EntDispatchEnv[u64](cx_addr, fp, fn(env: mut runtime.Env, frame_fp: u64): u64 {
        res := runtime.AdapterCallNative(env, frame_fp)
        if halo.Flagged(&*env.s.agent_cx) {
            return word.Term
        }
        // Service immediate full-GC / nursery requests triggered by natives like `$262.gc()` or soft memory_limit pressure.
        if !word.IsSentinel(res) && (env.cycle.FullRequested() || env.s.agent_cx.collect_due != 0 || env.s.chunks.GcRetryRequested()) {
            t := runtime.ReserveTopWith(env, &[res]) else {
                return EntInternal(env)
            }
            defer runtime.Release(env, t)
            runtime.SafepointIfDue(env)
            return t.Load(&*env.vs, 0)
        }
        return res
    })
}

LiveShimInterrupt(cx_addr: uint): u64 {
    return EntDispatchEnv[u64](cx_addr, u64(cx_addr), LiveInterruptIn)
}

LiveInterruptIn(env: mut runtime.Env, cx_addr: u64): u64 {
    c := &*env.s.agent_cx
    if u64(raw.Addr(raw.Of(c))) != cx_addr || !env.pk.Pairs(c) {
        return word.Exc
    }
    tier := env.tier else { return EntInternal(env) }
    out := WithLiveTierRuntimeEnv[u32](tier.ctx, env, &0, fn(e: mut runtime.Env, rt: mut LiveTierState, u: &u32): LiveHookOut {
        _ = e
        _ = u
        rt.interrupt_calls +%= 1
        return LiveHookOut.Ok(v: true)
    }) else { return EntInternal(env) }
    ok := match out {
        .Ok(v) { v }
        _ { false }
    }
    if !ok {
        return EntInternal(env)
    }
    runtime.SafepointIfDue(env)
    if halo.Flagged(&*env.s.agent_cx) {
        return word.Term
    }
    if !env.pk.Pending() {
        return 0
    }
    if env.s.agent_cx.hooks != 0 {
        return EntInterruptIn(env)
    }
    a := trusted.LendAgent(mut *env.s.agent_cx, env.pk) else {
        return EntInternal(env)
    }
    r := agents.HandleAtPoll(0, a)
    return if word.IsSentinel(r) || r == u64(masm.InterruptStep) { r } else { 0 }
}

LiveShimValidate(cx_addr: uint): u64 {
    return EntDispatchEnv[u64](cx_addr, u64(cx_addr), LiveValidateIn)
}

struct LiveResumeArg {
    exit_pc: u64
    code_index: u32
}

LiveValidateIn(env: mut runtime.Env, cx_addr: u64): u64 {
    var exit_pc: u64 = 0
    {
        c := &*env.s.agent_cx
        if u64(raw.Addr(raw.Of(c))) != cx_addr || !env.pk.Pairs(c) {
            return word.Exc
        }
        exit_pc = u64(c.exit_pc)
    }
    tier := env.tier else { return EntInternal(env) }
    range := vm.CodeMapLookup(exit_pc) else { return EntInternal(env) }
    var sc := env.scratch.Sub() else { return EntInternal(env) }
    defer sc.Free()
    var dep_list := List[u32].New(&sc)
    val_arg := (rg: range, deps: raw.Addr(raw.OfMut(mut dep_list)))
    out := WithLiveTierRuntimeEnv[(rg: vm.CodeRange, deps: uint)](tier.ctx, env, &val_arg, fn(e: mut runtime.Env, rt: mut LiveTierState, va: &(rg: vm.CodeRange, deps: uint)): LiveHookOut {
        idx := rt.FindFnByCodeIndex(va.rg.code_index) else {
            return LiveHookOut.Ok(v: false)
        }
        if u64(e.s.agent_cx.exit_pc) != rt.fns[idx].validate_return {
            return LiveHookOut.Ok(v: false)
        }
        rt.validate_calls +%= 1
        f := &rt.fns[idx]
        if f.dep_cells.Len() > 0 {
            RtWithMut[List[u32], []u32](va.deps, f.dep_cells, fn(dst: mut List[u32], src: []u32) {
                for cid in src {
                    dst.Push(cid) else { break }
                }
            })
        }
        return LiveHookOut.ValidatePlan(
            ok: true,
            code_index: f.code_index,
            dep_cell: f.dep_cell,
            on_validate: rt.gc_policy.on_validate,
        )
    }) else { return EntInternal(env) }
    match out {
        .ValidatePlan(ok, code_index, dep_cell, on_validate) {
            if !ok {
                return EntInternal(env)
            }
            if on_validate {
                // : route Validate moving GC through LiveCollectNursery -> TierHooks native-root snapshot/writeback,
                // covering nested Glint + Helios activations with real variable-length `smap_words`.
                gc_ok := LiveCollectNursery(env)
                _ = WithLiveTierRuntimeEnv[bool](tier.ctx, env, &gc_ok, fn(e: mut runtime.Env, rt: mut LiveTierState, res: &bool): LiveHookOut {
                    _ = e
                    if *res {
                        rt.gc_collections +%= 1
                    } else {
                        rt.collect_ok = false
                    }
                    return LiveHookOut.Ok(v: *res)
                })
                if !gc_ok {
                    return EntInternal(env)
                }
            }
            if dep_list.Len() > 0 {
                _ = env.realm.ValidateCode(code_index, dep_list.Items()) else { return EntInternal(env) }
            } else if dep_cell != protector.InvalidCellId {
                cells := [dep_cell]
                _ = env.realm.ValidateCode(code_index, &cells) else { return EntInternal(env) }
            } else {
                empty_c: [0]u32 = []
                _ = env.realm.ValidateCode(code_index, &empty_c) else { return EntInternal(env) }
            }
            return u64(0)
        }
        _ { return EntInternal(env) }
    }
}

struct LiveExitShimArgs {
    cx_addr: uint
    save_addr: u64
    desc_index: u32
    code_index: u32
    remat_addr: uint
}

LiveShimExit(cx_addr: uint, save_addr: u64, desc_index: u32): u64 {
    args := LiveExitShimArgs(cx_addr: cx_addr, save_addr: save_addr, desc_index: desc_index, code_index: 0, remat_addr: 0)
    return EntDispatchEnv[LiveExitShimArgs](cx_addr, args, LiveExitIn)
}

LiveExitIn(env: mut runtime.Env, args: LiveExitShimArgs): u64 {
    c := &*env.s.agent_cx
    if raw.Addr(raw.Of(c)) != args.cx_addr || !env.pk.Pairs(c) {
        return word.Exc
    }
    tier := env.tier else { return EntInternal(env) }
    range := vm.CodeMapLookup(u64(c.exit_pc)) else { return EntInternal(env) }
    var remat_sc := env.scratch.Sub() else { return EntInternal(env) }
    defer remat_sc.Free()
    var remat_buf := ExitRematBuf.New(&remat_sc)
    var full_args := args
    full_args.code_index = range.code_index
    full_args.remat_addr = raw.Addr(raw.OfMut(mut remat_buf))
    out := WithLiveTierRuntimeEnv[LiveExitShimArgs](tier.ctx, env, &full_args, fn(e: mut runtime.Env, rt: mut LiveTierState, a: &LiveExitShimArgs): LiveHookOut {
        idx := rt.FindFnByCodeIndex(a.code_index) else { return LiveHookOut.Ok(v: false) }
        if u64(e.s.agent_cx.exit_pc) != rt.fns[idx].exit_return {
            return LiveHookOut.Ok(v: false)
        }
        if rt.gc_policy.on_exit && (!e.s.nursery.Attached() ||
            halo.Flagged(&*e.s.agent_cx) || !barrier.MayCollect(&*e.s.agent_cx)) {
            rt.collect_ok = false
            return LiveHookOut.Ok(v: false)
        }
        rt.exit_calls +%= 1
        // Pre-reserve resumes slot before reconstruction alters VM stack state.
        rt.resumes.Push(LiveResumeEntry(base: 0, cx_addr: 0, fn_index: 0, code_index: 0, fp: 0, pc: 0)) else {
            rt.recon_ok = false
            return LiveHookOut.Ok(v: false)
        }
        _ = rt.resumes.Pop()
        var sc := e.scratch.Sub() else { return LiveHookOut.Ok(v: false) }
        defer sc.Free()
        var save: [helios.ExitSaveAreaBytes / 8]u64 = [0; helios.ExitSaveAreaBytes / 8]
        n_spill := int(rt.fns[idx].spill_words)
        var spill := sc.Slice[u64](n_spill) else { return LiveHookOut.Ok(v: false) }
        closure_word := LiveReadExitSave(&*e.s.agent_cx, rt.fns[idx].exit_save_offset, n_spill, a.save_addr, mut save, spill) else {
            rt.recon_ok = false
            return LiveHookOut.Ok(v: false)
        }
        exits := StageLiveExitRecords(&sc, &sc, &*e.code, &rt.fns[idx]) else {
            rt.recon_ok = false
            return LiveHookOut.Ok(v: false)
        }
        saved := ExitSavedWords(closure: closure_word, spill: spill[..], save: &save)
        suppress_ledger := (a.desc_index & helios_x64.ExitSuppressLedgerFlag) != 0
        has_shape := (a.desc_index & helios_x64.ExitShapeSavedFlag) != 0
        raw_desc := a.desc_index & ~(helios_x64.ExitSuppressLedgerFlag | helios_x64.ExitShapeSavedFlag)
        // : select `ExitFrameForm.Full` for Helios OSR (or any non-args-only full Lumen frame) and
        // `ExitFrameForm.ArgsOnly` for default-entry Helios frames.
        exit_hdr := e.vs.ReadFrameHeader(e.s.agent_cx.lumen_fp)
        exit_form := if rt.fns[idx].is_osr || !stack.IsArgsOnlyCell(exit_hdr.code_cell) {
            ExitFrameForm.Full
        } else {
            ExitFrameForm.ArgsOnly
        }
        base := e.s.agent_cx.lumen_fp
        var local_remat := ExitRematBuf.New(&sc)
        recon := exits.ReconstructExitFrameWithRemat(raw_desc, &saved, exit_form,
            mut *e.s.agent_cx, mut *e.vs, e.ss, mut local_remat, string.Cells(c: e.s.c, bt: &*e.s.bt)) else {
            rt.recon_ok = false
            return LiveHookOut.Ok(v: false)
        }
        need_remat := local_remat.NeedsMaterialize()
        if need_remat {
            var copy_ok := true
            RtWithMut[ExitRematBuf, (src: &ExitRematBuf, ok: mut bool)](a.remat_addr, (src: &local_remat, ok: mut copy_ok),
                fn(dst: mut ExitRematBuf, arg: (src: &ExitRematBuf, ok: mut bool)) {
                    dst.inner_fp = arg.src.inner_fp
                    for o in arg.src.objs.Items() {
                        dst.objs.Push(o) else {
                            *arg.ok = false
                            return
                        }
                    }
                    for f in arg.src.field_specs.Items() {
                        dst.field_specs.Push(f) else {
                            *arg.ok = false
                            return
                        }
                    }
                    for p in arg.src.patches.Items() {
                        dst.patches.Push(p) else {
                            *arg.ok = false
                            return
                        }
                    }
            })
            if !copy_ok {
                rt.recon_ok = false
                return LiveHookOut.Ok(v: false)
            }
        }
        // 12-jit.md 5.9 step 1 & A-22: OR guard kind into cluster ledger unless failing CheckShape shape is foreign
        // agent-local OR a settled `SlackTracker` twin replacing a pre-slack shape .
        var is_slack_settle := false
        var is_unreached := false
        if site := recon.ledger {
            is_unreached = site.kind == helios_ir.CheckKind.Unreached
            var allow := !suppress_ledger
            if site.kind == helios_ir.CheckKind.Shape && has_shape {
                if r11_word := helios.ExitSaveGprWord(u8(helios_ir.Gpr.R11)) {
                    failing_shape := Trunc[u32](save[r11_word] & 0xFFFF_FFFF)
                    if ref := e.ss.Table().RefExact(failing_shape) {
                        srec := ref.Record()
                        code_owner := if rt.fns[idx].owner_agent != 0 { rt.fns[idx].owner_agent } else { e.s.agent_cx.agent_id }
                        allow = (srec.owner == 0) || (srec.owner == code_owner)
                        if allow && runtime.IsRaySiteSlackReplacement(&*e, site.fn_index, site.offset, failing_shape) {
                            allow = false
                            is_slack_settle = true
                        }
                    }
                }
            }
            if allow {
                if rt.ledger.Record(site.fn_index, site.offset, u8(site.kind)) {
                    rt.fns[idx].learned_guard = true
                }
            }
        }
        //, ,, : track per-code-object exits and retire/demote after `LiveMaxHeliosExits`, or
        // immediately on a one-time `SlackTracker` settle, `CheckKind.Unreached` cold-IC exit, or `DepInvalid` code
        // object, so the next tier-up recompiles cleanly with populated IC feedback.
        rt.fns[idx].exit_count +%= 1
        is_dep_invalid := e.realm.ReadCodeDep(rt.fns[idx].code_index) == protector.DepInvalid
        should_retire := (is_slack_settle || is_unreached || is_dep_invalid || rt.fns[idx].exit_count >= LiveMaxHeliosExits) &&
            rt.fns[idx].owner_agent == 0 && !rt.fns[idx].retired
        if should_retire {
            f_fn := rt.fns[idx].fn_index
            rt.ClearOsrEntry(f_fn)
            for fi in 0..rt.fns.Len() {
                if rt.fns[fi].fn_index == f_fn && rt.fns[fi].owner_agent == 0 && !rt.fns[fi].retired {
                    rt.RetireFnIndex(fi)
                }
            }
            var restored_glint := false
            // : Restore existing live unretired Glint function tier (and Glint OSR when present) on BOTH OSR
            // and non-OSR Helios retirements so functions hitting `LiveMaxHeliosExits` demote to Glint instead of Ray.
            for gi in 0..rt.glint_fns.Len() {
                gf := &rt.glint_fns[gi]
                if gf.fn_index == f_fn && !gf.retired && !rt.IsCodeRetiredLockFree(gf.code_index) &&
                    gf.range.start != 0 && (!rt.fns[idx].is_osr || gf.osr_entry != 0) {
                    _ = e.code.UpdateFunctionTier(f_fn, trusted.CodeKindFnGlint, gf.range.start, gf.code_index)
                    if gf.osr_entry != 0 {
                        rt.PublishOsrEntry(f_fn, gf.code_index, gf.osr_entry)
                    }
                    restored_glint = true
                    break
                }
            }
            if !restored_glint {
                if cur := e.code.GetFunction(f_fn) {
                    if cur.Kind() == trusted.CodeKindFnHeliosO1 || cur.Kind() == trusted.CodeKindFnHeliosO2 {
                        ray_addr := if rt.ray_range.start != 0 { rt.ray_range.start } else { u64(0) }
                        _ = e.code.UpdateFunctionTier(f_fn, trusted.CodeKindRay, ray_addr, 0)
                    }
                }
            }
            if hi := rt.FindOrAddHot(f_fn) {
                // a repeating settle exit stops being free once the per-function budget is spent.
                var free_retire := is_unreached || is_dep_invalid
                if is_slack_settle {
                    if rt.hot_fns[hi].slack_retires < LiveMaxSlackRetires {
                        rt.hot_fns[hi].slack_retires += 1
                        free_retire = true
                    }
                }
                rt.hot_fns[hi].helios_tier = 0
                rt.hot_fns[hi].glint_refills = 0
                rt.hot_fns[hi].helios_entry_failed = false
                if restored_glint || rt.fns[idx].is_osr {
                    if !free_retire && rt.hot_fns[hi].helios_failures < LiveMaxCompileFailures {
                        rt.hot_fns[hi].helios_failures += 1
                    }
                } else {
                    // Without a Glint body there is no refill delay.
                    // Bound direct recompilations even when a function
                    // keeps reaching previously unseen branches.
                    if rt.fns[idx].learned_guard && rt.hot_fns[hi].direct_retires < LiveMaxTrainingRetires {
                        rt.hot_fns[hi].direct_retires += 1
                    } else if rt.hot_fns[hi].helios_failures < LiveMaxCompileFailures {
                        rt.hot_fns[hi].helios_failures += 1
                    }
                    rt.hot_fns[hi].compiled = false
                }
            }
        }
        res_entry := LiveResumeEntry(
            base: base,
            cx_addr: a.cx_addr,
            fn_index: recon.fn_index,
            code_index: rt.fns[idx].code_index,
            fp: recon.fp,
            pc: recon.resume_pc,
        )
        if !rt.gc_policy.on_exit && !need_remat {
            rt.resumes.Push(res_entry) else {
                rt.recon_ok = false
                return LiveHookOut.Ok(v: false)
            }
            return LiveHookOut.ExitPlan(ok: true, need_gc: false, need_remat: false, resume: res_entry)
        }
        return LiveHookOut.ExitPlan(ok: true, need_gc: rt.gc_policy.on_exit, need_remat: need_remat, resume: res_entry)
    }) else { return EntInternal(env) }
    match out {
        .ExitPlan(ok, need_gc, need_remat, resume) {
            if !ok {
                return EntInternal(env)
            }
            if !need_gc && !need_remat {
                return u64(0)
            }
            // CT4.3: Materialize `RematObject` and `Arguments` objects OUTSIDE `state_lock` (moving-GC safe).
            if need_remat {
                if !MaterializeExitRemat(env, &remat_buf) {
                    _ = WithLiveTierRuntimeEnv[u32](tier.ctx, env, &0, fn(e: mut runtime.Env, rt: mut LiveTierState, unused: &u32): LiveHookOut {
                        _ = e
                        _ = unused
                        rt.recon_ok = false
                        return LiveHookOut.Ok(v: false)
                    })
                    return EntInternal(env)
                }
            }
            if need_gc {
                // Release state_lock across nursery GC and env.after_collect callbacks so they may inspect LiveTierRuntime without deadlock.
                gc_ok := LiveCollectNursery(env)
                if !gc_ok {
                    _ = WithLiveTierRuntimeEnv[u32](tier.ctx, env, &0, fn(e: mut runtime.Env, rt: mut LiveTierState, unused: &u32): LiveHookOut {
                        _ = e
                        _ = unused
                        rt.collect_ok = false
                        return LiveHookOut.Ok(v: false)
                    })
                    return EntInternal(env)
                }
            }
            fin_arg := (res: resume, did_gc: need_gc)
            stored := WithLiveTierRuntimeEnv[(res: LiveResumeEntry, did_gc: bool)](tier.ctx, env, &fin_arg, fn(e: mut runtime.Env, rt: mut LiveTierState, fa: &(res: LiveResumeEntry, did_gc: bool)): LiveHookOut {
                _ = e
                if fa.did_gc {
                    rt.gc_collections +%= 1
                }
                rt.resumes.Push(fa.res) else {
                    rt.recon_ok = false
                    return LiveHookOut.Ok(v: false)
                }
                return LiveHookOut.Ok(v: true)
            }) else { return EntInternal(env) }
            return match stored {
                .Ok(v) { if v { u64(0) } else { EntInternal(env) } }
                _ { EntInternal(env) }
            }
        }
        _ { return EntInternal(env) }
    }
}

LiveShimResumeBaseline(cx_addr: uint): u64 {
    return EntDispatchEnv[u64](cx_addr, u64(cx_addr), LiveResumeIn)
}

LiveResumeIn(env: mut runtime.Env, cx_addr: u64): u64 {
    var exit_pc: u64 = 0
    var lumen_fp: u64 = 0
    {
        c := &*env.s.agent_cx
        if u64(raw.Addr(raw.Of(c))) != cx_addr || !env.pk.Pairs(c) {
            return word.Exc
        }
        exit_pc = u64(c.exit_pc)
        lumen_fp = c.lumen_fp
    }
    tier := env.tier else { return EntInternal(env) }
    range := vm.CodeMapLookup(exit_pc) else { return EntInternal(env) }
    arg := LiveResumeArg(exit_pc: exit_pc, code_index: range.code_index)
    out := WithLiveTierRuntimeEnv[LiveResumeArg](tier.ctx, env, &arg, fn(e: mut runtime.Env, rt: mut LiveTierState, a: &LiveResumeArg): LiveHookOut {
        idx := rt.FindFnByCodeIndex(a.code_index) else { return LiveHookOut.Resume(ok: false, base: 0, fp: 0, pc: 0) }
        if a.exit_pc != rt.fns[idx].resume_return {
            return LiveHookOut.Resume(ok: false, base: 0, fp: 0, pc: 0)
        }
        cur_cx := raw.Addr(raw.Of(&*e.s.agent_cx))
        var found := -1
        var ri := rt.resumes.Len()
        for ri > 0 {
            ri -= 1
            r := rt.resumes[ri]
            if r.cx_addr == cur_cx && r.code_index == rt.fns[idx].code_index && r.fp == e.s.agent_cx.lumen_fp {
                found = ri
                break
            }
        }
        if found < 0 {
            return LiveHookOut.Resume(ok: false, base: 0, fp: 0, pc: 0)
        }
        pending := rt.resumes.Remove(found)
        if pending.base != pending.fp { rt.inline_resumes +%= 1 }
        rt.resume_calls +%= 1
        return LiveHookOut.Resume(ok: true, base: pending.base, fp: pending.fp, pc: pending.pc)
    }) else { return FailResumeInRay(env, lumen_fp) }
    return match out {
        .Resume(ok, base, fp, pc) {
            if !ok { FailResumeInRay(env, lumen_fp) } else { ResumeFramesInRay(env, base, fp, pc) }
        }
        _ { FailResumeInRay(env, lumen_fp) }
    }
}

StageLiveExitRecords(a: &Arena, scratch: &Arena, table: &trusted.CodeTable,
    f: &LiveHeliosFn): layout.CompileError!ExitRecords from a, table {
    var mf := helios_ir.MachFunc.New(scratch, DefaultHeliosAbi())
    try mf.Finish(scratch)
    var build := try helios_ir.MachAllocBuild.New(scratch, &mf)
    build.SetFrameSlots(f.spill_words)
    alloc := try build.Finish(scratch)
    return try StageExitRecords(a, scratch, table, f.inline_functions, f.exit_bytes, f.constants, &alloc)
}

LiveReadExitSave(c: &cx.Cx, exit_save_offset: int, spill_words: int, save_addr: u64,
    out_save: mut [helios.ExitSaveAreaBytes / 8]u64, out_spill: mut []u64): ?word.Value {
    if exit_save_offset >= 0 || layout.HeliosClosure >= 0 || spill_words < 0 ||
        spill_words > 0x0FFF_FFFF || out_spill.Len() != spill_words {
        return none
    }
    save_neg := Trunc[u64](-exit_save_offset)
    closure_neg := Trunc[u64](-layout.HeliosClosure)
    exit_fp := u64(c.exit_fp)
    if exit_fp == 0 || (exit_fp & 15) != 0 || exit_fp < save_neg || exit_fp < closure_neg {
        return none
    }
    expected_save := exit_fp -% save_neg
    closure_addr := exit_fp -% closure_neg
    if save_addr != expected_save {
        return none
    }
    remaining := u64(stdrt.StackRemaining())
    (lo, hi) := stdrt.StackBounds()
    bottom := u64(lo)
    top := u64(hi)
    if remaining == 0 || top <= bottom || remaining >= top - bottom {
        return none
    }
    sp := bottom + remaining
    entry_top := u64(c.entry_top)
    if entry_top != 0 && (exit_fp >= entry_top || entry_top > top) {
        return none
    }
    save_bytes := Trunc[u64](helios.ExitSaveAreaBytes)
    if (save_addr & 7) != 0 || save_addr < sp || save_addr >= top || save_bytes > top - save_addr ||
        (closure_addr & 7) != 0 || closure_addr < sp || closure_addr >= top || 8 > top - closure_addr {
        return none
    }
    spill_bytes := Trunc[u64](spill_words * layout.FrameWordBytes)
    if spill_bytes > closure_addr || closure_addr -% spill_bytes < sp {
        return none
    }
    for i in 0..(helios.ExitSaveAreaBytes / 8) {
        out_save[i] = *RtRef[u64](Trunc[uint](save_addr +% Trunc[u64](8 * i)))
    }
    closure_word := *RtRef[word.Value](Trunc[uint](closure_addr))
    for k in 0..spill_words {
        slot := helios_ir.SlotFirstSpill - Trunc[i32](k)
        slot_addr := exit_fp -% Trunc[u64](-i64(slot) * i64(layout.FrameWordBytes))
        out_spill[k] = *RtRef[u64](Trunc[uint](slot_addr))
    }
    return some(closure_word)
}
