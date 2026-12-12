import oct_exec.regex
import oct_exec.runtime
import oct_heap.cx
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.protector
import oct_platform.vm
import rx
import std.atomic
import std.raw

struct LiveOnBudgetArg {
    fn_idx: u32
    agent_id: u32
}

LiveTierState.EnqueueBgCompile(&self, fn_idx: u32, target_tier: u8) {
    if self.bg_ring.Len() == 0 {
        return
    }
    packed := (u64(target_tier) << 32) | u64(fn_idx +% 1)
    // acq_rel; pairs with the acquire load in DequeueBgCompile
    idx := self.bg_tail.FetchAdd(1, atomic.AcqRel)
    slot := Cast[int](idx & Trunc[u32](self.bg_ring.Len() - 1))
    // release; pairs with the acq_rel swap in DequeueBgCompile
    self.bg_ring[slot].Store(packed, atomic.Release)
}

LiveTierState.DequeueBgCompile(&self): ?LiveBgCompileReq {
    if self.bg_ring.Len() == 0 {
        return none
    }
    mask := Trunc[u32](self.bg_ring.Len() - 1)
    // acquire; pairs with the acq_rel compare-exchange in DequeueBgCompile
    head := self.bg_head.Load(atomic.Acquire)
    // acquire; pairs with the acq_rel fetch-add in EnqueueBgCompile
    tail := self.bg_tail.Load(atomic.Acquire)
    if head == tail {
        return none
    }
    slot := Cast[int](head & mask)
    // acq_rel; pairs with the release store in EnqueueBgCompile
    val := self.bg_ring[slot].Swap(0, atomic.AcqRel)
    if val == 0 {
        return none
    }
    // acq_rel; pairs with the acquire load of bg_head in DequeueBgCompile
    _ = self.bg_head.CompareExchange(head, head +% 1, atomic.AcqRel, atomic.Acquire)
    low := Trunc[u32](val)
    if low == 0 {
        return none
    }
    return some(LiveBgCompileReq(fn_index: low -% 1, target_tier: Trunc[u8](val >> 32)))
}

LiveTierState.PublishOsrEntry(&self, fn_idx: u32, code_index: u32, osr_addr: u64) {
    self.PublishOsrEntryAt(fn_idx, code_index, osr_addr, LiveNoLoopPc)
}

LiveTierState.PublishOsrEntryAt(&self, fn_idx: u32, code_index: u32, osr_addr: u64, osr_pc: u32) {
    if self.osr_seqs.Len() == 0 || self.osr_tags.Len() == 0 || self.osr_addrs.Len() == 0 || self.osr_pcs.Len() == 0 || osr_addr == 0 {
        return
    }
    slot := Cast[int](fn_idx & OsrDirectMask)
    tag := (u64(code_index) << 32) | u64(fn_idx +% 1)
    // relaxed; single-writer seqlock serialized by state_lock
    s0 := self.osr_seqs[slot].Load(atomic.Relaxed)
    // release; pairs with the acquire seqlock check in LookupOsrEntryAtLockFree (odd = writing)
    self.osr_seqs[slot].Store(s0 +% 1, atomic.Release)
    // release; pairs with the acquire load of osr_addrs in LookupOsrEntryAtLockFree
    self.osr_addrs[slot].Store(osr_addr, atomic.Release)
    // release; pairs with the acquire load of osr_pcs in LookupOsrEntryAtLockFree
    self.osr_pcs[slot].Store(osr_pc, atomic.Release)
    // release; pairs with the acquire load of osr_tags in LookupOsrEntryAtLockFree
    self.osr_tags[slot].Store(tag, atomic.Release)
    // release; pairs with the acquire seqlock check in LookupOsrEntryAtLockFree (even = published)
    self.osr_seqs[slot].Store(s0 +% 2, atomic.Release)
}

LiveTierState.ClearOsrEntry(&self, fn_idx: u32) {
    if self.osr_seqs.Len() == 0 || self.osr_tags.Len() == 0 || self.osr_addrs.Len() == 0 || self.osr_pcs.Len() == 0 {
        return
    }
    slot := Cast[int](fn_idx & OsrDirectMask)
    // relaxed; single-writer check serialized by state_lock
    cur_tag := self.osr_tags[slot].Load(atomic.Relaxed)
    if Trunc[u32](cur_tag) != fn_idx +% 1 {
        return
    }
    // relaxed; single-writer seqlock serialized by state_lock
    s0 := self.osr_seqs[slot].Load(atomic.Relaxed)
    // release; pairs with the acquire seqlock check in LookupOsrEntryAtLockFree (odd = writing)
    self.osr_seqs[slot].Store(s0 +% 1, atomic.Release)
    // release; pairs with the acquire load of osr_tags in LookupOsrEntryAtLockFree
    self.osr_tags[slot].Store(0, atomic.Release)
    // release; pairs with the acquire load of osr_addrs in LookupOsrEntryAtLockFree
    self.osr_addrs[slot].Store(0, atomic.Release)
    // release; pairs with the acquire load of osr_pcs in LookupOsrEntryAtLockFree
    self.osr_pcs[slot].Store(LiveNoLoopPc, atomic.Release)
    // release; pairs with the acquire seqlock check in LookupOsrEntryAtLockFree (even = cleared)
    self.osr_seqs[slot].Store(s0 +% 2, atomic.Release)
}

LiveTierState.LookupOsrEntryLockFree(&self, fn_idx: u32): (code_index: u32, osr_addr: u64) {
    return self.LookupOsrEntryAtLockFree(fn_idx, LiveNoLoopPc)
}

LiveTierState.LookupOsrEntryAtLockFree(&self, fn_idx: u32, req_pc: u32): (code_index: u32, osr_addr: u64) {
    if self.osr_seqs.Len() == 0 || self.osr_tags.Len() == 0 || self.osr_addrs.Len() == 0 || self.osr_pcs.Len() == 0 {
        return (code_index: 0, osr_addr: 0)
    }
    slot := Cast[int](fn_idx & OsrDirectMask)
    for _ in 0..4 {
        // acquire; pairs with the release seqlock stores in PublishOsrEntryAt, ClearOsrEntry, and Close
        s1 := self.osr_seqs[slot].Load(atomic.Acquire)
        if (s1 & 1) != 0 {
            continue
        }
        // acquire; pairs with the release store of osr_tags in PublishOsrEntryAt, ClearOsrEntry, and Close
        tag := self.osr_tags[slot].Load(atomic.Acquire)
        // acquire; pairs with the release store of osr_addrs in PublishOsrEntryAt, ClearOsrEntry, and Close
        addr := self.osr_addrs[slot].Load(atomic.Acquire)
        // acquire; pairs with the release store of osr_pcs in PublishOsrEntryAt, ClearOsrEntry, and Close
        pc := self.osr_pcs[slot].Load(atomic.Acquire)
        // acquire; pairs with the release seqlock stores in PublishOsrEntryAt, ClearOsrEntry, and Close
        s2 := self.osr_seqs[slot].Load(atomic.Acquire)
        if s1 != s2 {
            continue
        }
        if Trunc[u32](tag) != fn_idx +% 1 || addr == 0 {
            return (code_index: 0, osr_addr: 0)
        }
        if req_pc != LiveNoLoopPc && pc != LiveNoLoopPc && pc != req_pc {
            return (code_index: 0, osr_addr: 0)
        }
        ci := Trunc[u32](tag >> 32)
        if self.IsCodeRetiredLockFree(ci) {
            return (code_index: 0, osr_addr: 0)
        }
        return (code_index: ci, osr_addr: addr)
    }
    return (code_index: 0, osr_addr: 0)
}

LiveTierOnBudget(ctx: uint, cx_ref: mut cx.Cx, fn_idx: u32) {
    if ctx == 0 || (ctx & 7) != 0 {
        return
    }
    arg := LiveOnBudgetArg(fn_idx: fn_idx, agent_id: cx_ref.agent_id)
    _ = WithLiveTierRuntimeCx[LiveOnBudgetArg](ctx, &*cx_ref, &arg, fn(st: mut LiveTierState, a: &LiveOnBudgetArg): LiveHookOut {
        st.on_budget_calls +%= 1
        st.code_gc.AgentSafepoint(a.agent_id)
        if st.tier_mode == TierMode.RayOnly {
            return LiveHookOut.Ok(v: true)
        }
        st.EnqueueBgCompile(a.fn_idx, trusted.CodeKindFnGlint)
        for existing in st.budget_queue.Items() {
            if existing == a.fn_idx {
                return LiveHookOut.Ok(v: true)
            }
        }
        st.budget_queue.Push(a.fn_idx) else {}
        return LiveHookOut.Ok(v: true)
    })
}

// Live native entries use the full register-save route. Glint, including
// OSR code, can call a Helios target without leaving this entry.
LiveTierEnter(ctx: uint, env: mut runtime.Env, code_addr: uint, fp: u64): word.Value {
    if !IsJsJitSupported() || fp == 0 || code_addr == 0 || ctx == 0 || (ctx & 7) != 0 {
        return EntInternal(env)
    }
    st := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st.magic != LiveTierMagic || st.self_addr != ctx || st.closed_atomic.Load(atomic.Acquire) != 0 {
        return EntInternal(env)
    }
    // Code may be shared by many agents. Borrow only the active queue's
    // fixed-capacity table for this native entry and restore any outer
    // entry on reentrancy. PropSlot allocates just once and the API
    // rejects capacity changes after that first allocation.
    old_ascii := env.s.agent_cx.ascii_units
    env.s.agent_cx.ascii_units = raw.Addr(raw.Of(&env.jobs.ascii_units[0]))
    old_props := env.s.agent_cx.ray_props
    old_mask := env.s.agent_cx.ray_prop_mask
    old_atom := env.s.agent_cx.prototype_atom
    nprops := env.jobs.ray_ic.props.Len()
    if nprops > 0 {
        env.s.agent_cx.ray_props = raw.Addr(raw.Of(&env.jobs.ray_ic.props.Items()[0]))
        env.s.agent_cx.ray_prop_mask = Trunc[u32](nprops - 1)
        env.s.agent_cx.prototype_atom = env.names.prototype
    } else {
        env.s.agent_cx.ray_props = 0
    }
    defer {
        env.s.agent_cx.ascii_units = old_ascii
        env.s.agent_cx.ray_props = old_props
        env.s.agent_cx.ray_prop_mask = old_mask
        env.s.agent_cx.prototype_atom = old_atom
    }
    fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    fn_entry := env.code.GetFunction(fn_idx) else {
        return EntInternal(env)
    }
    kind := fn_entry.Kind()
    code_idx := fn_entry.CodeIndex()
    target_u64 := u64(code_addr)
    // Fast Path 0 (`[B-4]` / CT8.1 / L6-15): agent-owned Helios overlay takes precedence over cluster code
    // whenever `target_u64` is either the overlay address directly or the cluster function's entry address
    // (e.g., `EmitGlintCallDirect` overlay bail -> `CallGeneric` -> `EnterJit`), routing through `entry_route_full`
    // to preserve Win64 `xmm6..xmm15`. Foreign agents' overlay addresses still fail closed (`EntInternal`).
    ov_addr := AgentOverlayRead(&*env.s.agent_cx, env.pk, fn_idx)
    if ov_addr != 0 && (target_u64 == ov_addr || target_u64 == fn_entry.EntryAddr()) {
        got := vm.CodeMapLookup(ov_addr) else {
            return EntInternal(env)
        }
        if got.cluster_id != st.cfg.cluster_id || st.IsCodeRetiredLockFree(got.code_index) {
            return EntInternal(env)
        }
        // acquire; pairs with the release in InstallBaseStubs and LiveTierRuntime.Close
        full := st.entry_route_full.Load(atomic.Acquire)
        if full == 0 {
            return EntInternal(env)
        }
        if env.s.agent_cx.code_table == 0 {
            env.s.agent_cx.code_table = Trunc[uint](env.code.TableBase())
        }
        if env.s.agent_cx.shape_table == 0 {
            env.s.agent_cx.shape_table = Trunc[uint](env.ss.Table().TableBase())
        }
        // relaxed; monotonic telemetry counter read by LiveTierState.Stats
        _ = st.helios_entries.FetchAdd(1, atomic.Relaxed)
        return CallWin64Route(Trunc[uint](full), env, Trunc[uint](ov_addr), fp)
    }
    // Fast Path 1: Cluster-wide Glint function or Glint OSR entry -> full Win64 EntryRoute (`[B-11]`, preserving
    // Win64 `xmm6..xmm15` so direct Glint->Helios O1/O2 calls in `EmitGlintCallDirect` are XMM-safe).
    if kind == trusted.CodeKindFnGlint && !st.IsCodeRetiredLockFree(code_idx) {
        if env.s.agent_cx.code_table == 0 {
            env.s.agent_cx.code_table = Trunc[uint](env.code.TableBase())
        }
        if env.s.agent_cx.shape_table == 0 {
            env.s.agent_cx.shape_table = Trunc[uint](env.ss.Table().TableBase())
        }
        if fn_entry.EntryAddr() == target_u64 {
            // acquire; pairs with the release in InstallBaseStubs and LiveTierRuntime.Close
            full := st.entry_route_full.Load(atomic.Acquire)
            if full == 0 {
                return EntInternal(env)
            }
            // relaxed; monotonic telemetry counter read by LiveTierState.Stats
            _ = st.glint_entries.FetchAdd(1, atomic.Relaxed)
            return CallWin64Route(Trunc[uint](full), env, code_addr, fp)
        }
        osr := st.LookupOsrEntryLockFree(fn_idx)
        if osr.osr_addr == target_u64 && osr.code_index == code_idx {
            // acquire; pairs with the release in InstallBaseStubs and LiveTierRuntime.Close
            full := st.entry_route_full.Load(atomic.Acquire)
            if full == 0 {
                return EntInternal(env)
            }
            // relaxed; monotonic telemetry counter read by LiveTierState.Stats
            _ = st.glint_entries.FetchAdd(1, atomic.Relaxed)
            // relaxed; monotonic telemetry counter read by LiveTierState.Stats
            _ = st.osr_entries.FetchAdd(1, atomic.Relaxed)
            return CallWin64Route(Trunc[uint](full), env, code_addr, fp)
        }
    }
    // Fast Path 2: Cluster-wide Helios O1/O2 -> full Win64 EntryRoute (preserving xmm6..xmm15).
    if (kind == trusted.CodeKindFnHeliosO1 || kind == trusted.CodeKindFnHeliosO2) &&
        fn_entry.EntryAddr() == target_u64 && !st.IsCodeRetiredLockFree(code_idx) {
        if env.s.agent_cx.code_table == 0 {
            env.s.agent_cx.code_table = Trunc[uint](env.code.TableBase())
        }
        if env.s.agent_cx.shape_table == 0 {
            env.s.agent_cx.shape_table = Trunc[uint](env.ss.Table().TableBase())
        }
        // acquire; pairs with the release in InstallBaseStubs and LiveTierRuntime.Close
        full := st.entry_route_full.Load(atomic.Acquire)
        if full == 0 {
            return EntInternal(env)
        }
        // relaxed; monotonic telemetry counter read by LiveTierState.Stats
        _ = st.helios_entries.FetchAdd(1, atomic.Relaxed)
        return CallWin64Route(Trunc[uint](full), env, code_addr, fp)
    }
    // Fast Path 2b: Cluster-wide Helios OSR entry -> full Win64 EntryRoute (preserving xmm6..xmm15).
    osr_h := st.LookupOsrEntryAtLockFree(fn_idx, env.s.agent_cx.lumen_pc)
    if osr_h.osr_addr == target_u64 && osr_h.code_index != 0 && !st.IsCodeRetiredLockFree(osr_h.code_index) {
        if ce := env.code.GetCodeObject(osr_h.code_index) {
            if ce.Kind() == trusted.CodeKindHeliosFn && ce.EntryAddr() == target_u64 {
                if env.s.agent_cx.code_table == 0 {
                    env.s.agent_cx.code_table = Trunc[uint](env.code.TableBase())
                }
                if env.s.agent_cx.shape_table == 0 {
                    env.s.agent_cx.shape_table = Trunc[uint](env.ss.Table().TableBase())
                }
                // W2C defense-in-depth (B1, B2): if the Helios OSR code object's realm dep is already `DepInvalid`,
                // retire/clear this stale OSR slot immediately and restore live Glint OSR (or return `word.Fallback`
                // to resume Ray cleanly without calling already-retired Helios code).
                if env.realm.ReadCodeDep(osr_h.code_index) == protector.DepInvalid {
                    req := LiveDepRetireArg(fn_index: fn_idx, stale_code_index: osr_h.code_index)
                    restored_out := WithLiveTierRuntimeEnv[LiveDepRetireArg](ctx, env, &req, fn(e: mut runtime.Env, rt: mut LiveTierState, a: &LiveDepRetireArg): LiveHookOut {
                        return LiveHookOut.Addr(v: Trunc[uint](RetireDepInvalidOsrLocked(e, rt, a.fn_index, a.stale_code_index)))
                    })
                    if ro := restored_out {
                        restored_addr := match ro {
                            .Addr(v) { v }
                            _ { uint(0) }
                        }
                        if restored_addr != 0 {
                            // acquire; pairs with the release in InstallBaseStubs and LiveTierRuntime.Close
                            full_dep := st.entry_route_full.Load(atomic.Acquire)
                            if full_dep == 0 {
                                return EntInternal(env)
                            }
                            // relaxed; monotonic telemetry counter read by LiveTierState.Stats
                            _ = st.glint_entries.FetchAdd(1, atomic.Relaxed)
                            // relaxed; monotonic telemetry counter read by LiveTierState.Stats
                            _ = st.osr_entries.FetchAdd(1, atomic.Relaxed)
                            return CallWin64Route(Trunc[uint](full_dep), env, restored_addr, fp)
                        }
                    }
                    // No live Glint OSR fallback (or `osr_h.code_index` was already retired by a racing agent):
                    // return `word.Fallback` so `EnterJitOsr`/Ray resumes cleanly without calling retired Helios code.
                    return word.Fallback
                }
                // acquire; pairs with the release in InstallBaseStubs and LiveTierRuntime.Close
                full := st.entry_route_full.Load(atomic.Acquire)
                if full == 0 {
                    return EntInternal(env)
                }
                // relaxed; monotonic telemetry counter read by LiveTierState.Stats
                _ = st.osr_entries.FetchAdd(1, atomic.Relaxed)
                // relaxed; monotonic telemetry counter read by LiveTierState.Stats
                _ = st.helios_entries.FetchAdd(1, atomic.Relaxed)
                return CallWin64Route(Trunc[uint](full), env, code_addr, fp)
            }
        }
    }
    return EntInternal(env)
}

// Lock-free O(1) OSR entry lookup (`O11`, `O12B`): matches Glint multi-PC OSR or Helios single-header `pc` OSR.
LiveTierOsrEntry(ctx: uint, cx_ref: &cx.Cx, fn_idx: u32, pc: u32): uint {
    _ = cx_ref
    if !IsJsJitSupported() || ctx == 0 || (ctx & 7) != 0 {
        return 0
    }
    st := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st.magic != LiveTierMagic || st.self_addr != ctx || st.closed_atomic.Load(atomic.Acquire) != 0 {
        return 0
    }
    osr := st.LookupOsrEntryAtLockFree(fn_idx, pc)
    return Trunc[uint](osr.osr_addr)
}

LiveTierCompileRegex(ctx: uint, pat_id: u32): bool {
    out := WithLiveTierRuntime[u32](ctx, &pat_id, fn(st: mut LiveTierState, id: &u32): LiveHookOut {
        for i in 0..st.rx_entries.Len() {
            e := &st.rx_entries[i]
            if e.pat_id == *id {
                return LiveHookOut.Ok(v: e.registers.IsSome() && e.range.IsSome())
            }
        }
        return LiveHookOut.Ok(v: false)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

struct LiveRunRxArgs {
    pat_id: u32
    input_ptr: uint
    start_pos: i32
}

LiveTierRunRegex(ctx: uint, pat_id: u32, input_ptr: uint, start_pos: i32): i32 {
    if !IsJsJitSupported() || start_pos < 0 {
        return -1
    }
    args := LiveRunRxArgs(pat_id: pat_id, input_ptr: input_ptr, start_pos: start_pos)
    out := WithLiveTierRuntime[LiveRunRxArgs](ctx, &args, fn(st: mut LiveTierState, a: &LiveRunRxArgs): LiveHookOut {
        return LiveHookOut.I32(v: st.RunRxInternal(a.pat_id, a.input_ptr, a.start_pos))
    }) else { return -1 }
    return match out {
        .I32(v) { v }
        _ { -1 }
    }
}

LiveTierState.RunRxInternal(mut self, pat_id: u32, input_ptr: uint, start_pos: i32): i32 {
    if self.closed {
        return -1
    }
    var rx_idx := -1
    for i in 0..self.rx_entries.Len() {
        if self.rx_entries[i].pat_id == pat_id {
            rx_idx = i
            break
        }
    }
    if rx_idx < 0 {
        return -1
    }
    regs := if c := &self.rx_entries[rx_idx].registers { c } else { return -1 }
    range := self.rx_entries[rx_idx].range else { return -1 }
    empty_in: [0]u8 = []
    var input := empty_in[..]
    var found_in := false
    for s in self.rx_inputs.Items() {
        if s.token == input_ptr {
            input = s.bytes
            found_in = true
            break
        }
    }
    if !found_in || start_pos < 0 || Cast[int](start_pos) > input.Len() {
        return -1
    }
    var sc := self.a.Sub() else { return -1 }
    defer sc.Free()
    start_loc := Cast[u64](start_pos) * 2
    sticky := self.rx_entries[rx_idx].sticky
    step_limit := self.rx_entries[rx_idx].step_limit
    slice_budget := self.rx_entries[rx_idx].slice_budget
    var sess := TierRxSession.FromRegisters(&sc, regs, start_loc, sticky, step_limit, slice_budget) else {
        return -1
    }
    if sess.stack.Len() == 0 || sess.vals.Len() == 0 {
        return -1
    }
    var dummy: u8 = 0
    b_ptr := if input.Len() > 0 { raw.Addr(raw.Of(&input[0])) } else { raw.Addr(raw.Of(&dummy)) }
    b_len := Cast[u64](input.Len())
    var st := LiveRxNativeState(
        stack_ptr: Trunc[u64](raw.Addr(raw.OfMut[rx.StackEntry](mut sess.stack.ItemsMut()[0]))),
        stack_top: 0,
        stack_cap: sess.stack_cap,
        vals_ptr: Trunc[u64](raw.Addr(raw.OfMut[u64](mut sess.vals.ItemsMut()[0]))),
        vals_len: sess.vals_len,
        poll_ptr: 0,
        budget: sess.budget,
        start_loc: start_loc,
        resume_loc: sess.resume_loc,
        star_n: 0,
        scan_at: 0,
        resume_pc: 0,
        resume: 0,
        phase: 0,
        star_live: 0,
        sticky: if sess.sticky { u32(1) } else { u32(0) },
        pad: 0,
    )
    for {
        st.stack_ptr = Trunc[u64](raw.Addr(raw.OfMut[rx.StackEntry](mut sess.stack.ItemsMut()[0])))
        st.stack_cap = sess.stack_cap
        st.vals_ptr = Trunc[u64](raw.Addr(raw.OfMut[u64](mut sess.vals.ItemsMut()[0])))
        st.vals_len = sess.vals_len
        st.budget = sess.budget
        st.resume = sess.resume
        st.resume_loc = sess.resume_loc
        res := CallRxNative(Trunc[uint](range.start), b_ptr, b_len, start_loc, mut st)
        sess.budget = st.budget
        sess.resume_loc = st.resume_loc
        action := sess.HandleYieldPoke(res, self.pk, slice_budget)
        match action {
            .Matched {
                loc0 := sess.vals[0]
                if loc0 == regex.NoLoc {
                    return start_pos
                }
                pos := loc0 >> 1
                if pos > 0x7FFF_FFFF {
                    return -1
                }
                return Trunc[i32](pos)
            }
            .NoMatch { return -1 }
            .Resume {}
            .Interrupted | .StepLimit { return -1 }
        }
    }
}

LiveTierWorkerStep(ctx: uint): bool {
    out := WithLiveTierRuntime[u32](ctx, &0, fn(st: mut LiveTierState, unused: &u32): LiveHookOut {
        _ = unused
        st.worker_steps +%= 1
        if !st.step_plan.active || st.step_plan.done {
            return LiveHookOut.Ok(v: false)
        }
        st.step_plan.steps += 1
        st.step_plan.done = true
        return LiveHookOut.Ok(v: true)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

// Zero-allocation `stack.LiveNativeMapProvider` over `LiveTierState` (`[B-7]`): serves real variable-length
// `LiveHeliosFn.smap_words` for every active Helios function and `ray_maps` for per-region `EnterRay`/`EnterNative`.
impl stack.LiveNativeMapProvider for LiveTierState {
    LookupFrameMap(&self, got: &vm.CodeRange, descriptor: u64, code_table: &trusted.CodeTable): ?stack.LiveNativeFrameMap from self, code_table {
        kind := Trunc[u32](descriptor >> 28)
        if kind == 2 {
            for i in 0..self.fns.Len() {
                f := &self.fns[i]
                if f.freed || f.smap_words.Len() == 0 {
                    continue
                }
                if f.range.start == got.start && f.range.end == got.end &&
                    f.range.cluster_id == got.cluster_id && f.range.code_index == got.code_index {
                    return stack.StageVariableStackMap(code_table, f.range, 2, f.smap_words)
                }
            }
            return none
        }
        if kind == 4 {
            for i in 0..self.region_stubs.Len() {
                rs := &self.region_stubs[i]
                if rs.ray_range.start == got.start && rs.ray_range.end == got.end &&
                    rs.ray_range.cluster_id == got.cluster_id && rs.ray_range.code_index == got.code_index {
                    return stack.StageVariableStackMap(code_table, rs.ray_range, 4, &self.ray_maps)
                }
                if rs.native_range.start == got.start && rs.native_range.end == got.end &&
                    rs.native_range.cluster_id == got.cluster_id && rs.native_range.code_index == got.code_index {
                    return stack.StageVariableStackMap(code_table, rs.native_range, 4, &self.native_maps)
                }
            }
            return none
        }
        if kind == WasmFrameKind {
            for i in 0..self.wasm.code_objects.Len() {
                co := &self.wasm.code_objects[i]
                if co.retired || co.smap_words.Len() == 0 {
                    continue
                }
                if co.range.start == got.start && co.range.end == got.end &&
                    co.range.cluster_id == got.cluster_id && co.range.code_index == got.code_index {
                    return stack.StageVariableStackMap(code_table, co.range, WasmFrameKind, co.smap_words)
                }
            }
            return none
        }
        return none
    }
}

LiveTierSnapshotNativeRoots(
    ctx: uint,
    c: &cx.Cx,
    table: &trusted.CodeTable,
    out: mut List[u64],
): bool {
    out.Clear()
    if c.entry_top == 0 {
        return true
    }
    if ctx == 0 || (ctx & 7) != 0 {
        return false
    }
    st_ro := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return false
    }
    lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
    var g := lock_ref.Lock()
    defer g.Unlock()
    ok := stack.SnapshotLiveNativeRoots(c, table, st_ro, out) else { false }
    if !ok {
        RtWithMut[LiveTierState, u32](ctx, 0, fn(st: mut LiveTierState, unused: u32) {
            _ = unused
            st.collect_ok = false
        })
    }
    return ok
}

LiveTierWriteBackNativeRoots(
    ctx: uint,
    c: &cx.Cx,
    table: &trusted.CodeTable,
    words: []u64,
): bool {
    if c.entry_top == 0 || words.Len() == 0 {
        return true
    }
    if ctx == 0 || (ctx & 7) != 0 {
        return false
    }
    st_ro := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return false
    }
    lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
    var g := lock_ref.Lock()
    defer g.Unlock()
    stack.WriteBackLiveNativeRoots(c, table, st_ro, words) else {
        return false
    }
    return true
}

CallRxNative(code_addr: uint, b_ptr: uint, b_len: u64, start_loc: u64, st: mut LiveRxNativeState): rx.MatchResult {
    if SizeOf[LiveRxNativeState]() != SizeOf[rx.MatchState]() {
        return rx.MatchResult.NoMatch
    }
    st_ptr := raw.Addr(raw.OfMut(st))
    var raw_res: u32 = u32(rx.MatchResult.NoMatch)
    unsafe "invariant: code_addr names a sealed non-collecting Win64/SysV regex entry inside LiveTierRuntime's live CodeInstaller region and b_ptr/st_ptr remain valid for the duration of the synchronous call; established by: LiveTierRuntime.RunRxInternal" {
        f := raw.FnFromAddr[LiveRxNativeFn](code_addr)
        raw_res = f(b_ptr, b_len, start_loc, st_ptr)
    }
    return match raw_res {
        0 { rx.MatchResult.Match }
        1 { rx.MatchResult.NoMatch }
        2 { rx.MatchResult.Budget }
        3 { rx.MatchResult.Interrupted }
        4 { rx.MatchResult.StackFull }
        _ { rx.MatchResult.NoMatch }
    }
}
