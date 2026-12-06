// Why: Implements GC-safe C `oct_value` handles, LIFO handle scopes, persistent strong/weak globals, and generation-checked per-agent resource tables without `unsafe`.
// What: `HandleArea` (`New`, `OpenScope`, `CloseScope`, `ResetUserScopes`, `Escape`, `Wrap`, `Unwrap`, `NewGlobal`, `NewWeakGlobal`, `GetGlobal`, `FreeGlobal`, `PollWeakGlobals`, `Close`) and `AgentTables` (`New`, `InternText`, `TextSpan`, `NextGen`, `Cleanup`).
// How: Encodes handle slot indices and 16-bit scope generations in NaN-boxed `u64` words backed by GC-rooted `VmStack` slots (`octavian.CapiSlots`), rejecting stale, cross-agent, or non-canonical NaN inputs.

import oct_inspector.inspector
import octavian

const HandleTagPrefix: u64 = 0xFFFF_0000_0000_0000
const CapiHandleCap: u64 = 1536
const CapiGlobalBase: u64 = 1536
const CapiGlobalCap: int = 512
const CapiTotalSlots: u64 = 2048

const ValueDoubleLimit: u64 = 0xFFF9_0000_0000_0000
const ValueTagMask: u64 = 0xFFFF_0000_0000_0000
const ValueHiMask: u64 = 0xFFFF_FFFF_0000_0000
const ValueHiInt32: u64 = 0xFFF9_0000_0000_0000
const ValueMaxValidSpecial: u64 = 0xFFFA_0000_0000_0003
const ValueMinSpecial: u64 = 0xFFFA_0000_0000_0000

const MaxCFrameDepth: u32 = 64

struct ScopeEntry {
    id: u64
    gen16: u16
    serial32: u32
    saved_top: u64
    escape_vm_slot: u64
    escaped: bool
    first_check_id: int
}

struct CheckHandleSlot {
    active: bool
    vm_slot: u64
    gen16: u16
    serial32: u32
    agent_sig: u64
}

struct GlobalEntry {
    active: bool
    gen32: u32
    weak: bool
    weak_pin: u64
    on_collect_fn: u64
    on_collect_ctx: u64
    collected: bool
}

/// Manages an entered agent's C handle scopes, escape slots, exact checking side-table, and strong/weak globals.
export linear mut view struct HandleArea {
    slots: octavian.CapiSlots
    a: &Arena
    checks_enabled: bool
    agent_sig: u64
    handle_top: u64
    next_scope_id: u64
    next_gen16: u16
    next_serial32: u32
    slot_gen16: [1536]u16
    scopes: List[ScopeEntry]
    check_slots: List[CheckHandleSlot]
    check_base_cid: u64
    globals: [CapiGlobalCap]GlobalEntry
    view_arena: Arena
}

// Computes an initial non-zero, agent-unique global generation so closed-agent globals never match a later agent.
InitGlobalGen32(agent_sig: u64, slot_idx: int): u32 {
    mixed := (agent_sig *% 0x9E37_79B1_85EB_CA87) ^ (Trunc[u64](slot_idx + 1) *% 0xC2B2_AE3D)
    g := Trunc[u32](mixed ^ (mixed >> 32)) | 1
    return if g == 0 { 1 } else { g }
}

/// Initializes a HandleArea backed by `CapiTotalSlots` VM-stack cells on `w`.
export HandleArea.New(w: mut octavian.Inside, a: &Arena, alloc: &Alloc, checks_enabled: bool, agent_sig: u64): ?HandleArea from a, alloc {
    slots := w.ReserveCapiSlots(CapiTotalSlots) else {
        return none
    }
    var view_arena := Arena.NewIn(alloc) else {
        w.ReleaseCapiSlots(slots)
        return none
    }
    var scopes := List[ScopeEntry].New(a)
    scopes.Push(ScopeEntry(
        id: 0,
        gen16: 1,
        serial32: 1,
        saved_top: 0,
        escape_vm_slot: 0,
        escaped: false,
        first_check_id: 0,
    )) else {
        view_arena.Free()
        w.ReleaseCapiSlots(slots)
        return none
    }
    var g: [CapiGlobalCap]GlobalEntry = [GlobalEntry(
        active: false,
        gen32: 1,
        weak: false,
        weak_pin: 0,
        on_collect_fn: 0,
        on_collect_ctx: 0,
        collected: false,
    ); CapiGlobalCap]
    for i in 0..CapiGlobalCap {
        g[i].gen32 = InitGlobalGen32(agent_sig, i)
    }
    return some(HandleArea(
        slots: slots,
        a: a,
        checks_enabled: checks_enabled,
        agent_sig: agent_sig,
        handle_top: 0,
        next_scope_id: 1,
        next_gen16: 2,
        next_serial32: 2,
        slot_gen16: [0; 1536],
        scopes: scopes,
        check_slots: List[CheckHandleSlot].New(a),
        check_base_cid: 0,
        globals: g,
        view_arena: view_arena,
    ))
}

struct DueWeakGlobal {
    cb: u64
    cb_ctx: u64
    g: u64
}

/// Returns `true` when at least `n` local handle slots remain available.
export HandleArea.HasSlotCapacity(&self, n: u64): bool {
    return self.handle_top +% n <= CapiHandleCap
}

/// Polls all weak globals, snapshots due callbacks while marking them collected, and invokes each `oct_weak_fn` once.
export HandleArea.PollWeakGlobals(mut self, w: mut octavian.Inside) {
    var sc := self.a.Sub() else {
        for i in 0..CapiGlobalCap {
            if self.globals[i].active && self.globals[i].weak && !self.globals[i].collected {
                target := w.ReadWeakRefPin(self.globals[i].weak_pin)
                if !octavian.IsWordRef(target) {
                    self.globals[i].collected = true
                    cb := self.globals[i].on_collect_fn
                    cb_ctx := self.globals[i].on_collect_ctx
                    g := (u64(self.globals[i].gen32) << 32) | Cast[u64](i + 1)
                    if cb != 0 {
                        CallWeakFn(cb, VoidFromAddr(cb_ctx), g)
                    }
                }
            }
        }
        return
    }
    defer sc.Free()
    var due := List[DueWeakGlobal].New(&sc)
    for i in 0..CapiGlobalCap {
        if self.globals[i].active && self.globals[i].weak && !self.globals[i].collected {
            target := w.ReadWeakRefPin(self.globals[i].weak_pin)
            if !octavian.IsWordRef(target) {
                self.globals[i].collected = true
                cb := self.globals[i].on_collect_fn
                if cb != 0 {
                    cb_ctx := self.globals[i].on_collect_ctx
                    g := (u64(self.globals[i].gen32) << 32) | Cast[u64](i + 1)
                    due.Push(DueWeakGlobal(cb: cb, cb_ctx: cb_ctx, g: g)) else {
                        CallWeakFn(cb, VoidFromAddr(cb_ctx), g)
                    }
                }
            }
        }
    }
    for d in due.Items() {
        CallWeakFn(d.cb, VoidFromAddr(d.cb_ctx), d.g)
    }
}

/// Releases weak-global pins and closes the HandleArea's VM-stack slots and copy arena.
export HandleArea.Close(self, w: mut octavian.Inside) {
    HandleArea(slots, a, checks_enabled, agent_sig, handle_top, next_scope_id, next_gen16, next_serial32, slot_gen16, scopes, check_slots, check_base_cid, globals, view_arena) := self
    for i in 0..CapiGlobalCap {
        if globals[i].active && globals[i].weak && globals[i].weak_pin != 0 {
            _ = w.UnpinCapiRoot(globals[i].weak_pin)
        }
    }
    _ = a
    _ = checks_enabled
    _ = agent_sig
    _ = handle_top
    _ = next_scope_id
    _ = next_gen16
    _ = next_serial32
    _ = slot_gen16
    _ = scopes
    _ = check_slots
    _ = check_base_cid
    view_arena.Free()
    w.ReleaseCapiSlots(slots)
}

/// Returns the Arena used to retain copied UTF-8 buffers for `oct_string_view` until outer scopes close.
export HandleArea.ViewArena(&self): &Arena from self {
    return &self.view_arena
}

// Encodes scope's 64-bit generation token combining gen16 and serial32.
PackScopeGen(gen16: u16, serial32: u32): u64 {
    return u64(gen16) | (u64(serial32) << 16)
}

/// Opens a new handle scope, reserving one escape slot in the enclosing scope.
export HandleArea.OpenScope(mut self, w: mut octavian.Inside): (status: i32, id: u64, generation: u64) {
    if self.handle_top >= CapiHandleCap {
        return (status: StOutOfMemory, id: 0, generation: 0)
    }
    saved_top := self.handle_top
    escape_vm_slot := saved_top
    self.slots.Store(mut *w, escape_vm_slot, octavian.CapiValueUndefined)
    self.slot_gen16[Cast[int](escape_vm_slot)] = 0
    self.handle_top += 1

    id := self.next_scope_id
    self.next_scope_id +%= 1
    if self.next_scope_id == 0 {
        self.next_scope_id = 1
    }

    gen16 := self.next_gen16
    self.next_gen16 = if self.next_gen16 >= 0xFFFE { 1 } else { self.next_gen16 + 1 }

    serial32 := self.next_serial32
    self.next_serial32 +%= 1
    if self.next_serial32 == 0 {
        self.next_serial32 = 1
    }

    self.scopes.Push(ScopeEntry(
        id: id,
        gen16: gen16,
        serial32: serial32,
        saved_top: saved_top,
        escape_vm_slot: escape_vm_slot,
        escaped: false,
        first_check_id: self.check_slots.Len(),
    )) else {
        self.handle_top = saved_top
        return (status: StOutOfMemory, id: 0, generation: 0)
    }
    return (status: StOk, id: id, generation: PackScopeGen(gen16, serial32))
}

HandleArea.ClearRange(mut self, w: mut octavian.Inside, from_slot: u64, first_check: int, serial32: u32) {
    var s := from_slot
    for s < self.handle_top {
        self.slots.Store(mut *w, s, octavian.CapiValueUndefined)
        self.slot_gen16[Cast[int](s)] = 0
        s += 1
    }
    self.handle_top = from_slot
    if self.checks_enabled {
        var i := first_check
        n := self.check_slots.Len()
        for i < n {
            if self.check_slots[i].serial32 == serial32 {
                self.check_slots[i].active = false
            }
            i += 1
        }
    }
}

/// Closes a scope in LIFO order; on out-of-order close, closes inner scopes too and returns OCT_INVALID_ARGUMENT.
export HandleArea.CloseScope(mut self, w: mut octavian.Inside, id: u64, generation: u64): i32 {
    n := self.scopes.Len()
    if n <= 1 || id == 0 {
        return StInvalidArgument
    }
    var found := -1
    var idx := n - 1
    for idx >= 1 {
        sc := self.scopes[idx]
        if sc.id == id && PackScopeGen(sc.gen16, sc.serial32) == generation {
            found = idx
            break
        }
        idx -= 1
    }
    if found < 1 {
        return StInvalidArgument
    }
    in_order := found == n - 1
    var k := n - 1
    for k >= found {
        sc := self.scopes[k]
        keep_top := if k == found && sc.escaped { sc.saved_top + 1 } else { sc.saved_top }
        self.ClearRange(mut *w, keep_top, sc.first_check_id, sc.serial32)
        _ = self.scopes.Pop()
        k -= 1
    }
    if self.scopes.Len() == 1 && self.handle_top == 0 {
        self.view_arena.Reset()
    }
    return if in_order { StOk } else { StInvalidArgument }
}

/// Closes all user scopes opened during a single `oct_agent_run` callback invocation.
export HandleArea.ResetUserScopes(mut self, w: mut octavian.Inside) {
    for self.scopes.Len() > 1 {
        last := self.scopes.Len() - 1
        sc := self.scopes[last]
        self.ClearRange(mut *w, sc.saved_top, sc.first_check_id, sc.serial32)
        _ = self.scopes.Pop()
    }
    root_ser := self.scopes[0].serial32
    self.ClearRange(mut *w, 0, 0, root_ser)
    if self.checks_enabled {
        self.check_base_cid +%= Cast[u64](self.check_slots.Len())
        self.check_slots.Clear()
    }
    self.view_arena.Reset()
}

/// Escapes `handle` from scope `(id, generation)` into the enclosing scope's reserved escape slot.
export HandleArea.Escape(mut self, w: mut octavian.Inside, id: u64, generation: u64, handle: u64): (status: i32, out_h: u64) {
    n := self.scopes.Len()
    if n < 2 || id == 0 {
        return (status: StInvalidArgument, out_h: 0)
    }
    top_idx := n - 1
    top := self.scopes[top_idx]
    if top.id != id || PackScopeGen(top.gen16, top.serial32) != generation {
        return (status: StInvalidArgument, out_h: 0)
    }
    if top.escaped {
        return (status: StInvalidArgument, out_h: 0)
    }
    val := self.Unwrap(&*w, handle) else {
        return (status: StWrongAgent, out_h: 0)
    }
    if !octavian.IsWordRef(val) {
        self.scopes[top_idx].escaped = true
        return (status: StOk, out_h: u64(val))
    }
    enc := self.scopes[top_idx - 1]
    self.slots.Store(mut *w, top.escape_vm_slot, val)
    self.scopes[top_idx].escaped = true
    if self.checks_enabled {
        abs_cid := self.check_base_cid +% Cast[u64](self.check_slots.Len())
        if abs_cid >= 0xFFFF_FFFF {
            self.slots.Store(mut *w, top.escape_vm_slot, octavian.CapiValueUndefined)
            self.scopes[top_idx].escaped = false
            return (status: StOutOfMemory, out_h: 0)
        }
        cid := Trunc[u32](abs_cid)
        self.check_slots.Push(CheckHandleSlot(
            active: true,
            vm_slot: top.escape_vm_slot,
            gen16: enc.gen16,
            serial32: enc.serial32,
            agent_sig: self.agent_sig,
        )) else {
            self.slots.Store(mut *w, top.escape_vm_slot, octavian.CapiValueUndefined)
            self.scopes[top_idx].escaped = false
            return (status: StOutOfMemory, out_h: 0)
        }
        h := HandleTagPrefix | (u64(enc.gen16) << 32) | u64(cid)
        return (status: StOk, out_h: h)
    }
    self.slot_gen16[Cast[int](top.escape_vm_slot)] = enc.gen16
    h := HandleTagPrefix | (u64(enc.gen16) << 32) | top.escape_vm_slot
    return (status: StOk, out_h: h)
}

/// Wraps an engine `word.Value` into either a direct non-ref NaN-boxed word or a slot handle in the innermost scope (06 5.4).
export HandleArea.Wrap(mut self, w: mut octavian.Inside, val: octavian.Value): (status: i32, out_h: u64) {
    if !octavian.IsWordRef(val) {
        return (status: StOk, out_h: u64(val))
    }
    if self.handle_top >= CapiHandleCap {
        return (status: StOutOfMemory, out_h: 0)
    }
    sc := self.scopes[self.scopes.Len() - 1]
    vm_slot := self.handle_top
    self.handle_top += 1
    self.slots.Store(mut *w, vm_slot, val)
    if self.checks_enabled {
        abs_cid := self.check_base_cid +% Cast[u64](self.check_slots.Len())
        if abs_cid >= 0xFFFF_FFFF {
            self.slots.Store(mut *w, vm_slot, octavian.CapiValueUndefined)
            self.handle_top = vm_slot
            return (status: StOutOfMemory, out_h: 0)
        }
        cid := Trunc[u32](abs_cid)
        self.check_slots.Push(CheckHandleSlot(
            active: true,
            vm_slot: vm_slot,
            gen16: sc.gen16,
            serial32: sc.serial32,
            agent_sig: self.agent_sig,
        )) else {
            self.slots.Store(mut *w, vm_slot, octavian.CapiValueUndefined)
            self.handle_top = vm_slot
            return (status: StOutOfMemory, out_h: 0)
        }
        h := HandleTagPrefix | (u64(sc.gen16) << 32) | u64(cid)
        return (status: StOk, out_h: h)
    }
    self.slot_gen16[Cast[int](vm_slot)] = sc.gen16
    h := HandleTagPrefix | (u64(sc.gen16) << 32) | vm_slot
    return (status: StOk, out_h: h)
}

IsValidNonRefBits(h: u64): bool {
    if h < ValueDoubleLimit {
        return octavian.IsValidWordDouble(octavian.Value(h))
    }
    if (h & ValueHiMask) == ValueHiInt32 {
        return true
    }
    return h >= ValueMinSpecial && h <= ValueMaxValidSpecial
}

/// Validates and decodes C `oct_value` into the current engine `word.Value`.
export HandleArea.Unwrap(&self, w: &octavian.Inside, h: u64): ?octavian.Value {
    if (h & ValueTagMask) != HandleTagPrefix {
        if IsValidNonRefBits(h) {
            return some(octavian.Value(h))
        }
        return none
    }
    gen16 := Trunc[u16]((h >> 32) & 0xFFFF)
    slot_idx := h & 0xFFFF_FFFF
    if gen16 == 0 || gen16 == 0xFFFF {
        return none
    }
    if self.checks_enabled {
        if slot_idx < self.check_base_cid {
            return none
        }
        rel_idx := slot_idx - self.check_base_cid
        if rel_idx >= Cast[u64](self.check_slots.Len()) {
            return none
        }
        cs := self.check_slots[Cast[int](rel_idx)]
        if !cs.active || cs.gen16 != gen16 || cs.agent_sig != self.agent_sig {
            return none
        }
        return some(self.slots.Load(w, cs.vm_slot))
    }
    if slot_idx >= CapiHandleCap {
        return none
    }
    if self.slot_gen16[Cast[int](slot_idx)] != gen16 {
        return none
    }
    return some(self.slots.Load(w, slot_idx))
}

/// Allocates a persistent strong `oct_global` slot rooted across scopes.
export HandleArea.NewGlobal(mut self, w: mut octavian.Inside, h: u64): (status: i32, out_g: u64) {
    val := self.Unwrap(&*w, h) else {
        return (status: StWrongAgent, out_g: 0)
    }
    var free_idx := -1
    for i in 0..CapiGlobalCap {
        if !self.globals[i].active {
            free_idx = i
            break
        }
    }
    if free_idx < 0 {
        return (status: StOutOfMemory, out_g: 0)
    }
    self.slots.Store(mut *w, CapiGlobalBase +% Cast[u64](free_idx), val)
    self.globals[free_idx].active = true
    self.globals[free_idx].weak = false
    self.globals[free_idx].weak_pin = 0
    self.globals[free_idx].on_collect_fn = 0
    self.globals[free_idx].on_collect_ctx = 0
    self.globals[free_idx].collected = false
    g_val := self.globals[free_idx].gen32
    g := (u64(g_val) << 32) | Cast[u64](free_idx + 1)
    return (status: StOk, out_g: g)
}

/// Allocates a weak `oct_global` slot tracked via Halo WeakRef with optional C `on_collect(ctx, global)` callback.
export HandleArea.NewWeakGlobal(mut self, w: mut octavian.Inside, h: u64, on_collect_fn: u64, on_collect_ctx: u64): (status: i32, out_g: u64) {
    val := self.Unwrap(&*w, h) else {
        return (status: StWrongAgent, out_g: 0)
    }
    kind := w.ValueKind(val)
    if kind != 7 && kind != 8 {
        return (status: StInvalidArgument, out_g: 0)
    }
    var free_idx := -1
    for i in 0..CapiGlobalCap {
        if !self.globals[i].active {
            free_idx = i
            break
        }
    }
    if free_idx < 0 {
        return (status: StOutOfMemory, out_g: 0)
    }
    wpin := w.PinWeakRefForCapi(val) else {
        return (status: StOutOfMemory, out_g: 0)
    }
    self.slots.Store(mut *w, CapiGlobalBase +% Cast[u64](free_idx), octavian.CapiValueUndefined)
    self.globals[free_idx].active = true
    self.globals[free_idx].weak = true
    self.globals[free_idx].weak_pin = wpin
    self.globals[free_idx].on_collect_fn = on_collect_fn
    self.globals[free_idx].on_collect_ctx = on_collect_ctx
    self.globals[free_idx].collected = false
    g_val := self.globals[free_idx].gen32
    g := (u64(g_val) << 32) | Cast[u64](free_idx + 1)
    return (status: StOk, out_g: g)
}

/// Materializes `g` into a local handle in the current scope, or returns `OCT_CLOSED` if freed or collected.
export HandleArea.GetGlobal(mut self, w: mut octavian.Inside, g: u64): (status: i32, out_h: u64) {
    slot1 := g & 0xFFFF_FFFF
    g_val := Trunc[u32](g >> 32)
    if slot1 == 0 || slot1 > Cast[u64](CapiGlobalCap) {
        return (status: StClosed, out_h: 0)
    }
    idx := Cast[int](slot1 - 1)
    if !self.globals[idx].active || self.globals[idx].gen32 != g_val {
        return (status: StClosed, out_h: 0)
    }
    if self.globals[idx].weak {
        if self.globals[idx].collected {
            return (status: StClosed, out_h: 0)
        }
        target := w.ReadWeakRefPin(self.globals[idx].weak_pin)
        if !octavian.IsWordRef(target) {
            self.globals[idx].collected = true
            cb := self.globals[idx].on_collect_fn
            cb_ctx := self.globals[idx].on_collect_ctx
            if cb != 0 {
                CallWeakFn(cb, VoidFromAddr(cb_ctx), g)
            }
            return (status: StClosed, out_h: 0)
        }
        return self.Wrap(mut *w, target)
    }
    val := self.slots.Load(&*w, CapiGlobalBase +% Cast[u64](idx))
    return self.Wrap(mut *w, val)
}

/// Releases global slot `g`, clearing its GC root or WeakRef pin and bumping its generation.
export HandleArea.FreeGlobal(mut self, w: mut octavian.Inside, g: u64): i32 {
    slot1 := g & 0xFFFF_FFFF
    g_val := Trunc[u32](g >> 32)
    if slot1 == 0 || slot1 > Cast[u64](CapiGlobalCap) {
        return StClosed
    }
    idx := Cast[int](slot1 - 1)
    if !self.globals[idx].active || self.globals[idx].gen32 != g_val {
        return StClosed
    }
    if self.globals[idx].weak && self.globals[idx].weak_pin != 0 {
        _ = w.UnpinCapiRoot(self.globals[idx].weak_pin)
    }
    self.globals[idx].active = false
    self.globals[idx].weak = false
    self.globals[idx].weak_pin = 0
    self.globals[idx].on_collect_fn = 0
    self.globals[idx].on_collect_ctx = 0
    self.globals[idx].collected = false
    next_gen := self.globals[idx].gen32 +% 1
    self.globals[idx].gen32 = if next_gen == 0 { 1 } else { next_gen }
    self.slots.Store(mut *w, CapiGlobalBase +% Cast[u64](idx), octavian.CapiValueUndefined)
    return StOk
}

// =========================================================================
// Generation-checked Per-Agent C Resource Tables
// =========================================================================

struct ResolverEntry {
    active: bool
    gen32: u32
    promise_pin: u64
    resolve_pin: u64
    reject_pin: u64
}

struct ScriptEntry {
    active: bool
    gen32: u32
    root_fn: u32
}

struct ModuleEntry {
    active: bool
    gen32: u32
    name_off: int
    name_len: int
    src_off: int
    src_len: int
    linked: bool
    evaluated: bool
    ns_pin: u64
    promise_pin: u64
}

struct PayloadEntry {
    active: bool
    completed: bool
    gen32: u32
    result_status: i32
    result_mod_idx: int
}

struct TextSpanEntry {
    off: int
    len: int
}

struct RealmEntry {
    active: bool
    gen32: u32
    realm_id: u32
    host_data: u64
    origin_key: u32
    access_check_fn: u64
    access_check_ctx: u64
}

struct ScriptCtxEntry {
    realm_id: u32
    script_word: u64
}

struct CHostFnEntry {
    dyn_id: u32
    fn_addr: u64
    ctx_addr: u64
    flags: u32
}

struct CClassMeta {
    name_off: int
    name_len: int
    class_id: u32
    parent_id: u32
    slot_count: u32
    external_bytes: u32
    is_htmldda: bool
    trace_fn: u64
    finalize_fn: u64
    finalize_ctx: u64
}

struct CInstanceEntry {
    active: bool
    finalized: bool
    gen32: u32
    class_id: u32
    weak_pin: u64
    ext_addr: u64
    ext_len: u32
}

struct CExtBufEntry {
    active: bool
    finalized: bool
    c_bytes_addr: u64
    c_len: uint
    c_free_fn: u64
    c_ctx: u64
}

struct CHooksState {
    el_wake_fn: u64
    el_wake_ctx: u64
    el_enqueue_fn: u64
    el_enqueue_ctx: u64
    el_drain_fn: u64
    el_drain_ctx: u64
    el_snap_fn: u64
    el_snap_ctx: u64
    el_enter_fn: u64
    el_enter_ctx: u64
    el_leave_fn: u64
    el_leave_ctx: u64
    pr_fn: u64
    pr_ctx: u64
    mod_resolve_fn: u64
    mod_resolve_ctx: u64
    mod_load_fn: u64
    mod_load_ctx: u64
    csp_fn: u64
    csp_ctx: u64
    access_check_fn: u64
    access_check_ctx: u64
    async_ctx_cur: u64
    async_ctx_next: u64
}

/// Per-agent tables owning all generation-checked C handles, hooks, native classes, and CDP/debugger sessions.
export mut view struct AgentTables {
    a: &Arena
    text_pool: List[u8]
    resolvers: List[ResolverEntry]
    scripts: List[ScriptEntry]
    modules: List[ModuleEntry]
    payloads: List[PayloadEntry]
    realms: List[RealmEntry]
    entry_realm_stack: List[u32]
    script_ctx_stack: List[ScriptCtxEntry]
    skip_incumbent: i32
    host_fns: List[CHostFnEntry]
    classes: List[CClassMeta]
    instances: List[CInstanceEntry]
    ext_bufs: List[CExtBufEntry]
    module_keys: List[TextSpanEntry]
    hooks: CHooksState
    cdp: inspector.CdpSession
    cdp_connected: bool
    cdp_gen: u64
    cdp_send_fn: u64
    cdp_send_ctx: u64
    dbg_attached: bool
    dbg_step_mode: u32
    c_frame_depth: u32
    next_gen: u32
    trace_visited_count: u64
    in_native_trace: bool
}

/// Initializes empty per-agent resource tables with primary realm 1 registered at index 0.
export AgentTables.New(a: &Arena): AgentTables from a {
    var realms := List[RealmEntry].New(a)
    realms.Push(RealmEntry(
        active: true,
        gen32: 1,
        realm_id: 1,
        host_data: 0,
        origin_key: 0,
        access_check_fn: 0,
        access_check_ctx: 0,
    )) else {}
    return AgentTables(
        a: a,
        text_pool: List[u8].New(a),
        resolvers: List[ResolverEntry].New(a),
        scripts: List[ScriptEntry].New(a),
        modules: List[ModuleEntry].New(a),
        payloads: List[PayloadEntry].New(a),
        realms: realms,
        entry_realm_stack: List[u32].New(a),
        script_ctx_stack: List[ScriptCtxEntry].New(a),
        skip_incumbent: 0,
        host_fns: List[CHostFnEntry].New(a),
        classes: List[CClassMeta].New(a),
        instances: List[CInstanceEntry].New(a),
        ext_bufs: List[CExtBufEntry].New(a),
        module_keys: List[TextSpanEntry].New(a),
        hooks: CHooksState(
            el_wake_fn: 0, el_wake_ctx: 0,
            el_enqueue_fn: 0, el_enqueue_ctx: 0,
            el_drain_fn: 0, el_drain_ctx: 0,
            el_snap_fn: 0, el_snap_ctx: 0,
            el_enter_fn: 0, el_enter_ctx: 0,
            el_leave_fn: 0, el_leave_ctx: 0,
            pr_fn: 0, pr_ctx: 0,
            mod_resolve_fn: 0, mod_resolve_ctx: 0,
            mod_load_fn: 0, mod_load_ctx: 0,
            csp_fn: 0, csp_ctx: 0,
            access_check_fn: 0, access_check_ctx: 0,
            async_ctx_cur: 0, async_ctx_next: 1,
        ),
        cdp: inspector.CdpSession.New(a, 1),
        cdp_connected: false,
        cdp_gen: 1,
        cdp_send_fn: 0,
        cdp_send_ctx: 0,
        dbg_attached: false,
        dbg_step_mode: 0,
        c_frame_depth: 0,
        next_gen: 2,
        trace_visited_count: 0,
        in_native_trace: false,
    )
}

// Copies UTF-8 text into loan-free `self.text_pool`, returning its `(off, len)` span.
AgentTables.InternText(mut self, s: str): ?TextSpanEntry {
    off := self.text_pool.Len()
    sb := s.AsBytes()
    for b in sb {
        self.text_pool.Push(b) else { return none }
    }
    return some(TextSpanEntry(off: off, len: sb.Len()))
}

/// Borrows UTF-8 text from `self.text_pool` for `(off, len)`.
export AgentTables.TextSpan(&self, off: int, len: int): str from self {
    all := self.text_pool.Items()
    if off < 0 || len < 0 || off + len > all.Len() {
        return ""
    }
    return str.From(all[off..(off + len)]) else { "" }
}

/// Allocates a fresh non-zero 32-bit generation tag for per-agent resource handles.
export AgentTables.NextGen(mut self): u32 {
    g := self.next_gen
    self.next_gen = if g == 0xFFFF_FFFF { 1 } else { g +% 1 }
    return g
}

/// Releases all remaining pinned roots and invokes native-class finalizers cleanly on agent exit.
export AgentTables.Cleanup(mut self, w: mut octavian.Inside) {
    self.cdp.ReleaseAllRemoteObjects(w.EnvMut())
    for i in 0..self.resolvers.Len() {
        r := self.resolvers[i]
        if r.active {
            _ = w.UnpinCapiRoot(r.promise_pin)
            _ = w.UnpinCapiRoot(r.resolve_pin)
            _ = w.UnpinCapiRoot(r.reject_pin)
            self.resolvers[i].active = false
        }
    }
    for i in 0..self.modules.Len() {
        m := self.modules[i]
        if m.active {
            if m.ns_pin != 0 { _ = w.UnpinCapiRoot(m.ns_pin) }
            if m.promise_pin != 0 { _ = w.UnpinCapiRoot(m.promise_pin) }
            self.modules[i].active = false
        }
    }
    for i in 0..self.instances.Len() {
        inst := self.instances[i]
        if inst.active && !inst.finalized {
            self.instances[i].finalized = true
            self.instances[i].active = false
            if inst.weak_pin != 0 {
                _ = w.UnpinCapiRoot(inst.weak_pin)
            }
            for c in self.classes.Items() {
                if c.class_id == inst.class_id && c.finalize_fn != 0 {
                    CallClassFinalizeFn(c.finalize_fn, VoidFromAddr(c.finalize_ctx), VoidFromAddr(inst.ext_addr))
                    break
                }
            }
        }
    }
    for i in 0..self.ext_bufs.Len() {
        eb := self.ext_bufs[i]
        if eb.active && !eb.finalized {
            self.ext_bufs[i].finalized = true
            self.ext_bufs[i].active = false
            if eb.c_free_fn != 0 {
                CallFreeFn(eb.c_free_fn, VoidFromAddr(eb.c_ctx), VoidFromAddr(eb.c_bytes_addr), eb.c_len)
            }
        }
    }
    self.cdp_connected = false
    self.dbg_attached = false
}
