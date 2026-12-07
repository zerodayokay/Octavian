// Tier 2 `Helios-Wasm O2` loop-depth-weighted linear-scan register allocator with
// weight-based backtracking eviction, preference/coalescing hints, call-crossing spilling,
// fixed-register clobber avoidance, and 16-byte aligned `V128` spill-slot recycling.
// 100% pure safe Mk (zero unsafe).

import masm_x64
import oct_front.wasm
import oct_platform.cpu
import wasm_ir

// --- O2 Fixed Frame Header & Allocatable Register Sets ---

/// First extra 16-byte aligned O2 scratch slot (`[rbp - 80]`), below Liftoff's `OffFrameTempC` (`-64`).
export const OffO2ScratchD: i32 = -80

/// Second extra 16-byte aligned O2 scratch slot (`[rbp - 96]`).
export const OffO2ScratchE: i32 = -96

/// Starting `rbp`-relative offset for full O2 spill slots (`-96` downward; `-96` is 16-byte aligned!).
export const OffO2SpillsStart: i32 = -96

/// Starting `rbp`-relative offset for compact O2 spill slots when `TempA..E` scratches are unused (`-16` downward; 16-byte aligned!).
export const OffO2CompactSpillsStart: i32 = -16

// Slot indices of callee-saved GPRs inside `O2AllocGprs`.
const O2CalleeSavedGprSlot: int = 8
const O2RbxGprSlot: int = 9
const O2R14GprSlot: int = 10
const O2R15GprSlot: int = 11

/// The 14 allocatable XMM registers in Helios-Wasm O2 (`xmm0..xmm13`; `xmm14`/`xmm15` are reserved scratches).
export const O2AllocXmms: [14]masm_x64.Xmm = [
    masm_x64.Xmm.X0,
    masm_x64.Xmm.X1,
    masm_x64.Xmm.X2,
    masm_x64.Xmm.X3,
    masm_x64.Xmm.X4,
    masm_x64.Xmm.X5,
    masm_x64.Xmm.X6,
    masm_x64.Xmm.X7,
    masm_x64.Xmm.X8,
    masm_x64.Xmm.X9,
    masm_x64.Xmm.X10,
    masm_x64.Xmm.X11,
    masm_x64.Xmm.X12,
    masm_x64.Xmm.X13,
]

// --- Public Register Allocation Output Types ---

/// Physical storage class assigned to an SSA `ValId` by `AllocateRegsO2`.
export enum O2LocKind: u8 {
    /// Unused / dead SSA value (requires no storage; writes are discarded).
    None
    /// Allocated to one of the 12 allocatable GPRs (`O2AllocGprs`; slots `8..11` are callee-saved).
    Gpr
    /// Allocated to one of the 14 allocatable XMMs (`O2AllocXmms`).
    Xmm
    /// Allocated to an 8-byte aligned negative `rbp`-relative spill slot (`I32`/`I64`/`F32`/`F64`/`Ref`).
    Spill8
    /// Allocated to a 16-byte aligned negative `rbp`-relative spill slot (`V128`, accessed via `Movdqa`/`Vmovdqa`).
    Spill16
    /// Zero-register optimization for `LoadMemBase(0)` when it does not cross a call/grow (reads pinned `rbx`).
    PinnedMem0Base
    /// Pure `ConstI32` or sign-extended 32-bit `ConstI64` folded directly into every use's x86-64 immediate.
    ImmFolded
}

/// Physical home assigned to one SSA `ValId`.
export struct O2ValLoc {
    /// Assigned storage kind.
    export kind: O2LocKind
    /// Physical GPR when `kind == O2LocKind.Gpr` (otherwise `Rax`).
    export gpr: masm_x64.Gpr
    /// Physical XMM when `kind == O2LocKind.Xmm` (otherwise `X0`).
    export xmm: masm_x64.Xmm
    /// Negative `rbp`-relative byte offset when `kind == Spill8` or `Spill16` (0 otherwise).
    export rbp_off: i32
}

/// Complete register allocation and frame-spill plan produced by `AllocateRegsO2`.
export struct O2RegAlloc {
    /// Physical location per SSA `ValId` (indexed by `Cast[int](val)`).
    export locs: []O2ValLoc
    /// Lowest negative `rbp`-relative offset reached by spill slots and saved `r13`.
    export min_spill_off: i32
    /// Total 8-byte spill slots allocated (after recycling).
    export spill8_slots: u32
    /// Total 16-byte aligned `V128` spill slots allocated (after recycling).
    export spill16_slots: u32
    /// True iff the function contains any call, helper call, or non-true-tail `return_call*`.
    export has_calls: bool
    /// True iff the function calls any C-ABI runtime helper (`WasmHelperTable`).
    export has_helper_calls: bool
    /// True iff at least one live value is allocated to callee-saved `r13` (`RegCalleeSaved`).
    export uses_r13: bool
    /// Negative `rbp`-relative 8-byte save slot for `r13` when `uses_r13` is true (0 otherwise).
    export r13_save_off: i32
    /// True iff at least one live value is allocated to callee-saved `rbx` (memory-free safe-call modules only).
    export uses_rbx: bool
    /// Negative `rbp`-relative 8-byte save slot for `rbx` when `uses_rbx` is true (0 otherwise).
    export rbx_save_off: i32
    /// True iff at least one live value is allocated to callee-saved `r14` (pure leaf functions only).
    export uses_r14: bool
    /// Negative `rbp`-relative 8-byte save slot for `r14` when `uses_r14` is true (0 otherwise).
    export r14_save_off: i32
    /// True iff at least one live value is allocated to callee-saved `r15` (pure leaf functions only).
    export uses_r15: bool
    /// Negative `rbp`-relative 8-byte save slot for `r15` when `uses_r15` is true (0 otherwise).
    export r15_save_off: i32
    /// True iff the function uses the full `-96`-byte scratch header (`TempA..E`); false for compact `-16` frames.
    export uses_full_scratch: bool
    /// True iff SSA value `v` (`I32`) is guaranteed zero-extended to 64 bits (`bits 63:32 == 0`) in its GPR home.
    export val_is_zext32: []bool
    /// Maximum 16-byte outgoing stack overflow slots needed by any call in the function.
    export max_call_overflow_slots: u32
    /// Dense linear program point of each block's entry (indexed by `BlockId`).
    export block_start_pt: []u32
    /// Dense linear program point of each block's exit (indexed by `BlockId`).
    export block_end_pt: []u32
}

// --- Internal Allocation State & Spill Pool ---

struct ActiveReg {
    iv_idx: int
    reg_slot: int
}

struct SpillSlotRec {
    rbp_off: i32
    free_after: u32
}

struct SpillPool {
    slots8: List[SpillSlotRec]
    slots16: List[SpillSlotRec]
    cur_off: i32
}

// Allocates a recycled (with `free_after < start`) or fresh 8-byte spill slot.
SpillPool.Alloc8(mut self, start: u32, end: u32): WasmCompileError!i32 {
    for i in 0..self.slots8.Len() {
        if self.slots8[i].free_after < start {
            self.slots8[i].free_after = end
            return self.slots8[i].rbp_off
        }
    }
    self.cur_off -= 8
    off := self.cur_off
    self.slots8.Push(SpillSlotRec(rbp_off: off, free_after: end)) else { fail OomErr() }
    return off
}

// Allocates a recycled (with `free_after < start`) or fresh **16-byte aligned** `V128` spill slot.
// Any skipped 8-byte alignment padding is donated to `slots8` so zero stack space is wasted!
SpillPool.Alloc16(mut self, start: u32, end: u32): WasmCompileError!i32 {
    for i in 0..self.slots16.Len() {
        if self.slots16[i].free_after < start {
            self.slots16[i].free_after = end
            return self.slots16[i].rbp_off
        }
    }
    if (-self.cur_off) % 16 != 0 {
        self.cur_off -= 8
        // Donate the 8-byte alignment pad slot to `slots8` as immediately reusable (`free_after = 0`).
        self.slots8.Push(SpillSlotRec(rbp_off: self.cur_off, free_after: 0)) else { fail OomErr() }
    }
    self.cur_off -= 16
    off := self.cur_off
    self.slots16.Push(SpillSlotRec(rbp_off: off, free_after: end)) else { fail OomErr() }
    return off
}

// Allocates a spill slot of the appropriate alignment/size class for `iv` and updates `locs[iv.val]`.
SpillPool.Assign(mut self, locs: mut []O2ValLoc, iv: &O2Interval): WasmCompileError!void {
    vi := Cast[int](iv.val)
    if iv.ty == wasm_ir.IrType.V128 {
        off := try self.Alloc16(iv.start, iv.end)
        locs[vi] = O2ValLoc(kind: O2LocKind.Spill16, gpr: masm_x64.Gpr.Rax, xmm: masm_x64.Xmm.X0, rbp_off: off)
    } else {
        off := try self.Alloc8(iv.start, iv.end)
        locs[vi] = O2ValLoc(kind: O2LocKind.Spill8, gpr: masm_x64.Gpr.Rax, xmm: masm_x64.Xmm.X0, rbp_off: off)
    }
}

// In-place O(N log N) heapsort for `O2Interval` sorted by `(start ASC, val ASC)`.
SortIntervals(ivs: mut []O2Interval) {
    n := ivs.Len()
    if n <= 1 {
        return
    }
    var start := (n / 2) - 1
    for start >= 0 {
        SiftDownInterval(ivs, start, n)
        start -= 1
    }
    var end := n - 1
    for end > 0 {
        tmp := ivs[0]
        ivs[0] = ivs[end]
        ivs[end] = tmp
        SiftDownInterval(ivs, 0, end)
        end -= 1
    }
}

IntervalLess(a: &O2Interval, b: &O2Interval): bool {
    if a.start != b.start {
        return a.start < b.start
    }
    return a.val < b.val
}

SiftDownInterval(ivs: mut []O2Interval, root_in: int, limit: int) {
    var root := root_in
    for {
        left := root * 2 + 1
        if left >= limit {
            break
        }
        var largest := root
        if IntervalLess(&ivs[largest], &ivs[left]) {
            largest = left
        }
        right := left + 1
        if right < limit && IntervalLess(&ivs[largest], &ivs[right]) {
            largest = right
        }
        if largest == root {
            break
        }
        tmp := ivs[root]
        ivs[root] = ivs[largest]
        ivs[largest] = tmp
        root = largest
    }
}

/// Computes exact SSA-with-block-parameters backward liveness, live intervals, fixed-register
/// clobber constraints, loop-depth-weighted spill costs, and physical register/spill homes
/// (with 16-byte aligned `V128` spill slots) for `f`.
export AllocateRegsO2(
    a: &Arena,
    m: &wasm.WasmModule,
    f: &wasm_ir.Func,
    features: cpu.FeatureSet,
): WasmCompileError!O2RegAlloc from a {
    nb := f.blocks.Len()
    nv := f.values.Len()
    n_rpo := f.rpo_order.Len()
    if nb == 0 || n_rpo == 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "empty or unanalyzed wasm_ir Func")
    }
    if Cast[int](f.type_idx) >= m.types.Len() {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "function type index out of bounds")
    }
    fn_ft := &m.types[Cast[int](f.type_idx)]
    fn_abi := ComputeFuncAbi(a, fn_ft.params.Items(), fn_ft.results.Items()) else { fail OomErr() }

    var live := try BuildO2Liveness(a, m, f, &fn_abi, features)
    SortIntervals(live.intervals.ItemsMut())

    // Linear-scan allocation with callee-saved `r13` for call-crossing GPRs, loop-weight eviction,
    // `ImmFolded` dead-constant suppression, compact frame spill starts, and 8B/16B spill recycling.
    var locs := a.Slice[O2ValLoc](nv) else { fail OomErr() }
    for vi in 0..nv {
        k := if live.imm_folded[vi] != 0 { O2LocKind.ImmFolded } else { O2LocKind.None }
        locs[vi] = O2ValLoc(kind: k, gpr: masm_x64.Gpr.Rax, xmm: masm_x64.Xmm.X0, rbp_off: 0)
    }

    var active_gprs := List[ActiveReg].New(a)
    var active_xmms := List[ActiveReg].New(a)
    var gpr_used: [12]bool = [false; 12]
    var gpr_last_end: [12]u32 = [0; 12]
    var xmm_used: [14]bool = [false; 14]
    var global_forb: u16 = 0
    if !live.allow_rbx {
        global_forb = global_forb | (u16(1) << Trunc[u16](O2RbxGprSlot))
    }
    if !live.is_pure_leaf {
        global_forb = global_forb | (u16(1) << Trunc[u16](O2R14GprSlot)) | (u16(1) << Trunc[u16](O2R15GprSlot))
    }
    call_saved_end := if live.allow_rbx { O2RbxGprSlot + 1 } else { O2CalleeSavedGprSlot + 1 }
    var spills := SpillPool(
        slots8: List[SpillSlotRec].New(a),
        slots16: List[SpillSlotRec].New(a),
        cur_off: if live.uses_full_scratch { OffO2SpillsStart } else { OffO2CompactSpillsStart },
    )

    ivs := live.intervals.Items()
    for idx in 0..ivs.Len() {
        iv := &ivs[idx]
        vi := Cast[int](iv.val)

        // Expire finished GPR and XMM intervals (`active.end < iv.start`).
        var g := 0
        for g < active_gprs.Len() {
            ai := active_gprs[g]
            if ivs[ai.iv_idx].end < iv.start {
                if ivs[ai.iv_idx].end > gpr_last_end[ai.reg_slot] {
                    gpr_last_end[ai.reg_slot] = ivs[ai.iv_idx].end
                }
                gpr_used[ai.reg_slot] = false
                last := active_gprs.Len() - 1
                active_gprs[g] = active_gprs[last]
                _ = active_gprs.Pop()
            } else {
                g += 1
            }
        }
        var x := 0
        for x < active_xmms.Len() {
            ai := active_xmms[x]
            if ivs[ai.iv_idx].end < iv.start {
                xmm_used[ai.reg_slot] = false
                last := active_xmms.Len() - 1
                active_xmms[x] = active_xmms[last]
                _ = active_xmms.Pop()
            } else {
                x += 1
            }
        }

        // Fast path 1: zero-register pinned `mem0_base` (`rbx`).
        if iv.is_pinned_mem0 {
            locs[vi] = O2ValLoc(kind: O2LocKind.PinnedMem0Base, gpr: RegMem0Base, xmm: masm_x64.Xmm.X0, rbp_off: 0)
            continue
        }

        // Fast path 2: call-crossing live values. XMMs always spill; GPRs compete for callee-saved `r13` (+ `rbx` when safe)!
        if iv.crosses_call {
            if O2IsXmmType(iv.ty) {
                try spills.Assign(locs, iv)
                continue
            }
            var cs_free := -1
            if iv.copy_hint != wasm_ir.NoVal {
                hl := locs[Cast[int](iv.copy_hint)]
                if hl.kind == O2LocKind.Gpr {
                    hs := GprToAllocSlot(hl.gpr)
                    if hs >= O2CalleeSavedGprSlot && hs < call_saved_end && !gpr_used[hs] {
                        cs_free = hs
                    }
                }
            }
            if cs_free < 0 {
                for cs in O2CalleeSavedGprSlot..call_saved_end {
                    if !gpr_used[cs] {
                        cs_free = cs
                        break
                    }
                }
            }
            if cs_free >= 0 {
                gpr_used[cs_free] = true
                locs[vi] = O2ValLoc(kind: O2LocKind.Gpr, gpr: O2AllocGprs[cs_free], xmm: masm_x64.Xmm.X0, rbp_off: 0)
                active_gprs.Push(ActiveReg(iv_idx: idx, reg_slot: cs_free)) else { fail OomErr() }
                continue
            }
            // All call-crossing callee-saved slots are occupied: first try migrating any non-call-crossing holder
            // to a free caller-saved GPR (`0..7`), otherwise evict the lowest-weight holder!
            var migrated := false
            for k in 0..active_gprs.Len() {
                cs := active_gprs[k].reg_slot
                if cs < O2CalleeSavedGprSlot || cs >= call_saved_end {
                    continue
                }
                vic := &ivs[active_gprs[k].iv_idx]
                if !vic.crosses_call {
                    var mig := -1
                    for s in 0..O2CalleeSavedGprSlot {
                        if !gpr_used[s] && gpr_last_end[s] < vic.start && (vic.forbidden_gpr_mask & (u16(1) << Trunc[u16](s))) == 0 {
                            mig = s
                            break
                        }
                    }
                    if mig >= 0 {
                        gpr_used[mig] = true
                        locs[Cast[int](vic.val)] = O2ValLoc(kind: O2LocKind.Gpr, gpr: O2AllocGprs[mig], xmm: masm_x64.Xmm.X0, rbp_off: 0)
                        active_gprs[k].reg_slot = mig
                        locs[vi] = O2ValLoc(kind: O2LocKind.Gpr, gpr: O2AllocGprs[cs], xmm: masm_x64.Xmm.X0, rbp_off: 0)
                        active_gprs.Push(ActiveReg(iv_idx: idx, reg_slot: cs)) else { fail OomErr() }
                        migrated = true
                        break
                    }
                }
            }
            if migrated {
                continue
            }
            var best_cs_k := -1
            for k in 0..active_gprs.Len() {
                cs := active_gprs[k].reg_slot
                if cs < O2CalleeSavedGprSlot || cs >= call_saved_end {
                    continue
                }
                cand := &ivs[active_gprs[k].iv_idx]
                if best_cs_k < 0 {
                    best_cs_k = k
                } else {
                    cur_b := &ivs[active_gprs[best_cs_k].iv_idx]
                    if cand.weight < cur_b.weight || (cand.weight == cur_b.weight && cand.end > cur_b.end) {
                        best_cs_k = k
                    }
                }
            }
            if best_cs_k >= 0 {
                cs := active_gprs[best_cs_k].reg_slot
                vic := &ivs[active_gprs[best_cs_k].iv_idx]
                evict_ok := if !vic.crosses_call {
                    vic.weight <= iv.weight
                } else {
                    vic.weight < iv.weight || (vic.weight == iv.weight && vic.end > iv.end)
                }
                if evict_ok {
                    try spills.Assign(locs, vic)
                    locs[vi] = O2ValLoc(kind: O2LocKind.Gpr, gpr: O2AllocGprs[cs], xmm: masm_x64.Xmm.X0, rbp_off: 0)
                    active_gprs[best_cs_k] = ActiveReg(iv_idx: idx, reg_slot: cs)
                    continue
                }
            }
            try spills.Assign(locs, iv)
            continue
        }

        if O2IsXmmType(iv.ty) {
            var chosen := -1
            if iv.copy_hint != wasm_ir.NoVal {
                hl := locs[Cast[int](iv.copy_hint)]
                if hl.kind == O2LocKind.Xmm {
                    hs := XmmToAllocSlot(hl.xmm)
                    if hs >= 0 && !xmm_used[hs] {
                        chosen = hs
                    }
                }
            }
            if chosen < 0 && iv.has_xmm_hint {
                hs := XmmToAllocSlot(iv.xmm_hint)
                if hs >= 0 && !xmm_used[hs] {
                    chosen = hs
                }
            }
            if chosen < 0 {
                for s in 0..O2AllocXmms.Len() {
                    if !xmm_used[s] {
                        chosen = s
                        break
                    }
                }
            }
            if chosen >= 0 {
                xmm_used[chosen] = true
                locs[vi] = O2ValLoc(kind: O2LocKind.Xmm, gpr: masm_x64.Gpr.Rax, xmm: O2AllocXmms[chosen], rbp_off: 0)
                active_xmms.Push(ActiveReg(iv_idx: idx, reg_slot: chosen)) else { fail OomErr() }
            } else {
                // Evict lowest-weight (tie-break furthest-end) active XMM if strictly worse than `iv`.
                var best_a := -1
                for k in 0..active_xmms.Len() {
                    cand := &ivs[active_xmms[k].iv_idx]
                    if best_a < 0 {
                        best_a = k
                    } else {
                        cur_b := &ivs[active_xmms[best_a].iv_idx]
                        if cand.weight < cur_b.weight || (cand.weight == cur_b.weight && cand.end > cur_b.end) {
                            best_a = k
                        }
                    }
                }
                if best_a >= 0 {
                    v_rec := active_xmms[best_a]
                    vic := &ivs[v_rec.iv_idx]
                    if vic.weight < iv.weight || (vic.weight == iv.weight && vic.end > iv.end) {
                        try spills.Assign(locs, vic)
                        locs[vi] = O2ValLoc(kind: O2LocKind.Xmm, gpr: masm_x64.Gpr.Rax, xmm: O2AllocXmms[v_rec.reg_slot], rbp_off: 0)
                        active_xmms[best_a] = ActiveReg(iv_idx: idx, reg_slot: v_rec.reg_slot)
                        continue
                    }
                }
                try spills.Assign(locs, iv)
            }
        } else {
            forb := iv.forbidden_gpr_mask | global_forb
            var chosen := -1
            if iv.copy_hint != wasm_ir.NoVal {
                hl := locs[Cast[int](iv.copy_hint)]
                if hl.kind == O2LocKind.Gpr {
                    hs := GprToAllocSlot(hl.gpr)
                    if hs >= 0 && !gpr_used[hs] && (forb & (u16(1) << Trunc[u16](hs))) == 0 {
                        chosen = hs
                    }
                }
            }
            if chosen < 0 && iv.has_gpr_hint {
                hs := GprToAllocSlot(iv.gpr_hint)
                if hs >= 0 && !gpr_used[hs] && (forb & (u16(1) << Trunc[u16](hs))) == 0 {
                    chosen = hs
                }
            }
            if chosen < 0 {
                for s in 0..O2AllocGprs.Len() {
                    if !gpr_used[s] && (forb & (u16(1) << Trunc[u16](s))) == 0 {
                        chosen = s
                        break
                    }
                }
            }
            if chosen >= 0 {
                gpr_used[chosen] = true
                locs[vi] = O2ValLoc(kind: O2LocKind.Gpr, gpr: O2AllocGprs[chosen], xmm: masm_x64.Xmm.X0, rbp_off: 0)
                active_gprs.Push(ActiveReg(iv_idx: idx, reg_slot: chosen)) else { fail OomErr() }
            } else {
                var best_a := -1
                for k in 0..active_gprs.Len() {
                    slot := active_gprs[k].reg_slot
                    if (forb & (u16(1) << Trunc[u16](slot))) != 0 {
                        continue
                    }
                    cand := &ivs[active_gprs[k].iv_idx]
                    if best_a < 0 {
                        best_a = k
                    } else {
                        cur_b := &ivs[active_gprs[best_a].iv_idx]
                        if cand.weight < cur_b.weight || (cand.weight == cur_b.weight && cand.end > cur_b.end) {
                            best_a = k
                        }
                    }
                }
                if best_a >= 0 {
                    v_rec := active_gprs[best_a]
                    vic := &ivs[v_rec.iv_idx]
                    if vic.weight < iv.weight || (vic.weight == iv.weight && vic.end > iv.end) {
                        try spills.Assign(locs, vic)
                        locs[vi] = O2ValLoc(kind: O2LocKind.Gpr, gpr: O2AllocGprs[v_rec.reg_slot], xmm: masm_x64.Xmm.X0, rbp_off: 0)
                        active_gprs[best_a] = ActiveReg(iv_idx: idx, reg_slot: v_rec.reg_slot)
                        continue
                    }
                }
                try spills.Assign(locs, iv)
            }
        }
    }

    var uses_r13 := false
    var uses_rbx := false
    var uses_r14 := false
    var uses_r15 := false
    for vi in 0..nv {
        if locs[vi].kind == O2LocKind.Gpr {
            match locs[vi].gpr {
                masm_x64.Gpr.R13 { uses_r13 = true }
                masm_x64.Gpr.Rbx { uses_rbx = true }
                masm_x64.Gpr.R14 { uses_r14 = true }
                masm_x64.Gpr.R15 { uses_r15 = true }
                _ {}
            }
        }
    }
    var r13_save_off: i32 = 0
    if uses_r13 {
        spills.cur_off -= 8
        r13_save_off = spills.cur_off
    }
    var rbx_save_off: i32 = 0
    if uses_rbx {
        spills.cur_off -= 8
        rbx_save_off = spills.cur_off
    }
    var r14_save_off: i32 = 0
    if uses_r14 {
        spills.cur_off -= 8
        r14_save_off = spills.cur_off
    }
    var r15_save_off: i32 = 0
    if uses_r15 {
        spills.cur_off -= 8
        r15_save_off = spills.cur_off
    }

    val_is_zext32 := try ComputeValIsZext32(a, f)

    return O2RegAlloc(
        locs: locs[..],
        min_spill_off: spills.cur_off,
        spill8_slots: Trunc[u32](spills.slots8.Len()),
        spill16_slots: Trunc[u32](spills.slots16.Len()),
        has_calls: live.has_calls,
        has_helper_calls: live.has_helper_calls,
        uses_r13: uses_r13,
        r13_save_off: r13_save_off,
        uses_rbx: uses_rbx,
        rbx_save_off: rbx_save_off,
        uses_r14: uses_r14,
        r14_save_off: r14_save_off,
        uses_r15: uses_r15,
        r15_save_off: r15_save_off,
        uses_full_scratch: live.uses_full_scratch,
        val_is_zext32: val_is_zext32,
        max_call_overflow_slots: live.max_call_overflow_slots,
        block_start_pt: live.block_start_pt,
        block_end_pt: live.block_end_pt,
    )
}

// --- Conservative `ImmFolded` Dead-Constant Suppression Analysis ---

O2OpFoldsRhsImm(op: wasm_ir.IrOp): bool {
    return match op {
        .I32Add | .I32Sub | .I32And | .I32Or | .I32Xor | .I32Mul |
            .I32Shl | .I32ShrS | .I32ShrU | .I32Rotl | .I32Rotr |
            .I32Eq | .I32Ne | .I32LtS | .I32LtU | .I32GtS | .I32GtU | .I32LeS | .I32LeU | .I32GeS | .I32GeU |
            .I64Add | .I64Sub | .I64And | .I64Or | .I64Xor | .I64Mul |
            .I64Shl | .I64ShrS | .I64ShrU | .I64Rotl | .I64Rotr |
            .I64Eq | .I64Ne | .I64LtS | .I64LtU | .I64GtS | .I64GtU | .I64LeS | .I64LeU | .I64GeS | .I64GeU { true }
        _ { false }
    }
}

// Returns true iff integer store `id` stores a constant that `EmitStoreByKind` folds directly into `MovMI`.
O2StoreValIsConstImm(f: &wasm_ir.Func, id: wasm_ir.InstId): bool {
    inst := &f.insts[Cast[int](id)]
    args := f.InstArgs(id)
    if args.Len() != 3 {
        return false
    }
    v := args[2]
    if v == wasm_ir.NoVal || Cast[int](v) >= f.values.Len() {
        return false
    }
    di := f.values[Cast[int](v)].def_inst
    if di == wasm_ir.NoInst {
        return false
    }
    dinst := &f.insts[Cast[int](di)]
    if (dinst.flags & wasm_ir.InstFlagDead) != 0 {
        return false
    }
    if dinst.op == wasm_ir.IrOp.ConstI32 {
        return true
    }
    if dinst.op != wasm_ir.IrOp.ConstI64 {
        return false
    }
    is_w64 := inst.op == wasm_ir.IrOp.I64Store ||
        (inst.op == wasm_ir.IrOp.StoreIndexed && wasm_ir.UnpackIndexedKind(inst.imm2) == wasm_ir.IndexedI64)
    if !is_w64 {
        return true
    }
    sc := Trunc[i64](dinst.imm)
    return sc >= -0x8000_0000 && sc <= 0x7FFF_FFFF
}

O2OpFoldsStoreValImm(inst: &wasm_ir.Inst): bool {
    return match inst.op {
        .I32Store | .I32Store8 | .I32Store16 |
            .I64Store | .I64Store8 | .I64Store16 | .I64Store32 { true }
        .StoreIndexed {
            k := wasm_ir.UnpackIndexedKind(inst.imm2)
            k != wasm_ir.IndexedF32 && k != wasm_ir.IndexedF64
        }
        _ { false }
    }
}

ClearImmFold(flags: mut []u8, v: wasm_ir.ValId) {
    if v != wasm_ir.NoVal && Cast[int](v) < flags.Len() {
        flags[Cast[int](v)] = 0
    }
}

ClearImmFoldEdge(f: &wasm_ir.Func, flags: mut []u8, args_off: u32, args_len: u16) {
    args := f.ArgSlice(args_off, args_len)
    for k in 0..args.Len() {
        ClearImmFold(flags, args[k])
    }
}

// Returns true iff `inst` is a truncating 8/16/32-bit `i64` store that folds ANY 64-bit `ConstI64` via `MovMI`.
O2OpFoldsTruncI64StoreImm(inst: &wasm_ir.Inst): bool {
    return match inst.op {
        .I64Store8 | .I64Store16 | .I64Store32 { true }
        .StoreIndexed {
            k := wasm_ir.UnpackIndexedKind(inst.imm2)
            k >= wasm_ir.IndexedI64W8S && k <= wasm_ir.IndexedI64W32U
        }
        _ { false }
    }
}

// Marks `flags[v] != 0` ONLY when `v` is a live, used `ConstI32` / `ConstI64` AND EVERY single use
// across all reachable instructions and terminators is a verified immediate-folding slot!
// `flags[v] == 1`: `ConstI32` or sign-extended 32-bit `ConstI64` (folds in ALU/cmp/store).
// `flags[v] == 2`: wide 64-bit `ConstI64` (folds ONLY in truncating `i64.store8`/`16`/`32`).
ComputeImmFoldable(a: &Arena, f: &wasm_ir.Func, has_use: []u8): WasmCompileError![]u8 from a {
    nv := f.values.Len()
    var flags := a.Slice[u8](nv) else { fail OomErr() }
    for vi in 0..nv {
        if has_use[vi] == 0 {
            continue
        }
        di := f.values[vi].def_inst
        if di == wasm_ir.NoInst {
            continue
        }
        inst := &f.insts[Cast[int](di)]
        if (inst.flags & wasm_ir.InstFlagDead) != 0 {
            continue
        }
        if inst.op == wasm_ir.IrOp.ConstI32 {
            flags[vi] = 1
        } else if inst.op == wasm_ir.IrOp.ConstI64 {
            sc := Trunc[i64](inst.imm)
            if sc >= -0x8000_0000 && sc <= 0x7FFF_FFFF {
                flags[vi] = 1
            } else {
                flags[vi] = 2
            }
        }
    }
    for ri in 0..f.rpo_order.Len() {
        b := f.rpo_order[ri]
        bi := Cast[int](b)
        var id := f.blocks[bi].first_inst
        for id != wasm_ir.NoInst {
            inst := &f.insts[Cast[int](id)]
            if (inst.flags & wasm_ir.InstFlagDead) == 0 {
                args := f.InstArgs(id)
                rhs_ok := O2OpFoldsRhsImm(inst.op) && args.Len() == 2
                store_val_ok := O2OpFoldsStoreValImm(inst) && args.Len() == 3
                trunc_i64_ok := O2OpFoldsTruncI64StoreImm(inst) && args.Len() == 3
                for ak in 0..args.Len() {
                    av := args[ak]
                    if av == wasm_ir.NoVal || Cast[int](av) >= flags.Len() {
                        continue
                    }
                    fl := flags[Cast[int](av)]
                    if fl == 2 {
                        if !(ak == 2 && trunc_i64_ok) {
                            flags[Cast[int](av)] = 0
                        }
                    } else if fl == 1 {
                        if !(ak == 1 && rhs_ok) && !(ak == 2 && store_val_ok) {
                            flags[Cast[int](av)] = 0
                        }
                    }
                }
            }
            id = inst.next
        }
        match f.blocks[bi].term {
            .None | .Trap(trap_kind: _) {}
            .Jump(target: _, args_off, args_len) {
                ClearImmFoldEdge(f, flags, args_off, args_len)
            }
            .BrIf(cond, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
                ClearImmFold(flags, cond)
                ClearImmFoldEdge(f, flags, then_args_off, then_args_len)
                ClearImmFoldEdge(f, flags, else_args_off, else_args_len)
            }
            .BrCmpI32(cc: _, lhs, rhs: _, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
                ClearImmFold(flags, lhs)
                ClearImmFoldEdge(f, flags, then_args_off, then_args_len)
                ClearImmFoldEdge(f, flags, else_args_off, else_args_len)
            }
            .BrCmpI64(cc: _, lhs, rhs, then_blk: _, then_args_off, then_args_len, else_blk: _, else_args_off, else_args_len) {
                ClearImmFold(flags, lhs)
                if rhs != wasm_ir.NoVal && Cast[int](rhs) < flags.Len() && flags[Cast[int](rhs)] == 2 {
                    flags[Cast[int](rhs)] = 0
                }
                ClearImmFoldEdge(f, flags, then_args_off, then_args_len)
                ClearImmFoldEdge(f, flags, else_args_off, else_args_len)
            }
            .BrTable(index, jt_id) {
                ClearImmFold(flags, index)
                if Cast[int](jt_id) < f.jump_tables.Len() {
                    entries := f.JumpTableEntries(jt_id)
                    for k in 0..entries.Len() {
                        ClearImmFoldEdge(f, flags, entries[k].args_off, entries[k].args_len)
                    }
                    de := f.jump_tables[Cast[int](jt_id)].default_entry
                    ClearImmFoldEdge(f, flags, de.args_off, de.args_len)
                }
            }
            .Return(vals_off, vals_len) {
                ClearImmFoldEdge(f, flags, vals_off, vals_len)
            }
            .ReturnCall(func_idx: _, args_off, args_len) {
                ClearImmFoldEdge(f, flags, args_off, args_len)
            }
            .ReturnCallIndirect(type_idx: _, table_idx: _, callee, args_off, args_len) {
                ClearImmFold(flags, callee)
                ClearImmFoldEdge(f, flags, args_off, args_len)
            }
        }
    }
    return flags[..]
}

// --- Sound Conservative `val_is_zext32` Fixed-Point Analysis ---

TryInstConstI32(f: &wasm_ir.Func, v: wasm_ir.ValId): ?u32 {
    if v == wasm_ir.NoVal || Cast[int](v) >= f.values.Len() {
        return none
    }
    di := f.values[Cast[int](v)].def_inst
    if di == wasm_ir.NoInst {
        return none
    }
    inst := &f.insts[Cast[int](di)]
    if inst.op == wasm_ir.IrOp.ConstI32 && (inst.flags & wasm_ir.InstFlagDead) == 0 {
        return some(Trunc[u32](inst.imm))
    }
    return none
}

// Returns true iff `id` (producing `IrType.I32`) unconditionally writes a 32-bit x86 GPR instruction (zeroing bits 63:32).
InstAlwaysProducesZext32(f: &wasm_ir.Func, id: wasm_ir.InstId): bool {
    inst := &f.insts[Cast[int](id)]
    return match inst.op {
        .ConstI32 |
            .I32Add | .I32Sub | .I32Mul | .I32DivS | .I32DivU | .I32RemS | .I32RemU | .I32MulHiU | .I32MulHiS |
            .I32And | .I32Or | .I32Xor | .I32Andn |
            .I32Clz | .I32Ctz | .I32Popcnt | .I32Eqz | .I64Eqz | .RefIsNull |
            .I32Eq | .I32Ne | .I32LtS | .I32LtU | .I32GtS | .I32GtU | .I32LeS | .I32LeU | .I32GeS | .I32GeU |
            .I64Eq | .I64Ne | .I64LtS | .I64LtU | .I64GtS | .I64GtU | .I64LeS | .I64LeU | .I64GeS | .I64GeU |
            .I32Extend8S | .I32Extend16S | .I32WrapI64 | .AddrAdd | .I32LeaScale |
            .I32Load | .I32Load8S | .I32Load8U | .I32Load16S | .I32Load16U | .LoadIndexed | .GlobalGet { true }
        .I32Shl | .I32ShrS | .I32ShrU | .I32Rotl | .I32Rotr {
            args := f.InstArgs(id)
            if args.Len() == 2 {
                if c := TryInstConstI32(f, args[1]) {
                    (c & 31) != 0
                } else {
                    true
                }
            } else {
                false
            }
        }
        _ { false }
    }
}

RefineZext32Edge(f: &wasm_ir.Func, zext: mut []bool, target: wasm_ir.BlockId, args_off: u32, args_len: u16): bool {
    var changed := false
    args := f.ArgSlice(args_off, args_len)
    tparams := f.BlockParams(target)
    n := if args.Len() < tparams.Len() { args.Len() } else { tparams.Len() }
    for k in 0..n {
        pv := tparams[k]
        av := args[k]
        pvi := Cast[int](pv)
        if zext[pvi] {
            if av == wasm_ir.NoVal || Cast[int](av) >= zext.Len() || !zext[Cast[int](av)] {
                zext[pvi] = false
                changed = true
            }
        }
    }
    return changed
}

// Conservative optimistic fixed-point pass: `zext[v] == true` guarantees `v` (`IrType.I32`) always has bits `63:32 == 0`
// whenever held in a GPR, allowing `EmitEffectiveAddr` to index directly (`[base + idx*scale + disp]`) with zero `mov r11d, idx`.
ComputeValIsZext32(a: &Arena, f: &wasm_ir.Func): WasmCompileError![]bool from a {
    nv := f.values.Len()
    var zext := a.Slice[bool](nv) else { fail OomErr() }
    for ri in 0..f.rpo_order.Len() {
        b := f.rpo_order[ri]
        bi := Cast[int](b)
        if b != wasm_ir.EntryBlock {
            bparams := f.BlockParams(b)
            for pk in 0..bparams.Len() {
                pv := bparams[pk]
                if f.ValType(pv) == wasm_ir.IrType.I32 {
                    zext[Cast[int](pv)] = true
                }
            }
        }
        var id := f.blocks[bi].first_inst
        for id != wasm_ir.NoInst {
            inst := &f.insts[Cast[int](id)]
            if (inst.flags & wasm_ir.InstFlagDead) == 0 && inst.result != wasm_ir.NoVal && f.ValType(inst.result) == wasm_ir.IrType.I32 {
                if InstAlwaysProducesZext32(f, id) || inst.op == wasm_ir.IrOp.Copy || inst.op == wasm_ir.IrOp.Select ||
                    inst.op == wasm_ir.IrOp.I32Shl || inst.op == wasm_ir.IrOp.I32ShrS || inst.op == wasm_ir.IrOp.I32ShrU ||
                    inst.op == wasm_ir.IrOp.I32Rotl || inst.op == wasm_ir.IrOp.I32Rotr {
                    zext[Cast[int](inst.result)] = true
                }
            }
            id = inst.next
        }
    }

    var changed := true
    for changed {
        changed = false
        for ri in 0..f.rpo_order.Len() {
            b := f.rpo_order[ri]
            bi := Cast[int](b)
            var id := f.blocks[bi].first_inst
            for id != wasm_ir.NoInst {
                inst := &f.insts[Cast[int](id)]
                if (inst.flags & wasm_ir.InstFlagDead) == 0 && inst.result != wasm_ir.NoVal && zext[Cast[int](inst.result)] {
                    rvi := Cast[int](inst.result)
                    args := f.InstArgs(id)
                    if inst.op == wasm_ir.IrOp.Copy {
                        if args.Len() < 1 || !zext[Cast[int](args[0])] {
                            zext[rvi] = false
                            changed = true
                        }
                    } else if inst.op == wasm_ir.IrOp.Select {
                        if args.Len() < 3 || !zext[Cast[int](args[1])] || !zext[Cast[int](args[2])] {
                            zext[rvi] = false
                            changed = true
                        }
                    } else if (inst.op == wasm_ir.IrOp.I32Shl || inst.op == wasm_ir.IrOp.I32ShrS ||
                        inst.op == wasm_ir.IrOp.I32ShrU || inst.op == wasm_ir.IrOp.I32Rotl ||
                        inst.op == wasm_ir.IrOp.I32Rotr) && !InstAlwaysProducesZext32(f, id) {
                        if args.Len() < 1 || !zext[Cast[int](args[0])] {
                            zext[rvi] = false
                            changed = true
                        }
                    }
                }
                id = inst.next
            }
            match f.blocks[bi].term {
                .Jump(target, args_off, args_len) {
                    if RefineZext32Edge(f, zext, target, args_off, args_len) { changed = true }
                }
                .BrIf(cond: _, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                    if RefineZext32Edge(f, zext, then_blk, then_args_off, then_args_len) { changed = true }
                    if RefineZext32Edge(f, zext, else_blk, else_args_off, else_args_len) { changed = true }
                }
                .BrCmpI32(cc: _, lhs: _, rhs: _, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                    if RefineZext32Edge(f, zext, then_blk, then_args_off, then_args_len) { changed = true }
                    if RefineZext32Edge(f, zext, else_blk, else_args_off, else_args_len) { changed = true }
                }
                .BrCmpI64(cc: _, lhs: _, rhs: _, then_blk, then_args_off, then_args_len, else_blk, else_args_off, else_args_len) {
                    if RefineZext32Edge(f, zext, then_blk, then_args_off, then_args_len) { changed = true }
                    if RefineZext32Edge(f, zext, else_blk, else_args_off, else_args_len) { changed = true }
                }
                .BrTable(index: _, jt_id) {
                    if Cast[int](jt_id) < f.jump_tables.Len() {
                        entries := f.JumpTableEntries(jt_id)
                        for k in 0..entries.Len() {
                            if RefineZext32Edge(f, zext, entries[k].target, entries[k].args_off, entries[k].args_len) { changed = true }
                        }
                        de := f.jump_tables[Cast[int](jt_id)].default_entry
                        if RefineZext32Edge(f, zext, de.target, de.args_off, de.args_len) { changed = true }
                    }
                }
                _ {}
            }
        }
    }
    return zext[..]
}
