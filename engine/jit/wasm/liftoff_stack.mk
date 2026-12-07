// Tier 1 `Glint-Wasm` Liftoff virtual operand stack (`VStack`), ref-counted GPR/XMM
// register allocator, pinning, spilling, local-alias flushing, and typed memory moves.

import masm_x64
import oct_front.wasm

// Returns the deterministic 16-byte aligned `rbp`-relative offset of canonical spill slot `idx`.
Liftoff.SpillOff(mut self, idx: int): i32 {
    need := Trunc[i32](idx + 1)
    if need > self.peak_spill_slots {
        self.peak_spill_slots = need
    }
    return self.spill_base_off - need * SpillSlotBytes
}

Liftoff.NoteOutgoingBytes(mut self, bytes: i32) {
    if bytes > self.peak_outgoing_bytes {
        self.peak_outgoing_bytes = bytes
    }
}

Liftoff.PinGpr(mut self, r: masm_x64.Gpr) {
    self.gpr_pin = self.gpr_pin | (u16(1) << u16(u8(r)))
}

Liftoff.UnpinGpr(mut self, r: masm_x64.Gpr) {
    self.gpr_pin = self.gpr_pin & ~(u16(1) << u16(u8(r)))
}

Liftoff.PinXmm(mut self, x: masm_x64.Xmm) {
    self.xmm_pin = self.xmm_pin | (u16(1) << u16(u8(x)))
}

Liftoff.UnpinXmm(mut self, x: masm_x64.Xmm) {
    self.xmm_pin = self.xmm_pin & ~(u16(1) << u16(u8(x)))
}

Liftoff.ClearPins(mut self) {
    self.gpr_pin = 0
    self.xmm_pin = 0
}

Liftoff.IsGprPinned(&self, r: masm_x64.Gpr): bool {
    return (self.gpr_pin & (u16(1) << u16(u8(r)))) != 0
}

Liftoff.IsXmmPinned(&self, x: masm_x64.Xmm): bool {
    return (self.xmm_pin & (u16(1) << u16(u8(x)))) != 0
}

// Allocates a free unpinned caller-saved GPR (`LiftoffAllocGprs`, preserving callee-saved `r13`),
// spilling the deepest VStack slot holding an unpinned GPR if necessary.
Liftoff.AllocGpr(mut self): masm_x64.Gpr {
    for r in LiftoffAllocGprs {
        if !self.IsGprPinned(r) && self.gpr_ref[Cast[int](u8(r))] == 0 {
            return r
        }
    }
    // Spill the deepest stack slot occupying an unpinned GPR.
    for i in 0..self.vstack.Len() {
        s := self.vstack[i]
        if s.kind == VLocKind.Gpr && !self.IsGprPinned(s.gpr) {
            r := s.gpr
            self.SpillGpr(r)
            return r
        }
    }
    // Fallback if all allocatable GPRs were pinned (should never occur in valid lowering).
    return LiftoffAllocGprs[0]
}

// Allocates a free unpinned XMM register (`xmm0..xmm13`; reserves `xmm14`/`xmm15` as scratches when possible).
Liftoff.AllocXmm(mut self): masm_x64.Xmm {
    // Prefer xmm0..xmm13 first so xmm14 stays readily available for multi-temp SIMD lowering.
    for idx in 0..14 {
        x := AllocXmms[idx]
        if !self.IsXmmPinned(x) && self.xmm_ref[Cast[int](u8(x))] == 0 {
            return x
        }
    }
    if !self.IsXmmPinned(XmmScratch2) && self.xmm_ref[Cast[int](u8(XmmScratch2))] == 0 {
        return XmmScratch2
    }
    for i in 0..self.vstack.Len() {
        s := self.vstack[i]
        if s.kind == VLocKind.Xmm && !self.IsXmmPinned(s.xmm) {
            x := s.xmm
            self.SpillXmm(x)
            return x
        }
    }
    return AllocXmms[0]
}

// Spills every VStack slot referencing GPR `r` to its canonical frame spill slot.
Liftoff.SpillGpr(mut self, r: masm_x64.Gpr) {
    ri := Cast[int](u8(r))
    if self.gpr_ref[ri] == 0 {
        return
    }
    for i in 0..self.vstack.Len() {
        s := self.vstack[i]
        if s.kind == VLocKind.Gpr && s.gpr == r {
            off := self.SpillOff(i)
            self.StoreGprToMem(s.val_type, MemOff(RegFp, off), r)
            self.vstack[i].kind = VLocKind.Spill
        }
    }
    self.gpr_ref[ri] = 0
}

// Spills every VStack slot referencing XMM `x` to its canonical frame spill slot.
Liftoff.SpillXmm(mut self, x: masm_x64.Xmm) {
    xi := Cast[int](u8(x))
    if self.xmm_ref[xi] == 0 {
        return
    }
    for i in 0..self.vstack.Len() {
        s := self.vstack[i]
        if s.kind == VLocKind.Xmm && s.xmm == x {
            off := self.SpillOff(i)
            self.StoreXmmToMem(s.val_type, MemOff(RegFp, off), x)
            self.vstack[i].kind = VLocKind.Spill
        }
    }
    self.xmm_ref[xi] = 0
}

// Ensures specific GPR `r` is free (spilling any VStack entries using it) and pins it.
Liftoff.ReserveFixedGpr(mut self, r: masm_x64.Gpr) {
    self.SpillGpr(r)
    self.PinGpr(r)
}

// Ensures specific XMM `x` is free (spilling any VStack entries using it) and pins it.
Liftoff.ReserveFixedXmm(mut self, x: masm_x64.Xmm) {
    self.SpillXmm(x)
    self.PinXmm(x)
}

// Materializes any lazy `VLoc.Local(idx)` entries on the VStack before mutating local `idx`.
Liftoff.FlushLocalAliases(mut self, local_idx: u32) {
    for i in 0..self.vstack.Len() {
        s := self.vstack[i]
        if s.kind == VLocKind.Local && s.local_idx == local_idx {
            off := self.SpillOff(i)
            src := MemOff(RegFp, self.local_offs[Cast[int](local_idx)])
            dst := MemOff(RegFp, off)
            if s.val_type == wasm.ValType.V128 {
                self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, src)
                self.code.enc.SseStore(masm_x64.VecMove.Movdqa, dst, XmmScratch)
            } else {
                self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, src)
                self.code.enc.MovMR(masm_x64.Width.W64, dst, RegScratch)
            }
            self.vstack[i].kind = VLocKind.Spill
        }
    }
}

// Spills ALL entries on the virtual stack into their canonical spill slots (establishing canonical merge state).
Liftoff.SpillAll(mut self) {
    for i in 0..self.vstack.Len() {
        self.SpillSlotAt(i)
    }
    for r in 0..16 {
        self.gpr_ref[r] = 0
        self.xmm_ref[r] = 0
    }
}

// Spills a single VStack slot `i` to its canonical frame spill slot if not already spilled.
Liftoff.SpillSlotAt(mut self, i: int) {
    s := self.vstack[i]
    if s.kind == VLocKind.Spill {
        return
    }
    off := self.SpillOff(i)
    dst := MemOff(RegFp, off)
    match s.kind {
        .Gpr {
            self.StoreGprToMem(s.val_type, dst, s.gpr)
            ri := Cast[int](u8(s.gpr))
            if self.gpr_ref[ri] > 0 {
                self.gpr_ref[ri] -= 1
            }
        }
        .Xmm {
            self.StoreXmmToMem(s.val_type, dst, s.xmm)
            xi := Cast[int](u8(s.xmm))
            if self.xmm_ref[xi] > 0 {
                self.xmm_ref[xi] -= 1
            }
        }
        .I32Const {
            self.code.enc.MovRI(masm_x64.Width.W32, RegScratch, Trunc[i32](s.imm))
            self.code.enc.MovMR(masm_x64.Width.W32, dst, RegScratch)
        }
        .I64Const {
            self.code.enc.MovImm64(RegScratch, s.imm)
            self.code.enc.MovMR(masm_x64.Width.W64, dst, RegScratch)
        }
        .Local {
            src := MemOff(RegFp, self.local_offs[Cast[int](s.local_idx)])
            if s.val_type == wasm.ValType.V128 {
                self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, src)
                self.code.enc.SseStore(masm_x64.VecMove.Movdqa, dst, XmmScratch)
            } else {
                self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, src)
                self.code.enc.MovMR(masm_x64.Width.W64, dst, RegScratch)
            }
        }
        .Spill {}
    }
    self.vstack[i].kind = VLocKind.Spill
}

// --- Memory Move Helpers for Typed Values ---

Liftoff.StoreGprToMem(mut self, vt: wasm.ValType, m: masm_x64.Mem, r: masm_x64.Gpr) {
    if vt == wasm.ValType.I32 {
        self.code.enc.MovMR(masm_x64.Width.W32, m, r)
    } else {
        self.code.enc.MovMR(masm_x64.Width.W64, m, r)
    }
}

Liftoff.LoadMemToGpr(mut self, vt: wasm.ValType, r: masm_x64.Gpr, m: masm_x64.Mem) {
    if vt == wasm.ValType.I32 {
        self.code.enc.MovRM(masm_x64.Width.W32, r, m)
    } else {
        self.code.enc.MovRM(masm_x64.Width.W64, r, m)
    }
}

Liftoff.StoreXmmToMem(mut self, vt: wasm.ValType, m: masm_x64.Mem, x: masm_x64.Xmm) {
    match vt {
        .F32 { self.code.enc.SseStore(masm_x64.VecMove.Movss, m, x) }
        .F64 { self.code.enc.SseStore(masm_x64.VecMove.Movsd, m, x) }
        _ { self.code.enc.SseStore(masm_x64.VecMove.Movdqa, m, x) }
    }
}

Liftoff.LoadMemToXmm(mut self, vt: wasm.ValType, x: masm_x64.Xmm, m: masm_x64.Mem) {
    match vt {
        .F32 { self.code.enc.SseLoad(masm_x64.VecMove.Movss, x, m) }
        .F64 { self.code.enc.SseLoad(masm_x64.VecMove.Movsd, x, m) }
        _ { self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, x, m) }
    }
}

// Materializes `slot` (located at stack index `idx`) into GPR `dst`.
Liftoff.MaterializeToGpr(mut self, slot: VSlot, idx: int, dst: masm_x64.Gpr) {
    match slot.kind {
        .Gpr {
            if slot.gpr != dst {
                w := if slot.val_type == wasm.ValType.I32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
                self.code.enc.MovRR(w, dst, slot.gpr)
            }
        }
        .I32Const {
            v := Trunc[i32](slot.imm)
            if v == 0 {
                self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
            } else {
                self.code.enc.MovRI(masm_x64.Width.W32, dst, v)
            }
        }
        .I64Const {
            if slot.imm == 0 {
                self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
            } else {
                self.code.enc.MovImm64(dst, slot.imm)
            }
        }
        .Local {
            self.LoadMemToGpr(slot.val_type, dst, MemOff(RegFp, self.local_offs[Cast[int](slot.local_idx)]))
        }
        .Spill {
            self.LoadMemToGpr(slot.val_type, dst, MemOff(RegFp, self.SpillOff(idx)))
        }
        .Xmm {
            self.code.enc.MovdRX(masm_x64.Width.W64, dst, slot.xmm)
        }
    }
}

// Materializes `slot` (located at stack index `idx`) into XMM `dst`.
Liftoff.MaterializeToXmm(mut self, slot: VSlot, idx: int, dst: masm_x64.Xmm) {
    match slot.kind {
        .Xmm {
            if slot.xmm != dst {
                self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, slot.xmm)
            }
        }
        .Local {
            self.LoadMemToXmm(slot.val_type, dst, MemOff(RegFp, self.local_offs[Cast[int](slot.local_idx)]))
        }
        .Spill {
            self.LoadMemToXmm(slot.val_type, dst, MemOff(RegFp, self.SpillOff(idx)))
        }
        .Gpr {
            w := if slot.val_type == wasm.ValType.F32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
            self.code.enc.MovdXR(w, dst, slot.gpr)
        }
        .I32Const | .I64Const {
            self.code.enc.MovImm64(RegScratch, slot.imm)
            self.code.enc.MovdXR(masm_x64.Width.W64, dst, RegScratch)
        }
    }
}

// --- Push / Pop VStack Operations ---

Liftoff.PushSlot(mut self, s: VSlot): WasmCompileError!void {
    if s.kind == VLocKind.Gpr {
        self.gpr_ref[Cast[int](u8(s.gpr))] += 1
    } else if s.kind == VLocKind.Xmm {
        self.xmm_ref[Cast[int](u8(s.xmm))] += 1
    }
    self.vstack.Push(s) else { fail OomErr() }
    need := Trunc[i32](self.vstack.Len())
    if need > self.peak_spill_slots {
        self.peak_spill_slots = need
    }
}

Liftoff.PushGpr(mut self, vt: wasm.ValType, r: masm_x64.Gpr): WasmCompileError!void {
    try self.PushSlot(VSlot(val_type: vt, kind: VLocKind.Gpr, gpr: r, xmm: masm_x64.Xmm.X0, imm: 0, local_idx: 0))
}

Liftoff.PushXmm(mut self, vt: wasm.ValType, x: masm_x64.Xmm): WasmCompileError!void {
    try self.PushSlot(VSlot(val_type: vt, kind: VLocKind.Xmm, gpr: masm_x64.Gpr.Rax, xmm: x, imm: 0, local_idx: 0))
}

Liftoff.PushI32Const(mut self, v: i32): WasmCompileError!void {
    try self.PushSlot(VSlot(val_type: wasm.ValType.I32, kind: VLocKind.I32Const, gpr: masm_x64.Gpr.Rax, xmm: masm_x64.Xmm.X0, imm: i64(v), local_idx: 0))
}

Liftoff.PushI64Const(mut self, v: i64): WasmCompileError!void {
    try self.PushSlot(VSlot(val_type: wasm.ValType.I64, kind: VLocKind.I64Const, gpr: masm_x64.Gpr.Rax, xmm: masm_x64.Xmm.X0, imm: v, local_idx: 0))
}

Liftoff.PushLocal(mut self, idx: u32): WasmCompileError!void {
    if Cast[int](idx) >= self.local_types.Len() {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "local index out of bounds")
    }
    vt := self.local_types[Cast[int](idx)]
    try self.PushSlot(VSlot(val_type: vt, kind: VLocKind.Local, gpr: masm_x64.Gpr.Rax, xmm: masm_x64.Xmm.X0, imm: 0, local_idx: idx))
}

Liftoff.PushSpill(mut self, vt: wasm.ValType): WasmCompileError!void {
    try self.PushSlot(VSlot(val_type: vt, kind: VLocKind.Spill, gpr: masm_x64.Gpr.Rax, xmm: masm_x64.Xmm.X0, imm: 0, local_idx: 0))
}

Liftoff.PopRaw(mut self): WasmCompileError!(slot: VSlot, idx: int) {
    idx := self.vstack.Len() - 1
    if idx < 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "operand stack underflow")
    }
    s := self.vstack.Pop() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "operand stack underflow") }
    if s.kind == VLocKind.Gpr {
        ri := Cast[int](u8(s.gpr))
        if self.gpr_ref[ri] > 0 {
            self.gpr_ref[ri] -= 1
        }
    } else if s.kind == VLocKind.Xmm {
        xi := Cast[int](u8(s.xmm))
        if self.xmm_ref[xi] > 0 {
            self.xmm_ref[xi] -= 1
        }
    }
    return (slot: s, idx: idx)
}

// Pops the top value into a read-only GPR and pins it.
Liftoff.PopToGprRead(mut self): WasmCompileError!masm_x64.Gpr {
    popped := try self.PopRaw()
    if popped.slot.kind == VLocKind.Gpr {
        self.PinGpr(popped.slot.gpr)
        return popped.slot.gpr
    }
    r := self.AllocGpr()
    self.PinGpr(r)
    self.MaterializeToGpr(popped.slot, popped.idx, r)
    return r
}

// Pops the top value into a writable (exclusively owned) GPR and pins it.
Liftoff.PopToGprMut(mut self): WasmCompileError!masm_x64.Gpr {
    popped := try self.PopRaw()
    if popped.slot.kind == VLocKind.Gpr && self.gpr_ref[Cast[int](u8(popped.slot.gpr))] == 0 && !self.IsGprPinned(popped.slot.gpr) {
        self.PinGpr(popped.slot.gpr)
        return popped.slot.gpr
    }
    r := self.AllocGpr()
    self.PinGpr(r)
    self.MaterializeToGpr(popped.slot, popped.idx, r)
    return r
}

// Pops the top value into a specific fixed GPR `dst` (spilling any conflicting stack entry first) and pins `dst`.
Liftoff.PopToFixedGpr(mut self, dst: masm_x64.Gpr): WasmCompileError!void {
    popped := try self.PopRaw()
    if popped.slot.kind == VLocKind.Gpr && popped.slot.gpr == dst {
        self.SpillGpr(dst)
        self.PinGpr(dst)
        return
    }
    self.SpillGpr(dst)
    self.PinGpr(dst)
    self.MaterializeToGpr(popped.slot, popped.idx, dst)
}

// Pops the top value into a read-only XMM register and pins it.
Liftoff.PopToXmmRead(mut self): WasmCompileError!masm_x64.Xmm {
    popped := try self.PopRaw()
    if popped.slot.kind == VLocKind.Xmm {
        self.PinXmm(popped.slot.xmm)
        return popped.slot.xmm
    }
    x := self.AllocXmm()
    self.PinXmm(x)
    self.MaterializeToXmm(popped.slot, popped.idx, x)
    return x
}

// Pops the top value into a writable (exclusively owned) XMM register and pins it.
Liftoff.PopToXmmMut(mut self): WasmCompileError!masm_x64.Xmm {
    popped := try self.PopRaw()
    if popped.slot.kind == VLocKind.Xmm && self.xmm_ref[Cast[int](u8(popped.slot.xmm))] == 0 && !self.IsXmmPinned(popped.slot.xmm) {
        self.PinXmm(popped.slot.xmm)
        return popped.slot.xmm
    }
    x := self.AllocXmm()
    self.PinXmm(x)
    self.MaterializeToXmm(popped.slot, popped.idx, x)
    return x
}

// Pops the top value and discards it cleanly.
Liftoff.EmitDrop(mut self): WasmCompileError!void {
    _ = try self.PopRaw()
}
