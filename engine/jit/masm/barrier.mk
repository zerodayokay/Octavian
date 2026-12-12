// Why: Write barriers in compiled code must log overwritten references during SATB marking and dispatch generational/evacuation updates without clobbering live registers.
// What: `BarrierOutgoingBytes`, `BarrierStore`, `BarrierStore.RequiredOutgoingBytes`, `BarrierSlowPath`, `Frame.StoreWithBarrier`, `Frame.EmitBarrierSlow`, `Glint.StoreWithBarrier`, and `Glint.EmitBarrierSlow`.
// How: Performs an inline fast check on value tag and object barrier flags before storing, deferring SATB appends/flushes and generational shim calls to out-of-line slow paths with Win64 volatile save/restore.

import layout
import oct_heap.barrier
import oct_heap.cage
import oct_heap.word
import oct_platform.cpu
import masm_x64

// Above the fifth scalar is a private scratch word for an overwritten index across a pre-full flush.
const BarOldIndexSlot: int = ShimShadowBytes + layout.FrameWordBytes

/// The area needed at rsp: shadow space, the fifth scalar (Win64; SysV passes it in r8 and leaves the word
/// unused), and scratch for the SATB retry. The layout is the same under both ABIs.
export const BarrierOutgoingBytes: int = BarOldIndexSlot + layout.FrameWordBytes

// r11 is reserved for the emitter. Only the frame ABI's volatile registers among these may carry live values:
// Win64 rax, rcx, rdx, r8, r9, r10; SysV adds rsi and rdi, which it does not preserve. rax stays first (its save
// slot, when present, is the first one).
const BarGprs: [8]Gpr = [Gpr.Rax, Gpr.Rcx, Gpr.Rdx, Gpr.Rsi, Gpr.Rdi, Gpr.R8, Gpr.R9, Gpr.R10]
const BarXmms: [6]Xmm = [Xmm.X0, Xmm.X1, Xmm.X2, Xmm.X3, Xmm.X4, Xmm.X5]
const BarGprMask: u16 = 0x0707
const BarSysVGprMask: u16 = 0x07C7
const BarXmmMask: u8 = 0x3F
const BarXmmBytes: int = 16

/// A proven store into a live cell of the caller's chosen layout. obj holds a zero-extended, nonzero cage index;
/// value holds a valid Value or a ref32 index (0 for null). Both may be in any writable register other than r11.
/// bytes is the cell's actual size. disp names an aligned field of the given width in that layout.
/// Reserve outgoing_bytes from rsp, clear of every saved register and spill. The macro checks the depth and that
/// the claimed extent fits below the frame's fixed slots. Use RequiredOutgoingBytes to include live saves.
export struct BarrierStore {
    export obj: Gpr
    export value: Gpr
    export bytes: u64
    export disp: i32
    export ref32: bool
    /// Hardware-numbered masks of live volatile registers of the frame's ABI (SysV may name rsi and rdi). obj and
    /// value are preserved automatically.
    /// Vector saves cover XMM values. The caller keeps live YMM upper halves outside this operation.
    export live_gprs: u16
    export live_xmms: u8
    export outgoing_bytes: int
    /// Branch target when a pre-full SATB buffer cannot be refilled. The field and live registers are preserved.
    export satb_unavailable: Label
}

/// The minimum outgoing area for this store including its live-register saves under Win64.
export BarrierStore.RequiredOutgoingBytes(&self): int {
    return self.RequiredOutgoingBytesFor(ShimAbi.Win64)
}

/// The minimum outgoing area for this store including its live-register saves under `abi`. O(1).
export BarrierStore.RequiredOutgoingBytesFor(&self, abi: ShimAbi): int {
    var bytes := BarrierOutgoingBytes
    live := self.BarLiveGprs() & BarGprMaskFor(abi)
    for r in BarGprs {
        if (live & BarGprBit(r)) != 0 {
            bytes += layout.FrameWordBytes
        }
    }
    for x in BarXmms {
        if (self.live_xmms & BarXmmBit(x)) != 0 {
            bytes += BarXmmBytes
        }
    }
    return bytes
}

/// CT6.2 hot path, with deferred labels for the caller to place out of line via EmitBarrierSlow.
/// Clobbers r11, flags and any dead volatile registers of the frame's ABI used on slow paths. There is no
/// safepoint (CT6.3).
export struct BarrierSlowPath {
    mark: Label
    incoming: Label
    remember: Label
    store: Label
    depth: int
    args: BarrierStore
}

/// Emits the fast barrier store. When unflagged and marking is off, a reference store falls through.
/// The caller emits the returned slow paths out of line and prevents fall-through into them.
export Frame.StoreWithBarrier(&self, code: mut masm_x64.Asm, args: &BarrierStore): BarrierSlowPath {
    s := BarrierSlowPath(
        mark: code.enc.NewLabel(), incoming: code.enc.NewLabel(), remember: code.enc.NewLabel(),
        store: code.enc.NewLabel(), depth: self.sp_off, args: *args,
    )
    width := if args.ref32 { Width.W32 } else { Width.W64 }
    bytes := if args.ref32 { layout.ValueHighHalf } else { layout.FrameWordBytes }
    if !self.BarArea(args, s.depth) ||
        !Writable(args.obj) || args.obj == Gpr.R11 || !Writable(args.value) || args.value == Gpr.R11 ||
        (args.live_gprs & ~BarGprMaskFor(self.abi)) != 0 || (args.live_xmms & ~BarXmmMask) != 0 ||
        args.disp < Trunc[i32](layout.CellHeaderBytes) || args.disp % Trunc[i32](bytes) != 0 ||
        Trunc[u64](args.disp) + Cast[u64](bytes) > args.bytes || args.bytes % cage.GranuleBytes != 0 {
        code.enc.Refuse(Fault.BadForm)
        return s
    }
    code.enc.TestMI(Width.W8, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxBarrierState)), Trunc[i32](barrier.BarrierStateMarkingMask))
    code.enc.Jcc(Cond.Ne, s.mark)
    code.enc.Bind(s.incoming)
    // The store label is just past the fixed-length header test and its branch.
    if args.ref32 {
        code.enc.TestRR(Width.W32, args.value, args.value)
        code.enc.JccShort(Cond.E, s.store)
    } else {
        code.enc.MovRR(Width.W64, Gpr.R11, args.value)
        BarTestRef(mut code.enc, Gpr.R11)
        code.enc.JccShort(Cond.A, s.store)
    }
    code.enc.TestMI(Width.W8, BarCell(args.obj, Trunc[i32](layout.ObjGc)), i32(cage.GcBarrier))
    code.enc.Jcc(Cond.Ne, s.remember)
    code.enc.Bind(s.store)
    code.enc.MovMR(width, BarCell(args.obj, args.disp), args.value)
    return s
}

/// Emits the previously returned slow paths at the same static stack depth. Its branches resume the fast store.
/// The barrier shim classifies generation, evacuation, and visibility using the two scalar cage indexes.
export Frame.EmitBarrierSlow(&self, code: mut masm_x64.Asm, s: &BarrierSlowPath) {
    if s.depth != self.sp_off || !self.BarArea(&s.args, s.depth) {
        code.enc.Refuse(Fault.BadForm)
        return
    }
    // SATB flush owns the filled buffer before the barrier shim can process the incoming reference.
    full := code.enc.NewLabel()
    append := code.enc.NewLabel()
    marked := code.enc.NewLabel()
    flush := code.enc.NewLabel()
    unavailable := code.enc.NewLabel()
    code.enc.Bind(s.mark)
    // rax is temporary while marking. Its live-save slot, when present, is the first one.
    BarSaveRax(mut code.enc, &s.args, false)
    BarLoadOld(mut code.enc, &s.args, marked)
    BarSatbCursor(mut code.enc, full)
    code.enc.Bind(append)
    BarSatbAppend(mut code.enc)
    code.enc.Jcc(Cond.B, marked)
    saved := Mem.Plus(Gpr.Rsp, Trunc[i32](BarOldIndexSlot))
    // Zero denotes a flush after an append. A nonzero index still needs to be logged after the flush.
    code.enc.MovMI(Width.W32, saved, 0)
    code.enc.JmpShort(flush)

    code.enc.Bind(full)
    // Keep the original snapshot across the shim even if another agent updates a shareable slot.
    code.enc.MovMR(Width.W32, saved, Gpr.R11)
    code.enc.Bind(flush)
    BarSaveRax(mut code.enc, &s.args, true)
    self.BarCall(code, &s.args, true)
    code.enc.MovRM(Width.W32, Gpr.R11, saved)
    code.enc.TestRR(Width.W32, Gpr.R11, Gpr.R11)
    code.enc.Jcc(Cond.E, s.incoming)
    BarSatbCursor(mut code.enc, unavailable)
    code.enc.Jmp(append)

    code.enc.Bind(marked)
    BarSaveRax(mut code.enc, &s.args, true)
    code.enc.Jmp(s.incoming)

    code.enc.Bind(unavailable)
    BarSaveRax(mut code.enc, &s.args, true)
    code.enc.Jmp(s.args.satb_unavailable)

    code.enc.Bind(s.remember)
    self.BarCall(code, &s.args, false)
    code.enc.Jmp(s.store)
}

/// Emits the barrier store for Glint. Place its slow path with EmitBarrierSlow.
export Glint.StoreWithBarrier(mut self, args: &BarrierStore): BarrierSlowPath {
    return self.frame.StoreWithBarrier(mut self.code, args)
}

/// Places a Glint store's deferred paths out of line, at the store's static depth.
export Glint.EmitBarrierSlow(mut self, s: &BarrierSlowPath) {
    self.frame.EmitBarrierSlow(mut self.code, s)
}

Frame.BarArea(&self, args: &BarrierStore, depth: int): bool {
    return self.CallBodyReady(depth) &&
        args.outgoing_bytes >= args.RequiredOutgoingBytesFor(self.abi) &&
        args.outgoing_bytes <= depth + self.CallFixedBottom()
}

BarGprBit(r: Gpr): u16 {
    return 1 << u16(u8(r))
}

// BarGprMaskFor is the set of volatile registers a live value may occupy across the slow call under `abi`.
BarGprMaskFor(abi: ShimAbi): u16 {
    return if abi == ShimAbi.Win64 { BarGprMask } else { BarSysVGprMask }
}

BarXmmBit(x: Xmm): u8 {
    return 1 << u8(x)
}

BarrierStore.BarLiveGprs(&self): u16 {
    return self.live_gprs | BarGprBit(self.obj) | BarGprBit(self.value)
}

BarCell(obj: Gpr, disp: i32): Mem {
    return Mem.Indexed(Gpr.R14, obj, Scale.S8, disp)
}

// Unsigned range test on the high 16 bits; above means outside the four reference tags.
BarTestRef(e: mut masm_x64.Enc, t: Gpr) {
    e.ShiftRI(masm_x64.ShiftOp.Shr, Width.W64, t, 48)
    e.AluRI(AluOp.Sub, Width.W32, t, Trunc[i32](word.RefBase >> 48))
    e.AluRI(AluOp.Cmp, Width.W32, t, Trunc[i32]((word.RefSpan >> 48) - 1))
}

BarLoadOld(e: mut masm_x64.Enc, args: &BarrierStore, no_log: Label) {
    if !args.ref32 {
        e.MovRM(Width.W64, Gpr.Rax, BarCell(args.obj, args.disp))
        e.MovRR(Width.W32, Gpr.R11, Gpr.Rax)
        BarTestRef(e, Gpr.Rax)
        e.Jcc(Cond.A, no_log)
    } else {
        e.MovRM(Width.W32, Gpr.R11, BarCell(args.obj, args.disp))
    }
    e.TestRR(Width.W32, Gpr.R11, Gpr.R11)
    e.Jcc(Cond.E, no_log)
}

BarSatbCursor(e: mut masm_x64.Enc, full: Label) {
    e.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxSatbCursor)))
    e.AluRM(AluOp.Cmp, Width.W64, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxSatbLimit)))
    e.Jcc(Cond.Ae, full)
}

// The installed SATB range is aligned in u32 units. CF records whether this append left room.
BarSatbAppend(e: mut masm_x64.Enc) {
    e.MovMR(Width.W32, Mem.At(Gpr.Rax), Gpr.R11)
    e.AluRI(AluOp.Add, Width.W64, Gpr.Rax, Trunc[i32](layout.ValueHighHalf))
    e.MovMR(Width.W64, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxSatbCursor)), Gpr.Rax)
    e.AluRM(AluOp.Cmp, Width.W64, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxSatbLimit)))
}

BarSaveGpr(e: mut masm_x64.Enc, r: Gpr, off: int, restore: bool) {
    slot := Mem.Plus(Gpr.Rsp, Trunc[i32](off))
    if restore {
        e.MovRM(Width.W64, r, slot)
    } else {
        e.MovMR(Width.W64, slot, r)
    }
}

BarSaveRax(e: mut masm_x64.Enc, args: &BarrierStore, restore: bool) {
    if (args.BarLiveGprs() & BarGprBit(Gpr.Rax)) != 0 {
        BarSaveGpr(mut *e, Gpr.Rax, BarrierOutgoingBytes, restore)
    }
}

BarSaveLive(e: mut masm_x64.Enc, abi: ShimAbi, args: &BarrierStore, restore: bool) {
    var off := BarrierOutgoingBytes
    live := args.BarLiveGprs() & BarGprMaskFor(abi)
    for r in BarGprs {
        if (live & BarGprBit(r)) != 0 {
            BarSaveGpr(mut *e, r, off, restore)
            off += layout.FrameWordBytes
        }
    }
    for x in BarXmms {
        if (args.live_xmms & BarXmmBit(x)) != 0 {
            slot := Mem.Plus(Gpr.Rsp, Trunc[i32](off))
            if e.Features() == cpu.FeatureSet.V3 {
                if restore {
                    e.VexLoad(masm_x64.VecMove.Movdqu, masm_x64.VecLen.L128, x, slot)
                } else {
                    e.VexStore(masm_x64.VecMove.Movdqu, masm_x64.VecLen.L128, slot, x)
                }
            } else if restore {
                e.SseLoad(masm_x64.VecMove.Movdqu, x, slot)
            } else {
                e.SseStore(masm_x64.VecMove.Movdqu, slot, x)
            }
            off += BarXmmBytes
        }
    }
}

// Frame.BarCall calls `BarrierSlow(cx, obj, bytes, val, off_flags)` under the frame's ABI: Win64 rdx, r8, r9 and
// `[rsp + 32]`; SysV rsi, rdx, rcx and r8. The value moves through r11 first whenever an argument register written
// before it could hold it.
Frame.BarCall(&self, code: mut masm_x64.Asm, args: &BarrierStore, flush: bool) {
    BarSaveLive(mut code.enc, self.abi, args, false)
    var flags := args.disp
    if args.ref32 {
        flags |= Trunc[i32](barrier.BarrierFlagRef32)
    }
    if flush {
        flags |= Trunc[i32](barrier.BarrierFlagFlush)
    }
    if self.abi == ShimAbi.Win64 {
        var val := args.value
        if !flush && val == Gpr.Rdx && args.obj != Gpr.Rdx {
            code.enc.MovRR(Width.W32, Gpr.R11, val)
            val = Gpr.R11
        }
        code.enc.MovRR(Width.W32, Gpr.Rdx, args.obj)
        if flush {
            code.enc.AluRR(AluOp.Xor, Width.W32, Gpr.R9, Gpr.R9)
        } else {
            code.enc.MovRR(Width.W32, Gpr.R9, val)
        }
        code.enc.MovMI(Width.W64, Mem.Plus(Gpr.Rsp, Trunc[i32](ShimShadowBytes)), flags)
        code.enc.MovImm64(Gpr.R8, Trunc[i64](args.bytes))
    } else {
        // obj and val may sit in any argument register: park val in r11, then fill rsi, rcx, rdx and r8.
        if !flush {
            code.enc.MovRR(Width.W32, Gpr.R11, args.value)
        }
        code.enc.MovRR(Width.W32, Gpr.Rsi, args.obj)
        if flush {
            code.enc.AluRR(AluOp.Xor, Width.W32, Gpr.Rcx, Gpr.Rcx)
        } else {
            code.enc.MovRR(Width.W32, Gpr.Rcx, Gpr.R11)
        }
        code.enc.MovImm64(Gpr.Rdx, Trunc[i64](args.bytes))
        code.enc.MovRI(Width.W64, Gpr.R8, flags)
    }
    if code.enc.Features() == cpu.FeatureSet.V3 {
        code.enc.Vzeroupper()
    }
    _ = self.CallShim(code, ShimId.BarrierSlow, none)
    BarSaveLive(mut code.enc, self.abi, args, true)
}
