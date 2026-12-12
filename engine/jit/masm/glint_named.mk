// Probe the current agent's first two Ray property IC arms. The table contains
// only shape IDs and slot metadata, so a collection can never leave an
// embedded heap address behind. Every miss goes through the full IC handler.

import layout
import masm_x64
import oct_exec.ic
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_object.realm
import oct_object.shape
import oct_object.string
import std.mem

const PropSiteBytes: i32 = Trunc[i32](SizeOf[ic.PropIcSite]())
const PropFn: i32 = Trunc[i32](mem.OffsetOf[ic.PropIcSite]("fn_index"))
const PropPc: i32 = Trunc[i32](mem.OffsetOf[ic.PropIcSite]("pc"))
const PropRealm: i32 = Trunc[i32](mem.OffsetOf[ic.PropIcSite]("realm_id"))
const PropAtom: i32 = Trunc[i32](mem.OffsetOf[ic.PropIcSite]("key_atom"))
const PropMega: i32 = Trunc[i32](mem.OffsetOf[ic.PropIcSite]("megamorphic"))
const PropCount: i32 = Trunc[i32](mem.OffsetOf[ic.PropIcSite]("count"))
const PropArmBytes: i32 = Trunc[i32](SizeOf[ic.PropIcEntry]())
const PropEntries: i32 = Trunc[i32](mem.OffsetOf[ic.PropIcSite]("entries"))
const PropIndexMask: u32 = Trunc[u32](ic.PropIcCap - 1)
const PropShape: i32 = PropEntries + Trunc[i32](mem.OffsetOf[ic.PropIcEntry]("shape_id"))
const PropKind: i32 = PropEntries + Trunc[i32](mem.OffsetOf[ic.PropIcEntry]("kind"))
const PropByteOff: i32 = PropEntries + Trunc[i32](mem.OffsetOf[ic.PropIcEntry]("byte_off"))
const PropWritable: i32 = PropEntries + Trunc[i32](mem.OffsetOf[ic.PropIcEntry]("writable"))
const PropTarget: i32 = PropEntries + Trunc[i32](mem.OffsetOf[ic.PropIcEntry]("target_shape_id"))
const PropChainLen: i32 = PropEntries + Trunc[i32](mem.OffsetOf[ic.PropIcEntry]("chain_len"))
const PropVersion: i32 = PropEntries + Trunc[i32](mem.OffsetOf[ic.PropIcEntry]("proto_version"))
const PropIntrinsic: i32 = PropEntries + Trunc[i32](mem.OffsetOf[ic.PropIcEntry]("proto_intrinsic"))
const PropObjectProto: i32 = Trunc[i32](realm.IntrinsicIndex(realm.IntrinsicId.ObjectProto)) + 1
const ObjectProtoOff: i32 = Trunc[i32](layout.RealmIntrinsics + layout.RealmIntrinsicBytes * Cast[int](realm.IntrinsicIndex(realm.IntrinsicId.ObjectProto)))
const PropHops: i32 = PropEntries + Trunc[i32](mem.OffsetOf[ic.PropIcEntry]("holder_hops"))
const PropFirstShape: i32 = PropEntries + Trunc[i32](mem.OffsetOf[ic.PropIcEntry]("proto_shapes"))
const ShapePrototype: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("prototype"))
const PropIndex: i32 = PropEntries + Trunc[i32](mem.OffsetOf[ic.PropIcEntry]("overflow_idx"))

// Match Ray's hash of (function, pc XOR key). Index strings can be
// elements, so only a non-index atom is eligible. Keep eax for the key
// check after masking the hash to the live table size.
Glint.ComputedSlot(mut self, fn_index: u32, pc: u32, key: i32, miss: Label) {
    self.LoadCellU32(Gpr.Rax, key)
    self.code.enc.TestRR(Width.W32, Gpr.Rax, Gpr.Rax)
    self.Jcc(Cond.E, miss)
    self.code.enc.MovzxRM(Width.W32, Gpr.Rcx, Width.W8, Mem.Indexed(Gpr.R14, Gpr.Rax, Scale.S8, Trunc[i32](layout.ObjAux8)))
    self.code.enc.AluRI(AluOp.And, Width.W32, Gpr.Rcx, i32(string.FlagAtom | string.FlagArrayIndex))
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rcx, i32(string.FlagAtom))
    self.Jcc(Cond.Ne, miss)
    self.code.enc.MovImm32(masm_x64.RelocKind.Imm32Function, Gpr.Rdx, fn_index)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, Gpr.Rdx, GlintShiftHighHalf)
    self.code.enc.MovRR(Width.W32, Gpr.Rcx, Gpr.Rax)
    self.code.enc.AluRI(AluOp.Xor, Width.W32, Gpr.Rcx, Trunc[i32](pc))
    self.code.enc.AluRR(AluOp.Or, Width.W64, Gpr.Rdx, Gpr.Rcx)
    self.code.enc.MovAbs(Gpr.Rcx, Trunc[i64](ic.SiteSlotMultiplier))
    self.code.enc.ImulRR(Width.W64, Gpr.Rdx, Gpr.Rcx)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, Width.W64, Gpr.Rdx, GlintShiftHighHalf)
}

// r8 points at the site, rcx at the current realm. The mask reflects
// the active table, independent of which agent compiled this code.
Glint.NamedSite(mut self, fn_index: u32, pc: u32, key: ?i32, miss: Label) {
    self.code.enc.MovRM(Width.W64, Gpr.R8, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxRayProps)))
    self.code.enc.TestRR(Width.W64, Gpr.R8, Gpr.R8)
    self.Jcc(Cond.E, miss)
    if disp := key {
        self.ComputedSlot(fn_index, pc, disp, miss)
    } else {
        slot := ic.SiteSlot(fn_index, pc, PropIndexMask)
        self.code.enc.MovRI(Width.W32, Gpr.Rdx, Trunc[i32](slot))
    }
    // Preserve Ray's neighbouring slot on collisions. Both indices are
    // masked against the active table before computing an address.
    mask := Mem.Plus(Gpr.R15, Trunc[i32](layout.CxRayPropMask))
    self.code.enc.MovRR(Width.W32, Gpr.R10, Gpr.Rdx)
    self.code.enc.AluRI(AluOp.Xor, Width.W32, Gpr.R10, 1)
    self.code.enc.AluRM(AluOp.And, Width.W32, Gpr.R10, mask)
    self.code.enc.ImulRRI(Width.W32, Gpr.R10, Gpr.R10, PropSiteBytes)
    self.code.enc.AluRR(AluOp.Add, Width.W64, Gpr.R10, Gpr.R8)
    self.code.enc.AluRM(AluOp.And, Width.W32, Gpr.Rdx, mask)
    self.code.enc.ImulRRI(Width.W32, Gpr.Rdx, Gpr.Rdx, PropSiteBytes)
    self.code.enc.AluRR(AluOp.Add, Width.W64, Gpr.R8, Gpr.Rdx)
    self.code.enc.MovImm32(masm_x64.RelocKind.Imm32Function, Gpr.Rdx, fn_index)
    self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxRealm)))
    self.code.enc.TestRR(Width.W64, Gpr.Rcx, Gpr.Rcx)
    self.Jcc(Cond.E, miss)
    self.code.enc.MovRM(Width.W32, Gpr.R11, Mem.Plus(Gpr.Rcx, Trunc[i32](layout.RealmIndex)))
    probe := self.NewLabel()
    next := self.NewLabel()
    hit := self.NewLabel()
    self.Bind(probe)
    if key.IsSome() {
        self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rax, Mem.Plus(Gpr.R8, PropAtom))
        self.code.enc.JccShort(Cond.Ne, next)
    }
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R8, PropFn))
    self.code.enc.JccShort(Cond.Ne, next)
    self.code.enc.AluMI(AluOp.Cmp, Width.W32, Mem.Plus(Gpr.R8, PropPc), Trunc[i32](pc))
    self.code.enc.JccShort(Cond.Ne, next)
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.R11, Mem.Plus(Gpr.R8, PropRealm))
    self.code.enc.JccShort(Cond.E, hit)
    self.Bind(next)
    self.code.enc.TestRR(Width.W64, Gpr.R10, Gpr.R10)
    self.Jcc(Cond.E, miss)
    self.code.enc.MovRR(Width.W64, Gpr.R8, Gpr.R10)
    self.code.enc.AluRR(AluOp.Xor, Width.W32, Gpr.R10, Gpr.R10)
    self.Jmp(probe)
    self.Bind(hit)
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxPrototypeAtom)))
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R8, PropAtom))
    self.Jcc(Cond.E, miss)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropMega), 0)
    self.Jcc(Cond.Ne, miss)
}

// The first arm can describe an initial constructor layout, with the
// steady layout in the second. Rebase r8 only after all site-wide guards
// so subsequent slot offsets work for either arm. r9 is the receiver.
Glint.NamedReceiver(mut self, recv: i32, miss: Label) {
    self.LoadCell(Gpr.Rax, recv)
    self.GuardObjectCagePtr(Gpr.R9, Gpr.Rax, Gpr.Rcx, miss)
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R9, Trunc[i32](layout.ObjShapeId)))
    first := self.NewLabel()
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R8, PropShape))
    self.code.enc.JccShort(Cond.E, first)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropCount), 2)
    self.Jcc(Cond.B, miss)
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R8, PropShape + PropArmBytes))
    self.Jcc(Cond.Ne, miss)
    self.code.enc.AluRI(AluOp.Add, Width.W64, Gpr.R8, PropArmBytes)
    self.Bind(first)
}

// r9 becomes the backing store and rdx its checked byte offset.
Glint.NamedOverflow(mut self, miss: Label) {
    self.code.enc.MovRM(Width.W32, Gpr.R9, Mem.Plus(Gpr.R9, Trunc[i32](layout.ObjOverflow)))
    self.code.enc.TestRR(Width.W32, Gpr.R9, Gpr.R9)
    self.Jcc(Cond.E, miss)
    self.DecodeCageIndex(Gpr.R9, Gpr.R9)
    self.code.enc.MovRM(Width.W32, Gpr.Rax, Mem.Plus(Gpr.R9, Trunc[i32](layout.OverflowCap)))
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R8, PropIndex))
    self.BoundsCheckMask(Gpr.Rdx, Gpr.Rax, Gpr.Rax, Gpr.R10, Gpr.Rcx, miss)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, Gpr.Rdx, 3)
    self.code.enc.AluRI(AluOp.Add, Width.W64, Gpr.Rdx, Trunc[i32](layout.OverflowHeaderBytes))
}

// A one-hop object prototype is immutable in the receiver's shape. Guard
// the actual holder's current shape before reading its own data slot.
// For a same-realm intrinsic read the active realm's current holder.
Glint.NamedHolder(mut self, miss: Label) {
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropHops), 1)
    self.Jcc(Cond.Ne, miss)
    direct := self.NewLabel()
    holder := self.NewLabel()
    // One plus a u8 intrinsic index. Zero takes the direct-object path.
    // The low byte bounds the load to the record's intrinsic table. An
    // encoded index of 256 also goes through the direct check and misses.
    self.code.enc.MovzxRM(Width.W32, Gpr.Rcx, Width.W8, Mem.Plus(Gpr.R8, PropIntrinsic))
    self.code.enc.TestRR(Width.W32, Gpr.Rcx, Gpr.Rcx)
    self.code.enc.JccShort(Cond.E, direct)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxRealm)))
    self.code.enc.MovRM(Width.W64, Gpr.R10, Mem.Plus(Gpr.Rax, Trunc[i32](layout.RealmProtoVersion)))
    self.code.enc.AluRM(AluOp.Cmp, Width.W64, Gpr.R10, Mem.Plus(Gpr.R8, PropVersion))
    self.Jcc(Cond.Ne, miss)
    off := Trunc[i32](layout.RealmIntrinsics - layout.RealmIntrinsicBytes)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Indexed(Gpr.Rax, Gpr.Rcx, Scale.S8, off))
    self.code.enc.JmpShort(holder)
    self.Bind(direct)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxShapeTable)))
    self.code.enc.TestRR(Width.W64, Gpr.Rax, Gpr.Rax)
    self.Jcc(Cond.E, miss)
    self.code.enc.AluRI(AluOp.And, Width.W32, Gpr.Rdx, GlintShapeIndexMask)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, Gpr.Rdx, GlintShapeSlotShift)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Indexed(Gpr.Rax, Gpr.Rdx, Scale.S1, ShapePrototype))
    self.Bind(holder)
    self.GuardObjectCagePtr(Gpr.R9, Gpr.Rax, Gpr.Rcx, miss)
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R9, Trunc[i32](layout.ObjShapeId)))
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R8, PropFirstShape))
    self.Jcc(Cond.Ne, miss)
}

// The expected shape is either rooted at null or names this realm's
// Object.prototype. In the latter case its current shape also proves
// that the chain still ends at null. Other chains need Ray's full walk.
// Keep r8 and r9 for the entry and the receiver.
Glint.GuardAbsentChain(mut self, miss: Label) {
    self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxRealm)))
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rcx, Trunc[i32](layout.RealmProtoVersion)))
    self.code.enc.AluRM(AluOp.Cmp, Width.W64, Gpr.Rax, Mem.Plus(Gpr.R8, PropVersion))
    self.Jcc(Cond.Ne, miss)
    direct := self.NewLabel()
    ready := self.NewLabel()
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropChainLen), 0)
    self.Jcc(Cond.E, direct)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropChainLen), 1)
    self.Jcc(Cond.Ne, miss)
    self.code.enc.AluMI(AluOp.Cmp, Width.W16, Mem.Plus(Gpr.R8, PropIntrinsic), PropObjectProto)
    self.Jcc(Cond.Ne, miss)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rcx, ObjectProtoOff))
    self.GuardObjectCagePtr(Gpr.R10, Gpr.Rax, Gpr.Rcx, miss)
    self.code.enc.MovRM(Width.W32, Gpr.Rax, Mem.Plus(Gpr.R10, Trunc[i32](layout.ObjShapeId)))
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rax, Mem.Plus(Gpr.R8, PropFirstShape))
    self.Jcc(Cond.Ne, miss)
    self.Jmp(ready)
    self.Bind(direct)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxShapeTable)))
    self.code.enc.TestRR(Width.W64, Gpr.Rax, Gpr.Rax)
    self.Jcc(Cond.E, miss)
    self.code.enc.AluRI(AluOp.And, Width.W32, Gpr.Rdx, GlintShapeIndexMask)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, Gpr.Rdx, GlintShapeSlotShift)
    self.code.enc.MovAbs(Gpr.Rcx, Trunc[i64](realm.ProtoNull))
    self.code.enc.AluRM(AluOp.Cmp, Width.W64, Gpr.Rcx, Mem.Indexed(Gpr.Rax, Gpr.Rdx, Scale.S1, ShapePrototype))
    self.Jcc(Cond.Ne, miss)
    self.Bind(ready)
}

// A transition remembers the original receiver in r11. The destination
// can be a different object when the property uses overflow storage.
Glint.AddProperty(mut self, inline_slot: Label, overflow: Label, miss: Label) {
    self.code.enc.TestMI(Width.W32, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxFlags)), Trunc[i32](cx.FlagTrackSlack))
    self.Jcc(Cond.Ne, miss)
    self.code.enc.TestMI(Width.W32, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxStress)), Trunc[i32](shape.StressShapes))
    self.Jcc(Cond.Ne, miss)
    self.code.enc.AluMI(AluOp.Cmp, Width.W32, Mem.Plus(Gpr.R8, PropTarget), 0)
    self.Jcc(Cond.E, miss)
    self.GuardAbsentChain(miss)
    self.code.enc.MovRR(Width.W64, Gpr.R11, Gpr.R9)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropKind), i32(ic.PropKindAddInline))
    self.Jcc(Cond.E, inline_slot)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropKind), i32(ic.PropKindAddOverflow))
    self.Jcc(Cond.E, overflow)
    self.Jmp(miss)
}

// Converge own and inherited data reads on the same slot computation.
Glint.NamedSlot(mut self, store: bool, computed: bool, miss: Label) {
    inline_slot := self.NewLabel()
    overflow := self.NewLabel()
    done := self.NewLabel()
    if store {
        if computed { self.code.enc.AluRR(AluOp.Xor, Width.W32, Gpr.R11, Gpr.R11) }
        self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropWritable), 1)
        self.Jcc(Cond.Ne, miss)
    }
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropKind), i32(ic.PropKindOwnInline))
    self.Jcc(Cond.E, inline_slot)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropKind), i32(ic.PropKindOwnOverflow))
    self.Jcc(Cond.E, overflow)
    if store {
        if computed {
            self.AddProperty(inline_slot, overflow, miss)
        } else {
            // SetNamed already has compiler feedback for transitions in
            // Helios. Keep Glint's statically named sites small.
            self.Jmp(miss)
        }
    } else {
        self.NamedHolder(miss)
        self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropKind), i32(ic.PropKindProtoInline))
        self.Jcc(Cond.E, inline_slot)
        self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropKind), i32(ic.PropKindProtoOverflow))
        self.Jcc(Cond.Ne, miss)
    }
    self.Bind(overflow)
    self.NamedOverflow(miss)
    self.Jmp(done)
    self.Bind(inline_slot)
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R8, PropByteOff))
    self.Bind(done)
}

/// Read a data slot from a checked receiver or its immediate prototype.
/// An accessor or exotic operation leaves the original registers intact.
export Glint.GetNamed(mut self, fn_index: u32, op: u16, ops: &Operands) {
    if fn_index == 0 || ops.ic_site.IsNone() {
        _ = self.CallGeneric(op, ops)
        return
    }
    d := self.Defer(op, ops)
    dst := ops.cell[0]
    recv := ops.cell[1]
    if ops.string_length {
        self.StringLength(dst, recv, d)
    }
    self.ReadNamedSlot(fn_index, ops, none, d.entry)
    self.Bind(d.resume)
}

Glint.ReadNamedSlot(mut self, fn_index: u32, ops: &Operands, key: ?i32, miss: Label) {
    recv := ops.cell[1]
    dst := ops.cell[0]
    self.NamedSite(fn_index, ops.pc, key, miss)
    ready := self.NewLabel()
    if ops.string_method {
        self.StringPrototypeSlot(recv, ready, miss)
    }
    self.NamedReceiver(recv, miss)
    self.NamedSlot(false, false, miss)
    self.Bind(ready)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Indexed(Gpr.R9, Gpr.Rdx, Scale.S1, NoDisp))
    self.StoreCell(dst, Gpr.Rax)
}

/// Store a writable data property only if the write barrier
/// would do no work. In particular, never skip an old-value log.
export Glint.SetNamed(mut self, fn_index: u32, op: u16, ops: &Operands) {
    if fn_index == 0 || ops.ic_site.IsNone() {
        _ = self.CallGeneric(op, ops)
        return
    }
    d := self.Defer(op, ops)
    self.WriteNamedSlot(fn_index, ops, none, d.entry)
    self.Bind(d.resume)
}

Glint.WriteNamedSlot(mut self, fn_index: u32, ops: &Operands, key: ?i32, miss: Label) {
    self.NamedSite(fn_index, ops.pc, key, miss)
    self.NamedReceiver(ops.cell[0], miss)
    self.NamedSlot(true, key.IsSome(), miss)
    src := ops.cell[2]
    self.LoadCell(Gpr.Rax, src)
    self.GuardPreStoreBarrier(Gpr.R9, Gpr.Rax, Gpr.R10, miss)
    self.code.enc.MovMR(Width.W64, Mem.Indexed(Gpr.R9, Gpr.Rdx, Scale.S1, NoDisp), Gpr.Rax)
    if key.IsNone() { return }
    // No exits between the value and shape stores. On x64 the latter
    // publishes the initialized slot with release ordering.
    done := self.NewLabel()
    self.code.enc.TestRR(Width.W64, Gpr.R11, Gpr.R11)
    self.code.enc.JccShort(Cond.E, done)
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R8, PropTarget))
    self.code.enc.MovMR(Width.W32, Mem.Plus(Gpr.R11, Trunc[i32](layout.ObjShapeId)), Gpr.Rdx)
    self.Bind(done)
}

// The target index comes from a monomorphic call sample and the live
// native registry. Match the closure again after evaluating arguments.
// Own-key feedback lives at PC zero of that native function. A regular
// property arm cannot answer a presence check or vice versa.
Glint.HasOwn(mut self, builtin: u32, dst: i32, obj: i32, key: i32, d: Deferred) {
    other := self.NewLabel()
    present := self.NewLabel()
    save := self.NewLabel()
    self.code.enc.AluRImm32(masm_x64.RelocKind.Imm32Function, AluOp.Cmp, Width.W32, Gpr.Rdx, Trunc[i32](builtin))
    self.Jcc(Cond.Ne, other)
    self.TestCellHigh(key, word.HiString, d.entry)
    self.NamedSite(builtin, 0, some(key), d.entry)
    self.NamedReceiver(obj, d.entry)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropKind), i32(ic.PropKindOwnPresent))
    self.Jcc(Cond.E, present)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropKind), i32(ic.PropKindOwnMissing))
    self.Jcc(Cond.Ne, d.entry)
    self.code.enc.MovAbs(Gpr.Rax, GlintFalseBits)
    self.Jmp(save)
    self.Bind(present)
    self.code.enc.MovAbs(Gpr.Rax, GlintTrueBits)
    self.Bind(save)
    self.StoreCell(dst, Gpr.Rax)
    self.Jmp(d.resume)
    self.Bind(other)
}

/// A non-index atom can use the ordinary data slot guards. Integer keys,
/// fresh strings, symbols and coercions still enter the keyed handler.
export Glint.ComputedProperty(mut self, op: u16, ops: &Operands, write: bool) {
    if ops.fn_index == 0 || ops.ic_site.IsNone() {
        _ = self.CallGeneric(op, ops)
        return
    }
    d := self.Defer(op, ops)
    key := if write { ops.cell[1] } else { ops.cell[2] }
    self.TestCellHigh(key, word.HiString, d.entry)
    if write {
        self.WriteNamedSlot(ops.fn_index, ops, some(key), d.entry)
    } else {
        self.ReadNamedSlot(ops.fn_index, ops, some(key), d.entry)
    }
    self.Bind(d.resume)
}
