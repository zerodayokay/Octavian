// The post-allocation rows of the IR verifier's release subset (engine docs 7.1; , (2), the fan-out's
// R8: one row for both allocators) over a `helios_ir.MachFunc` and its `helios_ir.MachAlloc`, and the test-only
// allocation checker the allocators' tests and reviews run (fan-out section 4).
//
// J26 (5.9, CT3.2, CT3.3): no `Addr` value is live across a safepoint, every reference live across one is in a slot
// its stack map names with the right tagged-or-index bit, and the map names nothing else.
// J29 (5.12, CT2.4, J18): no reference is in a register across a may-collect call, no value is in a register the
// instruction clobbers, no allocatable register carries a value across a JS call, and only a C-ABI callee-saved
// one carries a value across a shim call.
//
// "Live across instruction i" is computed here, not taken from the allocator: the vregs live after i that i does
// not define, i's early defs live after it (written before its call or clobbers), and i's late uses (a lazy exit's
// frame-state values, read after the call returns). Their location across i is the allocation's range at `2i + 1`.
// Liveness is one backward dataflow over dense bitsets, O((blocks + edges) x vregs / 64) per iteration, then one
// backward walk per block. A JS call is a safepoint whatever its flags say (CT3.1).
//
// Each row returns its first finding, so a test can tell which fired; `VerifyAlloc` runs both over one liveness and
// turns a finding into `CompileError.Verify`.

import helios_ir
import layout

/// What a post-allocation finding is about.
export enum AllocRow: u8 {
    /// J26: an `Addr` value is live across a safepoint.
    J26Addr
    /// J26: a reference live across a safepoint is not in a slot its stack map names with the right bit.
    J26Map
    /// J26: a safepoint's stack map names a slot that holds no reference live across it.
    J26MapExtra
    /// J29: a reference is in a register across a safepoint.
    J29Ref
    /// J29: a value is in a register the instruction clobbers.
    J29Clobber
    /// J29: a value is in a register a call does not preserve (any allocatable one for a JS call, one the C ABI
    /// does not save for a shim call; any XMM register for a `Vec`, since `vzeroupper` precedes every call, 6.10).
    J29Call
    /// J29: a value live across an instruction that calls or clobbers has no location there, so nothing shows it
    /// survives (only a rematerializable constant may have none).
    J29Lost
}

// True for an instruction a collection may happen at: a safepoint, or a JS call, which always is one (CT3.1).
AllocIsSafepoint(flags: u16): bool {
    return (flags & (helios_ir.InstSafepoint | helios_ir.InstCallJs)) != 0
}

// True for an instruction that makes a call (a JS or shim call, a safepoint's slow path, or a clobber of XMM
// registers): no `Vec` survives it in a register (`vzeroupper` precedes every call, 6.10; Win64 keeps only the low
// 128 bits of xmm6-15).
AllocCallLike(ins: &helios_ir.MachInst): bool {
    calls := helios_ir.InstCallJs | helios_ir.InstCallShim | helios_ir.InstSafepoint
    return (ins.flags & calls) != 0 || !ins.clobbers.Xmms().IsEmpty()
}

// The lowest spill slot of `alloc`'s frame (`SlotFirstSpill` down to it; above `SlotFirstSpill` when there is none).
AllocSpillLow(alloc: &helios_ir.MachAlloc): i64 {
    return i64(helios_ir.SlotFirstSpill) - i64(alloc.FrameSlots()) + 1
}

// True when slot `at` is one of `alloc`'s spill slots.
AllocIsSpill(alloc: &helios_ir.MachAlloc, at: i32): bool {
    return i64(at) >= AllocSpillLow(alloc) && at <= helios_ir.SlotFirstSpill
}

/// One finding of the post-allocation rows: the row, the instruction and the vreg it is about.
export struct AllocFinding {
    /// The row that failed.
    export row: AllocRow
    /// The instruction.
    export inst: u32
    /// The vreg, or `helios_ir.NoVreg`.
    export vreg: helios_ir.Vreg
}

// A finding.
AllocAt(row: AllocRow, i: u32, v: helios_ir.Vreg): ?AllocFinding {
    return some(AllocFinding(row: row, inst: i, vreg: v))
}

// The error an exhausted arena becomes.
AllocOom(): layout.CompileError {
    return helios_ir.LimitError()
}

/// Liveness of a machine function's vregs at block boundaries (dense bitsets, `words` u64 per block).
export view struct AllocLive {
    words: int
    live_out: mut []u64
    // Scratch for the per-instruction walk.
    cur: mut []u64
}

/// Computes `f`'s live-out sets, in `a`. A block's parameters are defined at its entry; an edge's arguments are used
/// at the end of its source. Iterates to a fixed point in reverse block order.
export AllocLive.Build(f: &helios_ir.MachFunc, a: &Arena): layout.CompileError!AllocLive from a {
    nb := f.BlockCount()
    w := (f.VregCount() + 63) / 64
    var used := a.Slice[u64](nb * w) else { fail AllocOom() }
    var kill := a.Slice[u64](nb * w) else { fail AllocOom() }
    var live_in := a.Slice[u64](nb * w) else { fail AllocOom() }
    var live_out := a.Slice[u64](nb * w) else { fail AllocOom() }
    for bi in 0..nb {
        AllocLocalSets(f, Trunc[u32](bi), used, kill, bi * w)
    }
    var changed := true
    for changed {
        changed = false
        var bi := nb
        for bi > 0 {
            bi -= 1
            b := Trunc[u32](bi)
            o := bi * w
            blk := f.BlockAt(b)
            for k in 0..int(blk.nsuccs) {
                e := blk.succs_at + Trunc[u32](k)
                t := int(f.EdgeAt(e).to)
                for x in 0..w {
                    if (live_in[t * w + x] | live_out[o + x]) != live_out[o + x] {
                        live_out[o + x] |= live_in[t * w + x]
                        changed = true
                    }
                }
                for v in f.EdgeArgs(e) {
                    if !f.VregAt(v).virtual && !AllocHas(live_out[..], o, v) {
                        AllocSet(live_out, o, v)
                        changed = true
                    }
                }
            }
            for x in 0..w {
                live_in[o + x] = used[o + x] | (live_out[o + x] & ~kill[o + x])
            }
        }
    }
    var cur := a.Slice[u64](w) else { fail AllocOom() }
    return AllocLive(words: w, live_out: live_out, cur: cur)
}

// Block `b`'s upward-exposed uses (`used`) and defs (`kill`, its parameters included).
AllocLocalSets(f: &helios_ir.MachFunc, b: u32, used: mut []u64, kill: mut []u64, at: int) {
    for p in f.Params(b) {
        if !f.VregAt(p).virtual {
            AllocSet(kill, at, p)
        }
    }
    blk := f.BlockAt(b)
    for ii in 0..int(blk.ninsts) {
        i := blk.insts_at + Trunc[u32](ii)
        for o in f.Operands(i) {
            if o.kind != helios_ir.OperandKind.Def && !f.VregAt(o.vreg).virtual && !AllocHas(kill[..], at, o.vreg) {
                AllocSet(used, at, o.vreg)
            }
        }
        for o in f.Operands(i) {
            if o.kind != helios_ir.OperandKind.Use && !f.VregAt(o.vreg).virtual {
                AllocSet(kill, at, o.vreg)
            }
        }
    }
}

// True when bit `v` of the set starting at word `at` is set.
AllocHas(set: []u64, at: int, v: helios_ir.Vreg): bool {
    return (set[at + int(v >> 6)] & (u64(1) << u64(v & 63))) != 0
}

// Sets bit `v` of the set starting at word `at`.
AllocSet(set: mut []u64, at: int, v: helios_ir.Vreg) {
    set[at + int(v >> 6)] |= u64(1) << u64(v & 63)
}

/// `EachCrossing`'s mask bit that also visits every instruction with a non-empty clobber set.
export const AllocVisitClobbers: u16 = 0x8000

/// Calls `visit(i, v)` for every vreg `v` live across instruction `i` (see the file comment), for every instruction
/// whose flags meet `mask` (and, with `AllocVisitClobbers` in `mask`, every instruction that clobbers a register),
/// block by block, each block's instructions last to first. Stops at the first `visit` that returns a finding.
export AllocLive.EachCrossing(mut self, f: &helios_ir.MachFunc, mask: u16, const visit: fn(i: u32, v: helios_ir.Vreg): ?AllocFinding): ?AllocFinding {
    w := self.words
    for bi in 0..f.BlockCount() {
        b := Trunc[u32](bi)
        for x in 0..w {
            self.cur[x] = self.live_out[bi * w + x]
        }
        blk := f.BlockAt(b)
        var ii := int(blk.ninsts)
        for ii > 0 {
            ii -= 1
            i := blk.insts_at + Trunc[u32](ii)
            ops := f.Operands(i)
            ins := f.InstAt(i)
            visited := (ins.flags & mask) != 0 || ((mask & AllocVisitClobbers) != 0 && !ins.clobbers.IsEmpty())
            if visited {
                // Keep early defs that are live after i. Late defs cannot cross the call or clobber.
                for o in ops {
                    if o.kind != helios_ir.OperandKind.Use && (o.kind != helios_ir.OperandKind.Def || o.pos != helios_ir.OperandPos.Early) {
                        self.cur[int(o.vreg >> 6)] &= ~(u64(1) << u64(o.vreg & 63))
                    }
                }
                // Visit each value once, even when more than one exit recipe names the same late use.
                for o in ops {
                    if o.kind != helios_ir.OperandKind.Def && o.pos == helios_ir.OperandPos.Late && !f.VregAt(o.vreg).virtual {
                        self.cur[int(o.vreg >> 6)] |= u64(1) << u64(o.vreg & 63)
                    }
                }
                for x in 0..w {
                    var word := self.cur[x]
                    for word != 0 {
                        bit := AllocLowBit(word)
                        word &= word - 1
                        if found := visit(i, Trunc[u32](x * 64 + bit)) {
                            return some(found)
                        }
                    }
                }
            }
            for o in ops {
                if o.kind != helios_ir.OperandKind.Use {
                    self.cur[int(o.vreg >> 6)] &= ~(u64(1) << u64(o.vreg & 63))
                }
            }
            for o in ops {
                if o.kind != helios_ir.OperandKind.Def && !f.VregAt(o.vreg).virtual {
                    self.cur[int(o.vreg >> 6)] |= u64(1) << u64(o.vreg & 63)
                }
            }
        }
    }
    return none
}

// The index of the lowest set bit of a nonzero word.
AllocLowBit(word: u64): int {
    var n := 0
    var x := word
    if (x & 0xFFFF_FFFF) == 0 {
        n += 32
        x >>= 32
    }
    if (x & 0xFFFF) == 0 {
        n += 16
        x >>= 16
    }
    if (x & 0xFF) == 0 {
        n += 8
        x >>= 8
    }
    if (x & 0xF) == 0 {
        n += 4
        x >>= 4
    }
    if (x & 0x3) == 0 {
        n += 2
        x >>= 2
    }
    if (x & 0x1) == 0 {
        n += 1
    }
    return n
}

/// Runs J26's and J29's rows over `f` and `alloc` and fails with `CompileError.Verify` at the first finding (the
/// release subset's post-allocation part, 7.1). Scratch memory comes from `a`.
export VerifyAlloc(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, a: &Arena): layout.CompileError!void {
    x := try AllocFirstFinding(f, alloc, a)
    if x.IsSome() {
        fail layout.CompileError.Verify()
    }
}

/// The first finding of J26's row, then J29's, or none. Builds the liveness once for both.
export AllocFirstFinding(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, a: &Arena): layout.CompileError!?AllocFinding {
    var live := try AllocLive.Build(f, a)
    if x := try AllocJ26(f, alloc, mut live, a) {
        return some(x)
    }
    return AllocJ29(f, alloc, mut live)
}

/// J26's post-allocation row (see the file comment). Allocates the liveness and one instruction-sized count in `a`.
export CheckJ26(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, a: &Arena): layout.CompileError!?AllocFinding {
    var live := try AllocLive.Build(f, a)
    return try AllocJ26(f, alloc, mut live, a)
}

// J26 over a built liveness. A map entry must name a spill slot of the frame (the collector rewrites what it names),
// or be 5.13's tagged closure slot `[rbp-24]`, which every map may name with no vreg there; every other entry must
// hold a reference crossing the safepoint.
AllocJ26(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, live: mut AllocLive, a: &Arena): layout.CompileError!?AllocFinding {
    // matched[i]: the references crossing safepoint i found in its map outside the closure slot.
    var matched := a.Slice[u32](f.InstCount()) else { fail AllocOom() }
    if x := live.EachCrossing(f, helios_ir.InstSafepoint | helios_ir.InstCallJs, fn(i: u32, v: helios_ir.Vreg): ?AllocFinding {
        r := AllocJ26Value(f, alloc, i, v)
        loc := alloc.LocationAt(v, helios_ir.PointAfter(i))
        if r.IsNone() && f.VregAt(v).rep.IsReference() && loc.kind == helios_ir.LocKind.Slot && loc.at != helios_ir.SlotClosure {
            matched[int(i)] += 1
        }
        return r
    }) {
        return some(x)
    }
    for ii in 0..f.InstCount() {
        i := Trunc[u32](ii)
        var named := 0
        for s in alloc.StackMap(i) {
            if s.slot == helios_ir.SlotClosure && !s.index {
                continue
            }
            if !AllocIsSpill(alloc, s.slot) {
                return AllocAt(AllocRow.J26MapExtra, i, helios_ir.NoVreg)
            }
            named += 1
        }
        if named > int(matched[ii]) {
            return AllocAt(AllocRow.J26MapExtra, i, helios_ir.NoVreg)
        }
    }
    return none
}

// J26 for one value `v` live across safepoint `i`.
AllocJ26Value(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, i: u32, v: helios_ir.Vreg): ?AllocFinding {
    vr := f.VregAt(v)
    if vr.virtual {
        return none
    }
    if vr.rep == helios_ir.Rep.Addr {
        return AllocAt(AllocRow.J26Addr, i, v)
    }
    if !vr.rep.IsReference() {
        return none
    }
    loc := alloc.LocationAt(v, helios_ir.PointAfter(i))
    // A constant the allocator rematerializes (no location across the safepoint, or its constant) is in no slot and
    // needs no map entry: its uses read the constant (6.12 step 5).
    if vr.konst != helios_ir.NoConst && (loc.IsNone() || loc.kind == helios_ir.LocKind.Const) {
        return none
    }
    if loc.kind != helios_ir.LocKind.Slot {
        return AllocAt(AllocRow.J26Map, i, v)
    }
    index := vr.rep == helios_ir.Rep.Index32
    for s in alloc.StackMap(i) {
        if s.slot == loc.at && s.index == index {
            return none
        }
    }
    return AllocAt(AllocRow.J26Map, i, v)
}

/// J29's row (see the file comment). Allocates the liveness in `a`.
export CheckJ29(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, a: &Arena): layout.CompileError!?AllocFinding {
    var live := try AllocLive.Build(f, a)
    return AllocJ29(f, alloc, mut live)
}

// J29 over a built liveness.
AllocJ29(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, live: mut AllocLive): ?AllocFinding {
    abi := f.Abi()
    mask := helios_ir.InstSafepoint | helios_ir.InstCallJs | helios_ir.InstCallShim | AllocVisitClobbers
    return live.EachCrossing(f, mask, fn(i: u32, v: helios_ir.Vreg): ?AllocFinding {
        ins := f.InstAt(i)
        vr := f.VregAt(v)
        if vr.virtual {
            return none
        }
        loc := alloc.LocationAt(v, helios_ir.PointAfter(i))
        regs := loc.Regs()
        if regs.IsEmpty() {
            if loc.IsNone() && vr.konst == helios_ir.NoConst {
                return AllocAt(AllocRow.J29Lost, i, v)
            }
            return none
        }
        if AllocIsSafepoint(ins.flags) && vr.rep.IsReference() {
            return AllocAt(AllocRow.J29Ref, i, v)
        }
        if !regs.Intersect(ins.clobbers).IsEmpty() {
            return AllocAt(AllocRow.J29Clobber, i, v)
        }
        if vr.rep == helios_ir.Rep.Vec && AllocCallLike(ins) {
            return AllocAt(AllocRow.J29Call, i, v)
        }
        if (ins.flags & helios_ir.InstCallJs) != 0 && !regs.Intersect(helios_ir.JsCallClobbers()).IsEmpty() {
            return AllocAt(AllocRow.J29Call, i, v)
        }
        if (ins.flags & helios_ir.InstCallShim) != 0 && !regs.Intersect(helios_ir.ShimCallClobbers(abi)).IsEmpty() {
            return AllocAt(AllocRow.J29Call, i, v)
        }
        return none
    })
}

// ---- The allocation checker (test-only) ----
//
// An abstract interpretation of the allocated function, after regalloc2's checker: the state maps every register and
// slot to the vreg whose value it holds (or a constant's, or nothing); moves copy entries (only a move of the value's
// own representation carries it), defs write them, clobbers and calls erase them, a call erases every `Vec` in an XMM
// register, and a safepoint (a JS call included) models a moving collection: it erases every `Addr` and every
// reference not in a slot its stack map names. Each use must read its own vreg's value from its operand's location,
// whatever path reached it, so a block's entry state is the meet of its predecessors' (an entry survives only where
// every predecessor agrees), iterated to a fixed point; since entries only ever fall to "nothing", a failure seen
// before the fixed point is a real one. A value from an earlier loop iteration cannot pass for the current one: on
// the first entry into the loop no copy of it exists, so the meet at the header erases every stale copy.
//
// Order within an instruction: early uses are read; early defs are written; the collection and the clobbers happen;
// late uses are read (a lazy exit reads its frame-state values after the call), and must still hold after the late
// defs are written. It also checks each operand's location against its constraint and the allocation's ranges, that
// an early def shares no location with a use, that no location names a pinned register (rsp, rbp, r14, r15) and only
// moves name the scratch registers (r11, xmm15), that every slot written is a spill slot of the frame (reads may also
// name the closure slot and incoming arguments, `[rbp+16]` up), that an edge with moves is not critical, and every
// edge's arguments against the target's parameters. Only tests and the allocators' reviews run it; the shipping
// engine runs the rows above.

/// What the allocation checker found wrong.
export enum AllocCheckKind: u8 {
    /// An operand has no location, or one its constraint or class forbids.
    Constraint
    /// A use reads a location that does not hold its vreg's value on every path to it, through every move.
    WrongValue
    /// An edge's argument is not where the target's parameter lives on entry.
    Param
    /// An operand's location is not the one the allocation's ranges give its vreg at that point.
    Range
}

/// One checker finding: the kind, the instruction (for `Param`, the target's first) and the vreg.
export struct AllocCheckFinding {
    /// What is wrong.
    export kind: AllocCheckKind
    /// The instruction.
    export inst: u32
    /// The vreg.
    export vreg: helios_ir.Vreg
}

// A state entry holding no value.
const AllocUnknown: u32 = 0xFFFF_FFFF
// The tag of a state entry holding constant k (`AllocConstTag | k`).
const AllocConstTag: u32 = 0x8000_0000

// The checker's location numbering: registers 0..31, then each slot offset from `lo` up.
struct AllocLocs {
    lo: i32
    count: int
}

// The state index of `loc` (a register or a slot), or -1.
AllocLocs.Index(&self, loc: helios_ir.Location): int {
    return match loc.kind {
        .Gpr { int(loc.reg & 15) }
        .Xmm { 16 + int(loc.reg & 15) }
        .Slot { 32 + int(loc.at) - int(self.lo) }
        _ { -1 }
    }
}

// The slot bounds [lo, hi] widened to cover `loc` when it is a slot.
struct AllocSpan {
    lo: i32
    hi: i32
}

// `s` widened to cover `loc`.
AllocWiden(s: AllocSpan, loc: helios_ir.Location): AllocSpan {
    if loc.kind != helios_ir.LocKind.Slot {
        return s
    }
    return AllocSpan(lo: if loc.at < s.lo { loc.at } else { s.lo }, hi: if loc.at > s.hi { loc.at } else { s.hi })
}

// The slot range every location of the allocation lies in.
AllocBounds(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc): layout.CompileError!AllocLocs {
    var s := AllocSpan(lo: 0, hi: 0)
    for ii in 0..f.InstCount() {
        i := Trunc[u32](ii)
        for k in 0..int(f.InstAt(i).nops) {
            s = AllocWiden(s, alloc.OperandLoc(f, i, k))
        }
        for m in alloc.MovesAt(helios_ir.PointBefore(i)) {
            s = AllocWiden(AllocWiden(s, m.src), m.dst)
        }
        for m in alloc.MovesAt(helios_ir.PointAfter(i)) {
            s = AllocWiden(AllocWiden(s, m.src), m.dst)
        }
    }
    for e in 0..f.EdgeCount() {
        for m in alloc.EdgeMoves(Trunc[u32](e)) {
            s = AllocWiden(AllocWiden(s, m.src), m.dst)
        }
    }
    for v in 0..f.VregCount() {
        for r in alloc.RangesOf(Trunc[u32](v)) {
            s = AllocWiden(s, r.loc)
        }
    }
    // Frame locations are encoded as signed byte displacements from rbp.
    if int(s.lo) * 8 < -2147483648 || int(s.hi) * 8 > 2147483647 {
        fail layout.CompileError.Internal()
    }
    return AllocLocs(lo: s.lo, count: 32 + int(s.hi) - int(s.lo) + 1)
}

// The checker's state over one function: the current block's state and an edge's.
view struct AllocChecker {
    f: &helios_ir.MachFunc
    alloc: &helios_ir.MachAlloc
    locs: AllocLocs
    cur: mut []u32
    edge: mut []u32
}

// A finding.
AllocCheckAt(kind: AllocCheckKind, i: u32, v: helios_ir.Vreg): ?AllocCheckFinding {
    return some(AllocCheckFinding(kind: kind, inst: i, vreg: v))
}

// True when `loc` may be read (`write` false) or written: never a pinned register or a register number past 15; a
// scratch register only when `scratch` (a move); a slot written only when it is a spill slot of the frame, read also
// when it is the closure slot or an incoming argument (`[rbp+16]` up; slot 0 is the saved `rbp`, 1 the return
// address, -1 the descriptor, -2 the Lumen frame offset).
AllocChecker.LocOk(&self, loc: helios_ir.Location, write: bool, scratch: bool, rep: helios_ir.Rep): bool {
    if rep == helios_ir.Rep.Vec && loc.kind == helios_ir.LocKind.Slot {
        // (15): the vector names the lower of two aligned, allocated spill slots.
        return loc.at % 2 == 0 && AllocIsSpill(self.alloc, loc.at) && AllocIsSpill(self.alloc, loc.at + 1)
    }
    return match loc.kind {
        .Gpr { rep != helios_ir.Rep.Vec && loc.reg < 16 && !helios_ir.PinnedRegs().HasGpr(loc.Gpr()) && (scratch || loc.Gpr() != helios_ir.Gpr.R11) }
        .Xmm { loc.reg < 16 && (scratch || loc.reg != helios_ir.XmmScratch) }
        .Slot { AllocIsSpill(self.alloc, loc.at) || (!write && (loc.at == helios_ir.SlotClosure || loc.at >= 2)) }
        .Const { !write }
        .None { true }
    }
}

// The first location the allocation names that `LocOk` refuses: in a range (read), a move's source (read) or
// destination (written, and a register or a slot), on a point or an edge.
AllocChecker.CheckLocations(&self): ?AllocCheckFinding {
    for vi in 0..self.f.VregCount() {
        v := Trunc[u32](vi)
        for r in self.alloc.RangesOf(v) {
            if !self.LocOk(r.loc, false, false, self.f.VregAt(v).rep) {
                return AllocCheckAt(AllocCheckKind.Range, helios_ir.PointInst(r.from), v)
            }
        }
    }
    for ii in 0..self.f.InstCount() {
        i := Trunc[u32](ii)
        for p in [helios_ir.PointBefore(i), helios_ir.PointAfter(i)] {
            if !self.MovesOk(self.alloc.MovesAt(p)) {
                return AllocCheckAt(AllocCheckKind.Constraint, i, helios_ir.NoVreg)
            }
        }
    }
    for ei in 0..self.f.EdgeCount() {
        e := Trunc[u32](ei)
        if !self.MovesOk(self.alloc.EdgeMoves(e)) {
            return AllocCheckAt(AllocCheckKind.Constraint, self.f.BlockAt(self.f.EdgeAt(e).to).insts_at, helios_ir.NoVreg)
        }
    }
    return none
}

// True when every move of a run reads and writes places it may.
AllocChecker.MovesOk(&self, moves: []helios_ir.MachMove): bool {
    for m in moves {
        if m.src.IsNone() || !(m.dst.IsReg() || m.dst.kind == helios_ir.LocKind.Slot) || !self.LocOk(m.src, false, true, m.rep) || !self.LocOk(m.dst, true, true, m.rep) {
            return false
        }
    }
    return true
}

/// Runs the allocation checker over `f` and `alloc` (see above) and returns its first finding, or none when every
/// use reads its definition's value through every move. Scratch memory comes from `a`: one state per block.
/// Test-only.
export AllocCheck(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, a: &Arena): layout.CompileError!?AllocCheckFinding {
    locs := try AllocBounds(f, alloc)
    n := locs.count
    nb := f.BlockCount()
    if nb == 0 {
        return none
    }
    var ins := a.Slice[u32](nb * n) else { fail AllocOom() }
    for x in 0..ins.Len() {
        ins[x] = AllocUnknown
    }
    var seen := a.Slice[bool](nb) else { fail AllocOom() }
    var cur := a.Slice[u32](n) else { fail AllocOom() }
    var edge := a.Slice[u32](n) else { fail AllocOom() }
    var c := AllocChecker(f: f, alloc: alloc, locs: locs, cur: cur, edge: edge)
    if x := c.CheckLocations() {
        return some(x)
    }
    // The entry block's parameters hold on entry where their ranges start.
    first := f.BlockAt(0).insts_at
    for p in f.Params(0) {
        loc := alloc.LocationAt(p, helios_ir.PointBefore(first))
        AllocPut(mut ins[..], locs.Index(loc), loc, f.VregAt(p).rep, p)
    }
    seen[0] = true
    var changed := true
    for changed {
        changed = false
        for bi in 0..nb {
            if !seen[bi] {
                continue
            }
            for x in 0..n {
                c.cur[x] = ins[bi * n + x]
            }
            b := Trunc[u32](bi)
            if found := c.RunBlock(b) {
                return some(found)
            }
            blk := f.BlockAt(b)
            for k in 0..int(blk.nsuccs) {
                e := blk.succs_at + Trunc[u32](k)
                if found := c.RunEdge(e) {
                    return some(found)
                }
                t := int(f.EdgeAt(e).to)
                if !seen[t] {
                    seen[t] = true
                    changed = true
                    for x in 0..n {
                        ins[t * n + x] = c.edge[x]
                    }
                    continue
                }
                for x in 0..n {
                    if ins[t * n + x] != c.edge[x] && ins[t * n + x] != AllocUnknown {
                        ins[t * n + x] = AllocUnknown
                        changed = true
                    }
                }
            }
        }
    }
    return none
}

// True when state entry `tok` at `loc` holds `v`'s value (a constant location holds it when `v` is that constant).
AllocChecker.Holds(&self, tok: u32, loc: helios_ir.Location, v: helios_ir.Vreg): bool {
    k := self.f.VregAt(v).konst
    if loc.kind == helios_ir.LocKind.Const {
        return k != helios_ir.NoConst && k == Trunc[u32](i64(loc.at))
    }
    return tok == v || (k != helios_ir.NoConst && tok == (AllocConstTag | k))
}

// The entry at `loc`: both cells of a vector slot must still hold its token.
AllocChecker.TokenAt(&self, loc: helios_ir.Location, state: []u32): u32 {
    x := self.locs.Index(loc)
    if x < 0 {
        return AllocUnknown
    }
    tok := state[x]
    if loc.kind == helios_ir.LocKind.Slot && (self.TokRep(tok) else { helios_ir.Rep.None }) == helios_ir.Rep.Vec {
        if loc.at % 2 != 0 || x + 1 >= state.Len() || state[x + 1] != tok {
            return AllocUnknown
        }
    }
    return tok
}

// Writes or invalidates a token at its location, including the upper spill slot of a vector.
AllocPut(state: mut []u32, x: int, loc: helios_ir.Location, rep: helios_ir.Rep, tok: u32) {
    if x >= 0 {
        state[x] = tok
        if loc.kind == helios_ir.LocKind.Slot && rep == helios_ir.Rep.Vec {
            state[x + 1] = tok
        }
    }
}

// The representation of the value state entry `tok` holds, or none for no value (a constant's is its entry's).
AllocChecker.TokRep(&self, tok: u32): ?helios_ir.Rep {
    if tok == AllocUnknown {
        return none
    }
    if (tok & AllocConstTag) != 0 {
        k := tok & ~AllocConstTag
        if int(k) >= self.f.ConstCount() {
            return none
        }
        return some(self.f.ConstAt(k).rep)
    }
    return some(self.f.VregAt(tok).rep)
}

// Applies a sequenced move run to the current state (`on_edge` false) or the edge state. A move carries its value
// only in the value's own representation: a narrower one would truncate it (a `Tagged` word moved by 32 bits), a
// wider one read garbage (an `Index32` slot read by 64 bits).
AllocChecker.Moves(mut self, moves: []helios_ir.MachMove, on_edge: bool) {
    if moves.Len() == 0 {
        return
    }
    // The resolver may borrow scratch within this run, not across another point or edge.
    r11 := int(u8(helios_ir.Gpr.R11))
    xmm15 := 16 + int(helios_ir.XmmScratch)
    if on_edge {
        self.edge[r11] = AllocUnknown
        self.edge[xmm15] = AllocUnknown
    } else {
        self.cur[r11] = AllocUnknown
        self.cur[xmm15] = AllocUnknown
    }
    for m in moves {
        d := self.locs.Index(m.dst)
        if d < 0 {
            continue
        }
        var tok := AllocUnknown
        if m.src.kind == helios_ir.LocKind.Const {
            tok = AllocConstTag | Trunc[u32](i64(m.src.at))
        } else {
            tok = self.TokenAt(m.src, if on_edge { self.edge[..] } else { self.cur[..] })
        }
        rep := self.TokRep(tok) else { helios_ir.Rep.None }
        if rep != m.rep {
            tok = AllocUnknown
        }
        if on_edge {
            AllocPut(mut self.edge[..], d, m.dst, m.rep, tok)
        } else {
            AllocPut(mut self.cur[..], d, m.dst, m.rep, tok)
        }
    }
}

// Writes `v` at `loc` in the current state.
AllocChecker.Write(mut self, loc: helios_ir.Location, v: helios_ir.Vreg) {
    AllocPut(mut self.cur[..], self.locs.Index(loc), loc, self.f.VregAt(v).rep, v)
}

// Erases every register of `regs` from the current state.
AllocChecker.Clobber(mut self, regs: helios_ir.RegSet) {
    for r in 0..32 {
        if (regs.bits & (u32(1) << Trunc[u32](r))) != 0 {
            self.cur[r] = AllocUnknown
        }
    }
}

// A moving collection at safepoint `i`: every reference outside the slots its stack map names (with the right bit)
// is stale, and so is every decoded address wherever it is (CT3.3).
AllocChecker.Collect(mut self, i: u32) {
    for x in 0..self.locs.count {
        tok := self.cur[x]
        if tok == AllocUnknown || (tok & AllocConstTag) != 0 {
            continue
        }
        rep := self.f.VregAt(tok).rep
        if rep == helios_ir.Rep.Addr {
            self.cur[x] = AllocUnknown
            continue
        }
        if !rep.IsReference() {
            continue
        }
        var kept := false
        if x >= 32 {
            slot := self.locs.lo + Cast[i32](Trunc[u32](x - 32))
            for s in self.alloc.StackMap(i) {
                if s.slot == slot && s.index == (rep == helios_ir.Rep.Index32) {
                    kept = true
                }
            }
        }
        if !kept {
            self.cur[x] = AllocUnknown
        }
    }
}

// True when `loc` satisfies operand `o`'s class and constraint in instruction `i`.
AllocChecker.Fits(&self, i: u32, o: helios_ir.MachOperand, loc: helios_ir.Location): bool {
    class := self.f.VregAt(o.vreg).class
    fits_class := match loc.kind {
        .None { false }
        .Gpr { class == helios_ir.RegClass.General }
        .Xmm { class == helios_ir.RegClass.Xmm }
        .Slot { true }
        .Const { o.kind == helios_ir.OperandKind.Use }
    }
    if !fits_class {
        return false
    }
    return match o.constraint {
        .Any { true }
        .Reg { loc.IsReg() }
        .Fixed { loc.Same(o.loc) }
        .Stack { loc.kind == helios_ir.LocKind.Slot }
        .Reuse { loc.IsReg() && loc.Same(self.alloc.OperandLoc(self.f, i, int(o.aux))) }
    }
}

// Runs block `b`'s instructions over the current state, checking each operand.
AllocChecker.RunBlock(mut self, b: u32): ?AllocCheckFinding {
    blk := self.f.BlockAt(b)
    for ii in 0..int(blk.ninsts) {
        i := blk.insts_at + Trunc[u32](ii)
        self.Moves(self.alloc.MovesAt(helios_ir.PointBefore(i)), false)
        if x := self.RunInst(i) {
            return some(x)
        }
        self.Moves(self.alloc.MovesAt(helios_ir.PointAfter(i)), false)
    }
    return none
}

// The constraint and range finding of instruction `i`'s operands, if any: each location fits its constraint and
// `LocOk`, is where the ranges say, and an early def shares no location with a use of another vreg.
AllocChecker.CheckOperands(&self, i: u32): ?AllocCheckFinding {
    ops := self.f.Operands(i)
    for k, o in ops {
        if self.f.VregAt(o.vreg).virtual {
            continue
        }
        loc := self.alloc.OperandLoc(self.f, i, k)
        if !self.Fits(i, o, loc) || !self.LocOk(loc, o.kind != helios_ir.OperandKind.Use, false, self.f.VregAt(o.vreg).rep) {
            return AllocCheckAt(AllocCheckKind.Constraint, i, o.vreg)
        }
        at := if o.pos == helios_ir.OperandPos.Early { helios_ir.PointBefore(i) } else { helios_ir.PointAfter(i) }
        if loc.kind != helios_ir.LocKind.Const && !self.alloc.LocationAt(o.vreg, at).Same(loc) {
            return AllocCheckAt(AllocCheckKind.Range, i, o.vreg)
        }
        if o.kind != helios_ir.OperandKind.Def || o.pos != helios_ir.OperandPos.Early {
            continue
        }
        for j, u in ops {
            if !self.f.VregAt(u.vreg).virtual && u.kind != helios_ir.OperandKind.Def && u.vreg != o.vreg && self.alloc.OperandLoc(self.f, i, j).Same(loc) {
                return AllocCheckAt(AllocCheckKind.Constraint, i, o.vreg)
            }
        }
    }
    return none
}

// The uses of instruction `i` at `pos` that do not read their value, if any.
AllocChecker.CheckUses(&self, i: u32, pos: helios_ir.OperandPos): ?AllocCheckFinding {
    for k, o in self.f.Operands(i) {
        if o.pos != pos || o.kind == helios_ir.OperandKind.Def || self.f.VregAt(o.vreg).virtual {
            continue
        }
        loc := self.alloc.OperandLoc(self.f, i, k)
        if !self.Holds(self.TokenAt(loc, self.cur[..]), loc, o.vreg) {
            return AllocCheckAt(AllocCheckKind.WrongValue, i, o.vreg)
        }
    }
    return none
}

// Writes the defs of instruction `i` that `early` selects (early defs, or late defs and use-defs).
AllocChecker.WriteDefs(mut self, i: u32, early: bool) {
    ops := self.f.Operands(i)
    for k, o in ops {
        if o.kind == helios_ir.OperandKind.Use || self.f.VregAt(o.vreg).virtual {
            continue
        }
        is_early := o.kind == helios_ir.OperandKind.Def && o.pos == helios_ir.OperandPos.Early
        if is_early == early {
            self.Write(self.alloc.OperandLoc(self.f, i, k), o.vreg)
        }
    }
}

// Erases every `Vec` held in an XMM register (a call: `vzeroupper` clears the upper halves).
AllocChecker.DropVectors(mut self) {
    for x in 16..32 {
        tok := self.cur[x]
        if tok != AllocUnknown && (tok & AllocConstTag) == 0 && self.f.VregAt(tok).rep == helios_ir.Rep.Vec {
            self.cur[x] = AllocUnknown
        }
    }
}

// Instruction `i`'s phases (see the checker's comment): operand checks, early uses, early defs, the collection, the
// call's and the instruction's clobbers, late uses, late defs, late uses again.
AllocChecker.RunInst(mut self, i: u32): ?AllocCheckFinding {
    if x := self.CheckOperands(i) {
        return some(x)
    }
    if x := self.CheckUses(i, helios_ir.OperandPos.Early) {
        return some(x)
    }
    self.WriteDefs(i, true)
    ins := self.f.InstAt(i)
    if AllocIsSafepoint(ins.flags) {
        self.Collect(i)
    }
    var clob := ins.clobbers
    if (ins.flags & helios_ir.InstCallJs) != 0 {
        clob = clob.Union(helios_ir.JsCallClobbers())
    }
    if (ins.flags & helios_ir.InstCallShim) != 0 {
        clob = clob.Union(helios_ir.ShimCallClobbers(self.f.Abi()))
    }
    self.Clobber(clob)
    if AllocCallLike(ins) {
        self.DropVectors()
    }
    if x := self.CheckUses(i, helios_ir.OperandPos.Late) {
        return some(x)
    }
    self.WriteDefs(i, false)
    return self.CheckUses(i, helios_ir.OperandPos.Late)
}

// Runs edge `e` from the current state into the edge state: its moves, then the target's parameters, each checked to
// find its argument where the parameter lives on entry, then bound there (all checked first, as the edge binds them
// at once).
AllocChecker.RunEdge(mut self, e: u32): ?AllocCheckFinding {
    for x in 0..self.locs.count {
        self.edge[x] = self.cur[x]
    }
    ed := self.f.EdgeAt(e)
    t := ed.to
    first := self.f.BlockAt(t).insts_at
    // The emitter puts an edge's moves in its source or its target, so a critical edge (5.12 step 1) has none.
    moves := self.alloc.EdgeMoves(e)
    if moves.Len() > 0 && self.f.BlockAt(ed.from).nsuccs > 1 && self.f.BlockAt(t).npreds > 1 {
        return AllocCheckAt(AllocCheckKind.Constraint, first, helios_ir.NoVreg)
    }
    self.Moves(moves, true)
    params := self.f.Params(t)
    args := self.f.EdgeArgs(e)
    for k, p in params {
        if self.f.VregAt(p).virtual {
            continue
        }
        ploc := self.alloc.LocationAt(p, helios_ir.PointBefore(first))
        if ploc.IsNone() || ploc.kind == helios_ir.LocKind.Const || !self.Holds(self.TokenAt(ploc, self.edge[..]), ploc, args[k]) {
            return AllocCheckAt(AllocCheckKind.Param, first, p)
        }
    }
    for p in params {
        if self.f.VregAt(p).virtual {
            continue
        }
        loc := self.alloc.LocationAt(p, helios_ir.PointBefore(first))
        AllocPut(mut self.edge[..], self.locs.Index(loc), loc, self.f.VregAt(p).rep, p)
    }
    return none
}
