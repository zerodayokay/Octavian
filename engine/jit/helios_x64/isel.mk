// Helios O1's instruction selection (engine docs 5.13; (2), the fan-out's R6, (4)): after linear
// scan, node by node, from the lifted form (`helios_ir.MachLift`, one instruction per placed node, vreg n = node n)
// and its allocation into the final machine form, every operand `Constraint.Fixed` at the location the allocation
// gave it, with the allocation re-pointed at the selected instructions: its ranges, moves, edge moves, stack maps,
// exits and `Remat` objects. One emitter (isel_enc.mk for the straight-line rows, HX20 for the rest) encodes it, as it
// encodes O2's form.
//
// The shape is kept: the selected form has the lifted form's blocks, block parameters and edges in the same order, and
// its vregs are the lifted vregs (so `MachVreg`'s representations and constants carry over), plus one vreg per
// scratch temporary an expansion uses (`r11` or `xmm15`, live only inside its node's instructions). A lifted
// instruction becomes zero or more selected ones, in order; the one that carries the lifted flags, clobbers, frame
// state, stack map and exit is its "main" instruction, with the frame-state values as its last operands
// (`mach_func.mk`'s invariant 7).
//
// Re-pointing. A lifted point maps to a selected one monotonically: the point before lifted instruction i to the point
// before its first selected instruction, the point after it to the point after its last; a node that selects nothing
// (a load folded into its user, a constant kept in no register) hands both its points to the next instruction. Moves
// keep their order. So the post-allocation rows (`verify_rel`) and the allocation checker run on the selected form as
// on the lifted one, which is how the tests show the re-pointing kept every map.
//
// Fusions are made only where the allocation shows them sound: a compare fuses into the branch or guard right after
// it when that is its only use (the moves between them are `mov`s, which keep the flags: HX20 encodes them with
// `IselEncMove`); a load folds into the compare right after it only when the load is that compare's only use, no move
// runs between them and its base is in the same register at the compare.
//
// Cost: linear passes over the lifted instructions, ranges, and moves. Load-fold lookups walk each vreg's ranges
// forward only. No allocation per instruction beyond the machine form's own lists.

import helios_ir
import layout
import oct_platform.cpu

/// The selected form and its re-pointed allocation, both in the compile's arena.
export view struct IselOut {
    /// The selected machine form (finished).
    export func: helios_ir.MachFunc
    /// Its allocation.
    export alloc: helios_ir.MachAlloc
}

// A scratch temporary of one expansion: its vreg, location and the instructions that define and last read it.
struct IselTemp {
    vreg: helios_ir.Vreg
    loc: helios_ir.Location
    def: u32
    last: u32
}

// What selection records for re-pointing, per lifted vreg and instruction.
view struct IselMap {
    // Per lifted vreg: its use count (operands and edge arguments), and whether selection dropped its def.
    uses: mut []u32
    dropped: mut []bool
    // Per lifted vreg: the selected instruction that defines it (NoMachIndex until one does).
    defat: mut []u32
    // Cursor into the per-vreg allocation ranges for load-fold queries in increasing point order.
    range_at: mut []u32
    // Per lifted instruction: its first, last and main selected instruction (NoMachIndex for none).
    first: mut []u32
    last: mut []u32
    main: mut []u32
    temps: List[IselTemp]
}

// The selection's state over one lifted function.
view struct IselSel {
    g: &helios_ir.Graph
    lf: &helios_ir.MachFunc
    la: &helios_ir.MachAlloc
    set: cpu.FeatureSet
    sf: mut helios_ir.MachFunc
    m: mut IselMap
    // The lifted instruction being selected and its node.
    cur: u32
    node: helios_ir.NodeId
    // Scratch registers taken by the current node's expansion.
    used_g: bool
    used_x: bool
    // A compare fused into the next branch or guard: its vreg and condition (`fused` false when none).
    fused: bool
    fused_v: helios_ir.Vreg
    fused_cc: u8
    // A load folded into the next compare: its vreg (NoVreg for none), base and `MopDisp` immediate.
    folded: helios_ir.Vreg
    folded_base: IselV
    folded_disp: u64
}

// The error for an IR op O1 does not select yet.
IselUnsupported(): layout.CompileError {
    // OCT: stub until the ops' selection lands (status: tasks open); the compile is abandoned, never a panic.
    return helios_ir.UnsupportedError()
}

/// Selects `lf` (`MachLift`'s form of `g`) under its allocation `la` into the final machine form for a code object of
/// feature set `set`, in `a`. Unsupported nodes or allocations are refused.
export IselRun(g: &helios_ir.Graph, lf: &helios_ir.MachFunc, la: &helios_ir.MachAlloc, set: cpu.FeatureSet, a: &Arena): layout.CompileError!IselOut from a {
    if !lf.IsFinished() {
        fail IselBad()
    }
    var sf := helios_ir.MachFunc.New(a, lf.Abi())
    for k in 0..lf.ConstCount() {
        c := lf.ConstAt(Trunc[u32](k))
        _ = try sf.AddConst(c.bits, c.rep)
    }
    for vi in 0..lf.VregCount() {
        x := lf.VregAt(Trunc[u32](vi))
        v := try sf.AddVreg(x.rep, x.node)
        if x.konst != helios_ir.NoConst {
            try sf.SetVregConst(v, x.konst)
        }
        if x.virtual {
            try sf.SetVregVirtual(v)
        }
    }
    var m := try IselMap.New(lf, a)
    try IselWalk(g, lf, la, set, mut sf, mut m)
    try sf.Finish(a)
    m.FillFirst(Trunc[u32](sf.InstCount()))
    alloc := try IselRepoint(&m, &sf, lf, la, a)
    return IselOut(func: sf, alloc: alloc)
}

// Selects every block of `lf` into `sf`, in order: its parameters, its instructions, its edges.
IselWalk(g: &helios_ir.Graph, lf: &helios_ir.MachFunc, la: &helios_ir.MachAlloc, set: cpu.FeatureSet, sf: mut helios_ir.MachFunc, m: mut IselMap): layout.CompileError!void {
    var st := IselSel(
        g: g,
        lf: lf,
        la: la,
        set: set,
        sf: sf,
        m: m,
        cur: 0,
        node: helios_ir.NoNode,
        used_g: false,
        used_x: false,
        fused: false,
        fused_v: helios_ir.NoVreg,
        fused_cc: 0,
        folded: helios_ir.NoVreg,
        folded_base: IselV(v: helios_ir.NoVreg, loc: helios_ir.Location.None(), konst: helios_ir.NoConst),
        folded_disp: 0,
    )
    for bi in 0..lf.BlockCount() {
        b := Trunc[u32](bi)
        blk := lf.BlockAt(b)
        _ = try st.sf.StartBlock(blk.ir_block)
        for p in lf.Params(b) {
            try st.sf.AddParam(p)
        }
        for k in 0..int(blk.ninsts) {
            try st.Node(blk.insts_at + Trunc[u32](k))
        }
        for k in 0..int(blk.nsuccs) {
            e := blk.succs_at + Trunc[u32](k)
            _ = try st.sf.AddSucc(lf.EdgeAt(e).to, lf.EdgeArgs(e))
        }
    }
}

// The map of `lf`: its use counts taken, nothing selected yet.
IselMap.New(lf: &helios_ir.MachFunc, a: &Arena): layout.CompileError!IselMap from a {
    nv := lf.VregCount()
    var uses := a.Slice[u32](nv) else { fail helios_ir.LimitError() }
    for ii in 0..lf.InstCount() {
        for o in lf.Operands(Trunc[u32](ii)) {
            if o.kind != helios_ir.OperandKind.Def {
                uses[int(o.vreg)] += 1
            }
        }
    }
    for ei in 0..lf.EdgeCount() {
        for v in lf.EdgeArgs(Trunc[u32](ei)) {
            uses[int(v)] += 1
        }
    }
    ni := lf.InstCount()
    var first := a.Slice[u32](ni) else { fail helios_ir.LimitError() }
    var last := a.Slice[u32](ni) else { fail helios_ir.LimitError() }
    var main := a.Slice[u32](ni) else { fail helios_ir.LimitError() }
    first.Fill(helios_ir.NoMachIndex)
    last.Fill(helios_ir.NoMachIndex)
    main.Fill(helios_ir.NoMachIndex)
    var dropped := a.Slice[bool](nv) else { fail helios_ir.LimitError() }
    var defat := a.Slice[u32](nv) else { fail helios_ir.LimitError() }
    defat.Fill(helios_ir.NoMachIndex)
    range_at := a.Slice[u32](nv) else { fail helios_ir.LimitError() }
    return IselMap(uses: uses, dropped: dropped, defat: defat, range_at: range_at, first: first, last: last, main: main, temps: List[IselTemp].New(a))
}
// ---- Emission ----

// Appends selected instruction `op` with immediate `imm` for the current node; with `main`, it takes the lifted
// instruction's flags, clobbers and frame state (its frame-state operands follow with `FrameUses`).
IselSel.Emit(mut self, op: MopX64, imm: u64, main: bool): layout.CompileError!u32 {
    var flags: u16 = 0
    var clobbers := helios_ir.RegSet.None()
    if main {
        li := self.lf.InstAt(self.cur)
        flags = li.flags
        clobbers = li.clobbers
    }
    i := try self.sf.AddInst(u16(op), imm, flags, clobbers)
    try self.sf.SetInstNode(i, self.node)
    c := int(self.cur)
    if self.m.first[c] == helios_ir.NoMachIndex {
        self.m.first[c] = i
    }
    self.m.last[c] = i
    if main {
        self.m.main[c] = i
        try self.sf.SetInstState(i, self.lf.InstAt(self.cur).state)
    }
    return i
}

// Appends a use of `x` at its location to the last instruction (and extends a temporary's life to it).
IselSel.Use(mut self, x: IselV): layout.CompileError!void {
    try self.sf.AddOperand(helios_ir.MachOperand(vreg: x.v, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Early, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: x.loc))
    if int(x.v) >= self.lf.VregCount() {
        // Scratch vregs and their lifetime records are appended together, in the same order.
        self.m.temps[int(x.v) - self.lf.VregCount()].last = Trunc[u32](self.sf.InstCount() - 1)
    }
}

// Appends the def of `x` at its location to the last instruction.
IselSel.Def(mut self, x: IselV): layout.CompileError!void {
    try self.sf.AddOperand(helios_ir.MachOperand(vreg: x.v, kind: helios_ir.OperandKind.Def, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: x.loc))
    if int(x.v) < self.m.defat.Len() {
        self.m.defat[int(x.v)] = Trunc[u32](self.sf.InstCount() - 1)
    }
}

// Appends the lifted instruction's frame-state operands (after its inputs and def) to the last instruction, at their
// allocated locations and positions.
IselSel.FrameUses(mut self): layout.CompileError!void {
    ops := self.lf.Operands(self.cur)
    for k in self.FirstStateOperand()..ops.Len() {
        o := ops[k]
        loc := self.la.OperandLoc(self.lf, self.cur, k)
        try self.sf.AddOperand(helios_ir.MachOperand(vreg: o.vreg, kind: helios_ir.OperandKind.Use, pos: o.pos, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: loc))
    }
}

// The index of the lifted instruction's first frame-state operand: after its inputs and its def.
IselSel.FirstStateOperand(&self): int {
    n := self.g.InputCount(self.node)
    return if self.g.RepOf(self.node) == helios_ir.Rep.None { n } else { n + 1 }
}

// A new scratch temporary of class `xmm` (else general), defined by the next instruction; one per class per node.
IselSel.Temp(mut self, xmm: bool, rep: helios_ir.Rep): layout.CompileError!IselV {
    if (xmm && self.used_x) || (!xmm && self.used_g) {
        // OCT: two operands of one node need a register and the allocation put both elsewhere; until MachLift gives
        // them `Reg` constraints (status: open MachLift items) the compile is abandoned.
        fail IselUnsupported()
    }
    loc := if xmm { helios_ir.Location.InXmm(helios_ir.XmmScratch) } else { helios_ir.Location.InGpr(helios_ir.Gpr.R11) }
    if xmm {
        self.used_x = true
    } else {
        self.used_g = true
    }
    return try self.TempAt(loc, rep)
}

// The next step of a chain in one scratch register: a temporary in `prev`'s scratch, defined by the next instruction,
// which must be `prev`'s last use (an element slot's address, computed in `r11` step by step). Each step is its own
// vreg, so the form stays SSA, and the steps' ranges abut without overlapping.
IselSel.Chain(mut self, prev: IselV, rep: helios_ir.Rep): layout.CompileError!IselV {
    if int(prev.v) < self.lf.VregCount() || !prev.loc.IsReg() {
        fail IselBad()
    }
    return try self.TempAt(prev.loc, rep)
}

// A temporary vreg at scratch location `loc`, defined by the next instruction.
IselSel.TempAt(mut self, loc: helios_ir.Location, rep: helios_ir.Rep): layout.CompileError!IselV {
    v := try self.sf.AddVreg(rep, helios_ir.NoNode)
    at := Trunc[u32](self.sf.InstCount())
    self.m.temps.Push(IselTemp(vreg: v, loc: loc, def: at, last: at)) else { fail helios_ir.LimitError() }
    return IselV(v: v, loc: loc, konst: helios_ir.NoConst)
}

// ---- Reading the lifted instruction ----

// A value as selection sees it: its vreg, its location at this instruction and its constant (NoConst for none).
struct IselV {
    v: helios_ir.Vreg
    loc: helios_ir.Location
    konst: u32
}

// Input `k` of the current node.
IselSel.In(&self, k: int): IselV {
    o := self.lf.Operands(self.cur)[k]
    return IselV(v: o.vreg, loc: self.la.OperandLoc(self.lf, self.cur, k), konst: self.lf.VregAt(o.vreg).konst)
}

// The current node's def.
IselSel.Out(&self): IselV {
    k := self.g.InputCount(self.node)
    return IselV(v: self.node, loc: self.la.OperandLoc(self.lf, self.cur, k), konst: helios_ir.NoConst)
}

// The constant bits of `x`, or none.
IselSel.Bits(&self, x: IselV): ?u64 {
    if x.konst == helios_ir.NoConst {
        return none
    }
    return some(self.lf.ConstAt(x.konst).bits)
}

// `x`'s constant as a sign-extended imm32 for an operation of the given width, or none.
IselSel.Imm(&self, x: IselV, wide: bool): ?i32 {
    bits := self.Bits(x) else { return none }
    if !wide {
        return some(Trunc[i32](bits))
    }
    v := Trunc[i64](bits)
    if v < -0x8000_0000 || v > 0x7FFF_FFFF {
        return none
    }
    return some(Trunc[i32](bits))
}

// `x` in a register of its class: itself, or a scratch temporary loaded from its slot or constant.
IselSel.Reg(mut self, x: IselV, xmm: bool): layout.CompileError!IselV {
    if x.loc.IsReg() {
        return x
    }
    rep := self.sf.VregAt(x.v).rep
    if xmm {
        if x.loc.kind == helios_ir.LocKind.Slot {
            t := try self.Temp(true, rep)
            _ = try self.Emit(MopX64.Movsd, 0, false)
            try self.Def(t)
            try self.Use(x)
            return t
        }
        bits := self.Bits(x) else { fail IselBad() }
        g := try self.Temp(false, helios_ir.Rep.Word64)
        _ = try self.Emit(MopX64.Mov64I, bits, false)
        try self.Def(g)
        t := try self.Temp(true, rep)
        _ = try self.Emit(MopX64.MovqToXmm, 0, false)
        try self.Def(t)
        try self.Use(g)
        return t
    }
    // A 32-bit value is reloaded by a 32-bit move: its spill wrote 4 bytes (`IselEncMove`), and the reload's zero
    // extension is what a cage index or a widening needs.
    wide := IselWide(rep)
    t := try self.Temp(false, rep)
    if x.loc.kind == helios_ir.LocKind.Slot {
        _ = try self.Emit(if wide { MopX64.Mov64 } else { MopX64.Mov32 }, 0, false)
        try self.Def(t)
        try self.Use(x)
        return t
    }
    bits := self.Bits(x) else { fail IselBad() }
    _ = try self.Emit(if wide { MopX64.Mov64I } else { MopX64.Mov32I }, if wide { bits } else { bits & 0xFFFF_FFFF }, false)
    try self.Def(t)
    return t
}

// ---- The walk ----

// Selects lifted instruction `i`.
IselSel.Node(mut self, i: u32): layout.CompileError!void {
    self.cur = i
    ins := self.lf.InstAt(i)
    self.node = ins.node
    self.used_g = false
    self.used_x = false
    if self.node == helios_ir.NoNode || int(self.node) >= self.g.NodeCount() {
        fail IselBad()
    }
    ops := self.lf.Operands(i)
    n := self.g.InputCount(self.node)
    if ins.op != u16(self.g.Op(self.node)) || ops.Len() < self.FirstStateOperand() {
        fail IselBad()
    }
    for k in 0..n {
        if ops[k].kind != helios_ir.OperandKind.Use || ops[k].vreg != self.g.Input(self.node, k) {
            fail IselBad()
        }
    }
    if self.g.RepOf(self.node) != helios_ir.Rep.None &&
        (ops[n].kind != helios_ir.OperandKind.Def || ops[n].vreg != self.node) {
        fail IselBad()
    }
    try IselSelect(self)
}

// The original location of a prospective folded base. These queries advance with the selection walk.
IselSel.LocationAtNext(mut self, v: helios_ir.Vreg, p: helios_ir.MachPoint): helios_ir.Location {
    rs := self.la.RangesOf(v)
    var k := int(self.m.range_at[int(v)])
    for k < rs.Len() && rs[k].to <= p {
        k += 1
    }
    self.m.range_at[int(v)] = Trunc[u32](k)
    return if k < rs.Len() && rs[k].from <= p { rs[k].loc } else { helios_ir.Location.None() }
}

// ---- Re-pointing ----

// An instruction that selected nothing hands its points to the next one: fills `first` backwards from `ns`, the
// selected instruction count.
IselMap.FillFirst(mut self, ns: u32) {
    var next := ns
    var k := self.first.Len()
    for k > 0 {
        k -= 1
        if self.first[k] == helios_ir.NoMachIndex {
            self.first[k] = next
        } else {
            next = self.first[k]
        }
    }
}

// The selected point of lifted point `p` (see the file comment): `nl` and `ns` are the instruction counts.
IselMap.MapPoint(&self, p: helios_ir.MachPoint, nl: u32, ns: u32): helios_ir.MachPoint {
    i := helios_ir.PointInst(p)
    if i >= nl {
        return p - 2 * nl + 2 * ns
    }
    if helios_ir.PointIsAfter(p) && self.last[int(i)] != helios_ir.NoMachIndex {
        return helios_ir.PointAfter(self.last[int(i)])
    }
    return helios_ir.PointBefore(self.first[int(i)])
}

// The allocation of the selected form `sf`: the lifted allocation's facts at the selected points.
IselRepoint(m: &IselMap, sf: &helios_ir.MachFunc, lf: &helios_ir.MachFunc, la: &helios_ir.MachAlloc, a: &Arena): layout.CompileError!helios_ir.MachAlloc from a {
    nl := Trunc[u32](lf.InstCount())
    ns := Trunc[u32](sf.InstCount())
    var b := try helios_ir.MachAllocBuild.New(a, sf)
    for ii in 0..sf.InstCount() {
        i := Trunc[u32](ii)
        for k, o in sf.Operands(i) {
            try b.SetOperandLoc(sf, i, k, o.loc)
        }
    }
    for vi in 0..lf.VregCount() {
        if m.dropped[vi] {
            continue
        }
        v := Trunc[u32](vi)
        for k, r in la.RangesOf(v) {
            var from := m.MapPoint(r.from, nl, ns)
            // The def's range starts where the selected def writes it, which may be before the node's last
            // instruction (a checked op's add before its exit).
            if k == 0 && m.defat[vi] != helios_ir.NoMachIndex && helios_ir.PointAfter(m.defat[vi]) < from {
                from = helios_ir.PointAfter(m.defat[vi])
            }
            var to := m.MapPoint(r.to, nl, ns)
            // A dying early input can share its register with the lifted def. End that range at the selected
            // write, not after the expansion's trailing exit. Other ranges and moves keep their mapped points.
            end := helios_ir.PointInst(r.to)
            if end < nl && helios_ir.PointIsAfter(r.to) && r.loc.IsReg() {
                def := lf.InstAt(end).node
                if def != v && int(def) < m.defat.Len() {
                    at := m.defat[int(def)]
                    if at != helios_ir.NoMachIndex && helios_ir.PointAfter(at) < to && sf.Operands(at)[0].loc.Same(r.loc) {
                        to = helios_ir.PointAfter(at)
                    }
                }
            }
            if from < to {
                try b.AddRange(v, from, to, r.loc)
            }
        }
    }
    for t in m.temps.Items() {
        if t.def < t.last {
            try b.AddRange(t.vreg, helios_ir.PointAfter(t.def), helios_ir.PointAfter(t.last), t.loc)
        }
    }
    for p in 0..lf.InstCount() * 2 {
        lp := Trunc[u32](p)
        moves := la.MovesAt(lp)
        if moves.Len() == 0 {
            continue
        }
        sp := m.MapPoint(lp, nl, ns)
        for mv in moves {
            try b.AddMove(sp, mv)
        }
    }
    for e in 0..lf.EdgeCount() {
        for mv in la.EdgeMoves(Trunc[u32](e)) {
            try b.AddEdgeMove(Trunc[u32](e), mv)
        }
    }
    try IselRepointPoints(m, lf, la, mut b)
    b.SetFrameSlots(la.FrameSlots())
    return try b.Finish(a)
}

// The stack maps, `Remat` objects and exits at the main instructions.
IselRepointPoints(m: &IselMap, lf: &helios_ir.MachFunc, la: &helios_ir.MachAlloc, b: mut helios_ir.MachAllocBuild): layout.CompileError!void {
    for o in 0..la.RematCount() {
        obj := la.RematAt(Trunc[u32](o))
        _ = try b.AddRematObj(obj.shape, la.RematFields(obj))
    }
    for ii in 0..lf.InstCount() {
        i := Trunc[u32](ii)
        has_map := la.HasStackMap(i)
        x := la.ExitOf(i)
        if !has_map && x.IsNone() {
            continue
        }
        mi := m.main[ii]
        if mi == helios_ir.NoMachIndex {
            fail IselBad()
        }
        if has_map {
            try b.AddStackMap(mi, la.StackMap(i))
        }
        if ex := x {
            try b.AddExit(mi, ex.state, ex.nframes, la.ExitRecipes(ex))
        }
    }
}
