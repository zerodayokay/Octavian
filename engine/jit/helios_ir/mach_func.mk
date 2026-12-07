// The machine-instruction form (engine docs 5.12, 5.13, 6.11, 6.12; (2), the fan-out's ruling R6): the
// one form both Helios orders allocate and emit from.
//
// O2: selection (HX19's lowering rules) builds it on virtual registers; the backtracking allocator (HX08) assigns
// locations into a `MachAlloc`; the emitter (HX20) encodes the instructions with the result's locations.
// O1: linear scan (HX07) allocates over the scheduled SSA graph lifted one instruction per node (`MachLift`, vreg
// `v` = node `v`), so its `MachAlloc` is over the lifted form's points and HX07 is checked with no selector;
// selection (HX13) then emits the final form with every operand's location fixed (`Constraint.Fixed`), and
// copies the lifted result's moves, safepoint maps and exits to its own points.
//
// Layout. Every list is dense and arena-backed: an instruction is 32 bytes plus 16 per operand, a block 36 bytes,
// and building appends to lists with no other allocation. Blocks are numbered in emission order; a block's
// instructions are contiguous and global instruction ids follow block order, so instruction i owns the program
// points `2i` (before: early uses and early defs, and the moves placed before it) and `2i + 1` (after: late uses,
// late defs, clobbers, and the moves placed after it). The last instruction of every block is its terminator.
//
// Phis are block parameters: a block lists the vregs it defines on entry, and each edge into it lists the vregs it
// passes, in order (regalloc2's form). An edge is named by a global edge id; a block's out-edges are contiguous.
//
// Exits. An instruction that can exit (`InstExit`, `InstLazyExit`) keeps its frame state's values alive as its last
// operands: one `Any` use per value of `MachInst.state`'s chain, innermost frame first, each frame's values in order
// (`FsRegs` header values, then the registers), `NoNode` entries skipped; late uses for a call, whose lazy exit reads
// them after it returns. Every selector writes them so (the lift does), and the exit encoder (HX09) finds each value's
// location at those operands.

import layout

/// A virtual register: an index into the function's vreg list.
export type Vreg = u32

/// No virtual register.
export const NoVreg: Vreg = 0xFFFF_FFFF

/// The machine form's error for a builder misuse (an id out of range, a parameter after an instruction): an internal
/// invariant of the caller, reported as `CompileError.Internal` (G1: never a panic).
MachBad(): layout.CompileError {
    return layout.CompileError.Internal()
}

// The error an exhausted arena becomes.
MachOom(): layout.CompileError {
    return LimitError()
}

/// How an instruction treats an operand's vreg.
export enum OperandKind: u8 {
    /// Reads the vreg.
    Use
    /// Writes the vreg (its one definition).
    Def
    /// Reads and writes the vreg in one location (two-address forms the selector could not express as `Reuse`).
    UseDef
}

/// When in the instruction the operand is read or written.
export enum OperandPos: u8 {
    /// At the instruction's start: an early use is read before any def; an early def may not share a register with
    /// any use.
    Early
    /// At the instruction's end: a late use stays live through the instruction; a late def is written after every
    /// early use.
    Late
}

/// Where the allocator may put an operand.
export enum Constraint: u8 {
    /// Any register of the vreg's class, a slot, or (a use of a constant vreg) its constant.
    Any
    /// A register of the vreg's class.
    Reg
    /// Exactly `MachOperand.loc` (a call's argument or result register, `idiv`'s `rax`/`rdx`, a shift's `cl`; and
    /// every operand of O1's selected form, which is allocated already).
    Fixed
    /// A spill slot (an outgoing stack argument, a memory operand the form needs).
    Stack
    /// A def that takes the register of the use operand whose index is `MachOperand.aux` (two-address forms).
    Reuse
}

/// One operand of an instruction: 16 bytes.
export struct MachOperand {
    /// The vreg it reads or writes.
    export vreg: Vreg
    /// Use, def or both.
    export kind: OperandKind
    /// Early or late.
    export pos: OperandPos
    /// Where it may go.
    export constraint: Constraint
    /// For `Reuse`, the index of the use operand whose register the def takes; 0 otherwise.
    export aux: u8
    /// For `Fixed`, the location it must be in; `Location.None` otherwise.
    export loc: Location
}

/// Instruction flag: a safepoint (CT3.1), an allocation's slow path or a call that may collect: every reference
/// live across it must be in a slot its stack map names (J26), none in a register (J29).
export const InstSafepoint: u16 = 1
/// Instruction flag: a JS call (default form or fast path): it clobbers every allocatable register (J18).
export const InstCallJs: u16 = 2
/// Instruction flag: a C-ABI shim call: it clobbers what `ShimCallClobbers` names (CT2.4).
export const InstCallShim: u16 = 4
/// Instruction flag: it may exit eagerly (a guard's jump to its exit snippet, an `Exit`), so the allocation result
/// holds its frame state's recipes; `MachInst.state` names the frame state.
export const InstExit: u16 = 8
/// Instruction flag: a call whose post-call sequence may take a lazy exit (CT4.7) at `MachInst.state`; its recipes
/// are read after the call, from the locations live across it.
export const InstLazyExit: u16 = 16
/// Instruction flag: the block's terminator (a jump, a branch, a switch, a return, an exit).
export const InstTerminator: u16 = 32
/// Instruction flag: a plain copy of its one use into its one def, which an allocator may coalesce away when the use
/// dies at it (a location holds one vreg's value at a time).
export const InstMove: u16 = 64

/// One machine instruction: 32 bytes; its operands are `MachFunc.Operands(i)`.
export struct MachInst {
    /// The target opcode (`helios_x64`'s `MopX64` tag), opaque to the allocators and the rows.
    export op: u16
    /// `Inst*` flags.
    export flags: u16
    /// The operand count.
    export nops: u16
    /// The first operand's index in the operand list.
    export ops_at: u32
    /// Registers the instruction overwrites beyond its defs (a call's clobber set; `idiv`'s `rdx`); every register
    /// in it is dead after the instruction.
    export clobbers: RegSet
    /// The frame state of a safepoint, a call or an exit (`helios_ir.FrameStateId` of the compile's graph), or
    /// `NoFrameState`.
    export state: FrameStateId
    /// The IR node the instruction came from, or `NoNode`.
    export node: NodeId
    /// The immediate: a constant, a displacement, a condition code, a callee (the opcode's row says which).
    export imm: u64
}

/// One machine block: its parameters, instructions and edges (runs into the function's lists).
export struct MachBlock {
    /// The first instruction's id.
    export insts_at: u32
    /// The instruction count (at least 1: the terminator).
    export ninsts: u32
    /// The first parameter's index in the vreg-run list.
    export params_at: u32
    /// The parameter count.
    export nparams: u32
    /// The first out-edge's id.
    export succs_at: u32
    /// The out-edge count.
    export nsuccs: u32
    /// The first in-edge's index in the predecessor list (`MachFunc.Finish` fills it).
    export preds_at: u32
    /// The in-edge count.
    export npreds: u32
    /// The IR block it was selected from, or `NoBlock`.
    export ir_block: BlockId
}

/// One edge: from a block's terminator to a successor, passing `nargs` vregs to its parameters.
export struct MachEdge {
    /// The block the edge leaves.
    export from: u32
    /// The block it enters.
    export to: u32
    /// The first argument's index in the vreg-run list.
    export args_at: u32
    /// The argument count: the target's parameter count.
    export nargs: u32
}

/// One virtual register's facts: its representation (and so its class and whether it is a reference) and origin.
export struct MachVreg {
    /// The representation of its value (`Rep.IsReference` says whether stack maps name it; `Addr` never crosses a
    /// safepoint).
    export rep: Rep
    /// The register class it is allocated in.
    export class: RegClass
    /// The constant-table entry it always holds (a rematerializable constant), or `NoConst`.
    export konst: u32
    /// The IR node it carries, or `NoNode`.
    export node: NodeId
    /// True for virtual scalar-replaced recipe vregs (`Op.RematObject` / `Op.RematArguments`) that exist only in
    /// exit recipes (never in registers or stack-map slots; their leaf field operands stay non-virtual and verified).
    export virtual: bool
}

/// No constant.
export const NoConst: u32 = 0xFFFF_FFFF

/// One constant-table entry: the value's bits and representation (5.9's `Const` operand, 3.6's pool).
export struct MachConst {
    /// The bits (a value word, an int32, a double's bits...).
    export bits: u64
    /// Its representation.
    export rep: Rep
}

/// A function in machine form, in a compile's arena.
export view struct MachFunc {
    abi: Abi
    vregs: List[MachVreg]
    insts: List[MachInst]
    operands: List[MachOperand]
    blocks: List[MachBlock]
    edges: List[MachEdge]
    runs: List[Vreg]
    preds: List[u32]
    consts: List[MachConst]
    // The block being built, or NoBlock.
    cur: u32
    finished: bool
}

/// An empty function for shim calls under `abi`, in `a`.
export MachFunc.New(a: &Arena, abi: Abi): MachFunc from a {
    return MachFunc(
        abi: abi,
        vregs: List[MachVreg].New(a),
        insts: List[MachInst].New(a),
        operands: List[MachOperand].New(a),
        blocks: List[MachBlock].New(a),
        edges: List[MachEdge].New(a),
        runs: List[Vreg].New(a),
        preds: List[u32].New(a),
        consts: List[MachConst].New(a),
        cur: NoBlock,
        finished: false,
    )
}

// ---- Queries ----

/// The C ABI its shim calls follow.
export MachFunc.Abi(&self): Abi {
    return self.abi
}

/// The vreg count: vregs are `0..VregCount`.
export MachFunc.VregCount(&self): int {
    return self.vregs.Len()
}

/// Vreg `v`'s facts.
export MachFunc.VregAt(&self, v: Vreg): &MachVreg from self {
    return &self.vregs[int(v)]
}

/// The instruction count: instructions are `0..InstCount`, in block order.
export MachFunc.InstCount(&self): int {
    return self.insts.Len()
}

/// Instruction `i`.
export MachFunc.InstAt(&self, i: u32): &MachInst from self {
    return &self.insts[int(i)]
}

/// The operands of instruction `i`; operand `k`'s global index is `InstAt(i).ops_at + k`.
export MachFunc.Operands(&self, i: u32): []MachOperand from self {
    ins := &self.insts[int(i)]
    at := int(ins.ops_at)
    return self.operands.Items()[at..at + int(ins.nops)]
}

/// The total operand count (the size of a per-operand array such as `MachAlloc`'s operand locations).
export MachFunc.OperandCount(&self): int {
    return self.operands.Len()
}

/// The block count: blocks are `0..BlockCount`, in emission order; block 0 is the entry.
export MachFunc.BlockCount(&self): int {
    return self.blocks.Len()
}

/// Block `b`.
export MachFunc.BlockAt(&self, b: u32): &MachBlock from self {
    return &self.blocks[int(b)]
}

/// The parameters of block `b`.
export MachFunc.Params(&self, b: u32): []Vreg from self {
    blk := &self.blocks[int(b)]
    at := int(blk.params_at)
    return self.runs.Items()[at..at + int(blk.nparams)]
}

/// The edge count: edge ids are `0..EdgeCount`.
export MachFunc.EdgeCount(&self): int {
    return self.edges.Len()
}

/// Edge `e`.
export MachFunc.EdgeAt(&self, e: u32): &MachEdge from self {
    return &self.edges[int(e)]
}

/// The arguments edge `e` passes, one per parameter of its target.
export MachFunc.EdgeArgs(&self, e: u32): []Vreg from self {
    ed := &self.edges[int(e)]
    at := int(ed.args_at)
    return self.runs.Items()[at..at + int(ed.nargs)]
}

/// The in-edge ids of block `b`, in the order the edges were added (valid after `Finish`).
export MachFunc.Preds(&self, b: u32): []u32 from self {
    blk := &self.blocks[int(b)]
    at := int(blk.preds_at)
    return self.preds.Items()[at..at + int(blk.npreds)]
}

/// The constant-table entry count.
export MachFunc.ConstCount(&self): int {
    return self.consts.Len()
}

/// Constant-table entry `k`.
export MachFunc.ConstAt(&self, k: u32): MachConst {
    return self.consts[int(k)]
}

/// The block holding instruction `i`, by binary search over block starts. O(log blocks).
export MachFunc.BlockOf(&self, i: u32): u32 {
    var lo := 0
    var hi := self.blocks.Len()
    for hi - lo > 1 {
        mid := (lo + hi) / 2
        if self.blocks[mid].insts_at <= i {
            lo = mid
        } else {
            hi = mid
        }
    }
    return Trunc[u32](lo)
}

/// True once `Finish` has run.
export MachFunc.IsFinished(&self): bool {
    return self.finished
}

// ---- Program points ----

/// A program point: `2i` before instruction i, `2i + 1` after it (see the file comment).
export type MachPoint = u32

/// The point before instruction `i`.
export PointBefore(i: u32): MachPoint {
    return i * 2
}

/// The point after instruction `i`.
export PointAfter(i: u32): MachPoint {
    return i * 2 + 1
}

/// The instruction a point belongs to.
export PointInst(p: MachPoint): u32 {
    return p >> 1
}

/// True for an "after" point.
export PointIsAfter(p: MachPoint): bool {
    return (p & 1) != 0
}

// ---- Building ----

/// Adds a vreg holding values of representation `rep` (its class is `rep.Class`), carrying IR node `node` (or
/// `NoNode`).
export MachFunc.AddVreg(mut self, rep: Rep, node: NodeId): layout.CompileError!Vreg {
    v := Trunc[u32](self.vregs.Len())
    self.vregs.Push(MachVreg(rep: rep, class: rep.Class(), konst: NoConst, node: node, virtual: false)) else { fail MachOom() }
    return v
}

/// Marks vreg `v` as a virtual recipe vreg (`Op.RematObject` / `Op.RematArguments`) so post-allocation checks skip
/// its non-materialized container while continuing to verify every non-virtual leaf field operand.
export MachFunc.SetVregVirtual(mut self, v: Vreg): layout.CompileError!void {
    if int(v) >= self.vregs.Len() {
        fail MachBad()
    }
    self.vregs[int(v)].virtual = true
}

/// Marks vreg `v` as always holding constant-table entry `k` (so an allocator may rematerialize it and a use may
/// read it as `Location.OfConst(k)`).
export MachFunc.SetVregConst(mut self, v: Vreg, k: u32): layout.CompileError!void {
    if int(v) >= self.vregs.Len() || int(k) >= self.consts.Len() {
        fail MachBad()
    }
    self.vregs[int(v)].konst = k
}

/// Adds a constant-table entry and returns its index.
export MachFunc.AddConst(mut self, bits: u64, rep: Rep): layout.CompileError!u32 {
    k := Trunc[u32](self.consts.Len())
    self.consts.Push(MachConst(bits: bits, rep: rep)) else { fail MachOom() }
    return k
}

/// Starts the next block (blocks are numbered in the order they are started, which is emission order) and makes it
/// current; `ir_block` is the IR block it comes from or `NoBlock`. Returns its id.
export MachFunc.StartBlock(mut self, ir_block: BlockId): layout.CompileError!u32 {
    if self.finished {
        fail MachBad()
    }
    b := Trunc[u32](self.blocks.Len())
    blk := MachBlock(
        insts_at: Trunc[u32](self.insts.Len()),
        ninsts: 0,
        params_at: Trunc[u32](self.runs.Len()),
        nparams: 0,
        succs_at: Trunc[u32](self.edges.Len()),
        nsuccs: 0,
        preds_at: 0,
        npreds: 0,
        ir_block: ir_block,
    )
    self.blocks.Push(blk) else { fail MachOom() }
    self.cur = b
    return b
}

/// Appends parameter `v` to the current block; only before its first instruction.
export MachFunc.AddParam(mut self, v: Vreg): layout.CompileError!void {
    b := self.cur
    if b == NoBlock || self.blocks[int(b)].ninsts != 0 || int(v) >= self.vregs.Len() {
        fail MachBad()
    }
    if int(self.blocks[int(b)].params_at) + int(self.blocks[int(b)].nparams) != self.runs.Len() {
        fail MachBad()
    }
    self.runs.Push(v) else { fail MachOom() }
    self.blocks[int(b)].nparams += 1
}

/// Appends an instruction of opcode `op` with immediate `imm`, `Inst*` flags `flags` and clobber set `clobbers` to
/// the current block, and returns its id; its operands follow with `AddOperand` and the helpers below.
export MachFunc.AddInst(mut self, op: u16, imm: u64, flags: u16, clobbers: RegSet): layout.CompileError!u32 {
    b := self.cur
    if b == NoBlock {
        fail MachBad()
    }
    i := Trunc[u32](self.insts.Len())
    ins := MachInst(
        op: op,
        flags: flags,
        nops: 0,
        ops_at: Trunc[u32](self.operands.Len()),
        clobbers: clobbers,
        state: NoFrameState,
        node: NoNode,
        imm: imm,
    )
    self.insts.Push(ins) else { fail MachOom() }
    self.blocks[int(b)].ninsts += 1
    return i
}

/// Sets the frame state of instruction `i` (a safepoint's, a call's or an exit's).
export MachFunc.SetInstState(mut self, i: u32, fs: FrameStateId): layout.CompileError!void {
    if int(i) >= self.insts.Len() {
        fail MachBad()
    }
    self.insts[int(i)].state = fs
}

/// Sets the IR node instruction `i` came from.
export MachFunc.SetInstNode(mut self, i: u32, n: NodeId): layout.CompileError!void {
    if int(i) >= self.insts.Len() {
        fail MachBad()
    }
    self.insts[int(i)].node = n
}

/// Appends operand `o` to the last instruction. A `Reuse` def may name a use added after it (a def-first layout,
/// `helios_x64`'s `MopShape.DUU`); `Finish` checks that it names a use of the same instruction and class.
export MachFunc.AddOperand(mut self, o: MachOperand): layout.CompileError!void {
    n := self.insts.Len()
    if self.finished || n == 0 || int(o.vreg) >= self.vregs.Len() || self.insts[n - 1].nops == 0xFFFF {
        fail MachBad()
    }
    if o.constraint == Constraint.Reuse && (o.kind == OperandKind.Use || int(o.aux) == int(self.insts[n - 1].nops)) {
        fail MachBad()
    }
    self.operands.Push(o) else { fail MachOom() }
    self.insts[n - 1].nops += 1
}

// True when every `Reuse` operand of instruction `i` names another operand of it that is a use of a vreg of its
// vreg's register class.
MachFunc.ReusesOk(&self, i: int): bool {
    ins := &self.insts[i]
    at := int(ins.ops_at)
    for k in 0..int(ins.nops) {
        o := self.operands[at + k]
        if o.constraint != Constraint.Reuse {
            continue
        }
        if int(o.aux) >= int(ins.nops) || int(o.aux) == k {
            return false
        }
        u := self.operands[at + int(o.aux)]
        if u.kind != OperandKind.Use || self.vregs[int(u.vreg)].class != self.vregs[int(o.vreg)].class {
            return false
        }
    }
    return true
}

/// Appends an early use of `v` under `c` (`Any`, `Reg` or `Stack`) to the last instruction.
export MachFunc.Use(mut self, v: Vreg, c: Constraint): layout.CompileError!void {
    try self.AddOperand(MachOperand(vreg: v, kind: OperandKind.Use, pos: OperandPos.Early, constraint: c, aux: 0, loc: Location.None()))
}

/// Appends a late use of `v` (live through the instruction) in a register.
export MachFunc.UseLate(mut self, v: Vreg): layout.CompileError!void {
    try self.AddOperand(MachOperand(vreg: v, kind: OperandKind.Use, pos: OperandPos.Late, constraint: Constraint.Reg, aux: 0, loc: Location.None()))
}

/// Appends an early use of `v` in exactly `loc`.
export MachFunc.UseFixed(mut self, v: Vreg, loc: Location): layout.CompileError!void {
    try self.AddOperand(MachOperand(vreg: v, kind: OperandKind.Use, pos: OperandPos.Early, constraint: Constraint.Fixed, aux: 0, loc: loc))
}

/// Appends a late def of `v` under `c` (`Any`, `Reg` or `Stack`).
export MachFunc.Def(mut self, v: Vreg, c: Constraint): layout.CompileError!void {
    try self.AddOperand(MachOperand(vreg: v, kind: OperandKind.Def, pos: OperandPos.Late, constraint: c, aux: 0, loc: Location.None()))
}

/// Appends an early def of `v` in a register: it may share no register with the instruction's uses.
export MachFunc.DefEarly(mut self, v: Vreg): layout.CompileError!void {
    try self.AddOperand(MachOperand(vreg: v, kind: OperandKind.Def, pos: OperandPos.Early, constraint: Constraint.Reg, aux: 0, loc: Location.None()))
}

/// Appends a late def of `v` in exactly `loc`.
export MachFunc.DefFixed(mut self, v: Vreg, loc: Location): layout.CompileError!void {
    try self.AddOperand(MachOperand(vreg: v, kind: OperandKind.Def, pos: OperandPos.Late, constraint: Constraint.Fixed, aux: 0, loc: loc))
}

/// Appends a late def of `v` in the register of the use that is operand `input` of the instruction (two-address
/// forms: `add dst, src`); that use may come after the def (`helios_x64`'s def-first layouts: `DefReuse(v, 1)`).
export MachFunc.DefReuse(mut self, v: Vreg, input: int): layout.CompileError!void {
    if input < 0 || input > 255 {
        fail MachBad()
    }
    try self.AddOperand(MachOperand(vreg: v, kind: OperandKind.Def, pos: OperandPos.Late, constraint: Constraint.Reuse, aux: Trunc[u8](input), loc: Location.None()))
}

/// Adds an edge from the current block to block `to` passing `args` to its parameters, in successor order (a
/// branch's taken edge first). `to` may be a block not started yet.
export MachFunc.AddSucc(mut self, to: u32, args: []Vreg): layout.CompileError!u32 {
    b := self.cur
    if b == NoBlock {
        fail MachBad()
    }
    if int(self.blocks[int(b)].succs_at) + int(self.blocks[int(b)].nsuccs) != self.edges.Len() {
        fail MachBad()
    }
    at := Trunc[u32](self.runs.Len())
    for v in args {
        if int(v) >= self.vregs.Len() {
            fail MachBad()
        }
        self.runs.Push(v) else { fail MachOom() }
    }
    e := Trunc[u32](self.edges.Len())
    self.edges.Push(MachEdge(from: b, to: to, args_at: at, nargs: Trunc[u32](args.Len()))) else { fail MachOom() }
    self.blocks[int(b)].nsuccs += 1
    return e
}

/// Ends building: checks that every block ends with a terminator, every `Reuse` names a use of its instruction in its
/// class, every edge names a block and passes one argument per parameter, and builds the predecessor lists (a
/// counting sort of the edges by target). O(blocks + edges + operands).
export MachFunc.Finish(mut self, a: &Arena): layout.CompileError!void {
    if self.finished {
        fail MachBad()
    }
    for i in 0..self.insts.Len() {
        if !self.ReusesOk(i) {
            fail MachBad()
        }
    }
    nb := self.blocks.Len()
    for bi in 0..nb {
        blk := self.blocks[bi]
        if blk.ninsts == 0 || (self.insts[int(blk.insts_at + blk.ninsts - 1)].flags & InstTerminator) == 0 {
            fail MachBad()
        }
    }
    var count := a.Slice[u32](nb + 1) else { fail MachOom() }
    for e in self.edges.Items() {
        if int(e.to) >= nb || e.nargs != self.blocks[int(e.to)].nparams {
            fail MachBad()
        }
        count[int(e.to) + 1] += 1
    }
    for bi in 0..nb {
        count[bi + 1] += count[bi]
    }
    self.preds.Resize(self.edges.Len(), 0) else { fail MachOom() }
    for bi in 0..nb {
        self.blocks[bi].preds_at = count[bi]
        self.blocks[bi].npreds = 0
    }
    for ei in 0..self.edges.Len() {
        to := int(self.edges[ei].to)
        at := int(self.blocks[to].preds_at + self.blocks[to].npreds)
        self.preds[at] = Trunc[u32](ei)
        self.blocks[to].npreds += 1
    }
    self.cur = NoBlock
    self.finished = true
}
