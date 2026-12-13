// Why: Maintains the Helios SSA graph builder's per-frame register cursor, phi generation, interned frame states, and metadata tables.
// What: `BuildFsSlot` and `Builder` (`New`, `SetDataCageMask`, `SetFnIndex`, `SetSpectreMask`, `AddConstRef`, `Reg`, `SetReg`, `InitReg`, `Enter`, `EnterDefault`, `Step`, `EagerState`, `LazyState`, `Speculate`, `Call`, `Deps`, `Ledger`, `Marks`, `HandlerBlocks`).
// How: Defers bytecode writes until `Step` so eager frame states and reads observe pre-bytecode register values; creates block phis lazily on differing edges (or eagerly at loop headers), handles sentinel EXC/TERM routing, and records assumptions, ledger words, and marks.

import helios_ir
import layout
import oct_front.lumen
import oct_heap.word
import oct_platform.vm
import std.math

/// The frame-state value index of Lumen register `r` (the unified numbering of `BuildCfg`): register 0, `this`,
/// is the header's `FsThis`, and register r >= 1 (an argument or a local, frame cell 7 + r) is `FsRegs + r - 1`.
export BuildFsSlot(r: int): int {
    return if r == 0 { helios_ir.FsThis } else { helios_ir.FsRegs + r - 1 }
}

// Where the build stands with a bytecode block: its turn in the reverse post-order has not come; it was entered (it
// is being or has been built); or its turn passed with no edge into it, so it was never built.
const BldNotYet: u8 = 0
const BldEntered: u8 = 1
const BldPassed: u8 = 2

// A register write that waits until its bytecode ends.
struct BldWrite {
    reg: u32
    node: helios_ir.NodeId
}

/// The Helios IR graph builder: manages block cursors, pending register writes, phis, and frame states.
export view struct Builder {
    arena: &Arena
    input: CompileInput
    frame: BuildFrame
    cfg: BuildCfg
    nregs: int
    // The frame-state cursor: the node of each register, `NoNode` for one dead where the build stands.
    regs: List[helios_ir.NodeId]
    writes: List[BldWrite]
    // Scratch for the operands of the stub's generic call (`CallGenericOf`), reused for every bytecode.
    args: List[helios_ir.NodeId]
    // The header cells' nodes: callee, argc, new_target (`this` is register 0).
    callee: helios_ir.NodeId
    argc: helios_ir.NodeId
    new_target: helios_ir.NodeId
    cur: helios_ir.BlockId
    // The bytecode being lowered: its block, its index in the block, its offset.
    bc: u32
    k: int
    pc: u32
    fs_eager: helios_ir.FrameStateId
    fs_lazy: helios_ir.FrameStateId
    fs_lazy_dest: u32
    // True while lowering a bytecode that does not fall through (`Throw`): its calls resume at the bytecode itself.
    no_next: bool
    fs_values: List[helios_ir.NodeId]
    // Per bytecode block: its graph block (made at its first edge), its first live-in value's index in `vals`, and
    // where the build stands with it (`BldNotYet`, `BldEntered`, `BldPassed`).
    bc_ir: List[helios_ir.BlockId]
    bc_vals: List[u32]
    bc_state: List[u8]
    vals: List[helios_ir.NodeId]
    term_block: helios_ir.BlockId
    exc_block: helios_ir.BlockId
    handlers: List[helios_ir.BlockId]
    // The phis the builder made, for trivial-phi removal.
    phis: List[helios_ir.NodeId]
    deps: List[Assumption]
    const_refs: List[u32]
    marks: List[BuildMark]
    // Cluster function index for live RayIcCache / GlobalCell / Atomics lookups.
    fn_index: u32
    // True when lowering must emit Spectre index masks on elements/typed-array/atomic accesses.
    spectre_mask: bool
    // Data-cage offset mask for `Op.CageMask` (defaults to `vm.CompactDataMask`).
    data_cage_mask: u64
}

// The error an exhausted arena becomes (12 section 11's limit).
BldOom(): layout.CompileError {
    return helios_ir.LimitError()
}

// The error of a refusal by design: an op or control form graph building does not lower yet.
BldUnsupported(): layout.CompileError {
    return helios_ir.UnsupportedError()
}

/// A builder in `a` for `input` standing for `frame`. Allocates its lists; the prepass runs in the driver's steps.
export Builder.New(a: &Arena, input: CompileInput, frame: BuildFrame): Builder from a, input {
    rec := input.rec
    nregs := 1 + int(rec.param_count) + int(rec.reg_count)
    return Builder(
        arena: a,
        input: input,
        frame: frame,
        cfg: BuildCfg.New(a, nregs, rec.code.Len()),
        nregs: nregs,
        regs: List[helios_ir.NodeId].New(a),
        writes: List[BldWrite].New(a),
        args: List[helios_ir.NodeId].New(a),
        callee: helios_ir.NoNode,
        argc: helios_ir.NoNode,
        new_target: helios_ir.NoNode,
        cur: helios_ir.NoBlock,
        bc: BuildNoBc,
        k: 0,
        pc: 0,
        fs_eager: helios_ir.NoFrameState,
        fs_lazy: helios_ir.NoFrameState,
        fs_lazy_dest: helios_ir.NoReg,
        no_next: false,
        fs_values: List[helios_ir.NodeId].New(a),
        bc_ir: List[helios_ir.BlockId].New(a),
        bc_vals: List[u32].New(a),
        bc_state: List[u8].New(a),
        vals: List[helios_ir.NodeId].New(a),
        term_block: frame.term_block,
        exc_block: frame.exc_block,
        handlers: List[helios_ir.BlockId].New(a),
        phis: List[helios_ir.NodeId].New(a),
        deps: List[Assumption].New(a),
        const_refs: List[u32].New(a),
        marks: List[BuildMark].New(a),
        fn_index: 0,
        spectre_mask: false,
        data_cage_mask: vm.CompactDataMask,
    )
}

/// Sets the cluster data-cage offset mask used for `Op.CageMask` (defaults to `vm.CompactDataMask`).
export Builder.SetDataCageMask(mut self, mask: u64) {
    self.data_cage_mask = mask
}

/// The cluster data-cage offset mask used for `Op.CageMask`.
export Builder.DataCageMask(&self): u64 {
    return self.data_cage_mask
}

/// Sets the cluster function index used for live `RayIcCache` / `Atomics` feedback lookups (`O12A`).
export Builder.SetFnIndex(mut self, fn_index: u32) {
    self.fn_index = fn_index
}

/// The cluster function index of the frame being built (`0` by default).
export Builder.FnIndex(&self): u32 {
    return self.fn_index
}

/// Enables or disables Spectre index masking during Spectrum lowering.
export Builder.SetSpectreMask(mut self, on: bool) {
    self.spectre_mask = on
}

/// True when lowering must emit Spectre index masks on elements/typed-array/atomic accesses.
export Builder.SpectreMask(&self): bool {
    return self.spectre_mask
}

/// Records public cage index `idx` in this compile's `const_refs` list for GC root tracing, deduplicated.
export Builder.AddConstRef(mut self, idx: u32): layout.CompileError!void {
    for r in self.const_refs.Items() {
        if r == idx {
            return
        }
    }
    self.const_refs.Push(idx) else { fail BldOom() }
}

/// The public cage indices embedded as `ConstIndex32` nodes during this build.
export Builder.ConstRefs(&self): []u32 from self {
    return self.const_refs.Items()
}

/// The code record.
export Builder.Record(&self): &lumen.CodeRecord from self {
    return self.input.rec
}

/// The frame this build stands for.
export Builder.Frame(&self): BuildFrame {
    return self.frame
}

/// The prepass's blocks, edges and liveness.
export Builder.Cfg(&self): &BuildCfg from self {
    return &self.cfg
}

/// The register count (1 + A + R).
export Builder.RegCount(&self): int {
    return self.nregs
}

/// The block the build appends to.
export Builder.Block(&self): helios_ir.BlockId {
    return self.cur
}

/// Makes `b` the block the build appends to (a lowering that makes blocks of its own ends in its continuation).
export Builder.SetBlock(mut self, b: helios_ir.BlockId) {
    self.cur = b
}

/// The offset of the bytecode being lowered.
export Builder.Pc(&self): u32 {
    return self.pc
}

/// The node of register `r` at the current bytecode's start. Fails on a register past the frame or one with no
/// value where the build stands (dead by the prepass's liveness, which a read contradicts).
export Builder.Reg(&self, r: int): layout.CompileError!helios_ir.NodeId {
    if r < 0 || r >= self.regs.Len() || self.regs[r] == helios_ir.NoNode {
        fail BldBad()
    }
    return self.regs[r]
}

/// Sets register `r` to `n` when the current bytecode ends (its reads and frame states see the old value).
export Builder.SetReg(mut self, r: int, n: helios_ir.NodeId): layout.CompileError!void {
    if r < 0 || r >= self.nregs || n == helios_ir.NoNode {
        fail BldBad()
    }
    self.writes.Push(BldWrite(reg: Trunc[u32](r), node: n)) else { fail BldOom() }
}

/// Sets register `r` to `n` now: for an entry that is filling the cursor (the default entry, an OSR or resume
/// entry's `OsrValue`s, an inliner's arguments) before the first bytecode.
export Builder.InitReg(mut self, r: int, n: helios_ir.NodeId): layout.CompileError!void {
    if r < 0 || r >= self.regs.Len() {
        fail BldBad()
    }
    self.regs[r] = n
}

/// Sets the header cells' nodes (an inliner's or an OSR entry's; `EnterDefault` sets the function's own).
export Builder.SetHeader(mut self, callee: helios_ir.NodeId, argc: helios_ir.NodeId, new_target: helios_ir.NodeId) {
    self.callee = callee
    self.argc = argc
    self.new_target = new_target
}

/// Readies the cursor (every register `NoNode`) and makes `b` the current block, for an entry that fills the
/// cursor itself with `InitReg` and `SetHeader` (an inlined callee, an OSR or resume entry).
export Builder.Enter(mut self, b: helios_ir.BlockId): layout.CompileError!void {
    self.regs.Clear()
    self.regs.Resize(self.nregs, helios_ir.NoNode) else { fail BldOom() }
    self.cur = b
}

/// Makes the graph's default entry block: `Param` nodes for the closure, `new_target`,
/// `argc`, `this` and the A declared arguments, and `undefined` for every local. `g` must be empty.
export Builder.EnterDefault(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    if g.BlockCount() != 0 {
        fail BldBad()
    }
    entry := try g.AddBlock()
    try self.Enter(entry)
    closure := try g.AddImm(entry, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    nt := try g.AddImm(entry, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    argc := try g.AddImm(entry, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    this := try g.AddImm(entry, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    self.SetHeader(closure, argc, nt)
    self.regs[0] = this
    a := int(self.input.rec.param_count)
    for i in 0..a {
        self.regs[1 + i] = try g.AddImm(entry, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + Trunc[u64](i), helios_ir.NoInputs)
    }
    if self.nregs > 1 + a {
        undef := try g.AddImm(entry, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
        for r in (1 + a)..self.nregs {
            self.regs[r] = undef
        }
    }
}

// ---- Frame states ----

// Fills `vals` with a frame state's values: the header cells `hdr` (callee, argc, new_target), `this` from register
// 0, and the cursor's node for every register of `live` but `this` and `pending` (`NoNode` for the rest).
BldStateValues(vals: mut List[helios_ir.NodeId], regs: []helios_ir.NodeId, hdr: [3]helios_ir.NodeId, live: []u64, pending: u32): layout.CompileError!void {
    if pending == 0 {
        // OCT: pending 'this' would name a header cell, which frame states do not permit.
        fail BldUnsupported()
    }
    if regs.Len() == 0 || (pending != helios_ir.NoReg && int(pending) >= regs.Len()) {
        fail BldBad()
    }
    vals.Clear()
    vals.Resize(helios_ir.FsRegs + regs.Len() - 1, helios_ir.NoNode) else { fail BldOom() }
    vals[helios_ir.FsCallee] = hdr[0]
    vals[helios_ir.FsArgc] = hdr[1]
    vals[helios_ir.FsNewTarget] = hdr[2]
    vals[helios_ir.FsThis] = regs[0]
    // Every live register but `this` (in the header) and the pending result, word by word.
    for w in 0..live.Len() {
        var bits := live[w]
        if w == 0 {
            bits = bits & ~u64(1)
        }
        for bits != 0 {
            r := w * 64 + math.TrailingZeros64(bits)
            bits = bits & (bits - 1)
            if r < regs.Len() && Trunc[u32](r) != pending {
                vals[BuildFsSlot(r)] = regs[r]
            }
        }
    }
}

/// The frame state at (`offset`, `pending`) naming the cursor's node for every register of `live` but `pending`,
/// and the header cells, in this build's frame (its code index and parent). O(registers).
export Builder.StateAt(mut self, g: mut helios_ir.Graph, offset: u32, live: []u64, pending: u32): layout.CompileError!helios_ir.FrameStateId {
    try BldStateValues(mut self.fs_values, self.regs.Items(), [self.callee, self.argc, self.new_target], live, pending)
    return try g.InternFrameState(self.frame.code, offset, self.frame.parent, pending, self.fs_values.Items())
}

// The frame state at (`offset`, `pending`) with the live set before instruction `k` of the current block (`k` =
// the count: its live-out), from the prepass's live table.
Builder.StateOfRow(mut self, g: mut helios_ir.Graph, offset: u32, k: int, pending: u32): layout.CompileError!helios_ir.FrameStateId {
    try BldStateValues(mut self.fs_values, self.regs.Items(), [self.callee, self.argc, self.new_target], self.cfg.LiveRow(self.bc, k), pending)
    return try g.InternFrameState(self.frame.code, offset, self.frame.parent, pending, self.fs_values.Items())
}

/// The frame state at the start of bytecode block `h` (a loop header's, for its back-edge poll) with the registers
/// live into it.
export Builder.StateAtBlock(mut self, g: mut helios_ir.Graph, h: u32): layout.CompileError!helios_ir.FrameStateId {
    try BldStateValues(mut self.fs_values, self.regs.Items(), [self.callee, self.argc, self.new_target], self.cfg.LiveIn(h), helios_ir.NoReg)
    return try g.InternFrameState(self.frame.code, self.cfg.StartPc(h), self.frame.parent, helios_ir.NoReg, self.fs_values.Items())
}

/// The eager frame state of the current bytecode: it resumes at the bytecode's start with the
/// registers live there. Interned once per bytecode.
export Builder.EagerState(mut self, g: mut helios_ir.Graph): layout.CompileError!helios_ir.FrameStateId {
    if self.fs_eager == helios_ir.NoFrameState {
        self.fs_eager = try self.StateOfRow(g, self.pc, self.k, helios_ir.NoReg)
    }
    return self.fs_eager
}

/// The lazy frame state of a call in the current bytecode: it resumes after the bytecode with the call's
/// result going to register `dest` (`helios_ir.NoReg` for none) and the registers live after it. A bytecode that
/// does not fall through (`Throw`) has no instruction after it in its flow, so its call resumes at the bytecode
/// itself, with the registers live before it (the eager state when `dest` is `NoReg`). Interned once per bytecode
/// and destination. OCTAVIAN: a terminating `Throw` has no following bytecode, so re-executing it re-throws the same value.
export Builder.LazyState(mut self, g: mut helios_ir.Graph, dest: u32): layout.CompileError!helios_ir.FrameStateId {
    if self.fs_lazy == helios_ir.NoFrameState || self.fs_lazy_dest != dest {
        if self.no_next {
            self.fs_lazy = try self.StateOfRow(g, self.pc, self.k, dest)
        } else {
            self.fs_lazy = try self.StateOfRow(g, self.cfg.NextPc(self.bc, self.k), self.k + 1, dest)
        }
        self.fs_lazy_dest = dest
    }
    return self.fs_lazy
}

// ---- Bytecode blocks, edges and phis ----

/// The graph block of bytecode block `t`, made at its first use.
export Builder.Target(mut self, g: mut helios_ir.Graph, t: u32): layout.CompileError!helios_ir.BlockId {
    if int(t) >= self.bc_ir.Len() {
        fail BldBad()
    }
    if self.bc_ir[int(t)] == helios_ir.NoBlock {
        b := try g.AddBlock()
        self.bc_ir[int(t)] = b
        if self.cfg.IsHandler(t) {
            self.handlers.Push(b) else { fail BldOom() }
        }
    }
    return self.bc_ir[int(t)]
}

/// Fills bytecode block `t`'s phis for its predecessor edges `lo..hi` (just made, all from one block), from the
/// cursor: the first edge records the values (a loop header's become phis); a later one fills each
/// phi, or makes one where its value differs from the recorded one. O(registers live into `t`). Fails on an edge
/// into a block whose turn in the reverse post-order has passed, unless it is an entered loop header (whose phis
/// exist): a backward jump other than `Loop`, or a retreating exceptional edge (LV13 rejects both), whose phi the
/// block's built nodes could never read, or into a block that would never be built.
export Builder.Arrive(mut self, g: mut helios_ir.Graph, t: u32, lo: int, hi: int): layout.CompileError!void {
    ir := try self.Target(g, t)
    live := self.cfg.LiveIn(t)
    first := self.bc_vals[int(t)] == BuildNoBc
    header := self.cfg.IsHeader(t)
    st := self.bc_state[int(t)]
    if st == BldPassed || (st == BldEntered && !header) {
        fail BldBad()
    }
    if first {
        self.bc_vals[int(t)] = Trunc[u32](self.vals.Len())
    }
    var k := int(self.bc_vals[int(t)])
    for w in 0..live.Len() {
        var bits := live[w]
        for bits != 0 {
            r := w * 64 + math.TrailingZeros64(bits)
            bits = bits & (bits - 1)
            v := self.regs[r]
            if v == helios_ir.NoNode {
                // A register live into t has no value: the prepass's liveness and the cursor disagree.
                fail BldBad()
            }
            if first {
                var x := v
                if header {
                    x = try g.AddPhi(ir, g.RepOf(v))
                    for s in lo..hi {
                        try g.SetInput(x, s, v)
                    }
                    self.phis.Push(x) else { fail BldOom() }
                }
                self.vals.Push(x) else { fail BldOom() }
            } else {
                try BldMerge(g, mut self.vals, mut self.phis, ir, k, lo, hi, v)
            }
            k += 1
        }
    }
}

// Merges value `v` of edges `lo..hi` into recorded value `k` (of `vals`) of graph block `ir`: a phi of `ir` takes it
// as those operands; a different value makes the phi.
BldMerge(g: mut helios_ir.Graph, vals: mut List[helios_ir.NodeId], phis: mut List[helios_ir.NodeId], ir: helios_ir.BlockId, k: int, lo: int, hi: int, v: helios_ir.NodeId): layout.CompileError!void {
    e := vals[k]
    if g.Op(e) == helios_ir.Op.Phi && g.NodeAt(e).block == ir {
        for s in lo..hi {
            try g.SetInput(e, s, v)
        }
        return
    }
    if e == v {
        return
    }
    // The first difference: a phi with the recorded value on every earlier edge.
    p := try g.AddPhi(ir, g.RepOf(e))
    for s in 0..lo {
        try g.SetInput(p, s, e)
    }
    for s in lo..hi {
        try g.SetInput(p, s, v)
    }
    vals[k] = p
    phis.Push(p) else { fail BldOom() }
}

/// Ends the current block with terminator `op` (`Jump`, `Branch`; operands `ins`) to bytecode blocks `targets`,
/// and fills each target's phis for its new edges. The current block is then unset.
export Builder.EndTo(mut self, g: mut helios_ir.Graph, op: helios_ir.Op, ins: []helios_ir.NodeId, targets: []u32): layout.CompileError!void {
    var succ: [2]helios_ir.BlockId = [helios_ir.NoBlock, helios_ir.NoBlock]
    if targets.Len() < 1 || targets.Len() > 2 {
        fail BldBad()
    }
    for i, t in targets {
        succ[i] = try self.Target(g, t)
    }
    from := self.cur
    _ = try g.SetTerminator(from, op, ins, succ[0..targets.Len()])
    // A target named twice got two edges, appended last to its predecessors.
    for i, t in targets {
        if i == 1 && t == targets[0] {
            continue
        }
        m := if targets.Len() == 2 && targets[0] == targets[1] { 2 } else { 1 }
        np := g.BlockAt(succ[i]).npreds
        try self.Arrive(g, t, int(np) - m, int(np))
    }
    self.cur = helios_ir.NoBlock
}

/// Ends the current block with an N-way `Op.Switch` over `Int32` selector `key_i32` with case keys `keys`
/// and bytecode block targets `targets` (`keys.Len()` case targets followed by the default target), filling each
/// target block's phis for all newly added predecessor edges (`O12A`).
export Builder.EndSwitch(mut self, g: mut helios_ir.Graph, key_i32: helios_ir.NodeId, keys: []u32, targets: []u32): layout.CompileError!void {
    if targets.Len() != keys.Len() + 1 {
        fail BldBad()
    }
    extra := try g.AddExtra(keys)
    var succ := self.arena.Slice[helios_ir.BlockId](targets.Len()) else { fail BldOom() }
    for i, t in targets {
        succ[i] = try self.Target(g, t)
    }
    from := self.cur
    term := try g.SetTerminator(from, helios_ir.Op.Switch, &[key_i32], succ[..])
    try g.SetImm(term, extra)
    for i, t in targets {
        var seen_earlier := false
        for j in 0..i {
            if targets[j] == t {
                seen_earlier = true
                break
            }
        }
        if seen_earlier {
            continue
        }
        var m := 0
        for j in i..targets.Len() {
            if targets[j] == t {
                m += 1
            }
        }
        np := g.BlockAt(succ[i]).npreds
        try self.Arrive(g, t, int(np) - m, int(np))
    }
    self.cur = helios_ir.NoBlock
}

/// Enters bytecode block `t`: its graph block becomes current and the cursor takes its live-in values
/// (every other register `NoNode`). O(registers).
export Builder.EnterBc(mut self, g: mut helios_ir.Graph, t: u32): layout.CompileError!void {
    ir := try self.Target(g, t)
    for r in 0..self.nregs {
        self.regs[r] = helios_ir.NoNode
    }
    if self.bc_vals[int(t)] != BuildNoBc {
        live := self.cfg.LiveIn(t)
        var k := int(self.bc_vals[int(t)])
        for w in 0..live.Len() {
            var bits := live[w]
            for bits != 0 {
                r := w * 64 + math.TrailingZeros64(bits)
                bits = bits & (bits - 1)
                self.regs[r] = self.vals[k]
                k += 1
            }
        }
    }
    self.bc = t
    self.k = 0
    self.cur = ir
    self.bc_state[int(t)] = BldEntered
}

/// Starts lowering instruction `k` (at `pc`) of the current bytecode block: resets the bytecode's frame states
/// and records where its nodes begin.
export Builder.BeginBytecode(mut self, g: &helios_ir.Graph, k: int, pc: u32): layout.CompileError!void {
    self.k = k
    self.pc = pc
    self.fs_eager = helios_ir.NoFrameState
    self.fs_lazy = helios_ir.NoFrameState
    self.no_next = false
    self.writes.Clear()
    mark := BuildMark(code: self.frame.code, pc: pc, first_node: Trunc[u32](g.NodeCount()), first_block: Trunc[u32](g.BlockCount()))
    self.marks.Push(mark) else { fail BldOom() }
}

/// Ends the current bytecode: its register writes take effect.
export Builder.EndBytecode(mut self) {
    for w in self.writes.Items() {
        self.regs[int(w.reg)] = w.node
    }
    self.writes.Clear()
}

// ---- Shared exits ----

// The block that returns TERM from every frame, made once.
Builder.TermBlock(mut self, g: mut helios_ir.Graph): layout.CompileError!helios_ir.BlockId {
    if self.term_block == helios_ir.NoBlock {
        self.term_block = try g.AddBlock()
        _ = try g.SetReturnSentinel(self.term_block, helios_ir.SentinelTerm)
    }
    return self.term_block
}

// The block an exception with no handler in this frame goes to: a `ReturnSentinel` of EXC, made once, or the
// inliner's block.
Builder.ExcBlock(mut self, g: mut helios_ir.Graph): layout.CompileError!helios_ir.BlockId {
    if self.exc_block == helios_ir.NoBlock {
        self.exc_block = try g.AddBlock()
        _ = try g.SetReturnSentinel(self.exc_block, helios_ir.SentinelExc)
    }
    return self.exc_block
}

/// Makes a call node `op` (immediate `imm`, operands `ins`, call flags `flags`, a `Tagged` result) in the current
/// block with the current bytecode's lazy frame state for destination `dest`. When the call may throw it is followed
/// by a sentinel test: a `Branch` on `TagTest(call, Sentinel)` to an out-of-line block that tests `Term`
/// first (TERM to the frame's `ReturnSentinel`, never a handler) and sends EXC to the innermost handler of
/// the bytecode (its phis filled from the cursor) or, with none, to the frame's EXC block; the build continues in a
/// new block. Returns the call node.
export Builder.Call(mut self, g: mut helios_ir.Graph, op: helios_ir.Op, imm: u64, ins: []helios_ir.NodeId, flags: u8, dest: u32): layout.CompileError!helios_ir.NodeId {
    fs := try self.LazyState(g, dest)
    c := try g.AddImm(self.cur, op, helios_ir.Rep.Tagged, imm, ins)
    return try self.FinishCall(g, c, flags, fs)
}

// `Call`'s tail for call node `c` just made in the current block: its flags, its lazy state `fs`, and, when it may
// throw, the sentinel test and its exceptional edge.
Builder.FinishCall(mut self, g: mut helios_ir.Graph, c: helios_ir.NodeId, flags: u8, fs: helios_ir.FrameStateId): layout.CompileError!helios_ir.NodeId {
    // A callee inlined under a protected call has an explicit EXC target
    // even if it has no protected ranges of its own.
    local := (flags & helios_ir.CallMayThrow) != 0 &&
        (self.cfg.Handler(self.bc) != BuildNoBc || self.frame.exc_block != helios_ir.NoBlock)
    try g.SetFlags(c, if local { flags | helios_ir.CallLocalHandler } else { flags })
    try g.SetFrameState(c, fs)
    if (flags & helios_ir.CallMayThrow) == 0 {
        return c
    }
    out := try g.AddBlock()
    cont := try g.AddBlock()
    s := try g.AddImm(self.cur, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Sentinel)), &[c])
    _ = try g.SetBranch(self.cur, s, out, cont)
    t := try g.AddImm(out, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Term)), &[c])
    term := try self.TermBlock(g)
    h := self.cfg.Handler(self.bc)
    if h == BuildNoBc {
        exc := try self.ExcBlock(g)
        _ = try g.SetBranch(out, t, term, exc)
    } else {
        hb := try self.Target(g, h)
        _ = try g.SetBranch(out, t, term, hb)
        np := int(g.BlockAt(hb).npreds)
        try self.Arrive(g, h, np - 1, np)
    }
    self.cur = cont
    return c
}

// ---- Build metadata for verification and installation ----

/// The assumptions the build used (its code object's `deps`), each once.
export Builder.Deps(&self): []Assumption from self {
    return self.deps.Items()
}

/// The ledger words the build read, in bytecode order.
export Builder.Ledger(&self): []BuildSiteLedger from self {
    return self.cfg.Ledger()
}

/// Where each lowered bytecode's nodes begin, in lowering order.
export Builder.Marks(&self): []BuildMark from self {
    return self.marks.Items()
}

/// The graph blocks of the exception handlers the build reached.
export Builder.HandlerBlocks(&self): []helios_ir.BlockId from self {
    return self.handlers.Items()
}

impl BuildLiveness for Builder {
    LiveWords(&self, code: u32): int {
        return if code == self.frame.code { self.cfg.Words() } else { 0 }
    }

    LiveBefore(&self, code: u32, pc: u32, out: mut []u64): layout.CompileError!bool {
        if code != self.frame.code {
            return false
        }
        try self.cfg.LiveBefore(self.input.rec, pc, out)
        return true
    }
}
