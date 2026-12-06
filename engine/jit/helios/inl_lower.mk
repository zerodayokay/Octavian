// Why: Implements `BuildLowering` for monomorphic and shape-guarded polymorphic call-site inlining and inlined `CreateArgs` lowering.
// What: `InlineLowering[L, C]` (`New`, `BuildLowering`) and `InlineDecide`.
// How: Emits eager `CheckFunction`/`CheckSameRealm` guards (or `CheckTag` + `CheckShape` + `Op.Switch` over verified closure shapes for 2..4 O2 targets) before any side effect, pushes `InlRequest` frames onto `InlinePass`, wires return join phis and exception edges, and rejects unsupported frame-cell ops in inlined frames.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem

// One inlined call, for `InlinePass` to build: the callee, its code index and entry block, its frame, and the
// values its entry gives its registers.
struct InlRequest {
    fn_index: u32
    code: u32
    entry: helios_ir.BlockId
    frame: BuildFrame
    callee: helios_ir.NodeId
    // `this`, or `NoNode` for `undefined`.
    this: helios_ir.NodeId
    // The arguments passed, in order: `argc` of them from `arg_at` of the requests' argument list.
    arg_at: u32
    argc: u32
    depth: u8
    self_level: u8
}

/// The lowering of one frame of an inlining compile: see the file comment. `InlinePass` makes one per frame.
export view struct InlineLowering[L: BuildLowering + Plain, C: InlineCallees] {
    inner: L
    callees: &C
    limits: InlineLimits
    // The frame's depth, function and recursion level, and the compile's running total.
    caller: InlineCaller
    // The next code index to hand out (0 is the compiled function).
    next_code: u32
    // In an inlined frame, the arguments passed (its `arguments` object's values); empty for the compiled function.
    args: List[helios_ir.NodeId]
    inlined: bool
    // The calls this frame inlined, and their arguments (`InlRequest.arg_at`).
    reqs: List[InlRequest]
    req_args: List[helios_ir.NodeId]
}

// A call site's operands: the destination, the closure, `this` (`NoReg` for undefined), the argument run and the
// feedback slot.
struct InlSite {
    dest: u32
    fnr: u32
    thisr: u32
    run: u32
    argc: u32
    slot: u32
}

// The call site of `ins` (`Call d, fn, this, args, f` or `CallUndefThis d, fn, args, f`), or none for another op or
// operands of other kinds.
InlSiteOf(ins: &lumen.DecodedInstr): ?InlSite {
    o := &ins.operands
    var at := 2
    var thisr := helios_ir.NoReg
    if ins.op == ops.Op.Call {
        if o[2].kind != sem.OperandKind.Reg {
            return none
        }
        thisr = Trunc[u32](o[2].val)
        at = 3
    } else if ins.op != ops.Op.CallUndefThis {
        return none
    }
    if o[0].kind != sem.OperandKind.Reg || o[1].kind != sem.OperandKind.Reg || o[at].kind != sem.OperandKind.RegRun || o[at + 1].kind != sem.OperandKind.Slot {
        return none
    }
    if o[0].val < 0 || o[1].val < 0 || o[at].val < 0 || o[at + 1].val < 0 || o[2].val < 0 {
        return none
    }
    return some(InlSite(dest: Trunc[u32](o[0].val), fnr: Trunc[u32](o[1].val), thisr: thisr, run: Trunc[u32](o[at].val), argc: o[at].count, slot: Trunc[u32](o[at + 1].val)))
}

/// The policy's answer for a call site with profile `prof` and recorded ledger word `ledger`, called with `argc`
/// arguments from `caller`: the site conditions, then the callee conditions of every target in order (a
/// polymorphic site is inlined only when every arm is). O(targets), at most four.
export InlineDecide[C: InlineCallees](limits: &InlineLimits, caller: &InlineCaller, callees: &C, prof: &SiteProfile, ledger: u32, argc: u32): InlineRefusal {
    site := InlineSiteCheck(limits, prof, ledger)
    if site != InlineRefusal.Inlined {
        return site
    }
    var pending: u32 = 0
    for i in 0..int(prof.ntargets) {
        t := prof.targets[i]
        c := callees.Callee(t) else { return InlineRefusal.NoCallee }
        r := InlineCalleeCheck(limits, caller, t, &c, argc, pending)
        if r != InlineRefusal.Inlined {
            return r
        }
        pending += Trunc[u32](c.input.rec.code.Len())
    }
    return InlineRefusal.Inlined
}

impl[L: BuildLowering + Plain, C: InlineCallees] BuildLowering for InlineLowering[L, C] {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        if self.inlined && BldRow(ins).frame_cells {
            return try self.LowerFrameOp(b, g, cells, ins)
        }
        if site := InlSiteOf(ins) {
            if try self.LowerCall(b, g, cells, &site) {
                return helios_ir.NoNode
            }
        }
        return try self.inner.Lower(b, g, cells, ins)
    }
}

// An op of an inlined frame whose Row sets `frame_cells`: it reads or writes the running frame's own cells, and an
// inlined frame has no Lumen frame. `CreateArgs` is the inliner's; any other goes to `inner`, which must lower it
// from the builder's header nodes and registers (as `LoadCallee` reads `Builder.callee`).
//
// OCT: a generic call of such an op would run its frame-form fallback on the outermost activation's cells
// rather than the inlined frame's, so a lowering that leaves one in an inlined frame fails
// the compile (Unsupported), never miscompiles. O(nodes the bytecode made).
InlineLowering[L, C].LowerFrameOp[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
    if ins.op == ops.Op.CreateArgs {
        return try self.LowerArgs(b, g, ins)
    }
    first := g.NodeCount()
    r := try self.inner.Lower(b, g, cells, ins)
    generic := u64(ops.OpCode(ins.op))
    for i in first..g.NodeCount() {
        n := Trunc[u32](i)
        if g.Op(n) == helios_ir.Op.CallGeneric && g.NodeAt(n).imm == generic {
            fail BldUnsupported()
        }
    }
    return r
}

// CreateArgs in an inlined frame builds its arguments object from the arguments passed. Escape analysis
// may elide it and materialize it on exit.
// OCT: inlining supports the declared unmapped form with an empty parameter-cell run and no overflow arguments.
InlineLowering[L, C].LowerArgs(mut self, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
    d := ins.operands[0]
    mode := ins.operands[1]
    cells := ins.operands[2]
    rec := b.Record()
    if ins.operand_count != 3 || d.kind != sem.OperandKind.Reg || d.val < 0 || mode.val != i64(lumen.ArgsUnmapped) ||
        cells.kind != sem.OperandKind.RegRun || cells.count != 0 || rec.flags & lumen.FlagArgsMask != lumen.FlagArgsUnmapped ||
        self.args.Len() > int(rec.param_count) {
        fail BldUnsupported()
    }
    n := try g.Add(b.Block(), helios_ir.Op.AllocArguments, helios_ir.Rep.Index32, self.args.Items())
    obj := try g.AddImm(b.Block(), helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [n][..])
    try b.SetReg(int(d.val), obj)
    return helios_ir.NoNode
}

// Inlines call site `s` when the policy allows it, and says whether it did; a refused site makes no node.
// Supports both monomorphic calls (1 target: `CheckFunction` + `CheckSameRealm`) and shape-guarded polymorphic
// calls (2..4 targets under O2 when every target supplies a nonzero verified `closure_shape`).
InlineLowering[L, C].LowerCall[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, s: &InlSite): layout.CompileError!bool {
    prof := b.input.Profile(s.slot)
    ledger := BuildLedgerAt(b.Ledger(), b.frame.code, b.pc)
    if InlineDecide(&self.limits, &self.caller, self.callees, &prof, ledger, s.argc) != InlineRefusal.Inlined {
        return false
    }
    n := int(prof.ntargets)
    if n == 1 {
        return try self.LowerMonoCall(b, g, cells, s, prof.targets[0])
    }
    return try self.LowerPolyCall(b, g, cells, s, &prof, ledger)
}

InlineLowering[L, C].LowerMonoCall[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, s: &InlSite, target: u32): layout.CompileError!bool {
    fnv := try b.Reg(int(s.fnr))
    this := if s.thisr == helios_ir.NoReg { helios_ir.NoNode } else { try b.Reg(int(s.thisr)) }
    arg_at := Trunc[u32](self.req_args.Len())
    for i in 0..int(s.argc) {
        self.req_args.Push(try b.Reg(int(s.run) + i)) else { fail BldOom() }
    }
    // Step 1: the guards, before any effect of the bytecode.
    try InlGuard(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, fnv, u64(target))
    try InlGuard(b, g, cells, helios_ir.CheckKind.SameRealm, helios_ir.Op.CheckSameRealm, fnv, 0)
    // Step 2: the caller's state and the callee's return, EXC and TERM targets.
    parent := try b.LazyState(g, s.dest)
    join := try g.AddBlock()
    phi := try g.AddPhi(join, helios_ir.Rep.Tagged)
    // The join phi belongs to the caller's continuation, so the caller's trivial-phi sweep handles it.
    b.phis.Push(phi) else { fail BldOom() }
    exc := try InlExcTarget(b, g)
    term := try b.TermBlock(g)
    // Step 3: request the callee's build at the guarded entry.
    entry := try g.AddBlock()
    _ = try g.SetJump(b.Block(), entry)
    c := self.callees.Callee(target) else { fail BldBad() }
    frame := BuildFrame(code: self.next_code, parent: parent, pending: s.dest, ret_block: join, ret_phi: phi, exc_block: exc, term_block: term)
    level := if target == self.caller.fn_index { self.caller.self_level + 1 } else { 0 }
    req := InlRequest(fn_index: target, code: self.next_code, entry: entry, frame: frame, callee: fnv, this: this, arg_at: arg_at, argc: s.argc, depth: self.caller.depth + 1, self_level: level)
    self.reqs.Push(req) else { fail BldOom() }
    self.next_code += 1
    self.caller.total += Trunc[u32](c.input.rec.code.Len())
    b.SetBlock(join)
    try b.SetReg(int(s.dest), phi)
    return true
}

// Shape-guarded polymorphic inlining (2..4 targets, O2): proves `fnv` is a live closure via `CheckTag(Object)` +
// `CheckShape(closure_shapes)` before loading `layout.ClosureFunctionIndex`, then dispatches with
// `Op.Switch` and guards every arm with `CheckFunction` + dominating `CheckSameRealm`.
InlineLowering[L, C].LowerPolyCall[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, s: &InlSite, prof: &SiteProfile, ledger: u32): layout.CompileError!bool {
    n := int(prof.ntargets)
    if n < 2 || n > 4 {
        return false
    }
    if (ledger & (BuildLedgerBit(helios_ir.CheckKind.Object) | BuildLedgerBit(helios_ir.CheckKind.Shape))) != 0 {
        return false
    }
    var shapes: [4]u32 = [0; 4]
    var nshapes := 0
    for i in 0..n {
        // Reject duplicate target function indices before emitting `Op.Switch`.
        for j in 0..i {
            if prof.targets[j] == prof.targets[i] {
                return false
            }
        }
        c := self.callees.Callee(prof.targets[i]) else { return false }
        sh := c.closure_shape.Raw()
        if sh == 0 {
            // Refuse polymorphic load when closure shape is unproved or non-function.
            return false
        }
        var dup := false
        for j in 0..nshapes {
            if shapes[j] == sh {
                dup = true
                break
            }
        }
        if !dup {
            shapes[nshapes] = sh
            nshapes += 1
        }
    }
    fnv := try b.Reg(int(s.fnr))
    this := if s.thisr == helios_ir.NoReg { helios_ir.NoNode } else { try b.Reg(int(s.thisr)) }
    arg_at := Trunc[u32](self.req_args.Len())
    for i in 0..int(s.argc) {
        self.req_args.Push(try b.Reg(int(s.run) + i)) else { fail BldOom() }
    }
    // Step 1: prove `fnv` is a live closure object in this realm before loading its immutable function index.
    try InlGuard(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, fnv, u64(u8(helios_ir.TagKind.Object)))
    obj := try g.Add(b.Block(), helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [fnv][..])
    shape_extra := try g.AddExtra(shapes[0..nshapes])
    try InlGuard(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, shape_extra)
    try InlGuard(b, g, cells, helios_ir.CheckKind.SameRealm, helios_ir.Op.CheckSameRealm, fnv, 0)
    fn_idx := try g.AddImm(b.Block(), helios_ir.Op.LoadField, helios_ir.Rep.Int32, u64(layout.ClosureFunctionIndex), [obj][..])
    try g.SetLocs(fn_idx, helios_ir.LocSet.Empty())

    // Step 2: prepare shared join, handler, and eager IcMiss exit block.
    eager := try b.EagerState(g)
    parent := try b.LazyState(g, s.dest)
    join := try g.AddBlock()
    phi := try g.AddPhi(join, helios_ir.Rep.Tagged)
    b.phis.Push(phi) else { fail BldOom() }
    exc := try InlExcTarget(b, g)
    term := try b.TermBlock(g)
    miss_blk := try g.AddBlock()
    mx := try g.SetExit(miss_blk, helios_ir.CheckKind.IcMiss, eager)
    try g.SetSite(mx, b.frame.code, b.pc)

    var arms: [4]helios_ir.BlockId = [helios_ir.NoBlock; 4]
    var entries: [4]helios_ir.BlockId = [helios_ir.NoBlock; 4]
    var succs: [5]helios_ir.BlockId = [helios_ir.NoBlock; 5]
    for i in 0..n {
        arms[i] = try g.AddBlock()
        entries[i] = try g.AddBlock()
        succs[i] = arms[i]
    }
    succs[n] = miss_blk
    sw_extra := try g.AddExtra(prof.targets[0..n])
    sw := try g.SetTerminator(b.Block(), helios_ir.Op.Switch, [fn_idx][..], succs[0..n + 1])
    try g.SetImm(sw, sw_extra)

    // Step 3: emit each arm's `CheckFunction` guard and schedule its callee build.
    for i in 0..n {
        target := prof.targets[i]
        b.SetBlock(arms[i])
        try InlGuard(b, g, cells, helios_ir.CheckKind.Function, helios_ir.Op.CheckFunction, fnv, u64(target))
        _ = try g.SetJump(arms[i], entries[i])
        c := self.callees.Callee(target) else { fail BldBad() }
        frame := BuildFrame(code: self.next_code, parent: parent, pending: s.dest, ret_block: join, ret_phi: phi, exc_block: exc, term_block: term)
        level := if target == self.caller.fn_index { self.caller.self_level + 1 } else { 0 }
        req := InlRequest(fn_index: target, code: self.next_code, entry: entries[i], frame: frame, callee: fnv, this: this, arg_at: arg_at, argc: s.argc, depth: self.caller.depth + 1, self_level: level)
        self.reqs.Push(req) else { fail BldOom() }
        self.next_code += 1
        self.caller.total += Trunc[u32](c.input.rec.code.Len())
    }
    b.SetBlock(join)
    try b.SetReg(int(s.dest), phi)
    return true
}

// Makes the guard `op` of kind `kind` on `v` (immediate `imm`) in the current block. The policy refused a site
// whose ledger holds the kind, and no validity cell proves these facts, so the speculation is always a guard.
InlGuard[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, kind: helios_ir.CheckKind, op: helios_ir.Op, v: helios_ir.NodeId, imm: u64): layout.CompileError!void {
    s := SpecGuard(kind, op, v, imm)
    r := try b.Speculate(g, cells, &s)
    if r.outcome != SpecOutcome.Guarded {
        fail BldBad()
    }
}

// Where an exception the callee does not catch goes: the caller's handler of the call bytecode, through an
// edge that fills the handler's phis from the caller's registers at the call (the callee cannot change them), or,
// with none, out of the caller's frame (its EXC block). The callee's own sentinel tests send TERM elsewhere first.
InlExcTarget(b: mut Builder, g: mut helios_ir.Graph): layout.CompileError!helios_ir.BlockId {
    h := b.cfg.Handler(b.bc)
    if h == BuildNoBc {
        return try b.ExcBlock(g)
    }
    x := try g.AddBlock()
    hb := try b.Target(g, h)
    _ = try g.SetJump(x, hb)
    np := int(g.BlockAt(hb).npreds)
    try b.Arrive(g, h, np - 1, np)
    return x
}
