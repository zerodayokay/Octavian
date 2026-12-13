// The lifted machine form of Helios O1 (engine docs 5.12; (2)): the scheduled SSA graph, one machine
// instruction per placed node, vreg `n` for node `n`, so linear scan (HX07) allocates over SSA values and is checked
// by the post-allocation rows and the allocation checker before any selector exists, and selection (HX13) reads the
// result per node.
//
// What a lifted instruction holds, for the placed node n of a block in the order given:
// - op: n's `Op` tag (a lifted function's opcodes are IR opcodes, not `MopX64`'s); node: n; imm: n's immediate;
// state: n's frame state;
// - operands: one use per input, in input order; then n's def when its representation is not `None`; then one
// use per value of its frame state's chain (innermost frame first, `NoNode` entries skipped), the values an exit
// there reads through its recipes (late for a call, which they must survive, early otherwise);
// - constraints: 5.12 step 2's fixed intervals (x64), so every allocation is one the selector can emit without a
// scratch: a division's dividend in `rax` and its result in `rax` (the quotient) or `rdx` (the remainder), with
// `rax` and `rdx` clobbered, and its divisor a late use in a register (so neither `rax` nor `rdx`, which the sign
// extension writes first, and no constant: `idiv` takes none); a variable shift count a late use in `rcx` (so the
// def, which the two-address `shl` writes, never takes `rcx`); a fast-path call's closure, `this` and arguments in
// `FastArgGpr`'s registers and further ones on the stack; a shim call's arguments in `ShimArgGpr`'s registers
// and further ones as late stack uses . Shim arguments are general-class words (J13) with C
// argument 0 reserved for `cx`;
// a call's result in `rax` (`xmm0`
// for a double); a return's value in `rax`; an allocation's inputs late uses, since the inline allocation stores
// them after its collecting slow path; every other use `Any` and every other def `Reg`;
// - flags and clobbers: a JS call `InstCallJs`, clobbering `JsCallClobbers`; a runtime, stub or generic call
// `InstCallShim`, clobbering `ShimCallClobbers` (and `r13` for a stub, its r0); `InstSafepoint` for a node
// `Graph.IsSafepoint` names, a JS call and a poll; `InstLazyExit` for a call or a poll with a frame state (a
// poll's exit is taken by the interrupt stub after its shim returns); `InstExit` for a check and an `Exit`; an
// allocation's or a poll's slow-path shim clobbers too; `InstTerminator` for a terminator.
// Phis are block parameters and phi operands edge arguments, edges in each block's successor order. A constant
// node's vreg holds its constant (`MachVreg.konst`), so an allocator may rematerialize it.

import layout

/// Lifts the placed nodes of `g`'s blocks in `order` (an emission order: every successor of a listed block listed
/// too) into a finished machine function for shim calls under `abi`, in `a`. O(nodes + operands + frame-state
/// entries + edges).
export MachLift(g: &Graph, order: []BlockId, abi: Abi, a: &Arena): layout.CompileError!MachFunc from a {
    var f := MachFunc.New(a, abi)
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        v := try f.AddVreg(g.RepOf(n), n)
        op := g.Op(n)
        if MachIsConst(op) {
            k := try f.AddConst(g.NodeAt(n).imm, g.RepOf(n))
            try f.SetVregConst(v, k)
        } else if op == Op.RematObject || op == Op.RematArguments {
            try f.SetVregVirtual(v)
        }
    }
    // The machine block of each IR block.
    var mb := a.Slice[u32](g.BlockCount()) else { fail MachOom() }
    for i in 0..mb.Len() {
        mb[i] = NoBlock
    }
    for k, b in order {
        if int(b) >= g.BlockCount() || mb[int(b)] != NoBlock {
            fail MachBad()
        }
        mb[int(b)] = Trunc[u32](k)
    }
    var args := List[Vreg].New(a)
    for b in order {
        _ = try f.StartBlock(b)
        var n := g.FirstPhi(b)
        for n != NoNode {
            try f.AddParam(n)
            n = g.Next(n)
        }
        n = g.First(b)
        for n != NoNode {
            try MachLiftNode(mut f, g, n)
            n = g.Next(n)
        }
        t := g.Terminator(b)
        if t == NoNode {
            fail MachBad()
        }
        try MachLiftNode(mut f, g, t)
        try MachLiftEdges(mut f, g, b, mb[..], mut args)
    }
    try f.Finish(a)
    return f
}

// True for the constant ops (a vreg that always holds its node's immediate).
MachIsConst(op: Op): bool {
    return match op {
        .ConstInt32 | .ConstUint32 | .ConstFloat64 | .ConstBit | .ConstWord64 | .ConstTagged | .ConstIndex32 { true }
        _ { false }
    }
}

// The edges of block `b`, one per successor in order, each passing the successor's phi operands for that edge.
MachLiftEdges(f: mut MachFunc, g: &Graph, b: BlockId, mb: []u32, args: mut List[Vreg]): layout.CompileError!void {
    succs := g.Succs(b)
    for k, s in succs {
        if mb[int(s)] == NoBlock {
            fail MachBad()
        }
        // The predecessor slot of s this edge feeds: the n-th occurrence of b, n counting earlier slots naming s.
        var nth := 0
        for i in 0..k {
            if succs[i] == s {
                nth += 1
            }
        }
        var slot := -1
        var seen := 0
        for i, p in g.Preds(s) {
            if p == b {
                if seen == nth {
                    slot = i
                    break
                }
                seen += 1
            }
        }
        if slot < 0 {
            fail MachBad()
        }
        args.Clear()
        var phi := g.FirstPhi(s)
        for phi != NoNode {
            args.Push(g.Input(phi, slot)) else { fail MachOom() }
            phi = g.Next(phi)
        }
        _ = try f.AddSucc(mb[int(s)], args.Items())
    }
}

// The host fast entry ids the Mach lift recognises are owned here, below `helios`, which aliases them
// (`helios.LowHostEntryBit`, `helios.LowHostRegExpDirect`, `helios.LowHostBuiltinDirect`), so both layers name one
// value.

/// The bit of a `CallFast` immediate that marks a host fast entry (06 B1), the rest being its host-table index.
export const MachHostEntryBit: u64 = u64(1) << 63

/// Synthetic host-fast entry id for direct Helios O2 `RegExp.prototype.{exec,test}` dispatch (`W2C`).
export const MachHostRegExpDirect: u32 = 0x5258_0001

/// Synthetic host-fast entry id of the direct builtin leaf: outside the host-function table's index
/// range and clear of `helios.LowHostProtoBit` and `helios.LowHostCreateClosureBit`, so no bit test claims it before
/// the equality tests every dispatcher makes first.
export const MachHostBuiltinDirect: u32 = 0x1B00_0001

/// Synthetic host-fast entry id of the direct `String(int32)` leaf: a `String` site whose callee a
/// `CheckFunction` guard already pinned, with an Int32 argument, so the leaf neither checks the callee nor runs
/// script. Clear of the same bits as `MachHostBuiltinDirect`.
export const MachHostInt32String: u32 = 0x1B00_0002

/// The Map method leaf stages four words in the caller's frame and passes
/// their address to the C shim. Each source is read before the call.
export const MachHostStagedSet: u32 = 0x1B00_0003

// Optional expected builtin indices occupy bits 32..62. The actual ABI
// depends on the host bit, the low 32-bit shim id and its operand count.
const HostShimMask: u64 = MachHostEntryBit | 0xFFFF_FFFF

MachIsStagedSet(g: &Graph, n: NodeId): bool {
    return g.Op(n) == Op.CallFast && (g.NodeAt(n).imm & HostShimMask) == (MachHostEntryBit | u64(MachHostStagedSet)) && g.InputCount(n) == 4
}

// Synthetic `CallFast` immediate for direct Helios O2 `RegExp.prototype.{exec,test}` shim dispatch (`W3B`).
const MachHostRegExpDirectImm: u64 = MachHostEntryBit | u64(MachHostRegExpDirect)

// Synthetic `CallFast` immediate for the direct Helios O2 builtin shim.
const MachHostBuiltinDirectImm: u64 = MachHostEntryBit | u64(MachHostBuiltinDirect)

// Synthetic `CallFast` immediate for the direct `String(int32)` leaf.
const MachHostInt32StringImm: u64 = MachHostEntryBit | u64(MachHostInt32String)

// True when `n` is a 3-input (`callee`, `this`, `arg0`) direct host fast call lowered to a C-ABI shim: the RegExp
// leaf (`W3B`), the builtin leaf or the `String(int32)` leaf.
MachIsRegExpDirectFastCall(g: &Graph, n: NodeId): bool {
    nd := g.NodeAt(n)
    return nd.op == Op.CallFast &&
        (nd.imm == MachHostRegExpDirectImm || (nd.imm & HostShimMask) == MachHostBuiltinDirectImm || nd.imm == MachHostInt32StringImm) &&
        g.InputCount(n) == 3
}

// The flags and clobbers of node `n`'s lifted instruction.
MachLiftShape(g: &Graph, n: NodeId, abi: Abi): MachShape {
    nd := g.NodeAt(n)
    info := Info(nd.op)
    var flags: u16 = 0
    var clobbers := RegSet.None()
    if info.terminator {
        flags |= InstTerminator
    }
    if info.effect == Effect.Check || nd.op == Op.Exit {
        flags |= InstExit
    }
    if g.IsSafepoint(n) {
        flags |= InstSafepoint
    }
    match nd.op {
        .CallJs | .ConstructJs {
            // A JS call is always a safepoint (3.8's table), whatever its flags say.
            flags |= InstCallJs | InstSafepoint
            clobbers = JsCallClobbers()
        }
        .CallFast {
            if MachIsRegExpDirectFastCall(g, n) || MachIsStagedSet(g, n) {
                // Both shims preserve C-ABI callee-saved non-reference registers and need a full GC safepoint.
                flags |= InstCallShim | InstSafepoint
                clobbers = ShimCallClobbers(abi)
            } else {
                flags |= InstCallJs | InstSafepoint
                clobbers = JsCallClobbers()
            }
        }
        .CallRuntime | .CallGeneric {
            flags |= InstCallShim
            clobbers = ShimCallClobbers(abi)
        }
        .CallStub {
            flags |= InstCallShim
            clobbers = ShimCallClobbers(abi).Union(RegSet.OfGpr(Gpr.R13))
        }
        .Poll {
            flags |= InstSafepoint
            clobbers = ShimCallClobbers(abi)
        }
        .Int32Div | .Int32Mod | .Int32DivChecked | .Int32ModChecked {
            clobbers = RegSet.OfGpr(Gpr.Rax).Union(RegSet.OfGpr(Gpr.Rdx))
        }
        _ {
            if info.effect == Effect.Alloc {
                clobbers = ShimCallClobbers(abi)
            }
        }
    }
    if info.effect == Effect.Call && nd.frame_state != NoFrameState {
        flags |= InstLazyExit
    }
    return MachShape(flags: flags, clobbers: clobbers)
}

// An instruction's flags and clobbers.
struct MachShape {
    flags: u16
    clobbers: RegSet
}

// Appends `OperandKind.Use` operands for every leaf (non-`Remat*`) field input reachable from `RematObject` node `root`
// so `BacktrackAlloc` keeps every scalar-replaced field value live at the exiting instruction (`bta_exit.mk`).
MachAddRematFields(f: mut MachFunc, g: &Graph, root: NodeId, pos: OperandPos, seen: mut []NodeId, nseen: mut int): layout.CompileError!void {
    for k in 0..*nseen {
        if seen[k] == root {
            return
        }
    }
    if *nseen < seen.Len() {
        seen[*nseen] = root
        *nseen += 1
    } else {
        return
    }
    for k in 0..g.InputCount(root) {
        d := g.Input(root, k)
        if d == NoNode || int(d) >= g.NodeCount() || g.IsDead(d) {
            continue
        }
        op := g.Op(d)
        if op == Op.RematObject || op == Op.RematArguments {
            try MachAddRematFields(f, g, d, pos, seen, nseen)
        } else {
            try f.AddOperand(MachOperand(vreg: d, kind: OperandKind.Use, pos: pos, constraint: Constraint.Any, aux: 0, loc: Location.None()))
        }
    }
}

// Lifts node `n` into one instruction of the current block.
MachLiftNode(f: mut MachFunc, g: &Graph, n: NodeId): layout.CompileError!void {
    nd := g.NodeAt(n)
    shape := MachLiftShape(g, n, f.Abi())
    i := try f.AddInst(u16(nd.op), nd.imm, shape.flags, shape.clobbers.Minus(MachDefRegs(g, n)))
    try f.SetInstNode(i, n)
    try f.SetInstState(i, nd.frame_state)
    for k in 0..g.InputCount(n) {
        d := g.Input(n, k)
        if d == NoNode {
            fail MachBad()
        }
        u := try MachUseOf(g, n, k, f.Abi())
        try f.AddOperand(MachOperand(vreg: d, kind: OperandKind.Use, pos: u.pos, constraint: u.c, aux: 0, loc: u.loc))
    }
    if nd.rep != Rep.None {
        r := MachDefConstraint(g, n)
        if r.IsNone() {
            try f.Def(n, Constraint.Reg)
        } else {
            try f.DefFixed(n, r)
        }
    }
    late := Info(nd.op).effect == Effect.Call
    pos := if late { OperandPos.Late } else { OperandPos.Early }
    // Keep `RematObject` leaf field inputs live BEFORE the frame-state operands so the tail `ops.Len - live`
    // stays in exact 1-to-1 lockstep with `bta_exit.mk` and `rows_recipe.mk`.
    // Capacity matches `PeaMaxVirtual == 64` .
    var remat_seen: [64]NodeId = [NoNode; 64]
    var n_remat_seen := 0
    var rfs := nd.frame_state
    for rfs != NoFrameState {
        st := g.FrameStateAt(rfs)
        for k in 0..int(st.nvalues) {
            d := g.FrameStateValue(rfs, k)
            if d != NoNode && int(d) < g.NodeCount() && !g.IsDead(d) && (g.Op(d) == Op.RematObject || g.Op(d) == Op.RematArguments) {
                try MachAddRematFields(f, g, d, pos, mut remat_seen, mut n_remat_seen)
            }
        }
        rfs = st.parent
    }
    var fs := nd.frame_state
    for fs != NoFrameState {
        st := g.FrameStateAt(fs)
        for k in 0..int(st.nvalues) {
            d := g.FrameStateValue(fs, k)
            if d == NoNode {
                continue
            }
            try f.AddOperand(MachOperand(vreg: d, kind: OperandKind.Use, pos: pos, constraint: Constraint.Any, aux: 0, loc: Location.None()))
        }
        fs = st.parent
    }
}

// How input `k` of node `n` is used (5.12 step 2; see the file comment).
struct MachUse {
    c: Constraint
    loc: Location
    pos: OperandPos
}

// An early use fixed in `r`.
MachUseIn(r: Gpr): MachUse {
    return MachUse(c: Constraint.Fixed, loc: Location.InGpr(r), pos: OperandPos.Early)
}

// The use of input `k` of node `n`; fails on a shim argument that is no general-class word (J13).
MachUseOf(g: &Graph, n: NodeId, k: int, abi: Abi): layout.CompileError!MachUse {
    any := MachUse(c: Constraint.Any, loc: Location.None(), pos: OperandPos.Early)
    stack := MachUse(c: Constraint.Stack, loc: Location.None(), pos: OperandPos.Late)
    op := g.Op(n)
    rx_direct := MachIsRegExpDirectFastCall(g, n)
    shim := op == Op.CallRuntime || op == Op.CallStub || op == Op.CallGeneric || rx_direct || MachIsStagedSet(g, n)
    if shim && g.RepOf(g.Input(n, k)).Class() != RegClass.General {
        fail MachBad()
    }
    return match op {
        .Int32Div | .Int32Mod | .Int32DivChecked | .Int32ModChecked {
            if k == 0 { MachUseIn(Gpr.Rax) } else { MachUse(c: Constraint.Reg, loc: Location.None(), pos: OperandPos.Late) }
        }
        .Int32Shl | .Int32Sar | .Int32Shr | .Word64Shl | .Word64Shr {
            if k == 1 && !MachIsConst(g.Op(g.Input(n, 1))) {
                MachUse(c: Constraint.Fixed, loc: Location.InGpr(Gpr.Rcx), pos: OperandPos.Late)
            } else {
                any
            }
        }
        .CallFast {
            if MachIsStagedSet(g, n) {
                // Map.set(k, k) may reuse one location. No input needs a
                // fixed register because the caller copies each into a slot.
                any
            } else if rx_direct {
                if r := ShimArgGpr(abi, k + 1) { MachUseIn(r) } else { stack }
            } else {
                if r := FastArgGpr(k) { MachUseIn(r) } else { stack }
            }
        }
        .CallRuntime | .CallStub | .CallGeneric {
            if r := ShimArgGpr(abi, k + 1) { MachUseIn(r) } else { stack }
        }
        .Return { MachUseIn(Gpr.Rax) }
        _ {
            if Info(op).effect == Effect.Alloc {
                MachUse(c: Constraint.Any, loc: Location.None(), pos: OperandPos.Late)
            } else {
                any
            }
        }
    }
}

// The fixed location of node `n`'s def, `Location.None` for none.
MachDefConstraint(g: &Graph, n: NodeId): Location {
    return match g.Op(n) {
        .Int32Div | .Int32DivChecked { Location.InGpr(Gpr.Rax) }
        .Int32Mod | .Int32ModChecked { Location.InGpr(Gpr.Rdx) }
        .CallJs | .ConstructJs | .CallFast | .CallRuntime | .CallStub | .CallGeneric {
            if g.RepOf(n).Class() == RegClass.Xmm { Location.InXmm(0) } else { Location.InGpr(Gpr.Rax) }
        }
        _ { Location.None() }
    }
}

// The registers node `n`'s own def is fixed in (a clobber set never names them: the def is what survives there).
MachDefRegs(g: &Graph, n: NodeId): RegSet {
    if g.RepOf(n) == Rep.None {
        return RegSet.None()
    }
    return MachDefConstraint(g, n).Regs()
}
