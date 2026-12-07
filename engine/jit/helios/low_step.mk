// A Spectrum case as Helios IR (engine docs 5.7's table, 03 3.4): each step becomes its node, with its effect
// from the step's declaration (X2): a read names the field class it reads, a write carries the reference-store
// barrier (CT6.4), an allocation is an `Alloc` node, a runtime call is a `Call` with its `RtEffects` row's flags. The
// step-to-op table is status/L3-HE0-helios-ir-interp.md's "Spectrum steps in helios_ir". The plan (low_plan.mk) has
// already admitted every step, so a step this file does not know is an internal error.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.sem
import oct_heap.cage
import oct_heap.word
import oct_object.elements

// Lowers pick `pick` from the current block: its steps, then its result as a path into the join.
LowEmitCase(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, rows: &LowRows, ins: &lumen.DecodedInstr, pick: &LowPick): layout.CompileError!void {
    r := LowCaseSteps(&*st, int(pick.case)) else { fail LowBad() }
    // Stubs of one case share its value ids: a node an earlier stub made after its first guard does not dominate this
    // stub's entry, so its values start empty (the operands' register nodes, which dominate everything, stay).
    for k in r[0]..r[1] {
        st.vals[int(rows.steps[k].result.id)] = LowNoVal()
    }
    var from := r[0]
    if st.pre_node != helios_ir.NoNode {
        // The prelude made this pick's first guard (icx.mk).
        st.vals[int(rows.steps[from].result.id)].node = st.pre_node
        from += 1
    }
    for k in from..r[1] {
        s := &rows.steps[k]
        match s.op {
            .ParamStep {
                // The stub's params are its case's `Param`s in record order (03 3.7); J5: they become constants.
                st.vals[int(s.result.id)].konst = pick.stub.Param(st.ordinals[k])
                st.vals[int(s.result.id)].is_konst = true
            }
            .AttachStep {}
            .ReturnVal {
                try LowAddPred(st, b.Block(), try LowNodeOf(st, b, g, ins, s.args[0]))
                return
            }
            _ {
                try LowEmitStep(st, b, g, ins, s)
            }
        }
    }
    fail LowBad()
}

// The node of value `v`: an earlier step's, a lazy shape's load, or the instruction's operand (a register's node, an
// immediate's int32 word; an immediate is made at each use, so it dominates it whichever pick reads it).
LowNodeOf(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, v: sem.Val): layout.CompileError!helios_ir.NodeId {
    e := st.vals[int(v.id)]
    if e.node != helios_ir.NoNode {
        return e.node
    }
    if e.obj != helios_ir.NoNode {
        return try LowShapeNode(st, g, b.Block(), v, e.obj)
    }
    if !v.is_operand || int(v.operand) >= int(ins.operand_count) {
        fail LowBad()
    }
    o := ins.operands[int(v.operand)]
    if o.kind == sem.OperandKind.Imm {
        return try g.AddImm(b.Block(), helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(Trunc[i32](o.val)), helios_ir.NoInputs)
    }
    n := try b.Reg(int(o.val))
    st.vals[int(v.id)].node = n
    return n
}

// The constant of stub param `v`.
LowKonst(st: &LowState, v: sem.Val): layout.CompileError!u64 {
    e := st.vals[int(v.id)]
    if !e.is_konst {
        fail LowBad()
    }
    return e.konst
}

// Sets the node of the value step `s` defines.
LowSet(st: mut LowState, s: &sem.Step, n: helios_ir.NodeId) {
    st.vals[int(s.result.id)].node = n
}

// A node of `op` over the nodes of `s`'s first `n` operands, as `s`'s value.
LowPure(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step, op: helios_ir.Op, rep: helios_ir.Rep, n: int): layout.CompileError!void {
    var a: [2]helios_ir.NodeId = [helios_ir.NoNode, helios_ir.NoNode]
    for i in 0..n {
        a[i] = try LowNodeOf(st, b, g, ins, s.args[i])
    }
    LowSet(st, s, try g.Add(b.Block(), op, rep, a[0..n]))
}

// A comparison of `s`'s operands by `op`, swapped for `>` and `>=` (exact for NaN too: x > y is y < x).
LowCmp(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step, op: helios_ir.Op, swap: bool): layout.CompileError!void {
    x := try LowNodeOf(st, b, g, ins, s.args[0])
    y := try LowNodeOf(st, b, g, ins, s.args[1])
    pair := if swap { [y, x] } else { [x, y] }
    LowSet(st, s, try g.Add(b.Block(), op, helios_ir.Rep.Bit, pair[..]))
}

// Lowers value or guard step `s` (03 3.4's families, in its order).
LowEmitStep(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step): layout.CompileError!void {
    if sem.IsGuardStep(s.op) {
        try LowEmitGuard(st, b, g, ins, s)
        return
    }
    match s.op {
        .AddOverflow | .SubOverflow | .MulOverflow | .DivExact | .ModInt | .NegOverflow | .IncOverflow | .DecOverflow | .Shr {
            try LowEmitOverflow(st, b, g, ins, s)
        }
        .BitAnd { try LowPure(st, b, g, ins, s, helios_ir.Op.Int32And, helios_ir.Rep.Int32, 2) }
        .BitOr { try LowPure(st, b, g, ins, s, helios_ir.Op.Int32Or, helios_ir.Rep.Int32, 2) }
        .BitXor { try LowPure(st, b, g, ins, s, helios_ir.Op.Int32Xor, helios_ir.Rep.Int32, 2) }
        .Shl { try LowPure(st, b, g, ins, s, helios_ir.Op.Int32Shl, helios_ir.Rep.Int32, 2) }
        .Sar { try LowPure(st, b, g, ins, s, helios_ir.Op.Int32Sar, helios_ir.Rep.Int32, 2) }
        .BitNot { try LowPure(st, b, g, ins, s, helios_ir.Op.Int32Not, helios_ir.Rep.Int32, 1) }
        .CmpEqI { try LowCmp(st, b, g, ins, s, helios_ir.Op.Int32Eq, false) }
        .CmpNeI { try LowCmp(st, b, g, ins, s, helios_ir.Op.Int32Ne, false) }
        .CmpLtI { try LowCmp(st, b, g, ins, s, helios_ir.Op.Int32Lt, false) }
        .CmpLeI { try LowCmp(st, b, g, ins, s, helios_ir.Op.Int32Le, false) }
        .CmpGtI { try LowCmp(st, b, g, ins, s, helios_ir.Op.Int32Lt, true) }
        .CmpGeI { try LowCmp(st, b, g, ins, s, helios_ir.Op.Int32Le, true) }
        .CmpEqF { try LowCmp(st, b, g, ins, s, helios_ir.Op.Float64Eq, false) }
        .CmpNeF { try LowCmp(st, b, g, ins, s, helios_ir.Op.Float64Ne, false) }
        .CmpLtF { try LowCmp(st, b, g, ins, s, helios_ir.Op.Float64Lt, false) }
        .CmpLeF { try LowCmp(st, b, g, ins, s, helios_ir.Op.Float64Le, false) }
        .CmpGtF { try LowCmp(st, b, g, ins, s, helios_ir.Op.Float64Lt, true) }
        .CmpGeF { try LowCmp(st, b, g, ins, s, helios_ir.Op.Float64Le, true) }
        .CmpNeB { try LowCmp(st, b, g, ins, s, helios_ir.Op.BitXor, false) }
        .CmpEqB {
            try LowCmp(st, b, g, ins, s, helios_ir.Op.BitXor, false)
            LowSet(st, s, try g.Add(b.Block(), helios_ir.Op.BitNot, helios_ir.Rep.Bit, [st.vals[int(s.result.id)].node][..]))
        }
        .NotBool { try LowPure(st, b, g, ins, s, helios_ir.Op.BitNot, helios_ir.Rep.Bit, 1) }
        .AddF { try LowPure(st, b, g, ins, s, helios_ir.Op.Float64Add, helios_ir.Rep.Float64, 2) }
        .SubF { try LowPure(st, b, g, ins, s, helios_ir.Op.Float64Sub, helios_ir.Rep.Float64, 2) }
        .MulF { try LowPure(st, b, g, ins, s, helios_ir.Op.Float64Mul, helios_ir.Rep.Float64, 2) }
        .DivF { try LowPure(st, b, g, ins, s, helios_ir.Op.Float64Div, helios_ir.Rep.Float64, 2) }
        .ModF { try LowPure(st, b, g, ins, s, helios_ir.Op.Float64Mod, helios_ir.Rep.Float64, 2) }
        .ExpF { try LowPure(st, b, g, ins, s, helios_ir.Op.Float64Pow, helios_ir.Rep.Float64, 2) }
        .NegF { try LowPure(st, b, g, ins, s, helios_ir.Op.Float64Neg, helios_ir.Rep.Float64, 1) }
        .IncF | .DecF {
            x := try LowNodeOf(st, b, g, ins, s.args[0])
            one := try g.AddImm(b.Block(), helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, f64.Bits(1.0), helios_ir.NoInputs)
            op := if s.op == sem.StepOp.IncF { helios_ir.Op.Float64Add } else { helios_ir.Op.Float64Sub }
            LowSet(st, s, try g.Add(b.Block(), op, helios_ir.Rep.Float64, [x, one][..]))
        }
        .ToInt32F { try LowPure(st, b, g, ins, s, helios_ir.Op.TruncateFloat64ToInt32, helios_ir.Rep.Int32, 1) }
        .Int32ToF { try LowPure(st, b, g, ins, s, helios_ir.Op.Int32ToFloat64, helios_ir.Rep.Float64, 1) }
        _ { try LowEmitValueStep(st, b, g, ins, s) }
    }
}

// Lowers the boxing, value, memory, allocation and call steps.
LowEmitValueStep(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step): layout.CompileError!void {
    blk := b.Block()
    match s.op {
        .BoxInt32 { try LowPure(st, b, g, ins, s, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, 1) }
        .BoxUint32 {
            w := try LowNodeOf(st, b, g, ins, s.args[0])
            lo := try g.Add(blk, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [w][..])
            u := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [lo][..])
            LowSet(st, s, try g.Add(blk, helios_ir.Op.BoxUint32, helios_ir.Rep.Tagged, [u][..]))
        }
        .BoxDouble { try LowPure(st, b, g, ins, s, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, 1) }
        .BoxBool { try LowPure(st, b, g, ins, s, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, 1) }
        .BoxObj { try LowBoxRef(st, b, g, ins, s, helios_ir.TagKind.Object) }
        .BoxStr { try LowBoxRef(st, b, g, ins, s, helios_ir.TagKind.String) }
        .BoxSym { try LowBoxRef(st, b, g, ins, s, helios_ir.TagKind.Symbol) }
        .BoxBig { try LowBoxRef(st, b, g, ins, s, helios_ir.TagKind.BigInt) }
        .Undefined { LowSet(st, s, try LowWord(g, blk, word.Undefined)) }
        .Null { LowSet(st, s, try LowWord(g, blk, word.Null)) }
        .TrueVal { LowSet(st, s, try LowWord(g, blk, word.True)) }
        .FalseVal { LowSet(st, s, try LowWord(g, blk, word.False)) }
        .MovVal { LowSet(st, s, try LowNodeOf(st, b, g, ins, s.args[0])) }
        .ToBoolVal { try LowRead(st, b, g, ins, s, helios_ir.Op.ToBoolean, helios_ir.Rep.Bit, helios_ir.LocSet.Unknown()) }
        .TypeOfVal { try LowRead(st, b, g, ins, s, helios_ir.Op.TypeOf, helios_ir.Rep.Tagged, helios_ir.LocSet.Unknown()) }
        .StrLen16 { try LowRead(st, b, g, ins, s, helios_ir.Op.StringLength, helios_ir.Rep.Int32, helios_ir.LocSet.Empty()) }
        .StrByteAt { try LowRead(st, b, g, ins, s, helios_ir.Op.StringCodeUnit, helios_ir.Rep.Int32, helios_ir.LocSet.Empty()) }
        .LoadCallee {
            if b.callee == helios_ir.NoNode {
                fail LowBad()
            }
            LowSet(st, s, b.callee)
        }
        .AllocCell { try LowPure(st, b, g, ins, s, helios_ir.Op.AllocCell, helios_ir.Rep.Index32, 1) }
        .AllocArray {
            n := try LowNodeOf(st, b, g, ins, s.args[1])
            LowSet(st, s, try g.AddImm(blk, helios_ir.Op.AllocArray, helios_ir.Rep.Index32, try LowKonst(&*st, s.args[0]), [n][..]))
        }
        .CallRuntime { try LowEmitCall(st, b, g, ins, s) }
        .CallJs { try LowEmitCall(st, b, g, ins, s) }
        _ { try LowEmitMemory(st, b, g, ins, s) }
    }
}

// The value word `w` as a constant (J5: a primitive).
LowWord(g: mut helios_ir.Graph, blk: helios_ir.BlockId, w: u64): layout.CompileError!helios_ir.NodeId {
    return try g.AddImm(blk, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, w, helios_ir.NoInputs)
}

// The reference word of a cage index, with tag `tag`.
LowBoxRef(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step, tag: helios_ir.TagKind): layout.CompileError!void {
    x := try LowNodeOf(st, b, g, ins, s.args[0])
    LowSet(st, s, try g.AddImm(b.Block(), helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(tag)), [x][..]))
}

// A one-operand read `op` of location set `locs`.
LowRead(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step, op: helios_ir.Op, rep: helios_ir.Rep, locs: helios_ir.LocSet): layout.CompileError!void {
    var a: [2]helios_ir.NodeId = [helios_ir.NoNode, helios_ir.NoNode]
    n := int(s.arg_count)
    for i in 0..n {
        a[i] = try LowNodeOf(st, b, g, ins, s.args[i])
    }
    r := try g.Add(b.Block(), op, rep, a[0..n])
    try g.SetLocs(r, locs)
    LowSet(st, s, r)
}

// Lowers the object reads and writes (03 3.4's "Object reads" and "Object writes"; 06 B11's members): a load or
// store of the field at the step's offset, reading or writing that field's class; a store of a value word carries the
// barrier; a member access decodes the cell's address and reads or writes the word at the struct field's offset.
LowEmitMemory(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step): layout.CompileError!void {
    blk := b.Block()
    match s.op {
        .LoadShape {
            // Lazy: a shape guard checks the object, and the load is made only where a test reads the shape.
            st.vals[int(s.result.id)].obj = try LowNodeOf(st, b, g, ins, s.args[0])
        }
        .LoadSlot {
            obj := try LowNodeOf(st, b, g, ins, s.args[0])
            LowSet(st, s, try LowLoadField(g, blk, obj, try LowKonst(&*st, s.args[1]), helios_ir.Rep.Tagged))
        }
        .LoadOverflow {
            obj := try LowNodeOf(st, b, g, ins, s.args[0])
            ov := try LowLoadField(g, blk, obj, cage.OffOverflow, helios_ir.Rep.Index32)
            LowSet(st, s, try LowLoadField(g, blk, ov, try LowKonst(&*st, s.args[1]), helios_ir.Rep.Tagged))
        }
        .LoadElems {
            obj := try LowNodeOf(st, b, g, ins, s.args[0])
            LowSet(st, s, try LowLoadField(g, blk, obj, cage.OffElements, helios_ir.Rep.Index32))
        }
        .LoadLength {
            x := try LowNodeOf(st, b, g, ins, s.args[0])
            if s.args[0].ty == sem.SemType.Str {
                LowSet(st, s, try g.Add(blk, helios_ir.Op.StringLength, helios_ir.Rep.Int32, [x][..]))
            } else {
                n := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Int32, elements.OffStoreLength, [x][..])
                try g.SetLocs(n, helios_ir.LocSet.Lengths())
                LowSet(st, s, n)
            }
        }
        .LoadMember {
            obj := try LowNodeOf(st, b, g, ins, s.args[0])
            off := try LowKonst(&*st, s.args[1])
            addr := try g.Add(blk, helios_ir.Op.DecodeIndex, helios_ir.Rep.Addr, [obj][..])
            n := try g.AddImm(blk, helios_ir.Op.LoadRaw, helios_ir.Rep.Tagged, off, [addr][..])
            try g.SetLocs(n, helios_ir.LocSet.Field(0, Trunc[u32](off)))
            LowSet(st, s, n)
        }
        .StoreSlot | .StoreOverflow | .StoreMember | .SetShape { try LowEmitStore(st, b, g, ins, s) }
        _ { fail LowBad() }
    }
}

// Lowers a store step; its value is the stored value (a store's case returns it).
LowEmitStore(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step): layout.CompileError!void {
    blk := b.Block()
    obj := try LowNodeOf(st, b, g, ins, s.args[0])
    k := try LowKonst(&*st, s.args[1])
    if s.op == sem.StepOp.SetShape {
        // The recorded transition (03 3.7): the new shape id into word 0's low half, not a reference: no barrier.
        id := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, k & 0xFFFF_FFFF, helios_ir.NoInputs)
        n := try g.AddImm(blk, helios_ir.Op.StoreField, helios_ir.Rep.None, cage.OffShapeId, [obj, id][..])
        try g.SetLocs(n, helios_ir.LocSet.Field(0, Trunc[u32](cage.OffShapeId)))
        return
    }
    v := try LowNodeOf(st, b, g, ins, s.args[2])
    var n := helios_ir.NoNode
    if s.op == sem.StepOp.StoreMember {
        addr := try g.Add(blk, helios_ir.Op.DecodeIndex, helios_ir.Rep.Addr, [obj][..])
        n = try g.AddImm(blk, helios_ir.Op.StoreRaw, helios_ir.Rep.None, k, [addr, v][..])
    } else {
        var at := obj
        if s.op == sem.StepOp.StoreOverflow {
            at = try LowLoadField(g, blk, obj, cage.OffOverflow, helios_ir.Rep.Index32)
        }
        n = try g.AddImm(blk, helios_ir.Op.StoreField, helios_ir.Rep.None, k, [at, v][..])
    }
    try g.SetLocs(n, helios_ir.LocSet.Field(0, Trunc[u32](k)))
    try g.SetFlags(n, helios_ir.StoreBarrier)
    LowSet(st, s, v)
}

/// The word a runtime function answers when its case does not apply: before any effect, the case falls to the next
/// and finally to the op's fallback (; (3): also when its allocation finds a collection due). It is no
/// value word (its tag is the reserved 0xFFFF, below the sentinels), so it never reaches a register.
export const LowFallbackWord: u64 = sem.FallbackWord

// A runtime or JavaScript call step: a `Call` node with the flags its declaration gives (03 3.5: `RtEffects`'s row;
// `CallJs` may run script), made by `Builder.Call` with the bytecode's lazy exit (its result pending in the
// destination; the plan made the call the case's result) and, when it may throw, the sentinel test of 5.3 step 5.
// A runtime call's Fallback answer then goes to the generic call, which does the op as Ray's fallback does (X9:
// every case agrees with it), so the reserved word is never the op's result.
LowEmitCall(st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, ins: &lumen.DecodedInstr, s: &sem.Step): layout.CompileError!void {
    st.args.Clear()
    for i in 0..int(s.arg_count) {
        st.args.Push(try LowNodeOf(st, b, g, ins, s.args[i])) else { fail LowOom() }
    }
    if s.op == sem.StepOp.CallJs {
        flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
        // It may write every location (`Graph.Make`'s default for a call).
        c := try b.Call(g, helios_ir.Op.CallJs, 0, st.args.Items(), flags, st.dest)
        LowSet(st, s, c)
        return
    }
    imm := LowRtIndex(s.name) else { fail LowBad() }
    c := try b.Call(g, helios_ir.Op.CallRuntime, imm, st.args.Items(), LowCallFlags(s.effects), st.dest)
    try g.SetLocs(c, LowCallLocs(s.effects))
    // `HeliosLeafCallRuntime("StringConcat")` handles all string forms, OOM, and StringTooLong directly and never
    // returns `LowFallbackWord` (sentinel errors already branch in `b.Call`), keeping string concatenation straight-line.
    if s.name != "StringConcat" {
        blk := b.Block()
        fell := try g.Add(blk, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [c, try LowWord(g, blk, LowFallbackWord)][..])
        generic := try LowGenBlock(st, g)
        cont := try g.AddBlock()
        _ = try g.SetBranch(blk, fell, generic, cont)
        b.SetBlock(cont)
    }
    LowSet(st, s, c)
}

/// The call flags of Spectrum effect set `eff` (03 3.5): an allocation may collect; a call that may run script may
/// also throw and collect (its implications).
export LowCallFlags(eff: u32): u8 {
    var f: u8 = 0
    if (eff & (sem.EffAlloc | sem.EffMayCollect | sem.EffMayRunScript)) != 0 {
        f |= helios_ir.CallMayCollect
    }
    if (eff & (sem.EffMayThrow | sem.EffMayRunScript)) != 0 {
        f |= helios_ir.CallMayThrow
    }
    if (eff & sem.EffMayRunScript) != 0 {
        f |= helios_ir.CallMayRunScript
    }
    if (eff & sem.EffMayBreakAssumption) != 0 {
        f |= helios_ir.CallMayBreakAssumption
    }
    return f
}

// The locations a call of effect set `eff` may write: every one when it writes or runs script, else none.
LowCallLocs(eff: u32): helios_ir.LocSet {
    if (eff & (sem.EffWrites | sem.EffMayRunScript)) != 0 {
        return helios_ir.LocSet.Unknown()
    }
    return helios_ir.LocSet.Empty()
}
