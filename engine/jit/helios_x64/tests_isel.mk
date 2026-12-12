// Why: verifies Helios O1 instruction selection patterns, allocation re-pointing, and
// register/flag preservation across scalar, memory, barrier, and call forms.
// What: Unit tests covering element addressing, selection patterns, stack-map
// preservation, TypeOf/Float16 handling, checked arithmetic liveness, and shim macros.
// How: runs MachLift + hand-built allocations through IselRun and verifies both
// verify_rel invariants and llvm-objdump disassembly.

import helios_ir
import layout
import oct_heap.word
import oct_object.elements
import oct_platform.cpu
import masm_x64
import verify_rel

// No stack-map slots.
const IselTNoSlots: []helios_ir.MachMapSlot = []

// One location per node of `g`, all none.
IselTLocs(a: &Arena, g: &helios_ir.Graph): layout.CompileError!mut []helios_ir.Location from a {
    var locs := a.Slice[helios_ir.Location](g.NodeCount()) else { fail layout.CompileError.Internal() }
    locs.Fill(helios_ir.Location.None())
    return locs
}

// An allocation of `lf` that keeps every vreg in `locs[v]` everywhere (a constant with none is read as its constant),
// with stack map `map` at every safepoint and an exit of all-`Undefined` recipes at every exit-capable instruction.
IselTAlloc(a: &Arena, g: &helios_ir.Graph, lf: &helios_ir.MachFunc, locs: []helios_ir.Location, map: []helios_ir.MachMapSlot): layout.CompileError!helios_ir.MachAlloc from a {
    var b := try helios_ir.MachAllocBuild.New(a, lf)
    n := lf.InstCount()
    for ii in 0..n {
        i := Trunc[u32](ii)
        for k, o in lf.Operands(i) {
            var loc := locs[int(o.vreg)]
            konst := lf.VregAt(o.vreg).konst
            if loc.IsNone() && konst != helios_ir.NoConst {
                loc = helios_ir.Location.OfConst(konst)
            }
            try b.SetOperandLoc(lf, i, k, loc)
        }
        ins := lf.InstAt(i)
        if (ins.flags & helios_ir.InstSafepoint) != 0 {
            try b.AddStackMap(i, map)
        }
        if (ins.flags & (helios_ir.InstExit | helios_ir.InstLazyExit)) != 0 && ins.state != helios_ir.NoFrameState {
            var recipes := List[helios_ir.Recipe].New(a)
            var frames: u32 = 0
            var fs := ins.state
            for fs != helios_ir.NoFrameState {
                st := g.FrameStateAt(fs)
                for _ in 0..int(st.nvalues) {
                    r := helios_ir.Recipe.Plain(helios_ir.RecipeTag.Undefined) else { fail layout.CompileError.Internal() }
                    recipes.Push(r) else { fail layout.CompileError.Internal() }
                }
                frames += 1
                fs = st.parent
            }
            try b.AddExit(i, ins.state, frames, recipes.Items())
        }
    }
    var slots: u32 = 0
    for vi in 0..lf.VregCount() {
        if locs[vi].IsReg() || locs[vi].kind == helios_ir.LocKind.Slot {
            try b.AddRange(Trunc[u32](vi), 0, Trunc[u32](n * 2 + 2), locs[vi])
        }
        if locs[vi].kind == helios_ir.LocKind.Slot && locs[vi].at <= helios_ir.SlotFirstSpill {
            need := Trunc[u32](helios_ir.SlotFirstSpill - locs[vi].at) + 1
            if need > slots {
                slots = need
            }
        }
    }
    b.SetFrameSlots(slots)
    return try b.Finish(a)
}

// Lifts `g` (its blocks in order), allocates it by `locs` and selects it under `set`.
IselTSel(a: &Arena, g: &helios_ir.Graph, locs: []helios_ir.Location, map: []helios_ir.MachMapSlot, set: cpu.FeatureSet): layout.CompileError!IselOut from a {
    var order := List[helios_ir.BlockId].New(a)
    for b in 0..g.BlockCount() {
        order.Push(Trunc[u32](b)) else { fail layout.CompileError.Internal() }
    }
    lf := try helios_ir.MachLift(g, order.Items(), helios_ir.Abi.Win64, a)
    la := try IselTAlloc(a, g, &lf, locs, map)
    return try IselRun(g, &lf, &la, set, a)
}

// True when the selected opcodes of `f`, in order, are `ops` (`Nop` def holders skipped).
IselTOpsAre(f: &helios_ir.MachFunc, ops: []MopX64): bool {
    var k := 0
    for ii in 0..f.InstCount() {
        op := f.InstAt(Trunc[u32](ii)).op
        if op == u16(MopX64.Nop) {
            continue
        }
        if k >= ops.Len() || op != u16(ops[k]) {
            return false
        }
        k += 1
    }
    return k == ops.Len()
}

// The id of the first selected instruction of opcode `op`, or NoMachIndex.
IselTFind(f: &helios_ir.MachFunc, op: MopX64): u32 {
    for ii in 0..f.InstCount() {
        if f.InstAt(Trunc[u32](ii)).op == u16(op) {
            return Trunc[u32](ii)
        }
    }
    return helios_ir.NoMachIndex
}

// Encodes every straight-line instruction of `f` under `set` and appends the bytes to `code`.
IselTEncodeAll(a: &Arena, f: &helios_ir.MachFunc, set: cpu.FeatureSet, code: mut List[u8]): layout.CompileError!void {
    var e := masm_x64.Enc.NewFor(a, set)
    for ii in 0..f.InstCount() {
        i := Trunc[u32](ii)
        info := MopInfoOfTag(f.InstAt(i).op) else { fail layout.CompileError.Internal() }
        if !(info.terminator || info.call || info.macro) {
            try IselEncode(mut e, f, i)
        }
    }
    if e.Failure() != masm_x64.Fault.None {
        fail layout.CompileError.Internal()
    }
    for b in e.Bytes() {
        code.Push(b) else { fail layout.CompileError.Internal() }
    }
}

// Fails a helper's caller when `ok` is false (a test helper returns an error rather than asserting outside a test).
IselTCheck(ok: bool): layout.CompileError!void {
    if !ok {
        fail layout.CompileError.Internal()
    }
}

// A general register.
IselTR(r: helios_ir.Gpr): helios_ir.Location {
    return helios_ir.Location.InGpr(r)
}

// The pattern cases' shared state: the expected lines and the code, built case by case.
view struct IselTCases {
    // The expected lines, each ended by a newline.
    want: List[u8]
    code: List[u8]
}

// Appends lines `ls`.
IselTCases.Want(mut self, ls: []str): layout.CompileError!void {
    for l in ls {
        for b in l.AsBytes() {
            self.want.Push(b) else { fail layout.CompileError.Internal() }
        }
        self.want.Push(10) else { fail layout.CompileError.Internal() }
    }
}

// A two-input integer case: `op` over params p0 and p1 (rep `rep`) in `l0` and `l1`, its def in `ld`, returned.
IselTBin(a: &Arena, cs: mut IselTCases, op: helios_ir.Op, rep: helios_ir.Rep, l0: helios_ir.Location, l1: helios_ir.Location, ld: helios_ir.Location, want: []MopX64): layout.CompileError!void {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, rep, helios_ir.ParamArg0, helios_ir.NoInputs)
    p1 := try g.AddImm(b0, helios_ir.Op.Param, rep, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    s := try g.Add(b0, op, rep, &[p0, p1])
    _ = try g.SetReturn(b0, s)
    var locs := try IselTLocs(a, &g)
    locs[int(p0)] = l0
    locs[int(p1)] = l1
    locs[int(s)] = ld
    out := try IselTSel(a, &g, locs[..], IselTNoSlots, cpu.FeatureSet.Baseline)
    try IselTCheck(IselTOpsAre(&out.func, want))
    try IselTEncodeAll(a, &out.func, cpu.FeatureSet.Baseline, mut cs.code)
}

// The integer cases: lea, the two-address cases (def in use 0's, use 1's or neither register), an immediate, a
// slot operand, shifts by cl into rcx.
IselTIntCases(a: &Arena, cs: mut IselTCases): layout.CompileError!void {
    rax := IselTR(helios_ir.Gpr.Rax)
    rcx := IselTR(helios_ir.Gpr.Rcx)
    rdx := IselTR(helios_ir.Gpr.Rdx)
    int32 := helios_ir.Rep.Int32
    try IselTBin(a, cs, helios_ir.Op.Int32Add, int32, rcx, rdx, rax, &[MopX64.Lea32, MopX64.Return])
    try cs.Want(&["lea\teax, [rcx + rdx]"])
    try IselTBin(a, cs, helios_ir.Op.Int32Add, int32, rcx, rdx, rcx, &[MopX64.Add32, MopX64.Return])
    try cs.Want(&["add\tecx, edx"])
    try IselTBin(a, cs, helios_ir.Op.Int32Add, int32, rcx, rdx, rdx, &[MopX64.Add32, MopX64.Return])
    try cs.Want(&["add\tedx, ecx"])
    try IselTBin(a, cs, helios_ir.Op.Int32Sub, int32, rcx, rdx, rdx, &[MopX64.Sub32, MopX64.Return])
    try cs.Want(&["mov\tr11d, ecx", "sub\tr11d, edx", "mov\tedx, r11d"])
    try IselTBin(a, cs, helios_ir.Op.Int32Sub, int32, rcx, rdx, rax, &[MopX64.Sub32, MopX64.Return])
    try cs.Want(&["mov\teax, ecx", "sub\teax, edx"])
    try IselTBin(a, cs, helios_ir.Op.Int32Add, int32, rcx, helios_ir.Location.InSlot(-5), rcx, &[MopX64.Add32, MopX64.Return])
    try cs.Want(&["add\tecx, dword ptr [rbp - 0x28]"])
    try IselTBin(a, cs, helios_ir.Op.Int32Mul, int32, rcx, rdx, rax, &[MopX64.Imul32, MopX64.Return])
    try cs.Want(&["mov\teax, ecx", "imul\teax, edx"])
    try IselTBin(a, cs, helios_ir.Op.Word64Xor, helios_ir.Rep.Word64, rcx, rdx, rdx, &[MopX64.Xor64, MopX64.Return])
    try cs.Want(&["xor\trdx, rcx"])
    // A variable shift: the count in rcx (5.12), the def in rcx too, so it is computed in r11 (no BMI2 below v3).
    try IselTBin(a, cs, helios_ir.Op.Int32Shl, int32, rax, rcx, rcx, &[MopX64.Shl32, MopX64.Return])
    try cs.Want(&["mov\tr11d, eax", "shl\tr11d, cl", "mov\tecx, r11d"])
    try IselTBin(a, cs, helios_ir.Op.Int32Min, int32, rcx, rdx, rax, &[MopX64.Cmp32, MopX64.Cmov32, MopX64.Return])
    try cs.Want(&["cmp\tecx, edx", "mov\teax, edx", "cmovl\teax, ecx"])
    try IselTBin(a, cs, helios_ir.Op.AddrAdd, helios_ir.Rep.Addr, rcx, rdx, rax, &[MopX64.Lea64, MopX64.Return])
    try cs.Want(&["lea\trax, [rcx + rdx]"])
    try IselTBin(a, cs, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, rcx, rdx, rax, &[MopX64.Mov32I, MopX64.Cmp64, MopX64.Cmov64, MopX64.Return])
    try cs.Want(&["mov\tr11d, 0x0", "cmp\trcx, rdx", "mov\trax, rcx", "cmovae\trax, r11"])
}

// A one-input case with a constant: `op(p0, k)` (rep `rep`), p0 in `l0`, the def in `ld`; with no constant, `op(p0)`.
IselTImm(a: &Arena, cs: mut IselTCases, op: helios_ir.Op, rep: helios_ir.Rep, kop: ?helios_ir.Op, k: u64, l0: helios_ir.Location, ld: helios_ir.Location, want: []MopX64): layout.CompileError!void {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, rep, helios_ir.ParamArg0, helios_ir.NoInputs)
    var s := helios_ir.NoNode
    if ko := kop {
        c := try g.AddImm(b0, ko, if ko == helios_ir.Op.ConstWord64 { helios_ir.Rep.Word64 } else { helios_ir.Rep.Int32 }, k, helios_ir.NoInputs)
        s = try g.Add(b0, op, rep, &[p0, c])
    } else {
        s = try g.AddImm(b0, op, rep, k, &[p0])
    }
    _ = try g.SetReturn(b0, s)
    var locs := try IselTLocs(a, &g)
    locs[int(p0)] = l0
    locs[int(s)] = ld
    out := try IselTSel(a, &g, locs[..], IselTNoSlots, cpu.FeatureSet.Baseline)
    try IselTCheck(IselTOpsAre(&out.func, want))
    try IselTEncodeAll(a, &out.func, cpu.FeatureSet.Baseline, mut cs.code)
}

// The immediate, lea-with-displacement, mask and cage cases.
IselTImmCases(a: &Arena, cs: mut IselTCases): layout.CompileError!void {
    rax := IselTR(helios_ir.Gpr.Rax)
    rcx := IselTR(helios_ir.Gpr.Rcx)
    try IselTImm(a, cs, helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, some(helios_ir.Op.ConstInt32), 5, rcx, rax, &[MopX64.Lea32, MopX64.Return])
    try cs.Want(&["lea\teax, [rcx - 0x5]"])
    try IselTImm(a, cs, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, some(helios_ir.Op.ConstInt32), 100, rcx, rcx, &[MopX64.Add32I, MopX64.Return])
    try cs.Want(&["add\tecx, 0x64"])
    try IselTImm(a, cs, helios_ir.Op.Word64Xor, helios_ir.Rep.Word64, some(helios_ir.Op.ConstWord64), 0xFFFF_FFFF_FFFF_FFFF,
        rcx, rcx, &[MopX64.Xor64I, MopX64.Return])
    try cs.Want(&["xor\trcx, -0x1"])
    try IselTImm(a, cs, helios_ir.Op.Word64Xor, helios_ir.Rep.Word64, some(helios_ir.Op.ConstWord64), 0x8000_0000_0000_0024,
        rcx, rcx, &[MopX64.Mov64I, MopX64.Xor64, MopX64.Return])
    try cs.Want(&["movabs\tr11, -0x7fffffffffffffdc", "xor\trcx, r11"])
    try IselTImm(a, cs, helios_ir.Op.AddrAdd, helios_ir.Rep.Addr, some(helios_ir.Op.ConstWord64), 24, rcx, rax, &[MopX64.Lea64, MopX64.Return])
    try cs.Want(&["lea\trax, [rcx + 0x18]"])
    try IselTImm(a, cs, helios_ir.Op.Int32Shl, helios_ir.Rep.Int32, some(helios_ir.Op.ConstInt32), 35, rcx, rcx, &[MopX64.Shl32I, MopX64.Return])
    try cs.Want(&["shl\tecx, 0x3"])
    try IselTImm(a, cs, helios_ir.Op.CageMask, helios_ir.Rep.Word64, none, 0xFFFF, rcx, rax, &[MopX64.And64I, MopX64.Return])
    try cs.Want(&["mov\trax, rcx", "and\trax, 0xffff"])
    // A compare with 0 is `test`, one byte shorter than `cmp r, 0` with the same flags.
    try IselTImm(a, cs, helios_ir.Op.Int32Eq, helios_ir.Rep.Int32, some(helios_ir.Op.ConstInt32), 0, rcx, rax, &[MopX64.Test32, MopX64.Setcc, MopX64.Return])
    try cs.Want(&["test\tecx, ecx", "sete\tal", "movzx\teax, al"])
}

// The cage field load: one `[r14 + idx*8 + offset]` operand.
IselTCageCase(a: &Arena, cs: mut IselTCases): layout.CompileError!void {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    obj := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    ld := try g.AddImm(b0, helios_ir.Op.LoadField, helios_ir.Rep.Int32, 16, &[obj])
    _ = try g.SetReturn(b0, ld)
    var locs := try IselTLocs(a, &g)
    locs[int(obj)] = IselTR(helios_ir.Gpr.Rcx)
    locs[int(ld)] = IselTR(helios_ir.Gpr.Rax)
    out := try IselTSel(a, &g, locs[..], IselTNoSlots, cpu.FeatureSet.Baseline)
    try IselTCheck(IselTOpsAre(&out.func, &[MopX64.LoadCage32, MopX64.Return]))
    try IselTEncodeAll(a, &out.func, cpu.FeatureSet.Baseline, mut cs.code)
    try cs.Want(&["mov\teax, dword ptr [r14 + 8*rcx + 0x10]"])
    // Refuse both the packed format and an offset that x64 would sign-extend below the base.
    for bad in [(u64(1) << 32) | 16, u64(0x8000_0000)] {
        try g.SetImm(ld, bad)
        _ = IselTSel(a, &g, locs[..], IselTNoSlots, cpu.FeatureSet.Baseline) else e {
            try IselTCheck(e.kind == layout.CompileErrorKind.Unsupported)
            continue
        }
        fail layout.CompileError.Internal()
    }
}

// A compare: fused into the branch after it (cmp, jcc), or `setcc` when its value is returned.
IselTCompareCases(a: &Arena, cs: mut IselTCases): layout.CompileError!void {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0, helios_ir.NoInputs)
    k := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 7, helios_ir.NoInputs)
    lt := try g.Add(b0, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, &[p0, k])
    _ = try g.SetBranch(b0, lt, b1, b2)
    _ = try g.SetReturn(b1, p0)
    _ = try g.SetReturn(b2, k)
    var locs := try IselTLocs(a, &g)
    locs[int(p0)] = IselTR(helios_ir.Gpr.Rcx)
    locs[int(lt)] = IselTR(helios_ir.Gpr.Rax)
    out := try IselTSel(a, &g, locs[..], IselTNoSlots, cpu.FeatureSet.Baseline)
    try IselTCheck(IselTOpsAre(&out.func, &[MopX64.Cmp32I, MopX64.Jcc, MopX64.Return, MopX64.Return]))
    jcc := IselTFind(&out.func, MopX64.Jcc)
    try IselTCheck(out.func.InstAt(jcc).imm == u64(u8(masm_x64.Cond.L)) && (out.func.InstAt(jcc).flags & helios_ir.InstTerminator) != 0)
    // The fused compare's value is never materialized: no def, no range.
    try IselTCheck(out.alloc.RangesOf(lt).Len() == 0)
    try IselTEncodeAll(a, &out.func, cpu.FeatureSet.Baseline, mut cs.code)
    try cs.Want(&["cmp\tecx, 0x7"])
    // Not fused: the value is returned.
    try IselTBin(a, cs, helios_ir.Op.Int32Lt, helios_ir.Rep.Int32, IselTR(helios_ir.Gpr.Rcx), IselTR(helios_ir.Gpr.Rdx), IselTR(helios_ir.Gpr.Rax), &[MopX64.Cmp32, MopX64.Setcc, MopX64.Return])
    try cs.Want(&["cmp\tecx, edx", "setl\tal", "movzx\teax, al"])
}

// A one-use raw load folded into the compare after it: `cmp rdx, qword ptr [rcx + 8]`.
IselTFoldCase(a: &Arena, cs: mut IselTCases): layout.CompileError!void {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    addr := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Addr, helios_ir.ParamArg0, helios_ir.NoInputs)
    w := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    ld := try g.AddImm(b0, helios_ir.Op.LoadRaw, helios_ir.Rep.Word64, 8, &[addr])
    eq := try g.Add(b0, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, &[w, ld])
    _ = try g.SetBranch(b0, eq, b1, b2)
    _ = try g.SetReturn(b1, w)
    _ = try g.SetReturn(b2, w)
    var locs := try IselTLocs(a, &g)
    locs[int(addr)] = IselTR(helios_ir.Gpr.Rcx)
    locs[int(w)] = IselTR(helios_ir.Gpr.Rdx)
    locs[int(ld)] = IselTR(helios_ir.Gpr.Rax)
    locs[int(eq)] = IselTR(helios_ir.Gpr.Rax)
    out := try IselTSel(a, &g, locs[..], IselTNoSlots, cpu.FeatureSet.Baseline)
    try IselTCheck(IselTOpsAre(&out.func, &[MopX64.Cmp64M, MopX64.Jcc, MopX64.Return, MopX64.Return]))
    try IselTCheck(out.alloc.RangesOf(ld).Len() == 0)
    try IselTEncodeAll(a, &out.func, cpu.FeatureSet.Baseline, mut cs.code)
    try cs.Want(&["cmp\trdx, qword ptr [rcx + 0x8]"])
}

// A reference store with its barrier before it, then an element load of an Any store: the slot `(start + i) mod
// 2^32` in r11 and one cage operand past the store's header.
IselTMemCases(a: &Arena, cs: mut IselTCases): layout.CompileError!void {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    obj := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    v := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    i := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    st := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 24, &[obj, v])
    try g.SetFlags(st, helios_ir.StoreBarrier)
    el := try g.AddImm(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Tagged, u64(elements.KindHoleyAny), &[obj, i])
    _ = try g.SetReturn(b0, el)
    var locs := try IselTLocs(a, &g)
    locs[int(obj)] = IselTR(helios_ir.Gpr.Rcx)
    locs[int(v)] = IselTR(helios_ir.Gpr.Rdx)
    locs[int(i)] = IselTR(helios_ir.Gpr.R8)
    locs[int(el)] = IselTR(helios_ir.Gpr.Rax)
    out := try IselTSel(a, &g, locs[..], IselTNoSlots, cpu.FeatureSet.Baseline)
    try IselTCheck(IselTOpsAre(&out.func, &[MopX64.Barrier, MopX64.StoreCage64, MopX64.LoadCage32, MopX64.Add32, MopX64.Add64, MopX64.LoadCage64, MopX64.Return]))
    try IselTEncodeAll(a, &out.func, cpu.FeatureSet.Baseline, mut cs.code)
    try cs.Want(&["mov\tqword ptr [r14 + 8*rcx + 0x18], rdx"])
    try cs.WantSlot(a, "rcx", "r8d")
    try cs.Want(&[try IselTDisp(a, "mov\trax, qword ptr [r14 + 8*r11 + ", layout.ElemsHeaderBytes)])
}

// `pre` then llvm-objdump's hex of layout offset `off` and `]`.
IselTDisp(a: &Arena, pre: str, off: int): layout.CompileError!str from a {
    h := try IselTHex(a, i64(off))
    return a.Fmt("{p}{h}]", (p: pre, h: h)) else { fail layout.CompileError.Internal() }
}

// Wants the three lines computing an element's slot index in r11 from store `s` and index `i` (`IselElemIndex`).
IselTCases.WantSlot(mut self, a: &Arena, s: str, i: str): layout.CompileError!void {
    start := try IselTDisp(a, a.Fmt("mov	r11d, dword ptr [r14 + 8*{s} + ", (s: s)) else { "" }, layout.ElemsStart)
    add := a.Fmt("add	r11d, {i}", (i: i)) else { fail layout.CompileError.Internal() }
    wide := a.Fmt("add	r11, {s}", (s: s)) else { fail layout.CompileError.Internal() }
    try self.Want(&[start, add, wide])
}

// Element accesses: a Double load and store through the decoded slot, an Any store with its barrier
// (before the address is computed, since its fast path owns r11) and a Double store with a constant index.
IselTElemCases(a: &Arena, cs: mut IselTCases): layout.CompileError!void {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    s := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    i := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    v := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    k := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    ld := try g.AddImm(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Float64, u64(elements.KindPackedDouble), &[s, i])
    _ = try g.AddImm(b0, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elements.KindHoleyDouble), &[s, i, ld])
    sa := try g.AddImm(b0, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elements.KindPackedAny), &[s, i, v])
    try g.SetFlags(sa, helios_ir.StoreBarrier)
    _ = try g.AddImm(b0, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elements.KindHoleyDouble), &[s, k, ld])
    _ = try g.SetReturn(b0, v)
    var locs := try IselTLocs(a, &g)
    locs[int(s)] = IselTR(helios_ir.Gpr.Rsi)
    locs[int(i)] = IselTR(helios_ir.Gpr.Rdi)
    locs[int(v)] = IselTR(helios_ir.Gpr.Rax)
    locs[int(ld)] = helios_ir.Location.InXmm(2)
    out := try IselTSel(a, &g, locs[..], IselTNoSlots, cpu.FeatureSet.Baseline)
    try IselTCheck(IselTOpsAre(&out.func, &[
        MopX64.LoadCage32, MopX64.Add32, MopX64.Add64, MopX64.DecodeCage, MopX64.MovsdLoad,
        MopX64.LoadCage32, MopX64.Add32, MopX64.Add64, MopX64.DecodeCage, MopX64.MovsdStore,
        MopX64.Barrier, MopX64.LoadCage32, MopX64.Add32, MopX64.Add64, MopX64.StoreCage64,
        MopX64.LoadCage32, MopX64.Add32I, MopX64.Add64, MopX64.DecodeCage, MopX64.MovsdStore, MopX64.Return,
    ]))
    // The barrier names the store, the value and the element index, and the slot's offset and 8-byte scale.
    bi := IselTFind(&out.func, MopX64.Barrier)
    bops := out.func.Operands(bi)
    try IselTCheck(bops.Len() == 3 && bops[0].vreg == s && bops[1].vreg == v && bops[2].vreg == i)
    try IselTCheck(out.func.InstAt(bi).imm == MopDisp(Trunc[i32](layout.ElemsHeaderBytes), 3))
    try IselTEncodeAll(a, &out.func, cpu.FeatureSet.Baseline, mut cs.code)
    try cs.WantSlot(a, "rsi", "edi")
    try cs.Want(&["lea\tr11, [r14 + 8*r11]", try IselTDisp(a, "movsd\txmm2, qword ptr [r11 + ", layout.ElemsHeaderBytes)])
    try cs.WantSlot(a, "rsi", "edi")
    dstore := try IselTDisp(a, "movsd\tqword ptr [r11 + ", layout.ElemsHeaderBytes)
    try cs.Want(&["lea\tr11, [r14 + 8*r11]", a.Fmt("{s}, xmm2", (s: dstore)) else { "" }])
    store := try IselTDisp(a, "mov\tqword ptr [r14 + 8*r11 + ", layout.ElemsHeaderBytes)
    try cs.WantSlot(a, "rsi", "edi")
    try cs.Want(&[a.Fmt("{s}, rax", (s: store)) else { "" }])
    try cs.WantSlot(a, "rsi", "0x3")
    try cs.Want(&["lea\tr11, [r14 + 8*r11]", a.Fmt("{s}, xmm2", (s: dstore)) else { "" }])
}

// One element load of elements kind `kind` and representation `rep`, or (`barrier_k`) an Any store with a barrier
// at the constant index 3, selected: true when selection refused it.
IselTElemRefused(a: &Arena, kind: u8, rep: helios_ir.Rep, barrier_k: bool): bool {
    var g := helios_ir.Graph.New(a)
    b0 := g.AddBlock() else { return false }
    s := g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs) else { return false }
    i := g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs) else { return false }
    var r := s
    var konst := helios_ir.NoNode
    if barrier_k {
        k := g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs) else { return false }
        v := g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 2, helios_ir.NoInputs) else { return false }
        st := g.AddImm(b0, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(kind), &[s, k, v]) else { return false }
        g.SetFlags(st, helios_ir.StoreBarrier) else { return false }
        r = v
        konst = k
    } else {
        r = g.AddImm(b0, helios_ir.Op.LoadElement, rep, u64(kind), &[s, i]) else { return false }
    }
    _ = g.SetReturn(b0, r) else { return false }
    var locs := IselTLocs(a, &g) else { return false }
    for n in 0..g.NodeCount() {
        locs[n] = IselTR(Cast[helios_ir.Gpr](Trunc[u8](6 + n)))
    }
    if konst != helios_ir.NoNode {
        // The index is read as its constant.
        locs[int(konst)] = helios_ir.Location.None()
    }
    _ = IselTSel(a, &g, locs[..], IselTNoSlots, cpu.FeatureSet.Baseline) else { return true }
    return false
}

test "isel 01 E3, E4: element kinds selection addresses Int32/Ref32/Double/Any and refuses non-lattice kinds (O12B)" (sys: &System) {
    a := sys.arena
    // 4-byte slots (Int32, Ref32 stores) and constant-index barrier stores are selected via MemMacro.
    Assert(!IselTElemRefused(a, elements.KindPackedInt32, helios_ir.Rep.Int32, false))
    Assert(!IselTElemRefused(a, elements.KindHoleyRef32, helios_ir.Rep.Index32, false))
    Assert(!IselTElemRefused(a, elements.KindPackedAny, helios_ir.Rep.Tagged, true))
    // Non-lattice kinds and mismatched value representations remain refused cleanly.
    Assert(IselTElemRefused(a, elements.KindDictionary, helios_ir.Rep.Tagged, false))
    Assert(IselTElemRefused(a, elements.KindPackedAny, helios_ir.Rep.Int32, false))
    // The 8-byte Any shape stays selected.
    Assert(!IselTElemRefused(a, elements.KindPackedAny, helios_ir.Rep.Tagged, false))
}

// `0x` and lowercase hex digits, as llvm-objdump prints a displacement.
IselTHex(a: &Arena, v: i64): layout.CompileError!str from a {
    digits := "0123456789abcdef"
    var buf := List[u8].New(a)
    var u := Trunc[u64](v)
    var rev: [16]u8 = [0; 16]
    var n := 0
    for {
        rev[n] = digits.AsBytes()[Cast[int](u & 15)]
        n += 1
        u = u >> 4
        if u == 0 {
            break
        }
    }
    for b in "0x".AsBytes() {
        buf.Push(b) else { fail layout.CompileError.Internal() }
    }
    for k in 0..n {
        buf.Push(rev[n - 1 - k]) else { fail layout.CompileError.Internal() }
    }
    return str.From(buf.Done()[..]) else { fail layout.CompileError.Internal() }
}

// The floating-point cases: VEX under v3, the two-address form below it.
IselTFloatCases(a: &Arena, cs: mut IselTCases): layout.CompileError!void {
    for vex in [true, false] {
        var g := helios_ir.Graph.New(a)
        b0 := try g.AddBlock()
        p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Float64, helios_ir.ParamArg0, helios_ir.NoInputs)
        p1 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Float64, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
        s := try g.Add(b0, helios_ir.Op.Float64Sub, helios_ir.Rep.Float64, &[p0, p1])
        _ = try g.SetReturn(b0, s)
        var locs := try IselTLocs(a, &g)
        locs[int(p0)] = helios_ir.Location.InXmm(1)
        locs[int(p1)] = helios_ir.Location.InXmm(2)
        locs[int(s)] = helios_ir.Location.InXmm(if vex { 0 } else { 2 })
        set := if vex { cpu.FeatureSet.V3 } else { cpu.FeatureSet.Baseline }
        out := try IselTSel(a, &g, locs[..], IselTNoSlots, set)
        try IselTCheck(IselTOpsAre(&out.func, &[MopX64.Subsd, MopX64.Return]))
        try IselTEncodeAll(a, &out.func, set, mut cs.code)
    }
    try cs.Want(&["vsubsd\txmm0, xmm1, xmm2", "movaps\txmm15, xmm1", "subsd\txmm15, xmm2", "movaps\txmm2, xmm15"])
}

// A constant the allocation keeps in a slot: its bits stored there through r11.
IselTConstSlotCase(a: &Arena, cs: mut IselTCases): layout.CompileError!void {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    k := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 7, helios_ir.NoInputs)
    _ = try g.SetReturn(b0, k)
    var locs := try IselTLocs(a, &g)
    locs[int(k)] = helios_ir.Location.InSlot(-4)
    out := try IselTSel(a, &g, locs[..], IselTNoSlots, cpu.FeatureSet.Baseline)
    try IselTCheck(IselTOpsAre(&out.func, &[MopX64.Mov64I, MopX64.Mov64, MopX64.Return]))
    try IselTEncodeAll(a, &out.func, cpu.FeatureSet.Baseline, mut cs.code)
    try cs.Want(&["mov\tr11d, 0x7", "mov\tqword ptr [rbp - 0x20], r11"])
}

// A spilled cage index reloaded by a 32-bit move (its spill wrote 4 bytes); a select with a constant arm.
IselTSpillCases(a: &Arena, cs: mut IselTCases): layout.CompileError!void {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    obj := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    ld := try g.AddImm(b0, helios_ir.Op.LoadField, helios_ir.Rep.Int32, 16, &[obj])
    _ = try g.SetReturn(b0, ld)
    var locs := try IselTLocs(a, &g)
    locs[int(obj)] = helios_ir.Location.InSlot(-4)
    locs[int(ld)] = IselTR(helios_ir.Gpr.Rax)
    out := try IselTSel(a, &g, locs[..], IselTNoSlots, cpu.FeatureSet.Baseline)
    try IselTCheck(IselTOpsAre(&out.func, &[MopX64.Mov32, MopX64.LoadCage32, MopX64.Return]))
    try IselTEncodeAll(a, &out.func, cpu.FeatureSet.Baseline, mut cs.code)
    try cs.Want(&["mov\tr11d, dword ptr [rbp - 0x20]", "mov\teax, dword ptr [r14 + 8*r11 + 0x10]"])
    var h := helios_ir.Graph.New(a)
    c0 := try h.AddBlock()
    c := try h.AddImm(c0, helios_ir.Op.Param, helios_ir.Rep.Bit, helios_ir.ParamArg0, helios_ir.NoInputs)
    x := try h.AddImm(c0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    k := try h.AddImm(c0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5, helios_ir.NoInputs)
    sel := try h.Add(c0, helios_ir.Op.Select, helios_ir.Rep.Int32, &[c, x, k])
    _ = try h.SetReturn(c0, sel)
    var hl := try IselTLocs(a, &h)
    hl[int(c)] = IselTR(helios_ir.Gpr.Rcx)
    hl[int(x)] = IselTR(helios_ir.Gpr.Rdx)
    hl[int(sel)] = IselTR(helios_ir.Gpr.Rax)
    o2 := try IselTSel(a, &h, hl[..], IselTNoSlots, cpu.FeatureSet.Baseline)
    try IselTCheck(IselTOpsAre(&o2.func, &[MopX64.Mov32I, MopX64.Test32, MopX64.Cmov32, MopX64.Return]))
    try IselTEncodeAll(a, &o2.func, cpu.FeatureSet.Baseline, mut cs.code)
    try cs.Want(&["mov\tr11d, 0x5", "test\tecx, ecx", "mov\teax, r11d", "cmovne\teax, edx"])
}

test "isel 5.13: every selection pattern disassembles to the intended instructions (llvm-objdump)" (sys: &System) {
    a := sys.arena
    var cs := IselTCases(want: List[u8].New(a), code: List[u8].New(a))
    try IselTIntCases(a, mut cs)
    try IselTImmCases(a, mut cs)
    try IselTCageCase(a, mut cs)
    try IselTCompareCases(a, mut cs)
    try IselTFoldCase(a, mut cs)
    try IselTMemCases(a, mut cs)
    try IselTElemCases(a, mut cs)
    try IselTFloatCases(a, mut cs)
    try IselTConstSlotCase(a, mut cs)
    try IselTSpillCases(a, mut cs)
    text := str.From(cs.want.Items()) else { "" }
    want := try masm_x64.Instructions(a, try a.Fmt("<.text>:\n{w}", (w: text)))
    Assert(want.Len() > 40)
    Assert(IselTDisasmMatches(sys, cs.code.Items(), want.Items()))
}

// A guard on a compare, then an allocation (a safepoint) with a reference live across it in slot -4.
IselTSafepointGraph(a: &Arena, g: mut helios_ir.Graph): layout.CompileError!mut []helios_ir.Location from a {
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    q := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    k := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    lt := try g.Add(b0, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, &[q, k])
    gd := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, &[lt])
    fs := try g.InternFrameState(0, 4, helios_ir.NoFrameState, helios_ir.NoReg, &[p, p, p, p, p])
    try g.SetFrameState(gd, fs)
    o := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 7, helios_ir.NoInputs)
    _ = try g.SetReturn(b0, p)
    var locs := try IselTLocs(a, &*g)
    locs[int(p)] = helios_ir.Location.InSlot(-4)
    locs[int(q)] = IselTR(helios_ir.Gpr.Rcx)
    locs[int(lt)] = IselTR(helios_ir.Gpr.Rax)
    locs[int(o)] = IselTR(helios_ir.Gpr.Rax)
    return locs
}

test "isel R6: the re-pointed allocation keeps every map and exit: J26 and J29 accept the selected form; a dropped map is found" (sys: &System) {
    a := sys.arena
    var g := helios_ir.Graph.New(a)
    locs := try IselTSafepointGraph(a, mut g)
    map := [helios_ir.MachMapSlot(slot: -4, index: false)]
    var order := [helios_ir.BlockId(0)]
    lf := try helios_ir.MachLift(&g, &order, helios_ir.Abi.Win64, a)
    la := try IselTAlloc(a, &g, &lf, locs[..], &map)
    Assert((try verify_rel.AllocFirstFinding(&lf, &la, a)).IsNone())
    out := try IselRun(&g, &lf, &la, cpu.FeatureSet.Baseline, a)
    f := &out.func
    Assert(IselTOpsAre(f, &[MopX64.Cmp32I, MopX64.ExitIf, MopX64.AllocInline, MopX64.Return]))
    // The guard's exit is at its ExitIf, on the compare's condition inverted, with the frame state's value last.
    x := IselTFind(f, MopX64.ExitIf)
    Assert(f.InstAt(x).imm == u64(u8(masm_x64.Cond.Ge)) && (f.InstAt(x).flags & helios_ir.InstExit) != 0)
    xops := f.Operands(x)
    Assert(xops.Len() == 5)
    for o in xops {
        Assert(o.loc.Same(helios_ir.Location.InSlot(-4)) && o.vreg == xops[0].vreg)
    }
    Assert(out.alloc.ExitOf(x).IsSome() && out.alloc.ExitCount() == 1)
    // The allocation's map is at its AllocInline, which carries the safepoint and the clobbers.
    al := IselTFind(f, MopX64.AllocInline)
    Assert((f.InstAt(al).flags & helios_ir.InstSafepoint) != 0 && !f.InstAt(al).clobbers.IsEmpty())
    Assert(out.alloc.HasStackMap(al) && out.alloc.StackMap(al).Len() == 1 && out.alloc.StackMap(al)[0].slot == -4)
    Assert((try verify_rel.AllocFirstFinding(f, &out.alloc, a)).IsNone())
    // Seeded: the same graph with the map lost; the post-allocation verifier catches the missing map.
    la2 := try IselTAlloc(a, &g, &lf, locs[..], IselTNoSlots)
    out2 := try IselRun(&g, &lf, &la2, cpu.FeatureSet.Baseline, a)
    found := try verify_rel.AllocFirstFinding(&out2.func, &out2.alloc, a)
    Assert(found.IsSome())
    if y := found {
        Assert(y.row == verify_rel.AllocRow.J26Map && y.inst == IselTFind(&out2.func, MopX64.AllocInline))
    }
}

test "isel R6: TypeOf selects cleanly and Float16 TypedArray fails cleanly, never a panic (O12B)" (sys: &System) {
    a := sys.arena
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    t := try g.Add(b0, helios_ir.Op.TypeOf, helios_ir.Rep.Tagged, &[p])
    _ = try g.SetReturn(b0, t)
    var locs := try IselTLocs(a, &g)
    locs[int(p)] = IselTR(helios_ir.Gpr.Rcx)
    locs[int(t)] = IselTR(helios_ir.Gpr.Rax)
    out := try IselTSel(a, &g, locs[..], IselTNoSlots, cpu.FeatureSet.Baseline)
    Assert(IselTOpsAre(&out.func, &[MopX64.TagMacro, MopX64.Return]))

    // Unsupported Float16 (kind 19) still refuses cleanly without panicking.
    var g16 := helios_ir.Graph.New(a)
    c0 := try g16.AddBlock()
    base := try g16.AddImm(c0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0, helios_ir.NoInputs)
    idx := try g16.AddImm(c0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    ld := try g16.AddImm(c0, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Float64, 19, &[base, idx])
    _ = try g16.SetReturn(c0, ld)
    var locs16 := try IselTLocs(a, &g16)
    locs16[int(base)] = IselTR(helios_ir.Gpr.Rcx)
    locs16[int(idx)] = IselTR(helios_ir.Gpr.Rdx)
    locs16[int(ld)] = helios_ir.Location.InXmm(0)
    var failed := false
    _ = IselTSel(a, &g16, locs16[..], IselTNoSlots, cpu.FeatureSet.Baseline) else { failed = true }
    Assert(failed)
}

test "isel R6: a dying input's range ends when a checked add overwrites it, before the exit" (sys: &System) {
    a := sys.arena
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0, helios_ir.NoInputs)
    k := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    add := try g.Add(b0, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, &[p, k])
    _ = try g.SetReturn(b0, add)
    lf := try helios_ir.MachLift(&g, &[b0], helios_ir.Abi.Win64, a)
    var b := try helios_ir.MachAllocBuild.New(a, &lf)
    rax := IselTR(helios_ir.Gpr.Rax)
    for i in 0..lf.InstCount() {
        for j, o in lf.Operands(Trunc[u32](i)) {
            loc := if o.vreg == k { helios_ir.Location.OfConst(lf.VregAt(k).konst) } else { rax }
            try b.SetOperandLoc(&lf, Trunc[u32](i), j, loc)
        }
    }
    boundary := helios_ir.PointAfter(2)
    try b.AddRange(p, helios_ir.PointAfter(0), boundary, rax)
    try b.AddRange(add, boundary, helios_ir.PointAfter(3), rax)
    la := try b.Finish(a)
    out := try IselRun(&g, &lf, &la, cpu.FeatureSet.Baseline, a)
    i := IselTFind(&out.func, MopX64.Add32I)
    x := IselTFind(&out.func, MopX64.ExitIf)
    Assert(i + 1 == x)
    Assert(out.alloc.LocationAt(p, helios_ir.PointBefore(i)).Same(rax))
    Assert(out.alloc.LocationAt(p, helios_ir.PointAfter(i)).IsNone())
    Assert(out.alloc.LocationAt(add, helios_ir.PointAfter(i)).Same(rax))
    Assert((try verify_rel.AllocCheck(&out.func, &out.alloc, a)).IsNone())
}

test "isel R6: checked add keeps the old early frame-state register until after the exit" (sys: &System) {
    a := sys.arena
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0, helios_ir.NoInputs)
    k := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    add := try g.Add(b, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, &[p, k])
    fs := try g.InternFrameState(0, 4, helios_ir.NoFrameState, helios_ir.NoReg, &[p, p, p, p, p])
    try g.SetFrameState(add, fs)
    _ = try g.SetReturn(b, add)
    rax := IselTR(helios_ir.Gpr.Rax)
    lf := try helios_ir.MachLift(&g, &[b], helios_ir.Abi.Win64, a)
    var alloc := try helios_ir.MachAllocBuild.New(a, &lf)
    for ii in 0..lf.InstCount() {
        i := Trunc[u32](ii)
        for j, o in lf.Operands(i) {
            loc := if o.vreg == k { helios_ir.Location.OfConst(lf.VregAt(k).konst) } else { rax }
            try alloc.SetOperandLoc(&lf, i, j, loc)
        }
    }
    recipe := helios_ir.Recipe.FromLocation(rax, helios_ir.Rep.Int32, helios_ir.TagKind.Object) else { fail layout.CompileError.Internal() }
    try alloc.AddExit(2, fs, 1, &[recipe, recipe, recipe, recipe, recipe])
    la := try alloc.Finish(a)
    out := try IselRun(&g, &lf, &la, cpu.FeatureSet.Baseline, a)
    f := &out.func
    Assert(IselTOpsAre(f, &[MopX64.Add32I, MopX64.ExitIf, MopX64.Mov32, MopX64.Return]))
    i := IselTFind(f, MopX64.Add32I)
    x := IselTFind(f, MopX64.ExitIf)
    scratch := IselTR(helios_ir.Gpr.R11)
    Assert(f.Operands(i)[0].loc.Same(scratch))
    Assert(f.InstAt(x).state == fs && f.Operands(x).Len() == 5)
    exit := out.alloc.ExitOf(x) else { fail layout.CompileError.Internal() }
    Assert(exit.state == fs && out.alloc.ExitOf(i).IsNone())
    for r in out.alloc.ExitRecipes(exit) {
        Assert(r.Location().Same(rax))
    }
    for use in f.Operands(x) {
        Assert(use.vreg == p && use.pos == helios_ir.OperandPos.Early && use.loc.Same(rax))
    }
    Assert(f.Operands(x + 1)[0].vreg == add && f.Operands(x + 1)[0].loc.Same(rax) && f.Operands(x + 1)[1].loc.Same(scratch))
}

test "isel keeps a constant read by the next SysV call's argument moves" (sys: &System) {
    a := sys.arena
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    tagged := helios_ir.Rep.Tagged
    callee := try g.AddImm(b, helios_ir.Op.Param, tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    recv := try g.AddImm(b, helios_ir.Op.Param, tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    value := word.BoxInt32(200)
    k := try g.AddImm(b, helios_ir.Op.ConstTagged, tagged, value, helios_ir.NoInputs)
    builtin := helios_ir.MachHostEntryBit | u64(helios_ir.MachHostBuiltinDirect)
    call := try g.AddImm(b, helios_ir.Op.CallFast, tagged, builtin, &[callee, recv, k])
    try g.SetFlags(call, helios_ir.CallMayCollect)
    _ = try g.SetReturn(b, call)

    // Reproduce O1's allocation for arr.push(200). The constant occupies rdx for
    // one point, then moves to rcx before the receiver takes rdx.
    lf := try helios_ir.MachLift(&g, &[b], helios_ir.Abi.SysV, a)
    var alloc := try helios_ir.MachAllocBuild.New(a, &lf)
    rsi := IselTR(helios_ir.Gpr.Rsi)
    rax := IselTR(helios_ir.Gpr.Rax)
    rdx := IselTR(helios_ir.Gpr.Rdx)
    rcx := IselTR(helios_ir.Gpr.Rcx)
    try alloc.SetOperandLoc(&lf, 0, 0, rsi)
    try alloc.SetOperandLoc(&lf, 1, 0, rax)
    try alloc.SetOperandLoc(&lf, 2, 0, rdx)
    for i, loc in [rsi, rdx, rcx, rax] {
        try alloc.SetOperandLoc(&lf, 3, i, loc)
    }
    try alloc.SetOperandLoc(&lf, 4, 0, rax)
    before := helios_ir.PointBefore(3)
    after := helios_ir.PointAfter(3)
    try alloc.AddRange(callee, helios_ir.PointAfter(0), after, rsi)
    try alloc.AddRange(recv, helios_ir.PointAfter(1), before, rax)
    try alloc.AddRange(recv, before, after, rdx)
    try alloc.AddRange(k, helios_ir.PointAfter(2), before, rdx)
    try alloc.AddRange(k, before, after, rcx)
    try alloc.AddRange(call, after, helios_ir.PointAfter(4), rax)
    try alloc.AddMove(before, helios_ir.MachMove(src: rdx, dst: rcx, rep: tagged))
    try alloc.AddMove(before, helios_ir.MachMove(src: rax, dst: rdx, rep: tagged))
    try alloc.AddStackMap(3, IselTNoSlots)
    la := try alloc.Finish(a)
    out := try IselRun(&g, &lf, &la, cpu.FeatureSet.Baseline, a)
    Assert(IselTOpsAre(&out.func, &[MopX64.Mov64I, MopX64.CallFast, MopX64.Return]))
    load := IselTFind(&out.func, MopX64.Mov64I)
    Assert(out.func.InstAt(load).imm == value && out.func.Operands(load)[0].loc.Same(rdx))
    moves := out.alloc.MovesAt(helios_ir.PointBefore(IselTFind(&out.func, MopX64.CallFast)))
    Assert(moves.Len() == 2 && moves[0].src.Same(rdx) && moves[0].dst.Same(rcx))
}

test "isel R10: a shim macro keeps cx-shifted arguments, safepoints and caller-save rules on both ABIs" (sys: &System) {
    a := sys.arena
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0, helios_ir.NoInputs)
    q := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    c := try g.AddImm(b, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, 9, &[q])
    try g.SetFlags(c, helios_ir.CallMayCollect)
    _ = try g.SetReturn(b, p)
    rax := IselTR(helios_ir.Gpr.Rax)
    saved_win := IselTR(helios_ir.Gpr.Rdi)
    for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
        lf := try helios_ir.MachLift(&g, &[b], abi, a)
        arg := IselTR(if abi == helios_ir.Abi.Win64 { helios_ir.Gpr.Rdx } else { helios_ir.Gpr.Rsi })
        Assert(lf.Operands(2)[0].constraint == helios_ir.Constraint.Fixed && lf.Operands(2)[0].loc.Same(arg))
        // p lives through the call, then moves to the return location. RDI survives on Win64 only.
        var alloc := try helios_ir.MachAllocBuild.New(a, &lf)
        try alloc.SetOperandLoc(&lf, 0, 0, saved_win)
        try alloc.SetOperandLoc(&lf, 1, 0, arg)
        try alloc.SetOperandLoc(&lf, 2, 0, arg)
        try alloc.SetOperandLoc(&lf, 2, 1, rax)
        try alloc.SetOperandLoc(&lf, 3, 0, rax)
        try alloc.AddStackMap(2, IselTNoSlots)
        ret := helios_ir.PointBefore(3)
        try alloc.AddRange(p, helios_ir.PointAfter(0), ret, saved_win)
        try alloc.AddRange(p, ret, helios_ir.PointAfter(3), rax)
        try alloc.AddRange(q, helios_ir.PointAfter(1), helios_ir.PointAfter(2), arg)
        try alloc.AddRange(c, helios_ir.PointAfter(2), ret, rax)
        try alloc.AddMove(ret, helios_ir.MachMove(src: saved_win, dst: rax, rep: helios_ir.Rep.Int32))
        la := try alloc.Finish(a)
        out := try IselRun(&g, &lf, &la, cpu.FeatureSet.Baseline, a)
        x := IselTFind(&out.func, MopX64.CallShim)
        Assert(out.func.InstAt(x).imm == 9 && out.func.InstAt(x).clobbers.bits == lf.InstAt(2).clobbers.bits)
        Assert(out.func.Operands(x)[0].loc.Same(arg) && out.alloc.HasStackMap(x))
        finding := try verify_rel.CheckJ29(&out.func, &out.alloc, a)
        if abi == helios_ir.Abi.Win64 {
            Assert(finding.IsNone())
            Assert((try verify_rel.AllocCheck(&out.func, &out.alloc, a)).IsNone())
        } else if f := finding {
            Assert(f.row == verify_rel.AllocRow.J29Clobber && f.inst == x && f.vreg == p)
        } else {
            Assert(false)
        }
    }
}

test "isel R6: moves, edge moves and split ranges are re-pointed at the selected points, in order" (sys: &System) {
    a := sys.arena
    // b0: p0, p1, an unlocated constant (selects nothing), a clamp (three instructions), a jump; b1: return.
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0, helios_ir.NoInputs)
    p1 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    k := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 9, helios_ir.NoInputs)
    cl := try g.Add(b0, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, &[p0, p1])
    _ = try g.SetJump(b0, b1)
    _ = try g.SetReturn(b1, cl)
    lf := try helios_ir.MachLift(&g, &[b0, b1], helios_ir.Abi.Win64, a)
    // Lifted: 0 p0, 1 p1, 2 k, 3 clamp, 4 jump, 5 return.
    var b := try helios_ir.MachAllocBuild.New(a, &lf)
    rcx := IselTR(helios_ir.Gpr.Rcx)
    rdx := IselTR(helios_ir.Gpr.Rdx)
    rsi := IselTR(helios_ir.Gpr.Rsi)
    rax := IselTR(helios_ir.Gpr.Rax)
    locs := [rcx, rdx, helios_ir.Location.None(), rax]
    for ii in 0..lf.InstCount() {
        i := Trunc[u32](ii)
        for kk, o in lf.Operands(i) {
            v := o.vreg
            var loc := if int(v) < locs.Len() { locs[int(v)] } else { helios_ir.Location.None() }
            if v == k {
                loc = helios_ir.Location.OfConst(lf.VregAt(k).konst)
            }
            try b.SetOperandLoc(&lf, i, kk, loc)
        }
    }
    end := Trunc[u32](lf.InstCount() * 2 + 2)
    // p0 in rcx until after the clamp, then in rsi (a split).
    try b.AddRange(p0, 0, helios_ir.PointAfter(3), rcx)
    try b.AddRange(p0, helios_ir.PointAfter(3), end, rsi)
    try b.AddRange(p1, 0, end, rdx)
    try b.AddRange(cl, helios_ir.PointAfter(3), end, rax)
    mv := fn(s: helios_ir.Location, d: helios_ir.Location): helios_ir.MachMove {
        return helios_ir.MachMove(src: s, dst: d, rep: helios_ir.Rep.Word64)
    }
    try b.AddMove(helios_ir.PointBefore(2), mv(rdx, rsi))
    try b.AddMove(helios_ir.PointAfter(2), mv(rsi, rdx))
    try b.AddMove(helios_ir.PointBefore(3), mv(rcx, rsi))
    try b.AddMove(helios_ir.PointAfter(3), mv(rcx, rsi))
    try b.AddEdgeMove(0, mv(rax, rcx))
    la := try b.Finish(a)
    out := try IselRun(&g, &lf, &la, cpu.FeatureSet.Baseline, a)
    f := &out.func
    // Selected: 0 Nop p0, 1 Nop p1, 2 Mov32I, 3 Cmp64, 4 Cmov64, 5 Jmp, 6 Return.
    Assert(IselTOpsAre(f, &[MopX64.Mov32I, MopX64.Cmp64, MopX64.Cmov64, MopX64.Jmp, MopX64.Return]))
    Assert(f.InstAt(2).op == u16(MopX64.Mov32I) && f.InstAt(4).op == u16(MopX64.Cmov64))
    // The constant's two points and the clamp's before point land before the clamp's first instruction, in order.
    before := out.alloc.MovesAt(helios_ir.PointBefore(2))
    Assert(before.Len() == 3 && before[0].dst.Same(rsi) && before[1].dst.Same(rdx) && before[2].src.Same(rcx))
    // The clamp's after point is after its last instruction.
    Assert(out.alloc.MovesAt(helios_ir.PointAfter(4)).Len() == 1 && out.alloc.MovesAt(helios_ir.PointAfter(2)).Len() == 0)
    Assert(out.alloc.EdgeMoves(0).Len() == 1 && out.alloc.EdgeMoves(0)[0].dst.Same(rcx))
    // The split range: rcx through the clamp's instructions, rsi after its last; its def's range starts at the cmov.
    Assert(out.alloc.LocationAt(p0, helios_ir.PointBefore(4)).Same(rcx) && out.alloc.LocationAt(p0, helios_ir.PointAfter(4)).Same(rsi))
    Assert(out.alloc.LocationAt(cl, helios_ir.PointAfter(4)).Same(rax) && out.alloc.LocationAt(cl, helios_ir.PointBefore(4)).IsNone())
    // The constant selected nothing and keeps no range.
    Assert(out.alloc.RangesOf(k).Len() == 0)
}

test "isel rejects a finished lifted instruction missing a graph operand" (sys: &System) {
    a := sys.arena
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0, helios_ir.NoInputs)
    add := try g.Add(b, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, &[p, p])
    ret := try g.SetReturn(b, add)
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    for n in [p, add, ret] {
        _ = try f.AddVreg(g.RepOf(n), n)
    }
    _ = try f.StartBlock(b)
    i := try f.AddInst(u16(helios_ir.Op.Int32Add), 0, 0, helios_ir.RegSet.None())
    try f.SetInstNode(i, add)
    _ = try f.AddInst(u16(helios_ir.Op.Return), 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Finish(a)
    build := try helios_ir.MachAllocBuild.New(a, &f)
    alloc := try build.Finish(a)
    var refused := false
    _ = IselRun(&g, &f, &alloc, cpu.FeatureSet.Baseline, a) else { refused = true }
    Assert(refused)
}
