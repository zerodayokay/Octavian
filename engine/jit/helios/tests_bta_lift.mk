// Why: Backtracking allocation must integrate cleanly with MachLift over IR graphs, including safepoint stack maps, exit value recipes, Remat objects, and incoming stack slots.
// What: Four unit tests (BtaTLoop, BtaTRemat, exit recipe/ParamArgc/stack-slot checks) and a 24-live-value allocation benchmark.
// How: Parses IR text graphs, lifts them via MachLift, runs BacktrackAlloc, checks exit recipes in lockstep against exit operands, and benchmarks allocation inside a fixed stack arena.

import helios_ir
import layout
import oct_heap.word
import std.mem
import std.testing
import verify_rel

// A loop with a collecting runtime call before it (a lazy exit), a guard in its body (an eager exit), a constant
// floating into the body, and a boxed return.
const BtaTLoop: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = ConstInt32:I32 #0x0
      v3 = CallRuntime:T v0 #0x3 %0xf @fs0
      Jump -> b1
    b1 <- b0, b2:
      v4 = Phi:I32 v2, v7
      v5 = Int32Lt:B v4, v1
      Branch v5 -> b2, b3
    b2 <- b1:
      v6 = Guard:- v5 !Hoist @fs1
      v7 = Int32Add:I32 v4, v8
      Jump -> b1
    b3 <- b1:
      v9 = BoxInt32:T v4
      Return v9
    floating:
      v8 = ConstInt32:I32 #0x1
    fs0 = 0 4 - - [v0, v0, v0, v0, v1, -]
    fs1 = 0 8 - - [v0, v0, v0, v0, v4, v3]
    """

// The emission order of a parsed graph's blocks: block id order.
BtaTOrder(a: &Arena, g: &helios_ir.Graph): layout.CompileError!mut []helios_ir.BlockId from a {
    var order := a.Slice[helios_ir.BlockId](g.BlockCount()) else { fail layout.CompileError.Internal() }
    for b in 0..g.BlockCount() {
        order[b] = Trunc[u32](b)
    }
    return order
}

// True when every recipe of every exit that reads a place reads the one its exit operand was given (in lockstep:
// the last operands, innermost frame first, dead entries skipped).
BtaTRecipesRead(f: &helios_ir.MachFunc, g: &helios_ir.Graph, alloc: &helios_ir.MachAlloc): bool {
    for x in 0..alloc.ExitCount() {
        ex := alloc.ExitAt(x)
        recipes := alloc.ExitRecipes(ex)
        // Frames innermost first, each with its first recipe index (recipes are outermost first).
        var total := 0
        var live := 0
        var fs := ex.state
        for fs != helios_ir.NoFrameState {
            st := g.FrameStateAt(fs)
            total += int(st.nvalues)
            for k in 0..int(st.nvalues) {
                if g.FrameStateValue(fs, k) != helios_ir.NoNode {
                    live += 1
                }
            }
            fs = st.parent
        }
        if recipes.Len() != total {
            return false
        }
        nops := int(f.InstAt(ex.inst).nops)
        var op := nops - live
        var outside := total
        fs = ex.state
        for fs != helios_ir.NoFrameState {
            st := g.FrameStateAt(fs)
            outside -= int(st.nvalues)
            for k in 0..int(st.nvalues) {
                r := recipes[outside + k]
                if g.FrameStateValue(fs, k) == helios_ir.NoNode {
                    if r.tag != helios_ir.RecipeTag.Undefined {
                        return false
                    }
                    continue
                }
                loc := alloc.OperandLoc(f, ex.inst, op)
                if r.ReadsLocation() && !r.Location().Same(loc) {
                    return false
                }
                op += 1
            }
            fs = st.parent
        }
    }
    return true
}

test "L7-16 backtracking allocator over a lifted loop: rows and checker accept it; exits read their operands' places" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    g := ParseGraph(&arena, BtaTLoop) else { Panic("the loop does not parse") }
    order := try BtaTOrder(&arena, &g)
    for abi in [helios_ir.Abi.SysV, helios_ir.Abi.Win64] {
        f := try helios_ir.MachLift(&g, order[..], abi, &arena)
        alloc := try BacktrackRun(&arena, &f, &g, BacktrackWorkLimit)
        Assert(try BtaTClean(sys, &arena, &f, &alloc))
        try verify_rel.VerifyAlloc(&f, &alloc, &arena)
        try verify_rel.VerifyJ27(&f, &alloc)
        // Two exits: the call's lazy one and the guard's eager one, six recipes each.
        Assert(alloc.ExitCount() == 2 && BtaTRecipesRead(&f, &g, &alloc))
        call := alloc.ExitAt(0)
        rc := alloc.ExitRecipes(call)
        Assert(rc.Len() == 6 && rc[5].tag == helios_ir.RecipeTag.Undefined)
        // The parameter, a reference live across the collecting call, is read from its mapped slot.
        Assert(rc[0].tag == helios_ir.RecipeTag.Slot && alloc.StackMap(call.inst).Len() == 1)
        Assert(alloc.StackMap(call.inst)[0].slot == rc[0].at)
        // The int32 crosses the shim call in a register the ABI keeps, or in its slot.
        Assert(rc[4].tag == helios_ir.RecipeTag.RegI32 || rc[4].tag == helios_ir.RecipeTag.SlotI32)
        if rc[4].tag == helios_ir.RecipeTag.RegI32 {
            Assert(helios_ir.CalleeSavedRegs(abi).Covers(rc[4].Location().Regs()))
        }
        guard := alloc.ExitAt(1)
        rg := alloc.ExitRecipes(guard)
        Assert(rg.Len() == 6 && (rg[4].tag == helios_ir.RecipeTag.RegI32 || rg[4].tag == helios_ir.RecipeTag.SlotI32))
    }
}

// A guard whose frame state names a scalar-replaced object (a field from a register, a constant field).
const BtaTRemat: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = Int32Lt:B v1, v1
      v3 = Guard:- v2 !Hoist @fs0
      v4 = BoxInt32:T v1
      Return v4
    floating:
      v5 = ConstInt32:I32 #0x7
      v6 = RematObject:T v1, v5 #0x2a
    fs0 = 0 4 - - [v0, v0, v0, v0, v6]
    """

test "L7-16 backtracking allocator: an exit naming a Remat object gets its object with field recipes (CT4.3)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    g := ParseGraph(&arena, BtaTRemat) else { Panic("the Remat graph does not parse") }
    order := try BtaTOrder(&arena, &g)
    f := try helios_ir.MachLift(&g, order[..], helios_ir.Abi.SysV, &arena)
    alloc := try BacktrackRun(&arena, &f, &g, BacktrackWorkLimit)
    // The rows accept it; the checker would refuse the object's operand, which has no place (status: questions).
    Assert((try verify_rel.AllocFirstFinding(&f, &alloc, &arena)).IsNone())
    try verify_rel.VerifyJ27(&f, &alloc)
    Assert(alloc.ExitCount() == 1 && alloc.RematCount() == 1)
    r := alloc.ExitRecipes(alloc.ExitAt(0))
    Assert(r.Len() == 5 && r[4].tag == helios_ir.RecipeTag.Remat && r[4].at == 0)
    obj := alloc.RematAt(0)
    fr := alloc.RematFields(obj)
    Assert(obj.shape == 0x2a && fr.Len() == 2)
    // The int32 field is read where v1 is at the guard; the constant field from the constant table.
    Assert(fr[0].tag == helios_ir.RecipeTag.RegI32 || fr[0].tag == helios_ir.RecipeTag.SlotI32)
    Assert(fr[1].tag == helios_ir.RecipeTag.Const)
}

test "L7-16 backtracking allocator review: outer FsArgc ParamArgc gets Keep while inlined/non-FsArgc ParamArgc and huge ConstWord64 FsArgc fail Unsupported" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    abi := helios_ir.Abi.Win64

    // 1. Nested outer + inlined FrameState: outer FsArgc=ParamArgc gets Keep, inner FsArgc=ConstWord64(2) gets Const.
    var g_ok := helios_ir.Graph.New(&arena)
    b0 := try g_ok.AddBlock()
    cl := try g_ok.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    pargc := try g_ok.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    nt := try g_ok.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g_ok.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    p0 := try g_ok.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    // Also exercise ConstWord64 used both in an inner FsArgc and a Word64Add so konsts promoted in ValueRecipe work.
    in_argc := try g_ok.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 2, helios_ir.NoInputs)
    _ = try g_ok.Add(b0, helios_ir.Op.Word64Add, helios_ir.Rep.Word64, [pargc, in_argc][..])
    u0 := try g_ok.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p0][..])
    lim := try g_ok.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 4, helios_ir.NoInputs)
    fs_outer := try g_ok.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [cl, pargc, nt, th, p0][..])
    fs_inner := try g_ok.InternFrameState(1, 8, fs_outer, helios_ir.NoReg, [cl, in_argc, nt, th, p0][..])
    cb := try g_ok.Add(b0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [u0, lim][..])
    try g_ok.SetCheckKind(cb, helios_ir.CheckKind.Bounds)
    try g_ok.SetFrameState(cb, fs_inner)
    rv := try g_ok.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    _ = try g_ok.SetReturn(b0, rv)
    order_ok := try BtaTOrder(&arena, &g_ok)
    f_ok := try helios_ir.MachLift(&g_ok, order_ok[..], abi, &arena)
    alloc_ok := try BacktrackRun(&arena, &f_ok, &g_ok, BacktrackWorkLimit)
    try verify_rel.VerifyAlloc(&f_ok, &alloc_ok, &arena)
    try verify_rel.VerifyJ27(&f_ok, &alloc_ok)
    _ = try ExitEncode(&g_ok, &f_ok, &alloc_ok, &arena)
    Assert(alloc_ok.ExitCount() == 1)
    ex_ok := alloc_ok.ExitAt(0)
    rs_ok := alloc_ok.ExitRecipes(ex_ok)
    Assert(rs_ok.Len() == 10)
    Assert(rs_ok[helios_ir.FsArgc].tag == helios_ir.RecipeTag.Keep)
    Assert(rs_ok[5 + helios_ir.FsArgc].tag == helios_ir.RecipeTag.Const)

    // 2. Inner (inlined) FsArgc holding Op.Param(ParamArgc) MUST be refused with Unsupported (never Keep).
    var g_in_pargc := helios_ir.Graph.New(&arena)
    b2 := try g_in_pargc.AddBlock()
    c2 := try g_in_pargc.AddImm(b2, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    a2 := try g_in_pargc.AddImm(b2, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    nt2 := try g_in_pargc.AddImm(b2, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th2 := try g_in_pargc.AddImm(b2, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    p2 := try g_in_pargc.AddImm(b2, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    u2 := try g_in_pargc.Add(b2, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p2][..])
    l2 := try g_in_pargc.AddImm(b2, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 4, helios_ir.NoInputs)
    fo2 := try g_in_pargc.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [c2, a2, nt2, th2, p2][..])
    fi2 := try g_in_pargc.InternFrameState(1, 4, fo2, helios_ir.NoReg, [c2, a2, nt2, th2, p2][..])
    cb2 := try g_in_pargc.Add(b2, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [u2, l2][..])
    try g_in_pargc.SetCheckKind(cb2, helios_ir.CheckKind.Bounds)
    try g_in_pargc.SetFrameState(cb2, fi2)
    rv2 := try g_in_pargc.AddImm(b2, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    _ = try g_in_pargc.SetReturn(b2, rv2)
    o2 := try BtaTOrder(&arena, &g_in_pargc)
    f2 := try helios_ir.MachLift(&g_in_pargc, o2[..], abi, &arena)
    Assert(match BacktrackRun(&arena, &f2, &g_in_pargc, BacktrackWorkLimit) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Unsupported }
    })

    // 3. Non-FsArgc cell (FsThis) holding Op.Param(ParamArgc) MUST be refused with Unsupported (never Keep).
    var g_non_argc := helios_ir.Graph.New(&arena)
    b3 := try g_non_argc.AddBlock()
    c3 := try g_non_argc.AddImm(b3, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    a3 := try g_non_argc.AddImm(b3, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    nt3 := try g_non_argc.AddImm(b3, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    p3 := try g_non_argc.AddImm(b3, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    u3 := try g_non_argc.Add(b3, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p3][..])
    l3 := try g_non_argc.AddImm(b3, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 4, helios_ir.NoInputs)
    fs3 := try g_non_argc.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [c3, a3, nt3, a3, p3][..])
    cb3 := try g_non_argc.Add(b3, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [u3, l3][..])
    try g_non_argc.SetCheckKind(cb3, helios_ir.CheckKind.Bounds)
    try g_non_argc.SetFrameState(cb3, fs3)
    rv3 := try g_non_argc.AddImm(b3, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    _ = try g_non_argc.SetReturn(b3, rv3)
    o3 := try BtaTOrder(&arena, &g_non_argc)
    f3 := try helios_ir.MachLift(&g_non_argc, o3[..], abi, &arena)
    Assert(match BacktrackRun(&arena, &f3, &g_non_argc, BacktrackWorkLimit) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Unsupported }
    })

    // 4. RematObject field holding Op.Param(ParamArgc) MUST be refused with Unsupported (never Keep).
    var g_remat := helios_ir.Graph.New(&arena)
    b4 := try g_remat.AddBlock()
    c4 := try g_remat.AddImm(b4, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    a4 := try g_remat.AddImm(b4, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    nt4 := try g_remat.AddImm(b4, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th4 := try g_remat.AddImm(b4, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    p4 := try g_remat.AddImm(b4, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    rem4 := try g_remat.AddImm(b4, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 7, [a4][..])
    u4 := try g_remat.Add(b4, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p4][..])
    l4 := try g_remat.AddImm(b4, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 4, helios_ir.NoInputs)
    fs4 := try g_remat.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [c4, a4, nt4, th4, rem4][..])
    cb4 := try g_remat.Add(b4, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [u4, l4][..])
    try g_remat.SetCheckKind(cb4, helios_ir.CheckKind.Bounds)
    try g_remat.SetFrameState(cb4, fs4)
    rv4 := try g_remat.AddImm(b4, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    _ = try g_remat.SetReturn(b4, rv4)
    o4 := try BtaTOrder(&arena, &g_remat)
    f4 := try helios_ir.MachLift(&g_remat, o4[..], abi, &arena)
    Assert(match BacktrackRun(&arena, &f4, &g_remat, BacktrackWorkLimit) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Unsupported }
    })

    // 5. Outer FsArgc ConstWord64 > 0x0FFF_FFFF MUST be refused with Unsupported (matching O1 & ExitArgcFits).
    var g_big_out := helios_ir.Graph.New(&arena)
    b5 := try g_big_out.AddBlock()
    c5 := try g_big_out.AddImm(b5, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    big5 := try g_big_out.AddImm(b5, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0x1_0000_0000, helios_ir.NoInputs)
    nt5 := try g_big_out.AddImm(b5, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th5 := try g_big_out.AddImm(b5, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    p5 := try g_big_out.AddImm(b5, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    u5 := try g_big_out.Add(b5, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p5][..])
    l5 := try g_big_out.AddImm(b5, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 4, helios_ir.NoInputs)
    fs5 := try g_big_out.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [c5, big5, nt5, th5, p5][..])
    cb5 := try g_big_out.Add(b5, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [u5, l5][..])
    try g_big_out.SetCheckKind(cb5, helios_ir.CheckKind.Bounds)
    try g_big_out.SetFrameState(cb5, fs5)
    rv5 := try g_big_out.AddImm(b5, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    _ = try g_big_out.SetReturn(b5, rv5)
    o5 := try BtaTOrder(&arena, &g_big_out)
    f5 := try helios_ir.MachLift(&g_big_out, o5[..], abi, &arena)
    Assert(match BacktrackRun(&arena, &f5, &g_big_out, BacktrackWorkLimit) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Unsupported }
    })

    // 6. Inlined inner FsArgc ConstWord64 > 0x0FFF_FFFF MUST also be refused with Unsupported.
    var g_big_in := helios_ir.Graph.New(&arena)
    b6 := try g_big_in.AddBlock()
    c6 := try g_big_in.AddImm(b6, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    a6 := try g_big_in.AddImm(b6, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    big6 := try g_big_in.AddImm(b6, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0x1_0000_0000, helios_ir.NoInputs)
    nt6 := try g_big_in.AddImm(b6, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th6 := try g_big_in.AddImm(b6, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    p6 := try g_big_in.AddImm(b6, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    u6 := try g_big_in.Add(b6, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p6][..])
    l6 := try g_big_in.AddImm(b6, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 4, helios_ir.NoInputs)
    fo6 := try g_big_in.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [c6, a6, nt6, th6, p6][..])
    fi6 := try g_big_in.InternFrameState(1, 4, fo6, helios_ir.NoReg, [c6, big6, nt6, th6, p6][..])
    cb6 := try g_big_in.Add(b6, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [u6, l6][..])
    try g_big_in.SetCheckKind(cb6, helios_ir.CheckKind.Bounds)
    try g_big_in.SetFrameState(cb6, fi6)
    rv6 := try g_big_in.AddImm(b6, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    _ = try g_big_in.SetReturn(b6, rv6)
    o6 := try BtaTOrder(&arena, &g_big_in)
    f6 := try helios_ir.MachLift(&g_big_in, o6[..], abi, &arena)
    Assert(match BacktrackRun(&arena, &f6, &g_big_in, BacktrackWorkLimit) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Unsupported }
    })
}

test "L7-16 backtracking allocator review: exit reading an incoming stack slot (>= 2) is refused with Unsupported (J27)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    g := ParseGraph(&arena, BtaTLoop) else { Panic("the loop does not parse") }
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    v := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v, helios_ir.Constraint.Reg)
    ex := try f.AddInst(2, 0, helios_ir.InstExit | helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.SetInstState(ex, 0)
    // fs0 in BtaTLoop has 6 live values; supply 6 operands, the first fixed at incoming stack slot +2.
    try f.UseFixed(v, helios_ir.Location.InSlot(2))
    for _ in 0..5 {
        try f.Use(v, helios_ir.Constraint.Any)
    }
    try f.Finish(&arena)
    refused := match BacktrackRun(&arena, &f, &g, BacktrackWorkLimit) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Unsupported }
    }
    Assert(refused)
}

// ---- Benchmark ----

// Benchmarks receive no `System` to allocate from the heap, so the arena wraps a
// `mem.Fixed` allocator on a stack buffer, sized for one repetition's function and allocation.
const BtaBenchValues: int = 24
const BtaBenchBuffer: int = 768 * 1024

// One repetition in `a`: a function with BtaBenchValues int32s live at once, allocated; whether it worked.
BtaBenchOnce(a: &Arena): bool {
    f := BtaTPressure(a, BtaBenchValues, 2) else { return false }
    g := helios_ir.Graph.New(a)
    alloc := BacktrackRun(a, &f, &g, BacktrackWorkLimit) else { return false }
    return alloc.FrameSlots() > 0
}

BtaBenchAlloc(n: int) {
    var buf: [BtaBenchBuffer]u8 = [0; BtaBenchBuffer]
    for _ in 0..n {
        fx := mem.Fixed.New(mut buf[..])
        var a := Arena.NewIn(fx.Alloc()) else { return }
        ok := BtaBenchOnce(&a)
        a.Free()
        // INVARIANT BTB1: the buffer holds one repetition; a failed allocation would time less than it claims.
        Assert(ok)
    }
}

test "L7-15 bench: allocate 24 int32s live at once over 73 instructions (eviction, splits, spills)" {
    testing.Bench(BtaBenchAlloc)
}
