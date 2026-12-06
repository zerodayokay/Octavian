// Why: Every optimized OSR or generator-resume entry must test its realm dependency byte before executing code that relies on registered validity cells.
// What: OsrDepCell, OsrRtValidate, OsrDepTest, OsrBuildDepTest, OsrIsDepTest, OsrDepBranchLoad, OsrInPlaceState, OsrIsInPlace, and OsrExitInPlace.
// How: Emits a dependency-byte load and comparison at entry: VALID branches to optimized code, UNVALIDATED calls validation out-of-line and re-tests, and INVALID branches to a caller-terminated block (typically an in-place TierUp exit).

import helios_ir
import layout
import oct_object.protector

// OCT: temporary sentinel lowering until the op table carries a dedicated dependency-byte test. The byte is
// read via `LoadGlobal(OsrDepCell)` under `LocSet.Globals()`, compared with `Int32Eq`, and validated via
// `CallRuntime(OsrRtValidate)`. The in-place exit (`Keep` recipes) uses `Exit` of kind `TierUp` with an empty
// `OsrInPlaceState` frame state.

/// The `LoadGlobal` immediate that stands for the code's dependency byte in `cx.realm` (sentinel, not a real
/// global cell index: instruction selection lowers it as a dependency-byte load or refuses it so it never reads
/// past the realm's table).
export const OsrDepCell: u64 = 0xFFFF_FFFF_FFFF_0001

/// The `CallRuntime` immediate of dependency-table validation, provided by the runtime.
export const OsrRtValidate: u64 = 0xFFFF_FFFF_FFFF_0002

/// The blocks of one dependency test.
export struct OsrDepTest {
    /// The first load of the byte: the node J44's row looks for (`OsrIsDepTest`).
    export load: helios_ir.NodeId
    /// The block the VALID path continues in: the entry's own code.
    export valid: helios_ir.BlockId
    /// The block INVALID reaches, with no terminator yet: the caller ends it.
    export invalid: helios_ir.BlockId
}

// The load of the dependency byte at the end of block `b`.
OsrLoadDep(g: mut helios_ir.Graph, b: helios_ir.BlockId): layout.CompileError!helios_ir.NodeId {
    d := try g.AddImm(b, helios_ir.Op.LoadGlobal, helios_ir.Rep.Tagged, OsrDepCell, helios_ir.NoInputs)
    try g.SetLocs(d, helios_ir.LocSet.Globals())
    return d
}

// The `Bit` that byte `d` equals `state`, at the end of block `b`.
OsrDepIs(g: mut helios_ir.Graph, b: helios_ir.BlockId, d: helios_ir.NodeId, state: u8): layout.CompileError!helios_ir.NodeId {
    x := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [d][..])
    k := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(state), helios_ir.NoInputs)
    return try g.Add(b, helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [x, k][..])
}

/// Ends block `from` with the dependency test: VALID branches to the returned `valid` block; UNVALIDATED to an
/// out-of-line block that validates (J38) and tests again; INVALID to the returned `invalid` block, which the caller
/// ends. The validation call's frame state is `fs`, its lazy exit's (the entry's in-place state), or `NoFrameState`
/// where no one state is right (the resume entry's, whose resume offset depends on the index).
export OsrBuildDepTest(g: mut helios_ir.Graph, from: helios_ir.BlockId, fs: helios_ir.FrameStateId): layout.CompileError!OsrDepTest {
    valid := try g.AddBlock()
    slow := try g.AddBlock()
    again := try g.AddBlock()
    invalid := try g.AddBlock()
    result := try g.AddBlock()
    sentinel := try g.AddBlock()
    term := try g.AddBlock()
    exc := try g.AddBlock()
    // The fast path: one load and one compare.
    d := try OsrLoadDep(g, from)
    ok := try OsrDepIs(g, from, d, protector.DepValid)
    _ = try g.SetBranch(from, ok, valid, slow)
    // Out of line: UNVALIDATED validates; anything else is INVALID.
    unv := try OsrDepIs(g, slow, d, protector.DepUnvalidated)
    _ = try g.SetBranch(slow, unv, again, invalid)
    // J38 is not a JS call. If its safepoint returns a sentinel, leave through the entry epilogue, not a JS handler.
    c := try g.AddImm(again, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, OsrRtValidate, helios_ir.NoInputs)
    try g.SetFlags(c, helios_ir.CallMayCollect)
    try g.SetLocs(c, helios_ir.LocSet.Globals())
    try g.SetFrameState(c, fs)
    s := try g.AddImm(again, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Sentinel)), [c][..])
    _ = try g.SetBranch(again, s, sentinel, result)
    t := try g.AddImm(sentinel, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Term)), [c][..])
    _ = try g.SetBranch(sentinel, t, term, exc)
    _ = try g.SetReturnSentinel(term, helios_ir.SentinelTerm)
    _ = try g.SetReturnSentinel(exc, helios_ir.SentinelExc)
    // Only the normal result reloads the dependency byte written by validation.
    d2 := try OsrLoadDep(g, result)
    ok2 := try OsrDepIs(g, result, d2, protector.DepValid)
    _ = try g.SetBranch(result, ok2, valid, invalid)
    return OsrDepTest(load: d, valid: valid, invalid: invalid)
}

/// True when node `n` loads the dependency byte (J44's row finds the test by it).
export OsrIsDepTest(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    return n != helios_ir.NoNode && g.Op(n) == helios_ir.Op.LoadGlobal && g.NodeAt(n).imm == OsrDepCell &&
        g.InputCount(n) == 0 && g.RepOf(n) == helios_ir.Rep.Tagged &&
        g.NodeAt(n).effect == helios_ir.Effect.Read && g.NodeAt(n).locs.bits == helios_ir.LocSet.Globals().bits
}

/// The dependency load used by a branch on equality to VALID or UNVALIDATED, or `NoNode`.
export OsrDepBranchLoad(g: &helios_ir.Graph, term: helios_ir.NodeId, valid: bool): helios_ir.NodeId {
    if term == helios_ir.NoNode || g.Op(term) != helios_ir.Op.Branch || g.InputCount(term) != 1 {
        return helios_ir.NoNode
    }
    eq := g.Input(term, 0)
    if eq == helios_ir.NoNode || g.Op(eq) != helios_ir.Op.Int32Eq || g.InputCount(eq) != 2 {
        return helios_ir.NoNode
    }
    state := if valid { protector.DepValid } else { protector.DepUnvalidated }
    for k in 0..2 {
        x := g.Input(eq, k)
        c := g.Input(eq, 1 - k)
        if x != helios_ir.NoNode && g.Op(x) == helios_ir.Op.UnboxInt32 && g.InputCount(x) == 1 &&
            c != helios_ir.NoNode && g.Op(c) == helios_ir.Op.ConstInt32 && g.NodeAt(c).imm == u64(state) {
            d := g.Input(x, 0)
            if OsrIsDepTest(g, d) {
                return d
            }
        }
    }
    return helios_ir.NoNode
}

/// The in-place frame state at (`code`, `offset`): the frame stays as the entry received it, every recipe `Keep`
/// (12 5.9). It names no value, header cells included, which no other frame state does (CT4.1). The exit encoder
/// must make every recipe of such a state `Keep`: read as ordinary recipes it would write `undefined` over every
/// cell, `argc` included (status: open item O3).
export OsrInPlaceState(g: mut helios_ir.Graph, code: u32, offset: u32): layout.CompileError!helios_ir.FrameStateId {
    empty: [helios_ir.FsRegs]helios_ir.NodeId = [helios_ir.NoNode; helios_ir.FsRegs]
    return try g.InternFrameState(code, offset, helios_ir.NoFrameState, helios_ir.NoReg, empty[..])
}

/// True when `fs` is an in-place state (`OsrInPlaceState`): its exit keeps every cell.
export OsrIsInPlace(g: &helios_ir.Graph, fs: helios_ir.FrameStateId): bool {
    if fs == helios_ir.NoFrameState || int(fs) >= g.FrameStateCount() {
        return false
    }
    st := g.FrameStateAt(fs)
    if int(st.nvalues) != helios_ir.FsRegs || st.parent != helios_ir.NoFrameState || st.pending != helios_ir.NoReg {
        return false
    }
    for k in 0..helios_ir.FsRegs {
        if g.FrameStateValue(fs, k) != helios_ir.NoNode {
            return false
        }
    }
    return true
}

/// Ends block `b` with an in-place exit at (`code`, `offset`): the baseline resumes there in the frame as received.
export OsrExitInPlace(g: mut helios_ir.Graph, b: helios_ir.BlockId, code: u32, offset: u32): layout.CompileError!helios_ir.NodeId {
    fs := try OsrInPlaceState(g, code, offset)
    return try g.SetExit(b, helios_ir.CheckKind.TierUp, fs)
}
