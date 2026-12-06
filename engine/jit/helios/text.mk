// Why: Optimization and fuzz tests need a canonical, deterministic human-readable text format for `helios_ir.Graph`.
// What: `PrintGraph`, `TextNoName`, `TextNames`, `TextPrinted`, `TextNameAll`, `TextPut`, `TextPutNum`, `TextPutHex`, `TextPutName`, `TextPutOperand`, `TextPutOperands`, `TextPrintBlock`, `TextPrintNode`, `TextPutAttrs`, and `TextPrintState`.
// How: Numbers live blocks, nodes, and referenced frame states deterministically in print order so printing a parsed graph reproduces identical text; reachable from tests and fuzz targets only.
//
// Text format:
//
//     b0:
//       v0 = Param:T #0x4
//       v1 = UnboxInt32:I32 v0
//       v2 = Int32AddChecked:I32 v1, v1 !NoOverflow @fs0
//       Branch v3 -> b1, b2
//     b1 <- b0, b2:
//       v4 = Phi:I32 v2, v5
//       Return v6
//     floating:
//       v7 = Int32Mul:I32 v1, v2
//     fs0 = 0 4 - - [v0, v0, v0, v0, v1, -]
//
// A block line names the block and, after `<-`, its predecessor edges in phi-operand order. A node line is
// `vN = Op:Rep` and its operands (`-` for unset), followed by attributes: `#imm` (hex or decimal), `[w, ...]`
// (`ImmUse.Extra` run), `!CheckKind`, `%flags`, `{locs}`, `~Effect` (when different from the op's default),
// `@fsN`, and `^code:offset` (a check's own site). A terminator line is `Op`, operands, `-> bA, bB`, and
// attributes. Detached nodes follow `floating:`. A frame-state line is `fsN = code offset parent pending [values]`,
// using `-` for no parent, no pending register, or a dead register.

import helios_ir
import layout

// No name: a node the printer does not print (removed, forwarded, or a terminator).
const TextNoName: u32 = 0xFFFF_FFFF

// The printer's numbering: a name per printed node, block and referenced frame state.
view struct TextNames {
    node: mut []u32
    block: mut []u32
    state: mut []u32
}

// True when node `n` is printed: live, not forwarded, not a terminator.
TextPrinted(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    return helios_ir.IsLiveNode(g, n) && !helios_ir.Info(g.Op(n)).terminator
}

// Numbers every printed block, node and frame state in print order.
TextNameAll(a: &Arena, g: &helios_ir.Graph): layout.CompileError!TextNames from a {
    var node := a.Slice[u32](g.NodeCount()) else { fail helios_ir.LimitError() }
    var block := a.Slice[u32](g.BlockCount()) else { fail helios_ir.LimitError() }
    var state := a.Slice[u32](g.FrameStateCount()) else { fail helios_ir.LimitError() }
    node.Fill(TextNoName)
    block.Fill(TextNoName)
    state.Fill(TextNoName)
    var nb: u32 = 0
    var nn: u32 = 0
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead {
            continue
        }
        block[bi] = nb
        nb += 1
        var n := g.FirstPhi(b)
        for n != helios_ir.NoNode {
            node[int(n)] = nn
            nn += 1
            n = g.Next(n)
        }
        n = g.First(b)
        for n != helios_ir.NoNode {
            node[int(n)] = nn
            nn += 1
            n = g.Next(n)
        }
    }
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if g.IsFloating(n) && TextPrinted(g, n) {
            node[i] = nn
            nn += 1
        }
    }
    // A frame state is printed when a printed node or terminator names it, or a printed state names it as parent.
    var used := a.Slice[bool](g.FrameStateCount()) else { fail helios_ir.LimitError() }
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) {
            continue
        }
        var fs := g.NodeAt(n).frame_state
        for fs != helios_ir.NoFrameState && !used[int(fs)] {
            used[int(fs)] = true
            fs = g.FrameStateAt(fs).parent
        }
    }
    var ns: u32 = 0
    for i in 0..g.FrameStateCount() {
        if used[i] {
            state[i] = ns
            ns += 1
        }
    }
    return TextNames(node: node, block: block, state: state)
}

/// The text form of `g` (see the file comment), in `a`.
export PrintGraph(a: &Arena, g: &helios_ir.Graph): layout.CompileError!str from a {
    names := try TextNameAll(a, g)
    var t := Text.New(a)
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead {
            continue
        }
        try TextPrintBlock(a, mut t, g, &names, b)
    }
    var header := false
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !g.IsFloating(n) || !TextPrinted(g, n) {
            continue
        }
        if !header {
            try TextPut(mut t, "floating:\n")
            header = true
        }
        try TextPrintNode(a, mut t, g, &names, n)
    }
    for i in 0..g.FrameStateCount() {
        if names.state[i] != TextNoName {
            try TextPrintState(a, mut t, g, &names, Trunc[u32](i))
        }
    }
    return t.Done()
}

// Appends `s` to `t`; an exhausted arena is the compile's limit.
TextPut(t: mut Text, s: str): layout.CompileError!void {
    t.Push(s) else { fail helios_ir.LimitError() }
}

// Appends the decimal `v`.
TextPutNum(a: &Arena, t: mut Text, v: u64): layout.CompileError!void {
    s := a.Fmt("{v}", (v)) else { fail helios_ir.LimitError() }
    try TextPut(t, s)
}

// Appends `0x` and the hex `v`.
TextPutHex(a: &Arena, t: mut Text, v: u64): layout.CompileError!void {
    s := a.Fmt("0x{v:x}", (v)) else { fail helios_ir.LimitError() }
    try TextPut(t, s)
}

// Appends `prefix` and the name `v`, or `-` for none.
TextPutName(a: &Arena, t: mut Text, prefix: str, v: u32): layout.CompileError!void {
    if v == TextNoName {
        try TextPut(t, "-")
        return
    }
    try TextPut(t, prefix)
    try TextPutNum(a, t, u64(v))
}

// Appends operand `d`'s name: `-` when unset, `x` and its id when it is not printed (removed: the parser refuses it).
TextPutOperand(a: &Arena, t: mut Text, g: &helios_ir.Graph, names: &TextNames, d: helios_ir.NodeId): layout.CompileError!void {
    if d == helios_ir.NoNode {
        try TextPut(t, "-")
        return
    }
    nm := names.node[int(d)]
    if nm == TextNoName {
        try TextPut(t, "x")
        try TextPutNum(a, t, u64(d))
        return
    }
    try TextPutName(a, t, "v", nm)
}

// Appends ` ` and `n`'s operands, comma-separated.
TextPutOperands(a: &Arena, t: mut Text, g: &helios_ir.Graph, names: &TextNames, n: helios_ir.NodeId): layout.CompileError!void {
    for k in 0..g.InputCount(n) {
        sep := if k == 0 { " " } else { ", " }
        try TextPut(t, sep)
        try TextPutOperand(a, t, g, names, g.Input(n, k))
    }
}

// Prints block `b`: its line, its phis and nodes, its terminator.
TextPrintBlock(a: &Arena, t: mut Text, g: &helios_ir.Graph, names: &TextNames, b: helios_ir.BlockId): layout.CompileError!void {
    try TextPutName(a, t, "b", names.block[int(b)])
    preds := g.Preds(b)
    for i, p in preds {
        sep := if i == 0 { " <- " } else { ", " }
        try TextPut(t, sep)
        try TextPutName(a, t, "b", names.block[int(p)])
    }
    try TextPut(t, ":\n")
    var n := g.FirstPhi(b)
    for n != helios_ir.NoNode {
        try TextPrintNode(a, t, g, names, n)
        n = g.Next(n)
    }
    n = g.First(b)
    for n != helios_ir.NoNode {
        try TextPrintNode(a, t, g, names, n)
        n = g.Next(n)
    }
    term := g.Terminator(b)
    if term == helios_ir.NoNode {
        return
    }
    try TextPut(t, "  ")
    try TextPut(t, helios_ir.Info(g.Op(term)).name)
    try TextPutOperands(a, t, g, names, term)
    for i, s in g.Succs(b) {
        sep := if i == 0 { " -> " } else { ", " }
        try TextPut(t, sep)
        try TextPutName(a, t, "b", names.block[int(s)])
    }
    try TextPutAttrs(a, t, g, names, term)
    try TextPut(t, "\n")
}

// Prints node `n`'s line.
TextPrintNode(a: &Arena, t: mut Text, g: &helios_ir.Graph, names: &TextNames, n: helios_ir.NodeId): layout.CompileError!void {
    try TextPut(t, "  ")
    try TextPutName(a, t, "v", names.node[int(n)])
    try TextPut(t, " = ")
    try TextPut(t, helios_ir.Info(g.Op(n)).name)
    try TextPut(t, ":")
    try TextPut(t, g.RepOf(n).Name())
    try TextPutOperands(a, t, g, names, n)
    try TextPutAttrs(a, t, g, names, n)
    try TextPut(t, "\n")
}

// Appends `n`'s attributes that differ from a fresh node's (`helios_ir.DefaultLocs`, `DefaultFlags`).
TextPutAttrs(a: &Arena, t: mut Text, g: &helios_ir.Graph, names: &TextNames, n: helios_ir.NodeId): layout.CompileError!void {
    nd := g.NodeAt(n)
    info := helios_ir.Info(nd.op)
    if info.imm == helios_ir.ImmUse.Extra {
        try TextPut(t, " [")
        for i, w in g.ExtraRun(nd.imm) {
            if i > 0 {
                try TextPut(t, ", ")
            }
            try TextPutNum(a, t, u64(w))
        }
        try TextPut(t, "]")
    } else if nd.imm != 0 {
        try TextPut(t, " #")
        try TextPutHex(a, t, nd.imm)
    }
    if nd.effect == helios_ir.Effect.Check || nd.op == helios_ir.Op.Exit {
        try TextPut(t, " !")
        try TextPut(t, nd.check.Name())
    }
    if nd.flags != helios_ir.DefaultFlags(nd.op) {
        try TextPut(t, " %")
        try TextPutHex(a, t, u64(nd.flags))
    }
    if nd.locs.bits != helios_ir.DefaultLocs(nd.op).bits {
        try TextPut(t, " {")
        try TextPutHex(a, t, nd.locs.bits)
        try TextPut(t, "}")
    }
    if nd.effect != info.effect {
        try TextPut(t, " ~")
        try TextPut(t, nd.effect.Name())
    }
    if nd.frame_state != helios_ir.NoFrameState {
        try TextPut(t, " @")
        try TextPutName(a, t, "fs", names.state[int(nd.frame_state)])
    }
    if nd.site != helios_ir.NoSite {
        site := g.SiteOf(n)
        try TextPut(t, " ^")
        try TextPutNum(a, t, u64(site.code))
        try TextPut(t, ":")
        try TextPutNum(a, t, u64(site.offset))
    }
}

// Prints frame state `fs`'s line.
TextPrintState(a: &Arena, t: mut Text, g: &helios_ir.Graph, names: &TextNames, fs: helios_ir.FrameStateId): layout.CompileError!void {
    st := g.FrameStateAt(fs)
    try TextPutName(a, t, "fs", names.state[int(fs)])
    try TextPut(t, " = ")
    try TextPutNum(a, t, u64(st.code))
    try TextPut(t, " ")
    try TextPutNum(a, t, u64(st.offset))
    try TextPut(t, " ")
    parent := if st.parent == helios_ir.NoFrameState { TextNoName } else { names.state[int(st.parent)] }
    try TextPutName(a, t, "fs", parent)
    try TextPut(t, " ")
    pending := if st.pending == helios_ir.NoReg { TextNoName } else { st.pending }
    try TextPutName(a, t, "", pending)
    try TextPut(t, " [")
    for k in 0..int(st.nvalues) {
        if k > 0 {
            try TextPut(t, ", ")
        }
        try TextPutOperand(a, t, g, names, g.FrameStateValue(fs, k))
    }
    try TextPut(t, "]\n")
}
