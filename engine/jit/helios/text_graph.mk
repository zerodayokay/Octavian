// Why: The `helios_ir` text parser must construct valid graphs even when operands, phis, blocks, or frame states are referenced before the lines that define them.
// What: `ParseGraph`, `TextLineKind`, `TextKindOf`, `TextFixup`, `TextStateRef`, `TextParser`, `TextNoRoom`, `TextRepNext`, and `TextParser` methods (`Blocks`, `Block`, `Lines`, `Operands`, `Holes`, `NodeLine`, `Phi`, `TermLine`, `Attrs`, `ExtraAttr`, `States`, `StateLine`, `NodeNamed`, `Resolve`).
// How: Parses in ordered passes — blocks first, then nodes, terminators, phis, and frame states — recording forward operand/frame-state fixups and resolving them through the graph's own builders.

import helios_ir

// What a line of the text form is.
enum TextLineKind {
    Blank
    Block
    Floating
    State
    Node
    Term
}

// The kind of `line`: blank or a comment (`//`), a block line (`bN...:`), `floating:`, a frame-state line, a node
// line (`  vN = ...`), or else a terminator line.
TextKindOf(line: str): TextLineKind {
    t := line.Trim()
    if t.Len() == 0 || t.StartsWith("//") {
        return TextLineKind.Blank
    }
    if t == "floating:" {
        return TextLineKind.Floating
    }
    if line.StartsWith("fs") {
        return TextLineKind.State
    }
    if line.StartsWith("b") {
        return TextLineKind.Block
    }
    if t.StartsWith("v") && t.Has("=") {
        return TextLineKind.Node
    }
    return TextLineKind.Term
}

// A deferred operand: operand `k` of node `n` names text node `name` (`TextNoName`: unset).
struct TextFixup {
    n: helios_ir.NodeId
    k: int
    name: u32
    line: u32
}

// A deferred frame-state reference of node `n`.
struct TextStateRef {
    n: helios_ir.NodeId
    name: u32
    line: u32
}

// The parser's state.
view struct TextParser {
    g: helios_ir.Graph
    blocks: Map[u32, u32]
    nodes: Map[u32, u32]
    states: Map[u32, u32]
    fixups: List[TextFixup]
    refs: List[TextStateRef]
    // The printed predecessors of every block, as runs of block names.
    preds: List[u32]
    pred_at: List[u32]
    pred_len: List[u32]
    // The block each line belongs to (`NoBlock` in the floating section, `DeadBlock` before the first block line).
    line_block: List[u32]
    // Scratch: one line's operand names.
    names: List[u32]
    holes: List[helios_ir.NodeId]
}

/// Parses the text form of a graph (text.mk) into a graph in `a`. A line it cannot read fails with its number;
/// it never panics.
export ParseGraph(a: &Arena, text: str): TextFailure!helios_ir.Graph from a {
    var p := TextParser(
        g: helios_ir.Graph.New(a),
        blocks: Map[u32, u32].New(a),
        nodes: Map[u32, u32].New(a),
        states: Map[u32, u32].New(a),
        fixups: List[TextFixup].New(a),
        refs: List[TextStateRef].New(a),
        preds: List[u32].New(a),
        pred_at: List[u32].New(a),
        pred_len: List[u32].New(a),
        line_block: List[u32].New(a),
        names: List[u32].New(a),
        holes: List[helios_ir.NodeId].New(a),
    )
    try p.Blocks(text)
    try p.Lines(text, TextLineKind.Node, false)
    try p.Lines(text, TextLineKind.Term, false)
    try p.Lines(text, TextLineKind.Node, true)
    try p.States(text)
    try p.Resolve()
    // The tables stay in the arena; only the graph is the result.
    TextParser(g, blocks, nodes, states, fixups, refs, preds, pred_at, pred_len, line_block, names, holes) := p
    _ = blocks
    _ = nodes
    _ = states
    _ = fixups
    _ = refs
    _ = preds
    _ = pred_at
    _ = pred_len
    _ = line_block
    _ = names
    _ = holes
    return g
}

// Oom as a parse failure.
TextNoRoom(): TextFailure {
    return helios_ir.LimitError()
}

// Pass 1: makes a block for every block line, in order, records its printed predecessors, and notes the block
// of every line.
TextParser.Blocks(mut self, text: str): TextFailure!void {
    var ln: u32 = 0
    var cur := helios_ir.DeadBlock
    for line in text.Lines() {
        ln += 1
        kind := TextKindOf(line)
        if kind == TextLineKind.Floating {
            cur = helios_ir.NoBlock
        }
        if kind != TextLineKind.Block {
            if (kind == TextLineKind.Node || kind == TextLineKind.Term) && cur == helios_ir.DeadBlock {
                // A node or terminator before any block line.
                fail TextError(line: ln)
            }
            self.line_block.Push(cur) else { fail TextNoRoom() }
            continue
        }
        var c := TextCursor(s: line, i: 0, line: ln)
        name := try c.Name("b")
        if name == TextNoName || self.blocks.Has(&name) {
            fail TextError(line: ln)
        }
        b := try self.g.AddBlock()
        cur = b
        self.line_block.Push(b) else { fail TextNoRoom() }
        self.blocks.Set(name, b) else { fail TextNoRoom() }
        self.pred_at.Push(Trunc[u32](self.preds.Len())) else { fail TextNoRoom() }
        var n: u32 = 0
        if c.Eat("<-") {
            for {
                pn := try c.Name("b")
                self.preds.Push(pn) else { fail TextNoRoom() }
                n += 1
                if !c.Eat(",") {
                    break
                }
            }
        }
        self.pred_len.Push(n) else { fail TextNoRoom() }
        try c.Expect(":")
        if !c.AtEnd() {
            fail TextError(line: ln)
        }
    }
    if self.g.BlockCount() == 0 {
        fail TextError(line: 0)
    }
}

// The block the text names `name`, or fails with line `ln`.
TextParser.Block(&self, name: u32, ln: u32): TextError!helios_ir.BlockId {
    b := self.blocks.Get(&name) else { fail TextError(line: ln) }
    return *b
}

// Passes 2 to 4: every node line (`want` Node; phis only when `phis`, else no phi) or every terminator line
// (`want` Term), each with the block pass 1 noted for it.
TextParser.Lines(mut self, text: str, want: TextLineKind, phis: bool): TextFailure!void {
    var ln: u32 = 0
    for line in text.Lines() {
        ln += 1
        if TextKindOf(line) != want {
            continue
        }
        block := self.line_block[int(ln) - 1]
        if block == helios_ir.DeadBlock {
            fail TextError(line: ln)
        }
        if want == TextLineKind.Term {
            try self.TermLine(line, block, ln)
        } else {
            try self.NodeLine(line, block, ln, phis)
        }
    }
}

// Reads the operand names of a node or terminator line into `self.names`: `vN` or `-`, comma-separated, up to an
// attribute, `->` or the end.
TextParser.Operands(mut self, c: mut TextCursor): TextFailure!void {
    self.names.Clear()
    ch := c.Peek()
    if !(ch == 0x76 || (ch == 0x2D && c.Peek2() != 0x3E)) {
        return
    }
    for {
        nm := try c.Name("v")
        self.names.Push(nm) else { fail TextNoRoom() }
        if !c.Eat(",") {
            return
        }
    }
}

// Fills `self.holes` with `k` unset operands.
TextParser.Holes(mut self, k: int): TextFailure!void {
    self.holes.Clear()
    for _ in 0..k {
        self.holes.Push(helios_ir.NoNode) else { fail TextNoRoom() }
    }
}

// The representation the text names next: a rep name, or `-` for none.
TextRepNext(c: mut TextCursor): TextError!helios_ir.Rep {
    if c.Peek() == 0x2D {
        c.i += 1
        return helios_ir.Rep.None
    }
    return helios_ir.RepFromName(c.Token()) else { fail TextError(line: c.line) }
}

// A node line: makes the node (a phi only in the phi pass, every other node only in the other), records its
// operands and frame-state reference, and applies its attributes.
TextParser.NodeLine(mut self, line: str, block: helios_ir.BlockId, ln: u32, phis: bool): TextFailure!void {
    var c := TextCursor(s: line, i: 0, line: ln)
    name := try c.Name("v")
    try c.Expect("=")
    op := helios_ir.OpFromName(c.Token()) else { fail TextError(line: ln) }
    if (op == helios_ir.Op.Phi) != phis {
        return
    }
    if name == TextNoName || self.nodes.Has(&name) || helios_ir.Info(op).terminator {
        fail TextError(line: ln)
    }
    try c.Expect(":")
    rep := try TextRepNext(mut c)
    try self.Operands(mut c)
    k := self.names.Len()
    var n := helios_ir.NoNode
    if phis {
        n = try self.Phi(block, rep, ln)
    } else {
        try self.Holes(k)
        n = try self.g.Add(block, op, rep, self.holes.Items())
        for i in 0..k {
            nm := self.names[i]
            self.fixups.Push(TextFixup(n: n, k: i, name: nm, line: ln)) else { fail TextNoRoom() }
        }
    }
    self.nodes.Set(name, n) else { fail TextNoRoom() }
    try self.Attrs(mut c, n)
}

// Makes a phi of `block` whose operands, in `self.names`, follow the block line's printed predecessors, and records
// each against the edge it names.
TextParser.Phi(mut self, block: helios_ir.BlockId, rep: helios_ir.Rep, ln: u32): TextFailure!helios_ir.NodeId {
    if block == helios_ir.NoBlock {
        fail TextError(line: ln)
    }
    at := int(self.pred_at[int(block)])
    np := int(self.pred_len[int(block)])
    if self.names.Len() != np || np != self.g.Preds(block).Len() {
        fail TextError(line: ln)
    }
    n := try self.g.AddPhi(block, rep)
    for j in 0..np {
        // Printed slot j is the o-th printed edge from block p; it feeds the o-th edge from p in the graph.
        pname := self.preds[at + j]
        var o := 0
        for x in 0..j {
            if self.preds[at + x] == pname {
                o += 1
            }
        }
        p := try self.Block(pname, ln)
        var slot := -1
        for i, q in self.g.Preds(block) {
            if q == p {
                if o == 0 {
                    slot = i
                    break
                }
                o -= 1
            }
        }
        if slot < 0 {
            fail TextError(line: ln)
        }
        nm := self.names[j]
        self.fixups.Push(TextFixup(n: n, k: slot, name: nm, line: ln)) else { fail TextNoRoom() }
    }
    return n
}

// A terminator line: ends `block` with it (a second one is an error), its operands recorded, its attributes
// applied.
TextParser.TermLine(mut self, line: str, block: helios_ir.BlockId, ln: u32): TextFailure!void {
    if block == helios_ir.NoBlock || self.g.Terminator(block) != helios_ir.NoNode {
        fail TextError(line: ln)
    }
    var c := TextCursor(s: line, i: 0, line: ln)
    op := helios_ir.OpFromName(c.Token()) else { fail TextError(line: ln) }
    if !helios_ir.Info(op).terminator {
        fail TextError(line: ln)
    }
    try self.Operands(mut c)
    k := self.names.Len()
    // The successors follow the operand names in `self.names`.
    if c.Eat("->") {
        for {
            bn := try c.Name("b")
            b := try self.Block(bn, ln)
            self.names.Push(b) else { fail TextNoRoom() }
            if !c.Eat(",") {
                break
            }
        }
    }
    try self.Holes(k)
    t := try self.g.SetTerminator(block, op, self.holes.Items(), self.names.Items()[k..])
    for i in 0..k {
        nm := self.names[i]
        self.fixups.Push(TextFixup(n: t, k: i, name: nm, line: ln)) else { fail TextNoRoom() }
    }
    try self.Attrs(mut c, t)
}

// Applies a line's attributes to node `n` (text.mk's list).
TextParser.Attrs(mut self, c: mut TextCursor, n: helios_ir.NodeId): TextFailure!void {
    ln := c.line
    for {
        ch := c.Peek()
        if ch == 0 {
            return
        }
        c.i += 1
        match ch {
            0x23 {
                v := try c.Num()
                try self.g.SetImm(n, v)
            }
            0x5B {
                try self.ExtraAttr(c, n)
            }
            0x21 {
                k := helios_ir.CheckKindFromName(c.Token()) else { fail TextError(line: ln) }
                try self.g.SetCheckKind(n, k)
            }
            0x25 {
                v := try c.Num()
                if v > 0xFF {
                    fail TextError(line: ln)
                }
                try self.g.SetFlags(n, Trunc[u8](v))
            }
            0x7B {
                v := try c.Num()
                try c.Expect("}")
                try self.g.SetLocs(n, helios_ir.LocSet(bits: v))
            }
            0x7E {
                e := helios_ir.EffectFromName(c.Token()) else { fail TextError(line: ln) }
                try self.g.SetEffect(n, e)
            }
            0x40 {
                nm := try c.Name("fs")
                if nm == TextNoName {
                    fail TextError(line: ln)
                }
                self.refs.Push(TextStateRef(n: n, name: nm, line: ln)) else { fail TextNoRoom() }
            }
            0x5E {
                code := try c.Num()
                try c.Expect(":")
                off := try c.Num()
                if code > 0xFFFF_FFFF || off > 0xFFFF_FFFF {
                    fail TextError(line: ln)
                }
                try self.g.SetSite(n, Trunc[u32](code), Trunc[u32](off))
            }
            _ {
                fail TextError(line: ln)
            }
        }
    }
}

// `[w, ...]`: the words become the node's extra run.
TextParser.ExtraAttr(mut self, c: mut TextCursor, n: helios_ir.NodeId): TextFailure!void {
    self.names.Clear()
    if !c.Eat("]") {
        for {
            v := try c.Num()
            if v > 0xFFFF_FFFF {
                fail TextError(line: c.line)
            }
            self.names.Push(Trunc[u32](v)) else { fail TextNoRoom() }
            if !c.Eat(",") {
                break
            }
        }
        try c.Expect("]")
    }
    imm := try self.g.AddExtra(self.names.Items())
    try self.g.SetImm(n, imm)
}

// Pass 5: interns every frame state, in order, so a parent comes before its children.
TextParser.States(mut self, text: str): TextFailure!void {
    var ln: u32 = 0
    for line in text.Lines() {
        ln += 1
        if TextKindOf(line) != TextLineKind.State {
            continue
        }
        try self.StateLine(line, ln)
    }
}

// One frame-state line: `fsN = code offset parent pending [values]`.
TextParser.StateLine(mut self, line: str, ln: u32): TextFailure!void {
    var c := TextCursor(s: line, i: 0, line: ln)
    name := try c.Name("fs")
    if name == TextNoName || self.states.Has(&name) {
        fail TextError(line: ln)
    }
    try c.Expect("=")
    code := try c.Num()
    offset := try c.Num()
    pname := try c.Name("fs")
    var parent := helios_ir.NoFrameState
    if pname != TextNoName {
        ps := self.states.Get(&pname) else { fail TextError(line: ln) }
        parent = *ps
    }
    var pending := helios_ir.NoReg
    if c.Peek() == 0x2D {
        c.i += 1
    } else {
        v := try c.Num()
        if v >= 0xFFFF_FFFF {
            fail TextError(line: ln)
        }
        pending = Trunc[u32](v)
    }
    try c.Expect("[")
    try self.Operands(mut c)
    try c.Expect("]")
    if code > 0xFFFF_FFFF || offset > 0xFFFF_FFFF || self.names.Len() < helios_ir.FsRegs || !c.AtEnd() {
        fail TextError(line: ln)
    }
    self.holes.Clear()
    for i in 0..self.names.Len() {
        id := try self.NodeNamed(self.names[i], ln)
        self.holes.Push(id) else { fail TextNoRoom() }
    }
    fs := try self.g.InternFrameState(Trunc[u32](code), Trunc[u32](offset), parent, pending, self.holes.Items())
    self.states.Set(name, fs) else { fail TextNoRoom() }
}

// The node the text names `name` (`NoNode` for `-`), or fails with line `ln`.
TextParser.NodeNamed(&self, name: u32, ln: u32): TextError!helios_ir.NodeId {
    if name == TextNoName {
        return helios_ir.NoNode
    }
    id := self.nodes.Get(&name) else { fail TextError(line: ln) }
    return *id
}

// Pass 6: every operand and frame-state reference, now that every name is known.
TextParser.Resolve(mut self): TextFailure!void {
    for i in 0..self.fixups.Len() {
        f := self.fixups[i]
        id := try self.NodeNamed(f.name, f.line)
        try self.g.SetInput(f.n, f.k, id)
    }
    for i in 0..self.refs.Len() {
        r := self.refs[i]
        fs := self.states.Get(&r.name) else { fail TextError(line: r.line) }
        try self.g.SetFrameState(r.n, *fs)
    }
}
