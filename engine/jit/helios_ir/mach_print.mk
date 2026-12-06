// Why: machine-level compiler tests and diagnostics need a deterministic textual dump
// of MachFunc instructions, constraints, flags, edges, and optional MachAlloc locations.
// What: MachText(f: &MachFunc, alloc: ?&MachAlloc, a: &Arena).
// How: walks blocks, parameters, instructions, operands, and edges in order, formatting
// each operand as `v<id>=<kind>[!late]:<constraint>[@<location>]` for debug output.

/// The text of `f` (with `alloc`'s operand locations when given), in `a`.
export MachText(f: &MachFunc, alloc: ?&MachAlloc, a: &Arena): WriteError!str from a {
    var t := Text.New(a)
    var w := t.Writer()
    for bi in 0..f.BlockCount() {
        b := Trunc[u32](bi)
        try Print(mut w, "b{b}(", (b))
        for k, v in f.Params(b) {
            sep := if k == 0 { "" } else { ", " }
            try Print(mut w, "{sep}v{v}", (sep, v))
        }
        try Print(mut w, "):\n")
        blk := f.BlockAt(b)
        for ii in 0..int(blk.ninsts) {
            try MachTextInst(mut w, f, alloc, blk.insts_at + Trunc[u32](ii))
        }
        for k in 0..int(blk.nsuccs) {
            e := blk.succs_at + Trunc[u32](k)
            try Print(mut w, "  -> b{to}(", (to: f.EdgeAt(e).to))
            for j, v in f.EdgeArgs(e) {
                sep := if j == 0 { "" } else { ", " }
                try Print(mut w, "{sep}v{v}", (sep, v))
            }
            try Print(mut w, ")\n")
        }
    }
    return t.Done()
}

// One instruction's line.
MachTextInst(w: mut Writer, f: &MachFunc, alloc: ?&MachAlloc, i: u32): WriteError!void {
    ins := f.InstAt(i)
    try Print(w, "  i{i} op{op}", (i, op: ins.op))
    names := ["safepoint", "js", "shim", "exit", "lazy", "term", "move"]
    var first := true
    for k in 0..7 {
        if (ins.flags & (u16(1) << Trunc[u16](k))) != 0 {
            sep := if first { " " } else { "|" }
            try Print(w, "{sep}{name}", (sep, name: names[k]))
            first = false
        }
    }
    for k, o in f.Operands(i) {
        kind := match o.kind {
            .Use { "use" }
            .Def { "def" }
            .UseDef { "usedef" }
        }
        late := if o.pos == OperandPos.Late { "!late" } else { "" }
        try Print(w, " v{v}={kind}{late}:", (v: o.vreg, kind, late))
        match o.constraint {
            .Any { try Print(w, "any") }
            .Reg { try Print(w, "reg") }
            .Fixed {
                try Print(w, "fixed(")
                try MachTextLoc(w, o.loc)
                try Print(w, ")")
            }
            .Stack { try Print(w, "stack") }
            .Reuse { try Print(w, "reuse{k}", (k: o.aux)) }
        }
        if al := alloc {
            try Print(w, "@")
            try MachTextLoc(w, al.OperandLoc(f, i, k))
        }
    }
    if !ins.clobbers.IsEmpty() {
        try Print(w, " {{clobbers {c}}}", (c: ins.clobbers.bits))
    }
    try Print(w, "\n")
}

// A location's text.
MachTextLoc(w: mut Writer, loc: Location): WriteError!void {
    match loc.kind {
        .None { try Print(w, "-") }
        .Gpr { try Print(w, "{r}", (r: loc.Gpr().Name())) }
        .Xmm { try Print(w, "xmm{x}", (x: loc.reg)) }
        .Slot { try Print(w, "[{s}]", (s: loc.at)) }
        .Const { try Print(w, "k{c}", (c: loc.at)) }
    }
}
