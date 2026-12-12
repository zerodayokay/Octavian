// Why: Lowers array literals, object literals, and template/tagged-template literals into Lumen bytecode.
// What: `DefineEnumerable`, `NamePrefixNone`, `NamePrefixGet`, `NamePrefixSet`, and internal `FnGen` literal-lowering methods.
// How: Implements ECMA-262 13.2.4, 13.2.5, and 13.2.8: batches leading plain array elements into `NewArrayFromRun`, handles `__proto__` setters via `SetProtoLiteral`, and caches tagged template objects.

import prism
import spectrum.ops

/// DefineMethod, DefineGetter and DefineSetter `flags` bit: the property is enumerable (an
/// object literal's; class methods are not).
export const DefineEnumerable: i32 = 1

/// SetFunctionName's `prefix` immediate for no prefix (10.2.9).
export const NamePrefixNone: i32 = 0
/// SetFunctionName's `prefix` immediate for "get" (10.2.9).
export const NamePrefixGet: i32 = 1
/// SetFunctionName's `prefix` immediate for "set" (10.2.9).
export const NamePrefixSet: i32 = 2

// The constant-pool index of the atom `length`, the one name the generator spells itself.
FnGen.LengthK(mut self): GenError!Operand {
    return OpConst(try self.cb.consts.AddAtom(self.map.length, "length"))
}

// The most leading elements an array literal evaluates into one register run: the rest are
// defined one by one, so a long literal neither grows the frame (register frame size filled on every
// call) nor reaches its cap.
const MaxLiteralRun: int = 64

// An array literal (13.2.4.1).
FnGen.ArrayLiteral(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    v := try self.Dest(dst)
    try self.ArrayFromItems(self.br.extra[int(n.a)..int(n.a) + int(n.b)], v.reg)
    return v
}

// Builds the array of `items` in `arr` (ArrayAccumulation, 13.2.4.1): the leading plain
// elements as one run (NewArrayFromRun), then each element at its index, a spread through
// SpreadInto, a hole by moving the index on; after a spread the index is the array's length.
FnGen.ArrayFromItems(mut self, items: []u32, arr: u32): GenError!void {
    var lead := 0
    for lead < items.Len() && lead < MaxLiteralRun && !IsHoleOrSpread(self.br, items[lead]) {
        lead += 1
    }
    run := try self.ArgRun(items[0..lead])
    try self.S2(ops.Op.NewArrayFromRun, OpReg(arr), run)
    try self.FreeRun(run)
    if lead == items.Len() {
        return
    }
    idx := try self.Temp()
    var next := lead
    var dynamic := false
    var trailing_hole := false
    for it in items[lead..] {
        n := self.br.nodes[int(it)]
        self.pos = n.pos
        trailing_hole = n.kind == prism.NodeKind.Elision
        if n.kind == prism.NodeKind.SpreadExpr {
            s := try self.Expr(n.a, none)
            try self.S2(ops.Op.SpreadInto, OpReg(arr), OpReg(s.reg))
            self.Release(s)
            dynamic = true
            continue
        }
        if n.kind == prism.NodeKind.Elision {
            if dynamic {
                try self.LoadLength(idx, arr)
                try self.S3(ops.Op.AddImm, OpReg(idx), OpReg(idx), OpImm(1))
                try self.S3(ops.Op.SetNamed, OpReg(arr), try self.LengthK(), OpReg(idx))
            } else {
                next += 1
            }
            continue
        }
        e := try self.Expr(it, none)
        if dynamic {
            try self.LoadLength(idx, arr)
        } else {
            try self.E2(ops.Op.LdInt, OpReg(idx), OpImm(Trunc[i32](next)))
            next += 1
        }
        try self.S3(ops.Op.DefineKeyed, OpReg(arr), OpReg(idx), OpReg(e.reg))
        self.Release(e)
    }
    // Trailing holes count in the length (13.2.4.1 ElisionWidth).
    if trailing_hole && !dynamic {
        try self.E2(ops.Op.LdInt, OpReg(idx), OpImm(Trunc[i32](next)))
        try self.S3(ops.Op.SetNamed, OpReg(arr), try self.LengthK(), OpReg(idx))
    }
    self.Free(idx)
}

// Whether an array element is a hole or a spread.
IsHoleOrSpread(br: &prism.BodyRecord, node: u32): bool {
    k := br.nodes[int(node)].kind
    return k == prism.NodeKind.Elision || k == prism.NodeKind.SpreadExpr
}

// Loads `arr.length` into `dst`: the array is the literal's own, so the read is unobservable.
FnGen.LoadLength(mut self, dst: u32, arr: u32): GenError!void {
    try self.S3(ops.Op.GetNamed, OpReg(dst), OpReg(arr), try self.LengthK())
}

// An object literal (13.2.5.4): an empty object, then each property defined in order.
FnGen.ObjectLiteral(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    v := try self.Dest(dst)
    k := try self.cb.consts.AddObjectBlueprint(0, 0, b"")
    try self.S2(ops.Op.NewObject, OpReg(v.reg), OpConst(k))
    for p in self.br.extra[int(n.a)..int(n.a) + int(n.b)] {
        pn := self.br.nodes[int(p)]
        self.pos = pn.pos
        match pn.kind {
            .SpreadExpr {
                s := try self.Expr(pn.a, none)
                try self.E3(ops.Op.CopyDataProps, OpReg(v.reg), OpReg(s.reg), OpRegRun(self.temp_base + self.temp_top, 0))
                self.Release(s)
            }
            .Property { try self.DefineProperty(v.reg, pn) }
            .MethodProperty { try self.DefineMethodProperty(v.reg, pn) }
            _ { fail GenInternal(pos: pn.pos) }
        }
    }
    return v
}

// A property key that is a name known at compile time: its atom, or none for a computed or
// numeric key.
FnGen.StaticKey(&self, key: prism.AstNode, computed: bool): ?u32 {
    return StaticKeyOf(self.unit, key, computed)
}

// StaticKey over `unit`'s atoms and literals.
StaticKeyOf(unit: &prism.ParseUnit, key: prism.AstNode, computed: bool): ?u32 {
    if computed {
        return none
    }
    return match key.kind {
        .IdentRef { some(key.a) }
        .LiteralStr {
            text := str.From(unit.lits.strings.Items()[int(key.a)].cooked) else { return none }
            a := unit.atoms.Lookup(text)
            if a == prism.NoAtom { none } else { some(a) }
        }
        _ { none }
    }
}

// Evaluates a key that is not a static name into a fresh temporary as a property key
// (ToPropertyKey, 13.2.5.4 PropertyDefinitionEvaluation step 1 via 13.2.5.5).
FnGen.KeyValue(mut self, key: u32): GenError!u32 {
    t := try self.Temp()
    _ = try self.Expr(key, some(t))
    try self.E2(ops.Op.ToPropertyKey, OpReg(t), OpReg(t))
    return t
}

// Whether object literal property `pn` is the special prototype setter `{ __proto__: v }`
// or `{ "__proto__": v }` (ECMA-262 B.3.1 / 13.2.5.5: non-computed, non-shorthand only).
IsProtoLiteralKey(br: &prism.BodyRecord, unit: &prism.ParseUnit, pn: prism.AstNode): bool {
    if (pn.flags & (prism.NodeFlagComputed | prism.NodeFlagShorthand)) != 0 {
        return false
    }
    key := br.nodes[int(pn.a)]
    return match key.kind {
        .IdentRef { unit.atoms.Name(key.a) == "__proto__" }
        .LiteralStr {
            text := str.From(unit.lits.strings.Items()[int(key.a)].cooked) else { return false }
            text == "__proto__"
        }
        _ { false }
    }
}

// `key: value` and `{ name }` (13.2.5.4): `{ __proto__: v }` / `{ "__proto__": v }` emits
// SetProtoLiteral (B.3.1); any other static key is DefineNamed, computed/numeric is DefineKeyed.
FnGen.DefineProperty(mut self, obj: u32, pn: prism.AstNode): GenError!void {
    if IsProtoLiteralKey(self.br, self.unit, pn) {
        val := try self.Expr(pn.b, none)
        try self.E2(ops.Op.SetProtoLiteral, OpReg(obj), OpReg(val.reg))
        self.Release(val)
        return
    }
    computed := pn.flags & prism.NodeFlagComputed != 0
    key := self.br.nodes[int(pn.a)]
    if atom := self.StaticKey(key, computed) {
        val := try self.Expr(pn.b, none)
        try self.S3(ops.Op.DefineNamed, OpReg(obj), try self.AtomK(atom), OpReg(val.reg))
        self.Release(val)
        return
    }
    k := try self.KeyValue(pn.a)
    val := try self.NamedValue(pn.b, k)
    try self.S3(ops.Op.DefineKeyed, OpReg(obj), OpReg(k), OpReg(val.reg))
    self.Release(val)
    self.Free(k)
}

// ECMA-262 8.4.5 NamedEvaluation with a property key evaluated at run time.
FnGen.NamedValue(mut self, node: u32, key: u32): GenError!Val {
    id := UnwrapParens(self.br, node)
    if !IsAnonymousFunction(self.br, id) {
        return try self.Expr(node, none)
    }
    inner := self.br.nodes[int(id)]
    if inner.kind == prism.NodeKind.ClassExpr {
        return try self.EmitClass(id, inner, none, key)
    }
    val := try self.Expr(node, none)
    try self.E3(ops.Op.SetFunctionName, OpReg(val.reg), OpReg(key), OpImm(NamePrefixNone))
    return val
}

// Whether `node` is an anonymous function or class definition (8.4.3 IsAnonymousFunctionDefinition).
IsAnonymousFunction(br: &prism.BodyRecord, node: u32): bool {
    n := br.nodes[int(node)]
    if n.kind == prism.NodeKind.ArrowExpr {
        return true
    }
    if n.kind == prism.NodeKind.ClassExpr {
        return br.extra[int(n.a)] == prism.NoAtom
    }
    return n.kind == prism.NodeKind.FunctionExpr && n.b == prism.NoAtom
}

// A method, getter or setter of an object literal (15.4.4 MethodDefinitionEvaluation): its
// closure is defined under its key; an accessor's name takes its prefix at run time (10.2.9).
FnGen.DefineMethodProperty(mut self, obj: u32, pn: prism.AstNode): GenError!void {
    computed := pn.flags & prism.NodeFlagComputed != 0
    key := self.br.nodes[int(pn.a)]
    var k: u32 = 0
    static_name := self.StaticKey(key, computed)
    if atom := static_name {
        k = try self.Temp()
        try self.E2(ops.Op.LdConst, OpReg(k), try self.AtomK(atom))
    } else {
        k = try self.KeyValue(pn.a)
    }
    f := try self.Temp()
    try self.Closure(pn.b, f)
    getter := pn.flags & prism.NodeFlagGetter != 0
    setter := pn.flags & prism.NodeFlagSetter != 0
    // A key known only at run time (computed, numeric) names the method then (10.2.9): Prism's
    // name for a numeric key is its source text, not its canonical string (`0x10` is "16").
    if getter || setter || static_name.IsNone() {
        prefix := if getter { NamePrefixGet } else if setter { NamePrefixSet } else { NamePrefixNone }
        try self.E3(ops.Op.SetFunctionName, OpReg(f), OpReg(k), OpImm(prefix))
    }
    op := if getter { ops.Op.DefineGetter } else if setter { ops.Op.DefineSetter } else { ops.Op.DefineMethod }
    try self.E4(op, OpReg(obj), OpReg(k), OpReg(f), OpImm(DefineEnumerable))
    self.Free(f)
    self.Free(k)
}

// An untagged template (13.2.8.6): the cooked strings and ToString of each substitution,
// concatenated left to right.
FnGen.Template(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    items := self.br.extra[int(n.a)..int(n.a) + int(n.b)]
    v := try self.Dest(dst)
    var first := true
    for it in items {
        e := self.br.nodes[int(it)]
        if e.kind == prism.NodeKind.TemplateQuasi {
            cooked := self.unit.lits.quasis.Items()[int(e.a)].cooked else {
                fail GenInternal(pos: e.pos)
            }
            q := self.map.Quasi(e.a)
            if first {
                k := try self.cb.consts.AddAtomBytes(q, cooked)
                try self.E2(ops.Op.LdConst, OpReg(v.reg), OpConst(k))
                first = false
            } else if cooked.Len() > 0 {
                t := try self.Temp()
                k := try self.cb.consts.AddAtomBytes(q, cooked)
                try self.E2(ops.Op.LdConst, OpReg(t), OpConst(k))
                try self.S3(ops.Op.Add, OpReg(v.reg), OpReg(v.reg), OpReg(t))
                self.Free(t)
            }
            continue
        }
        t := try self.Temp()
        _ = try self.Expr(it, some(t))
        try self.E2(ops.Op.ToString, OpReg(t), OpReg(t))
        try self.S3(ops.Op.Add, OpReg(v.reg), OpReg(v.reg), OpReg(t))
        self.Free(t)
    }
    return v
}

// A tagged template (13.3.11): the tag is called with the site's template object (one per site
// per realm, GetTemplateObject) and the substitutions.
FnGen.TaggedTemplate(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    tpl := self.br.nodes[int(n.b)]
    fnr := try self.Temp()
    rv := ResultReg(dst, fnr)
    thisr := if try self.CalleeHasThis(n.a) { try self.Temp() } else { NoReg }
    has_this := try self.Callee(n.a, fnr, thisr, none)
    start := self.temp_base + self.temp_top
    obj := try self.Temp()
    k := try self.TemplateSite(n.b, tpl)
    try self.E2(ops.Op.GetTemplateObject, OpReg(obj), OpConst(k))
    var count: u32 = 1
    for it in self.br.extra[int(tpl.a)..int(tpl.a) + int(tpl.b)] {
        if self.br.nodes[int(it)].kind != prism.NodeKind.TemplateQuasi {
            _ = try self.ExprTemp(it)
            count += 1
        }
    }
    run := OpRegRun(start, count)
    if has_this {
        try self.S4(ops.Op.Call, OpReg(rv.reg), OpReg(fnr), OpReg(thisr), run)
    } else {
        try self.S3(ops.Op.CallUndefThis, OpReg(rv.reg), OpReg(fnr), run)
    }
    self.FreeFrom(start)
    if thisr != NoReg {
        self.Free(thisr)
    }
    return try self.EndCall(rv, fnr)
}

// The template constant of the site `site`: per string, its raw bytes and, when it
// has one, its cooked bytes. The payload: count (u32), then per string the raw length (u32)
// and bytes, a cooked flag (u8), and with it the cooked length (u32) and bytes.
FnGen.TemplateSite(mut self, site: u32, tpl: prism.AstNode): GenError!u32 {
    var payload := List[u8].New(self.a)
    var count: u32 = 0
    items := self.br.extra[int(tpl.a)..int(tpl.a) + int(tpl.b)]
    for it in items {
        if self.br.nodes[int(it)].kind == prism.NodeKind.TemplateQuasi {
            count += 1
        }
    }
    try PushU32LE(mut payload, count)
    for it in items {
        e := self.br.nodes[int(it)]
        if e.kind != prism.NodeKind.TemplateQuasi {
            continue
        }
        q := &self.unit.lits.quasis.Items()[int(e.a)]
        try PushBytes(mut payload, q.raw)
        if c := q.cooked {
            try payload.Push(1)
            try PushBytes(mut payload, c)
        } else {
            try payload.Push(0)
        }
    }
    return try self.cb.consts.AddTemplate(site, payload.Items())
}

// Appends a u32 length and the bytes.
PushBytes(out: mut List[u8], b: []u8): OutOfMemory!void {
    try PushU32LE(out, Trunc[u32](b.Len()))
    for x in b {
        try out.Push(x)
    }
}
