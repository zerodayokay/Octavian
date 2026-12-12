// Compile-time zero-VNode static-template TSX SSR lowering.
//
// Active ONLY in ES modules (`ParseGoal.ModuleGoal`, review `B-1`) when `jsx.mode == ts.JsxMode.Automatic &&
// jsx.ssr_template_lowering == true`. Flattens static-literal-attribute intrinsic HTML5 element subtrees
// (strict XSS-safe allowlist) into frozen hoisted module top-level template chunk arrays:
//
//   const __ssr_t0 = Object.freeze(["<tr><td>", "</td><td class=\"sku\">", "</td></tr>"]);
//
// or, with `jsx.ssr_template_defs`, `const __ssr_t0 = __ssrTplDef(Object.freeze([...]));` with
// `__ssrTplDef` imported as `ssrTplDef`, so the runtime prepares each template once per module evaluation,
//
// and lowers the subtree to ONE single call:
//
//   __ssrTpl(__ssr_t0, expr0, expr1, ...)
//
// where `__ssrTpl` is hygienically imported from `<import_source>/jsx-runtime` as `ssrTpl`. Classic scripts
// never lower: a script's top level is the realm's global scope, so a hoisted `const` would collide across scripts.
// Any blocked tag (`script`, `style`, `iframe`, `object`, `embed`, `applet`, `base`), URI attr, `on*` event
// handler, `style`/`srcdoc`/`key`/`ref`, React-only prop (`children`, `defaultValue`, `value` on `<textarea>` /
// `<select>`, any camelCase name), duplicate attribute, spread prop, dynamic attribute, fragment, or custom
// component `<Comp />` falls back cleanly to standard `_jsx`/`_jsxs`, so lowering never changes the output.

import prism.ts

// ASCII byte constants used for tag/attribute validation and HTML escaping.
const SsrByteSpace: u8 = 0x20
const SsrByteQuote: u8 = 0x22
const SsrByteAmp: u8 = 0x26
const SsrByteApos: u8 = 0x27
const SsrByteDash: u8 = 0x2D
const SsrByteSlash: u8 = 0x2F
const SsrByteDigit0: u8 = 0x30
const SsrByteDigit9: u8 = 0x39
const SsrByteLt: u8 = 0x3C
const SsrByteEq: u8 = 0x3D
const SsrByteGt: u8 = 0x3E
const SsrByteUpperA: u8 = 0x41
const SsrByteUpperZ: u8 = 0x5A
const SsrByteLowerA: u8 = 0x61
const SsrByteLowerN: u8 = 0x6E
const SsrByteLowerO: u8 = 0x6F
const SsrByteLowerZ: u8 = 0x7A
const SsrByteLBrace: u8 = 0x7B
const SsrByteRBrace: u8 = 0x7D
const SsrByteCaseBit: u8 = 0x20

// `jsx_auto_used_*` bits saved in a `JsxDeferredMark`.
const JsxUsedJsxBit: u8 = 0x01
const JsxUsedJsxsBit: u8 = 0x02
const JsxUsedFragBit: u8 = 0x04
const JsxUsedSsrTplBit: u8 = 0x08

// The deferred JSX reference lists' lengths and helper-use bits at one point of the parse: a body that
// turns out to be a signature without a body (`TsDropBody`) rewinds to the mark taken when it began (`B-2`).
struct JsxDeferredMark {
    auto_refs: int
    ssr_templates: int
    ssr_tpl_refs: int
    used: u8
}

JsxDeferredMark.Empty(): JsxDeferredMark {
    return JsxDeferredMark(auto_refs: 0, ssr_templates: 0, ssr_tpl_refs: 0, used: 0)
}

// The current deferred JSX mark.
Parser.MarkJsxDeferred(&self): JsxDeferredMark {
    var used: u8 = 0
    if self.jsx_auto_used_jsx {
        used = used | JsxUsedJsxBit
    }
    if self.jsx_auto_used_jsxs {
        used = used | JsxUsedJsxsBit
    }
    if self.jsx_auto_used_fragment {
        used = used | JsxUsedFragBit
    }
    if self.jsx_auto_used_ssr_tpl {
        used = used | JsxUsedSsrTplBit
    }
    return JsxDeferredMark(
        auto_refs: self.jsx_auto_refs.Len(),
        ssr_templates: self.jsx_ssr_templates.Len(),
        ssr_tpl_refs: self.jsx_ssr_tpl_refs.Len(),
        used: used,
    )
}

// Forgets every deferred JSX helper reference, hoisted template and helper use recorded after `m` (`B-2`).
// The lists only grow while a body is open, so truncating to `m`'s lengths drops exactly the dropped bodies' entries.
Parser.RewindJsxDeferred(mut self, m: JsxDeferredMark) {
    if self.jsx_auto_refs.Len() > m.auto_refs {
        self.jsx_auto_refs.Truncate(m.auto_refs)
    }
    if self.jsx_ssr_templates.Len() > m.ssr_templates {
        self.jsx_ssr_templates.Truncate(m.ssr_templates)
    }
    if self.jsx_ssr_tpl_refs.Len() > m.ssr_tpl_refs {
        self.jsx_ssr_tpl_refs.Truncate(m.ssr_tpl_refs)
    }
    self.jsx_auto_used_jsx = (m.used & JsxUsedJsxBit) != 0
    self.jsx_auto_used_jsxs = (m.used & JsxUsedJsxsBit) != 0
    self.jsx_auto_used_fragment = (m.used & JsxUsedFragBit) != 0
    self.jsx_auto_used_ssr_tpl = (m.used & JsxUsedSsrTplBit) != 0
}

// Hoisted static-template chunk array recorded during TSX parsing.
struct JsxSsrTemplate {
    chunks: [][]u8
    pos: u32
}

// Deferred reference to hoisted template `tpl_idx` patched after all user atoms are parsed.
struct JsxSsrTplRef {
    body_idx: int
    node_idx: u32
    tpl_idx: int
}

// Accumulator flattening a static-intrinsic JSX subtree into alternating static HTML chunks and
// dynamic child expression AST nodes (`chunks.Len() == exprs.Len() + 1` once finalized).
view struct SsrTplAccum {
    a: &Arena
    chunks: List[[]u8]
    cur: List[u8]
    exprs: List[u32]
}

SsrTplAccum.New(a: &Arena): SsrTplAccum from a {
    return SsrTplAccum(
        a: a,
        chunks: List[[]u8].New(a),
        cur: List[u8].New(a),
        exprs: List[u32].New(a),
    )
}

// Seals the current static HTML chunk and appends dynamic child expression `expr_node`.
SsrTplAccum.PushExpr(mut self, expr_node: u32): OutOfMemory!void {
    chunk := try CopyBytesToArena(self.a, self.cur.Items())
    try self.chunks.Push(chunk)
    self.cur.Clear()
    try self.exprs.Push(expr_node)
}

// Seals the trailing static HTML chunk and returns immutable `(chunks, exprs)` slices.
SsrTplAccum.Finalize(mut self): OutOfMemory!(chunks: [][]u8, exprs: []u32) from self.a {
    tail := try CopyBytesToArena(self.a, self.cur.Items())
    try self.chunks.Push(tail)
    self.cur.Clear()
    var ch_out := List[[]u8].New(self.a)
    for ch in self.chunks.Items() {
        try ch_out.Push(ch)
    }
    var ex_out := List[u32].New(self.a)
    for ex in self.exprs.Items() {
        try ex_out.Push(ex)
    }
    return (chunks: ch_out.Done()[..], exprs: ex_out.Done()[..])
}

AsciiToLowerByte(b: u8): u8 {
    if b >= SsrByteUpperA && b <= SsrByteUpperZ {
        return b | SsrByteCaseBit
    }
    return b
}

// Case-insensitive ASCII equality against a lowercase literal `lower_lit`.
AsciiEqLower(s: str, lower_lit: str): bool {
    sb := s.AsBytes()
    lb := lower_lit.AsBytes()
    if sb.Len() != lb.Len() {
        return false
    }
    for i in 0..sb.Len() {
        if AsciiToLowerByte(sb[i]) != lb[i] {
            return false
        }
    }
    return true
}

// True iff `tag` is a lowercase valid HTML5 intrinsic tag matching `[a-z][a-z0-9-]*` and NOT blocked.
IsSsrEligibleTagName(tag: str): bool {
    bs := tag.AsBytes()
    if bs.Len() == 0 {
        return false
    }
    if bs[0] < SsrByteLowerA || bs[0] > SsrByteLowerZ {
        return false
    }
    for i in 1..bs.Len() {
        c := bs[i]
        ok := (c >= SsrByteLowerA && c <= SsrByteLowerZ) || (c >= SsrByteDigit0 && c <= SsrByteDigit9) || c == SsrByteDash
        if !ok {
            return false
        }
    }
    if tag == "script" || tag == "style" || tag == "iframe" || tag == "object" || tag == "embed" || tag == "applet" || tag == "base" {
        return false
    }
    return true
}

// True iff `tag` is an HTML5 void element (no closing `</tag>`).
IsHtmlVoidTag(tag: str): bool {
    return tag == "area" || tag == "base" || tag == "br" || tag == "col" || tag == "embed" ||
        tag == "hr" || tag == "img" || tag == "input" || tag == "link" || tag == "meta" ||
        tag == "param" || tag == "source" || tag == "track" || tag == "wbr"
}

// True iff `name` is a safe static HTML5 attribute name (strict XSS-safe allowlist): lowercase `[a-z][a-z0-9-]*`
// only, since a camelCase name is a React DOM prop `_jsx` renames or drops (`tabIndex`, `acceptCharset`, `NB-2`).
IsSafeSsrAttrName(name: str): bool {
    bs := name.AsBytes()
    if bs.Len() == 0 {
        return false
    }
    b0 := bs[0]
    if b0 < SsrByteLowerA || b0 > SsrByteLowerZ {
        return false
    }
    for i in 1..bs.Len() {
        c := bs[i]
        ok := (c >= SsrByteLowerA && c <= SsrByteLowerZ) || (c >= SsrByteDigit0 && c <= SsrByteDigit9) || c == SsrByteDash
        if !ok {
            return false
        }
    }
    // Block all `on*` event handler attributes (case-insensitive).
    if bs.Len() >= 2 && AsciiToLowerByte(bs[0]) == SsrByteLowerO && AsciiToLowerByte(bs[1]) == SsrByteLowerN {
        return false
    }
    // Block URI attributes (every name of the runtime escaper's `UriAttrNames`, Velox `vx_bindings/html/escape.mk`;
    // `xlink:href` already fails the name check above), `style`, `srcdoc`, and JSX-special/non-HTML props.
    if AsciiEqLower(name, "href") || AsciiEqLower(name, "src") || AsciiEqLower(name, "action") ||
        AsciiEqLower(name, "formaction") || AsciiEqLower(name, "srcset") || AsciiEqLower(name, "ping") ||
        AsciiEqLower(name, "poster") || AsciiEqLower(name, "background") || AsciiEqLower(name, "data") ||
        AsciiEqLower(name, "cite") || AsciiEqLower(name, "codebase") || AsciiEqLower(name, "style") ||
        AsciiEqLower(name, "srcdoc") || AsciiEqLower(name, "key") || AsciiEqLower(name, "ref") ||
        AsciiEqLower(name, "dangerouslysetinnerhtml") || AsciiEqLower(name, "classname") || AsciiEqLower(name, "htmlfor") {
        return false
    }
    // Block React-only props that `_jsx` consumes instead of rendering as attributes (`NB-2`).
    if name == "children" || name == "defaultvalue" || name == "defaultchecked" {
        return false
    }
    return true
}

// True iff attribute `at` is an eligible static string-literal HTML attribute.
IsSsrEligibleAttr(at: &JsxAttr): bool {
    if at.is_spread || at.is_key || !at.is_static_str {
        return false
    }
    return IsSafeSsrAttrName(at.name)
}

AppendSsrBytes(buf: mut List[u8], bytes: []u8): OutOfMemory!void {
    for b in bytes {
        try buf.Push(b)
    }
}

// HTML-escapes static JSX text or a static attribute value at compile time with the full five-entity set
// (`&`, `<`, `>`, `"`, `'` -> `&amp;`, `&lt;`, `&gt;`, `&quot;`, `&#39;`), byte-identical to the runtime escaper the
// unlowered `_jsx` path renders the same static text and attributes through, so lowering never changes the output
// (Velox parity).
AppendHtmlEscapedFull(buf: mut List[u8], bytes: []u8): OutOfMemory!void {
    for b in bytes {
        if b == SsrByteAmp {
            try AppendSsrBytes(buf, "&amp;".AsBytes())
        } else if b == SsrByteLt {
            try AppendSsrBytes(buf, "&lt;".AsBytes())
        } else if b == SsrByteGt {
            try AppendSsrBytes(buf, "&gt;".AsBytes())
        } else if b == SsrByteQuote {
            try AppendSsrBytes(buf, "&quot;".AsBytes())
        } else if b == SsrByteApos {
            try AppendSsrBytes(buf, "&#39;".AsBytes())
        } else {
            try buf.Push(b)
        }
    }
}

// HTML-escapes static JSX text into `buf` at compile time (full five-entity set).
AppendHtmlEscapedText(buf: mut List[u8], bytes: []u8): OutOfMemory!void {
    try AppendHtmlEscapedFull(buf, bytes)
}

// HTML-escapes a static attribute value into `buf` at compile time (full five-entity set).
AppendHtmlEscapedAttr(buf: mut List[u8], bytes: []u8): OutOfMemory!void {
    try AppendHtmlEscapedFull(buf, bytes)
}

// Appends `<tag attr1="escaped1" ...>` into `buf`.
AppendSsrOpenTag(buf: mut List[u8], tag_name: str, attrs: &List[JsxAttr]): OutOfMemory!void {
    try buf.Push(SsrByteLt)
    try AppendSsrBytes(buf, tag_name.AsBytes())
    for at in attrs.Items() {
        try buf.Push(SsrByteSpace)
        try AppendSsrBytes(buf, at.name.AsBytes())
        try buf.Push(SsrByteEq)
        try buf.Push(SsrByteQuote)
        try AppendHtmlEscapedAttr(buf, at.static_str)
        try buf.Push(SsrByteQuote)
    }
    try buf.Push(SsrByteGt)
}

// Appends `</tag>` into `buf`.
AppendSsrCloseTag(buf: mut List[u8], tag_name: str): OutOfMemory!void {
    try buf.Push(SsrByteLt)
    try buf.Push(SsrByteSlash)
    try AppendSsrBytes(buf, tag_name.AsBytes())
    try buf.Push(SsrByteGt)
}

// True when Prism static-template SSR lowering is enabled on this parser: ES modules only (`B-1`), since a
// classic script's hoisted `const __ssr_tN` would land in the realm-global lexical scope shared by every script.
Parser.SsrTemplateLoweringActive(&self): bool {
    return self.opts.jsx.mode == ts.JsxMode.Automatic && self.opts.jsx.ssr_template_lowering &&
        self.src.goal == ParseGoal.ModuleGoal
}

// True iff `<tag attrs...>` is 100% eligible for compile-time static-template SSR lowering.
Parser.CanLowerJsxSsrElement(
    &self,
    raw_name: str,
    is_plain_intrinsic: bool,
    attrs: &List[JsxAttr],
    self_closing: bool,
): bool {
    if !self.SsrTemplateLoweringActive() || !is_plain_intrinsic {
        return false
    }
    if !IsSsrEligibleTagName(raw_name) {
        return false
    }
    // Void elements must be self-closing so they cannot carry children.
    if IsHtmlVoidTag(raw_name) && !self_closing {
        return false
    }
    items := attrs.Items()
    for i in 0..items.Len() {
        at := items[i]
        if !IsSsrEligibleAttr(&at) {
            return false
        }
        // React renders `value` on `<textarea>` as its content and on `<select>` as the selected option (`NB-2`).
        if at.name == "value" && (raw_name == "textarea" || raw_name == "select") {
            return false
        }
        // A repeated attribute is a single (last-wins) prop under `_jsx` (`NB-2`).
        for j in 0..i {
            if items[j].name == at.name {
                return false
            }
        }
    }
    return true
}

// Parses JSX children of an SSR-eligible element directly into `acc`, flattening nested eligible
// intrinsic elements and turning dynamic `{expr}` / ineligible JSX children into `acc.exprs`.
Parser.ParseJsxChildrenIntoSsr(
    mut self,
    open_pos: u32,
    expected_tag: str,
    acc: mut SsrTplAccum,
): ParseResultError!void {
    for {
        chunk := try self.lex.ScanJsxChildText()
        if chunk.end > chunk.start {
            norm := try NormalizeJsxText(self.a, self.src.bytes[int(chunk.start)..int(chunk.end)])
            if norm.Len() > 0 {
                try AppendHtmlEscapedText(mut acc.cur, norm)
            }
        }
        stop := chunk.stop
        if stop == 0 {
            fail ParseError(kind: ParseErrorKind.UnexpectedEof, pos: open_pos, phase: ErrorPhase.Syntax)
        }
        if stop == SsrByteRBrace || stop == SsrByteGt {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.lex.Offset(), phase: ErrorPhase.Syntax)
        }
        if stop == SsrByteLBrace {
            self.lex.pos += 1
            self.cur = try self.lex.NextToken(LexGoal.RegExp)
            if self.cur.kind != TokenKind.RBrace {
                var child: u32 = 0
                if self.cur.kind == TokenKind.DotDotDot {
                    spos := (try self.Advance(LexGoal.RegExp)).start
                    arg := try self.ParseAssignmentExpr(true)
                    sp := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.SpreadExpr, flags: 0, pos: spos, a: arg, b: 0))
                    ex_start := try self.CurBodyMut().PushExtra(sp)
                    child = try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ArrayExpr, flags: 0, pos: spos, a: ex_start, b: 1))
                } else {
                    child = try self.ParseAssignmentExpr(true)
                }
                if self.cur.kind != TokenKind.RBrace {
                    fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
                }
                try acc.PushExpr(child)
            }
            continue
        }
        lt_pos := self.lex.Offset()
        self.lex.pos += 1
        try self.lex.SkipJsxTrivia()
        if self.lex.PeekByte() == SsrByteSlash {
            self.lex.pos += 1
            try self.lex.SkipJsxTrivia()
            close_name := try self.ParseJsxCloseTagName()
            try self.lex.SkipJsxTrivia()
            if self.lex.PeekByte() != SsrByteGt {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.lex.Offset(), phase: ErrorPhase.Syntax)
            }
            self.lex.pos += 1
            if close_name != expected_tag {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: lt_pos, phase: ErrorPhase.Syntax)
            }
            return
        }
        try self.ParseJsxChildAfterLtIntoSsr(lt_pos, acc)
    }
}

// Registers the finalized static template chunks for top-level hoisting and emits
// `__ssrTpl(__ssr_t<k>, expr0, expr1, ...)`.
Parser.EmitJsxSsrTplCall(mut self, pos: u32, acc: mut SsrTplAccum): OutOfMemory!u32 {
    fin := try acc.Finalize()
    tpl_idx := self.jsx_ssr_templates.Len()
    try self.jsx_ssr_templates.Push(JsxSsrTemplate(chunks: fin.chunks, pos: pos))

    self.jsx_auto_used_ssr_tpl = true
    callee := try self.EmitJsxAutoIdent(JsxAutoKindSsrTpl, "__ssrTpl", pos)
    tpl_ident := try self.TsIdentNode(NoAtom, pos)
    try self.jsx_ssr_tpl_refs.Push(JsxSsrTplRef(
        body_idx: self.cur_body_idx,
        node_idx: tpl_ident,
        tpl_idx: tpl_idx,
    ))

    var args := List[u32].New(self.a)
    try args.Push(tpl_ident)
    for ex in fin.exprs {
        try args.Push(ex)
    }
    return try self.TsCallNode(callee, args.Items(), pos)
}

// The dotted path of an `Object.freeze` this module cannot shadow (`NB-1`): a name the module never mentions
// is not one of its bindings, so it resolves to the realm global. `none` when the module names both `Object`
// and `globalThis` (either may be a module binding, so neither provably reaches the intrinsic).
Parser.SsrFreezePath(&self): ?str {
    if self.out.atoms.Lookup("Object") == NoAtom {
        return some("Object.freeze")
    }
    if self.out.atoms.Lookup("globalThis") == NoAtom {
        return some("globalThis.Object.freeze")
    }
    return none
}

// Hoists `const __ssr_t0 = Object.freeze([...]); ...` into the root body at `mark` (after leading
// directives and imports) and patches every deferred template reference atom hygienically. The arrays are
// frozen so the trusted HTML chunks they hold cannot be rewritten at run time (`NB-1`). A `def_atom` other than
// `NoAtom` (the hygienic `ssrTplDef` import, I6) wraps each initializer: `__ssrTplDef(Object.freeze([...]))`.
Parser.InjectJsxSsrTemplates(mut self, mark: int, def_atom: u32): OutOfMemory!void {
    n_tpls := self.jsx_ssr_templates.Len()
    if n_tpls == 0 {
        return
    }
    // Decided before any helper atom below is interned, so only user code's names count.
    freeze_path := self.SsrFreezePath()
    tpl_atoms := try self.a.Slice[u32](n_tpls)
    decl_nodes := try self.a.Slice[u32](n_tpls)
    for ti in 0..n_tpls {
        tpl := self.jsx_ssr_templates.Items()[ti]
        base_name := try self.a.Fmt("__ssr_t{k}", (k: ti))
        atom := try self.PickHygienicJsxAtom(base_name)
        tpl_atoms[ti] = atom

        var elem_nodes := List[u32].New(self.a)
        for ch in tpl.chunks {
            try elem_nodes.Push(try self.TsStrNodeFromBytes(ch, tpl.pos))
        }
        ex_start := try self.CurBodyMut().PushExtraSlice(elem_nodes.Items())
        arr_node := try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.ArrayExpr,
            flags: 0,
            pos: tpl.pos,
            a: ex_start,
            b: Trunc[u32](elem_nodes.Len()),
        ))
        var init_node := arr_node
        if path := freeze_path {
            // OCT: a module naming both `Object` and `globalThis` keeps unfrozen arrays rather than risk a shadowed
            // or TDZ binding at its top level; the hygienic `__ssr_tN` names stay unreachable from its own code.
            init_node = try self.TsCallNode(try self.BuildJsxFactoryNode(path, tpl.pos), &[arr_node], tpl.pos)
        }
        if def_atom != NoAtom {
            init_node = try self.TsCallNode(try self.TsIdentNode(def_atom, tpl.pos), &[init_node], tpl.pos)
        }
        decl_nodes[ti] = try self.TsSingleDeclNode(true, atom, init_node, tpl.pos)
    }

    // Patch every deferred template IdentRef node across all parsed bodies. `TsDropBody` rewinds the list past
    // every dropped body (`B-2`), so each reference names a live body and node; a stale one is skipped (G1).
    var bmut := self.bodies.ItemsMut()
    for r in self.jsx_ssr_tpl_refs.Items() {
        if r.body_idx < 0 || r.body_idx >= bmut.Len() || r.tpl_idx < 0 || r.tpl_idx >= n_tpls {
            continue
        }
        nodes := bmut[r.body_idx].nodes.ItemsMut()
        if int(r.node_idx) < nodes.Len() {
            nodes[int(r.node_idx)].a = tpl_atoms[r.tpl_idx]
        }
    }

    // Insert hoisted `const __ssr_t*` declarations right after consecutive leading directives & imports.
    total := self.scratch.Len()
    var insert_at := mark
    for insert_at < total {
        st_idx := self.scratch.Items()[insert_at]
        st_node := self.CurBody().nodes.Items()[int(st_idx)]
        if (st_node.flags & NodeFlagDirective) != 0 || st_node.kind == NodeKind.ImportDecl {
            insert_at += 1
        } else {
            break
        }
    }
    for _ in 0..n_tpls {
        try self.scratch.Push(0)
    }
    items := self.scratch.ItemsMut()
    var i := total - 1
    for i >= insert_at {
        items[i + n_tpls] = items[i]
        i -= 1
    }
    for ti in 0..n_tpls {
        items[insert_at + ti] = decl_nodes[ti]
    }
}
