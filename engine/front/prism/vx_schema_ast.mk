// Prism AST rewriting & deferred end-of-unit lowering for Velox `schema<T>()` and `route.*<Req, Res>(...)`.
// Only invoked when `self.ts && self.opts.velox_schema_lowering == true`; zero overhead on standard JS/TS.

// Records a top-level module `type` or `interface` declaration span into `self.vx_type_decls` for forward-ref lowering.
// Function-local and `namespace`-local declarations (`self.cur_body_idx != 0`) are never recorded.
Parser.RecordVxTypeDecl(mut self, name_tok: Token, is_interface: bool, decl_start: u32, decl_end: u32): ParseResultError!void {
    if self.cur_body_idx != 0 {
        return
    }
    cooked := try CookIdentifier(self.a, self.src.bytes, name_tok)
    name := try self.a.Dup(cooked)
    try self.vx_type_decls.Push(VxTypeDeclSpan(
        name: name,
        is_interface: is_interface,
        is_exported: false,
        decl_start: decl_start,
        decl_end: decl_end,
    ))
}

// Cooks an identifier, keyword, or string export/import name token into an arena-owned `str`.
Parser.VxCookNameTok(mut self, tok: Token): ParseResultError!str from self.a {
    if tok.kind == TokenKind.String {
        bs := try CookString(self.a, self.src.bytes, tok)
        s := str.From(bs) else {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: tok.start, phase: ErrorPhase.Syntax)
        }
        return try self.a.Dup(s)
    }
    if tok.kind == TokenKind.Ident {
        cooked := try CookIdentifier(self.a, self.src.bytes, tok)
        return try self.a.Dup(cooked)
    }
    if tok.kind.IsKeyword() {
        s := int(tok.start)
        e := s + int(tok.len)
        if s < 0 || e > self.src.bytes.Len() {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: tok.start, phase: ErrorPhase.Syntax)
        }
        raw := str.From(self.src.bytes[s..e]) else {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: tok.start, phase: ErrorPhase.Syntax)
        }
        return try self.a.Dup(raw)
    }
    fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: tok.start, phase: ErrorPhase.Syntax)
}

// Reads a previously parsed module specifier literal string into `self.a`.
Parser.VxLitStrDup(&self, lit_idx: u32): OutOfMemory!?str from self.a {
    if int(lit_idx) >= self.out.lits.strings.Len() {
        return none
    }
    bs := self.out.lits.strings.Items()[int(lit_idx)].cooked
    s := str.From(bs) else { return none }
    return some(try self.a.Dup(s))
}

// Parses `import type ...` clause while recording `VxTypeImport` bindings.
Parser.TsParseVxTypeOnlyImportClause(mut self): ParseResultError!void {
    imp_start := self.vx_type_imports.Len()
    if self.cur.kind == TokenKind.Ident {
        def_tok := try self.Advance(LexGoal.Div)
        if self.cur.kind == TokenKind.Eq {
            _ = try self.Advance(LexGoal.Div)
            if self.IsContextual(self.cur, "require") && self.PeekToken().kind == TokenKind.LParen {
                _ = try self.Advance(LexGoal.Div)
                try self.TsSkipBalanced()
            } else {
                _ = try self.Advance(LexGoal.Div)
                for self.cur.kind == TokenKind.Dot {
                    _ = try self.Advance(LexGoal.Div)
                    try self.TsSkipIdentifierName()
                }
            }
            try self.ConsumeSemicolon(LexGoal.RegExp)
            return
        }
        def_name := try self.VxCookNameTok(def_tok)
        try self.vx_type_imports.Push(VxTypeImport(
            local_name: def_name,
            imported_name: "default",
            specifier: "",
            is_namespace: false,
            pos: def_tok.start,
        ))
        if self.cur.kind == TokenKind.Comma {
            _ = try self.Advance(LexGoal.Div)
        }
    }
    if self.cur.kind == TokenKind.LBrace {
        _ = try self.Advance(LexGoal.Div) // '{'
        for self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
            itok := try self.Advance(LexGoal.Div)
            imp_name := try self.VxCookNameTok(itok)
            var loc_name := imp_name
            if self.IsContextual(self.cur, "as") {
                _ = try self.Advance(LexGoal.Div)
                ltok := try self.Advance(LexGoal.Div)
                loc_name = try self.VxCookNameTok(ltok)
            }
            try self.vx_type_imports.Push(VxTypeImport(
                local_name: loc_name,
                imported_name: imp_name,
                specifier: "",
                is_namespace: false,
                pos: itok.start,
            ))
            if self.cur.kind != TokenKind.Comma {
                break
            }
            _ = try self.Advance(LexGoal.Div)
        }
        _ = try self.Expect(TokenKind.RBrace, LexGoal.Div)
    } else if self.cur.kind == TokenKind.Star {
        _ = try self.Advance(LexGoal.Div) // '*'
        if self.IsContextual(self.cur, "as") {
            _ = try self.Advance(LexGoal.Div)
            ntok := try self.Advance(LexGoal.Div)
            ns_name := try self.VxCookNameTok(ntok)
            try self.vx_type_imports.Push(VxTypeImport(
                local_name: ns_name,
                imported_name: "",
                specifier: "",
                is_namespace: true,
                pos: ntok.start,
            ))
        }
    }
    if self.IsContextual(self.cur, "from") {
        _ = try self.Advance(LexGoal.Div)
        stok := try self.Expect(TokenKind.String, LexGoal.Div)
        spec_str := try self.VxCookNameTok(stok)
        for i in imp_start..self.vx_type_imports.Len() {
            self.vx_type_imports.ItemsMut()[i].specifier = spec_str
        }
        if self.cur.kind == TokenKind.KwWith {
            _ = try self.Advance(LexGoal.Div)
            try self.TsSkipBalanced()
        }
    } else {
        self.vx_type_imports.Truncate(imp_start)
    }
    try self.ConsumeSemicolon(LexGoal.RegExp)
}

// Parses `export type { ... } [from "..."]` or `export type * [as Ns] from "..."` while recording `VxTypeReExport`.
Parser.TsParseVxTypeOnlyExportClause(mut self): ParseResultError!void {
    rx_start := self.vx_type_reexports.Len()
    if self.cur.kind == TokenKind.LBrace {
        _ = try self.Advance(LexGoal.Div) // '{'
        for self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
            ttok := try self.Advance(LexGoal.Div)
            tgt_name := try self.VxCookNameTok(ttok)
            var exp_name := tgt_name
            if self.IsContextual(self.cur, "as") {
                _ = try self.Advance(LexGoal.Div)
                etok := try self.Advance(LexGoal.Div)
                exp_name = try self.VxCookNameTok(etok)
            }
            try self.vx_type_reexports.Push(VxTypeReExport(
                exported_name: exp_name,
                target_name: tgt_name,
                specifier: none,
                is_star: false,
                pos: ttok.start,
            ))
            if self.cur.kind != TokenKind.Comma {
                break
            }
            _ = try self.Advance(LexGoal.Div)
        }
        _ = try self.Expect(TokenKind.RBrace, LexGoal.Div)
    } else if self.cur.kind == TokenKind.Star {
        spos := self.cur.start
        _ = try self.Advance(LexGoal.Div) // '*'
        var exp_name := ""
        if self.IsContextual(self.cur, "as") {
            _ = try self.Advance(LexGoal.Div)
            etok := try self.Advance(LexGoal.Div)
            exp_name = try self.VxCookNameTok(etok)
        }
        try self.vx_type_reexports.Push(VxTypeReExport(
            exported_name: exp_name,
            target_name: "",
            specifier: none,
            is_star: true,
            pos: spos,
        ))
    }
    if self.IsContextual(self.cur, "from") {
        _ = try self.Advance(LexGoal.Div)
        stok := try self.Expect(TokenKind.String, LexGoal.Div)
        spec_str := try self.VxCookNameTok(stok)
        for i in rx_start..self.vx_type_reexports.Len() {
            self.vx_type_reexports.ItemsMut()[i].specifier = some(spec_str)
        }
        if self.cur.kind == TokenKind.KwWith {
            _ = try self.Advance(LexGoal.Div)
            try self.TsSkipBalanced()
        }
    }
    try self.ConsumeSemicolon(LexGoal.RegExp)
}

// Parses inline `{ type X [as Y] }` in an import or export list when `velox_schema_lowering == true`.
Parser.TsParseVxTypeSpecifier(mut self): ParseResultError!?(first: str, second: str, pos: u32) from self.a {
    if !self.IsContextual(self.cur, "type") {
        return none
    }
    next := self.PeekToken()
    named := next.kind == TokenKind.String || ((next.kind == TokenKind.Ident || next.kind.IsKeyword()) && !self.IsContextual(next, "as"))
    if !named {
        return none
    }
    _ = try self.Advance(LexGoal.Div) // 'type'
    ftok := try self.Advance(LexGoal.Div)
    first := try self.VxCookNameTok(ftok)
    var second := first
    if self.IsContextual(self.cur, "as") {
        _ = try self.Advance(LexGoal.Div)
        stok := try self.Advance(LexGoal.Div)
        second = try self.VxCookNameTok(stok)
    }
    return some((first: first, second: second, pos: ftok.start))
}

// Classifies callee AST node `base` as `schema`, `route.{get,head,delete,options}`, `route.{post,put,patch}`, or `None`.
Parser.ClassifyVxCallTarget(&self, base: u32): VxCallTargetKind {
    unwrapped := self.UnwrapParens(base)
    node := self.CurBody().nodes.Items()[int(unwrapped)]
    if node.kind == NodeKind.IdentRef {
        if self.out.atoms.Name(node.a) == "schema" {
            return VxCallTargetKind.Schema
        }
        return VxCallTargetKind.None
    }
    if node.kind == NodeKind.MemberExpr {
        obj := self.CurBody().nodes.Items()[int(self.UnwrapParens(node.a))]
        if obj.kind == NodeKind.IdentRef && self.out.atoms.Name(obj.a) == "route" {
            method := self.out.atoms.Name(node.b)
            if method == "get" || method == "head" || method == "delete" || method == "options" {
                return VxCallTargetKind.RouteResOnly
            }
            if method == "post" || method == "put" || method == "patch" {
                return VxCallTargetKind.RouteReqOnly
            }
        }
    }
    return VxCallTargetKind.None
}

// Speculatively parses `< Type, ... >` after `schema` or `route.<method>` while recording argument byte spans.
Parser.TsTryCaptureVxTypeArgs(mut self, kind: VxCallTargetKind): (matched: bool, captured: VxCapturedTypeArgs) {
    m := self.Mark()
    lt_pos := self.cur.start
    var cap := EmptyVxCapturedTypeArgs
    cap.kind = kind
    cap.pos = lt_pos
    ok := self.TsCaptureExprTypeArgs(mut cap) else {
        self.Rewind(m)
        return (matched: false, captured: EmptyVxCapturedTypeArgs)
    }
    if !ok || !self.TsCanFollowTypeArgs() {
        self.Rewind(m)
        return (matched: false, captured: EmptyVxCapturedTypeArgs)
    }
    return (matched: true, captured: cap)
}

Parser.TsCaptureExprTypeArgs(mut self, cap: mut VxCapturedTypeArgs): ParseResultError!bool {
    _ = try self.Expect(TokenKind.Lt, LexGoal.Div)
    var idx: u32 = 0
    for {
        t_start := self.cur.start
        try self.TsSkipType()
        t_end := self.prev_tok.start +% self.prev_tok.len
        if idx == 0 {
            cap.t0_start = t_start
            cap.t0_end = t_end
        } else if idx == 1 {
            cap.t1_start = t_start
            cap.t1_end = t_end
        }
        idx = idx +% 1
        if self.cur.kind != TokenKind.Comma {
            break
        }
        _ = try self.Advance(LexGoal.Div)
    }
    // B-3: match `TsSkipExprTypeArgs` strictly — do NOT split `>=`/`>>=`/`>>>=` in expression position!
    // Nested generic type arguments (`Array<Array<string>>`) already split `>>`/`>>>` down to `TokenKind.Gt`.
    if self.cur.kind != TokenKind.Gt {
        return false
    }
    _ = try self.Advance(LexGoal.Div)
    cap.count = idx
    return true
}

// Allocates a placeholder `LiteralStr` AST node returning both its node index and `LiteralTable` string index.
Parser.VxAddPlaceholderStrNode(mut self, pos: u32): OutOfMemory!(node: u32, lit_idx: u32) {
    lidx := try self.out.lits.AddString(StringLit(cooked: self.src.bytes[0..0], has_legacy_octal: false, has_escape: false))
    n := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralStr, flags: 0, pos: pos, a: lidx, b: 0))
    return (node: n, lit_idx: lidx)
}

Parser.VxAddPropNode(mut self, key: str, val_node: u32, pos: u32): OutOfMemory!u32 {
    key_node := try self.TsStrNodeFromStr(key, pos)
    _ = try self.out.atoms.Intern(key)
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.Property, flags: 0, pos: pos, a: key_node, b: val_node))
}

// Builds `{ (...spread_node,)? prop_nodes... }` as an `ObjectExpr` AST node.
Parser.VxBuildObjNode(mut self, spread_node: u32, prop_nodes: []u32, pos: u32): OutOfMemory!u32 {
    mark := self.scratch.Len()
    if spread_node != 0 {
        if self.CurBody().nodes.Items()[int(spread_node)].kind == NodeKind.SpreadExpr {
            try self.ScratchPush(spread_node)
        } else {
            sp := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.SpreadExpr, flags: 0, pos: pos, a: spread_node, b: 0))
            try self.ScratchPush(sp)
        }
    }
    for pn in prop_nodes {
        try self.ScratchPush(pn)
    }
    count := Trunc[u32](self.scratch.Len() - mark)
    ex_start := try self.ScratchToExtra(mark)
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ObjectExpr, flags: 0, pos: pos, a: ex_start, b: count))
}

// Rewrites `schema<T>(...)` or `route.<method><Req, Res>(...)` calls with deferred `"VXSP"` v1 descriptor objects.
Parser.ApplyVxSchemaCallRewrite(
    mut self,
    base: u32,
    opt_active: bool,
    cap: VxCapturedTypeArgs,
): ParseResultError!(node: u32, is_arrow: bool) {
    _ = opt_active
    base_pos := self.CurBody().nodes.Items()[int(base)].pos
    mark := try self.ParseArgumentItems(false)
    var rargs := List[u32].New(self.a)
    for i in mark..self.scratch.Len() {
        try rargs.Push(self.scratch.Items()[i])
    }
    self.scratch.Truncate(mark)

    if cap.kind == VxCallTargetKind.Schema {
        if cap.count != 1 {
            fail ParseError(kind: ParseErrorKind.VeloxSchemaInvalidArgs, pos: cap.pos, phase: ErrorPhase.Syntax)
        }
        b64_ph := try self.VxAddPlaceholderStrNode(cap.pos)
        name_ph := try self.VxAddPlaceholderStrNode(cap.pos)
        try self.vx_pending_schemas.Push(VxPendingSchema(
            lit_idx: b64_ph.lit_idx,
            name_lit_idx: name_ph.lit_idx,
            has_name_lit: true,
            type_start: cap.t0_start,
            type_end: cap.t0_end,
            pos: cap.pos,
        ))
        p_b64 := try self.VxAddPropNode("__vxsp_b64", b64_ph.node, cap.pos)
        p_name := try self.VxAddPropNode("name", name_ph.node, cap.pos)
        props: [2]u32 = [p_b64, p_name]
        spread_src := if rargs.Len() >= 1 { rargs.Items()[0] } else { u32(0) }
        desc_obj := try self.VxBuildObjNode(spread_src, &props, cap.pos)
        var final_args := List[u32].New(self.a)
        try final_args.Push(desc_obj)
        for i in 1..rargs.Len() {
            try final_args.Push(rargs.Items()[i])
        }
        call_node := try self.TsCallNode(base, final_args.Items(), base_pos)
        return (node: call_node, is_arrow: false)
    }

    // `route.{get,post,put,patch,delete,head,options}<Req, Res>(...)` or 1-arg `<Res>`/`<Req>`.
    if cap.count != 1 && cap.count != 2 {
        fail ParseError(kind: ParseErrorKind.VeloxSchemaInvalidArgs, pos: cap.pos, phase: ErrorPhase.Syntax)
    }
    has_req := cap.count == 2 || cap.kind == VxCallTargetKind.RouteReqOnly
    has_res := cap.count == 2 || cap.kind == VxCallTargetKind.RouteResOnly
    req_start := cap.t0_start
    req_end := cap.t0_end
    res_start := if cap.count == 2 { cap.t1_start } else { cap.t0_start }
    res_end := if cap.count == 2 { cap.t1_end } else { cap.t0_end }

    var props := List[u32].New(self.a)
    if has_req {
        req_b64 := try self.VxAddPlaceholderStrNode(cap.pos)
        req_name := try self.VxAddPlaceholderStrNode(cap.pos)
        try self.vx_pending_schemas.Push(VxPendingSchema(
            lit_idx: req_b64.lit_idx,
            name_lit_idx: req_name.lit_idx,
            has_name_lit: true,
            type_start: req_start,
            type_end: req_end,
            pos: cap.pos,
        ))
        try props.Push(try self.VxAddPropNode("__req_vxsp_b64", req_b64.node, cap.pos))
        try props.Push(try self.VxAddPropNode("__req_name", req_name.node, cap.pos))
    }
    if has_res {
        res_b64 := try self.VxAddPlaceholderStrNode(cap.pos)
        res_name := try self.VxAddPlaceholderStrNode(cap.pos)
        try self.vx_pending_schemas.Push(VxPendingSchema(
            lit_idx: res_b64.lit_idx,
            name_lit_idx: res_name.lit_idx,
            has_name_lit: true,
            type_start: res_start,
            type_end: res_end,
            pos: cap.pos,
        ))
        try props.Push(try self.VxAddPropNode("__res_vxsp_b64", res_b64.node, cap.pos))
        try props.Push(try self.VxAddPropNode("__res_name", res_name.node, cap.pos))
    }

    var final_args := List[u32].New(self.a)
    if rargs.Len() >= 3 {
        // `(path, opts, handler, ...)` -> `(path, { ...opts, __req_vxsp_b64, ... }, handler, ...)`
        wrapped_opts := try self.VxBuildObjNode(rargs.Items()[1], props.Items(), cap.pos)
        try final_args.Push(rargs.Items()[0])
        try final_args.Push(wrapped_opts)
        for i in 2..rargs.Len() {
            try final_args.Push(rargs.Items()[i])
        }
    } else if rargs.Len() == 2 {
        // `(path, handler)` -> `(path, { __req_vxsp_b64, ... }, handler)`
        synth_opts := try self.VxBuildObjNode(0, props.Items(), cap.pos)
        try final_args.Push(rargs.Items()[0])
        try final_args.Push(synth_opts)
        try final_args.Push(rargs.Items()[1])
    } else if rargs.Len() == 1 {
        synth_opts := try self.VxBuildObjNode(0, props.Items(), cap.pos)
        try final_args.Push(rargs.Items()[0])
        try final_args.Push(synth_opts)
    } else {
        synth_opts := try self.VxBuildObjNode(0, props.Items(), cap.pos)
        try final_args.Push(synth_opts)
    }
    call_node := try self.TsCallNode(base, final_args.Items(), base_pos)
    return (node: call_node, is_arrow: false)
}

VxHasSubstr(haystack: str, needle: str): bool {
    hb := haystack.AsBytes()
    nb := needle.AsBytes()
    if nb.Len() == 0 || nb.Len() > hb.Len() {
        return false
    }
    lim := hb.Len() - nb.Len() + 1
    for i in 0..lim {
        var matched := true
        for j in 0..nb.Len() {
            if hb[i + j] != nb[j] {
                matched = false
                break
            }
        }
        if matched {
            return true
        }
    }
    return false
}

VxClassifyLowerErrorKind(reason: str): ParseErrorKind {
    if VxHasSubstr(reason, "unresolved") {
        return ParseErrorKind.VeloxSchemaUnresolvedType
    }
    if VxHasSubstr(reason, "union") || VxHasSubstr(reason, "discriminator") {
        return ParseErrorKind.VeloxSchemaInvalidUnion
    }
    return ParseErrorKind.VeloxSchemaUnsupportedType
}

// Lowers all deferred `schema<T>()` and `route.*<Req, Res>(...)` type spans against all same-file
// declarations and cross-file `import type` bindings via `resolver`, patching compiled `"VXSP"` v1 Base64 into `self.out.lits`.
Parser.LowerPendingVxSchemasWith[R: VxTypeResolver](mut self, resolver: mut R): ParseResultError!void {
    if self.vx_pending_schemas.Len() == 0 {
        return
    }
    decls := self.vx_type_decls.Items()
    imports := self.vx_type_imports.Items()
    reexports := self.vx_type_reexports.Items()
    mod_id := if self.opts.vx_module_id.Len() > 0 { self.opts.vx_module_id } else { self.src.name }
    for ps in self.vx_pending_schemas.Items() {
        s := int(ps.type_start)
        e := int(ps.type_end)
        if s < 0 || e > self.src.bytes.Len() || e < s {
            fail ParseError(kind: ParseErrorKind.VeloxSchemaInvalidArgs, pos: ps.pos, phase: ErrorPhase.Syntax)
        }
        res := VxLowerSpanToBytesWithResolver(
            self.a,
            mod_id,
            self.src.bytes,
            decls,
            imports,
            reexports,
            self.src.bytes[s..e],
            ps.type_start,
            resolver,
        ) else err {
            match err {
                OutOfMemory { fail OutOfMemory }
                LexError(kind, pos) { fail LexError(kind: kind, pos: pos) }
                ParseError(kind, pos, phase) { fail ParseError(kind: kind, pos: pos, phase: phase) }
                VxspLowerError(pos, reason) {
                    fail ParseError(kind: VxClassifyLowerErrorKind(reason), pos: pos, phase: ErrorPhase.Syntax)
                }
                _ { fail ParseError(kind: ParseErrorKind.VeloxSchemaUnsupportedType, pos: ps.pos, phase: ErrorPhase.Syntax) }
            }
        }
        b64 := try VxEncodeBase64(self.a, res.bytes)
        b64_bytes := try CopyBytesToArena(self.a, b64.AsBytes())
        self.out.lits.SetString(ps.lit_idx, StringLit(cooked: b64_bytes, has_legacy_octal: false, has_escape: false))
        if ps.has_name_lit {
            name_bytes := try CopyBytesToArena(self.a, res.name.AsBytes())
            self.out.lits.SetString(ps.name_lit_idx, StringLit(cooked: name_bytes, has_legacy_octal: false, has_escape: false))
        }
    }
}
