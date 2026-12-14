// Why: Parses ES module `import` and `export` declarations, `source`/`defer` phases, import attributes (`with`), and module import/export tables.
// What: `ImportClause`, `Parser.ParseImportDecl`, `Parser.ParseExportDecl`, `Parser.ParseWithClause`, `Parser.ParseModuleExportName`, and `Parser.RecordDeclaredExports`.
// How: Records `ImportEntry` and `ExportEntry` metadata during parsing so module-record duplicate and undefined local export checks run cleanly in Phase B.

// What an ImportClause binds (ECMA-262 16.2.2).
struct ImportClause {
    def_atom: u32
    ns_atom: u32
    // NodeFlagGetter: the `source` phase; NodeFlagSetter: the `defer` phase.
    flags: u16
    specs: List[u32]
}

// 16.2.2 ImportDeclaration, with the `source` and `defer` phases and `with` attributes.
Parser.ParseImportDecl(mut self): ParseResultError!u32 {
    itok := try self.Advance(LexGoal.Div)
    if self.ts {
        if self.cur.kind == TokenKind.Ident && self.PeekToken().kind == TokenKind.Eq {
            return try self.ParseTsImportEquals(itok.start, false)
        }
        if try self.TsTypeOnlyImport(itok.start) {
            return try self.TsErased(itok.start)
        }
    }
    var clause := ImportClause(def_atom: NoAtom, ns_atom: NoAtom, flags: 0, specs: List[u32].New(self.a))
    var spec_lit_idx: u32 = 0
    vx_imp_start := self.vx_type_imports.Len()
    if self.cur.kind == TokenKind.String {
        // `import "mod"`
        spec_lit_idx = try self.ParseModuleSpecifierLit()
    } else {
        try self.ParseImportClause(mut clause)
        if !self.IsContextual(self.cur, "from") {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        _ = try self.Advance(LexGoal.Div)
        spec_lit_idx = try self.ParseModuleSpecifierLit()
        if self.ts && self.opts.velox_schema_lowering && self.vx_type_imports.Len() > vx_imp_start {
            if sp := try self.VxLitStrDup(spec_lit_idx) {
                for i in vx_imp_start..self.vx_type_imports.Len() {
                    self.vx_type_imports.ItemsMut()[i].specifier = sp
                }
            } else {
                self.vx_type_imports.Truncate(vx_imp_start)
            }
        }
    }
    var attr_list := List[u32].New(self.a)
    var flags := clause.flags
    if self.cur.kind == TokenKind.KwWith {
        try self.ParseWithClause(mut attr_list)
        flags = flags | NodeFlagDefault
    }
    try self.ConsumeSemicolon(LexGoal.RegExp)

    ex := try self.CurBodyMut().PushExtra(clause.def_atom)
    _ = try self.CurBodyMut().PushExtra(clause.ns_atom)
    _ = try self.CurBodyMut().PushExtra(spec_lit_idx)
    _ = try self.CurBodyMut().PushExtra(Trunc[u32](clause.specs.Len()))
    _ = try self.CurBodyMut().PushExtraSlice(clause.specs.Items())
    _ = try self.CurBodyMut().PushExtra(Trunc[u32](attr_list.Len()))
    _ = try self.CurBodyMut().PushExtraSlice(attr_list.Items())
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ImportDecl, flags: flags, pos: itok.start, a: ex, b: 0))
}

// ImportClause: a default binding, a namespace import or named imports, or a
// default binding, `,` and one of the other two; or a phase form.
Parser.ParseImportClause(mut self, clause: mut ImportClause): ParseResultError!void {
    if try self.ParseImportPhase(clause) {
        return
    }
    if self.IsIdentTokenAllowed(self.cur) {
        btok := try self.Advance(LexGoal.Div)
        clause.def_atom = try self.CookContextIdentAtom(btok, true, false)
        try self.PushImportEntry(clause.def_atom, self.default_atom, false, true, btok.start)
        if self.ts && self.opts.velox_schema_lowering {
            def_str := try self.a.Dup(self.out.atoms.Name(clause.def_atom))
            try self.vx_type_imports.Push(VxTypeImport(
                local_name: def_str,
                imported_name: "default",
                specifier: "",
                is_namespace: false,
                pos: btok.start,
            ))
        }
        if self.cur.kind != TokenKind.Comma {
            return
        }
        _ = try self.Advance(LexGoal.Div)
    }
    if self.cur.kind == TokenKind.Star {
        clause.ns_atom = try self.ParseNamespaceImport()
    } else if self.cur.kind == TokenKind.LBrace {
        try self.ParseNamedImports(mut clause.specs)
    } else {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
}

// The phase forms: `import source x from ...` (an ImportedBinding only) and
// `import defer * as ns from ...` (a namespace only). False when the contextual
// word is itself the default binding (`import source from ...`).
Parser.ParseImportPhase(mut self, clause: mut ImportClause): ParseResultError!bool {
    is_source := self.IsContextual(self.cur, "source")
    if !is_source && !self.IsContextual(self.cur, "defer") {
        return false
    }
    cp := self.Mark()
    _ = try self.Advance(LexGoal.Div)
    if is_source && self.IsIdentTokenAllowed(self.cur) && !self.IsContextual(self.cur, "from") {
        btok := try self.Advance(LexGoal.Div)
        clause.def_atom = try self.CookContextIdentAtom(btok, true, false)
        try self.PushImportEntry(clause.def_atom, NoAtom, false, true, btok.start)
        clause.flags = NodeFlagGetter
        return true
    }
    if !is_source && self.cur.kind == TokenKind.Star {
        clause.ns_atom = try self.ParseNamespaceImport()
        clause.flags = NodeFlagSetter
        return true
    }
    self.Rewind(cp)
    return false
}

Parser.PushImportEntry(mut self, local: u32, imported: u32, is_namespace: bool, is_default: bool, pos: u32): OutOfMemory!void {
    try self.CurBodyMut().imports.Push(ImportEntry(
        local_atom: local,
        import_atom: imported,
        is_namespace: is_namespace,
        is_default: is_default,
        pos: pos,
    ))
}

// NameSpaceImport: `* as ImportedBinding`.
Parser.ParseNamespaceImport(mut self): ParseResultError!u32 {
    _ = try self.Advance(LexGoal.Div) // '*'
    if !self.IsContextual(self.cur, "as") {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    _ = try self.Advance(LexGoal.Div)
    ntok := try self.Advance(LexGoal.Div)
    atom := try self.CookContextIdentAtom(ntok, true, false)
    try self.PushImportEntry(atom, NoAtom, true, false, ntok.start)
    if self.ts && self.opts.velox_schema_lowering {
        ns_str := try self.a.Dup(self.out.atoms.Name(atom))
        try self.vx_type_imports.Push(VxTypeImport(
            local_name: ns_str,
            imported_name: "",
            specifier: "",
            is_namespace: true,
            pos: ntok.start,
        ))
    }
    return atom
}

// NamedImports: `{ ImportSpecifier, ... }`; a string ModuleExportName needs `as`.
Parser.ParseNamedImports(mut self, specs: mut List[u32]): ParseResultError!void {
    _ = try self.Advance(LexGoal.Div) // '{'
    for self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
        if self.ts {
            if self.opts.velox_schema_lowering {
                if ts_sp := try self.TsParseVxTypeSpecifier() {
                    try self.vx_type_imports.Push(VxTypeImport(
                        local_name: ts_sp.second,
                        imported_name: ts_sp.first,
                        specifier: "",
                        is_namespace: false,
                        pos: ts_sp.pos,
                    ))
                    if self.cur.kind != TokenKind.Comma {
                        break
                    }
                    _ = try self.Advance(LexGoal.Div)
                    continue
                }
            } else if try self.TsSkipTypeSpecifier() {
                if self.cur.kind != TokenKind.Comma {
                    break
                }
                _ = try self.Advance(LexGoal.Div)
                continue
            }
        }
        spos := self.cur.start
        itok := self.cur
        imp_atom := (try self.ParseModuleExportName()).atom
        var loc_atom: u32 = NoAtom
        if self.IsContextual(self.cur, "as") {
            _ = try self.Advance(LexGoal.Div)
            ltok := try self.Advance(LexGoal.Div)
            loc_atom = try self.CookContextIdentAtom(ltok, true, false)
        } else if itok.kind == TokenKind.String {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        } else {
            // `{ name }` binds the name itself: an IdentifierName that is no BindingIdentifier fails here.
            loc_atom = try self.CookContextIdentAtom(itok, true, false)
        }
        try self.PushImportEntry(loc_atom, imp_atom, false, false, spos)
        if self.ts && self.opts.velox_schema_lowering {
            loc_str := try self.a.Dup(self.out.atoms.Name(loc_atom))
            imp_str := try self.a.Dup(self.out.atoms.Name(imp_atom))
            try self.vx_type_imports.Push(VxTypeImport(
                local_name: loc_str,
                imported_name: imp_str,
                specifier: "",
                is_namespace: false,
                pos: spos,
            ))
        }
        try specs.Push(try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ImportSpecifier, flags: 0, pos: spos, a: imp_atom, b: loc_atom)))
        if self.cur.kind != TokenKind.Comma {
            break
        }
        _ = try self.Advance(LexGoal.Div)
    }
    _ = try self.Expect(TokenKind.RBrace, LexGoal.Div)
}

Parser.ParseModuleSpecifierLit(mut self): ParseResultError!u32 {
    if self.cur.kind != TokenKind.String {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    stok := try self.Advance(LexGoal.Div)
    cooked := try CookString(self.a, self.src.bytes, stok)
    return try self.out.lits.AddString(StringLit(cooked: cooked, has_legacy_octal: false, has_escape: stok.HasEscape()))
}

// Parses `WithClause : with { WithEntries ,? }` and checks duplicate keys.
Parser.ParseWithClause(mut self, out_attrs: mut List[u32]): ParseResultError!void {
    _ = try self.Advance(LexGoal.Div) // 'with'
    _ = try self.Expect(TokenKind.LBrace, LexGoal.Div)
    var seen_keys := List[u32].New(self.a)
    for self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
        apos := self.cur.start
        var key_atom: u32 = NoAtom
        if self.cur.kind == TokenKind.String {
            stok := try self.Advance(LexGoal.Div)
            interned := try self.out.atoms.InternBytes(try CookString(self.a, self.src.bytes, stok))
            key_atom = interned else { NoAtom }
        } else if self.cur.kind == TokenKind.Ident || self.cur.kind.IsKeyword() {
            itok := try self.Advance(LexGoal.Div)
            key_atom = try self.CookIdentNameAtom(itok)
        } else {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        // A key with a lone surrogate has no atom and repeats no other key.
        if key_atom != NoAtom {
            for prev_k in seen_keys.Items() {
                if prev_k == key_atom {
                    fail ParseError(kind: ParseErrorKind.DuplicateImportAttribute, pos: apos, phase: ErrorPhase.Syntax)
                }
            }
            try seen_keys.Push(key_atom)
        }
        _ = try self.Expect(TokenKind.Colon, LexGoal.Div)
        val_lit := try self.ParseModuleSpecifierLit()
        an := try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.ImportAttribute,
            flags: 0,
            pos: apos,
            a: key_atom,
            b: val_lit,
        ))
        try out_attrs.Push(an)
        if self.cur.kind == TokenKind.Comma {
            _ = try self.Advance(LexGoal.Div)
            if self.cur.kind == TokenKind.RBrace {
                break
            }
        } else {
            break
        }
    }
    _ = try self.Expect(TokenKind.RBrace, LexGoal.Div)
}

// ExportDeclaration (16.2.3).
Parser.ParseExportDecl(mut self): ParseResultError!u32 {
    etok := try self.Advance(LexGoal.RegExp)
    if self.ts {
        if self.cur.kind == TokenKind.At {
            try self.TsSkipDecorators()
        }
        if self.cur.kind == TokenKind.Eq {
            return try self.ParseTsExportEquals(etok.start)
        }
        if self.cur.kind == TokenKind.KwImport {
            _ = try self.Advance(LexGoal.Div)
            return try self.ParseTsImportEquals(etok.start, true)
        }
        if self.cur.kind == TokenKind.KwConst && self.PeekToken().kind == TokenKind.KwEnum {
            _ = try self.Advance(LexGoal.Div)
            decl := try self.ParseTsEnumDecl(etok.start, true, true, NoAtom)
            try self.RecordDeclaredExports(decl)
            b := self.CurBodyMut()
            ex := try b.PushExtra(decl)
            _ = try b.PushExtra(0)
            _ = try b.PushExtra(0)
            _ = try b.PushExtra(0)
            return try b.AddNode(AstNode(kind: NodeKind.ExportDecl, flags: 0, pos: etok.start, a: ex, b: 0))
        }
        if try self.TsExportFormErased(etok.start) {
            return try self.TsErased(etok.start)
        }
    }
    return match self.cur.kind {
        .KwDefault { try self.ParseExportDefault(etok.start) }
        .Star { try self.ParseExportStar(etok.start) }
        .LBrace { try self.ParseExportNamed(etok.start) }
        _ { try self.ParseExportDeclaration(etok.start) }
    }
}

Parser.PushExportEntry(mut self, exported: u32, local: u32, has_from: bool, is_star: bool, is_default: bool, pos: u32): OutOfMemory!void {
    try self.CurBodyMut().exports.Push(ExportEntry(
        export_atom: exported,
        local_atom: local,
        has_from: has_from,
        is_star: is_star,
        is_default: is_default,
        pos: pos,
    ))
}

// `export default` a hoistable function, a class, or an AssignmentExpression `;`.
Parser.ParseExportDefault(mut self, pos: u32): ParseResultError!u32 {
    _ = try self.Advance(LexGoal.RegExp) // 'default'
    var inner: u32 = 0
    if self.ts && self.IsContextual(self.cur, "interface") && self.PeekToken().kind == TokenKind.Ident {
        _ = try self.Advance(LexGoal.Div)
        was_decls := self.vx_type_decls.Len()
        was_ts_decls := self.ts_decls.Len()
        try self.TsSkipInterfaceRest()
        if self.opts.collect_ts_meta {
            for i in was_ts_decls..self.ts_decls.Len() {
                self.ts_decls.ItemsMut()[i].exported = true
                self.ts_decls.ItemsMut()[i].is_default = true
            }
        }
        if self.opts.velox_schema_lowering && self.vx_type_decls.Len() > was_decls {
            dname := self.vx_type_decls.Items()[was_decls].name
            try self.vx_type_reexports.Push(VxTypeReExport(
                exported_name: "default",
                target_name: dname,
                specifier: none,
                is_star: false,
                pos: pos,
            ))
        }
        return try self.TsErased(pos)
    }
    if self.ts && self.cur.kind == TokenKind.At {
        try self.TsSkipDecorators()
    }
    if self.ts && self.IsContextual(self.cur, "abstract") && self.PeekToken().kind == TokenKind.KwClass {
        _ = try self.Advance(LexGoal.Div)
    }
    if self.cur.kind == TokenKind.KwFunction {
        inner = try self.ParseExportDefaultFunction(false, self.cur.start)
    } else if self.IsContextual(self.cur, "async") && self.LookaheadIsAsyncFunction() {
        inner = try self.ParseExportDefaultFunction(true, self.cur.start)
    } else if self.cur.kind == TokenKind.KwClass {
        inner = try self.ParseClassCommon(false, false)
    } else {
        inner = try self.ParseAssignmentExpr(true)
        try self.ConsumeSemicolon(LexGoal.RegExp)
    }
    // An erased overload signature exports nothing.
    if self.ts && self.CurBody().nodes.Items()[int(inner)].kind == NodeKind.EmptyStmt {
        return inner
    }
    try self.PushExportEntry(self.default_atom, NoAtom, false, false, true, pos)
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ExportDefaultDecl, flags: 0, pos: pos, a: inner, b: 0))
}

// `export * [as ModuleExportName] from Specifier [with ...];`
Parser.ParseExportStar(mut self, pos: u32): ParseResultError!u32 {
    _ = try self.Advance(LexGoal.Div) // '*'
    var ns_atom: u32 = NoAtom
    if self.IsContextual(self.cur, "as") {
        _ = try self.Advance(LexGoal.Div)
        ns_atom = (try self.ParseModuleExportName()).atom
    }
    if !self.IsContextual(self.cur, "from") {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    var attrs := List[u32].New(self.a)
    spec_lit := try self.ParseFromClause(mut attrs)
    try self.ConsumeSemicolon(LexGoal.RegExp)
    if self.ts && self.opts.velox_schema_lowering {
        if sp := try self.VxLitStrDup(spec_lit) {
            exp_name := if ns_atom != NoAtom { try self.a.Dup(self.out.atoms.Name(ns_atom)) } else { "" }
            try self.vx_type_reexports.Push(VxTypeReExport(
                exported_name: exp_name,
                target_name: "",
                specifier: some(sp),
                is_star: true,
                pos: pos,
            ))
        }
    }
    try self.PushExportEntry(ns_atom, NoAtom, true, ns_atom == NoAtom, false, pos)
    b := self.CurBodyMut()
    ex := try b.PushExtra(spec_lit)
    _ = try b.PushExtra(Trunc[u32](attrs.Len()))
    _ = try b.PushExtraSlice(attrs.Items())
    return try b.AddNode(AstNode(kind: NodeKind.ExportAll, flags: 0, pos: pos, a: ns_atom, b: ex))
}

// `from ModuleSpecifier [with { ... }]`, `self.cur` at `from`. Returns the specifier literal.
Parser.ParseFromClause(mut self, attrs: mut List[u32]): ParseResultError!u32 {
    _ = try self.Advance(LexGoal.Div) // 'from'
    spec_lit := try self.ParseModuleSpecifierLit()
    if self.cur.kind == TokenKind.KwWith {
        try self.ParseWithClause(attrs)
    }
    return spec_lit
}

// ModuleExportName (16.2.3): an IdentifierName or a string literal.
// `needs_from`: valid as a local name only in a re-export (a string or a reserved word).
Parser.ParseModuleExportName(mut self): ParseResultError!(atom: u32, needs_from: bool) {
    if self.cur.kind == TokenKind.String {
        stok := try self.Advance(LexGoal.Div)
        return (atom: try self.ModuleExportNameAtom(stok), needs_from: true)
    }
    if self.cur.kind != TokenKind.Ident && !self.cur.kind.IsKeyword() {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    ntok := try self.Advance(LexGoal.Div)
    return (atom: try self.CookIdentNameAtom(ntok), needs_from: ntok.kind.IsKeyword())
}

// A string ModuleExportName's atom: its value must be well-formed Unicode (16.2.2.1).
Parser.ModuleExportNameAtom(mut self, tok: Token): ParseResultError!u32 {
    interned := try self.out.atoms.InternBytes(try CookString(self.a, self.src.bytes, tok))
    return interned else {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: tok.start, phase: ErrorPhase.Syntax)
    }
}

// `export { a, b as c } [from Specifier [with ...]];` (16.2.3.1: without `from`,
// each local name is an IdentifierReference: no string, no reserved word).
Parser.ParseExportNamed(mut self, pos: u32): ParseResultError!u32 {
    _ = try self.Advance(LexGoal.Div) // '{'
    var specs := List[u32].New(self.a)
    var first_needs_from: i64 = -1
    entries_start := self.CurBody().exports.Len()
    vx_rx_start := self.vx_type_reexports.Len()
    for self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
        if self.ts {
            if self.opts.velox_schema_lowering {
                if ts_sp := try self.TsParseVxTypeSpecifier() {
                    try self.vx_type_reexports.Push(VxTypeReExport(
                        exported_name: ts_sp.second,
                        target_name: ts_sp.first,
                        specifier: none,
                        is_star: false,
                        pos: ts_sp.pos,
                    ))
                    if self.cur.kind != TokenKind.Comma {
                        break
                    }
                    _ = try self.Advance(LexGoal.Div)
                    continue
                }
            } else if try self.TsSkipTypeSpecifier() {
                if self.cur.kind != TokenKind.Comma {
                    break
                }
                _ = try self.Advance(LexGoal.Div)
                continue
            }
        }
        spos := self.cur.start
        loc := try self.ParseModuleExportName()
        var exp_atom := loc.atom
        if self.IsContextual(self.cur, "as") {
            _ = try self.Advance(LexGoal.Div)
            exp_atom = (try self.ParseModuleExportName()).atom
        }
        if loc.needs_from && first_needs_from < 0 {
            first_needs_from = i64(spos)
        }
        try self.PushExportEntry(exp_atom, loc.atom, false, false, false, spos)
        if self.ts && self.opts.velox_schema_lowering {
            loc_str := try self.a.Dup(self.out.atoms.Name(loc.atom))
            exp_str := try self.a.Dup(self.out.atoms.Name(exp_atom))
            try self.vx_type_reexports.Push(VxTypeReExport(
                exported_name: exp_str,
                target_name: loc_str,
                specifier: none,
                is_star: false,
                pos: spos,
            ))
        }
        try specs.Push(try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ExportSpecifier, flags: 0, pos: spos, a: loc.atom, b: exp_atom)))
        if self.cur.kind != TokenKind.Comma {
            break
        }
        _ = try self.Advance(LexGoal.Div)
    }
    _ = try self.Expect(TokenKind.RBrace, LexGoal.Div)
    var attrs := List[u32].New(self.a)
    var spec_lit: u32 = 0
    has_from := self.IsContextual(self.cur, "from")
    if has_from {
        spec_lit = try self.ParseFromClause(mut attrs)
        // A re-export binds no local name.
        for ei in entries_start..self.CurBody().exports.Len() {
            e := mut self.CurBodyMut().exports.ItemsMut()[ei]
            e.has_from = true
            e.local_atom = NoAtom
        }
        if self.ts && self.opts.velox_schema_lowering && self.vx_type_reexports.Len() > vx_rx_start {
            if sp := try self.VxLitStrDup(spec_lit) {
                for i in vx_rx_start..self.vx_type_reexports.Len() {
                    self.vx_type_reexports.ItemsMut()[i].specifier = some(sp)
                }
            } else {
                self.vx_type_reexports.Truncate(vx_rx_start)
            }
        }
    } else if first_needs_from >= 0 {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: Trunc[u32](first_needs_from), phase: ErrorPhase.Syntax)
    }
    try self.ConsumeSemicolon(LexGoal.RegExp)
    b := self.CurBodyMut()
    ex := try b.PushExtra(0)
    _ = try b.PushExtra(spec_lit)
    _ = try b.PushExtra(Trunc[u32](specs.Len()))
    _ = try b.PushExtraSlice(specs.Items())
    _ = try b.PushExtra(Trunc[u32](attrs.Len()))
    _ = try b.PushExtraSlice(attrs.Items())
    return try b.AddNode(AstNode(kind: NodeKind.ExportDecl, flags: if has_from { NodeFlagDefault } else { 0 }, pos: pos, a: ex, b: 0))
}

// `export VariableStatement | [lookahead ∉ { using, await }] Declaration` (16.2.3):
// a `var`, `let`, `const`, function or class declaration, nothing else.
Parser.ParseExportDeclaration(mut self, pos: u32): ParseResultError!u32 {
    dpos := self.cur.start
    was_decls := self.vx_type_decls.Len()
    was_ts_decls := self.ts_decls.Len()
    decl := try self.ParseStatementListItem(false, false)
    dn := self.CurBody().nodes.Items()[int(decl)]
    // `export type`, `export interface`, `export declare`, an exported overload: erased, they export nothing.
    if self.ts && dn.kind == NodeKind.EmptyStmt && dn.pos == dpos && self.src.bytes[int(dpos)] != 0x3B { // not `export ;`
        if self.opts.velox_schema_lowering && self.cur_body_idx == 0 {
            for i in was_decls..self.vx_type_decls.Len() {
                self.vx_type_decls.ItemsMut()[i].is_exported = true
            }
        }
        if self.opts.collect_ts_meta {
            for i in was_ts_decls..self.ts_decls.Len() {
                self.ts_decls.ItemsMut()[i].exported = true
            }
        }
        return decl
    }
    is_decl := match dn.kind {
        .VarDecl | .FunctionDecl | .ClassDecl | .SharedStructDecl { true }
        .LexicalDecl { (dn.flags & NodeFlagUsing) == 0 }
        _ { false }
    }
    if !is_decl {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: dpos, phase: ErrorPhase.Syntax)
    }
    try self.RecordDeclaredExports(decl)
    b := self.CurBodyMut()
    ex := try b.PushExtra(decl)
    _ = try b.PushExtra(0)
    _ = try b.PushExtra(0)
    _ = try b.PushExtra(0)
    return try b.AddNode(AstNode(kind: NodeKind.ExportDecl, flags: 0, pos: pos, a: ex, b: 0))
}

// `export default [async] function`: `self.cur` at `async` or `function`.
Parser.ParseExportDefaultFunction(mut self, is_async: bool, head_start: u32): ParseResultError!u32 {
    if is_async {
        _ = try self.Advance(LexGoal.Div) // 'async'
    }
    return try self.ParseFunction(is_async, head_start, FunctionForm.DefaultDecl)
}

Parser.RecordDeclaredExports(mut self, decl_idx: u32): ParseResultError!void {
    dn := self.CurBody().nodes.Items()[int(decl_idx)]
    match dn.kind {
        .FunctionDecl {
            if dn.b != NoAtom {
                try self.CurBodyMut().exports.Push(ExportEntry(
                    export_atom: dn.b,
                    local_atom: dn.b,
                    has_from: false,
                    is_star: false,
                    is_default: false,
                    pos: dn.pos,
                ))
            }
        }
        .ClassDecl | .SharedStructDecl {
            ex_i := int(dn.a)
            name_atom := self.CurBody().extra.Items()[ex_i]
            if name_atom != NoAtom {
                try self.CurBodyMut().exports.Push(ExportEntry(
                    export_atom: name_atom,
                    local_atom: name_atom,
                    has_from: false,
                    is_star: false,
                    is_default: false,
                    pos: dn.pos,
                ))
            }
        }
        .VarDecl | .LexicalDecl {
            span_i := int(dn.a)
            cnt := int(self.CurBody().extra.Items()[span_i])
            for k in 0..cnt {
                it_idx := self.CurBody().extra.Items()[span_i + 1 + k]
                it := self.CurBody().nodes.Items()[int(it_idx)]
                try self.CollectBindingExportNames(it.a)
            }
        }
        _ {}
    }
}

Parser.CollectBindingExportNames(mut self, pat_idx: u32): ParseResultError!void {
    if pat_idx == 0 {
        return
    }
    n := self.CurBody().nodes.Items()[int(pat_idx)]
    match n.kind {
        .BindingIdent {
            try self.CurBodyMut().exports.Push(ExportEntry(
                export_atom: n.a,
                local_atom: n.a,
                has_from: false,
                is_star: false,
                is_default: false,
                pos: n.pos,
            ))
        }
        .AssignPattern | .RestElement {
            try self.CollectBindingExportNames(n.a)
        }
        .PropertyPattern {
            try self.CollectBindingExportNames(n.b)
        }
        .ArrayPattern | .ObjectPattern {
            start := int(n.a)
            cnt := int(n.b)
            for k in 0..cnt {
                el := self.CurBody().extra.Items()[start + k]
                try self.CollectBindingExportNames(el)
            }
        }
        _ {}
    }
}
