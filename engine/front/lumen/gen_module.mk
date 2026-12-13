// Why: ES modules need static import/export metadata extraction, dense module-variable slots, live
// binding access, and top-level await support.
//
// What: ImportPhase, ModuleAttr, ModuleRequest, ModuleImportEntry, ModuleLocalExport,
// ModuleIndirectExport, ModuleStarExport, ModuleVarDesc, CompiledModule, and module planning/emission
// helpers.
//
// How: walks module declarations once to assign dense module-variable indices and build import/export
// descriptors, then emits LdModuleVar/StModuleVar, import.meta, and dynamic import() opcodes.

import prism
import spectrum.ops

/// Import phase of an ES module import declaration or dynamic `import()` (16.2.2).
export enum ImportPhase {
    /// Standard evaluation phase (`import ... from "x"` / `import("x")`).
    Eval
    /// Source phase (`import source x from "x"` / `import.source("x")`).
    Source
    /// Deferred evaluation phase (`import defer * as ns from "x"` / `import.defer("x")`).
    Defer
}

/// One `with { key: "value" }` import attribute attached to a module request (16.2.2).
export view struct ModuleAttr {
    /// Mapped atom id of the attribute key (ImageNoAtom if the key contained a lone surrogate).
    export key_atom: u32
    /// Cooked WTF-8 value bytes of the attribute.
    export value: []u8
}

/// One module specifier requested by an `import` or `export ... from` declaration.
export view struct ModuleRequest {
    /// Cooked WTF-8 module specifier string.
    export specifier: []u8
    /// Import attributes attached to this request (`with { ... }`).
    export attrs: []ModuleAttr
}

/// One `ImportEntry` record bound into a module's live module-variable table (16.2.1.6).
export struct ModuleImportEntry {
    /// Index into `CompiledModule.requests`.
    export request_index: u32
    /// Mapped imported export name atom (`"default"` for default import; `ImageNoAtom` for `* as ns` or `source`).
    export import_atom: u32
    /// Mapped local binding name atom.
    export local_atom: u32
    /// Dense module-variable slot index (`0..module_var_count - 1`).
    export local_slot: u32
    /// True for `import * as ns from "..."` / `import defer * as ns from "..."`.
    export is_namespace: bool
    /// True for default imports (`import x from "..."` / `import source x from "..."`).
    export is_default: bool
    /// Requested evaluation phase (`Eval`, `Source`, or `Defer`).
    export phase: ImportPhase
}

/// One local export entry (`export const a = ...`, `export { a as b }`, `export default ...`).
export struct ModuleLocalExport {
    /// Mapped exported name atom (`"default"` for default exports).
    export export_atom: u32
    /// Mapped local binding name atom (`"default"` for anonymous default exports).
    export local_atom: u32
    /// Dense module-variable slot index holding this live binding.
    export local_slot: u32
}

/// One indirect re-export entry (`export { a as b } from "..."`).
export struct ModuleIndirectExport {
    /// Index into `CompiledModule.requests`.
    export request_index: u32
    /// Mapped imported name atom in the requested module.
    export import_atom: u32
    /// Mapped exported name atom exposed by this module.
    export export_atom: u32
}

/// One star export entry (`export * from "..."` or `export * as ns from "..."`).
export struct ModuleStarExport {
    /// Index into `CompiledModule.requests`.
    export request_index: u32
    /// Mapped namespace export name for `export * as ns from "..."`, or `ImageNoAtom` for bare `export *`.
    export as_atom: u32
}

/// Descriptor for one slot in the module's dense module-variable environment (`0..module_var_count - 1`).
export struct ModuleVarDesc {
    /// Dense slot index referenced by `LdModuleVar` / `StModuleVar`.
    export slot: u32
    /// Mapped binding name atom.
    export name_atom: u32
    /// True if populated by a live import link rather than locally declared.
    export is_import: bool
    /// True if immutable (`const`, `import`, `using`, `await using`).
    export is_const: bool
    /// True if created uninitialized (TDZ checked until initialized).
    export has_tdz: bool
}

/// Complete compilation output of an ES Module (`GenerateModule` / `GenerateModuleWith`).
export view struct CompiledModule {
    /// Function index of the module body (`FunctionKind.Module`) returned by the sink.
    export root_fn: u32
    /// Dense count of module variables (`Limits.module_vars` for verification).
    export module_var_count: u32
    /// True when the module body contains top-level `await` (expression, `for await`, or `await using`).
    export has_tla: bool
    /// Ordered module requests (`import` and `export ... from` specifiers + attributes).
    export requests: []ModuleRequest
    /// Live import bindings mapped to dense module-variable slots.
    export imports: []ModuleImportEntry
    /// Local exports mapped to dense module-variable slots.
    export local_exports: []ModuleLocalExport
    /// Re-exports (`export { x as y } from "..."`).
    export indirect_exports: []ModuleIndirectExport
    /// Star exports (`export * from "..."` and `export * as ns from "..."`).
    export star_exports: []ModuleStarExport
    /// Descriptors for every dense module-variable slot `0..module_var_count - 1`.
    export module_vars: []ModuleVarDesc
}

// Internal compile-time module plan shared across all bodies in a module unit.
view struct ModulePlan {
    // Maps Prism's `BindingDecl.slot_index` (in body 0) -> dense module-variable slot (or NoReg).
    slot_map: []u32
    // Synthetic `*default*` dense slot for anonymous `export default`, or -1 when not needed.
    default_slot: i32
    module_var_count: u32
    has_tla: bool
    requests: []ModuleRequest
    imports: []ModuleImportEntry
    local_exports: []ModuleLocalExport
    indirect_exports: []ModuleIndirectExport
    star_exports: []ModuleStarExport
    module_vars: []ModuleVarDesc
}

// Translates a Prism `ModuleBinding` `slot_index` into its dense module-variable slot.
ModulePlan.SlotOf(&self, prism_slot: u32, pos: u32): GenInternal!u32 {
    if int(prism_slot) >= self.slot_map.Len() {
        fail GenInternal(pos: pos)
    }
    s := self.slot_map[int(prism_slot)]
    if s == NoReg {
        fail GenInternal(pos: pos)
    }
    return s
}

// Whether a module declaration kind is immutable (cannot be reassigned via `PutValue`).
IsModuleConstKind(kind: prism.DeclKind): bool {
    return match kind {
        .Const | .Import | .Using | .AwaitUsing { true }
        _ { false }
    }
}

// Whether body 0 of an ES module uses top-level `await` (`await expr`, `for await`, `await using`).
DetectTopLevelAwait(br: &prism.BodyRecord): bool {
    for n in br.nodes {
        match n.kind {
            .AwaitExpr { return true }
            .ForOfStmt {
                if (n.flags & prism.NodeFlagAsync) != 0 {
                    return true
                }
            }
            .LexicalDecl {
                if (n.flags & prism.NodeFlagUsing) != 0 && (n.flags & prism.NodeFlagAsync) != 0 {
                    return true
                }
            }
            _ {}
        }
    }
    return false
}

// Builds the dense module-variable table and ES module metadata from a parsed `Module` unit.
BuildModulePlan(a: &Arena, unit: &prism.ParseUnit, map: &AtomMap, default_prism_atom: u32): GenError!ModulePlan from a {
    br := &unit.bodies[0]
    bs := &unit.scopes[0]
    n_slots := int(bs.register_count)
    slot_map := try a.Slice[u32](n_slots)
    for i in 0..n_slots {
        slot_map[i] = NoReg
    }
    var atom_to_slot := Map[u32, u32].New(a)
    var mod_vars := List[ModuleVarDesc].New(a)
    var next_slot: u32 = 0
    for d in bs.decls {
        if d.storage != prism.BindingStorage.ModuleBinding {
            continue
        }
        slot := next_slot
        next_slot += 1
        if int(d.slot_index) < n_slots {
            slot_map[int(d.slot_index)] = slot
        }
        try atom_to_slot.Set(d.name_atom, slot)
        try mod_vars.Push(ModuleVarDesc(
            slot: slot,
            name_atom: map.Of(d.name_atom),
            is_import: d.kind == prism.DeclKind.Import,
            is_const: IsModuleConstKind(d.kind),
            has_tdz: d.has_tdz || d.kind == prism.DeclKind.Import,
        ))
    }

    var requests := List[ModuleRequest].New(a)
    var imports := List[ModuleImportEntry].New(a)
    var local_exports := List[ModuleLocalExport].New(a)
    var indirect_exports := List[ModuleIndirectExport].New(a)
    var star_exports := List[ModuleStarExport].New(a)
    var default_slot: i32 = -1
    mapped_default := map.ResolveKnown(default_prism_atom, "default")

    stmts := br.ProgramItems()
    for st in stmts {
        n := br.nodes[int(st)]
        match n.kind {
            .ImportDecl {
                ex := int(n.a)
                def_atom := br.extra[ex]
                ns_atom := br.extra[ex + 1]
                spec_lit := br.extra[ex + 2]
                spec_cnt := int(br.extra[ex + 3])
                specs := br.extra[ex + 4..ex + 4 + spec_cnt]
                attr_off := ex + 4 + spec_cnt
                attr_cnt := int(br.extra[attr_off])
                attr_nodes := br.extra[attr_off + 1..attr_off + 1 + attr_cnt]
                req_idx := try PushModuleRequest(a, unit, br, map, mut requests, spec_lit, attr_nodes)
                phase := if (n.flags & prism.NodeFlagGetter) != 0 {
                    ImportPhase.Source
                } else if (n.flags & prism.NodeFlagSetter) != 0 {
                    ImportPhase.Defer
                } else {
                    ImportPhase.Eval
                }
                if def_atom != prism.NoAtom {
                    slot := try LookupAtomSlot(&atom_to_slot, def_atom, n.pos)
                    imp_a := if phase == ImportPhase.Source { ImageNoAtom } else { mapped_default }
                    try imports.Push(ModuleImportEntry(
                        request_index: req_idx,
                        import_atom: imp_a,
                        local_atom: map.Of(def_atom),
                        local_slot: slot,
                        is_namespace: false,
                        is_default: true,
                        phase: phase,
                    ))
                }
                if ns_atom != prism.NoAtom {
                    slot := try LookupAtomSlot(&atom_to_slot, ns_atom, n.pos)
                    try imports.Push(ModuleImportEntry(
                        request_index: req_idx,
                        import_atom: ImageNoAtom,
                        local_atom: map.Of(ns_atom),
                        local_slot: slot,
                        is_namespace: true,
                        is_default: false,
                        phase: phase,
                    ))
                }
                for sp_idx in specs {
                    sp := br.nodes[int(sp_idx)]
                    slot := try LookupAtomSlot(&atom_to_slot, sp.b, sp.pos)
                    try imports.Push(ModuleImportEntry(
                        request_index: req_idx,
                        import_atom: map.Of(sp.a),
                        local_atom: map.Of(sp.b),
                        local_slot: slot,
                        is_namespace: false,
                        is_default: false,
                        phase: phase,
                    ))
                }
            }
            .ExportDecl {
                ex := int(n.a)
                decl_n := br.extra[ex]
                if decl_n != 0 {
                    try CollectLocalDeclExports(br, map, &atom_to_slot, decl_n, mut local_exports)
                } else {
                    spec_lit := br.extra[ex + 1]
                    spec_cnt := int(br.extra[ex + 2])
                    specs := br.extra[ex + 3..ex + 3 + spec_cnt]
                    has_from := (n.flags & prism.NodeFlagDefault) != 0
                    if has_from {
                        attr_off := ex + 3 + spec_cnt
                        attr_cnt := int(br.extra[attr_off])
                        attr_nodes := br.extra[attr_off + 1..attr_off + 1 + attr_cnt]
                        req_idx := try PushModuleRequest(a, unit, br, map, mut requests, spec_lit, attr_nodes)
                        for sp_idx in specs {
                            sp := br.nodes[int(sp_idx)]
                            try indirect_exports.Push(ModuleIndirectExport(
                                request_index: req_idx,
                                import_atom: map.Of(sp.a),
                                export_atom: map.Of(sp.b),
                            ))
                        }
                    } else {
                        for sp_idx in specs {
                            sp := br.nodes[int(sp_idx)]
                            slot := try LookupAtomSlot(&atom_to_slot, sp.a, sp.pos)
                            try local_exports.Push(ModuleLocalExport(
                                export_atom: map.Of(sp.b),
                                local_atom: map.Of(sp.a),
                                local_slot: slot,
                            ))
                        }
                    }
                }
            }
            .ExportDefaultDecl {
                inner := br.nodes[int(n.a)]
                var named_atom := prism.NoAtom
                if inner.kind == prism.NodeKind.FunctionDecl {
                    named_atom = inner.b
                } else if inner.kind == prism.NodeKind.ClassDecl {
                    named_atom = br.extra[int(inner.a)]
                }
                if named_atom != prism.NoAtom {
                    slot := try LookupAtomSlot(&atom_to_slot, named_atom, n.pos)
                    try local_exports.Push(ModuleLocalExport(
                        export_atom: mapped_default,
                        local_atom: map.Of(named_atom),
                        local_slot: slot,
                    ))
                } else {
                    slot := next_slot
                    next_slot += 1
                    default_slot = Trunc[i32](slot)
                    try mod_vars.Push(ModuleVarDesc(
                        slot: slot,
                        name_atom: mapped_default,
                        is_import: false,
                        is_const: false,
                        has_tdz: inner.kind != prism.NodeKind.FunctionDecl,
                    ))
                    try local_exports.Push(ModuleLocalExport(
                        export_atom: mapped_default,
                        local_atom: mapped_default,
                        local_slot: slot,
                    ))
                }
            }
            .ExportAll {
                ns_atom := n.a
                ex := int(n.b)
                spec_lit := br.extra[ex]
                attr_cnt := int(br.extra[ex + 1])
                attr_nodes := br.extra[ex + 2..ex + 2 + attr_cnt]
                req_idx := try PushModuleRequest(a, unit, br, map, mut requests, spec_lit, attr_nodes)
                try star_exports.Push(ModuleStarExport(
                    request_index: req_idx,
                    as_atom: if ns_atom != prism.NoAtom { map.Of(ns_atom) } else { ImageNoAtom },
                ))
            }
            _ {}
        }
    }

    return ModulePlan(
        slot_map: slot_map[..],
        default_slot: default_slot,
        module_var_count: next_slot,
        has_tla: DetectTopLevelAwait(br),
        requests: requests.Done()[..],
        imports: imports.Done()[..],
        local_exports: local_exports.Done()[..],
        indirect_exports: indirect_exports.Done()[..],
        star_exports: star_exports.Done()[..],
        module_vars: mod_vars.Done()[..],
    )
}

// Looks up the dense slot of a top-level module binding atom.
LookupAtomSlot(atom_to_slot: &Map[u32, u32], atom: u32, pos: u32): GenInternal!u32 {
    if s := atom_to_slot.Get(&atom) {
        return *s
    }
    fail GenInternal(pos: pos)
}

// Copies byte slice `src` into arena `a` so `CompiledModule` borrows only `a`, never `unit`.
CopyModuleBytes(a: &Arena, src: []u8): OutOfMemory![]u8 from a {
    dst := try a.Slice[u8](src.Len())
    for i in 0..src.Len() {
        dst[i] = src[i]
    }
    return dst[..]
}

// Appends a ModuleRequest for `spec_lit` and its ImportAttribute nodes, returning its index.
PushModuleRequest(
    a: &Arena into requests,
    unit: &prism.ParseUnit,
    br: &prism.BodyRecord,
    map: &AtomMap,
    requests: mut List[ModuleRequest],
    spec_lit: u32,
    attr_nodes: []u32,
): GenError!u32 {
    if int(spec_lit) >= unit.lits.strings.Len() {
        fail GenInternal(pos: 0)
    }
    spec_bytes := try CopyModuleBytes(a, unit.lits.strings.Items()[int(spec_lit)].cooked)
    var attrs := List[ModuleAttr].New(a)
    for an_idx in attr_nodes {
        an := br.nodes[int(an_idx)]
        raw_val := if int(an.b) < unit.lits.strings.Len() { unit.lits.strings.Items()[int(an.b)].cooked } else { b"" }
        val_bytes := try CopyModuleBytes(a, raw_val)
        key := if an.a != prism.NoAtom { map.Of(an.a) } else { ImageNoAtom }
        try attrs.Push(ModuleAttr(key_atom: key, value: val_bytes))
    }
    idx := Trunc[u32](requests.Len())
    try requests.Push(ModuleRequest(specifier: spec_bytes, attrs: attrs.Done()[..]))
    return idx
}

// Collects ModuleLocalExport entries for an `export var/let/const/function/class/shared struct` declaration.
CollectLocalDeclExports(
    br: &prism.BodyRecord,
    map: &AtomMap,
    atom_to_slot: &Map[u32, u32],
    decl_idx: u32,
    out: mut List[ModuleLocalExport],
): GenError!void {
    dn := br.nodes[int(decl_idx)]
    match dn.kind {
        .FunctionDecl {
            if dn.b != prism.NoAtom {
                slot := try LookupAtomSlot(atom_to_slot, dn.b, dn.pos)
                m := map.Of(dn.b)
                try out.Push(ModuleLocalExport(export_atom: m, local_atom: m, local_slot: slot))
            }
        }
        .ClassDecl | .SharedStructDecl {
            name_atom := br.extra[int(dn.a)]
            if name_atom != prism.NoAtom {
                slot := try LookupAtomSlot(atom_to_slot, name_atom, dn.pos)
                m := map.Of(name_atom)
                try out.Push(ModuleLocalExport(export_atom: m, local_atom: m, local_slot: slot))
            }
        }
        .VarDecl | .LexicalDecl {
            for it in DeclItems(br, dn) {
                item := br.nodes[int(it)]
                try CollectPatternLocalExports(br, map, atom_to_slot, item.a, out)
            }
        }
        _ {}
    }
}

// Recursively walks a binding pattern to record each bound identifier's local export entry.
CollectPatternLocalExports(
    br: &prism.BodyRecord,
    map: &AtomMap,
    atom_to_slot: &Map[u32, u32],
    pat_idx: u32,
    out: mut List[ModuleLocalExport],
): GenError!void {
    if pat_idx == 0 {
        return
    }
    n := br.nodes[int(pat_idx)]
    match n.kind {
        .BindingIdent {
            slot := try LookupAtomSlot(atom_to_slot, n.a, n.pos)
            m := map.Of(n.a)
            try out.Push(ModuleLocalExport(export_atom: m, local_atom: m, local_slot: slot))
        }
        .AssignPattern | .RestElement {
            try CollectPatternLocalExports(br, map, atom_to_slot, n.a, out)
        }
        .PropertyPattern {
            try CollectPatternLocalExports(br, map, atom_to_slot, n.b, out)
        }
        .ArrayPattern | .ObjectPattern {
            start := int(n.a)
            cnt := int(n.b)
            for k in 0..cnt {
                try CollectPatternLocalExports(br, map, atom_to_slot, br.extra[start + k], out)
            }
        }
        _ {}
    }
}

// Emits `export ...` declaration statement: executes any inner declaration, no-op for specifier lists.
FnGen.ExportDeclStmt(mut self, n: prism.AstNode): GenError!void {
    decl_n := self.br.extra[int(n.a)]
    if decl_n != 0 {
        try self.Stmt(decl_n)
    }
}

// Emits `export default ...` (ECMA-262 16.2.3.7):
//   - Named or anonymous hoisted `FunctionDecl`: already instantiated in `HoistFunctions`.
//   - Named `ClassDecl`: emitted via `ClassDecl`, which initializes its `ModuleBinding`.
//   - Anonymous `ClassDecl` or expression: evaluated and stored into the synthetic `*default*` slot.
FnGen.ExportDefaultStmt(mut self, n: prism.AstNode): GenError!void {
    inner := self.br.nodes[int(n.a)]
    if inner.kind == prism.NodeKind.FunctionDecl {
        return
    }
    if inner.kind == prism.NodeKind.ClassDecl {
        name_atom := self.br.extra[int(inner.a)]
        if name_atom != prism.NoAtom {
            try self.ClassDecl(n.a, inner)
            return
        }
        mp := self.mod_plan else {
            fail GenInternal(pos: n.pos)
        }
        if mp.default_slot < 0 {
            fail GenInternal(pos: n.pos)
        }
        cls := try self.EmitClass(n.a, inner, none, NoReg)
        try self.E2(ops.Op.StModuleVar, OpReg(cls.reg), OpIndex(Trunc[u32](mp.default_slot)))
        self.Release(cls)
        return
    }
    mp := self.mod_plan else {
        fail GenInternal(pos: n.pos)
    }
    if mp.default_slot < 0 {
        fail GenInternal(pos: n.pos)
    }
    v := try self.Expr(n.a, none)
    try self.E2(ops.Op.StModuleVar, OpReg(v.reg), OpIndex(Trunc[u32](mp.default_slot)))
    self.Release(v)
}

// `import.meta` (ECMA-262 13.3.12.1). Allowed in module top-level and nested module functions (`FlagInModule`).
FnGen.ImportMetaExpr(mut self, dst: ?u32): GenError!Val {
    v := try self.Dest(dst)
    try self.E1(ops.Op.ImportMeta, OpReg(v.reg))
    return v
}

// Dynamic `import(specifier [, options])`, `import.source(...)`, and `import.defer(...)` (ECMA-262 13.3.10).
FnGen.DynamicImportExpr(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    v := try self.Dest(dst)
    spec := try self.ExprTemp(n.a)
    opts := try self.Temp()
    if n.b != 0 {
        _ = try self.Expr(n.b, some(opts))
    } else {
        try self.E1(ops.Op.LdUndef, OpReg(opts))
    }
    phase: i32 = if (n.flags & prism.NodeFlagGetter) != 0 {
        1
    } else if (n.flags & prism.NodeFlagSetter) != 0 {
        2
    } else {
        0
    }
    try self.E4(ops.Op.DynamicImport, OpReg(v.reg), OpReg(spec.reg), OpReg(opts), OpImm(phase))
    self.Free(opts)
    self.Release(spec)
    return v
}
