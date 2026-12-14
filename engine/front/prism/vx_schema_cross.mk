// Cross-file TypeScript type resolution, namespace access, re-export graph traversal,
// and indexed lowering entry points. Zero `unsafe`, bounded by DoS caps.

struct VxVisitEdge {
    scope_idx: int
    export_name_id: u32
}

struct VxResolvedExport {
    scope_idx: int
    decl_name: str
    saw_cycle: bool
}

struct VxScopeTarget {
    scope_idx: int
    saw_cycle: bool
}

// Builds `VxModuleScope` for the root file being parsed from its raw `VxTypeDeclSpan` table.
VxBuildRootScope(
    a: &Arena,
    module_id: str,
    src_bytes: []u8,
    decls: []VxTypeDeclSpan,
    imports: []VxTypeImport,
    reexports: []VxTypeReExport,
): OutOfMemory!VxModuleScope from a {
    var sdecls := List[VxSummaryDecl].New(a)
    for d in decls {
        s := int(d.decl_start)
        e := int(d.decl_end)
        if s < 0 || e < s || e > src_bytes.Len() {
            continue
        }
        body := str.From(src_bytes[s..e]) else { continue }
        try sdecls.Push(VxSummaryDecl(
            name: try a.Dup(d.name),
            is_interface: d.is_interface,
            is_exported: d.is_exported,
            body: try a.Dup(body),
            base_off: d.decl_start,
        ))
    }
    var simps := List[VxTypeImport].New(a)
    for imp in imports {
        try simps.Push(VxTypeImport(
            local_name: try a.Dup(imp.local_name),
            imported_name: try a.Dup(imp.imported_name),
            specifier: try a.Dup(imp.specifier),
            is_namespace: imp.is_namespace,
            pos: imp.pos,
        ))
    }
    var srx := List[VxTypeReExport].New(a)
    for rx in reexports {
        sp_opt: ?str = if sp := rx.specifier { some(try a.Dup(sp)) } else { none }
        try srx.Push(VxTypeReExport(
            exported_name: try a.Dup(rx.exported_name),
            target_name: try a.Dup(rx.target_name),
            specifier: sp_opt,
            is_star: rx.is_star,
            pos: rx.pos,
        ))
    }
    return VxModuleScope(
        module_id: try a.Dup(module_id),
        decls: sdecls.Done()[..],
        imports: simps.Done()[..],
        reexports: srx.Done()[..],
    )
}

VxEvaluator.ScopeModuleId(&self, a: &Arena, scope_idx: int): OutOfMemory!str from a {
    return try a.Dup(self.scopes.Items()[scope_idx].module_id)
}

// Loads (or returns cached) scope index for canonical `target_mod_id`.
VxEvaluator.LoadScopeCached[R: VxTypeResolver](
    mut self,
    a: &Arena into self,
    resolver: mut R,
    target_mod_id: str,
    pos: u32,
): VxspError!?int {
    for i in 0..self.scopes.Len() {
        if target_mod_id.Len() > 0 && self.scopes.Items()[i].module_id == target_mod_id {
            return some(i)
        }
    }
    if self.scopes.Len() >= VxMaxCrossFileModules {
        fail VxspLowerError(pos: pos, reason: "cross-file module count limit exceeded during schema lowering")
    }
    sum_opt := try resolver.LoadTypeSummary(a, target_mod_id)
    sum := sum_opt else {
        return none
    }
    idx := self.scopes.Len()
    try self.scopes.Push(VxModuleScope(
        module_id: try a.Dup(target_mod_id),
        decls: sum.decls,
        imports: sum.imports,
        reexports: sum.reexports,
    ))
    return some(idx)
}

VxEdgeVisited(edges: []VxVisitEdge, scope_idx: int, export_name_id: u32): bool {
    for e in edges {
        if e.scope_idx == scope_idx && e.export_name_id == export_name_id {
            return true
        }
    }
    return false
}

// Finds `name` among declarations of `scope_idx` (optionally requiring `is_exported`).
VxEvaluator.ScopeHasDecl(&self, scope_idx: int, name: str, require_exported: bool): bool {
    decls := self.scopes.Items()[scope_idx].decls
    for d in decls {
        if d.name == name && (!require_exported || d.is_exported) {
            return true
        }
    }
    return false
}

// Finds an import in `scope_idx` by `local_name`, copying strings into `a` so `self` is unborrowed.
VxEvaluator.FindScopeImport(&self, a: &Arena, scope_idx: int, local_name: str): OutOfMemory!?VxTypeImport from a {
    imps := self.scopes.Items()[scope_idx].imports
    for imp in imps {
        if imp.local_name == local_name {
            return some(VxTypeImport(
                local_name: try a.Dup(imp.local_name),
                imported_name: try a.Dup(imp.imported_name),
                specifier: try a.Dup(imp.specifier),
                is_namespace: imp.is_namespace,
                pos: imp.pos,
            ))
        }
    }
    return none
}

// Copies all re-exports of `scope_idx` into `a` so recursive traversal never holds a loan of `self.scopes`.
VxEvaluator.CopyScopeReExports(&self, a: &Arena, scope_idx: int): OutOfMemory![]VxTypeReExport from a {
    rxs := self.scopes.Items()[scope_idx].reexports
    var out := List[VxTypeReExport].New(a)
    for rx in rxs {
        sp_opt: ?str = if sp := rx.specifier { some(try a.Dup(sp)) } else { none }
        try out.Push(VxTypeReExport(
            exported_name: try a.Dup(rx.exported_name),
            target_name: try a.Dup(rx.target_name),
            specifier: sp_opt,
            is_star: rx.is_star,
            pos: rx.pos,
        ))
    }
    return out.Done()[..]
}

// Resolves `export_name` exported by module `scope_idx`, following local re-exports, remote named
// re-exports, and `export [type] * from "..."` barrels with bounded hop cap and cycle detection.
VxEvaluator.ResolveExportInScope[R: VxTypeResolver](
    mut self,
    a: &Arena into self,
    resolver: mut R,
    pos: u32,
    scope_idx: int,
    export_name: str,
    visited: mut List[VxVisitEdge],
    hops: int,
): VxspError!?VxResolvedExport from a {
    if hops > VxMaxReExportHops {
        fail VxspLowerError(pos: pos, reason: "cross-file type re-export chain depth limit exceeded")
    }
    try self.BumpEvalStep(pos)
    exp_id := try self.store.InternStr(a, export_name)
    if VxEdgeVisited(visited.Items(), scope_idx, exp_id) {
        return some(VxResolvedExport(scope_idx: -1, decl_name: "", saw_cycle: true))
    }
    try visited.Push(VxVisitEdge(scope_idx: scope_idx, export_name_id: exp_id))
    defer { _ = visited.Pop() }

    // 1. Directly exported declaration (`export interface` / `export type`).
    if self.ScopeHasDecl(scope_idx, export_name, true) {
        return some(VxResolvedExport(scope_idx: scope_idx, decl_name: try a.Dup(export_name), saw_cycle: false))
    }

    rxs := try self.CopyScopeReExports(a, scope_idx)
    cur_mod := try self.ScopeModuleId(a, scope_idx)

    // 2. Local re-export (`export type { Local as Exported }`, `export default interface Foo`, or re-exported import).
    for rx in rxs {
        if rx.specifier.IsNone() && !rx.is_star && rx.exported_name == export_name {
            if self.ScopeHasDecl(scope_idx, rx.target_name, false) {
                return some(VxResolvedExport(scope_idx: scope_idx, decl_name: try a.Dup(rx.target_name), saw_cycle: false))
            }
            if imp := try self.FindScopeImport(a, scope_idx, rx.target_name) {
                if imp.is_namespace {
                    fail VxspLowerError(pos: pos, reason: "namespace import cannot be evaluated directly as a schema type")
                }
                next_mod := (try resolver.ResolveModuleId(a, cur_mod, imp.specifier)) else {
                    return none
                }
                next_scope := (try self.LoadScopeCached(a, resolver, next_mod, pos)) else {
                    return none
                }
                if res := try self.ResolveExportInScope(a, resolver, pos, next_scope, imp.imported_name, visited, hops + 1) {
                    if res.saw_cycle {
                        fail VxspLowerError(pos: pos, reason: "cyclic cross-file type re-export detected")
                    }
                    return some(res)
                }
                return none
            }
        }
    }

    // 3. Direct remote named re-export (`export type { A as B } from "./inner.ts"`).
    for rx in rxs {
        if sp := rx.specifier {
            if !rx.is_star && rx.exported_name == export_name {
                next_mod := (try resolver.ResolveModuleId(a, cur_mod, sp)) else {
                    return none
                }
                next_scope := (try self.LoadScopeCached(a, resolver, next_mod, pos)) else {
                    return none
                }
                if res := try self.ResolveExportInScope(a, resolver, pos, next_scope, rx.target_name, visited, hops + 1) {
                    if res.saw_cycle {
                        fail VxspLowerError(pos: pos, reason: "cyclic cross-file type re-export detected")
                    }
                    return some(res)
                }
                return none
            }
        }
    }

    // 4. Star re-exports (`export type * from "./inner.ts"`), excluding `"default"` per ESM spec.
    //    Scan all branches so diamond re-exports of the identical declaration succeed while distinct
    //    definitions fail closed as ambiguous.
    var saw_star_cycle := false
    var found: ?VxResolvedExport = none
    if export_name != "default" {
        for rx in rxs {
            if sp := rx.specifier {
                if rx.is_star && rx.exported_name.Len() == 0 {
                    next_mod := (try resolver.ResolveModuleId(a, cur_mod, sp)) else {
                        continue
                    }
                    next_scope := (try self.LoadScopeCached(a, resolver, next_mod, pos)) else {
                        continue
                    }
                    if res := try self.ResolveExportInScope(a, resolver, pos, next_scope, export_name, visited, hops + 1) {
                        if res.saw_cycle {
                            saw_star_cycle = true
                            continue
                        }
                        if prev := found {
                            if prev.scope_idx != res.scope_idx || prev.decl_name != res.decl_name {
                                fail VxspLowerError(pos: pos, reason: "ambiguous cross-file star re-export of type")
                            }
                        } else {
                            found = some(res)
                        }
                    }
                }
            }
        }
    }
    if hit := found {
        return some(hit)
    }
    if saw_star_cycle {
        return some(VxResolvedExport(scope_idx: -1, decl_name: "", saw_cycle: true))
    }
    return none
}

// Resolves a named namespace export (`export type * as Ns from "./sub.ts"`) from `scope_idx`.
VxEvaluator.ResolveNamespaceExport[R: VxTypeResolver](
    mut self,
    a: &Arena into self,
    resolver: mut R,
    pos: u32,
    scope_idx: int,
    ns_name: str,
    visited: mut List[VxVisitEdge],
    hops: int,
): VxspError!?VxScopeTarget {
    if hops > VxMaxReExportHops {
        fail VxspLowerError(pos: pos, reason: "cross-file namespace re-export chain depth limit exceeded")
    }
    try self.BumpEvalStep(pos)
    ns_id := try self.store.InternStr(a, ns_name)
    if VxEdgeVisited(visited.Items(), scope_idx, ns_id) {
        return some(VxScopeTarget(scope_idx: -1, saw_cycle: true))
    }
    try visited.Push(VxVisitEdge(scope_idx: scope_idx, export_name_id: ns_id))
    defer { _ = visited.Pop() }

    rxs := try self.CopyScopeReExports(a, scope_idx)
    cur_mod := try self.ScopeModuleId(a, scope_idx)

    for rx in rxs {
        if sp := rx.specifier {
            if rx.is_star && rx.exported_name == ns_name {
                next_mod := (try resolver.ResolveModuleId(a, cur_mod, sp)) else { return none }
                next_scope := (try self.LoadScopeCached(a, resolver, next_mod, pos)) else { return none }
                return some(VxScopeTarget(scope_idx: next_scope, saw_cycle: false))
            }
            if !rx.is_star && rx.exported_name == ns_name {
                next_mod := (try resolver.ResolveModuleId(a, cur_mod, sp)) else { return none }
                next_scope := (try self.LoadScopeCached(a, resolver, next_mod, pos)) else { return none }
                return try self.ResolveNamespaceExport(a, resolver, pos, next_scope, rx.target_name, visited, hops + 1)
            }
        } else if !rx.is_star && rx.exported_name == ns_name {
            if imp := try self.FindScopeImport(a, scope_idx, rx.target_name) {
                next_mod := (try resolver.ResolveModuleId(a, cur_mod, imp.specifier)) else { return none }
                next_scope := (try self.LoadScopeCached(a, resolver, next_mod, pos)) else { return none }
                if imp.is_namespace {
                    return some(VxScopeTarget(scope_idx: next_scope, saw_cycle: false))
                }
                return try self.ResolveNamespaceExport(a, resolver, pos, next_scope, imp.imported_name, visited, hops + 1)
            }
        }
    }
    // Bare star re-export traversal (`export type * from "./ns_barrel.ts"`) with diamond/ambiguity check.
    var saw_star_cycle := false
    var found: ?VxScopeTarget = none
    if ns_name != "default" {
        for rx in rxs {
            if sp := rx.specifier {
                if rx.is_star && rx.exported_name.Len() == 0 {
                    next_mod := (try resolver.ResolveModuleId(a, cur_mod, sp)) else { continue }
                    next_scope := (try self.LoadScopeCached(a, resolver, next_mod, pos)) else { continue }
                    if res := try self.ResolveNamespaceExport(a, resolver, pos, next_scope, ns_name, visited, hops + 1) {
                        if res.saw_cycle {
                            saw_star_cycle = true
                            continue
                        }
                        if prev := found {
                            if prev.scope_idx != res.scope_idx {
                                fail VxspLowerError(pos: pos, reason: "ambiguous cross-file star re-export of namespace")
                            }
                        } else {
                            found = some(res)
                        }
                    }
                }
            }
        }
    }
    if hit := found {
        return some(hit)
    }
    if saw_star_cycle {
        return some(VxScopeTarget(scope_idx: -1, saw_cycle: true))
    }
    return none
}

// Evaluates a qualified namespace type reference (`Dto.CreateOrder` or `Dto.Sub.CreateOrder`).
VxEvaluator.EvalQualifiedTypeRef[R: VxTypeResolver](
    mut self,
    ctx: VxEvalCtx into self,
    resolver: mut R,
    pos: u32,
    parts: []str,
    args: []u32,
    depth: int,
): VxspError!u32 {
    if parts.Len() < 2 {
        fail VxspLowerError(pos: pos, reason: "invalid qualified type reference")
    }
    imp := (try self.FindScopeImport(ctx.a, ctx.scope_idx, parts[0])) else {
        fail VxspLowerError(pos: pos, reason: "unresolved qualified namespace type reference")
    }
    // Support `import type * as Ag from "velox/types"; schema<Ag.Uuid>()`.
    if imp.is_namespace && parts.Len() == 2 && imp.specifier == "velox/types" {
        if built := try self.TryEvalVxRefinement(ctx.a, pos, parts[1], args) {
            return built
        }
    }
    cur_mod := try self.ScopeModuleId(ctx.a, ctx.scope_idx)
    first_mod := (try resolver.ResolveModuleId(ctx.a, cur_mod, imp.specifier)) else {
        fail VxspLowerError(pos: pos, reason: "unresolved cross-file module in qualified type reference")
    }
    var cur_scope := (try self.LoadScopeCached(ctx.a, resolver, first_mod, pos)) else {
        fail VxspLowerError(pos: pos, reason: "unresolved cross-file module summary in qualified type reference")
    }
    if !imp.is_namespace {
        var nv := List[VxVisitEdge].New(ctx.a)
        tgt := (try self.ResolveNamespaceExport(ctx.a, resolver, pos, cur_scope, imp.imported_name, mut nv, 0)) else {
            fail VxspLowerError(pos: pos, reason: "unresolved namespace binding in qualified type reference")
        }
        if tgt.saw_cycle {
            fail VxspLowerError(pos: pos, reason: "cyclic cross-file namespace re-export detected")
        }
        cur_scope = tgt.scope_idx
    }
    // Follow any intermediate namespace segments (`Dto.Sub.CreateOrder`).
    for pi in 1..parts.Len() - 1 {
        var nv := List[VxVisitEdge].New(ctx.a)
        tgt := (try self.ResolveNamespaceExport(ctx.a, resolver, pos, cur_scope, parts[pi], mut nv, 0)) else {
            fail VxspLowerError(pos: pos, reason: "unresolved nested namespace in qualified type reference")
        }
        if tgt.saw_cycle {
            fail VxspLowerError(pos: pos, reason: "cyclic cross-file namespace re-export detected")
        }
        cur_scope = tgt.scope_idx
    }
    member := parts[parts.Len() - 1]
    var visited := List[VxVisitEdge].New(ctx.a)
    resolved := (try self.ResolveExportInScope(ctx.a, resolver, pos, cur_scope, member, mut visited, 0)) else {
        fail VxspLowerError(pos: pos, reason: "unresolved exported type member on imported namespace")
    }
    if resolved.saw_cycle {
        fail VxspLowerError(pos: pos, reason: "cyclic cross-file type re-export detected")
    }
    child_ctx := VxEvalCtx(a: ctx.a, scope_idx: resolved.scope_idx)
    return try self.EvalCrossDecl(ctx.scope_idx, child_ctx, resolver, pos, resolved.decl_name, args, depth + 1)
}

// Evaluates declaration `name` of `child`'s scope, reached from scope `from_scope` by the reference at `pos`. Positions
// inside another module's declarations are offsets into that module, so an error raised there is reported, once it
// leaves for the root module (scope 0), at `pos`: the root's reference that led to it.
VxEvaluator.EvalCrossDecl[R: VxTypeResolver](
    mut self,
    from_scope: int,
    child: VxEvalCtx into self,
    resolver: mut R,
    pos: u32,
    name: str,
    args: []u32,
    depth: int,
): VxspError!u32 {
    if from_scope != 0 || child.scope_idx == 0 {
        return try self.EvalLocalDecl(child, resolver, pos, name, args, depth)
    }
    return self.EvalLocalDecl(child, resolver, pos, name, args, depth) else err {
        match err {
            VxspLowerError(pos: _, reason) { fail VxspLowerError(pos: pos, reason: reason) }
            LexError(kind, pos: _) { fail LexError(kind: kind, pos: pos) }
            ParseError(kind, pos: _, phase) { fail ParseError(kind: kind, pos: pos, phase: phase) }
            _ { fail err }
        }
    }
}

// Attempts to resolve `name` via `ctx.scope_idx`'s imports when not declared locally in `ctx.scope_idx`.
VxEvaluator.EvalImportedDecl[R: VxTypeResolver](
    mut self,
    ctx: VxEvalCtx into self,
    resolver: mut R,
    pos: u32,
    name: str,
    args: []u32,
    depth: int,
): VxspError!u32 {
    imp := (try self.FindScopeImport(ctx.a, ctx.scope_idx, name)) else {
        fail VxspLowerError(pos: pos, reason: "unresolved type reference in Velox schema lowering")
    }
    if imp.is_namespace {
        fail VxspLowerError(pos: pos, reason: "namespace import requires qualified member access (e.g. 'Dto.CreateOrder')")
    }
    // Aliased built-in refinement from `"velox/types"` (e.g. `import type { Uuid as OrderId } from "velox/types"`).
    if imp.specifier == "velox/types" {
        if built := try self.TryEvalVxRefinement(ctx.a, pos, imp.imported_name, args) {
            return built
        }
    }
    cur_mod := try self.ScopeModuleId(ctx.a, ctx.scope_idx)
    target_mod := (try resolver.ResolveModuleId(ctx.a, cur_mod, imp.specifier)) else {
        fail VxspLowerError(pos: pos, reason: "unresolved cross-file module in import type")
    }
    target_scope := (try self.LoadScopeCached(ctx.a, resolver, target_mod, pos)) else {
        fail VxspLowerError(pos: pos, reason: "unresolved cross-file module summary for imported type")
    }
    var visited := List[VxVisitEdge].New(ctx.a)
    resolved := (try self.ResolveExportInScope(ctx.a, resolver, pos, target_scope, imp.imported_name, mut visited, 0)) else {
        fail VxspLowerError(pos: pos, reason: "unresolved exported type symbol in imported module")
    }
    if resolved.saw_cycle {
        fail VxspLowerError(pos: pos, reason: "cyclic cross-file type re-export detected")
    }
    child_ctx := VxEvalCtx(a: ctx.a, scope_idx: resolved.scope_idx)
    return try self.EvalCrossDecl(ctx.scope_idx, child_ctx, resolver, pos, resolved.decl_name, args, depth + 1)
}

VxLowerSpanToBytesWithResolver[R: VxTypeResolver](
    a: &Arena,
    module_id: str,
    src_bytes: []u8,
    decls: []VxTypeDeclSpan,
    imports: []VxTypeImport,
    reexports: []VxTypeReExport,
    type_slice: []u8,
    type_pos: u32,
    resolver: mut R,
): VxspError!(bytes: []u8, name: str) from a {
    var sub := try a.Sub()
    defer sub.Free()
    root_scope := try VxBuildRootScope(&sub, module_id, src_bytes, decls, imports, reexports)
    var ev := try VxEvaluator.NewWithRoot(&sub, root_scope)
    ctx := VxEvalCtx(a: &sub, scope_idx: 0)
    root_val := try ev.EvalSlice(ctx, resolver, type_slice, type_pos, 0)
    sub_name := try VxInferSchemaName(&sub, type_slice)
    var plan := VxShapePlan.New(&sub, sub_name)
    plan.root_idx = try VxEmitNode(&sub, &ev.store, root_val, mut plan, type_pos, 0)
    var out := List[u8].New(a)
    try plan.Encode(mut out)
    out_name := try VxInferSchemaName(a, type_slice)
    return (bytes: out.Done()[..], name: out_name)
}

/// Lowers TypeScript type expression `type_expr` (against declarations and `import type` bindings in
/// `ts_source`, resolving cross-file types via `index` relative to `source_name`) into deterministic
/// `"VXSP"` v1 binary bytes.
export LowerTsSchemaToVxspWithIndex(
    a: &Arena,
    source_name: str,
    ts_source: str,
    type_expr: str,
    index: &VxTypeSummaryIndex,
): VxspError![]u8 from a {
    var sub := try a.Sub()
    defer sub.Free()
    norm_name := try VxNormalizeModPath(&sub, source_name)
    psrc := try Source.FromStr(&sub, norm_name, ts_source, SourceKind.TypeScriptModule, ParseGoal.ModuleGoal)
    var opts := ParseOptions.Default()
    opts.velox_schema_lowering = true
    opts.vx_module_id = norm_name
    var p := try Parser.New(&sub, psrc, opts)
    span_idx := try p.ParseBodyStatements(true, true, true)
    try p.EndBody(0, span_idx, psrc.Len())
    var res_adapter := VxIndexResolver.New(index)
    res := try VxLowerSpanToBytesWithResolver(
        a,
        norm_name,
        p.src.bytes,
        p.vx_type_decls.Items(),
        p.vx_type_imports.Items(),
        p.vx_type_reexports.Items(),
        type_expr.AsBytes(),
        0,
        mut res_adapter,
    )
    return res.bytes
}
