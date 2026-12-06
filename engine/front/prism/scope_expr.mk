// Why: Implements pass 1 of scope analysis over expressions, destructuring write targets, pattern defaults, and class elements.
// What: `CollectPatternDeclIdents`, `ScopeWalkPatternDefaults`, `ScopeWalkWriteTarget`, `ScopeWalkExpr`, and `ScopeWalkClassElem`.
// How: Records identifier read/write sites (`IdentUseSite`), child body creation sites, direct `eval` calls, and lexical `this`/`arguments`/`new.target`/`super` references.

// Collects all BindingIdent node indexes + `(atom, pos)` inside a pattern.
CollectPatternDeclIdents(br: &BodyRecord, pat_idx: u32, out: mut List[u32]): OutOfMemory!void {
    if pat_idx == 0 || int(pat_idx) >= br.nodes.Len() {
        return
    }
    n := br.nodes[int(pat_idx)]
    match n.kind {
        .BindingIdent {
            try out.Push(pat_idx)
        }
        .AssignPattern | .RestElement {
            try CollectPatternDeclIdents(br, n.a, out)
        }
        .PropertyPattern {
            try CollectPatternDeclIdents(br, n.b, out)
        }
        .ArrayPattern | .ObjectPattern {
            start := int(n.a)
            cnt := int(n.b)
            for k in 0..cnt {
                try CollectPatternDeclIdents(br, br.extra[start + k], out)
            }
        }
        _ {}
    }
}

// Walks pattern default initializers for expression references/writes/inner closures.
ScopeWalkPatternDefaults(
    a: &Arena into sb,
    sb: mut BodyScopeBuilder,
    br: &BodyRecord,
    pat_idx: u32,
    scope_id: u32,
): ParseResultError!void {
    if pat_idx == 0 || int(pat_idx) >= br.nodes.Len() {
        return
    }
    n := br.nodes[int(pat_idx)]
    match n.kind {
        .AssignPattern {
            try ScopeWalkPatternDefaults(a, sb, br, n.a, scope_id)
            try ScopeWalkExpr(a, sb, br, n.b, scope_id)
        }
        .RestElement {
            try ScopeWalkPatternDefaults(a, sb, br, n.a, scope_id)
        }
        .PropertyPattern {
            if (n.flags & NodeFlagComputed) != 0 {
                try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            }
            try ScopeWalkPatternDefaults(a, sb, br, n.b, scope_id)
        }
        .ArrayPattern | .ObjectPattern {
            start := int(n.a)
            cnt := int(n.b)
            for k in 0..cnt {
                try ScopeWalkPatternDefaults(a, sb, br, br.extra[start + k], scope_id)
            }
        }
        _ {}
    }
}

// Walks LHS target of assignment/update/for-in/for-of, recording writes to IdentRefs.
ScopeWalkWriteTarget(
    a: &Arena into sb,
    sb: mut BodyScopeBuilder,
    br: &BodyRecord,
    idx: u32,
    scope_id: u32,
): ParseResultError!void {
    if idx == 0 || int(idx) >= br.nodes.Len() {
        return
    }
    n := br.nodes[int(idx)]
    try sb.Enter(n.pos)
    defer { sb.depth -= 1 }
    match n.kind {
        .IdentRef {
            try sb.uses.Push(IdentUseSite(node_idx: idx, name_atom: n.a, scope_id: scope_id, is_write: true, in_for_head: false, param_index: sb.cur_param, pos: n.pos))
        }
        .ParenExpr | .RestElement {
            try ScopeWalkWriteTarget(a, sb, br, n.a, scope_id)
        }
        .AssignPattern {
            try ScopeWalkWriteTarget(a, sb, br, n.a, scope_id)
            try ScopeWalkExpr(a, sb, br, n.b, scope_id)
        }
        .PropertyPattern {
            if (n.flags & NodeFlagComputed) != 0 {
                try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            }
            try ScopeWalkWriteTarget(a, sb, br, n.b, scope_id)
        }
        .ArrayPattern | .ObjectPattern {
            start := int(n.a)
            cnt := int(n.b)
            for k in 0..cnt {
                try ScopeWalkWriteTarget(a, sb, br, br.extra[start + k], scope_id)
            }
        }
        _ {
            try ScopeWalkExpr(a, sb, br, idx, scope_id)
        }
    }
}

ScopeWalkExpr(
    a: &Arena into sb,
    sb: mut BodyScopeBuilder,
    br: &BodyRecord,
    idx: u32,
    scope_id: u32,
): ParseResultError!void {
    if idx == 0 || int(idx) >= br.nodes.Len() {
        return
    }
    n := br.nodes[int(idx)]
    try sb.Enter(n.pos)
    defer { sb.depth -= 1 }
    match n.kind {
        .IdentRef {
            try sb.uses.Push(IdentUseSite(node_idx: idx, name_atom: n.a, scope_id: scope_id, is_write: false, in_for_head: false, param_index: sb.cur_param, pos: n.pos))
        }
        .FunctionExpr | .ArrowExpr {
            cpath := try sb.SnapshotPath(a)
            try sb.child_creations.Push(ChildBodyCreationSite(
                child_body_id: n.a,
                scope_id: scope_id,
                is_hoisted_fn: false,
                in_init_decl_id: sb.in_init_decl_id,
                param_index: sb.cur_param,
                create_path: cpath,
            ))
        }
        .ClassExpr {
            ex_i := int(n.a)
            name_atom := br.extra[ex_i]
            super_expr := br.extra[ex_i + 1]
            elem_cnt := int(br.extra[ex_i + 2])
            if super_expr != 0 {
                try ScopeWalkExpr(a, sb, br, super_expr, scope_id)
            }
            cls_scope := try sb.PushScope(a, scope_id, ScopeKind.Class, false, ScopeOpener(idx, false))
            if name_atom != NoAtom {
                ep := try sb.SnapshotPath(a)
                _ = try sb.AddDecl(a, cls_scope, name_atom, DeclKind.Class, true, false, false, n.pos, cls_scope, ep)
            }
            for k in 0..elem_cnt {
                el := br.extra[ex_i + 3 + k]
                try ScopeWalkClassElem(a, sb, br, el, cls_scope)
            }
        }
        .ParenExpr | .SpreadExpr | .AwaitExpr | .YieldExpr | .OptChainExpr {
            try ScopeWalkExpr(a, sb, br, n.a, scope_id)
        }
        .UnaryExpr {
            try ScopeWalkExpr(a, sb, br, n.b, scope_id)
        }
        .UpdateExpr {
            try ScopeWalkWriteTarget(a, sb, br, n.b, scope_id)
        }
        .BinaryExpr | .LogicalExpr {
            ex_i := int(n.a)
            try ScopeWalkExpr(a, sb, br, br.extra[ex_i + 1], scope_id)
            try ScopeWalkExpr(a, sb, br, br.extra[ex_i + 2], scope_id)
        }
        .AssignExpr {
            // A compound assignment reads its target too; one use records both.
            ex_i := int(n.a)
            try ScopeWalkWriteTarget(a, sb, br, br.extra[ex_i + 1], scope_id)
            try ScopeWalkExpr(a, sb, br, br.extra[ex_i + 2], scope_id)
        }
        .ConditionalExpr {
            try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            ex_i := int(n.b)
            try ScopeWalkExpr(a, sb, br, br.extra[ex_i], scope_id)
            try ScopeWalkExpr(a, sb, br, br.extra[ex_i + 1], scope_id)
        }
        .SequenceExpr | .ArrayExpr | .ObjectExpr {
            start := int(n.a)
            cnt := int(n.b)
            for k in 0..cnt {
                try ScopeWalkExpr(a, sb, br, br.extra[start + k], scope_id)
            }
        }
        .Property {
            if (n.flags & NodeFlagComputed) != 0 {
                try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            }
            try ScopeWalkExpr(a, sb, br, n.b, scope_id)
        }
        .MethodProperty {
            if (n.flags & NodeFlagComputed) != 0 {
                try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            }
            cpath := try sb.SnapshotPath(a)
            try sb.child_creations.Push(ChildBodyCreationSite(
                child_body_id: n.b,
                scope_id: scope_id,
                is_hoisted_fn: false,
                in_init_decl_id: sb.in_init_decl_id,
                param_index: sb.cur_param,
                create_path: cpath,
            ))
        }
        .TemplateExpr {
            start := int(n.a)
            cnt := int(n.b)
            for k in 0..cnt {
                el := br.extra[start + k]
                if br.nodes[int(el)].kind != NodeKind.TemplateQuasi {
                    try ScopeWalkExpr(a, sb, br, el, scope_id)
                }
            }
        }
        .TaggedTemplateExpr {
            try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            try ScopeWalkExpr(a, sb, br, n.b, scope_id)
        }
        .CallExpr | .NewExpr {
            if n.kind == NodeKind.CallExpr && (n.flags & NodeFlagDirectEval) != 0 {
                sb.MarkScopeExposedToDyn(scope_id, true)
            }
            try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            ex_i := int(n.b)
            cnt := int(br.extra[ex_i])
            for k in 0..cnt {
                try ScopeWalkExpr(a, sb, br, br.extra[ex_i + 1 + k], scope_id)
            }
        }
        .MemberExpr {
            try ScopeWalkExpr(a, sb, br, n.a, scope_id)
        }
        .KeyedMemberExpr {
            try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            try ScopeWalkExpr(a, sb, br, n.b, scope_id)
        }
        .PrivateMemberExpr {
            try ScopeWalkExpr(a, sb, br, n.a, scope_id)
        }
        .DynamicImport {
            try ScopeWalkExpr(a, sb, br, n.a, scope_id)
            if n.b != 0 {
                try ScopeWalkExpr(a, sb, br, n.b, scope_id)
            }
        }
        _ {}
    }
}

ScopeWalkClassElem(
    a: &Arena into sb,
    sb: mut BodyScopeBuilder,
    br: &BodyRecord,
    el_idx: u32,
    cls_scope: u32,
): ParseResultError!void {
    n := br.nodes[int(el_idx)]
    match n.kind {
        .ClassMethod {
            ex_i := int(n.a)
            key_n := br.extra[ex_i]
            body_id := br.extra[ex_i + 1]
            if (n.flags & NodeFlagComputed) != 0 && key_n != 0 {
                try ScopeWalkExpr(a, sb, br, key_n, cls_scope)
            }
            cpath := try sb.SnapshotPath(a)
            try sb.child_creations.Push(ChildBodyCreationSite(
                child_body_id: body_id,
                scope_id: cls_scope,
                is_hoisted_fn: false,
                in_init_decl_id: sb.in_init_decl_id,
                param_index: sb.cur_param,
                create_path: cpath,
            ))
        }
        .ClassField {
            if (n.flags & NodeFlagComputed) != 0 && n.a != 0 {
                try ScopeWalkExpr(a, sb, br, n.a, cls_scope)
            }
            if n.b != 0 {
                cpath := try sb.SnapshotPath(a)
                try sb.child_creations.Push(ChildBodyCreationSite(
                    child_body_id: n.b,
                    scope_id: cls_scope,
                    is_hoisted_fn: false,
                    in_init_decl_id: sb.in_init_decl_id,
                    param_index: sb.cur_param,
                    create_path: cpath,
                ))
            }
        }
        .ClassStaticBlock {
            cpath := try sb.SnapshotPath(a)
            try sb.child_creations.Push(ChildBodyCreationSite(
                child_body_id: n.a,
                scope_id: cls_scope,
                is_hoisted_fn: false,
                in_init_decl_id: sb.in_init_decl_id,
                param_index: sb.cur_param,
                create_path: cpath,
            ))
        }
        _ {}
    }
}
