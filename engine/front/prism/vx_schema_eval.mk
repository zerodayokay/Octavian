// Velox Phase-A/B declaration resolution, intersection/union algebra, VXSP emission, and public API.

VxEvaluator.BindDeclTypeParams[R: VxTypeResolver](
    mut self,
    ctx: VxEvalCtx into self,
    resolver: mut R,
    cur: mut VxTypeCursor,
    args: []u32,
    depth: int,
): VxspError!int {
    saved := self.bindings.Len()
    if cur.cur.kind != TokenKind.Lt {
        if args.Len() != 0 {
            fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "type arguments supplied to non-generic declaration")
        }
        return saved
    }
    _ = try cur.Advance() // '<'
    var param_idx := 0
    for {
        for (cur.cur.kind == TokenKind.KwIn || cur.cur.kind == TokenKind.KwConst || cur.IsContextual(cur.cur, "out")) {
            _ = try cur.Advance()
        }
        ptok := try cur.Expect(TokenKind.Ident)
        pname := try cur.CookIdentName(ptok)
        pname_id := try self.store.InternStr(ctx.a, pname)
        if cur.cur.kind == TokenKind.KwExtends {
            _ = try cur.Advance()
            _ = try VxSkipDeclType(cur, depth + 1)
        }
        var bound_val: u32 = VxNoValIdx
        if cur.cur.kind == TokenKind.Eq {
            _ = try cur.Advance()
            if param_idx < args.Len() {
                _ = try VxSkipDeclType(cur, depth + 1)
                bound_val = args[param_idx]
            } else {
                bound_val = try self.EvalType(ctx, resolver, cur, true, depth + 1)
            }
        } else if param_idx < args.Len() {
            bound_val = args[param_idx]
        } else {
            fail VxspLowerError(pos: cur.AbsPos(ptok), reason: "missing required generic type argument")
        }
        try self.bindings.Push(VxTypeBinding(name_id: pname_id, val_idx: bound_val))
        param_idx += 1
        if cur.cur.kind != TokenKind.Comma {
            break
        }
        _ = try cur.Advance()
        if cur.AtGt() {
            break
        }
    }
    try cur.ExpectGt()
    if args.Len() > param_idx {
        fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "too many generic type arguments")
    }
    return saved
}

VxSkipDeclType(cur: mut VxTypeCursor, depth: int): VxspError!void {
    if depth >= VxMaxTypeEvalDepth {
        fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "type nesting depth limit exceeded")
    }
    var angle := 0
    var paren := 0
    var brace := 0
    var brack := 0
    for cur.cur.kind != TokenKind.Eof {
        k := cur.cur.kind
        if angle == 0 && paren == 0 && brace == 0 && brack == 0 {
            if k == TokenKind.Comma || k == TokenKind.Eq || cur.AtGt() {
                return
            }
        }
        match k {
            .Lt {
                angle += 1
                _ = try cur.Advance()
            }
            .Gt | .GtGt | .GtGtGt | .GtEq | .GtGtEq | .GtGtGtEq {
                if angle > 0 {
                    angle -= 1
                    try cur.ExpectGt()
                } else {
                    _ = try cur.Advance()
                }
            }
            .LParen {
                paren += 1
                _ = try cur.Advance()
            }
            .RParen {
                if paren > 0 { paren -= 1 }
                _ = try cur.Advance()
            }
            .LBrace {
                brace += 1
                _ = try cur.Advance()
            }
            .RBrace {
                if brace > 0 { brace -= 1 }
                _ = try cur.Advance()
            }
            .LBracket {
                brack += 1
                _ = try cur.Advance()
            }
            .RBracket {
                if brack > 0 { brack -= 1 }
                _ = try cur.Advance()
            }
            _ { _ = try cur.Advance() }
        }
    }
}

struct VxCopiedDecl {
    body_bytes: []u8
    base_off: u32
}

VxEvaluator.EvalLocalDecl[R: VxTypeResolver](
    mut self,
    ctx: VxEvalCtx into self,
    resolver: mut R,
    pos: u32,
    name: str,
    args: []u32,
    depth: int,
): VxspError!u32 {
    if depth >= VxMaxTypeEvalDepth {
        fail VxspLowerError(pos: pos, reason: "type evaluation nesting depth limit exceeded")
    }
    try self.BumpEvalStep(pos)
    name_id := try self.store.InternStr(ctx.a, name)
    if self.IsResolving(ctx.scope_idx, name_id) {
        fail VxspLowerError(pos: pos, reason: "cyclic type reference is not supported in Velox schema lowering")
    }
    var alias_found := false
    var alias_decl := VxCopiedDecl(body_bytes: &VxEmptyBytesArr, base_off: 0)
    var iface_decls := List[VxCopiedDecl].New(ctx.a)
    decls := self.scopes.Items()[ctx.scope_idx].decls
    for i in 0..decls.Len() {
        d := decls[i]
        if d.name == name {
            bc := try CopyBytesToArena(ctx.a, d.body.AsBytes())
            cd := VxCopiedDecl(body_bytes: bc, base_off: d.base_off)
            if d.is_interface {
                try iface_decls.Push(cd)
            } else {
                alias_found = true
                alias_decl = cd
            }
        }
    }
    if !alias_found && iface_decls.Len() == 0 {
        return try self.EvalImportedDecl(ctx, resolver, pos, name, args, depth)
    }
    try self.resolving.Push(VxResolvingKey(scope_idx: ctx.scope_idx, name_id: name_id))
    defer { _ = self.resolving.Pop() }

    if alias_found {
        var cur := try VxTypeCursor.New(ctx.a, alias_decl.body_bytes, alias_decl.base_off)
        _ = try cur.Expect(TokenKind.Ident) // name
        prev_base := self.bindings_base
        self.bindings_base = self.bindings.Len()
        defer { self.bindings_base = prev_base }
        saved := try self.BindDeclTypeParams(ctx, resolver, mut cur, args, depth)
        defer self.bindings.Truncate(saved)
        _ = try cur.Expect(TokenKind.Eq)
        return try self.EvalType(ctx, resolver, mut cur, true, depth + 1)
    }

    var merged := List[VxValField].New(ctx.a)
    for cd in iface_decls.Items() {
        var cur := try VxTypeCursor.New(ctx.a, cd.body_bytes, cd.base_off)
        _ = try cur.Expect(TokenKind.Ident) // name
        prev_base := self.bindings_base
        self.bindings_base = self.bindings.Len()
        defer { self.bindings_base = prev_base }
        saved := try self.BindDeclTypeParams(ctx, resolver, mut cur, args, depth)
        defer self.bindings.Truncate(saved)
        if cur.cur.kind == TokenKind.KwExtends {
            _ = try cur.Advance()
            for {
                bpos := cur.AbsPos(cur.cur)
                base_idx := try self.EvalTypeRef(ctx, resolver, mut cur, depth + 1)
                bv := self.store.Get(base_idx)
                if bv.kind != VxValKind.Object {
                    fail VxspLowerError(pos: bpos, reason: "interface 'extends' base must resolve to an object type")
                }
                bf0 := Cast[int](bv.list_start)
                bfn := Cast[int](bv.list_len)
                for k in 0..bfn {
                    try VxUpsertField(mut merged, self.store.val_fields.Items()[bf0 + k])
                }
                if cur.cur.kind != TokenKind.Comma {
                    break
                }
                _ = try cur.Advance()
            }
        }
        try self.ParseObjectBodyInto(ctx, resolver, mut cur, mut merged, depth + 1)
    }
    return try self.MakeSortedObject(ctx.a, merged.Items(), false)
}

VxIsStringTag(t: VxPlanTag): bool {
    return match t {
        .Str | .Uuid | .Email | .IsoDate | .Url | .RegexStr { true }
        _ { false }
    }
}

VxEvaluator.CombineIntersection(mut self, ctx: &VxEvalCtx, pos: u32, raw_parts: []u32): VxspError!u32 {
    var parts := List[u32].New(ctx.a)
    for idx in raw_parts {
        v := self.store.Get(idx)
        if v.kind != VxValKind.BrandMarker {
            try parts.Push(idx)
        }
    }
    if parts.Len() == 0 {
        fail VxspLowerError(pos: pos, reason: "empty phantom brand intersection")
    }
    if parts.Len() == 1 {
        return parts.Items()[0]
    }
    items := parts.Items()

    // Case 1: All objects -> flatten merged object.
    var all_obj := true
    for idx in items {
        if self.store.Get(idx).kind != VxValKind.Object {
            all_obj = false
            break
        }
    }
    if all_obj {
        var merged := List[VxValField].New(ctx.a)
        var strict := false
        for idx in items {
            ov := self.store.Get(idx)
            if ov.reject_unknown { strict = true }
            f0 := Cast[int](ov.list_start)
            fn_len := Cast[int](ov.list_len)
            for k in 0..fn_len {
                try VxUpsertField(mut merged, self.store.val_fields.Items()[f0 + k])
            }
        }
        return try self.MakeSortedObject(ctx.a, merged.Items(), strict)
    }

    // Case 2: Array + MinLen/MaxLen refinements.
    var arr_idx: u32 = VxNoValIdx
    var all_arr_compat := true
    for idx in items {
        v := self.store.Get(idx)
        if v.kind == VxValKind.Array {
            if arr_idx != VxNoValIdx {
                all_arr_compat = false
                break
            }
            arr_idx = idx
        } else if !(v.kind == VxValKind.Primitive && v.is_len_refinement) {
            all_arr_compat = false
            break
        }
    }
    if all_arr_compat && arr_idx != VxNoValIdx {
        var av := self.store.Get(arr_idx)
        for idx in items {
            if idx == arr_idx { continue }
            rv := self.store.Get(idx)
            try VxMergeLenBounds(pos, mut av, &rv)
        }
        return try self.store.Add(av)
    }

    // Case 3: Primitive + refinement intersections (string/format/regex, bytes, int/float ranges).
    var acc := self.store.Get(items[0])
    if acc.kind != VxValKind.Primitive {
        fail VxspLowerError(pos: pos, reason: "incompatible type intersection in Phase-A schema lowering")
    }
    for i in 1..items.Len() {
        rhs := self.store.Get(items[i])
        if rhs.kind != VxValKind.Primitive {
            fail VxspLowerError(pos: pos, reason: "incompatible type intersection in Phase-A schema lowering")
        }
        try VxMergePrimitive(pos, mut acc, &rhs)
    }
    return try self.store.Add(acc)
}

VxMergeLenBounds(pos: u32, dst: mut VxVal, rhs: &VxVal): VxspError!void {
    if (rhs.flags & VxConstraintHasMinLen) != 0 {
        if (dst.flags & VxConstraintHasMinLen) == 0 || rhs.min_len > dst.min_len {
            dst.min_len = rhs.min_len
        }
        dst.flags = dst.flags | VxConstraintHasMinLen
    }
    if (rhs.flags & VxConstraintHasMaxLen) != 0 {
        if (dst.flags & VxConstraintHasMaxLen) == 0 || rhs.max_len < dst.max_len {
            dst.max_len = rhs.max_len
        }
        dst.flags = dst.flags | VxConstraintHasMaxLen
    }
    if (dst.flags & VxConstraintHasMinLen) != 0 && (dst.flags & VxConstraintHasMaxLen) != 0 && dst.min_len > dst.max_len {
        fail VxspLowerError(pos: pos, reason: "unsatisfiable MinLen > MaxLen constraint")
    }
}

VxMergeByteBounds(pos: u32, dst: mut VxVal, rhs: &VxVal): VxspError!void {
    if (rhs.flags & VxConstraintHasMinBytes) != 0 {
        if (dst.flags & VxConstraintHasMinBytes) == 0 || rhs.min_bytes > dst.min_bytes {
            dst.min_bytes = rhs.min_bytes
        }
        dst.flags = dst.flags | VxConstraintHasMinBytes
    }
    if (rhs.flags & VxConstraintHasMaxBytes) != 0 {
        if (dst.flags & VxConstraintHasMaxBytes) == 0 || rhs.max_bytes < dst.max_bytes {
            dst.max_bytes = rhs.max_bytes
        }
        dst.flags = dst.flags | VxConstraintHasMaxBytes
    }
    if (dst.flags & VxConstraintHasMinBytes) != 0 && (dst.flags & VxConstraintHasMaxBytes) != 0 && dst.min_bytes > dst.max_bytes {
        fail VxspLowerError(pos: pos, reason: "unsatisfiable MinBytes > MaxBytes constraint")
    }
}

VxMergePrimitive(pos: u32, acc: mut VxVal, rhs: &VxVal): VxspError!void {
    // Bytes + MinBytes/MaxBytes
    if (acc.tag == VxPlanTag.Bytes && (rhs.tag == VxPlanTag.Bytes || rhs.is_bytes_refinement)) ||
        (rhs.tag == VxPlanTag.Bytes && acc.is_bytes_refinement) {
        acc.tag = VxPlanTag.Bytes
        acc.is_bytes_refinement = false
        try VxMergeByteBounds(pos, acc, rhs)
        return
    }
    // String / format / RegexStr + string refinements
    if VxIsStringTag(acc.tag) && VxIsStringTag(rhs.tag) {
        if acc.tag == VxPlanTag.Str {
            acc.tag = rhs.tag
            if rhs.tag == VxPlanTag.RegexStr {
                acc.str_id = rhs.str_id
            }
        } else if rhs.tag != VxPlanTag.Str && rhs.tag != acc.tag {
            fail VxspLowerError(pos: pos, reason: "conflicting string format refinements in intersection")
        } else if acc.tag == VxPlanTag.RegexStr && rhs.tag == VxPlanTag.RegexStr && acc.str_id != rhs.str_id {
            fail VxspLowerError(pos: pos, reason: "conflicting Pattern<Rx> refinements in intersection")
        }
        acc.is_len_refinement = acc.is_len_refinement && rhs.is_len_refinement
        acc.is_bytes_refinement = acc.is_bytes_refinement && rhs.is_bytes_refinement
        try VxMergeLenBounds(pos, acc, rhs)
        try VxMergeByteBounds(pos, acc, rhs)
        return
    }
    // Numeric family (`F64` / `I64` + `Int` / `IntRange` / `FloatRange`)
    if (acc.tag == VxPlanTag.I64 || acc.tag == VxPlanTag.F64) && (rhs.tag == VxPlanTag.I64 || rhs.tag == VxPlanTag.F64) {
        if rhs.tag == VxPlanTag.I64 {
            acc.tag = VxPlanTag.I64
        }
        if (rhs.flags & VxConstraintHasMinI64) != 0 {
            if (acc.flags & VxConstraintHasMinI64) == 0 || rhs.min_i64 > acc.min_i64 { acc.min_i64 = rhs.min_i64 }
            acc.flags = acc.flags | VxConstraintHasMinI64
        }
        if (rhs.flags & VxConstraintHasMaxI64) != 0 {
            if (acc.flags & VxConstraintHasMaxI64) == 0 || rhs.max_i64 < acc.max_i64 { acc.max_i64 = rhs.max_i64 }
            acc.flags = acc.flags | VxConstraintHasMaxI64
        }
        if (acc.flags & VxConstraintHasMinI64) != 0 && (acc.flags & VxConstraintHasMaxI64) != 0 && acc.min_i64 > acc.max_i64 {
            fail VxspLowerError(pos: pos, reason: "unsatisfiable IntRange bounds in intersection")
        }
        if (rhs.flags & VxConstraintHasMinF64) != 0 {
            if (acc.flags & VxConstraintHasMinF64) == 0 || rhs.min_f64 > acc.min_f64 { acc.min_f64 = rhs.min_f64 }
            acc.flags = acc.flags | VxConstraintHasMinF64
        }
        if (rhs.flags & VxConstraintHasMaxF64) != 0 {
            if (acc.flags & VxConstraintHasMaxF64) == 0 || rhs.max_f64 < acc.max_f64 { acc.max_f64 = rhs.max_f64 }
            acc.flags = acc.flags | VxConstraintHasMaxF64
        }
        if (acc.flags & VxConstraintHasMinF64) != 0 && (acc.flags & VxConstraintHasMaxF64) != 0 && acc.min_f64 > acc.max_f64 {
            fail VxspLowerError(pos: pos, reason: "unsatisfiable FloatRange bounds in intersection")
        }
        return
    }
    if acc.tag == rhs.tag {
        return
    }
    fail VxspLowerError(pos: pos, reason: "incompatible primitive types in intersection")
}

VxEvaluator.CombineUnion(mut self, ctx: &VxEvalCtx, pos: u32, parts: []u32): VxspError!u32 {
    var has_null := false
    var has_undef := false
    var rest := List[u32].New(ctx.a)
    for idx in parts {
        v := self.store.Get(idx)
        v_kind := v.kind
        v_tag := v.tag
        v_child := v.child_idx
        v_start := Cast[int](v.list_start)
        v_len := Cast[int](v.list_len)
        match v_kind {
            .Primitive {
                if v_tag == VxPlanTag.Null {
                    has_null = true
                } else {
                    try rest.Push(idx)
                }
            }
            .Undefined {
                has_undef = true
            }
            .Nullable {
                has_null = true
                try rest.Push(v_child)
            }
            .Optional {
                has_undef = true
                try rest.Push(v_child)
            }
            .DiscrimUnion {
                for k in 0..v_len {
                    try rest.Push(self.store.arms.Items()[v_start + k].obj_val_idx)
                }
            }
            _ {
                try rest.Push(idx)
            }
        }
    }
    var core: u32 = 0
    if rest.Len() == 0 {
        if !has_null {
            fail VxspLowerError(pos: pos, reason: "'undefined' alone is not a valid JSON schema type")
        }
        core = try self.store.Add(VxVal.Prim(VxPlanTag.Null))
        has_null = false
    } else if rest.Len() == 1 {
        core = rest.Items()[0]
    } else {
        core = try self.CombineMultiUnion(ctx, pos, rest.Items())
    }
    if has_null {
        var n := VxVal.OfKind(VxValKind.Nullable)
        n.child_idx = core
        core = try self.store.Add(n)
    }
    if has_undef {
        var o := VxVal.OfKind(VxValKind.Optional)
        o.child_idx = core
        core = try self.store.Add(o)
    }
    return core
}

VxEvaluator.SingleStrIdOf(&self, val_idx: u32): ?u32 {
    v := self.store.Get(val_idx)
    if v.kind == VxValKind.StrLit {
        return some(v.str_id)
    }
    if v.kind == VxValKind.EnumStr && v.list_len == 1 {
        return some(self.store.strs.Items()[Cast[int](v.list_start)])
    }
    return none
}

VxEvaluator.CombineMultiUnion(mut self, ctx: &VxEvalCtx, pos: u32, arms: []u32): VxspError!u32 {
    // 1. Check string-literal union -> sorted deduplicated `EnumStr`.
    var all_str := true
    for idx in arms {
        k := self.store.Get(idx).kind
        if k != VxValKind.StrLit && k != VxValKind.EnumStr {
            all_str = false
            break
        }
    }
    if all_str {
        var vals := List[u32].New(ctx.a)
        for idx in arms {
            try self.CollectKeyIds(pos, idx, mut vals)
        }
        raw := vals.Items()
        n := raw.Len()
        order := try ctx.a.Slice[int](n)
        for i in 0..n { order[i] = i }
        for i in 1..n {
            c := order[i]
            cid := raw[c]
            var j := i
            for j > 0 && self.store.CompareIds(raw[order[j - 1]], cid) > 0 {
                order[j] = order[j - 1]
                j -= 1
            }
            order[j] = c
        }
        start := Trunc[u32](Cast[u64](self.store.strs.Len()))
        var emitted: u32 = 0
        for i in 0..n {
            sid := raw[order[i]]
            if emitted == 0 || self.store.strs.Items()[Cast[int](start +% emitted -% 1)] != sid {
                try self.store.strs.Push(sid)
                emitted = emitted +% 1
            }
        }
        var en := VxVal.OfKind(VxValKind.EnumStr)
        en.list_start = start
        en.list_len = emitted
        return try self.store.Add(en)
    }

    // 2. Check discriminated object union: every arm is an Object with a unique single-string-literal discriminator key.
    for idx in arms {
        if self.store.Get(idx).kind != VxValKind.Object {
            fail VxspLowerError(pos: pos, reason: "union must be string literals, T | null, or a discriminated object union")
        }
    }
    arm0 := self.store.Get(arms[0])
    f0_start := Cast[int](arm0.list_start)
    f0_len := Cast[int](arm0.list_len)
    var discrim_key_id: u32 = VxNoStrIdx
    var discrim_count := 0
    for fi in 0..f0_len {
        cand := self.store.val_fields.Items()[f0_start + fi]
        if cand.optional {
            continue
        }
        if self.SingleStrIdOf(cand.val_idx).IsNone() {
            continue
        }
        var seen_tags := List[u32].New(ctx.a)
        var ok_all := true
        for ai in 0..arms.Len() {
            aov := self.store.Get(arms[ai])
            af0 := Cast[int](aov.list_start)
            afn := Cast[int](aov.list_len)
            var matched_tag: ?u32 = none
            for fk in 0..afn {
                af := self.store.val_fields.Items()[af0 + fk]
                if af.name_id == cand.name_id {
                    if !af.optional {
                        matched_tag = self.SingleStrIdOf(af.val_idx)
                    }
                    break
                }
            }
            tag_id := matched_tag else {
                ok_all = false
                break
            }
            if VxU32InList(seen_tags.Items(), tag_id) {
                ok_all = false
                break
            }
            try seen_tags.Push(tag_id)
        }
        if ok_all {
            discrim_key_id = cand.name_id
            discrim_count += 1
        }
    }
    if discrim_count != 1 {
        fail VxspLowerError(pos: pos, reason: "object union must have exactly one unique string-literal discriminator property across all arms")
    }
    var uarms := List[VxValArm].New(ctx.a)
    for ai in 0..arms.Len() {
        aov := self.store.Get(arms[ai])
        af0 := Cast[int](aov.list_start)
        afn := Cast[int](aov.list_len)
        var tag_id: u32 = VxNoStrIdx
        for fk in 0..afn {
            af := self.store.val_fields.Items()[af0 + fk]
            if af.name_id == discrim_key_id {
                tag_id = self.SingleStrIdOf(af.val_idx) else { VxNoStrIdx }
                break
            }
        }
        try uarms.Push(VxValArm(tag_id: tag_id, obj_val_idx: arms[ai]))
    }
    astart := Trunc[u32](Cast[u64](self.store.arms.Len()))
    for ua in uarms.Items() {
        try self.store.arms.Push(ua)
    }
    var du := VxVal.OfKind(VxValKind.DiscrimUnion)
    du.str_id = discrim_key_id
    du.list_start = astart
    du.list_len = Trunc[u32](Cast[u64](uarms.Len()))
    return try self.store.Add(du)
}

VxPushPlanNode(plan: mut VxShapePlan, n: VxPlanNode into plan, pos: u32): VxspError!u32 {
    if plan.nodes.Len() >= VxMaxSchemaNodes {
        fail VxspLowerError(pos: pos, reason: "ShapePlan node count exceeds safety limit")
    }
    idx := Trunc[u32](Cast[u64](plan.nodes.Len()))
    try plan.nodes.Push(n)
    return idx
}

// Emits a resolved `VxVal` into an `"VXSP"` v1 `VxShapePlan` (all object fields, tuple fields, enum strings,
// and union arms are emitted contiguously after recursing into children; bounded by `VxMaxTypeEvalDepth` and `VxMaxSchemaNodes`).
VxEmitNode(a: &Arena into plan, store: &VxValStore, val_idx: u32, plan: mut VxShapePlan, pos: u32, depth: int): VxspError!u32 {
    if depth >= VxMaxTypeEvalDepth {
        fail VxspLowerError(pos: pos, reason: "ShapePlan emission nesting depth limit exceeded")
    }
    if plan.nodes.Len() >= VxMaxSchemaNodes {
        fail VxspLowerError(pos: pos, reason: "ShapePlan node count exceeds safety limit")
    }
    v := store.Get(val_idx)
    match v.kind {
        .Primitive {
            var n := VxPlanNode.Simple(v.tag)
            n.flags = v.flags
            n.min_i64 = v.min_i64
            n.max_i64 = v.max_i64
            n.min_f64 = v.min_f64
            n.max_f64 = v.max_f64
            n.min_len = v.min_len
            n.max_len = v.max_len
            n.min_bytes = v.min_bytes
            n.max_bytes = v.max_bytes
            if v.str_id != VxNoStrIdx {
                n.pattern = try a.Dup(store.Str(v.str_id))
            }
            return try VxPushPlanNode(plan, n, pos)
        }
        .StrLit {
            es := Trunc[u32](Cast[u64](plan.enum_values.Len()))
            try plan.enum_values.Push(try a.Dup(store.Str(v.str_id)))
            var n := VxPlanNode.Simple(VxPlanTag.EnumStr)
            n.str_start = es
            n.str_len = 1
            return try VxPushPlanNode(plan, n, pos)
        }
        .EnumStr {
            es := Trunc[u32](Cast[u64](plan.enum_values.Len()))
            s0 := Cast[int](v.list_start)
            sn := Cast[int](v.list_len)
            for i in 0..sn {
                try plan.enum_values.Push(try a.Dup(store.Str(store.strs.Items()[s0 + i])))
            }
            var n := VxPlanNode.Simple(VxPlanTag.EnumStr)
            n.str_start = es
            n.str_len = v.list_len
            return try VxPushPlanNode(plan, n, pos)
        }
        .Array {
            elem_idx := try VxEmitNode(a, store, v.child_idx, plan, pos, depth + 1)
            var n := VxPlanNode.Simple(VxPlanTag.Array)
            n.child_idx = elem_idx
            n.flags = v.flags
            n.min_len = v.min_len
            n.max_len = v.max_len
            return try VxPushPlanNode(plan, n, pos)
        }
        .Nullable {
            c_idx := try VxEmitNode(a, store, v.child_idx, plan, pos, depth + 1)
            var n := VxPlanNode.Simple(VxPlanTag.Nullable)
            n.child_idx = c_idx
            return try VxPushPlanNode(plan, n, pos)
        }
        .Optional {
            c_idx := try VxEmitNode(a, store, v.child_idx, plan, pos, depth + 1)
            var n := VxPlanNode.Simple(VxPlanTag.Optional)
            n.child_idx = c_idx
            return try VxPushPlanNode(plan, n, pos)
        }
        .Object {
            f0 := Cast[int](v.list_start)
            fn_len := Cast[int](v.list_len)
            var child_idxs := List[u32].New(a)
            for i in 0..fn_len {
                f := store.val_fields.Items()[f0 + i]
                var c_idx := try VxEmitNode(a, store, f.val_idx, plan, pos, depth + 1)
                if f.optional {
                    var opt_n := VxPlanNode.Simple(VxPlanTag.Optional)
                    opt_n.child_idx = c_idx
                    c_idx = try VxPushPlanNode(plan, opt_n, pos)
                }
                try child_idxs.Push(c_idx)
            }
            fs := Trunc[u32](Cast[u64](plan.plan_fields.Len()))
            var req_mask: u64 = 0
            for i in 0..fn_len {
                f := store.val_fields.Items()[f0 + i]
                req := !f.optional
                if req && i < VxRequiredMaskMaxFields {
                    req_mask = req_mask | (u64(1) << Cast[u64](i))
                }
                try plan.plan_fields.Push(VxPlanField(
                    name_utf8: try a.Dup(store.Str(f.name_id)),
                    atom_id: 0,
                    plan_idx: child_idxs.Items()[i],
                    slot_offset: Trunc[u16](Cast[u64](i)),
                    required: req,
                ))
            }
            meta_idx := Trunc[u32](Cast[u64](plan.objects.Len()))
            try plan.objects.Push(VxPlanObjectMeta(
                fields_start: fs,
                fields_len: Trunc[u16](Cast[u64](fn_len)),
                required_mask: req_mask,
                reject_unknown: v.reject_unknown,
                oct_shape_id: 0,
            ))
            var n := VxPlanNode.Simple(VxPlanTag.Object)
            n.meta_idx = meta_idx
            return try VxPushPlanNode(plan, n, pos)
        }
        .Tuple {
            e0 := Cast[int](v.list_start)
            en := Cast[int](v.list_len)
            var elem_idxs := List[u32].New(a)
            for i in 0..en {
                c_idx := try VxEmitNode(a, store, store.elems.Items()[e0 + i], plan, pos, depth + 1)
                try elem_idxs.Push(c_idx)
            }
            fs := Trunc[u32](Cast[u64](plan.plan_fields.Len()))
            var req_mask: u64 = 0
            for i in 0..en {
                if i < VxRequiredMaskMaxFields {
                    req_mask = req_mask | (u64(1) << Cast[u64](i))
                }
                ename := try a.Fmt("{k}", (k: i))
                try plan.plan_fields.Push(VxPlanField(
                    name_utf8: ename,
                    atom_id: 0,
                    plan_idx: elem_idxs.Items()[i],
                    slot_offset: Trunc[u16](Cast[u64](i)),
                    required: true,
                ))
            }
            meta_idx := Trunc[u32](Cast[u64](plan.objects.Len()))
            try plan.objects.Push(VxPlanObjectMeta(
                fields_start: fs,
                fields_len: Trunc[u16](Cast[u64](en)),
                required_mask: req_mask,
                reject_unknown: true,
                oct_shape_id: 0,
            ))
            var n := VxPlanNode.Simple(VxPlanTag.Tuple)
            n.meta_idx = meta_idx
            return try VxPushPlanNode(plan, n, pos)
        }
        .DiscrimUnion {
            a0 := Cast[int](v.list_start)
            an := Cast[int](v.list_len)
            var arm_idxs := List[u32].New(a)
            for i in 0..an {
                arm := store.arms.Items()[a0 + i]
                pidx := try VxEmitNode(a, store, arm.obj_val_idx, plan, pos, depth + 1)
                try arm_idxs.Push(pidx)
            }
            us := Trunc[u32](Cast[u64](plan.union_arms.Len()))
            for i in 0..an {
                arm := store.arms.Items()[a0 + i]
                try plan.union_arms.Push(VxPlanUnionArm(
                    tag_value: try a.Dup(store.Str(arm.tag_id)),
                    plan_idx: arm_idxs.Items()[i],
                ))
            }
            var n := VxPlanNode.Simple(VxPlanTag.DiscrimUnion)
            n.pattern = try a.Dup(store.Str(v.str_id))
            n.str_start = us
            n.str_len = v.list_len
            return try VxPushPlanNode(plan, n, pos)
        }
        _ {
            fail VxspLowerError(pos: pos, reason: "literal/marker type cannot stand alone as a JSON schema")
        }
    }
}

// Extracts the canonical schema name if `raw` is a simple or namespace-qualified TypeScript identifier (else `""`).
VxInferSchemaName(a: &Arena, raw: []u8): OutOfMemory!str from a {
    var lo := 0
    var hi := raw.Len()
    for lo < hi && (raw[lo] == VxByteSpace || raw[lo] == VxByteTab || raw[lo] == VxByteLf || raw[lo] == VxByteCr) {
        lo += 1
    }
    for hi > lo && (raw[hi - 1] == VxByteSpace || raw[hi - 1] == VxByteTab || raw[hi - 1] == VxByteLf || raw[hi - 1] == VxByteCr) {
        hi -= 1
    }
    if lo >= hi {
        return ""
    }
    // Accept `Ident` or `Ns.Ident` (`Ident(.Ident)*`), returning the trailing identifier name.
    var seg_start := lo
    var idx := lo
    for {
        if idx >= hi {
            return ""
        }
        c0 := raw[idx]
        if !((c0 >= VxByteUpperA && c0 <= VxByteUpperZ) || (c0 >= VxByteLowerA && c0 <= VxByteLowerZ) || c0 == VxByteUnderscore || c0 == VxByteDollar) {
            return ""
        }
        seg_start = idx
        idx += 1
        for idx < hi && raw[idx] != VxPathDot {
            c := raw[idx]
            ok := (c >= VxByteUpperA && c <= VxByteUpperZ) || (c >= VxByteLowerA && c <= VxByteLowerZ) ||
                (c >= VxByteDigit0 && c <= VxByteDigit9) || c == VxByteUnderscore || c == VxByteDollar
            if !ok {
                return ""
            }
            idx += 1
        }
        if idx == hi {
            break
        }
        idx += 1 // skip '.'
    }
    s := str.From(raw[seg_start..hi]) else { return "" }
    if s == "string" || s == "number" || s == "boolean" || s == "null" || s == "unknown" || s == "any" {
        return ""
    }
    return try a.Dup(s)
}

VxLowerSpanToBytes(
    a: &Arena,
    src_bytes: []u8,
    decls: []VxTypeDeclSpan,
    type_slice: []u8,
    type_pos: u32,
): VxspError!(bytes: []u8, name: str) from a {
    var no_res := VxNoTypeResolver(unused: 0)
    return try VxLowerSpanToBytesWithResolver(a, "", src_bytes, decls, &VxEmptyImportsArr, &VxEmptyReExportsArr, type_slice, type_pos, mut no_res)
}

/// Lowers TypeScript type expression `type_expr` (referencing any same-file `interface` / `type`
/// declarations inside `ts_source`) directly into deterministic `"VXSP"` v1 binary bytes.
export LowerTsSchemaToVxsp(a: &Arena, ts_source: str, type_expr: str): VxspError![]u8 from a {
    var sub := try a.Sub()
    defer sub.Free()
    psrc := try Source.FromStr(&sub, "<schema.ts>", ts_source, SourceKind.TypeScriptModule, ParseGoal.ModuleGoal)
    var opts := ParseOptions.Default()
    opts.velox_schema_lowering = true
    var p := try Parser.New(&sub, psrc, opts)
    span_idx := try p.ParseBodyStatements(true, true, true)
    try p.EndBody(0, span_idx, psrc.Len())
    res := try VxLowerSpanToBytes(a, p.src.bytes, p.vx_type_decls.Items(), type_expr.AsBytes(), 0)
    return res.bytes
}

/// Lowers TypeScript type expression `type_expr` against `ts_source` directly into Base64-encoded
/// `"VXSP"` v1 binary bytes.
export LowerTsSchemaToVxspBase64(a: &Arena, ts_source: str, type_expr: str): VxspError!str from a {
    var sub := try a.Sub()
    defer sub.Free()
    raw := try LowerTsSchemaToVxsp(&sub, ts_source, type_expr)
    return try VxEncodeBase64(a, raw)
}
