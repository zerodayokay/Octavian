// Why: assignment expressions and object/array destructuring patterns must evaluate targets, defaults,
// and iterator closing in exact ECMAScript order.
//
// What: FnGen assignment, compound/logical assignment, and binding/assignment destructuring helpers.
//
// How: distinguishes declaration initialization, var binding, and assignment modes, evaluates member
// target references before reading RHS values, and closes iterators if destructuring throws.

import prism
import spectrum.ops

// How a pattern's names are bound.
enum BindMode {
    // A declaration's own binding: `let`, `const`, a parameter, a `catch` parameter (no TDZ
    // check; the binding counts as initialized from here).
    Init
    // A `var` declarator: PutValue on the name resolved from the current scope.
    Var
    // A destructuring assignment: the targets are references.
    Assign
}

// `=`, the compound operators and the logical assignments (13.15.2).
FnGen.Assign(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    ex := int(n.a)
    code := self.br.extra[ex]
    target := UnwrapParens(self.br, self.br.extra[ex + 1])
    rhs := self.br.extra[ex + 2]
    tn := self.br.nodes[int(target)]
    if tn.kind == prism.NodeKind.CallExpr {
        return try self.RejectCallTarget(target, dst)
    }
    if code == prism.AstOpEq {
        return match tn.kind {
            .IdentRef { try self.AssignName(target, rhs, dst) }
            .MemberExpr | .KeyedMemberExpr | .PrivateMemberExpr {
                v := try self.Dest(dst)
                ref := try self.OpenRef(target, some(rhs))
                _ = try self.Expr(rhs, some(v.reg))
                try self.RefSet(&ref, v.reg)
                self.CloseRef(&ref)
                v
            }
            .ArrayPattern | .ObjectPattern {
                v := try self.Dest(dst)
                _ = try self.Expr(rhs, some(v.reg))
                try self.BindPattern(target, v.reg, BindMode.Assign)
                v
            }
            _ { fail GenInternal(pos: tn.pos) }
        }
    }
    if code == AstAndAssign || code == AstOrAssign || code == AstNullishAssign {
        return try self.LogicalAssign(code, target, rhs, dst)
    }
    op := CompoundOp(code) else {
        fail GenInternal(pos: n.pos)
    }
    return try self.CompoundAssign(op, target, rhs, dst)
}

// ECMA-262 13.15.2, 13.4 and 14.7.5.7. Evaluate the call once and
// propagate abrupt completion before throwing, without evaluating the
// assignment RHS or coercing the return value.
FnGen.RejectCallTarget(mut self, target: u32, dst: ?u32): GenError!Val {
    v := try self.Expr(target, dst)
    try self.E1(ops.Op.ThrowReferenceError, OpIndex(MsgCallTarget))
    return v
}

// `x = e`: a register binding takes the value straight into its register.
FnGen.AssignName(mut self, target: u32, rhs: u32, dst: ?u32): GenError!Val {
    p := try self.PlaceOfRef(target)
    // Strict PutValue must reject a missing binding even when evaluation
    // of the RHS has just created a global property of the same name.
    if self.SaveBinding(&p, target) {
        v := try self.Dest(dst)
        ref := try self.ResolveDynamic(&p)
        _ = try self.Expr(rhs, some(v.reg))
        try self.RefSet(&ref, v.reg)
        self.CloseRef(&ref)
        return v
    }
    if dst.IsNone() && IsSingleWrite(self.br, rhs) {
        if r := self.DirectTarget(&p) {
            _ = try self.Expr(rhs, some(r))
            try self.Store(&p, r)
            return Val(reg: r, temp: false)
        }
    }
    v := try self.Expr(rhs, dst)
    try self.Store(&p, v.reg)
    return v
}

// `a op= b` (13.15.2 step 2): the old value is read before `b` is evaluated.
FnGen.CompoundAssign(mut self, op: ops.Op, target: u32, rhs: u32, dst: ?u32): GenError!Val {
    tn := self.br.nodes[int(target)]
    if tn.kind == prism.NodeKind.IdentRef {
        p := try self.PlaceOfRef(target)
        if p.kind == PlaceKind.Dynamic {
            v := try self.Dest(dst)
            ref := try self.ResolveDynamic(&p)
            try self.ApplyCompoundRef(op, &ref, v.reg, rhs)
            self.CloseRef(&ref)
            return v
        }
        if dst.IsNone() {
            if r := self.DirectTarget(&p) {
                if IsInert(self.br, rhs) {
                    try self.ApplyOp(op, r, r, rhs)
                    try self.Store(&p, r)
                    return Val(reg: r, temp: false)
                }
            }
        }
        v := try self.Dest(dst)
        old := if IsInert(self.br, rhs) { try self.Load(&p, none) } else { try self.LoadCopy(&p) }
        try self.ApplyOp(op, v.reg, old.reg, rhs)
        self.Release(old)
        try self.Store(&p.AfterRead(), v.reg)
        return v
    }
    if tn.kind != prism.NodeKind.MemberExpr && tn.kind != prism.NodeKind.KeyedMemberExpr && tn.kind != prism.NodeKind.PrivateMemberExpr {
        fail GenInternal(pos: tn.pos)
    }
    v := try self.Dest(dst)
    ref := try self.OpenRef(target, some(rhs))
    try self.ApplyCompoundRef(op, &ref, v.reg, rhs)
    self.CloseRef(&ref)
    return v
}

FnGen.ApplyCompoundRef(mut self, op: ops.Op, ref: &Ref, dst: u32, rhs: u32): GenError!void {
    old := try self.RefGet(ref, none)
    try self.ApplyOp(op, dst, old.reg, rhs)
    self.Release(old)
    try self.RefSet(ref, dst)
}

// Loads `p` into a fresh temporary, so later evaluation cannot change the value read.
FnGen.LoadCopy(mut self, p: &Place): GenError!Val {
    t := try self.Temp()
    _ = try self.Load(p, some(t))
    return Val(reg: t, temp: true)
}

// `dst = a op rhs`, with the immediate form for a small integer `rhs` of `+` and `-`.
FnGen.ApplyOp(mut self, op: ops.Op, dst: u32, a: u32, rhs: u32): GenError!void {
    if imm := self.SmallInt(rhs) {
        if op == ops.Op.Add || op == ops.Op.Sub {
            iop := if op == ops.Op.Add { ops.Op.AddImm } else { ops.Op.SubImm }
            try self.S3(iop, OpReg(dst), OpReg(a), OpImm(imm))
            return
        }
    }
    b := try self.Expr(rhs, none)
    self.Release(b)
    try self.S3(op, OpReg(dst), OpReg(a), OpReg(b.reg))
}

// `a &&= b`, `a ||= b`, `a ??= b` (13.15.2 steps 3 to 5): `b` is evaluated and stored only
// when the old value does not decide.
FnGen.LogicalAssign(mut self, code: u32, target: u32, rhs: u32, dst: ?u32): GenError!Val {
    tn := self.br.nodes[int(target)]
    v := try self.Dest(dst)
    end := try self.Label()
    if tn.kind == prism.NodeKind.IdentRef {
        p := try self.PlaceOfRef(target)
        if p.kind == PlaceKind.Dynamic {
            ref := try self.ResolveDynamic(&p)
            _ = try self.RefGet(&ref, some(v.reg))
            try self.SkipUnless(code, v.reg, end)
            _ = try self.Expr(rhs, some(v.reg))
            try self.RefSet(&ref, v.reg)
            try self.Bind(end)
            self.CloseRef(&ref)
            return v
        }
        _ = try self.Load(&p, some(v.reg))
        try self.SkipUnless(code, v.reg, end)
        _ = try self.Expr(rhs, some(v.reg))
        try self.Store(&p.AfterRead(), v.reg)
        try self.Bind(end)
        return v
    }
    if tn.kind != prism.NodeKind.MemberExpr && tn.kind != prism.NodeKind.KeyedMemberExpr && tn.kind != prism.NodeKind.PrivateMemberExpr {
        fail GenInternal(pos: tn.pos)
    }
    ref := try self.OpenRef(target, some(rhs))
    _ = try self.RefGet(&ref, some(v.reg))
    try self.SkipUnless(code, v.reg, end)
    _ = try self.Expr(rhs, some(v.reg))
    try self.RefSet(&ref, v.reg)
    try self.Bind(end)
    self.CloseRef(&ref)
    return v
}

// Binds the pattern `node` to the value in `src`, a register the caller owns (a temporary or
// a parameter register), which a default may overwrite.
FnGen.BindPattern(mut self, node: u32, src: u32, mode: BindMode): GenError!void {
    n := self.br.nodes[int(node)]
    prev := try self.Enter(n.pos)
    defer self.Leave(prev)
    match n.kind {
        .BindingIdent {
            p := try self.PlaceOfDecl(n.a, n.pos)
            if mode == BindMode.Init {
                try self.Init(&p, src)
            } else {
                try self.Store(&p, src)
            }
        }
        .IdentRef {
            p := try self.PlaceOfRef(node)
            try self.Store(&p, src)
        }
        .ParenExpr { try self.BindPattern(n.a, src, mode) }
        .CallExpr {
            v := try self.RejectCallTarget(node, none)
            self.Release(v)
        }
        .MemberExpr | .KeyedMemberExpr | .PrivateMemberExpr {
            // A target outside a pattern element (a `for-in`/`for-of` head): its reference
            // after the value, as 14.7.5.7 step 6.h.i takes it.
            ref := try self.OpenRef(node, none)
            try self.RefSet(&ref, src)
            self.CloseRef(&ref)
        }
        .AssignPattern {
            try self.ApplyDefault(n, src)
            try self.BindPattern(n.a, src, mode)
        }
        .ObjectPattern { try self.BindObject(n, src, mode) }
        .ArrayPattern { try self.BindArray(n, src, mode) }
        _ { fail GenInternal(pos: n.pos) }
    }
}

// A default (`target = init`): `src` takes the initializer's value when it is undefined.
FnGen.ApplyDefault(mut self, n: prism.AstNode, src: u32): GenError!void {
    skip := try self.Label()
    t := try self.Temp()
    try self.E2(ops.Op.IsUndef, OpReg(t), OpReg(src))
    try self.CondJump(ops.Op.JmpFalse, t, skip)
    self.Free(t)
    _ = try self.Expr(n.b, some(src))
    try self.Bind(skip)
}

// A declaration in the same Script is known to exist. Only a free
// name needs a runtime check for an unresolvable global reference.
FnGen.SaveBinding(&self, p: &Place, target: u32): bool {
    if p.kind != PlaceKind.Global || !self.br.strict || self.isolated {
        return p.kind == PlaceKind.Dynamic
    }
    r := self.bs.ResolutionOf(target) else { return false }
    return r.decl_body_id < 0
}

// A destructuring assignment evaluates an element's member target before it reads the value
// (13.15.5.5 step 1, 13.15.5.6 step 1, 13.15.5.7 step 1): the target's reference, opened here and
// kept across the read and any default, or none for a fixed binding or a pattern.
FnGen.TargetRef(mut self, elem: u32, mode: BindMode): GenError!?Ref {
    if mode == BindMode.Init {
        return none
    }
    en := self.br.nodes[int(elem)]
    has_default := en.kind == prism.NodeKind.AssignPattern
    target := UnwrapParens(self.br, if has_default { en.a } else { elem })
    k := self.br.nodes[int(target)].kind
    if mode == BindMode.Var && k == prism.NodeKind.BindingIdent {
        pn := self.br.nodes[int(target)]
        p := try self.PlaceOfDecl(pn.a, pn.pos)
        if p.kind == PlaceKind.Dynamic {
            return some(try self.ResolveDynamic(&p))
        }
        return none
    }
    if k == prism.NodeKind.IdentRef {
        p := try self.PlaceOfRef(target)
        if self.SaveBinding(&p, target) {
            return some(try self.ResolveDynamic(&p))
        }
        return none
    }
    if k != prism.NodeKind.MemberExpr && k != prism.NodeKind.KeyedMemberExpr && k != prism.NodeKind.PrivateMemberExpr {
        return none
    }
    // A default may write a binding the reference reads, so its parts are then copies.
    var later: ?u32 = none
    if has_default {
        later = some(en.b)
    }
    return some(try self.OpenRef(target, later))
}

// Binds element `elem` (a target, with or without a default) to `v`: through `ref` when
// TargetRef opened it, else as a pattern. The caller frees `v`, then closes `ref`.
FnGen.BindElement(mut self, elem: u32, v: u32, mode: BindMode, ref: ?Ref): GenError!void {
    r := ref else {
        try self.BindPattern(elem, v, mode)
        return
    }
    en := self.br.nodes[int(elem)]
    if en.kind == prism.NodeKind.AssignPattern {
        try self.ApplyDefault(en, v)
    }
    try self.RefSet(&r, v)
}

// Closes the reference TargetRef opened, if any.
FnGen.CloseTargetRef(mut self, ref: ?Ref) {
    if r := ref {
        self.CloseRef(&r)
    }
}

// An object pattern (8.6.2 step 3 via 14.3.3.1 PropertyBindingInitialization, 14.3.3.3
// RestBindingInitialization; 13.15.5.2): RequireObjectCoercible, each property read by name or
// key, then a rest object of the remaining own enumerable properties, the keys read so far
// excluded (CopyDataProps).
FnGen.BindObject(mut self, n: prism.AstNode, src: u32, mode: BindMode): GenError!void {
    items := self.br.extra[int(n.a)..int(n.a) + int(n.b)]
    has_rest := items.Len() > 0 && self.br.nodes[int(items[items.Len() - 1])].kind == prism.NodeKind.RestElement
    named := if has_rest { items.Len() - 1 } else { items.Len() }
    if named == 0 {
        // RequireObjectCoercible (8.6.2 step 1, 13.15.5.2 step 1): no property read throws for
        // it here, and CopyDataProperties ignores null and undefined.
        t := try self.Temp()
        try self.E2(ops.Op.ToObject, OpReg(t), OpReg(src))
        self.Free(t)
    }
    // With a rest element, every key read is kept in one run for CopyDataProps's exclusions.
    keys := self.temp_base + self.temp_top
    if has_rest {
        for _ in 0..named {
            _ = try self.Temp()
        }
    }
    for i in 0..named {
        var key_slot: ?u32 = none
        if has_rest {
            key_slot = some(keys + Trunc[u32](i))
        }
        try self.BindProperty(items[i], src, mode, key_slot)
    }
    if has_rest {
        rest := self.br.nodes[int(items[named])]
        ref := try self.TargetRef(rest.a, mode)
        r := try self.Temp()
        k := try self.cb.consts.AddObjectBlueprint(0, 0, b"")
        try self.S2(ops.Op.NewObject, OpReg(r), OpConst(k))
        try self.E3(ops.Op.CopyDataProps, OpReg(r), OpReg(src), OpRegRun(keys, Trunc[u32](named)))
        try self.BindElement(rest.a, r, mode, ref)
        self.Free(r)
        self.CloseTargetRef(ref)
        if named > 0 {
            self.FreeFrom(keys)
        }
    }
}

// One property of an object pattern (14.3.3.1, 13.15.5.6): its key (a computed one evaluated and
// converted first), then the target, the value read by name or key, and the binding. With a
// rest element the key also goes to `key_slot`, the exclusion run's register.
FnGen.BindProperty(mut self, item: u32, src: u32, mode: BindMode, key_slot: ?u32): GenError!void {
    pp := self.br.nodes[int(item)]
    self.pos = pp.pos
    if pp.kind != prism.NodeKind.PropertyPattern {
        fail GenInternal(pos: pp.pos)
    }
    computed := pp.flags & prism.NodeFlagComputed != 0
    key := self.br.nodes[int(pp.a)]
    if atom := self.StaticKey(key, computed) {
        if ks := key_slot {
            try self.E2(ops.Op.LdConst, OpReg(ks), try self.AtomK(atom))
        }
        ref := try self.TargetRef(pp.b, mode)
        v := try self.Temp()
        try self.S3(ops.Op.GetNamed, OpReg(v), OpReg(src), try self.AtomK(atom))
        try self.BindElement(pp.b, v, mode, ref)
        self.Free(v)
        self.CloseTargetRef(ref)
        return
    }
    // A computed or numeric key, as a property key.
    var k: u32 = 0
    if ks := key_slot {
        k = ks
    } else {
        k = try self.Temp()
    }
    _ = try self.Expr(pp.a, some(k))
    try self.E2(ops.Op.ToPropertyKey, OpReg(k), OpReg(k))
    ref := try self.TargetRef(pp.b, mode)
    v := try self.Temp()
    try self.S3(ops.Op.GetKeyed, OpReg(v), OpReg(src), OpReg(k))
    try self.BindElement(pp.b, v, mode, ref)
    self.Free(v)
    self.CloseTargetRef(ref)
    if key_slot.IsNone() {
        self.Free(k)
    }
}

// An array pattern (8.6.3 IteratorBindingInitialization; 13.15.5.5): the source's iterator, one
// IterNext per element, a rest element collecting the remainder. A normal end closes an iterator
// that is not done (IteratorClose); an abrupt one inside the elements closes it quietly and
// rethrows (8.6.2 step 4.b), through a handler around the elements.
FnGen.BindArray(mut self, n: prism.AstNode, src: u32, mode: BindMode): GenError!void {
    items := self.br.extra[int(n.a)..int(n.a) + int(n.b)]
    rec := try self.Temp()
    _ = try self.Temp()
    done := try self.Temp()
    try self.S2(ops.Op.GetIterator, OpReg(rec), OpReg(src))
    // A suspended default or target can resume with a return completion.
    // It leaves through IteratorClose, outside this pattern's throw handler
    // but still inside the enclosing pattern's protected range.
    can_suspend := self.lay.gen_reg != NoReg
    if can_suspend {
        try self.PushCtx(CtxKind.Pattern, rec, done)
    }
    start := try self.Label()
    end := try self.Label()
    try self.Bind(start)
    first := self.cb.InstrCount()
    for it in items {
        en := self.br.nodes[int(it)]
        self.pos = en.pos
        rest := en.kind == prism.NodeKind.RestElement
        target := if rest { en.a } else { it }
        ref := try self.TargetRef(target, mode)
        v := try self.Temp()
        if rest {
            try self.CollectRest(rec, done, v)
        } else {
            try self.S2(ops.Op.IterNext, OpReg(v), OpReg(rec))
        }
        if en.kind != prism.NodeKind.Elision {
            try self.BindElement(target, v, mode, ref)
        }
        self.Free(v)
        self.CloseTargetRef(ref)
    }
    try self.Bind(end)
    nonempty := self.cb.InstrCount() > first
    after := try self.Label()
    try self.CondJump(ops.Op.JmpTrue, done, after)
    try self.E1(ops.Op.IterClose, OpReg(rec))
    if nonempty {
        try self.Jump(after)
        try self.CloseQuietlyHandler(start, end, rec, done)
    }
    try self.Bind(after)
    if can_suspend {
        try self.CloseUnwindCtx()
    }
    self.FreeFrom(rec)
}

// The handler of an iterator's protected range: GetPending, IterCloseQuiet unless the iterator
// is done, then the exception again (7.4.11 IteratorClose with a throw completion). An abrupt
// IterNext leaves the record done (7.4.4 IteratorNext steps 3.a and 5.a, 7.4.7 IteratorStepValue
// step 4), so the runtime's IterNext sets the `done` register before it throws, and a throwing
// `next()` is never followed by a `return()` call (8.6.2 step 4.a, 14.7.5.7 step 6.k).
FnGen.CloseQuietlyHandler(mut self, start: LabelId, end: LabelId, rec: u32, done: u32): GenError!void {
    h := try self.Label()
    rethrow := try self.Label()
    try self.Bind(h)
    kind := try self.Temp()
    val := try self.Temp()
    try self.E2(ops.Op.GetPending, OpReg(kind), OpReg(val))
    try self.CondJump(ops.Op.JmpTrue, done, rethrow)
    try self.E1(ops.Op.IterCloseQuiet, OpReg(rec))
    try self.Bind(rethrow)
    try self.E1(ops.Op.ReThrow, OpReg(val))
    self.Free(val)
    self.Free(kind)
    try self.cb.AddHandler(start, end, h, HandlerKind.Finally)
}

// A rest element (8.6.3 BindingRestElement): a new array of the iterator's remaining values,
// one `Loop` collecting them (the single backward jump).
FnGen.CollectRest(mut self, rec: u32, done: u32, arr: u32): GenError!void {
    try self.S2(ops.Op.NewArrayFromRun, OpReg(arr), OpRegRun(arr, 0))
    i := try self.Temp()
    v := try self.Temp()
    try self.E2(ops.Op.LdInt, OpReg(i), OpImm(0))
    head := try self.Label()
    exit := try self.Label()
    try self.Bind(head)
    try self.S2(ops.Op.IterNext, OpReg(v), OpReg(rec))
    try self.CondJump(ops.Op.JmpTrue, done, exit)
    try self.S3(ops.Op.DefineKeyed, OpReg(arr), OpReg(i), OpReg(v))
    try self.S3(ops.Op.AddImm, OpReg(i), OpReg(i), OpImm(1))
    try self.LoopTo(head)
    try self.Bind(exit)
    self.Free(v)
    self.Free(i)
}
