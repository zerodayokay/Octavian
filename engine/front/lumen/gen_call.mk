// Why: member accesses, calls, constructors, super calls, and optional chains require exact evaluation
// order, receiver binding, and short-circuiting.
//
// What: FnGen call, member access, optional-chain, and shared-struct instantiation emission methods.
//
// How: evaluates call arguments into contiguous temporary runs so RegRun operands need no copy,
// threads all `?.` links in an optional chain to one nil label, and preserves WithBaseObject
// receivers.

import prism
import spectrum.ops

// A member, keyed member, call, `new` or optional chain, as an expression.
FnGen.ChainExpr(mut self, node: u32, dst: ?u32): GenError!Val {
    n := self.br.nodes[int(node)]
    if n.kind == prism.NodeKind.NewExpr {
        return try self.NewExpr(n, dst)
    }
    if !HasOptionalLink(self.br, node) {
        return try self.ChainInto(node, dst, none)
    }
    v := try self.Dest(dst)
    nil := try self.Label()
    end := try self.Label()
    _ = try self.ChainInto(node, some(v.reg), some(nil))
    try self.Jump(end)
    try self.Bind(nil)
    try self.E1(ops.Op.LdUndef, OpReg(v.reg))
    try self.Bind(end)
    return v
}

// Whether the chain ending at `node` has a `?.` link: its spine of members and calls, down to
// the first node of another kind (parentheses end a chain, 13.3.9).
HasOptionalLink(br: &prism.BodyRecord, node: u32): bool {
    var cur := node
    for {
        n := br.nodes[int(cur)]
        match n.kind {
            .OptChainExpr { return true }
            .MemberExpr | .KeyedMemberExpr | .PrivateMemberExpr | .CallExpr { cur = n.a }
            _ { return false }
        }
    }
}

// A chain link into `dst`, short-circuiting to `nil`.
FnGen.ChainInto(mut self, node: u32, dst: ?u32, nil: ?LabelId): GenError!Val {
    n := self.br.nodes[int(node)]
    prev := try self.Enter(n.pos)
    defer self.Leave(prev)
    return match n.kind {
        .OptChainExpr { try self.ChainInto(n.a, dst, nil) }
        .MemberExpr {
            if self.br.nodes[int(n.a)].kind == prism.NodeKind.SuperExpr {
                try self.SuperRead(n, dst)
            } else {
                o := try self.ChainBase(n.a, nil)
                try self.NilCheck(n, o.reg, nil)
                self.Release(o)
                v := try self.Dest(dst)
                try self.S3(ops.Op.GetNamed, OpReg(v.reg), OpReg(o.reg), try self.AtomK(n.b))
                v
            }
        }
        .KeyedMemberExpr {
            if self.br.nodes[int(n.a)].kind == prism.NodeKind.SuperExpr {
                try self.SuperRead(n, dst)
            } else {
                o := try self.ChainBaseBefore(n.a, n.b, nil)
                try self.NilCheck(n, o.reg, nil)
                k := try self.Expr(n.b, none)
                self.Release(k)
                self.Release(o)
                v := try self.Dest(dst)
                try self.S3(ops.Op.GetKeyed, OpReg(v.reg), OpReg(o.reg), OpReg(k.reg))
                v
            }
        }
        .PrivateMemberExpr {
            o := try self.ChainBase(n.a, nil)
            try self.NilCheck(n, o.reg, nil)
            k := try self.PrivateKey(n.b, n.pos)
            self.Release(k)
            self.Release(o)
            v := try self.Dest(dst)
            try self.S3(ops.Op.GetPrivate, OpReg(v.reg), OpReg(o.reg), OpReg(k.reg))
            v
        }
        .CallExpr { try self.Call(n, dst, nil) }
        _ { try self.Expr(node, dst) }
    }
}

// The object of a chain link: a link itself when the chain continues below, else a value.
FnGen.ChainBase(mut self, node: u32, nil: ?LabelId): GenError!Val {
    if IsChainLink(self.br, node) {
        return try self.ChainInto(node, none, nil)
    }
    return try self.Expr(node, none)
}

// As ChainBase, kept stable across the evaluation of `later`.
FnGen.ChainBaseBefore(mut self, node: u32, later: u32, nil: ?LabelId): GenError!Val {
    if IsChainLink(self.br, node) {
        return try self.ChainInto(node, none, nil)
    }
    return try self.Operand(node, later)
}

// Whether `node` continues a chain (a member, a call or a `?.` link).
IsChainLink(br: &prism.BodyRecord, node: u32): bool {
    return match br.nodes[int(node)].kind {
        .MemberExpr | .KeyedMemberExpr | .PrivateMemberExpr | .CallExpr | .OptChainExpr { true }
        _ { false }
    }
}

// A `?.` link (13.3.9.1): a nullish base short-circuits the whole chain.
FnGen.NilCheck(mut self, n: prism.AstNode, reg: u32, nil: ?LabelId): GenError!void {
    if n.flags & prism.NodeFlagOptional == 0 {
        return
    }
    l := nil else {
        fail GenInternal(pos: n.pos)
    }
    _ = try self.cb.EmitCondJump(ops.Op.JmpNullish, reg, l)
}

// A call (13.3.6): direct eval (CallEval/CallEvalSpread), super(...) (SuperCall/SuperCallSpread),
// member/private/super/with-base callee (Call), or undefined receiver (CallUndefThis).
FnGen.Call(mut self, n: prism.AstNode, dst: ?u32, nil: ?LabelId): GenError!Val {
    if n.flags & prism.NodeFlagDirectEval != 0 {
        return try self.CallDirectEval(n, dst)
    }
    if self.br.nodes[int(UnwrapParens(self.br, n.a))].kind == prism.NodeKind.SuperExpr {
        return try self.CallSuper(n, dst)
    }
    fnr := try self.Temp()
    thisr := if try self.CalleeHasThis(n.a) { try self.Temp() } else { NoReg }
    has_this := try self.Callee(n.a, fnr, thisr, nil)
    try self.NilCheck(n, fnr, nil)
    args := self.br.extra[int(n.b) + 1..int(n.b) + 1 + int(self.br.extra[int(n.b)])]
    rv := ResultReg(dst, fnr)
    try self.CallWith(rv.reg, fnr, thisr, has_this, args)
    if thisr != NoReg {
        self.Free(thisr)
    }
    return try self.EndCall(rv, fnr)
}

// Direct `eval(...)` call (ECMA-262 13.3.6.1): passes caller's DynEnv (or undefined in strict code).
FnGen.CallDirectEval(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    fnr := try self.Temp()
    _ = try self.Expr(n.a, some(fnr))
    var envr := self.lay.dynenv_reg
    var owns_env := false
    if envr == NoReg {
        envr = try self.Temp()
        owns_env = true
        try self.E1(ops.Op.LdUndef, OpReg(envr))
    }
    args := self.br.extra[int(n.b) + 1..int(n.b) + 1 + int(self.br.extra[int(n.b)])]
    rv := ResultReg(dst, fnr)
    if HasSpread(self.br, args) {
        arr := try self.Temp()
        try self.ArrayFromItems(args, arr)
        try self.S4(ops.Op.CallEvalSpread, OpReg(rv.reg), OpReg(fnr), OpReg(envr), OpReg(arr))
        self.Free(arr)
    } else {
        run := try self.ArgRun(args)
        try self.S4(ops.Op.CallEval, OpReg(rv.reg), OpReg(fnr), OpReg(envr), run)
        try self.FreeRun(run)
    }
    if owns_env {
        self.Free(envr)
    }
    return try self.EndCall(rv, fnr)
}

// Derived constructor `super(...)` call (ECMA-262 13.3.7.1): invokes SuperCall/SuperCallSpread and binds `this`.
FnGen.CallSuper(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    rv := try self.Dest(dst)
    ctor := try self.Temp()
    try self.E1(ops.Op.LdSuperConstructor, OpReg(ctor))
    args := self.br.extra[int(n.b) + 1..int(n.b) + 1 + int(self.br.extra[int(n.b)])]
    if HasSpread(self.br, args) {
        arr := try self.Temp()
        try self.ArrayFromItems(args, arr)
        try self.S3(ops.Op.SuperCallSpread, OpReg(rv.reg), OpReg(arr), OpReg(ctor))
        self.Free(arr)
    } else {
        run := try self.ArgRun(args)
        try self.S3(ops.Op.SuperCall, OpReg(rv.reg), run, OpReg(ctor))
        try self.FreeRun(run)
    }
    self.Free(ctor)
    // SuperCall performs BindThisValue before running field initializers.
    return rv
}

// A call's result register: `dst`, or the callee's temporary, which the call reads before it
// writes its result (so a call takes no register of its own).
ResultReg(dst: ?u32, fnr: u32): Val {
    if d := dst {
        return Val(reg: d, temp: false)
    }
    return Val(reg: fnr, temp: true)
}

// Frees the callee's temporary unless it holds the result `rv`.
FnGen.EndCall(mut self, rv: Val, fnr: u32): GenError!Val {
    if rv.reg != fnr {
        self.Free(fnr)
    }
    return rv
}

// Member references retain their receiver through parentheses, even at
// the end of a chain. A dynamic identifier may also have a WithBaseObject.
FnGen.CalleeHasThis(mut self, callee: u32): GenError!bool {
    inner := UnwrapParens(self.br, callee)
    link := ChainLinkOf(self.br, inner)
    k := self.br.nodes[int(link)].kind
    if k == prism.NodeKind.MemberExpr || k == prism.NodeKind.KeyedMemberExpr || k == prism.NodeKind.PrivateMemberExpr {
        return true
    }
    if k == prism.NodeKind.IdentRef {
        p := try self.PlaceOfRef(link)
        return p.kind == PlaceKind.Dynamic
    }
    return false
}

// Evaluates a callee into `fnr` and, for a member/private/super/with-base callee, its receiver into `thisr`;
// returns whether `thisr` holds a `this` value (ECMA-262 13.3.6.1 EvaluateCall step 1).
FnGen.Callee(mut self, callee: u32, fnr: u32, thisr: u32, nil: ?LabelId): GenError!bool {
    inner := UnwrapParens(self.br, callee)
    // Parentheses end an optional chain, so only an unparenthesized callee continues ours.
    in_chain := inner == callee
    link := ChainLinkOf(self.br, inner)
    cn := self.br.nodes[int(link)]
    if cn.kind == prism.NodeKind.IdentRef {
        p := try self.PlaceOfRef(link)
        if p.kind == PlaceKind.Dynamic {
            // 13.3.6.1 step 4.a: resolve dynamic identifier and capture its `with` base object as `this`.
            try self.S4(ops.Op.WithBaseObject, OpReg(fnr), OpReg(thisr), OpReg(self.lay.dynenv_reg), try self.AtomK(p.atom))
            return true
        }
        _ = try self.ChainIntoOrExpr(callee, fnr, nil, in_chain)
        return false
    }
    if cn.kind != prism.NodeKind.MemberExpr && cn.kind != prism.NodeKind.KeyedMemberExpr && cn.kind != prism.NodeKind.PrivateMemberExpr {
        _ = try self.ChainIntoOrExpr(callee, fnr, nil, in_chain)
        return false
    }
    if !in_chain && HasOptionalLink(self.br, inner) {
        // ECMA-262 13.2.10.1 preserves the Reference Record. Short circuit
        // the inner chain only, so (null?.f)(arg()) still evaluates arg().
        inner_nil := try self.Label()
        end := try self.Label()
        _ = try self.Callee(inner, fnr, thisr, some(inner_nil))
        try self.Jump(end)
        try self.Bind(inner_nil)
        try self.E1(ops.Op.LdUndef, OpReg(fnr))
        try self.E1(ops.Op.LdUndef, OpReg(thisr))
        try self.Bind(end)
        return true
    }
    // `super.m(...)` and `super[k](...)`: receiver is current `this` (ECMA-262 13.3.7.1).
    if (cn.kind == prism.NodeKind.MemberExpr || cn.kind == prism.NodeKind.KeyedMemberExpr) && self.br.nodes[int(cn.a)].kind == prism.NodeKind.SuperExpr {
        _ = try self.This(some(thisr))
        _ = try self.SuperRead(cn, some(fnr))
        return true
    }
    link_nil := if in_chain { nil } else { none }
    if IsChainLink(self.br, cn.a) {
        _ = try self.ChainInto(cn.a, some(thisr), link_nil)
    } else {
        _ = try self.Expr(cn.a, some(thisr))
    }
    try self.NilCheck(cn, thisr, link_nil)
    if cn.kind == prism.NodeKind.MemberExpr {
        try self.S3(ops.Op.GetNamed, OpReg(fnr), OpReg(thisr), try self.AtomK(cn.b))
    } else if cn.kind == prism.NodeKind.PrivateMemberExpr {
        k := try self.PrivateKey(cn.b, cn.pos)
        try self.S3(ops.Op.GetPrivate, OpReg(fnr), OpReg(thisr), OpReg(k.reg))
        self.Release(k)
    } else {
        k := try self.Expr(cn.b, none)
        self.Release(k)
        try self.S3(ops.Op.GetKeyed, OpReg(fnr), OpReg(thisr), OpReg(k.reg))
    }
    return true
}

// The link a `?.` wrapper holds (`o?.m` is OptChainExpr over the member), or the node itself.
ChainLinkOf(br: &prism.BodyRecord, node: u32): u32 {
    n := br.nodes[int(node)]
    if n.kind == prism.NodeKind.OptChainExpr {
        return n.a
    }
    return node
}

// Evaluates a non-member callee into `fnr`, continuing the chain when `in_chain`.
FnGen.ChainIntoOrExpr(mut self, callee: u32, fnr: u32, nil: ?LabelId, in_chain: bool): GenError!Val {
    if in_chain {
        return try self.ChainInto(callee, some(fnr), nil)
    }
    return try self.Expr(callee, some(fnr))
}

// Emits the call of `fnr` with `args` (13.3.8 ArgumentListEvaluation) into `rv`.
FnGen.CallWith(mut self, rv: u32, fnr: u32, thisr: u32, has_this: bool, args: []u32): GenError!void {
    if HasSpread(self.br, args) {
        var t := thisr
        if !has_this {
            t = try self.Temp()
            try self.E1(ops.Op.LdUndef, OpReg(t))
        }
        arr := try self.Temp()
        try self.ArrayFromItems(args, arr)
        try self.S4(ops.Op.CallSpread, OpReg(rv), OpReg(fnr), OpReg(t), OpReg(arr))
        self.Free(arr)
        if !has_this {
            self.Free(t)
        }
        return
    }
    run := try self.ArgRun(args)
    if has_this {
        try self.S4(ops.Op.Call, OpReg(rv), OpReg(fnr), OpReg(thisr), run)
    } else {
        try self.S3(ops.Op.CallUndefThis, OpReg(rv), OpReg(fnr), run)
    }
    try self.FreeRun(run)
}

// Whether any of `items` is a spread element.
HasSpread(br: &prism.BodyRecord, items: []u32): bool {
    for it in items {
        if br.nodes[int(it)].kind == prism.NodeKind.SpreadExpr {
            return true
        }
    }
    return false
}

// Evaluates `args` into a run of fresh contiguous temporaries, left to right.
FnGen.ArgRun(mut self, args: []u32): GenError!Operand {
    start := self.temp_base + self.temp_top
    for arg in args {
        _ = try self.ExprTemp(arg)
    }
    return OpRegRun(start, Trunc[u32](args.Len()))
}

// Frees a run ArgRun made, newest first.
FnGen.FreeRun(mut self, run: Operand): GenError!void {
    if run.count > 0 {
        self.FreeFrom(Trunc[u32](run.val))
    }
}

// `new` (13.3.5.1): the constructor is its own `new.target`; a `shared struct` declaration
// emits `NewSharedStruct` with an `Alloc` slot.
FnGen.NewExpr(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    fnr := try self.ExprTemp(n.a)
    rv := ResultReg(dst, fnr.reg)
    args := self.br.extra[int(n.b) + 1..int(n.b) + 1 + int(self.br.extra[int(n.b)])]
    if HasSpread(self.br, args) {
        arr := try self.Temp()
        try self.ArrayFromItems(args, arr)
        try self.S4(ops.Op.NewSpread, OpReg(rv.reg), OpReg(fnr.reg), OpReg(fnr.reg), OpReg(arr))
        self.Free(arr)
    } else {
        run := try self.ArgRun(args)
        if self.IsSharedStructNewTarget(n.a) {
            try self.S3(ops.Op.NewSharedStruct, OpReg(rv.reg), OpReg(fnr.reg), run)
        } else {
            try self.S4(ops.Op.New, OpReg(rv.reg), OpReg(fnr.reg), OpReg(fnr.reg), run)
        }
        try self.FreeRun(run)
    }
    return try self.EndCall(rv, fnr.reg)
}

FnGen.IsSharedStructNewTarget(&self, callee: u32): bool {
    if self.br.nodes[int(callee)].kind != prism.NodeKind.IdentRef {
        return false
    }
    r := self.bs.ResolutionOf(callee) else {
        return false
    }
    return r.decl_kind == prism.DeclKind.SharedStruct && r.kind != prism.ResolutionKind.Dynamic
}

// `delete` of a property reference (13.5.1.2), true when an optional chain short-circuits.
FnGen.ChainDelete(mut self, node: u32, dst: ?u32): GenError!Val {
    target := self.br.nodes[int(node)]
    v := try self.Dest(dst)
    var nil: ?LabelId = none
    if HasOptionalLink(self.br, node) {
        nil = some(try self.Label())
    }
    // The deleted link: an optional chain's last link is the node under its wrapper.
    var link := target
    if link.kind == prism.NodeKind.OptChainExpr {
        link = self.br.nodes[int(link.a)]
    }
    if link.kind != prism.NodeKind.MemberExpr && link.kind != prism.NodeKind.KeyedMemberExpr {
        // `delete a?.()` deletes no reference: the chain is evaluated and the result is true.
        self.Release(v)
        try self.Discard(node)
        return try self.LoadSimple(ops.Op.LdTrue, dst)
    }
    // ECMA-262 13.5.1.2 step 5.c: evaluate the key expression, then
    // reject deletion of a Super Reference without coercing that key.
    if self.br.nodes[int(link.a)].kind == prism.NodeKind.SuperExpr {
        try self.CheckSuperReceiver()
        if link.kind == prism.NodeKind.KeyedMemberExpr {
            try self.Discard(link.b)
        }
        try self.E1(ops.Op.ThrowReferenceError, OpIndex(MsgDeleteSuper))
        return v
    }
    o := if link.kind == prism.NodeKind.MemberExpr { try self.ChainBase(link.a, nil) } else { try self.ChainBaseBefore(link.a, link.b, nil) }
    try self.NilCheck(link, o.reg, nil)
    if link.kind == prism.NodeKind.MemberExpr {
        try self.E3(ops.Op.DeleteNamed, OpReg(v.reg), OpReg(o.reg), try self.AtomK(link.b))
    } else {
        k := try self.Expr(link.b, none)
        try self.E3(ops.Op.DeleteKeyed, OpReg(v.reg), OpReg(o.reg), OpReg(k.reg))
        self.Release(k)
    }
    self.Release(o)
    if l := nil {
        end := try self.Label()
        try self.Jump(end)
        try self.Bind(l)
        try self.E1(ops.Op.LdTrue, OpReg(v.reg))
        try self.Bind(end)
    }
    return v
}

// Kind of property reference kept open across read/op/write.
enum RefKind {
    Named
    Dynamic
    Keyed
    Computed
    Private
    SuperNamed
    SuperKeyed
}

// A property reference kept open for a read and a write (assign, update, compound/logical assignment):
// its object and the original key value, evaluated once in that order.
struct Ref {
    kind: RefKind
    obj: Val
    key: Val
    // Named, Dynamic or SuperNamed: atom id. Private: capture index.
    atom: u32
}

// ECMA-262 9.1.2.1 GetIdentifierReference. Keep the selected environment
// alive in a normal frame slot across GetValue, coercion and the RHS.
FnGen.ResolveDynamic(mut self, p: &Place): GenError!Ref {
    slot := try self.Temp()
    var start := self.lay.dynenv_reg
    if p.kind == PlaceKind.Global {
        self.resolves_global = true
        start = slot
        try self.E1(ops.Op.LdUndef, OpReg(start))
    }
    try self.S3(ops.Op.ResolveName, OpReg(slot), OpReg(start), try self.AtomK(p.atom))
    return Ref(kind: RefKind.Dynamic, obj: Val(reg: slot, temp: true), key: Val(reg: NoReg, temp: false), atom: p.atom)
}

// Whether `node` is already a string or numeric literal property key (ToPropertyKey is an unobservable no-op).
IsLiteralPropertyKey(br: &prism.BodyRecord, node: u32): bool {
    k := br.nodes[int(UnwrapParens(br, node))].kind
    return k == prism.NodeKind.LiteralStr || k == prism.NodeKind.LiteralNum
}

// ECMA-262 13.3.2.1 EvaluatePropertyAccessWithExpressionKey. Evaluate
// the key expression now. Its conversion belongs to GetValue or PutValue.
FnGen.OpenRef(mut self, node: u32, later: ?u32): GenError!Ref {
    n := self.br.nodes[int(node)]
    self.pos = n.pos
    no_val := Val(reg: 0, temp: false)
    match n.kind {
        .MemberExpr {
            if self.br.nodes[int(n.a)].kind == prism.NodeKind.SuperExpr {
                return try self.OpenSuperRef(n)
            }
            o := try self.RefPart(n.a, later)
            return Ref(kind: RefKind.Named, obj: o, key: no_val, atom: n.b)
        }
        .KeyedMemberExpr {
            if self.br.nodes[int(n.a)].kind == prism.NodeKind.SuperExpr {
                return try self.OpenSuperRef(n)
            }
            o := try self.RefBaseBefore(n.a, n.b, later)
            if IsLiteralPropertyKey(self.br, n.b) {
                k := try self.RefPart(n.b, later)
                return Ref(kind: RefKind.Keyed, obj: o, key: k, atom: 0)
            }
            k := try self.ExprTemp(n.b)
            return Ref(kind: RefKind.Computed, obj: o, key: k, atom: 0)
        }
        .PrivateMemberExpr {
            o := try self.RefPart(n.a, later)
            k := try self.PrivateKey(n.b, n.pos)
            return Ref(kind: RefKind.Private, obj: o, key: k, atom: 0)
        }
        _ { fail GenInternal(pos: n.pos) }
    }
}

// Evaluates a keyed reference's base object, keeping it stable across both `key_n` and `later`.
FnGen.RefBaseBefore(mut self, base_n: u32, key_n: u32, later: ?u32): GenError!Val {
    if l := later {
        if IsInert(self.br, key_n) && IsInert(self.br, l) {
            return try self.Expr(base_n, none)
        }
        return try self.ExprTemp(base_n)
    }
    return try self.Operand(base_n, key_n)
}

// ECMA-262 13.3.7.3 MakeSuperPropertyReference (sec-makesuperpropertyreference)
// Check the receiver before evaluating the key, then save the base in
// a register across ToPropertyKey, getters, RHS evaluation and setters.
FnGen.OpenSuperRef(mut self, n: prism.AstNode): GenError!Ref {
    try self.CheckSuperReceiver()
    base := Val(reg: try self.Temp(), temp: true)
    if n.kind == prism.NodeKind.KeyedMemberExpr {
        key := try self.ExprTemp(n.b)
        try self.E1(ops.Op.LdSuperBase, OpReg(base.reg))
        return Ref(kind: RefKind.SuperKeyed, obj: base, key: key, atom: 0)
    }
    try self.E1(ops.Op.LdSuperBase, OpReg(base.reg))
    return Ref(kind: RefKind.SuperNamed, obj: base, key: Val(reg: NoReg, temp: false), atom: n.b)
}

FnGen.SuperRead(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    v := try self.Dest(dst)
    r := try self.OpenSuperRef(n)
    _ = try self.RefGet(&r, some(v.reg))
    self.CloseRef(&r)
    return v
}

// One part of a reference: stable across `later` when it is given.
FnGen.RefPart(mut self, node: u32, later: ?u32): GenError!Val {
    if l := later {
        return try self.Operand(node, l)
    }
    return try self.Expr(node, none)
}

// Reads the reference into `dst` or a fresh temporary.
FnGen.RefGet(mut self, r: &Ref, dst: ?u32): GenError!Val {
    v := try self.Dest(dst)
    match r.kind {
        .Dynamic { try self.S3(ops.Op.LdResolvedName, OpReg(v.reg), OpReg(r.obj.reg), try self.AtomK(r.atom)) }
        .Named { try self.S3(ops.Op.GetNamed, OpReg(v.reg), OpReg(r.obj.reg), try self.AtomK(r.atom)) }
        .Keyed { try self.S3(ops.Op.GetKeyed, OpReg(v.reg), OpReg(r.obj.reg), OpReg(r.key.reg)) }
        .Computed | .SuperKeyed {
            // 6.2.5.5 step 3. A nullish base throws before coercion. In
            // other cases save the converted key for the matching PutValue.
            read := try self.Label()
            _ = try self.cb.EmitCondJump(ops.Op.JmpNullish, r.obj.reg, read)
            try self.E2(ops.Op.ToPropertyKey, OpReg(r.key.reg), OpReg(r.key.reg))
            try self.Bind(read)
            if r.kind == RefKind.SuperKeyed {
                try self.S3(ops.Op.GetSuperKeyed, OpReg(v.reg), OpReg(r.key.reg), OpReg(r.obj.reg))
            } else {
                try self.S3(ops.Op.GetKeyed, OpReg(v.reg), OpReg(r.obj.reg), OpReg(r.key.reg))
            }
        }
        .Private { try self.S3(ops.Op.GetPrivate, OpReg(v.reg), OpReg(r.obj.reg), OpReg(r.key.reg)) }
        .SuperNamed { try self.S3(ops.Op.GetSuper, OpReg(v.reg), try self.AtomK(r.atom), OpReg(r.obj.reg)) }
    }
    return v
}

// Writes `v` through the reference (PutValue on a property/private/super reference).
FnGen.RefSet(mut self, r: &Ref, v: u32): GenError!void {
    match r.kind {
        .Dynamic { try self.S3(ops.Op.StResolvedName, OpReg(r.obj.reg), try self.AtomK(r.atom), OpReg(v)) }
        .Named { try self.S3(ops.Op.SetNamed, OpReg(r.obj.reg), try self.AtomK(r.atom), OpReg(v)) }
        .Keyed | .Computed { try self.S3(ops.Op.SetKeyed, OpReg(r.obj.reg), OpReg(r.key.reg), OpReg(v)) }
        .Private { try self.S3(ops.Op.SetPrivate, OpReg(r.obj.reg), OpReg(r.key.reg), OpReg(v)) }
        .SuperNamed { try self.S3(ops.Op.SetSuper, try self.AtomK(r.atom), OpReg(v), OpReg(r.obj.reg)) }
        .SuperKeyed { try self.S3(ops.Op.SetSuperKeyed, OpReg(r.key.reg), OpReg(v), OpReg(r.obj.reg)) }
    }
}

// Releases the reference's temporaries, newest first.
FnGen.CloseRef(mut self, r: &Ref) {
    match r.kind {
        .Keyed | .Computed | .SuperKeyed | .Private {
            self.Release(r.key)
            self.Release(r.obj)
        }
        .Named | .Dynamic | .SuperNamed { self.Release(r.obj) }
    }
}
