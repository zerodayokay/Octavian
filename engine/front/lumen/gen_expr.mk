// Why: expression lowering must avoid redundant moves while preserving evaluation order and operator
// semantics.
//
// What: RegExpFlagBits and FnGen expression emission helpers.
//
// How: threads an optional destination register into expression visitors so direct assignments write
// in place when safe and otherwise materialize results into a caller-released temporary.

import prism
import spectrum.ops

// Evaluates `node` into `dst`, or anywhere when `dst` is none.
FnGen.Expr(mut self, node: u32, dst: ?u32): GenError!Val {
    n := self.br.nodes[int(node)]
    prev := try self.Enter(n.pos)
    defer self.Leave(prev)
    return match n.kind {
        .ParenExpr { try self.Expr(n.a, dst) }
        .LiteralNull { try self.LoadSimple(ops.Op.LdNull, dst) }
        .LiteralBool { try self.LoadSimple(if n.a != 0 { ops.Op.LdTrue } else { ops.Op.LdFalse }, dst) }
        .LiteralNum | .LiteralStr | .LiteralBigInt | .LiteralRegex { try self.Literal(n, dst) }
        .IdentRef {
            p := try self.PlaceOfRef(node)
            try self.Load(&p, dst)
        }
        .ThisExpr { try self.This(dst) }
        .SequenceExpr { try self.Sequence(n, dst) }
        .UnaryExpr { try self.Unary(n, dst) }
        .UpdateExpr { try self.Update(n, dst) }
        .BinaryExpr { try self.Binary(n, dst) }
        .LogicalExpr { try self.Logical(n, dst) }
        .ConditionalExpr { try self.Conditional(n, dst) }
        .AssignExpr { try self.Assign(n, dst) }
        .CallExpr | .NewExpr | .MemberExpr | .KeyedMemberExpr | .PrivateMemberExpr | .OptChainExpr { try self.ChainExpr(node, dst) }
        .TaggedTemplateExpr { try self.TaggedTemplate(n, dst) }
        .TemplateExpr { try self.Template(n, dst) }
        .ArrayExpr { try self.ArrayLiteral(n, dst) }
        .ObjectExpr { try self.ObjectLiteral(n, dst) }
        .FunctionExpr | .ArrowExpr {
            v := try self.Dest(dst)
            try self.Closure(n.a, v.reg)
            v
        }
        .ClassExpr { try self.ClassExpr(node, n, dst) }
        .YieldExpr { try self.YieldExpr(n, dst) }
        .AwaitExpr { try self.AwaitExpr(n, dst) }
        .DynamicImport { try self.DynamicImportExpr(n, dst) }
        .MetaProperty {
            if n.a == 0 {
                try self.NewTarget(dst)
            } else {
                try self.ImportMetaExpr(dst)
            }
        }
        _ { fail GenInternal(pos: n.pos) }
    }
}

// Evaluates `node` into a fresh temporary of its own (a call argument, a value kept across
// later evaluation).
FnGen.ExprTemp(mut self, node: u32): GenError!Val {
    t := try self.Temp()
    _ = try self.Expr(node, some(t))
    return Val(reg: t, temp: true)
}

// Evaluates `node` for its effects only.
FnGen.Discard(mut self, node: u32): GenError!void {
    if self.br.nodes[int(node)].kind == prism.NodeKind.UpdateExpr {
        try self.DiscardUpdate(node)
        return
    }
    v := try self.Expr(node, none)
    self.Release(v)
}

// An update whose value nobody reads (`i++;`, a `for` update): postfix and prefix differ only in
// the value they return (13.4.2.1, 13.4.4.1), so it is the prefix form, one Inc in place.
FnGen.DiscardUpdate(mut self, node: u32): GenError!void {
    n := self.br.nodes[int(node)]
    prev := try self.Enter(n.pos)
    defer self.Leave(prev)
    v := try self.UpdateOf(n, none, false)
    self.Release(v)
}

// Evaluates `first`, which a later operand `later` may change before the value is used: a
// binding's register is used in place only when `later` cannot write a binding.
FnGen.Operand(mut self, first: u32, later: u32): GenError!Val {
    if IsInert(self.br, later) {
        return try self.Expr(first, none)
    }
    return try self.ExprTemp(first)
}

// Whether evaluating `node` can write no binding: a literal, a name, `this`, a function.
IsInert(br: &prism.BodyRecord, node: u32): bool {
    return match br.nodes[int(node)].kind {
        .LiteralNull | .LiteralBool | .LiteralNum | .LiteralStr | .LiteralBigInt | .IdentRef | .ThisExpr | .FunctionExpr | .ArrowExpr { true }
        _ { false }
    }
}

// Whether `node`'s only write to its destination is its last instruction, so a binding's own
// register may be its destination: every other form goes through a temporary.
IsSingleWrite(br: &prism.BodyRecord, node: u32): bool {
    n := br.nodes[int(node)]
    return match n.kind {
        .ParenExpr { IsSingleWrite(br, n.a) }
        .LiteralNull | .LiteralBool | .LiteralNum | .LiteralStr | .LiteralBigInt | .LiteralRegex | .IdentRef | .ThisExpr { true }
        .FunctionExpr | .ArrowExpr | .BinaryExpr | .CallExpr | .NewExpr | .MemberExpr | .KeyedMemberExpr { true }
        .UnaryExpr { n.a != prism.TokenKindToOpCode(prism.TokenKind.KwDelete) }
        _ { false }
    }
}

// `dst`, or a fresh temporary.
FnGen.Dest(mut self, dst: ?u32): GenError!Val {
    if d := dst {
        return Val(reg: d, temp: false)
    }
    return Val(reg: try self.Temp(), temp: true)
}

// An operand-less load (LdNull, LdTrue, ...).
FnGen.LoadSimple(mut self, op: ops.Op, dst: ?u32): GenError!Val {
    v := try self.Dest(dst)
    try self.E1(op, OpReg(v.reg))
    return v
}

// Numeric, string, BigInt and regular expression literals (13.2.3; 13.2.7.3 for a RegExp).
FnGen.Literal(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    v := try self.Dest(dst)
    lits := &self.unit.lits
    match n.kind {
        .LiteralNum { try self.LoadNumber(v.reg, lits.numbers.Items()[int(n.a)].val) }
        .LiteralStr {
            k := try self.cb.consts.AddAtomBytes(self.map.String(n.a), lits.strings.Items()[int(n.a)].cooked)
            try self.E2(ops.Op.LdConst, OpReg(v.reg), OpConst(k))
        }
        .LiteralBigInt {
            k := try self.cb.consts.AddBigIntBytes(lits.bigints.Items()[int(n.a)].raw_span)
            try self.E2(ops.Op.LdConst, OpReg(v.reg), OpConst(k))
        }
        _ {
            re := &lits.regexes.Items()[int(n.a)]
            k := try self.cb.consts.AddRegExpBytes(RegExpFlagBits(re.flags_bytes), re.pattern)
            try self.E2(ops.Op.NewRegExp, OpReg(v.reg), OpConst(k))
        }
    }
    return v
}

/// RegExp constant flag bits, one per flag letter in `dgimsuvy` order (22.2.6.4).
export RegExpFlagBits(flags: []u8): u32 {
    var bits: u32 = 0
    for c in flags {
        bit: u32 = match c {
            b'd' { 1 }
            b'g' { 2 }
            b'i' { 4 }
            b'm' { 8 }
            b's' { 16 }
            b'u' { 32 }
            b'v' { 64 }
            b'y' { 128 }
            _ { 0 }
        }
        bits = bits | bit
    }
    return bits
}

// `this` (13.2.1): register 0, after CoerceThis in a sloppy function; an arrow's lexical `this`
// is a capture, checked when captured from a derived constructor's TDZ cell.
FnGen.This(mut self, dst: ?u32): GenError!Val {
    if self.br.kind.IsArrow() {
        if self.lay.this_cap == NoCap {
            fail GenInternal(pos: self.pos)
        }
        cap_idx := Trunc[u32](self.lay.this_cap)
        v := try self.Dest(dst)
        if int(cap_idx) < self.lay.caps.Len() && self.lay.caps[int(cap_idx)].kind == CaptureKind.Cell {
            op := if self.lay.cap_tdz[int(cap_idx)] { ops.Op.LdCellChecked } else { ops.Op.LdCell }
            try self.E2(op, OpReg(v.reg), OpCapture(cap_idx))
        } else {
            try self.E2(ops.Op.LdCapture, OpReg(v.reg), OpCapture(cap_idx))
        }
        return v
    }
    if self.lay.derived_this_cell != NoReg {
        v := try self.Dest(dst)
        try self.E2(ops.Op.LdLocalCellChecked, OpReg(v.reg), OpReg(self.lay.derived_this_cell))
        return v
    }
    if self.br.kind == prism.FunctionKind.DerivedConstructor {
        try self.E2(ops.Op.CheckTdz, OpReg(0), try self.AtomK(self.atoms.this_atom))
    }
    if d := dst {
        try self.Move(d, 0)
        return Val(reg: d, temp: false)
    }
    return Val(reg: 0, temp: false)
}

// GetThisBinding precedes the evaluation of a computed super key.
FnGen.CheckSuperReceiver(mut self): GenError!void {
    if self.br.allow_super_call {
        v := try self.This(none)
        self.Release(v)
    }
}

// `new.target` (ECMA-262 13.3.12.1): loads frame cell 6 via LdNewTarget, or lexical capture in an arrow.
FnGen.NewTarget(mut self, dst: ?u32): GenError!Val {
    if self.br.kind.IsArrow() {
        if self.lay.new_target_cap == NoCap {
            fail GenInternal(pos: self.pos)
        }
        v := try self.Dest(dst)
        try self.E2(ops.Op.LdCapture, OpReg(v.reg), OpCapture(Trunc[u32](self.lay.new_target_cap)))
        return v
    }
    if self.lay.new_target_reg != NoReg {
        if d := dst {
            try self.Move(d, self.lay.new_target_reg)
            return Val(reg: d, temp: false)
        }
        return Val(reg: self.lay.new_target_reg, temp: false)
    }
    v := try self.Dest(dst)
    try self.E1(ops.Op.LdNewTarget, OpReg(v.reg))
    return v
}

// The comma operator (13.16): every operand for its effects but the last, which is the value.
FnGen.Sequence(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    cnt := int(n.b)
    if cnt == 0 {
        fail GenInternal(pos: n.pos)
    }
    for k in 0..(cnt - 1) {
        try self.Discard(self.br.extra[int(n.a) + k])
    }
    return try self.Expr(self.br.extra[int(n.a) + cnt - 1], dst)
}

// Unary operators (13.5).
FnGen.Unary(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    arg := n.b
    an := self.br.nodes[int(arg)]
    op := n.a
    if op == AstMinus && an.kind == prism.NodeKind.LiteralNum {
        v := try self.Dest(dst)
        try self.LoadNumber(v.reg, -self.unit.lits.numbers.Items()[int(an.a)].val)
        return v
    }
    if op == AstTypeof {
        return try self.TypeOf(UnwrapParens(self.br, arg), dst)
    }
    if op == AstDelete {
        return try self.Delete(arg, dst)
    }
    if op == AstVoid {
        try self.Discard(arg)
        return try self.LoadSimple(ops.Op.LdUndef, dst)
    }
    a := try self.Expr(arg, none)
    self.Release(a)
    v := try self.Dest(dst)
    if op == AstBang {
        try self.E2(ops.Op.Not, OpReg(v.reg), OpReg(a.reg))
        return v
    }
    uop := if op == AstPlus {
        ops.Op.ToNumber
    } else if op == AstMinus {
        ops.Op.Neg
    } else if op == AstTilde {
        ops.Op.BitNot
    } else {
        fail GenInternal(pos: n.pos)
    }
    try self.S2(uop, OpReg(v.reg), OpReg(a.reg))
    return v
}

// `typeof` (13.5.3): an unresolvable name gives "undefined" rather than a ReferenceError, so a
// global or dynamic name has its own opcode.
FnGen.TypeOf(mut self, arg: u32, dst: ?u32): GenError!Val {
    an := self.br.nodes[int(arg)]
    if an.kind == prism.NodeKind.IdentRef {
        p := try self.PlaceOfRef(arg)
        if p.kind == PlaceKind.Global {
            v := try self.Dest(dst)
            try self.S2(ops.Op.TypeOfGlobal, OpReg(v.reg), try self.AtomK(p.atom))
            return v
        }
        if p.kind == PlaceKind.Dynamic {
            v := try self.Dest(dst)
            try self.S3(ops.Op.TypeOfName, OpReg(v.reg), OpReg(self.lay.dynenv_reg), try self.AtomK(p.atom))
            return v
        }
    }
    a := try self.Expr(arg, none)
    self.Release(a)
    v := try self.Dest(dst)
    try self.E2(ops.Op.TypeOf, OpReg(v.reg), OpReg(a.reg))
    return v
}

// `delete` (13.5.1.2): a property reference deletes, a declared binding gives false, any other
// value gives true after its evaluation.
FnGen.Delete(mut self, arg: u32, dst: ?u32): GenError!Val {
    an := self.br.nodes[int(arg)]
    match an.kind {
        .ParenExpr { return try self.Delete(an.a, dst) }
        .MemberExpr | .KeyedMemberExpr | .OptChainExpr { return try self.ChainDelete(arg, dst) }
        .IdentRef {
            p := try self.PlaceOfRef(arg)
            if p.kind == PlaceKind.Dynamic {
                v := try self.Dest(dst)
                try self.S3(ops.Op.DeleteName, OpReg(v.reg), OpReg(self.lay.dynenv_reg), try self.AtomK(p.atom))
                return v
            }
            if p.kind == PlaceKind.Global {
                v := try self.Dest(dst)
                try self.E2(ops.Op.DeleteGlobal, OpReg(v.reg), try self.AtomK(p.atom))
                return v
            }
            return try self.LoadSimple(ops.Op.LdFalse, dst)
        }
        _ {
            try self.Discard(arg)
            return try self.LoadSimple(ops.Op.LdTrue, dst)
        }
    }
}

// Prism's operator codes (prism.TokenKindToOpCode).
const AstPlus: u32 = 17
const AstMinus: u32 = 18
const AstBang: u32 = 42
const AstTilde: u32 = 43
const AstDelete: u32 = 44
const AstVoid: u32 = 45
const AstTypeof: u32 = 46
const AstInc: u32 = 47
const AstAndAnd: u32 = 39
const AstOrOr: u32 = 40
const AstNullish: u32 = 41
const AstAndAssign: u32 = 14
const AstOrAssign: u32 = 15
const AstNullishAssign: u32 = 16

// The opcode of a binary operator code, or none (13.6 to 13.12).
BinaryOp(code: u32): ?ops.Op {
    return match code {
        17 { some(ops.Op.Add) }
        18 { some(ops.Op.Sub) }
        19 { some(ops.Op.Mul) }
        20 { some(ops.Op.Div) }
        21 { some(ops.Op.Mod) }
        22 { some(ops.Op.Exp) }
        23 { some(ops.Op.Shl) }
        24 { some(ops.Op.Sar) }
        25 { some(ops.Op.Shr) }
        26 { some(ops.Op.Lt) }
        27 { some(ops.Op.Le) }
        28 { some(ops.Op.Gt) }
        29 { some(ops.Op.Ge) }
        30 { some(ops.Op.In) }
        31 { some(ops.Op.InstanceOf) }
        32 { some(ops.Op.Eq) }
        33 { some(ops.Op.Ne) }
        34 { some(ops.Op.StrictEq) }
        35 { some(ops.Op.StrictNe) }
        36 { some(ops.Op.BitAnd) }
        37 { some(ops.Op.BitXor) }
        38 { some(ops.Op.BitOr) }
        _ { none }
    }
}

// The binary opcode of a compound assignment operator code (`+=` is 2 ... `^=` is 13).
CompoundOp(code: u32): ?ops.Op {
    return match code {
        2 { some(ops.Op.Add) }
        3 { some(ops.Op.Sub) }
        4 { some(ops.Op.Mul) }
        5 { some(ops.Op.Div) }
        6 { some(ops.Op.Mod) }
        7 { some(ops.Op.Exp) }
        8 { some(ops.Op.Shl) }
        9 { some(ops.Op.Sar) }
        10 { some(ops.Op.Shr) }
        11 { some(ops.Op.BitAnd) }
        12 { some(ops.Op.BitOr) }
        13 { some(ops.Op.BitXor) }
        _ { none }
    }
}

// A binary operator (13.6 to 13.12): `a + 1` and `a - 1` take the immediate forms.
FnGen.Binary(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    ex := int(n.a)
    code := self.br.extra[ex]
    lhs := self.br.extra[ex + 1]
    rhs := self.br.extra[ex + 2]
    op := BinaryOp(code) else {
        fail GenInternal(pos: n.pos)
    }
    if self.br.nodes[int(lhs)].kind == prism.NodeKind.PrivateIdentRef {
        ln := self.br.nodes[int(lhs)]
        o := try self.Expr(rhs, none)
        k := try self.PrivateKey(ln.a, ln.pos)
        self.Release(k)
        self.Release(o)
        v := try self.Dest(dst)
        try self.S3(ops.Op.HasPrivate, OpReg(v.reg), OpReg(o.reg), OpReg(k.reg))
        return v
    }
    return try self.BinaryOf(op, lhs, rhs, dst)
}

// `op` over the values of `lhs` and `rhs`, left first.
FnGen.BinaryOf(mut self, op: ops.Op, lhs: u32, rhs: u32, dst: ?u32): GenError!Val {
    a := try self.Operand(lhs, rhs)
    if imm := self.SmallInt(rhs) {
        if op == ops.Op.Add || op == ops.Op.Sub {
            self.Release(a)
            v := try self.Dest(dst)
            iop := if op == ops.Op.Add { ops.Op.AddImm } else { ops.Op.SubImm }
            try self.S3(iop, OpReg(v.reg), OpReg(a.reg), OpImm(imm))
            return v
        }
    }
    b := try self.Expr(rhs, none)
    self.Release(b)
    self.Release(a)
    v := try self.Dest(dst)
    try self.S3(op, OpReg(v.reg), OpReg(a.reg), OpReg(b.reg))
    return v
}

// The value of an integer literal that fits an Imm operand, if `node` is one.
FnGen.SmallInt(&self, node: u32): ?i32 {
    n := self.br.nodes[int(node)]
    if n.kind != prism.NodeKind.LiteralNum {
        return none
    }
    return Int32Of(self.unit.lits.numbers.Items()[int(n.a)].val)
}

// `&&`, `||` and `??` (13.13): the left value, kept unless the right one is needed.
FnGen.Logical(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    ex := int(n.a)
    code := self.br.extra[ex]
    v := try self.Dest(dst)
    _ = try self.Expr(self.br.extra[ex + 1], some(v.reg))
    end := try self.Label()
    try self.SkipUnless(code, v.reg, end)
    _ = try self.Expr(self.br.extra[ex + 2], some(v.reg))
    try self.Bind(end)
    return v
}

// Jumps to `end` when the logical operator `code` keeps the left value `reg`: `&&` keeps a
// falsy one, `||` a truthy one, `??` one that is neither undefined nor null.
FnGen.SkipUnless(mut self, code: u32, reg: u32, end: LabelId): GenError!void {
    if code == AstAndAnd || code == AstAndAssign {
        try self.CondJump(ops.Op.JmpFalse, reg, end)
    } else if code == AstOrOr || code == AstOrAssign {
        try self.CondJump(ops.Op.JmpTrue, reg, end)
    } else {
        t := try self.Temp()
        try self.E2(ops.Op.IsUndefOrNull, OpReg(t), OpReg(reg))
        try self.CondJump(ops.Op.JmpFalse, t, end)
        self.Free(t)
    }
}

// `test ? a : b` (13.14).
FnGen.Conditional(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    els := try self.Label()
    end := try self.Label()
    try self.JumpIf(n.a, els, false)
    v := try self.Dest(dst)
    ex := int(n.b)
    _ = try self.Expr(self.br.extra[ex], some(v.reg))
    try self.Jump(end)
    try self.Bind(els)
    _ = try self.Expr(self.br.extra[ex + 1], some(v.reg))
    try self.Bind(end)
    return v
}

// Evaluates the condition `test_n` and jumps to `target` when its truth (ToBoolean) is `when`.
// `!`, `&&`, `||` and parentheses branch directly and make no value (13.5.7, 13.13): `a && b`
// jumps to a false target from either operand, and skips past `b` to a true one when `a` is
// false; `||` the other way round.
FnGen.JumpIf(mut self, test_n: u32, target: LabelId, when: bool): GenError!void {
    n := self.br.nodes[int(test_n)]
    prev := try self.Enter(n.pos)
    defer self.Leave(prev)
    if n.kind == prism.NodeKind.ParenExpr {
        try self.JumpIf(n.a, target, when)
        return
    }
    if n.kind == prism.NodeKind.UnaryExpr && n.a == AstBang {
        try self.JumpIf(n.b, target, !when)
        return
    }
    if n.kind == prism.NodeKind.LogicalExpr {
        ex := int(n.a)
        code := self.br.extra[ex]
        if code == AstAndAnd || code == AstOrOr {
            // The left operand's truth that decides the whole: false for `&&`, true for `||`.
            decides := code == AstOrOr
            if when == decides {
                try self.JumpIf(self.br.extra[ex + 1], target, when)
            } else {
                skip := try self.Label()
                try self.JumpIf(self.br.extra[ex + 1], skip, decides)
                try self.JumpIf(self.br.extra[ex + 2], target, when)
                try self.Bind(skip)
                return
            }
            try self.JumpIf(self.br.extra[ex + 2], target, when)
            return
        }
    }
    c := try self.Expr(test_n, none)
    self.Release(c)
    try self.CondJump(if when { ops.Op.JmpTrue } else { ops.Op.JmpFalse }, c.reg, target)
}

// `++` and `--` (13.4): prefix stores and yields the new value; postfix yields ToNumeric of the
// old value and stores its increment.
FnGen.Update(mut self, n: prism.AstNode, dst: ?u32): GenError!Val {
    return try self.UpdateOf(n, dst, n.flags & prism.NodeFlagPostfix != 0)
}

// The update `n` as a postfix one when `postfix`, else as a prefix one.
FnGen.UpdateOf(mut self, n: prism.AstNode, dst: ?u32, postfix: bool): GenError!Val {
    op := if n.a == AstInc { ops.Op.Inc } else { ops.Op.Dec }
    target := UnwrapParens(self.br, n.b)
    if self.br.nodes[int(target)].kind == prism.NodeKind.CallExpr {
        return try self.RejectCallTarget(target, dst)
    }
    if self.br.nodes[int(target)].kind == prism.NodeKind.IdentRef {
        p := try self.PlaceOfRef(target)
        if p.kind == PlaceKind.Dynamic {
            v := try self.Dest(dst)
            ref := try self.ResolveDynamic(&p)
            try self.UpdateRef(op, v.reg, &ref, postfix)
            self.CloseRef(&ref)
            return v
        }
        if dst.IsNone() && !postfix {
            // `++x` on a register binding is one instruction in place.
            if r := self.DirectTarget(&p) {
                try self.S2(op, OpReg(r), OpReg(r))
                try self.Store(&p, r)
                return Val(reg: r, temp: false)
            }
        }
        v := try self.Dest(dst)
        old := try self.Load(&p, none)
        u := try self.Bump(op, v.reg, old.reg, postfix)
        try self.Store(&p.AfterRead(), u)
        try self.EndBump(u, v.reg, old)
        return v
    }
    v := try self.Dest(dst)
    ref := try self.OpenRef(target, none)
    try self.UpdateRef(op, v.reg, &ref, postfix)
    self.CloseRef(&ref)
    return v
}

FnGen.UpdateRef(mut self, op: ops.Op, dst: u32, ref: &Ref, postfix: bool): GenError!void {
    old := try self.RefGet(ref, none)
    u := try self.Bump(op, dst, old.reg, postfix)
    try self.RefSet(ref, u)
    try self.EndBump(u, dst, old)
}

// The update's arithmetic: the result goes to `res`; returns the register holding the value to
// store, a fresh temporary for postfix.
FnGen.Bump(mut self, op: ops.Op, res: u32, old: u32, postfix: bool): GenError!u32 {
    if !postfix {
        try self.S2(op, OpReg(res), OpReg(old))
        return res
    }
    try self.S2(ops.Op.ToNumeric, OpReg(res), OpReg(old))
    u := try self.Temp()
    try self.S2(op, OpReg(u), OpReg(res))
    return u
}

// Frees the update's temporaries, newest first.
FnGen.EndBump(mut self, u: u32, res: u32, old: Val): GenError!void {
    if u != res {
        self.Free(u)
    }
    self.Release(old)
}

// The node under any parentheses.
UnwrapParens(br: &prism.BodyRecord, node: u32): u32 {
    var cur := node
    for br.nodes[int(cur)].kind == prism.NodeKind.ParenExpr {
        cur = br.nodes[int(cur)].a
    }
    return cur
}
