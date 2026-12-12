// Constant folding (engine docs 5.8, section 1.2, J2, J6), stepped (8.3): one forward walk over the reachable
// blocks in reverse post-order, each block's list in order, so every operand is folded before its users (a phi's
// back-edge operand aside: phis are copy propagation's). A pure node whose operands are all constants becomes, in
// place, the constant of its value (`LinEval`): no new node, no forwarding. A checked int32 op on constants whose
// check holds becomes its constant and loses its exit; one whose check fails stays and exits. A `Guard` on a constant
// 1 and a `CheckBounds` on constants that pass are removed. A `Select` on a constant condition forwards to the operand
// it picks and is removed. Nothing else is folded: addresses (whose bases are run-time values), references (J5's
// `const_refs` are the lowering's to list, so a `ConstIndex32` is never an operand: `LinConstValue`), the Cage's masks
// (J35's rows read them) and the memory ops. O(nodes); one unit of budget is one node.

import helios_ir
import layout
import oct_heap.word
import std.math

/// Constant folding, in stepped form.
export view struct LinConstFold {
    order: []helios_ir.BlockId
    // The next block's index in `order`, and the next node of the current block (NoNode: start the block).
    at: int
    next: helios_ir.NodeId
    started: bool
    preserve_spectre: bool
    protected: []bool
    /// The number of nodes folded or removed (for tests and the compile's statistics).
    export changed: int
}

/// The pass's state for `g`, in `a`: the reverse post-order of `g`'s reachable blocks (O(blocks + edges), computed
/// once here, before the first step).
export LinConstFold.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LinConstFold from a {
    return try LinConstFold.NewWithSpectre(a, g, false)
}

/// Constant folding with explicit `preserve_spectre`: when true, Spectre index masks and bounds checks are preserved.
export LinConstFold.NewWithSpectre(a: &Arena, g: &helios_ir.Graph, preserve_spectre: bool): layout.CompileError!LinConstFold from a {
    rpo := try helios_ir.ComputeRpo(g, a)
    protected := if preserve_spectre {
        try HeliosSpectreProtectedNodes(a, g)
    } else {
        (a.Slice[bool](0) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) })[..]
    }
    return LinConstFold(order: rpo.order, at: 0, next: helios_ir.NoNode, started: false,
        preserve_spectre: preserve_spectre, protected: protected, changed: 0)
}

// The constant values of the first two operands of `n`, or none when one of them is not a constant. An op with one
// operand gives 0 for the second.
LinOperands(g: &helios_ir.Graph, n: helios_ir.NodeId): ?[2]u64 {
    k := g.InputCount(n)
    if k == 0 || k > 2 {
        return none
    }
    a := LinConstValue(g, g.Input(n, 0)) else { return none }
    if k == 1 {
        return some([a, 0])
    }
    b := LinConstValue(g, g.Input(n, 1)) else { return none }
    return some([a, b])
}

// Turns `n` into the constant `v` of its representation, in place: no operands, no exit, a pure op.
LinBecomeConst(g: mut helios_ir.Graph, n: helios_ir.NodeId, v: u64): layout.CompileError!bool {
    op := LinConstOp(g.RepOf(n)) else { return false }
    try g.SetOp(n, op)
    try g.SetInputs(n, helios_ir.NoInputs)
    try g.SetImm(n, v)
    try g.SetFlags(n, 0)
    try g.SetLocs(n, helios_ir.LocSet.Empty())
    return true
}

// Exact static result of `TagTest(x, #kind)`, or none when dynamic. Respects V8 canonicalization for `BoxFloat64`.
LinFoldTagTest(g: &helios_ir.Graph, x: helios_ir.NodeId, kind: helios_ir.TagKind): ?bool {
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) {
        return none
    }
    nd := g.NodeAt(x)
    return match nd.op {
        .BoxInt32 {
            some(kind == helios_ir.TagKind.Int32 || kind == helios_ir.TagKind.Number)
        }
        .BoxUint32 {
            match kind {
                .Number { some(true) }
                .Int32 | .Double { none }
                _ { some(false) }
            }
        }
        .BoxFloat64 {
            match kind {
                .Number { some(true) }
                .Int32 | .Double {
                    if g.InputCount(x) == 1 {
                        y := g.Input(x, 0)
                        if y != helios_ir.NoNode && int(y) < g.NodeCount() && g.Op(y) == helios_ir.Op.ConstFloat64 {
                            if LinIsInt32(f64.FromBits(g.NodeAt(y).imm)) {
                                // Int32-valued doubles stay dynamic (`BoxFloat64` preserves raw double encoding on x64).
                                none
                            } else {
                                some(kind == helios_ir.TagKind.Double)
                            }
                        } else {
                            none
                        }
                    } else {
                        none
                    }
                }
                _ { some(false) }
            }
        }
        .BoxBit {
            some(kind == helios_ir.TagKind.Boolean)
        }
        .BoxIndex {
            bk := Cast[helios_ir.TagKind](Trunc[u8](nd.imm))
            some(kind == bk || kind == helios_ir.TagKind.Reference)
        }
        .ConstTagged {
            w := nd.imm
            if word.IsReference(w) {
                none
            } else {
                res := match kind {
                    .Int32 { word.IsInt32(w) }
                    .Double { word.IsDouble(w) }
                    .Number { word.IsNumber(w) }
                    .Undefined { word.IsUndefined(w) }
                    .Null { word.IsNull(w) }
                    .Nullish { word.IsUndefined(w) || word.IsNull(w) }
                    .Boolean { word.IsBoolean(w) }
                    .Hole { w == word.Hole }
                    .Sentinel { word.IsSentinel(w) }
                    .Term { word.IsTerm(w) }
                    .Object | .String | .Symbol | .BigInt | .Reference { false }
                }
                some(res)
            }
        }
        _ { none }
    }
}

// Signed int32 constant value of `x`, or none.
LinConstI32(g: &helios_ir.Graph, x: helios_ir.NodeId): ?i32 {
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) || g.Op(x) != helios_ir.Op.ConstInt32 {
        return none
    }
    return some(Trunc[i32](g.NodeAt(x).imm))
}

// Unsigned word64 constant value of `x`, or none.
LinConstW64(g: &helios_ir.Graph, x: helios_ir.NodeId): ?u64 {
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) || g.Op(x) != helios_ir.Op.ConstWord64 {
        return none
    }
    return some(g.NodeAt(x).imm)
}

// True when `target` is a singleton tagged literal (`Null`, `Undefined`, `True`, or `False`) that value `x` can
// statically never equal (bounded 1-level check for non-self-recursive `Phi`s of incompatible inputs).
LinTaggedIncompat(g: &helios_ir.Graph, raw: helios_ir.NodeId, target: u64, depth: int): bool {
    x := IvStrip(g, raw)
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) {
        return false
    }
    is_nullish := target == word.Null || target == word.Undefined
    return match g.Op(x) {
        .BoxIndex | .BoxInt32 | .BoxUint32 | .BoxFloat64 { true }
        .BoxBit { is_nullish }
        .ConstTagged {
            w := g.NodeAt(x).imm
            (word.IsInt32(w) || word.IsSpecial(w) || word.IsValidBoxedDouble(w)) && w != target
        }
        .Phi {
            if depth > 0 || g.InputCount(x) == 0 {
                return false
            }
            for k in 0..g.InputCount(x) {
                inp := g.Input(x, k)
                if inp == x || !LinTaggedIncompat(g, inp, target, depth + 1) {
                    return false
                }
            }
            true
        }
        _ { false }
    }
}

// True when `n` is a singleton `ConstTagged` (`Null`, `Undefined`, `True`, or `False`).
LinSingletonTagged(g: &helios_ir.Graph, n: helios_ir.NodeId): ?u64 {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) || g.Op(n) != helios_ir.Op.ConstTagged {
        return none
    }
    w := g.NodeAt(n).imm
    if w == word.Null || w == word.Undefined || w == word.True || w == word.False {
        return some(w)
    }
    return none
}

// Reassociates wrapping `Int32Add(Int32Add(x, c1), c2)` -> `Int32Add(x, c1 +% c2)` (never checked/float).
LinReassocInt32Add(g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!bool {
    if g.InputCount(n) != 2 || g.RepOf(n) != helios_ir.Rep.Int32 {
        return false
    }
    a := g.Input(n, 0)
    b := g.Input(n, 1)
    ca := LinConstI32(&*g, a)
    cb := LinConstI32(&*g, b)
    if ca.IsSome() == cb.IsSome() {
        return false
    }
    c2 := if v := ca { v } else { cb else { 0 } }
    inner := if ca.IsSome() { b } else { a }
    if inner == helios_ir.NoNode || int(inner) >= g.NodeCount() || g.IsDead(inner) ||
        g.Op(inner) != helios_ir.Op.Int32Add || g.InputCount(inner) != 2 || g.RepOf(inner) != helios_ir.Rep.Int32 {
        return false
    }
    ia := g.Input(inner, 0)
    ib := g.Input(inner, 1)
    ica := LinConstI32(&*g, ia)
    icb := LinConstI32(&*g, ib)
    if ica.IsSome() == icb.IsSome() {
        return false
    }
    c1 := if v := ica { v } else { icb else { 0 } }
    x := if ica.IsSome() { ib } else { ia }
    if x == helios_ir.NoNode || x == n || int(x) >= g.NodeCount() || g.IsDead(x) || g.RepOf(x) != helios_ir.Rep.Int32 {
        return false
    }
    sum := c1 +% c2
    if cx := LinConstI32(&*g, x) {
        return try LinBecomeConst(g, n, u64(Trunc[u32](cx +% sum)))
    }
    if sum == 0 {
        try g.ReplaceUses(n, x)
        try g.Remove(n)
        return true
    }
    new_c := try g.InsertBefore(n, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, helios_ir.NoInputs)
    try g.SetImm(new_c, u64(Trunc[u32](sum)))
    try g.SetInputs(n, &[x, new_c])
    return true
}

// Reassociates wrapping `Word64Add(Word64Add(x, c1), c2)` -> `Word64Add(x, c1 +% c2)`.
LinReassocWord64Add(g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!bool {
    if g.InputCount(n) != 2 || g.RepOf(n) != helios_ir.Rep.Word64 {
        return false
    }
    a := g.Input(n, 0)
    b := g.Input(n, 1)
    ca := LinConstW64(&*g, a)
    cb := LinConstW64(&*g, b)
    if ca.IsSome() == cb.IsSome() {
        return false
    }
    c2 := if v := ca { v } else { cb else { 0 } }
    inner := if ca.IsSome() { b } else { a }
    if inner == helios_ir.NoNode || int(inner) >= g.NodeCount() || g.IsDead(inner) ||
        g.Op(inner) != helios_ir.Op.Word64Add || g.InputCount(inner) != 2 || g.RepOf(inner) != helios_ir.Rep.Word64 {
        return false
    }
    ia := g.Input(inner, 0)
    ib := g.Input(inner, 1)
    ica := LinConstW64(&*g, ia)
    icb := LinConstW64(&*g, ib)
    if ica.IsSome() == icb.IsSome() {
        return false
    }
    c1 := if v := ica { v } else { icb else { 0 } }
    x := if ica.IsSome() { ib } else { ia }
    if x == helios_ir.NoNode || x == n || int(x) >= g.NodeCount() || g.IsDead(x) || g.RepOf(x) != helios_ir.Rep.Word64 {
        return false
    }
    sum := c1 +% c2
    if cx := LinConstW64(&*g, x) {
        return try LinBecomeConst(g, n, cx +% sum)
    }
    if sum == 0 {
        try g.ReplaceUses(n, x)
        try g.Remove(n)
        return true
    }
    new_c := try g.InsertBefore(n, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, helios_ir.NoInputs)
    try g.SetImm(new_c, sum)
    try g.SetInputs(n, &[x, new_c])
    return true
}

// An Int32 times a small integer has at most 53 significant bits.
// Only replace the ToInt32 consumer. Other uses, including exit frames,
// must keep the original double and its sign of zero.
LinFoldTruncatedMul(g: mut helios_ir.Graph, n: helios_ir.NodeId, mul: helios_ir.NodeId): layout.CompileError!bool {
    max_factor := 4194304.0 // 2^(53 - 31)
    for side in 0..2 {
        x := g.Resolve(g.Input(mul, side))
        c := g.Resolve(g.Input(mul, 1 - side))
        if x == helios_ir.NoNode || c == helios_ir.NoNode || int(x) >= g.NodeCount() || int(c) >= g.NodeCount() ||
            g.IsDead(x) || g.IsDead(c) || g.Op(x) != helios_ir.Op.Int32ToFloat64 || g.InputCount(x) != 1 ||
            g.Op(c) != helios_ir.Op.ConstFloat64 {
            continue
        }
        k := f64.FromBits(g.NodeAt(c).imm)
        if k < -max_factor || k > max_factor || !LinIsInt32(k) {
            return false
        }
        value := g.Input(x, 0)
        factor := try g.InsertBefore(n, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, helios_ir.NoInputs)
        try g.SetImm(factor, LinOfI32(math.WrapI32(k)))
        try g.SetOp(n, helios_ir.Op.Int32Mul)
        try g.SetInputs(n, &[value, factor])
        return true
    }
    return false
}

// Folds node `n` if it can; true when it changed the graph. A node an earlier pass forwarded has no use left and is
// not looked at.
LinFoldNode(g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!bool {
    if g.NodeAt(n).forward != helios_ir.NoNode {
        return false
    }
    op := g.Op(n)
    // All signed Int32 values survive a round trip through binary64.
    if op == helios_ir.Op.TruncateFloat64ToInt32 && g.InputCount(n) == 1 {
        widen := g.Resolve(g.Input(n, 0))
        if widen == helios_ir.NoNode || int(widen) >= g.NodeCount() || g.IsDead(widen) {
            return false
        }
        if g.Op(widen) == helios_ir.Op.Float64Mul && g.InputCount(widen) == 2 {
            return try LinFoldTruncatedMul(g, n, widen)
        }
        if g.Op(widen) == helios_ir.Op.Int32ToFloat64 && g.InputCount(widen) == 1 {
            try g.ReplaceUses(n, g.Input(widen, 0))
            try g.Remove(n)
            return true
        }
    }
    if op == helios_ir.Op.Select {
        // J2: a malformed select (fewer than its three operands) is left alone.
        if g.InputCount(n) != 3 {
            return false
        }
        t_arm := g.Input(n, 1)
        f_arm := g.Input(n, 2)
        if t_arm != helios_ir.NoNode && t_arm == f_arm {
            try g.ReplaceUses(n, t_arm)
            try g.Remove(n)
            return true
        }
        cond := IvStrip(&*g, g.Resolve(g.Input(n, 0)))
        var cv := LinConstValue(&*g, cond)
        if cv.IsNone() && cond != helios_ir.NoNode && int(cond) < g.NodeCount() && !g.IsDead(cond) &&
            g.Op(cond) == helios_ir.Op.BitNot && g.InputCount(cond) == 1 {
            if ic := LinConstValue(&*g, IvStrip(&*g, g.Resolve(g.Input(cond, 0)))) {
                cv = some(if ic != 0 { u64(0) } else { u64(1) })
            }
        }
        c := cv else { return false }
        pick := if c != 0 { t_arm } else { f_arm }
        if pick == helios_ir.NoNode {
            return false
        }
        // Every use, frame states included, now names `pick`, so the select goes at once.
        try g.ReplaceUses(n, pick)
        try g.Remove(n)
        return true
    }
    if op == helios_ir.Op.Guard || op == helios_ir.Op.CheckBounds {
        vals := LinOperands(&*g, n) else { return false }
        pass := if op == helios_ir.Op.Guard { vals[0] != 0 } else { LinU32(vals[0]) < LinU32(vals[1]) }
        if !pass {
            return false
        }
        try g.Remove(n)
        return true
    }
    if op == helios_ir.Op.TagTest && g.InputCount(n) == 1 {
        kind := Cast[helios_ir.TagKind](Trunc[u8](g.NodeAt(n).imm))
        if res := LinFoldTagTest(&*g, g.Input(n, 0), kind) {
            return try LinBecomeConst(g, n, if res { 1 } else { 0 })
        }
    }
    if op == helios_ir.Op.CheckTag && g.InputCount(n) == 1 {
        kind := Cast[helios_ir.TagKind](Trunc[u8](g.NodeAt(n).imm))
        if res := LinFoldTagTest(&*g, g.Input(n, 0), kind) {
            if res {
                try g.Remove(n)
                return true
            }
        }
    }
    if (op == helios_ir.Op.UnboxInt32 || op == helios_ir.Op.UnboxFloat64 || op == helios_ir.Op.UnboxBit) && g.InputCount(n) == 1 {
        x := g.Input(n, 0)
        if x != helios_ir.NoNode && int(x) < g.NodeCount() && !g.IsDead(x) && g.Op(x) == helios_ir.Op.ConstTagged {
            w := g.NodeAt(x).imm
            if op == helios_ir.Op.UnboxInt32 && word.IsInt32(w) {
                return try LinBecomeConst(g, n, u64(Trunc[u32](word.UnboxInt32(w))))
            }
            if op == helios_ir.Op.UnboxFloat64 && word.IsNumber(w) {
                bits := if word.IsInt32(w) { f64(word.UnboxInt32(w)).Bits() } else { word.UnboxDouble(w).Bits() }
                return try LinBecomeConst(g, n, bits)
            }
            if op == helios_ir.Op.UnboxBit && word.IsBoolean(w) {
                return try LinBecomeConst(g, n, if w == word.True { 1 } else { 0 })
            }
        }
    }
    if op == helios_ir.Op.UnboxIndex && g.InputCount(n) == 1 {
        x := g.Resolve(g.Input(n, 0))
        if x != helios_ir.NoNode && int(x) < g.NodeCount() && !g.IsDead(x) &&
            g.Op(x) == helios_ir.Op.BoxIndex && g.InputCount(x) == 1 {
            inner := g.Resolve(g.Input(x, 0))
            if inner != helios_ir.NoNode && !g.IsDead(inner) && g.RepOf(inner) == g.RepOf(n) {
                try g.ReplaceUses(n, inner)
                try g.Remove(n)
                return true
            }
        }
    }
    if op == helios_ir.Op.ToBoolean && g.InputCount(n) == 1 {
        x := g.Input(n, 0)
        if x != helios_ir.NoNode && int(x) < g.NodeCount() && g.Op(x) == helios_ir.Op.BoxBit && g.InputCount(x) == 1 {
            b := g.Input(x, 0)
            if b != helios_ir.NoNode && g.RepOf(b) == helios_ir.Rep.Bit {
                try g.ReplaceUses(n, b)
                try g.Remove(n)
                return true
            }
        }
    }
    if op == helios_ir.Op.BitOr && g.InputCount(n) == 2 {
        a := g.Input(n, 0)
        b := g.Input(n, 1)
        ca := LinConstValue(&*g, a)
        cb := LinConstValue(&*g, b)
        if (ca.IsSome() && (ca else { 0 }) != 0) || (cb.IsSome() && (cb else { 0 }) != 0) {
            return try LinBecomeConst(g, n, 1)
        }
        if ca.IsSome() && (ca else { 1 }) == 0 && b != helios_ir.NoNode {
            try g.ReplaceUses(n, b)
            try g.Remove(n)
            return true
        }
        if cb.IsSome() && (cb else { 1 }) == 0 && a != helios_ir.NoNode {
            try g.ReplaceUses(n, a)
            try g.Remove(n)
            return true
        }
    }
    if op == helios_ir.Op.BitAnd && g.InputCount(n) == 2 {
        a := g.Input(n, 0)
        b := g.Input(n, 1)
        ca := LinConstValue(&*g, a)
        cb := LinConstValue(&*g, b)
        if (ca.IsSome() && (ca else { 1 }) == 0) || (cb.IsSome() && (cb else { 1 }) == 0) {
            return try LinBecomeConst(g, n, 0)
        }
        if ca.IsSome() && (ca else { 0 }) != 0 && b != helios_ir.NoNode {
            try g.ReplaceUses(n, b)
            try g.Remove(n)
            return true
        }
        if cb.IsSome() && (cb else { 0 }) != 0 && a != helios_ir.NoNode {
            try g.ReplaceUses(n, a)
            try g.Remove(n)
            return true
        }
    }
    if op == helios_ir.Op.Int32MulNotMinusZero && g.InputCount(n) == 2 {
        a := g.Input(n, 0)
        b := g.Input(n, 1)
        ca := LinConstI32(&*g, a)
        cb := LinConstI32(&*g, b)
        if a == b || (ca.IsSome() && (ca else { 0 }) > 0) || (cb.IsSome() && (cb else { 0 }) > 0) {
            return try LinBecomeConst(g, n, 1)
        }
    }
    if op == helios_ir.Op.Int32DivNotMinusZero && g.InputCount(n) == 2 {
        ca := LinConstI32(&*g, g.Input(n, 0))
        cb := LinConstI32(&*g, g.Input(n, 1))
        if (cb.IsSome() && (cb else { 0 }) > 0) || (ca.IsSome() && (ca else { 0 }) != 0) {
            return try LinBecomeConst(g, n, 1)
        }
    }
    if op == helios_ir.Op.Int32ModNotMinusZero && g.InputCount(n) == 2 {
        ca := LinConstI32(&*g, g.Input(n, 0))
        if ca.IsSome() && (ca else { -1 }) >= 0 {
            return try LinBecomeConst(g, n, 1)
        }
    }
    if op == helios_ir.Op.TaggedEq && g.InputCount(n) == 2 {
        a := g.Input(n, 0)
        b := g.Input(n, 1)
        if a != helios_ir.NoNode && a == b && !g.IsDead(a) {
            return try LinBecomeConst(g, n, 1)
        }
        if tw := LinSingletonTagged(&*g, b) {
            if LinTaggedIncompat(&*g, a, tw, 0) {
                return try LinBecomeConst(g, n, 0)
            }
        }
        if tw := LinSingletonTagged(&*g, a) {
            if LinTaggedIncompat(&*g, b, tw, 0) {
                return try LinBecomeConst(g, n, 0)
            }
        }
    }
    if op == helios_ir.Op.Int32Add {
        if try LinReassocInt32Add(g, n) {
            return true
        }
    }
    if op == helios_ir.Op.Word64Add {
        if try LinReassocWord64Add(g, n) {
            return true
        }
    }
    info := helios_ir.Info(op)
    check := LinCheckOf(op)
    if !info.pure && check.IsNone() {
        return false
    }
    vals := LinOperands(&*g, n) else { return false }
    if pred := check {
        // A checked op folds only when its check holds; otherwise it exits on every run and stays.
        holds := LinEval(pred, vals[0], vals[1]) else { return false }
        if holds == 0 {
            return false
        }
    }
    v := LinEval(op, vals[0], vals[1]) else { return false }
    return try LinBecomeConst(g, n, v)
}

impl SteppedPass for LinConstFold {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        for left > 0 {
            if !self.started {
                if self.at >= self.order.Len() {
                    return StepResult.Done
                }
                self.next = g.First(self.order[self.at])
                self.started = true
            }
            n := self.next
            if n == helios_ir.NoNode {
                self.at += 1
                self.started = false
                continue
            }
            // The successor first: folding may remove `n` from its list.
            self.next = g.Next(n)
            op := g.Op(n)
            skip := self.preserve_spectre && (op == helios_ir.Op.Guard || op == helios_ir.Op.CheckBounds ||
                (int(n) < self.protected.Len() && self.protected[int(n)]))
            if !skip && (try LinFoldNode(g, n)) {
                self.changed += 1
            }
            left -= 1
        }
        return StepResult.More
    }
}
