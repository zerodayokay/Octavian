// The interpreter's skeleton semantics (L7-31; see interp.mk): parameters, checks, memory, allocations and calls
// over the model heap, each from its op's definition (`helios_ir.Op`'s variant lines).

import helios_ir
import layout
import oct_heap.cage
import oct_heap.word

// The operand values of `n`, up to three, or none when one has no value.
InterpMachine.Args(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!?[3]u64 {
    var ops: [3]u64 = [0; 3]
    k := if g.InputCount(n) < 3 { g.InputCount(n) } else { 3 }
    for i in 0..k {
        ops[i] = try self.Value(g, g.Input(n, i)) else { return none }
    }
    return some(ops)
}

// Executes placed non-terminator node `n`.
InterpMachine.Exec(mut self, a: &Arena, g: &helios_ir.Graph, m: mut Model, n: helios_ir.NodeId): layout.CompileError!InterpStep from a {
    m.fuel -= 1
    if m.fuel < 0 {
        return InterpStep.Halt(o: InterpEnded(OutcomeKind.OutOfFuel, n, ""))
    }
    op := g.Op(n)
    info := helios_ir.Info(op)
    if InterpIsVector(op) {
        return InterpStep.Halt(o: InterpEnded(OutcomeKind.Unsupported, n, ""))
    }
    // The semantics read an op's fixed operands by index, and `Graph.Input` does not bound it (G1).
    if !InterpArityOk(g, n) {
        return InterpStep.Halt(o: InterpMalformed(n, "HELIOS_IR_INTERP_SENTINEL: a node with another operand count than its op's"))
    }
    if info.effect == helios_ir.Effect.Pure {
        v := try self.PureValue(g, n) else { return InterpStep.Halt(o: InterpMalformed(n, "HELIOS_IR_INTERP_SENTINEL: a pure node with no value")) }
        self.Set(g, n, v)
        return InterpStep.Next
    }
    ops := try self.Args(g, n) else { return InterpStep.Halt(o: InterpMalformed(n, "HELIOS_IR_INTERP_SENTINEL: an operand with no value")) }
    return match info.effect {
        .Check { try self.ExecCheck(a, g, m, n, ops) }
        .Read | .Write { try self.ExecMemory(a, g, m, n, ops) }
        .Alloc { try self.ExecAlloc(a, g, m, n) }
        .Call { self.ExecCall(a, g, m, n) }
        .Pure { InterpStep.Next }
    }
}

// True when `n` has as many operands as its op's row allows: its fixed ones, and more only for a variadic op.
InterpArityOk(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    info := helios_ir.Info(g.Op(n))
    k := g.InputCount(n)
    return k >= int(info.fixed) && (info.Variadic() || k == int(info.fixed))
}

// True for the vector ops of 12 6.10, which the model does not evaluate.
InterpIsVector(op: helios_ir.Op): bool {
    return u16(op) >= u16(helios_ir.Op.VecLoad)
}

// A check passes or exits with its kind and frame state; an overflow-checked op also gives its value.
InterpMachine.ExecCheck(mut self, a: &Arena, g: &helios_ir.Graph, m: mut Model, n: helios_ir.NodeId, ops: [3]u64): layout.CompileError!InterpStep from a {
    nd := g.NodeAt(n)
    obj := ops[0] & 0xFFFF_FFFF
    // The index a closure or typed-array check reads its header through: the reference word's cage index.
    any := helios_ir.LocSet.Unknown()
    var poly_off: u64 = 0
    pass: bool = match nd.op {
        .Guard { ops[0] != 0 }
        .CheckTag { TagIs(InterpTagOf(nd.imm) else { helios_ir.TagKind.Reference }, ops[0]) }
        .CheckShape { InterpInRun(g.ExtraRun(nd.imm), m.Read(ModelClass.Header, obj, HeaderShape, any)) }
        .CheckElementsKind { (m.Read(ModelClass.Header, obj, HeaderKind, any) & u64(cage.KindMask)) == nd.imm }
        .CheckBounds { (ops[0] & 0xFFFF_FFFF) < (ops[1] & 0xFFFF_FFFF) }
        .CheckNotHole { ops[0] != word.Hole }
        .CheckFunction { m.Read(ModelClass.Header, obj, HeaderFunction, any) == nd.imm }
        .CheckSameRealm { m.Read(ModelClass.Header, obj, HeaderRealm, any) == ModelRealm }
        .CheckNotDetached { m.Read(ModelClass.Header, obj, HeaderDetached, any) == 0 }
        .CheckBrandRange { InterpInRange(m.Read(ModelClass.Header, obj, HeaderBrand, any), nd.imm) }
        .LoadPropPoly {
            sid := m.Read(ModelClass.Header, obj, HeaderShape, any) & 0xFFFF_FFFF
            pairs := g.ExtraRun(nd.imm)
            var matched := false
            var pi := 0
            for pi + 1 < pairs.Len() {
                if u64(pairs[pi]) == sid {
                    poly_off = u64(pairs[pi + 1])
                    matched = true
                    break
                }
                pi += 2
            }
            matched
        }
        .LoadPropMega { false }
        .Int32AddChecked { InterpHolds(helios_ir.Op.Int32AddFits, ops[0], ops[1]) }
        .Int32SubChecked { InterpHolds(helios_ir.Op.Int32SubFits, ops[0], ops[1]) }
        .Int32MulChecked { InterpHolds(helios_ir.Op.Int32MulFits, ops[0], ops[1]) }
        .Int32NegChecked { InterpHolds(helios_ir.Op.Int32NegFits, ops[0], 0) }
        .Int32DivChecked { InterpHolds(helios_ir.Op.Int32DivFits, ops[0], ops[1]) }
        .Int32ModChecked { InterpHolds(helios_ir.Op.Int32ModFits, ops[0], ops[1]) }
        _ { return InterpStep.Halt(o: InterpMalformed(n, "HELIOS_IR_INTERP_SENTINEL: a check op the model does not know")) }
    }
    if !pass {
        return InterpStep.Halt(o: try self.ExitAt(a, g, n, nd.check))
    }
    if nd.op == helios_ir.Op.LoadPropPoly {
        self.Set(g, n, m.Read(ModelClass.Field, obj, poly_off, nd.locs))
        return InterpStep.Next
    }
    // An overflow-checked op's value is its wrapping op's, which it now equals.
    wrapped: ?helios_ir.Op = match nd.op {
        .Int32AddChecked { some(helios_ir.Op.Int32Add) }
        .Int32SubChecked { some(helios_ir.Op.Int32Sub) }
        .Int32MulChecked { some(helios_ir.Op.Int32Mul) }
        .Int32NegChecked { some(helios_ir.Op.Int32Neg) }
        .Int32DivChecked { some(helios_ir.Op.Int32Div) }
        .Int32ModChecked { some(helios_ir.Op.Int32Mod) }
        _ { none }
    }
    if w := wrapped {
        self.Set(g, n, EvalPure(w, 0, ops[0], ops[1], 0) else { 0 })
    }
    return InterpStep.Next
}

// True when predicate op `op` gives 1 on `a` and `b`.
InterpHolds(op: helios_ir.Op, a: u64, b: u64): bool {
    r := EvalPure(op, 0, a, b, 0) else { 0 }
    return r == 1
}

// True when `v`'s low 32 bits are one of `run`'s words.
InterpInRun(run: []u32, v: u64): bool {
    for s in run {
        if u64(s) == (v & 0xFFFF_FFFF) {
            return true
        }
    }
    return false
}

// True when `v` lies in [imm >> 32, imm & 0xFFFF_FFFF].
InterpInRange(v: u64, imm: u64): bool {
    return v >= (imm >> 32) && v <= (imm & 0xFFFF_FFFF)
}

// A read or a write over the model heap, under the node's location set.
InterpMachine.ExecMemory(mut self, a: &Arena, g: &helios_ir.Graph, m: mut Model, n: helios_ir.NodeId, ops: [3]u64): layout.CompileError!InterpStep from a {
    nd := g.NodeAt(n)
    locs := nd.locs
    var v: u64 = 0
    match nd.op {
        .OsrValue {
            v = m.Read(ModelClass.Frame, nd.imm, 0, locs)
        }
        .LoadField {
            v = m.Read(ModelClass.Field, ops[0] & 0xFFFF_FFFF, nd.imm, locs)
        }
        .StoreField {
            try m.Write(ModelClass.Field, ops[0] & 0xFFFF_FFFF, nd.imm, locs, ops[1])
        }
        .LoadElement {
            v = m.Read(ModelClass.Element, ops[0] & 0xFFFF_FFFF, ops[1] & 0xFFFF_FFFF, locs)
        }
        .StoreElement {
            try m.Write(ModelClass.Element, ops[0] & 0xFFFF_FFFF, ops[1] & 0xFFFF_FFFF, locs, ops[2])
        }
        .LoadTypedArray {
            match m.LoadTyped(nd.imm & TypedKindRawMask, ops[0], ops[1], g.RepOf(n), locs) {
                .Value(v: x) {
                    v = x
                }
                .Unsupported {
                    return InterpStep.Halt(o: InterpEnded(OutcomeKind.Unsupported, n, ""))
                }
                .Malformed {
                    return InterpStep.Halt(o: InterpMalformed(n, "HELIOS_IR_INTERP_SENTINEL: a typed-array load of no kind or representation the element has"))
                }
            }
        }
        .StoreTypedArray {
            // The element's conversion and J6's canonical NaN are the model's (interp_typed.mk).
            match try m.StoreTyped(nd.imm & TypedKindRawMask, ops[0], ops[1], g.RepOf(g.Input(n, 2)), ops[2], locs) {
                .Value(v: _) {}
                .Unsupported {
                    return InterpStep.Halt(o: InterpEnded(OutcomeKind.Unsupported, n, ""))
                }
                .Malformed {
                    return InterpStep.Halt(o: InterpMalformed(n, "HELIOS_IR_INTERP_SENTINEL: a typed-array store of no kind or a value the element cannot take"))
                }
            }
        }
        .LoadRaw {
            v = m.Read(ModelClass.Raw, ops[0] +% nd.imm, 0, locs)
        }
        .StoreRaw {
            try m.Write(ModelClass.Raw, ops[0] +% nd.imm, 0, locs, ops[1])
        }
        .LoadGlobal {
            v = m.Read(ModelClass.Global, nd.imm, 0, locs)
        }
        .StoreGlobal {
            try m.Write(ModelClass.Global, nd.imm, 0, locs, ops[0])
        }
        .LoadIntrinsic {
            v = m.Read(ModelClass.Global, nd.imm, 1, locs)
        }
        .LoadShapePrototype {
            v = m.Read(ModelClass.Global, nd.imm, 2, locs)
        }
        .StringLength {
            v = m.Read(ModelClass.String, ops[0] & 0xFFFF_FFFF, 0, locs)
        }
        .StringCodeUnit {
            v = m.Read(ModelClass.String, ops[0] & 0xFFFF_FFFF, (ops[1] & 0xFFFF_FFFF) + 1, locs) & 0xFFFF
        }
        .Atomic {
            // The weakest seq-cst write : every typed-array class written, the result unconstrained.
            v = m.Atomic(locs)
        }
        .ToBoolean {
            v = InterpOfBool(InterpTruthy(&*m, ops[0], locs))
        }
        .TypeOf {
            v = InterpTypeOfWord(&*m, ops[0], locs)
        }
        _ {
            return InterpStep.Halt(o: InterpMalformed(n, "HELIOS_IR_INTERP_SENTINEL: a memory op the model does not know"))
        }
    }
    self.Set(g, n, v)
    return InterpStep.Next
}

// ECMA-262 ToBoolean (7.1.2) over the model: a string's length and a BigInt's digits are model reads.
// OCT: an `[[IsHTMLDDA]]` object (B.3.6, 06 BW7) is not modelled: the model is an agent that has none, so every
// object is true here and `typeof` of one is "object" or "function".
InterpTruthy(m: &Model, w: u64, locs: helios_ir.LocSet): bool {
    // Steps 1 to 5: booleans, undefined, null, numbers.
    if w == word.True {
        return true
    }
    if w == word.False || w == word.Undefined || w == word.Null {
        return false
    }
    if word.IsNumber(w) {
        x := InterpNumberOf(w)
        return x == x && x != 0.0
    }
    // Step 6: a string is true unless empty.
    if word.IsString(w) {
        return m.Read(ModelClass.String, w & 0xFFFF_FFFF, 0, locs) != 0
    }
    // Step 8: a BigInt is true unless zero.
    if word.IsBigInt(w) {
        return m.Read(ModelClass.Field, w & 0xFFFF_FFFF, 0, locs) != 0
    }
    // Steps 7 and 9: symbols and objects.
    return true
}

// The model's string of `typeof w` (ECMA-262 13.5.3): string cage indexes 1 to 8 stand for "undefined", "object",
// "boolean", "number", "string", "symbol", "bigint" and "function".
InterpTypeOfWord(m: &Model, w: u64, locs: helios_ir.LocSet): u64 {
    k: u32 = if w == word.Undefined {
        1
    } else if w == word.Null {
        2
    } else if w == word.True || w == word.False {
        3
    } else if word.IsNumber(w) {
        4
    } else if word.IsString(w) {
        5
    } else if word.IsSymbol(w) {
        6
    } else if word.IsBigInt(w) {
        7
    } else if m.Read(ModelClass.Header, w & 0xFFFF_FFFF, HeaderCallable, locs) & 1 != 0 {
        8
    } else {
        2
    }
    return InterpRefWord(helios_ir.TagKind.String, k)
}

// An allocation: a fresh cage index, with an object's shape id in word 0 .
InterpMachine.ExecAlloc(mut self, a: &Arena, g: &helios_ir.Graph, m: mut Model, n: helios_ir.NodeId): layout.CompileError!InterpStep from a {
    obj := u64(m.Alloc())
    if g.Op(n) == helios_ir.Op.AllocObject {
        field := helios_ir.LocSet.Field(0, Trunc[u32](cage.OffShapeId))
        try m.Write(ModelClass.Field, obj, cage.OffShapeId, field, u64(Trunc[u32](g.NodeAt(n).imm)))
    }
    self.Set(g, n, obj)
    return InterpStep.Next
}

// A call (12 6.6): it writes every class of its location set (and every typed-array class) and returns an
// unconstrained value: the one a test forced for it, else `InterpCallValue` of the model's mix.
InterpMachine.ExecCall(mut self, a: &Arena, g: &helios_ir.Graph, m: mut Model, n: helios_ir.NodeId): InterpStep from a {
    nd := g.NodeAt(n)
    mix := m.Call(nd.locs)
    v := m.Forced(m.calls) else { InterpCallValue(mix, nd.flags, nd.rep) }
    self.Set(g, n, v)
    return InterpStep.Next
}

// The value a call returns in the model: unconstrained (12 6.6) and deterministic, its kind picked by the mix so
// that every kind of value word comes back on some seed (an int32, a double, `undefined`, `null`, a boolean, an
// object), and the EXC or TERM sentinel on some seeds when, and only when, the call may throw (CT9.1). A call of
// another representation returns the mix, which `Set` cuts to it.
InterpCallValue(mix: u64, flags: u8, rep: helios_ir.Rep): u64 {
    if rep != helios_ir.Rep.Tagged {
        return mix
    }
    throws := (flags & helios_ir.CallMayThrow) != 0
    k := mix & 7
    hi := Trunc[u32](mix >> 32)
    if k == 0 {
        return if throws { word.Exc } else { word.Undefined }
    }
    if k == 1 {
        return if throws { word.Term } else { word.Null }
    }
    if k == 2 || k == 3 {
        return word.BoxInt32(Trunc[i32](hi))
    }
    if k == 4 {
        return word.Box(f64.FromBits(mix))
    }
    if k == 5 {
        return word.BoxBool((mix & 8) != 0)
    }
    // An object reference with a nonzero cage index the run's allocations do not use (theirs have bit 30 set).
    return InterpRefWord(helios_ir.TagKind.Object, (hi & 0x3FFF_FFFF) | 1)
}
