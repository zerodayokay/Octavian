// Why: Emits top-level tiering and inline-cache stress forms for the deterministic JS generator.
// What: `HotTurns`, `ShiftTurns`, `MaxChain`, `TopWeights`, `Gen.TopItem`, `Gen.Function`, `Gen.SideObject`, `Gen.HotLoop`, `Gen.ShiftingTypes`, `Gen.ShapeChange`, `Gen.TryAroundCall`, and `Gen.InlineChain`.
// How: Generates acyclic top-level functions, getter/valueOf side-effect counters, hot loops exceeding tier thresholds, polymorphic call sites, shape-mutating objects, try/finally call wrappers, and bounded inlining chains.

// Hot-loop iteration count chosen to pass every tier threshold a configuration sets.
const HotTurns = 1500

// The turns of the shifting-types and shape forms.
const ShiftTurns = 600

// How many functions an inlining chain holds, at most.
const MaxChain = 6

// The weights of the top-level forms, in TopItem's match order.
const TopWeights = [12, 3, 1, 2, 1, 1, 1, 1]

/// TopItem appends one top-level item.
Gen.TopItem(mut self): OutOfMemory!void {
    match self.rng.Pick(TopWeights[..]) {
        0 { try self.Stmt(0) }
        1 { try self.Function() }
        2 { try self.SideObject() }
        3 { try self.HotLoop() }
        4 { try self.ShiftingTypes() }
        5 { try self.ShapeChange() }
        6 { try self.TryAroundCall() }
        _ { try self.InlineChain() }
    }
}

/// Function declares `function f<id>(params) { body; return num; }` and
/// makes it callable by what follows; its body cannot call it, so no
/// function recurses.
Gen.Function(mut self): OutOfMemory!void {
    id := self.Fresh()
    arity := self.rng.Below(4)
    try self.Raw("function f")
    try self.Int(id)
    try self.Raw("(")
    mark := self.Mark()
    for i in 0..arity {
        if i > 0 {
            try self.Raw(", ")
        }
        p := self.Fresh()
        try self.Name(p)
        try self.Declare(p, Ty.Num, true)
    }
    try self.Raw(") {\n")
    self.in_fn = true
    self.indent += 1
    n := 1 + self.rng.Below(4)
    for i in 0..n {
        _ = i
        try self.Stmt(1)
    }
    try self.MixFrom(mark)
    try self.Line("return ")
    try self.Num(3)
    try self.Raw(";\n")
    self.indent -= 1
    self.in_fn = false
    self.Leave(mark)
    try self.Raw("}\n")
    try self.funcs.Push(Func(id: id, arity: arity))
}

/// SideObject declares an object whose getter or valueOf bumps __side,
/// so the order and number of reads show in the checksum.
Gen.SideObject(mut self): OutOfMemory!void {
    id := self.Fresh()
    try self.Raw("var ")
    try self.Name(id)
    if self.rng.Chance(50) {
        try self.Raw(" = { get g() { __side++; return __side * ")
        try self.Int(1 + self.rng.Below(5))
        try self.Raw("; } };\n")
        try self.Declare(id, Ty.Getter, false)
        return
    }
    try self.Raw(" = { valueOf: function () { __side += 2; return ")
    try self.Int(self.rng.Below(50))
    try self.Raw("; } };\n")
    try self.Declare(id, Ty.Boxed, false)
}

// HotLoop runs a few straight-line statements and a call HotTurns times.
Gen.HotLoop(mut self): OutOfMemory!void {
    id := self.Fresh()
    try self.Raw("for (let ")
    try self.Name(id)
    try self.Raw(" = 0; ")
    try self.Name(id)
    try self.Raw(" < ")
    try self.Int(HotTurns)
    try self.Raw("; ")
    try self.Name(id)
    try self.Raw("++) {\n")
    mark := self.Mark()
    try self.Declare(id, Ty.Num, false)
    self.loops += 1
    self.indent += 1
    // Through __mix, never `__ck + x`: a NaN or undefined x would set the
    // checksum to 0 and erase every value mixed before it.
    try self.Line("__mix(")
    try self.CallNum(2)
    try self.Raw(");\n")
    n := 1 + self.rng.Below(3)
    for i in 0..n {
        _ = i
        try self.Stmt(MaxNest)
    }
    try self.MixFrom(mark + 1)
    self.indent -= 1
    self.loops -= 1
    self.Leave(mark)
    try self.Raw("}\n")
}

// ShiftingTypes calls one function with numbers, then strings, then
// booleans, then arrays, from one call site.
Gen.ShiftingTypes(mut self): OutOfMemory!void {
    f := self.Fresh()
    i := self.Fresh()
    try self.Raw("function f")
    try self.Int(f)
    try self.Raw(["(x) { return x + x; }\n", "(x) { return typeof x === \"number\" ? x * 3 : x + 1; }\n", "(x) { return x < 7 ? x : -x; }\n"][self.rng.Below(3)])
    try self.Raw("for (let ")
    try self.Name(i)
    try self.Raw(" = 0; ")
    try self.Name(i)
    try self.Raw(" < ")
    try self.Int(ShiftTurns)
    try self.Raw("; ")
    try self.Name(i)
    try self.Raw("++) __mix(f")
    try self.Int(f)
    try self.Raw("(")
    for k in 0..4 {
        try self.Name(i)
        try self.Raw(" < ")
        try self.Int((k + 1) * ShiftTurns / 4)
        try self.Raw([" ? ", " ? \"s\" + ", " ? ", " ? ["][k])
        try self.Name(i)
        try self.Raw(["", "", " % 2 === 0", "]"][k])
        try self.Raw(" : ")
    }
    try self.Raw("0));\n")
}

// ShapeChange reads one property at one site from objects built with
// different property orders, extended and with the property deleted.
Gen.ShapeChange(mut self): OutOfMemory!void {
    f := self.Fresh()
    i := self.Fresh()
    o := self.Fresh()
    prop := ["a", "b"][self.rng.Below(2)]
    try self.Raw("function f")
    try self.Int(f)
    try self.Raw("(o) { return o.")
    try self.Raw(prop)
    try self.Raw("; }\n")
    try self.Raw("for (let ")
    try self.Name(i)
    try self.Raw(" = 0; ")
    try self.Name(i)
    try self.Raw(" < ")
    try self.Int(ShiftTurns)
    try self.Raw("; ")
    try self.Name(i)
    try self.Raw("++) {\n  let ")
    try self.Name(o)
    try self.Raw(" = ")
    try self.Name(i)
    try self.Raw(" % ")
    try self.Int(2 + self.rng.Below(3))
    try self.Raw(" === 0 ? { a: ")
    try self.Name(i)
    try self.Raw(", b: 1 } : { b: 2, c: 3, a: -")
    try self.Name(i)
    try self.Raw(" };\n  if (")
    try self.Name(i)
    try self.Raw(" % ")
    try self.Int(3 + self.rng.Below(5))
    try self.Raw(" === 0) ")
    try self.Name(o)
    try self.Raw(".d = 1;\n  if (")
    try self.Name(i)
    try self.Raw(" % ")
    try self.Int(5 + self.rng.Below(7))
    try self.Raw(" === 0) delete ")
    try self.Name(o)
    try self.Raw(".")
    try self.Raw(prop)
    try self.Raw(";\n  __mix(f")
    try self.Int(f)
    try self.Raw("(")
    try self.Name(o)
    try self.Raw("));\n  __mix(")
    try self.Name(o)
    try self.Raw(");\n}\n")
}

// TryAroundCall calls a function inside try, with a finally that mixes
// a value; a statement when no function exists yet.
Gen.TryAroundCall(mut self): OutOfMemory!void {
    if self.funcs.Len() == 0 {
        try self.Stmt(0)
        return
    }
    try self.Raw("try {\n  __mix(")
    try self.CallNum(2)
    try self.Raw(");\n} finally {\n  __mix(")
    try self.Num(2)
    try self.Raw(");\n}\n")
}

// InlineChain declares functions that each call the next, then calls the
// head HotTurns times; the head joins the callable functions.
Gen.InlineChain(mut self): OutOfMemory!void {
    n := 2 + self.rng.Below(MaxChain - 1)
    base := self.next_id
    self.next_id += n
    for k in 0..n {
        try self.Raw("function f")
        try self.Int(base + k)
        try self.Raw("(x) { return ")
        if k + 1 < n {
            try self.Raw("(f")
            try self.Int(base + k + 1)
            try self.Raw("(x + ")
            try self.Int(k + 1)
            try self.Raw(") * ")
            try self.Int(2 + self.rng.Below(3))
            try self.Raw(") | 0; }\n")
        } else {
            try self.Raw("x ^ ")
            try self.Int(self.rng.Below(1000))
            try self.Raw("; }\n")
        }
    }
    i := self.Fresh()
    try self.Raw("for (let ")
    try self.Name(i)
    try self.Raw(" = 0; ")
    try self.Name(i)
    try self.Raw(" < ")
    try self.Int(HotTurns)
    try self.Raw("; ")
    try self.Name(i)
    try self.Raw("++) __mix(f")
    try self.Int(base)
    try self.Raw("(")
    try self.Name(i)
    try self.Raw("));\n")
    try self.funcs.Push(Func(id: base, arity: 1))
}
