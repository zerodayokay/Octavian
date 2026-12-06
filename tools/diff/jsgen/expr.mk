// Why: Emits type-tracked deterministic JavaScript expressions so generated programs exercise fast paths without spurious runtime errors.
// What: `NumLits`, `StrLits`, `BinOps`, `Math1`, `Math2`, `CmpOps`, weight tables, and `Gen.Expr` / `Gen.Leaf` / `Gen.Num` / `Gen.Str` / `Gen.Bool` / `Gen.Arr` / `Gen.Obj` helpers.
// How: Tracks expression result types (`Ty`), draws operands from in-scope bindings or safe literals at `depth == 0`, restricts top-level function calls to earlier declarations (acyclic), and avoids calls inside loop bodies.

// Number literals: small integers, the int32 and uint32 edges, doubles,
// -0, 2^53 + 1 and 1e21, where conversions change form.
const NumLits = ["0", "1", "2", "3", "7", "10", "42", "100", "255", "(-1)", "(-7)", "0.5", "1.5", "(-2.25)", "2147483647", "2147483648", "(-2147483648)", "4294967295", "9007199254740993", "1e21", "1e-7", "(-0)", "0.1"]

const StrLits = ["\"\"", "\"a\"", "\"foo\"", "\"x y\"", "\"12\"", "\"-3.5\"", "\"0x1f\"", "\"Ab\"", "\"\\u00e9t\\u00e9\""]

const BinOps = [" + ", " - ", " * ", " / ", " % ", " & ", " | ", " ^ ", " << ", " >> ", " >>> "]

const Math1 = ["Math.floor(", "Math.ceil(", "Math.abs(", "Math.trunc(", "Math.sign(", "Math.round(", "Math.sqrt(", "Math.fround(", "Math.clz32("]

const Math2 = ["Math.max(", "Math.min(", "Math.imul("]

const CmpOps = [" < ", " <= ", " > ", " >= ", " === ", " !== ", " == ", " != "]

// The weights of each type's forms, in the order of its match.
const NumWeights = [10, 14, 14, 3, 5, 3, 3, 4, 4, 5, 3, 3, 2]
const StrWeights = [8, 12, 8, 5, 3, 3, 3, 2, 2, 1, 2, 3, 3, 2, 3, 2]
const BoolWeights = [3, 6, 10, 4, 3, 4, 1, 2, 2, 2, 2]
const ArrWeights = [8, 10, 3, 3, 3, 3]
const ObjWeights = [6, 10, 2]

/// Expr appends an expression of type ty, at most depth levels deep.
Gen.Expr(mut self, ty: Ty, depth: int): OutOfMemory!void {
    match ty {
        .Num { try self.Num(depth) }
        .Str { try self.Str(depth) }
        .Bool { try self.Bool(depth) }
        .Arr { try self.Arr(depth) }
        .Obj { try self.Obj(depth) }
        _ { try self.Num(depth) }
    }
}

/// Leaf appends a binding of type ty, or a literal when none is in scope.
Gen.Leaf(mut self, ty: Ty): OutOfMemory!void {
    if self.rng.Chance(60) {
        if v := self.Find(ty, false) {
            try self.Name(v.id)
            return
        }
    }
    match ty {
        .Num { try self.Raw(NumLits[self.rng.Below(NumLits.Len())]) }
        .Str { try self.Raw(StrLits[self.rng.Below(StrLits.Len())]) }
        .Bool { try self.Raw(if self.rng.Chance(50) { "true" } else { "false" }) }
        .Arr { try self.ArrLit(0) }
        .Obj { try self.ObjLit(0) }
        _ { try self.Raw("0") }
    }
}

// Num appends a number-valued expression.
Gen.Num(mut self, depth: int): OutOfMemory!void {
    if depth <= 0 {
        try self.Leaf(Ty.Num)
        return
    }
    d := depth - 1
    match self.rng.Pick(NumWeights[..]) {
        0 { try self.Raw(NumLits[self.rng.Below(NumLits.Len())]) }
        1 { try self.Leaf(Ty.Num) }
        2 {
            try self.Raw("(")
            try self.Num(d)
            try self.Raw(BinOps[self.rng.Below(BinOps.Len())])
            try self.Num(d)
            try self.Raw(")")
        }
        3 {
            try self.Raw(["(-", "(~", "(+"][self.rng.Below(3)])
            try self.Num(d)
            try self.Raw(")")
        }
        4 { try self.Call1(Math1[self.rng.Below(Math1.Len())], Ty.Num, d) }
        5 {
            try self.Raw(Math2[self.rng.Below(Math2.Len())])
            try self.Num(d)
            try self.Raw(", ")
            try self.Num(d)
            try self.Raw(")")
        }
        6 {
            try self.Str(d)
            try self.Raw(".length")
        }
        7 { try self.ArrRead(d) }
        8 {
            try self.Obj(d)
            try self.Raw([".a", ".b", ".c"][self.rng.Below(3)])
        }
        9 { try self.CallNum(d) }
        10 {
            try self.Raw("(")
            try self.Bool(d)
            try self.Raw(" ? ")
            try self.Num(d)
            try self.Raw(" : ")
            try self.Num(d)
            try self.Raw(")")
        }
        11 { try self.SideRead(d) }
        _ { try self.Call1(["Number(", "parseInt(", "parseFloat("][self.rng.Below(3)], Ty.Str, d) }
    }
}

// Call1 appends `head` (a callee and its open parenthesis), one argument
// of type ty, and the close.
Gen.Call1(mut self, head: str, ty: Ty, depth: int): OutOfMemory!void {
    try self.Raw(head)
    try self.Expr(ty, depth)
    try self.Raw(")")
}

// ArrRead appends an element read (an index masked into the first eight)
// or an array's length.
Gen.ArrRead(mut self, depth: int): OutOfMemory!void {
    try self.Arr(depth)
    if self.rng.Chance(30) {
        try self.Raw(".length")
        return
    }
    try self.Raw("[(")
    try self.Num(depth)
    try self.Raw(") & 7]")
}

// CallNum calls a top-level function or a closure binding with numbers.
// A function's body calls only functions declared before it, so the call
// graph has no cycle; inside a loop of a function body there are no
// calls, which bounds the work of one call.
Gen.CallNum(mut self, depth: int): OutOfMemory!void {
    if self.in_fn && self.loops > 0 {
        try self.Leaf(Ty.Num)
        return
    }
    if self.rng.Chance(30) {
        if v := self.Find(Ty.Fn, false) {
            try self.Name(v.id)
            try self.Call1("(", Ty.Num, depth)
            return
        }
    }
    if self.funcs.Len() == 0 {
        try self.Leaf(Ty.Num)
        return
    }
    f := self.funcs[self.rng.Below(self.funcs.Len())]
    try self.Raw("f")
    try self.Int(f.id)
    try self.Raw("(")
    for i in 0..f.arity {
        if i > 0 {
            try self.Raw(", ")
        }
        try self.Num(depth)
    }
    try self.Raw(")")
}

// SideRead reads a getter or adds a valueOf object: both bump __side.
Gen.SideRead(mut self, depth: int): OutOfMemory!void {
    if self.rng.Chance(50) {
        if v := self.Find(Ty.Getter, false) {
            try self.Name(v.id)
            try self.Raw(".g")
            return
        }
    }
    v := self.Find(Ty.Boxed, false) else {
        try self.Leaf(Ty.Num)
        return
    }
    try self.Raw("(")
    try self.Name(v.id)
    try self.Raw([" + ", " * ", " - "][self.rng.Below(3)])
    try self.Num(depth)
    try self.Raw(")")
}

// Str appends a string-valued expression.
Gen.Str(mut self, depth: int): OutOfMemory!void {
    if depth <= 0 {
        try self.Leaf(Ty.Str)
        return
    }
    d := depth - 1
    match self.rng.Pick(StrWeights[..]) {
        0 { try self.Raw(StrLits[self.rng.Below(StrLits.Len())]) }
        1 { try self.Leaf(Ty.Str) }
        2 { try self.Pair(Ty.Str, " + ", Ty.Str, d) }
        3 { try self.Pair(Ty.Str, " + ", Ty.Num, d) }
        4 { try self.Call1("String(", Ty.Num, d) }
        5 {
            try self.Raw("Number(")
            try self.Num(d)
            try self.Raw(").toFixed(")
            try self.Int(self.rng.Below(6))
            try self.Raw(")")
        }
        6 {
            try self.Str(d)
            try self.Raw(".slice(")
            try self.Int(self.rng.Below(5) - 2)
            try self.Raw(", ")
            try self.Int(self.rng.Below(8))
            try self.Raw(")")
        }
        7 {
            try self.Str(d)
            try self.Raw(".charAt(")
            try self.Int(self.rng.Below(4))
            try self.Raw(")")
        }
        8 {
            try self.Str(d)
            try self.Raw([".toUpperCase()", ".toLowerCase()", ".trim()"][self.rng.Below(3)])
        }
        9 {
            try self.Str(d)
            try self.Raw(".repeat(")
            try self.Int(self.rng.Below(3))
            try self.Raw(")")
        }
        10 {
            try self.Str(d)
            try self.Raw(".padStart(")
            try self.Int(self.rng.Below(9))
            try self.Raw(", \"*\")")
        }
        11 {
            try self.Arr(d)
            try self.Raw(".join(\"-\")")
        }
        12 { try self.Call1("JSON.stringify(", if self.rng.Chance(50) { Ty.Arr } else { Ty.Obj }, d) }
        13 { try self.Call1("(typeof ", Ty.Num, d) }
        14 {
            try self.Raw("`<${")
            try self.Num(d)
            try self.Raw("}:${")
            try self.Str(d)
            try self.Raw("}>`")
        }
        _ {
            try self.Raw("(")
            try self.Bool(d)
            try self.Raw(" ? ")
            try self.Str(d)
            try self.Raw(" : ")
            try self.Str(d)
            try self.Raw(")")
        }
    }
}

// Pair appends `(left op right)`.
Gen.Pair(mut self, left: Ty, op: str, right: Ty, depth: int): OutOfMemory!void {
    try self.Raw("(")
    try self.Expr(left, depth)
    try self.Raw(op)
    try self.Expr(right, depth)
    try self.Raw(")")
}

// Bool appends a boolean-valued expression.
Gen.Bool(mut self, depth: int): OutOfMemory!void {
    if depth <= 0 {
        try self.Leaf(Ty.Bool)
        return
    }
    d := depth - 1
    match self.rng.Pick(BoolWeights[..]) {
        0 { try self.Raw(if self.rng.Chance(50) { "true" } else { "false" }) }
        1 { try self.Leaf(Ty.Bool) }
        2 { try self.Pair(Ty.Num, CmpOps[self.rng.Below(CmpOps.Len())], Ty.Num, d) }
        3 { try self.Pair(Ty.Str, CmpOps[self.rng.Below(CmpOps.Len())], Ty.Str, d) }
        4 { try self.Call1("!(", Ty.Bool, d) }
        5 { try self.Pair(Ty.Bool, if self.rng.Chance(50) { " && " } else { " || " }, Ty.Bool, d) }
        6 { try self.Call1("Array.isArray(", Ty.Arr, d) }
        7 { try self.Call1("Number.isInteger(", Ty.Num, d) }
        8 {
            try self.Str(d)
            try self.Call1(".includes(", Ty.Str, d)
        }
        9 { try self.Call1("isNaN(", Ty.Num, d) }
        _ {
            try self.Raw(["(\"a\" in ", "(\"b\" in ", "(\"z\" in "][self.rng.Below(3)])
            try self.Obj(d)
            try self.Raw(")")
        }
    }
}

// Arr appends an array of numbers.
Gen.Arr(mut self, depth: int): OutOfMemory!void {
    if depth <= 0 {
        try self.Leaf(Ty.Arr)
        return
    }
    d := depth - 1
    match self.rng.Pick(ArrWeights[..]) {
        0 { try self.ArrLit(d) }
        1 { try self.Leaf(Ty.Arr) }
        2 {
            try self.Arr(d)
            try self.Raw(".slice(")
            try self.Int(self.rng.Below(3))
            try self.Raw(", ")
            try self.Int(self.rng.Below(6) + 1)
            try self.Raw(")")
        }
        3 {
            try self.Arr(d)
            try self.Raw(".concat([")
            try self.Num(d)
            try self.Raw("])")
        }
        4 {
            try self.Arr(d)
            try self.Raw(".map(function (x) { return (x * ")
            try self.Int(self.rng.Below(5))
            try self.Raw(" + 1) | 0; })")
        }
        _ {
            try self.Arr(d)
            try self.Raw(".filter(function (x) { return x > ")
            try self.Int(self.rng.Below(10))
            try self.Raw("; })")
        }
    }
}

// ArrLit appends an array literal of up to four numbers.
Gen.ArrLit(mut self, depth: int): OutOfMemory!void {
    try self.Raw("[")
    n := self.rng.Below(5)
    for i in 0..n {
        if i > 0 {
            try self.Raw(", ")
        }
        try self.Num(depth)
    }
    try self.Raw("]")
}

// Obj appends an object whose properties are among a, b and c, each a number.
Gen.Obj(mut self, depth: int): OutOfMemory!void {
    if depth <= 0 {
        try self.Leaf(Ty.Obj)
        return
    }
    d := depth - 1
    match self.rng.Pick(ObjWeights[..]) {
        0 { try self.ObjLit(d) }
        1 { try self.Leaf(Ty.Obj) }
        _ { try self.Call1("Object.assign({}, ", Ty.Obj, d) }
    }
}

// ObjLit appends an object literal: a and b in either order, maybe c.
Gen.ObjLit(mut self, depth: int): OutOfMemory!void {
    first := if self.rng.Chance(50) { "{ a: " } else { "{ b: " }
    second := if first == "{ a: " { ", b: " } else { ", a: " }
    try self.Raw(first)
    try self.Num(depth)
    try self.Raw(second)
    try self.Num(depth)
    if self.rng.Chance(30) {
        try self.Raw(", c: ")
        try self.Num(depth)
    }
    try self.Raw(" }")
}
