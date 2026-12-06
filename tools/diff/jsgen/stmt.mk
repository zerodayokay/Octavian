// Why: Emits bounded statements, control flow, loops, `try/catch/finally`, closures, and object-shape mutations for `jsgen`.
// What: `MaxNest`, `MaxStr`, `MaxArr`, `StmtWeights`, `DeclTypes`, `DeclWeights`, `Gen.Block`, `Gen.Stmt`, and per-statement generators.
// How: Bounds block nesting depth (`MaxNest`), statement count (`stmts_left`), string length (`MaxStr`), and array length (`MaxArr`), falling back to straight-line forms once budgets are exhausted.

// How deep blocks nest.
const MaxNest = 3

// The longest string and array a statement stores.
const MaxStr = 40
const MaxArr = 16

// The weights of the statement forms, in Stmt's match order.
const StmtWeights = [10, 10, 8, 6, 4, 2, 2, 1, 3, 2, 2, 2]

// The weights of a new binding's type, in DeclTypes's order.
const DeclTypes = [Ty.Num, Ty.Str, Ty.Bool, Ty.Arr, Ty.Obj]
const DeclWeights = [4, 3, 2, 2, 2]

/// Block appends `{`, between min and min + 2 statements, and `}`, with
/// the block's bindings out of scope after it.
Gen.Block(mut self, nest: int, min: int): OutOfMemory!void {
    try self.Raw("{\n")
    mark := self.Mark()
    self.indent += 1
    n := min + self.rng.Below(3)
    for i in 0..n {
        _ = i
        try self.Stmt(nest + 1)
    }
    try self.MixFrom(mark)
    self.indent -= 1
    self.Leave(mark)
    try self.Line("}")
}

/// Stmt appends one statement and its newline. Past MaxNest, or when the
/// program's statement budget is spent, only straight-line forms come out.
Gen.Stmt(mut self, nest: int): OutOfMemory!void {
    self.stmts_left -= 1
    simple := nest >= MaxNest || self.stmts_left <= 0
    var form := self.rng.Pick(StmtWeights[..])
    if simple && form >= 3 && form <= 8 {
        form = 2
    }
    match form {
        0 { try self.Decl() }
        1 { try self.Assign() }
        2 { try self.MixStmt() }
        3 { try self.If(nest) }
        4 { try self.For(nest) }
        5 { try self.While(nest) }
        6 { try self.Switch(nest) }
        7 { try self.Labelled(nest) }
        8 { try self.Try(nest) }
        9 { try self.Closure() }
        10 { try self.Reshape() }
        _ { try self.Push() }
    }
}

// Decl declares a binding of a random type with var, let or const.
Gen.Decl(mut self): OutOfMemory!void {
    ty := DeclTypes[self.rng.Pick(DeclWeights[..])]
    kind := self.rng.Below(3)
    try self.Line(["var ", "let ", "const "][kind])
    id := self.Fresh()
    try self.Name(id)
    try self.Raw(" = ")
    try self.Stored(ty)
    try self.Raw(";\n")
    try self.Declare(id, ty, kind != 2)
}

// Stored appends an expression of type ty, cut to a bounded length when
// it is a string or an array.
Gen.Stored(mut self, ty: Ty): OutOfMemory!void {
    if ty != Ty.Str && ty != Ty.Arr {
        try self.Expr(ty, 3)
        return
    }
    try self.Raw("(")
    try self.Expr(ty, 3)
    try self.Raw(").slice(0, ")
    try self.Int(if ty == Ty.Str { MaxStr } else { MaxArr })
    try self.Raw(")")
}

// Assign stores into a mutable binding, or adds to a number.
Gen.Assign(mut self): OutOfMemory!void {
    ty := DeclTypes[self.rng.Pick(DeclWeights[..])]
    v := self.Find(ty, true) else {
        try self.Decl()
        return
    }
    try self.Line("")
    try self.Name(v.id)
    if ty == Ty.Num && self.rng.Chance(40) {
        try self.Raw([" += ", " -= ", " *= ", " |= ", " ^= "][self.rng.Below(5)])
        try self.Num(2)
    } else {
        try self.Raw(" = ")
        try self.Stored(ty)
    }
    try self.Raw(";\n")
}

// MixStmt mixes a value of a random type into the checksum.
Gen.MixStmt(mut self): OutOfMemory!void {
    try self.Line("__mix(")
    try self.Expr(DeclTypes[self.rng.Pick(DeclWeights[..])], 3)
    try self.Raw(");\n")
}

// If appends an if, with an else half the time.
Gen.If(mut self, nest: int): OutOfMemory!void {
    try self.Line("if (")
    try self.Bool(2)
    try self.Raw(") ")
    try self.Block(nest, 1)
    if self.rng.Chance(50) {
        try self.Raw(" else ")
        try self.Block(nest, 1)
    }
    try self.Raw("\n")
}

// For appends a counted loop of one to six turns; its counter is in
// scope in the body and never assigned.
Gen.For(mut self, nest: int): OutOfMemory!void {
    id := self.Fresh()
    try self.Line("for (let ")
    try self.Name(id)
    try self.Raw(" = 0; ")
    try self.Name(id)
    try self.Raw(" < ")
    try self.Int(1 + self.rng.Below(6))
    try self.Raw("; ")
    try self.Name(id)
    try self.Raw("++) ")
    try self.LoopBody(nest, id)
    try self.Raw("\n")
}

// LoopBody appends a loop's block with its counter id in scope.
Gen.LoopBody(mut self, nest: int, id: int): OutOfMemory!void {
    mark := self.Mark()
    try self.Declare(id, Ty.Num, false)
    self.loops += 1
    try self.Block(nest, 1)
    self.loops -= 1
    self.Leave(mark)
}

// While appends a while or do-while loop over a fresh countdown.
Gen.While(mut self, nest: int): OutOfMemory!void {
    id := self.Fresh()
    try self.Line("{\n")
    self.indent += 1
    try self.Line("let ")
    try self.Name(id)
    try self.Raw(" = ")
    try self.Int(1 + self.rng.Below(5))
    try self.Raw(";\n")
    if self.rng.Chance(50) {
        try self.Line("while (")
        try self.Name(id)
        try self.Raw("-- > 0) ")
        try self.LoopBody(nest + 1, id)
    } else {
        try self.Line("do ")
        try self.LoopBody(nest + 1, id)
        try self.Raw(" while (--")
        try self.Name(id)
        try self.Raw(" > 0);")
    }
    try self.Raw("\n")
    self.indent -= 1
    try self.Line("}\n")
}

// Switch appends a switch over a number masked to 0..3, each case a
// block, some falling through, and a default.
Gen.Switch(mut self, nest: int): OutOfMemory!void {
    try self.Line("switch ((")
    try self.Num(2)
    try self.Raw(") & 3) {\n")
    for c in 0..4 {
        if c < 3 {
            try self.Line("case ")
            try self.Int(c)
            try self.Raw(": ")
        } else {
            try self.Line("default: ")
        }
        try self.Block(nest + 1, 1)
        if self.rng.Chance(70) {
            try self.Raw(" break;")
        }
        try self.Raw("\n")
    }
    try self.Line("}\n")
}

// Labelled appends a labelled loop holding an inner loop that continues
// or breaks the outer one.
Gen.Labelled(mut self, nest: int): OutOfMemory!void {
    label := self.Fresh()
    outer := self.Fresh()
    inner := self.Fresh()
    try self.Line("l")
    try self.Int(label)
    try self.Raw(": for (let ")
    try self.Name(outer)
    try self.Raw(" = 0; ")
    try self.Name(outer)
    try self.Raw(" < 4; ")
    try self.Name(outer)
    try self.Raw("++) {\n")
    mark := self.Mark()
    try self.Declare(outer, Ty.Num, false)
    try self.Declare(inner, Ty.Num, false)
    self.loops += 2
    self.indent += 1
    try self.Line("for (let ")
    try self.Name(inner)
    try self.Raw(" = 0; ")
    try self.Name(inner)
    try self.Raw(" < 3; ")
    try self.Name(inner)
    try self.Raw("++) {\n")
    self.indent += 1
    try self.Stmt(nest + 2)
    for word in ["continue", "break"] {
        try self.Line("if (")
        try self.Bool(2)
        try self.Raw(") ")
        try self.Raw(word)
        try self.Raw(" l")
        try self.Int(label)
        try self.Raw(";\n")
    }
    try self.Stmt(nest + 2)
    try self.MixFrom(mark + 2)
    self.indent -= 1
    try self.Line("}\n")
    self.indent -= 1
    self.loops -= 2
    self.Leave(mark)
    try self.Line("}\n")
}

// Try appends try/catch/finally, the try block throwing a RangeError on a
// condition; the catch mixes only the error's constructor name.
Gen.Try(mut self, nest: int): OutOfMemory!void {
    try self.Line("try ")
    try self.Raw("{\n")
    self.indent += 1
    mark := self.Mark()
    try self.Stmt(nest + 1)
    try self.Line("if (")
    try self.Bool(2)
    try self.Raw(") throw new RangeError(\"planned\");\n")
    try self.Stmt(nest + 1)
    try self.MixFrom(mark)
    self.Leave(mark)
    self.indent -= 1
    e := self.Fresh()
    try self.Line("} catch (")
    try self.Name(e)
    try self.Raw(") {\n")
    self.indent += 1
    try self.Line("__mix(")
    try self.Name(e)
    try self.Raw(" instanceof RangeError);\n")
    try self.Line("__mix(")
    try self.Name(e)
    try self.Raw(".name);\n")
    self.indent -= 1
    try self.Line("} finally ")
    try self.Block(nest, 1)
    try self.Raw("\n")
}

// Closure declares a one-argument function value over the bindings in
// scope, called later like a top-level function.
Gen.Closure(mut self): OutOfMemory!void {
    id := self.Fresh()
    x := self.Fresh()
    try self.Line("const ")
    try self.Name(id)
    try self.Raw(" = function (")
    try self.Name(x)
    try self.Raw(") { return ")
    mark := self.Mark()
    try self.Declare(x, Ty.Num, false)
    loops := self.loops
    self.loops = 0
    try self.Num(3)
    self.loops = loops
    self.Leave(mark)
    try self.Raw("; };\n")
    try self.Declare(id, Ty.Fn, false)
}

// Reshape adds, replaces or deletes a property of an object binding, so
// a site that cached its shape sees another.
Gen.Reshape(mut self): OutOfMemory!void {
    v := self.Find(Ty.Obj, false) else {
        try self.Decl()
        return
    }
    try self.Line("")
    if self.rng.Chance(25) {
        try self.Raw("delete ")
        try self.Name(v.id)
        try self.Raw([".a", ".b", ".c"][self.rng.Below(3)])
        try self.Raw(";\n")
        return
    }
    try self.Name(v.id)
    try self.Raw([".a = ", ".b = ", ".c = "][self.rng.Below(3)])
    try self.Num(2)
    try self.Raw(";\n")
}

// Push appends to an array binding below MaxArr * 4 elements.
Gen.Push(mut self): OutOfMemory!void {
    v := self.Find(Ty.Arr, false) else {
        try self.Decl()
        return
    }
    try self.Line("if (")
    try self.Name(v.id)
    try self.Raw(".length < ")
    try self.Int(MaxArr * 4)
    try self.Raw(") ")
    try self.Name(v.id)
    try self.Raw(".push(")
    try self.Num(2)
    try self.Raw(");\n")
}
