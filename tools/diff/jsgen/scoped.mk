// Why: Generates scoped differential test programs exercising TDZ, capture-analysis invariants across control flow, and `with`/sloppy direct `eval` environment chains.
// What: `Grammar`, `GenerateIn`, `GenerateScoped`, and `Gen` helpers for `switch`, labelled-block, `for`-loop, `with`, and `eval` closure scenarios.
// How: Places capturing closures before and after `let`/`var`/`const` declarations with drawn jumps (`switch` entry, `break`, `continue`) and mutates `with`/eval bindings after returning from the enclosing frame, mixing every closure result into `__ck`.

/// The grammar a generated program comes from.
export enum Grammar {
    /// The main expression/statement grammar (`jsgen.mk`).
    Main
    /// The scoped closure, TDZ, `with`, and sloppy `eval` grammar.
    Scoped
}

/// GenerateIn is program `index` of `seed` in grammar `gr`.
export GenerateIn(a: &Arena, gr: Grammar, seed: u64, index: int): OutOfMemory!str from a {
    return match gr {
        .Main { try Generate(a, seed, index) }
        .Scoped { try GenerateScoped(a, seed, index) }
    }
}

// How many forms a scoped program holds: ScopedForms plus up to
// ScopedSpread more.
const ScopedForms = 4
const ScopedSpread = 5

// The weights of the forms, in ScopedItem's order; a strict program draws
// from the first three only.
const ScopedWeights = [3, 2, 3, 2, 2]
const StrictWeights = [3, 2, 3]

// The bindings of an F9 form, at most, and the phases of a binding's
// placement: the closure before the declaration, the declaration, the
// closure after it, the write.
const MaxBindings = 3
const Phases = 4

// The declaration kinds, rotated over a form's bindings, so any two
// consecutive bindings hold one that can be written.
const DeclKinds = ["let ", "var ", "const "]
const ConstKind = 2

/// GenerateScoped is program `index` of `seed` in the scoped grammar: the
/// same bytes for the same pair on every build and target. O(program
/// size); allocates the text in a.
export GenerateScoped(a: &Arena, seed: u64, index: int): OutOfMemory!str from a {
    var g := NewGen(a, seed, index)
    try g.Raw("// jsgen scoped: seed ")
    try g.Uint(seed)
    try g.Raw(", program ")
    try g.Int(index)
    try g.Raw("\n")
    strict := g.rng.Chance(25)
    if strict {
        try g.Raw("\"use strict\";\n")
    }
    try g.Raw(Prelude)
    n := ScopedForms + g.rng.Below(ScopedSpread)
    for i in 0..n {
        _ = i
        try g.ScopedItem(strict)
    }
    try g.Raw("print(\"checksum \" + __ck + \" side \" + __side);\n")
    return g.Done()
}

/// ScopedItem appends one F9 or F13 form; `with` and eval's forms only
/// in sloppy code.
Gen.ScopedItem(mut self, strict: bool): OutOfMemory!void {
    k := if strict { self.rng.Pick(StrictWeights[..]) } else { self.rng.Pick(ScopedWeights[..]) }
    match k {
        0 { try self.F9(F9Shape.Switch) }
        1 { try self.F9(F9Shape.Labelled) }
        2 { try self.F9(F9Shape.Loop) }
        3 { try self.F13With() }
        _ { try self.F13Eval() }
    }
}

/// The statement that holds an F9 form's segments.
enum F9Shape {
    /// `switch (k) { case 0: ... case n: ... }`, entered at a drawn case,
    /// one scope shared by every case.
    Switch
    /// `l: { ... if (c) break l; ... }`.
    Labelled
    /// `for (let i = 0; i < t; i++) { ... if (i === k) continue; ... }`:
    /// a fresh scope, and a fresh copy of `i`, per turn.
    Loop
}

/// F9 appends one F9 form of shape `shape`: its closure list, the form
/// inside try/catch (a TDZ write escapes it), then the calls; half the
/// time all of it inside a function, so its `var`s are a frame's.
Gen.F9(mut self, shape: F9Shape): OutOfMemory!void {
    list := self.Fresh()
    wrapped := self.rng.Chance(50)
    if wrapped {
        try self.Raw("(function () {\n")
    }
    try self.Raw("var ")
    try self.Name(list)
    try self.Raw(" = [];\ntry {\n")
    segs := 2 + self.rng.Below(3)
    nb := 2 + self.rng.Below(MaxBindings - 1)
    var ids: [MaxBindings]int = [0; MaxBindings]
    var kinds: [MaxBindings]int = [0; MaxBindings]
    var place: [MaxBindings * Phases]int = [0; MaxBindings * Phases]
    rot := self.rng.Below(3)
    for b in 0..nb {
        ids[b] = self.Fresh()
        kinds[b] = (rot + b) % 3
        // The closure before the declaration in a segment at or before
        // the declaration's, the closure after and the write at or after
        // it, the write not before the closure after. Within a segment
        // the phases come out in order (Segment), so each closure is on
        // its side of the declaration and the write follows both.
        d := self.rng.Below(segs)
        after := d + self.rng.Below(segs - d)
        place[b * Phases] = self.rng.Below(d + 1)
        place[b * Phases + 1] = d
        place[b * Phases + 2] = after
        place[b * Phases + 3] = after + self.rng.Below(segs - after)
    }
    match shape {
        .Switch { try self.F9Switch(list, segs, ids[..nb], kinds[..nb], place[..]) }
        .Labelled { try self.F9Labelled(list, segs, ids[..nb], kinds[..nb], place[..]) }
        .Loop { try self.F9Loop(list, segs, ids[..nb], kinds[..nb], place[..]) }
    }
    try self.Raw("} catch (e) { __mix(e.name); }\n")
    try self.CallAll(list)
    if wrapped {
        try self.Raw("})();\n")
    }
}

/// F9Switch: one case per segment, the last one `default` half the time,
/// entered at a drawn case (or past every case), each case falling
/// through or breaking.
Gen.F9Switch(mut self, list: int, segs: int, ids: []int, kinds: []int, place: []int): OutOfMemory!void {
    try self.Raw("switch (")
    try self.Int(self.rng.Below(segs + 1))
    try self.Raw(") {\n")
    dflt := self.rng.Chance(50)
    for s in 0..segs {
        if dflt && s == segs - 1 {
            try self.Raw("default:\n")
        } else {
            try self.Raw("case ")
            try self.Int(s)
            try self.Raw(":\n")
        }
        try self.Segment(list, s, ids, kinds, place)
        if self.rng.Chance(30) {
            try self.Raw("  break;\n")
        }
    }
    try self.Raw("}\n")
}

/// F9Labelled: one block, a drawn `break` out of it between segments.
Gen.F9Labelled(mut self, list: int, segs: int, ids: []int, kinds: []int, place: []int): OutOfMemory!void {
    label := self.Fresh()
    try self.Raw("l")
    try self.Int(label)
    try self.Raw(": {\n")
    for s in 0..segs {
        if s > 0 && self.rng.Chance(40) {
            try self.Raw("  if (")
            try self.Int(self.rng.Below(4))
            try self.Raw(" < 2) break l")
            try self.Int(label)
            try self.Raw(";\n")
        }
        try self.Segment(list, s, ids, kinds, place)
    }
    try self.Raw("}\n")
}

/// F9Loop: a counted `for (let ...)` whose body holds the segments, a
/// closure over the per-turn counter, and a `continue` at a drawn turn
/// between segments.
Gen.F9Loop(mut self, list: int, segs: int, ids: []int, kinds: []int, place: []int): OutOfMemory!void {
    i := self.Fresh()
    try self.Raw("for (let ")
    try self.Name(i)
    try self.Raw(" = 0; ")
    try self.Name(i)
    try self.Raw(" < ")
    try self.Int(2 + self.rng.Below(3))
    try self.Raw("; ")
    try self.Name(i)
    try self.Raw("++) {\n  ")
    try self.Name(list)
    try self.Raw(".push(function () { return ")
    try self.Name(i)
    try self.Raw("; });\n")
    for s in 0..segs {
        if s > 0 && self.rng.Chance(40) {
            try self.Raw("  if (")
            try self.Name(i)
            try self.Raw(" === ")
            try self.Int(self.rng.Below(3))
            try self.Raw(") continue;\n")
        }
        try self.Segment(list, s, ids, kinds, place)
    }
    try self.Raw("}\n")
}

/// Segment appends segment s: every binding's item placed there, phase by
/// phase.
Gen.Segment(mut self, list: int, s: int, ids: []int, kinds: []int, place: []int): OutOfMemory!void {
    for ph in 0..Phases {
        for b, id in ids {
            if place[b * Phases + ph] == s {
                try self.F9Item(list, ph, id, kinds[b])
            }
        }
    }
}

/// F9Item appends one binding's item of phase ph.
Gen.F9Item(mut self, list: int, ph: int, id: int, kind: int): OutOfMemory!void {
    match ph {
        0 {
            // The closure before the declaration, called at once: it meets
            // the binding in its TDZ (let, const) or undefined (var).
            try self.Capture(list, id, kind)
            try self.Raw("  try { __mix(")
            try self.Name(list)
            try self.Raw("[")
            try self.Name(list)
            try self.Raw(".length - 1]()); } catch (e) { __mix(e.name); }\n")
        }
        1 {
            try self.Raw("  ")
            try self.Raw(DeclKinds[kind])
            try self.Name(id)
            try self.Raw(" = ")
            try self.Int(self.rng.Below(100))
            try self.Raw("; __mix(")
            try self.Name(id)
            try self.Raw(");\n")
        }
        2 { try self.Capture(list, id, kind) }
        _ {
            if kind != ConstKind {
                try self.Raw("  ")
                try self.Name(id)
                try self.Raw(" = ")
                try self.Name(id)
                try self.Raw(" * 3 + ")
                try self.Int(1 + self.rng.Below(9))
                try self.Raw(";\n")
            }
        }
    }
}

/// Capture pushes a closure over binding id: a reader, or, for a binding
/// that can be written, a writer half the time.
Gen.Capture(mut self, list: int, id: int, kind: int): OutOfMemory!void {
    try self.Raw("  ")
    try self.Name(list)
    if kind != ConstKind && self.rng.Chance(50) {
        try self.Raw(".push(function () { ")
        try self.Name(id)
        try self.Raw(" = ")
        try self.Name(id)
        try self.Raw(" + ")
        try self.Int(1 + self.rng.Below(5))
        try self.Raw("; return ")
        try self.Name(id)
        try self.Raw("; });\n")
        return
    }
    try self.Raw(".push(function () { return ")
    try self.Name(id)
    try self.Raw(" * 2 + 1; });\n")
}

/// CallAll calls every closure of list twice, so a writer's effect shows
/// to the closures after it, mixing each result or error name, then the
/// list's length.
Gen.CallAll(mut self, list: int): OutOfMemory!void {
    p := self.Fresh()
    k := self.Fresh()
    try self.Raw("for (let ")
    try self.Name(p)
    try self.Raw(" = 0; ")
    try self.Name(p)
    try self.Raw(" < 2; ")
    try self.Name(p)
    try self.Raw("++) for (let ")
    try self.Name(k)
    try self.Raw(" = 0; ")
    try self.Name(k)
    try self.Raw(" < ")
    try self.Name(list)
    try self.Raw(".length; ")
    try self.Name(k)
    try self.Raw("++) { try { __mix(")
    try self.Name(list)
    try self.Raw("[")
    try self.Name(k)
    try self.Raw("]()); } catch (e) { __mix(e.name); } }\n__mix(")
    try self.Name(list)
    try self.Raw(".length);\n")
}

// The bodies of closures made inside a `with` body. `a`, `b` and `c` name
// the object's properties or, once the object lacks one, the enclosing
// function's locals `a` and `c` (b has no local: a ReferenceError).
const WithBodies = [
    "return a + c;",
    "a = a * 2 + 1; return b;",
    "c = c + 3; return a - c;",
    "return typeof b === \"number\" ? b * a : -1;",
    "return eval(\"a + c\");",
]

// The changes made to the `with` object after the frame has gone.
const WithChanges = ["delete $.a;\n", "$.c = 40;\n", "$.b = 7;\n", "$.a = -5;\n"]

/// F13With makes closures inside a `with` body (and in eval code inside
/// it), returns from the function that made them, changes the object, and
/// calls them.
Gen.F13With(mut self): OutOfMemory!void {
    obj := self.Fresh()
    list := self.Fresh()
    try self.Raw("var ")
    try self.Name(obj)
    try self.Raw(" = { a: ")
    try self.Int(self.rng.Below(20))
    try self.Raw(", b: ")
    try self.Int(self.rng.Below(20))
    try self.Raw(" };\nvar ")
    try self.Name(list)
    try self.Raw(" = [];\n(function () {\n  var a = ")
    try self.Int(100 + self.rng.Below(20))
    try self.Raw(", c = ")
    try self.Int(200 + self.rng.Below(20))
    try self.Raw(";\n  with (")
    try self.Name(obj)
    try self.Raw(") {\n")
    n := 2 + self.rng.Below(3)
    for i in 0..n {
        _ = i
        body := WithBodies[self.rng.Below(WithBodies.Len())]
        if self.rng.Chance(25) {
            // Made by eval code inside the with body: the eval's own
            // environment chains through the object environment.
            try self.Raw("    eval(\"")
            try self.Name(list)
            try self.Raw(".push(function () { a = a + 1; return a + c; })\");\n")
        } else {
            try self.Raw("    ")
            try self.Name(list)
            try self.Raw(".push(function () { ")
            try self.Raw(body)
            try self.Raw(" });\n")
        }
    }
    // A var in a with body is the function's binding, but its initialiser
    // assigns through the object when the object has the name.
    try self.Raw("    var a = a + 1;\n  }\n  ")
    try self.Name(list)
    try self.Raw(".push(function () { return a + c; });\n})();\n")
    changes := 1 + self.rng.Below(3)
    for i in 0..changes {
        _ = i
        change := WithChanges[self.rng.Below(WithChanges.Len())]
        (before, after) := change.SplitOnce("$") else {
            continue
        }
        try self.Raw(before)
        try self.Name(obj)
        try self.Raw(after)
    }
    try self.CallAll(list)
    try self.Raw("__mix(")
    try self.Name(obj)
    try self.Raw(");\n")
}

/// F13Eval makes closures over bindings that sloppy direct eval declares
/// or writes in a function's frame, in a block whose `let` eval code
/// captures, and inside eval code; it writes the bindings after the
/// closures exist, returns, and calls them.
Gen.F13Eval(mut self): OutOfMemory!void {
    list := self.Fresh()
    x := self.Fresh()
    y := self.Fresh()
    z := self.Fresh()
    f := self.Fresh()
    try self.Raw("var ")
    try self.Name(list)
    try self.Raw(" = [];\n(function () {\n  var ")
    try self.Name(x)
    try self.Raw(" = ")
    try self.Int(self.rng.Below(50))
    try self.Raw(";\n  eval(\"var ")
    try self.Name(y)
    try self.Raw(" = ")
    try self.Name(x)
    try self.Raw(" * 2 + ")
    try self.Int(self.rng.Below(9))
    try self.Raw("; function ")
    try self.Name(f)
    try self.Raw("() { return ")
    try self.Name(x)
    try self.Raw(" - ")
    try self.Name(y)
    try self.Raw("; } ")
    try self.Name(list)
    try self.Raw(".push(function () { return ")
    try self.Name(x)
    try self.Raw(" + ")
    try self.Name(y)
    try self.Raw("; });\");\n  ")
    // The eval's var and function are the frame's now.
    try self.Name(list)
    try self.Raw(".push(function () { return ")
    try self.Name(y)
    try self.Raw("; }, function () { return ")
    try self.Name(f)
    try self.Raw("(); }, function () { return eval(\"")
    try self.Name(x)
    try self.Raw(" * 3 + ")
    try self.Name(y)
    try self.Raw("\"); });\n  {\n    let ")
    try self.Name(z)
    try self.Raw(" = ")
    try self.Int(self.rng.Below(50))
    try self.Raw(";\n    eval(\"")
    try self.Name(list)
    try self.Raw(".push(function () { return ")
    try self.Name(z)
    try self.Raw("; })\");\n    ")
    try self.Name(z)
    try self.Raw(" = ")
    try self.Name(z)
    try self.Raw(" + ")
    try self.Int(1 + self.rng.Below(9))
    try self.Raw(";\n  }\n  ")
    // Writes after every closure exists: none of these bindings may be
    // captured by value.
    try self.Name(x)
    try self.Raw(" = ")
    try self.Name(x)
    try self.Raw(" + ")
    try self.Int(1 + self.rng.Below(9))
    try self.Raw(";\n  eval(\"")
    try self.Name(y)
    try self.Raw(" = ")
    try self.Name(y)
    try self.Raw(" + 1\");\n})();\n")
    try self.CallAll(list)
}
