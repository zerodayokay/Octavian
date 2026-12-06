// Why: Generates deterministic, type-safe, checksum-verified JavaScript programs for differential testing across engine tiers.
// What: `Prelude`, `Generate`, `Ty`, `Var`, `Func`, `Gen`, and scope/buffer emission helpers (`Declare`, `MixFrom`, `Find`).
// How: Seeds SplitMix64 per `(seed, index)`, tracks static binding types to avoid spurious throws, omits nondeterministic or implementation-approximated APIs, and folds every live binding into checksum `__ck` via `__mix`.

/// The static type the generator tracks for a binding.
enum Ty {
    Num
    Str
    Bool
    Arr
    Obj
    Fn
    Getter
    Boxed
}

/// A binding in scope: emitted as `v<id>`.
struct Var {
    id: int
    ty: Ty
    mutable: bool
}

/// A function declared at the top level: emitted as `f<id>`, taking
/// `arity` numbers and returning a number.
struct Func {
    id: int
    arity: int
}

/// The generator's state while it writes one program.
view struct Gen {
    rng: Rng
    out: Text
    vars: List[Var]
    funcs: List[Func]
    next_id: int
    indent: int
    loops: int
    in_fn: bool
    stmts_left: int
}

/// The text every generated program starts with, after its header line
/// and any "use strict": the checksum `__ck`, the counter `__side` that
/// getters and valueOf bump, and `__mix`, which mixes `__str`'s spelling of
/// a value into the checksum. `__str` spells every difference a tier can
/// make: -0 apart from 0 (String gives both as "0"), an array by its
/// elements, an object by its keys and data values. An object's values are
/// read through their descriptors, so no getter runs and mixing never bumps
/// `__side`; a function shows only its length, so Function.prototype.toString
/// is never called.
export const Prelude = """
    var __ck = 0;
    var __side = 0;
    function __str(v) {
      var t = typeof v, s, i;
      if (t === "number") return v === 0 && 1 / v < 0 ? "-0" : String(v);
      if (t === "function") return "f" + v.length;
      if (t !== "object") return t + ":" + String(v);
      if (v === null) return "null";
      if (Array.isArray(v)) {
        s = "a" + v.length + ":";
        for (i = 0; i < v.length; i++) s += __str(v[i]) + ",";
        return s;
      }
      var ks = Object.keys(v);
      s = "o:";
      for (i = 0; i < ks.length; i++) {
        var d = Object.getOwnPropertyDescriptor(v, ks[i]);
        s += ks[i] + ("value" in d ? "=" + __str(d.value) : "=get") + ",";
      }
      return s;
    }
    function __mix(v) {
      var s = __str(v);
      for (var i = 0; i < s.length; i++) __ck = (Math.imul(__ck, 31) + s.charCodeAt(i)) | 0;
      return v;
    }

    """

// The top-level statements of a program, and the most of them.
const TopStatements = 24
const TopStatementsSpread = 24

/// Generate is program `index` of `seed`: the same bytes for the same
/// pair on every build and target. O(program size); allocates the text in a.
export Generate(a: &Arena, seed: u64, index: int): OutOfMemory!str from a {
    var g := NewGen(a, seed, index)
    try g.Raw("// jsgen: seed ")
    try g.Uint(seed)
    try g.Raw(", program ")
    try g.Int(index)
    try g.Raw("\n")
    if g.rng.Chance(30) {
        try g.Raw("\"use strict\";\n")
    }
    try g.Raw(Prelude)
    n := TopStatements + g.rng.Below(TopStatementsSpread)
    for i in 0..n {
        _ = i
        g.stmts_left = 12
        try g.TopItem()
    }
    try g.MixFrom(0)
    try g.Raw("print(\"checksum \" + __ck + \" side \" + __side);\n")
    return g.Done()
}

/// NewGen is the generator of program `index` of `seed`, writing into a.
NewGen(a: &Arena, seed: u64, index: int): Gen from a {
    return Gen(rng: ForProgram(seed, index), out: Text.New(a), vars: List[Var].New(a), funcs: List[Func].New(a), next_id: 0, indent: 0, loops: 0, in_fn: false, stmts_left: 0)
}

/// Done ends the generator and returns the program's text.
Gen.Done(self): str {
    Gen(rng: _, out: out, vars: _, funcs: _, next_id: _, indent: _, loops: _, in_fn: _, stmts_left: _) := self
    return out.Done()
}

/// Raw appends text as it is.
Gen.Raw(mut self, s: str): OutOfMemory!void {
    try self.out.Push(s)
}

/// Line starts a line at the current indentation and appends s.
Gen.Line(mut self, s: str): OutOfMemory!void {
    for i in 0..self.indent {
        _ = i
        try self.out.Push("  ")
    }
    try self.out.Push(s)
}

/// Int appends n in decimal.
Gen.Int(mut self, n: int): OutOfMemory!void {
    if n < 0 {
        try self.out.PushChar('-')
        try self.Uint(Cast[u64](-n))
        return
    }
    try self.Uint(Cast[u64](n))
}

/// Uint appends n in decimal, without allocating.
Gen.Uint(mut self, n: u64): OutOfMemory!void {
    var digits: [20]u8 = [0; 20]
    var k := 20
    var v := n
    for {
        k -= 1
        digits[k] = Trunc[u8](v % 10) + 0x30
        v /= 10
        if v == 0 {
            break
        }
    }
    try self.out.Push(str.From(digits[k..]) else { "" })
}

/// Name appends a binding's name.
Gen.Name(mut self, id: int): OutOfMemory!void {
    try self.out.PushChar('v')
    try self.Int(id)
}

/// Fresh is a new binding id.
Gen.Fresh(mut self): int {
    id := self.next_id
    self.next_id += 1
    return id
}

/// Mark is the scope's depth, for Leave.
Gen.Mark(&self): int {
    return self.vars.Len()
}

/// Leave drops the bindings declared since mark.
Gen.Leave(mut self, mark: int) {
    self.vars.Truncate(mark)
}

/// Declare puts a binding in scope.
Gen.Declare(mut self, id: int, ty: Ty, mutable: bool): OutOfMemory!void {
    try self.vars.Push(Var(id: id, ty: ty, mutable: mutable))
}

/// MixFrom mixes every binding declared since mark into the checksum,
/// where they are all initialized: at a block's end, before a function's
/// return, at the end of a hot loop's body and of the program. So a value
/// no later statement reads still shows in the checksum.
Gen.MixFrom(mut self, mark: int): OutOfMemory!void {
    for k in mark..self.vars.Len() {
        id := self.vars[k].id
        try self.Line("__mix(")
        try self.Name(id)
        try self.Raw(");\n")
    }
}

/// Find picks a binding of type ty, a mutable one if asked; none when no
/// such binding is in scope.
Gen.Find(mut self, ty: Ty, mutable: bool): ?Var {
    var count := 0
    for v in &self.vars {
        if v.ty == ty && (v.mutable || !mutable) {
            count += 1
        }
    }
    if count == 0 {
        return none
    }
    var k := self.rng.Below(count)
    for v in &self.vars {
        if v.ty == ty && (v.mutable || !mutable) {
            if k == 0 {
                return some(*v)
            }
            k -= 1
        }
    }
    return none
}
