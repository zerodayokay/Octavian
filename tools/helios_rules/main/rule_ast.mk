// Why: Defines the AST types, constant-expression functions, and error codes for the Helios rewrite rule DSL.
// What: `RuleType`, `RuleFn`, `RuleTermKind`, `RuleTerm`, `RuleDecl`, `RuleVar`, `Rule`, `RuleSpan`, `RuleFile`, `RuleErrorCode`, `RuleFailure`, `RuleFnFromName`, and `RuleTypeFromName`.
// How: Stores symbols as source spans (`RuleSpan`) so the parsed AST borrows only from the input source string.

// The rule language's AST: typed `decl`s, and `rule`s with a name, a priority, a
// left-side pattern, side conditions on constants, and a right side.
//
// The source form, one file of S-expressions, `;` to the end of a line a comment:
//
//   (decl Int32Add (I32 I32) I32 comm)       ; an IR op: operand types, result type, `comm` when commutative
//   (decl ConstInt32 (u32) I32)              ; `u32` is the op's immediate
//   (rule add-zero (Int32Add x (ConstInt32 0)) x)
//   (rule mul-pow2 5 (Int32Mul x (ConstInt32 c))
//         (if (is_pow2 c))
//         (Int32Shl x (ConstInt32 (log2 c))))
//
// A decl's name is the `helios_ir.Op` variant it stands for, so the generator writes `helios_ir.Op.<name>`. A rule's
// name keys the fuzz-only list; its priority (default 0) orders the rules, higher first. In a pattern a symbol that
// names a decl is an op, any other a variable: a value variable at an operand, a constant variable at an immediate.
// A value variable named twice matches one e-class; a constant variable is named once in a pattern. Constant
// expressions, in conditions and in right-side immediates, are u32 arithmetic modulo 2^32 (`RuleFn`).

/// A type of the rule language: a value type (an operand's or result's Helios representation) or an immediate.
enum RuleType: u8 {
    /// `I32`: `helios_ir.Rep.Int32`.
    I32
    /// `U32`: `helios_ir.Rep.Uint32`.
    U32
    /// `Bit`: `helios_ir.Rep.Bit`.
    Bit
    /// `u32`: an op's immediate, the low 32 bits of `imm`.
    Imm
}

/// The constant functions of conditions and right-side immediates, all on u32 modulo 2^32. The first three are
/// conditions (true or false); the rest are values.
enum RuleFn: u8 {
    /// `(is_pow2 a)`: a is a power of two.
    IsPow2
    /// `(eq a b)`.
    Eq
    /// `(ne a b)`.
    Ne
    /// `(add a b)`, wrapping.
    Add
    /// `(sub a b)`, wrapping.
    Sub
    /// `(mul a b)`, wrapping.
    Mul
    /// `(and a b)`.
    And
    /// `(or a b)`.
    Or
    /// `(xor a b)`.
    Xor
    /// `(shl a b)`: a shifted left by b & 31.
    Shl
    /// `(not a)`: the bitwise complement.
    Not
    /// `(neg a)`: 0 - a, wrapping.
    Neg
    /// `(log2 a)`: the number of trailing zero bits of a (log2 of a power of two; 32 for 0).
    Log2
}

/// What a term is.
enum RuleTermKind: u8 {
    /// A variable: `ref` is its index in the rule's variables.
    Var
    /// An op applied to its parameters: `ref` is the decl's index; the kids are one term per decl parameter.
    Node
    /// A number: `value`.
    Lit
    /// A constant function applied to its arguments: `ref` is the `RuleFn`.
    Call
}

/// One term of a pattern, a condition or a right side. Its kids are `RuleFile.kids[first .. first + count]`.
struct RuleTerm {
    kind: RuleTermKind
    ref: u32
    value: u64
    first: u32
    count: u32
    line: u32
}

/// A `decl`: an IR or lowering op, its parameter types, and its result type.
struct RuleDecl {
    name: RuleSpan
    params: []RuleType
    result: RuleType
    comm: bool
    line: u32
}

/// A rule's variable, named in its left side.
struct RuleVar {
    name: RuleSpan
    ty: RuleType
}

/// A `rule`. Its variables are `RuleFile.vars[vars .. vars + nvars]`; its conditions are the terms
/// `RuleFile.kids[conds .. conds + nconds]`.
struct Rule {
    name: RuleSpan
    prio: i64
    lhs: u32
    conds: u32
    nconds: u32
    rhs: u32
    vars: u32
    nvars: u32
    line: u32
}

/// A name in the source: bytes `at .. end` of `RuleFile.src`.
struct RuleSpan {
    at: u32
    end: u32
}

/// A parsed and type-checked rule file. Names are spans of its source.
struct RuleFile {
    src: str
    decls: List[RuleDecl]
    rules: List[Rule]
    terms: List[RuleTerm]
    kids: List[u32]
    vars: List[RuleVar]
}

/// Why a rule file, the fuzz-only list or the proof cache is refused.
enum RuleErrorCode: u8 {
    Syntax
    TooDeep
    UnknownForm
    BadType
    DuplicateDecl
    BadDecl
    DuplicateRule
    BadPattern
    Arity
    TypeMismatch
    UnknownName
    RepeatedConstant
    BadList
    Unlisted
    Stale
}

/// A refused input: its 1-based line (0 when it is a whole file) and why.
error RuleError(line: u32, code: RuleErrorCode)

/// What reading rules can fail with.
type RuleFailure = RuleError | OutOfMemory

/// The words of `RuleErrorCode`, for messages.
RuleErrorCode.Text(self): str {
    return match self {
        .Syntax { "syntax error" }
        .TooDeep { "terms nested too deeply" }
        .UnknownForm { "not a decl or a rule" }
        .BadType { "unknown type" }
        .DuplicateDecl { "decl named twice" }
        .BadDecl { "malformed decl (one immediate at most; comm needs two operands of one type)" }
        .DuplicateRule { "rule named twice" }
        .BadPattern { "malformed pattern" }
        .Arity { "wrong number of parameters" }
        .TypeMismatch { "types differ" }
        .UnknownName { "unbound variable or unknown function" }
        .RepeatedConstant { "constant variable named twice in a pattern" }
        .BadList { "malformed list line" }
        .Unlisted { "rule has neither a proved line in tests/proofs/cache.txt nor a fuzz-only line (J31)" }
        .Stale { "fuzz-only line names no rule" }
    }
}

/// The `RuleFn` named `s`, if any.
RuleFnFromName(s: str): ?RuleFn {
    return match s {
        "is_pow2" { some(RuleFn.IsPow2) }
        "eq" { some(RuleFn.Eq) }
        "ne" { some(RuleFn.Ne) }
        "add" { some(RuleFn.Add) }
        "sub" { some(RuleFn.Sub) }
        "mul" { some(RuleFn.Mul) }
        "and" { some(RuleFn.And) }
        "or" { some(RuleFn.Or) }
        "xor" { some(RuleFn.Xor) }
        "shl" { some(RuleFn.Shl) }
        "not" { some(RuleFn.Not) }
        "neg" { some(RuleFn.Neg) }
        "log2" { some(RuleFn.Log2) }
        _ { none }
    }
}

/// The source name of `f`.
RuleFn.Name(self): str {
    return match self {
        .IsPow2 { "is_pow2" }
        .Eq { "eq" }
        .Ne { "ne" }
        .Add { "add" }
        .Sub { "sub" }
        .Mul { "mul" }
        .And { "and" }
        .Or { "or" }
        .Xor { "xor" }
        .Shl { "shl" }
        .Not { "not" }
        .Neg { "neg" }
        .Log2 { "log2" }
    }
}

/// The number of arguments `f` takes.
RuleFn.Arity(self): int {
    return match self {
        .IsPow2 | .Not | .Neg | .Log2 { 1 }
        _ { 2 }
    }
}

/// True for the condition functions.
RuleFn.IsCondition(self): bool {
    return match self {
        .IsPow2 | .Eq | .Ne { true }
        _ { false }
    }
}

/// The type named `s`, if any.
RuleTypeFromName(s: str): ?RuleType {
    return match s {
        "I32" { some(RuleType.I32) }
        "U32" { some(RuleType.U32) }
        "Bit" { some(RuleType.Bit) }
        "u32" { some(RuleType.Imm) }
        _ { none }
    }
}

/// The source name of `t`.
RuleType.Name(self): str {
    return match self {
        .I32 { "I32" }
        .U32 { "U32" }
        .Bit { "Bit" }
        .Imm { "u32" }
    }
}

/// The text of name `s`.
RuleFile.Name(&self, s: RuleSpan): str from self {
    return self.src[int(s.at)..int(s.end)]
}

/// The kids of term `t`.
RuleFile.Kids(&self, t: u32): []u32 from self {
    tm := self.terms[int(t)]
    return self.kids.Items()[int(tm.first)..int(tm.first + tm.count)]
}

/// The conditions of rule `r`.
RuleFile.Conds(&self, r: &Rule): []u32 from self {
    return self.kids.Items()[int(r.conds)..int(r.conds + r.nconds)]
}

/// The decl that `Node` term `t` applies.
RuleFile.DeclOf(&self, t: u32): &RuleDecl {
    return &self.decls[int(self.terms[int(t)].ref)]
}

/// The index of the immediate parameter of `d`, or -1.
RuleDecl.ImmAt(&self): int {
    for i, p in self.params {
        if p == RuleType.Imm {
            return i
        }
    }
    return -1
}

/// The number of value (operand) parameters of `d`.
RuleDecl.Operands(&self): int {
    return self.params.Len() - (if self.ImmAt() >= 0 { 1 } else { 0 })
}
