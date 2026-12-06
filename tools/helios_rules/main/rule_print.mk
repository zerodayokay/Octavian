// Why: Canonical rule normalizer and SHA-256 content hasher for proof-cache keying.
// What: `RuleText`, `RulePrintTerm`, and `RuleHash`.
// How: Formats each rule with normalized spacing, explicit decimal priority, and decimal constants so layout or comment edits never perturb its proof-cache key.

import std.hash

/// The normalized text of rule `r` of `f`, in `a`.
RuleText(a: &Arena, f: &RuleFile, r: &Rule): OutOfMemory!str from a {
    var t := Text.New(a)
    try t.Push("(rule ")
    try t.Push(f.Name(r.name))
    try t.Push(try a.Fmt(" {p} ", (p: r.prio)))
    try RulePrintTerm(a, mut t, f, r, r.lhs)
    for c in f.Conds(r) {
        try t.Push(" (if ")
        try RulePrintTerm(a, mut t, f, r, c)
        try t.Push(")")
    }
    try t.Push(" ")
    try RulePrintTerm(a, mut t, f, r, r.rhs)
    try t.Push(")")
    return t.Done()
}

// Appends term `x` of rule `r`. Recursion is bounded by the parser's depth limit.
RulePrintTerm(a: &Arena, t: mut Text, f: &RuleFile, r: &Rule, x: u32): OutOfMemory!void {
    tm := f.terms[int(x)]
    match tm.kind {
        .Var { try t.Push(f.Name(f.vars[int(r.vars + tm.ref)].name)) }
        .Lit { try t.Push(try a.Fmt("{v}", (v: tm.value))) }
        .Node | .Call {
            try t.Push("(")
            try t.Push(if tm.kind == RuleTermKind.Node { f.Name(f.decls[int(tm.ref)].name) } else { Cast[RuleFn](Trunc[u8](tm.ref)).Name() })
            for k in f.Kids(x) {
                try t.Push(" ")
                try RulePrintTerm(a, t, f, r, k)
            }
            try t.Push(")")
        }
    }
}

/// The rule hash of `r`: the SHA-256 of its normalized text, 64 lowercase hex digits.
RuleHash(a: &Arena, f: &RuleFile, r: &Rule): OutOfMemory!str from a {
    var s := hash.Sha256State.New()
    s.Bytes((try RuleText(a, f, r)).AsBytes())
    sum := s.Sum()
    var t := Text.New(a)
    digits := "0123456789abcdef"
    for b in sum {
        try t.Push(digits[int(b >> 4)..int(b >> 4) + 1])
        try t.Push(digits[int(b & 15)..int(b & 15) + 1])
    }
    return t.Done()
}
