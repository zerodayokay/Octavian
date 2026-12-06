// Why: Emits SMT-LIB2 `QF_BV` proof queries and canonical `meanings-hash` digests for Helios IR rewrite rules.
// What: `RuleOpSmtDef`, `RuleFnSmtDef`, `RuleSmtSort`, `RuleMeaningsText`, `RuleMeaningsHash`, `RuleEmitSmtQuery`, `RuleSmtSelfTestFaddZero`, and `RuleSmtSelfTestFmulZero`.
// How: Translates modelled integer/bitvector ops and constant functions into SMT-LIB2 under core equality, hashes canonical op definitions with SHA-256, and provides two `QF_FP` counterexample self-tests.

import std.hash

// Canonical SMT-LIB2 definition of one modelled IR op, or none when unmodelled.
RuleOpSmtDef(name: str): ?str {
    return match name {
        "ConstInt32" { some("(define-fun oct_ConstInt32 ((imm (_ BitVec 32))) (_ BitVec 32) imm)") }
        "ConstBit" { some("(define-fun oct_ConstBit ((imm (_ BitVec 32))) Bool (distinct (bvand imm (_ bv1 32)) (_ bv0 32)))") }
        "Int32Add" { some("(define-fun oct_Int32Add ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvadd a b))") }
        "Int32Sub" { some("(define-fun oct_Int32Sub ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvsub a b))") }
        "Int32Mul" { some("(define-fun oct_Int32Mul ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvmul a b))") }
        "Int32Neg" { some("(define-fun oct_Int32Neg ((a (_ BitVec 32))) (_ BitVec 32) (bvneg a))") }
        "Int32And" { some("(define-fun oct_Int32And ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvand a b))") }
        "Int32Or" { some("(define-fun oct_Int32Or ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvor a b))") }
        "Int32Xor" { some("(define-fun oct_Int32Xor ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvxor a b))") }
        "Int32Not" { some("(define-fun oct_Int32Not ((a (_ BitVec 32))) (_ BitVec 32) (bvnot a))") }
        "Int32Shl" { some("(define-fun oct_Int32Shl ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvshl a (bvand b (_ bv31 32))))") }
        "Int32Sar" { some("(define-fun oct_Int32Sar ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvashr a (bvand b (_ bv31 32))))") }
        "Int32Shr" { some("(define-fun oct_Int32Shr ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvlshr a (bvand b (_ bv31 32))))") }
        "Int32Min" { some("(define-fun oct_Int32Min ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (ite (bvsle a b) a b))") }
        "Int32Max" { some("(define-fun oct_Int32Max ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (ite (bvsge a b) a b))") }
        "Int32Eq" { some("(define-fun oct_Int32Eq ((a (_ BitVec 32)) (b (_ BitVec 32))) Bool (= a b))") }
        "Int32Ne" { some("(define-fun oct_Int32Ne ((a (_ BitVec 32)) (b (_ BitVec 32))) Bool (distinct a b))") }
        "Int32Lt" { some("(define-fun oct_Int32Lt ((a (_ BitVec 32)) (b (_ BitVec 32))) Bool (bvslt a b))") }
        "Int32Le" { some("(define-fun oct_Int32Le ((a (_ BitVec 32)) (b (_ BitVec 32))) Bool (bvsle a b))") }
        "Int32ToUint32" { some("(define-fun oct_Int32ToUint32 ((a (_ BitVec 32))) (_ BitVec 32) a)") }
        _ { none }
    }
}

// Canonical SMT-LIB2 definition of one constant function (`RuleFn`).
RuleFnSmtDef(rfn: RuleFn): str {
    return match rfn {
        .IsPow2 { "(define-fun oct_fn_is_pow2 ((a (_ BitVec 32))) Bool (and (distinct a (_ bv0 32)) (= (bvand a (bvsub a (_ bv1 32))) (_ bv0 32))))" }
        .Eq { "(define-fun oct_fn_eq ((a (_ BitVec 32)) (b (_ BitVec 32))) Bool (= a b))" }
        .Ne { "(define-fun oct_fn_ne ((a (_ BitVec 32)) (b (_ BitVec 32))) Bool (distinct a b))" }
        .Add { "(define-fun oct_fn_add ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvadd a b))" }
        .Sub { "(define-fun oct_fn_sub ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvsub a b))" }
        .Mul { "(define-fun oct_fn_mul ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvmul a b))" }
        .And { "(define-fun oct_fn_and ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvand a b))" }
        .Or { "(define-fun oct_fn_or ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvor a b))" }
        .Xor { "(define-fun oct_fn_xor ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvxor a b))" }
        .Shl { "(define-fun oct_fn_shl ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 32) (bvshl a (bvand b (_ bv31 32))))" }
        .Not { "(define-fun oct_fn_not ((a (_ BitVec 32))) (_ BitVec 32) (bvnot a))" }
        .Neg { "(define-fun oct_fn_neg ((a (_ BitVec 32))) (_ BitVec 32) (bvneg a))" }
        .Log2 { "(define-fun oct_fn_log2 ((a (_ BitVec 32))) (_ BitVec 32) (ite (distinct (bvand a (_ bv1 32)) (_ bv0 32)) (_ bv0 32) (ite (distinct (bvand a (_ bv2 32)) (_ bv0 32)) (_ bv1 32) (ite (distinct (bvand a (_ bv4 32)) (_ bv0 32)) (_ bv2 32) (ite (distinct (bvand a (_ bv8 32)) (_ bv0 32)) (_ bv3 32) (ite (distinct (bvand a (_ bv16 32)) (_ bv0 32)) (_ bv4 32) (ite (distinct (bvand a (_ bv32 32)) (_ bv0 32)) (_ bv5 32) (ite (distinct (bvand a (_ bv64 32)) (_ bv0 32)) (_ bv6 32) (ite (distinct (bvand a (_ bv128 32)) (_ bv0 32)) (_ bv7 32) (ite (distinct (bvand a (_ bv256 32)) (_ bv0 32)) (_ bv8 32) (ite (distinct (bvand a (_ bv512 32)) (_ bv0 32)) (_ bv9 32) (ite (distinct (bvand a (_ bv1024 32)) (_ bv0 32)) (_ bv10 32) (ite (distinct (bvand a (_ bv2048 32)) (_ bv0 32)) (_ bv11 32) (ite (distinct (bvand a (_ bv4096 32)) (_ bv0 32)) (_ bv12 32) (ite (distinct (bvand a (_ bv8192 32)) (_ bv0 32)) (_ bv13 32) (ite (distinct (bvand a (_ bv16384 32)) (_ bv0 32)) (_ bv14 32) (ite (distinct (bvand a (_ bv32768 32)) (_ bv0 32)) (_ bv15 32) (ite (distinct (bvand a (_ bv65536 32)) (_ bv0 32)) (_ bv16 32) (ite (distinct (bvand a (_ bv131072 32)) (_ bv0 32)) (_ bv17 32) (ite (distinct (bvand a (_ bv262144 32)) (_ bv0 32)) (_ bv18 32) (ite (distinct (bvand a (_ bv524288 32)) (_ bv0 32)) (_ bv19 32) (ite (distinct (bvand a (_ bv1048576 32)) (_ bv0 32)) (_ bv20 32) (ite (distinct (bvand a (_ bv2097152 32)) (_ bv0 32)) (_ bv21 32) (ite (distinct (bvand a (_ bv4194304 32)) (_ bv0 32)) (_ bv22 32) (ite (distinct (bvand a (_ bv8388608 32)) (_ bv0 32)) (_ bv23 32) (ite (distinct (bvand a (_ bv16777216 32)) (_ bv0 32)) (_ bv24 32) (ite (distinct (bvand a (_ bv33554432 32)) (_ bv0 32)) (_ bv25 32) (ite (distinct (bvand a (_ bv67108864 32)) (_ bv0 32)) (_ bv26 32) (ite (distinct (bvand a (_ bv134217728 32)) (_ bv0 32)) (_ bv27 32) (ite (distinct (bvand a (_ bv268435456 32)) (_ bv0 32)) (_ bv28 32) (ite (distinct (bvand a (_ bv536870912 32)) (_ bv0 32)) (_ bv29 32) (ite (distinct (bvand a (_ bv1073741824 32)) (_ bv0 32)) (_ bv30 32) (ite (distinct (bvand a (_ bv2147483648 32)) (_ bv0 32)) (_ bv31 32) (_ bv32 32))))))))))))))))))))))))))))))))))" }
    }
}

// SMT-LIB2 sort for a rule type.
RuleSmtSort(ty: RuleType): str {
    return match ty {
        .Bit { "Bool" }
        .I32 | .U32 | .Imm { "(_ BitVec 32)" }
    }
}

// Marks every decl and constant function referenced by term `x` into `used_decls` and `used_fns`.
RuleCollectSmtUses(f: &RuleFile, x: u32, used_decls: mut []bool, used_fns: mut []bool) {
    tm := f.terms[int(x)]
    match tm.kind {
        .Node {
            used_decls[int(tm.ref)] = true
            for k in f.Kids(x) {
                RuleCollectSmtUses(f, k, used_decls, used_fns)
            }
        }
        .Call {
            used_fns[int(tm.ref)] = true
            for k in f.Kids(x) {
                RuleCollectSmtUses(f, k, used_decls, used_fns)
            }
        }
        .Var | .Lit {}
    }
}

// Formats the sorted canonical SMT-LIB2 meaning declarations used by rule `r`, or none if an op is unmodelled.
RuleMeaningsText(a: &Arena, f: &RuleFile, r: &Rule): OutOfMemory!?str from a {
    var used_decls := a.Slice[bool](f.decls.Len()) else { fail OutOfMemory }
    var used_fns := a.Slice[bool](RuleFns.Len()) else { fail OutOfMemory }
    RuleCollectSmtUses(f, r.lhs, used_decls, used_fns)
    for c in f.Conds(r) {
        RuleCollectSmtUses(f, c, used_decls, used_fns)
    }
    RuleCollectSmtUses(f, r.rhs, used_decls, used_fns)

    var defs := List[str].New(a)
    for i in 0..f.decls.Len() {
        if used_decls[i] {
            name := f.Name(f.decls[i].name)
            def := RuleOpSmtDef(name) else { return none }
            try defs.Push(def)
        }
    }
    for i in 0..RuleFns.Len() {
        if used_fns[i] {
            try defs.Push(RuleFnSmtDef(RuleFns[i]))
        }
    }
    defs.SortStableInPlace(fn(x: &str, y: &str): bool { return *x < *y })
    var t := Text.New(a)
    for d in &defs {
        try t.Push(*d)
        try t.Push("\n")
    }
    return some(t.Done())
}

// Lowercase hex SHA-256 of `s`.
RuleSha256Hex(a: &Arena, s: str): OutOfMemory!str from a {
    var st := hash.Sha256State.New()
    st.Bytes(s.AsBytes())
    sum := st.Sum()
    var t := Text.New(a)
    digits := "0123456789abcdef"
    for b in sum {
        try t.Push(digits[int(b >> 4)..int(b >> 4) + 1])
        try t.Push(digits[int(b & 15)..int(b & 15) + 1])
    }
    return t.Done()
}

/// The `meanings-hash` of rule `r`: SHA-256 of the canonical SMT-LIB2 definitions of all ops and constant functions `r`
/// uses, or none if any op used by `r` is unmodelled.
RuleMeaningsHash(a: &Arena, f: &RuleFile, r: &Rule): OutOfMemory!?str from a {
    txt := (try RuleMeaningsText(a, f, r)) else { return none }
    return some(try RuleSha256Hex(a, txt))
}

// Appends SMT-LIB2 expression for term `x` of rule `r`.
RuleEmitSmtTerm(a: &Arena, t: mut Text, f: &RuleFile, r: &Rule, x: u32): OutOfMemory!void {
    tm := f.terms[int(x)]
    match tm.kind {
        .Var {
            v := f.vars[int(r.vars + tm.ref)]
            try t.Push(try a.Fmt("v_{n}", (n: f.Name(v.name))))
        }
        .Lit {
            try t.Push(try a.Fmt("(_ bv{v} 32)", (v: tm.value & 0xFFFF_FFFF)))
        }
        .Node {
            d := f.DeclOf(x)
            try t.Push(try a.Fmt("(oct_{o}", (o: f.Name(d.name))))
            for k in f.Kids(x) {
                try t.Push(" ")
                try RuleEmitSmtTerm(a, t, f, r, k)
            }
            try t.Push(")")
        }
        .Call {
            rfn := Cast[RuleFn](Trunc[u8](tm.ref))
            try t.Push(try a.Fmt("(oct_fn_{o}", (o: rfn.Name())))
            for k in f.Kids(x) {
                try t.Push(" ")
                try RuleEmitSmtTerm(a, t, f, r, k)
            }
            try t.Push(")")
        }
    }
}

/// Emits the standalone SMT-LIB2 proof query for rule `r` (`unsat` proves `lhs == rhs` for all inputs under structural
/// core `=`), or none if `r` uses an unmodelled op.
RuleEmitSmtQuery(a: &Arena, f: &RuleFile, r: &Rule): OutOfMemory!?str from a {
    meanings := (try RuleMeaningsText(a, f, r)) else { return none }
    rh := try RuleHash(a, f, r)
    mh := try RuleSha256Hex(a, meanings)
    var t := Text.New(a)
    try t.Push(try a.Fmt("; rule: {n}\n; rule-hash: {rh}\n; meanings-hash: {mh}\n", (n: f.Name(r.name), rh, mh)))
    try t.Push("(set-logic QF_BV)\n")
    try t.Push(meanings)
    for vi in 0..int(r.nvars) {
        v := f.vars[int(r.vars) + vi]
        try t.Push(try a.Fmt("(declare-const v_{n} {s})\n", (n: f.Name(v.name), s: RuleSmtSort(v.ty))))
    }
    for c in f.Conds(r) {
        try t.Push("(assert ")
        try RuleEmitSmtTerm(a, mut t, f, r, c)
        try t.Push(")\n")
    }
    try t.Push("(assert (not (= ")
    try RuleEmitSmtTerm(a, mut t, f, r, r.lhs)
    try t.Push(" ")
    try RuleEmitSmtTerm(a, mut t, f, r, r.rhs)
    try t.Push(")))\n(check-sat)\n")
    return some(t.Done())
}

/// Self-test 1: `(fadd x (fconst 0.0)) -> x` under core `=` must be `sat` (counterexample `-0.0`).
const RuleSmtSelfTestFaddZero: str = """
    ; Self-test 1 (12 6.4): must be SAT (x = -0.0 gives +0.0 != -0.0 under structural core `=`).
    (set-logic QF_FP)
    (declare-const x (_ FloatingPoint 11 53))
    (assert (not (= (fp.add RNE x (_ +zero 11 53)) x)))
    (check-sat)
    """

/// Self-test 2: `(fmul x (fconst 0.0)) -> (fconst 0.0)` under core `=` must be `sat` (x = -1.0 / NaN / Inf).
const RuleSmtSelfTestFmulZero: str = """
    ; Self-test 2 (12 6.4): must be SAT (x = -1.0 gives -0.0, NaN/Inf give NaN).
    (set-logic QF_FP)
    (declare-const x (_ FloatingPoint 11 53))
    (assert (not (= (fp.mul RNE x (_ +zero 11 53)) (_ +zero 11 53))))
    (check-sat)
    """
