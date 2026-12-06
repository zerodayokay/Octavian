// Why: Tests ECMA-262 static early errors across lexing, parsing, body analysis, cross-body resolution, module exports, `shared struct`, and canonical error ranking.
// What: `ExpectEarly`, `ExpectEarlyWithOpts`, and early-error unit tests.
// How: Checks both returned `ParseError` and `unit.canonical_error` across phase-priority and byte-offset tie-breakers.

ExpectEarly(a: &Arena, text: str, is_mod: bool, want_kind: ParseErrorKind): bool {
    opts := ParseOptions.Default()
    if is_mod {
        unit := ParseModule(a, "early.mjs", text, opts) else err {
            match err {
                ParseError(kind: k, pos: _, phase: _) {
                    return k == want_kind
                }
                _ {
                    return false
                }
            }
        }
        if d := unit.canonical_error {
            return d.kind == want_kind
        }
        return false
    }
    unit := ParseScript(a, "early.js", text, opts) else err {
        match err {
            ParseError(kind: k, pos: _, phase: _) {
                return k == want_kind
            }
            _ {
                return false
            }
        }
    }
    if d := unit.canonical_error {
        return d.kind == want_kind
    }
    return false
}

test "early errors: lexical and syntax grammar clauses of 03 1.4" (sys: &System) {
    a := sys.arena

    // Escaped keyword / escaped reserved word as identifier
    Assert(ExpectEarly(a, "v\\u0061r x = 1;", false, ParseErrorKind.EscapedKeyword))
    Assert(ExpectEarly(a, "let br\\u0065ak = 1;", false, ParseErrorKind.EscapedKeyword))
    Assert(ExpectEarly(a, "\"use strict\"; let yi\\u0065ld = 1;", false, ParseErrorKind.EscapedKeyword))

    // Untagged template invalid escape vs tagged tolerance
    Assert(ExpectEarly(a, "const s = `\\unicode`;", false, ParseErrorKind.InvalidTemplateEscape))
    _ = ParseOk(a, "const s = tag`\\unicode`;", false).Must()

    // Exponentiation LHS unary restriction
    Assert(ExpectEarly(a, "-x ** 2;", false, ParseErrorKind.ExponentiationUnaryLhs))

    // Mixing `??` with `&&` / `||`
    Assert(ExpectEarly(a, "a ?? b && c;", false, ParseErrorKind.NullishCoalescingMix))
    Assert(ExpectEarly(a, "a || b ?? c;", false, ParseErrorKind.NullishCoalescingMix))

    // Optional chaining in `new` or tagged template
    Assert(ExpectEarly(a, "new a?.b();", false, ParseErrorKind.InvalidOptionalChain))
    Assert(ExpectEarly(a, "a?.b`hello`;", false, ParseErrorKind.InvalidOptionalChain))

    // Invalid assignment / update / for-in / for-of LHS
    Assert(ExpectEarly(a, "1 = 2;", false, ParseErrorKind.InvalidAssignmentTarget))
    Assert(ExpectEarly(a, "++(a + b);", false, ParseErrorKind.InvalidAssignmentTarget))
    Assert(ExpectEarly(a, "(a + b)--;", false, ParseErrorKind.InvalidAssignmentTarget))
    // Annex B.3.6 allows sloppy `for (var x = 1 in obj) {}`, while strict/let/for-of reject initializers
    _ = ParseOk(a, "for (var x = 1 in obj) {}", false).Must()
    Assert(ExpectEarly(a, "\"use strict\"; for (var x = 1 in obj) {}", false, ParseErrorKind.InvalidForInOfHead))
    Assert(ExpectEarly(a, "for (var x = 1 of obj) {}", false, ParseErrorKind.InvalidForInOfHead))
    Assert(ExpectEarly(a, "for (let a = 1 of arr) {}", false, ParseErrorKind.InvalidForInOfHead))
    Assert(ExpectEarly(a, "for (async of []) {}", false, ParseErrorKind.InvalidForInOfHead))

    // Line terminator restrictions
    Assert(ExpectEarly(a, "throw\n1;", false, ParseErrorKind.IllegalLineTerminator))
    Assert(ExpectEarly(a, "const f = (x)\n=> x;", false, ParseErrorKind.UnexpectedToken))

    // Missing const initializer & invalid using
    Assert(ExpectEarly(a, "const x;", false, ParseErrorKind.MissingConstInitializer))
    Assert(ExpectEarly(a, "{ using x; }", false, ParseErrorKind.InvalidUsingDeclaration))
    Assert(ExpectEarly(a, "for (using x in obj) {}", false, ParseErrorKind.InvalidForInOfHead))
}

test "early errors: lexical/var bindings, let-in-lexical, params, strict mode, labels, switch default, proto" (sys: &System) {
    a := sys.arena

    // Duplicate lexical bindings & var/lexical conflicts
    Assert(ExpectEarly(a, "let x = 1; let x = 2;", false, ParseErrorKind.DuplicateLexicalBinding))
    Assert(ExpectEarly(a, "{ const a = 1; let a = 2; }", false, ParseErrorKind.DuplicateLexicalBinding))
    Assert(ExpectEarly(a, "function f(a) { let a = 1; }", false, ParseErrorKind.DuplicateLexicalBinding))
    Assert(ExpectEarly(a, "let x = 1; var x = 2;", false, ParseErrorKind.VarLexicalConflict))
    Assert(ExpectEarly(a, "var x = 1; let x = 2;", false, ParseErrorKind.VarLexicalConflict))
    Assert(ExpectEarly(a, "{ var x = 1; } let x = 2;", false, ParseErrorKind.VarLexicalConflict))

    // `let` bound name in lexical declaration
    Assert(ExpectEarly(a, "let let = 1;", false, ParseErrorKind.LetInLexicalBinding))
    Assert(ExpectEarly(a, "const [let] = [1];", false, ParseErrorKind.LetInLexicalBinding))

    // Annex B.3.4 sloppy block function duplicates allowed; Annex B.3.5 catch var allowed
    _ = ParseOk(a, "{ function f() {} function f() {} }", false).Must()
    _ = ParseOk(a, "try {} catch (e) { var e = 1; }", false).Must()
    // Strict mode disallows duplicate block function decls
    Assert(ExpectEarly(a, "\"use strict\"; { function f() {} function f() {} }", false, ParseErrorKind.DuplicateLexicalBinding))

    // Duplicate parameters: allowed in sloppy simple function, disallowed in strict/non-simple/arrow/method
    _ = ParseOk(a, "function f(a, a) {}", false).Must()
    Assert(ExpectEarly(a, "\"use strict\"; function f(a, a) {}", false, ParseErrorKind.DuplicateParameter))
    Assert(ExpectEarly(a, "function f(a, a = 1) {}", false, ParseErrorKind.DuplicateParameter))
    Assert(ExpectEarly(a, "const g = (a, a) => a;", false, ParseErrorKind.DuplicateParameter))
    Assert(ExpectEarly(a, "const o = { m(a, a) {} };", false, ParseErrorKind.DuplicateParameter))

    // "use strict" with non-simple parameters / legacy octal in prologue
    Assert(ExpectEarly(a, "function f(a = 1) { \"use strict\"; }", false, ParseErrorKind.UseStrictNonSimpleParams))
    Assert(ExpectEarly(a, "function f() { \"\\01\"; \"use strict\"; }", false, ParseErrorKind.StrictOctalInDirective))

    // Strict-mode with / delete / eval & arguments / FutureReservedWord
    Assert(ExpectEarly(a, "\"use strict\"; with (o) {}", false, ParseErrorKind.StrictWithStatement))
    Assert(ExpectEarly(a, "\"use strict\"; delete x;", false, ParseErrorKind.IllegalDelete))
    Assert(ExpectEarly(a, "\"use strict\"; eval = 1;", false, ParseErrorKind.StrictEvalOrArguments))
    Assert(ExpectEarly(a, "\"use strict\"; let arguments = 1;", false, ParseErrorKind.StrictEvalOrArguments))
    Assert(ExpectEarly(a, "\"use strict\"; function eval() {}", false, ParseErrorKind.StrictEvalOrArguments))
    Assert(ExpectEarly(a, "\"use strict\"; let implements = 1;", false, ParseErrorKind.StrictReservedWord))

    // Labels, break, continue, return, switch default, __proto__
    Assert(ExpectEarly(a, "return 1;", false, ParseErrorKind.IllegalReturn))
    Assert(ExpectEarly(a, "break;", false, ParseErrorKind.IllegalBreak))
    Assert(ExpectEarly(a, "continue;", false, ParseErrorKind.IllegalContinue))
    Assert(ExpectEarly(a, "lbl: { continue lbl; }", false, ParseErrorKind.IllegalContinue))
    Assert(ExpectEarly(a, "a: { a: {} }", false, ParseErrorKind.DuplicateLabel))
    Assert(ExpectEarly(a, "l: let x = 1;", false, ParseErrorKind.IllegalLabelledDecl))
    Assert(ExpectEarly(a, "\"use strict\"; l: function f() {}", false, ParseErrorKind.IllegalLabelledDecl))
    Assert(ExpectEarly(a, "switch (x) { default: break; default: break; }", false, ParseErrorKind.MultipleSwitchDefault))
    Assert(ExpectEarly(a, "const o = { __proto__: 1, __proto__: 2 };", false, ParseErrorKind.DuplicateProtoProperty))
    // Allowed non-duplicate proto forms
    _ = ParseOk(a, "const o = { __proto__: 1, ['__proto__']: 2, __proto__() {} };", false).Must()
}

test "early errors: context keywords, super, new.target, private names, module rules" (sys: &System) {
    a := sys.arena

    // Context rules: super, new.target, yield, await, arguments in field/static
    Assert(ExpectEarly(a, "function f() { super(); }", false, ParseErrorKind.IllegalSuperCall))
    Assert(ExpectEarly(a, "class A { constructor() { super(); } }", false, ParseErrorKind.IllegalSuperCall))
    Assert(ExpectEarly(a, "function f() { return super.x; }", false, ParseErrorKind.IllegalSuperProperty))
    Assert(ExpectEarly(a, "new.target;", false, ParseErrorKind.IllegalNewTarget))
    Assert(ExpectEarly(a, "\"use strict\"; yield;", false, ParseErrorKind.IllegalYield))
    Assert(ExpectEarly(a, "function* g(a = yield 1) {}", false, ParseErrorKind.IllegalYield))
    Assert(ExpectEarly(a, "async function f(a = await 1) {}", false, ParseErrorKind.IllegalAwait))
    Assert(ExpectEarly(a, "const a = async (x = await) => x;", false, ParseErrorKind.IllegalAwait))
    Assert(ExpectEarly(a, "async function outer() { const a = async (x = await 1) => x; }", false, ParseErrorKind.IllegalAwait))
    Assert(ExpectEarly(a, "class C { static { await 1; } }", false, ParseErrorKind.IllegalAwait))
    Assert(ExpectEarly(a, "class C { x = arguments; }", false, ParseErrorKind.ArgumentsInClassFieldOrStatic))
    Assert(ExpectEarly(a, "class C { static { arguments; } }", false, ParseErrorKind.ArgumentsInClassFieldOrStatic))

    // Private names: #constructor, duplicate, undeclared, delete #x
    Assert(ExpectEarly(a, "class C { #constructor; }", false, ParseErrorKind.PrivateConstructorName))
    Assert(ExpectEarly(a, "class C { #x; #x; }", false, ParseErrorKind.DuplicatePrivateName))
    Assert(ExpectEarly(a, "class C { #m() {} static #m() {} }", false, ParseErrorKind.DuplicatePrivateName))
    Assert(ExpectEarly(a, "class C { m() { return this.#nope; } }", false, ParseErrorKind.UndeclaredPrivateName))
    Assert(ExpectEarly(a, "class C { #x; m() { delete this.#x; } }", false, ParseErrorKind.IllegalDelete))
    // Allowed getter/setter pair for same private name & staticness
    _ = ParseOk(a, "class C { get #p() { return 1; } set #p(v) {} }", false).Must()

    // Module vs Script & import/export early errors
    Assert(ExpectEarly(a, "import x from 'm';", false, ParseErrorKind.ModuleDeclInScript))
    Assert(ExpectEarly(a, "import.meta;", false, ParseErrorKind.ImportMetaOutsideModule))
    Assert(ExpectEarly(a, "const x = 1; export { x as dup }; export { x as dup };", true, ParseErrorKind.DuplicateExport))
    Assert(ExpectEarly(a, "export const x = 1; export const x = 2;", true, ParseErrorKind.DuplicateLexicalBinding))
    Assert(ExpectEarly(a, "export { missing };", true, ParseErrorKind.UndefinedExport))
    Assert(ExpectEarly(a, "import 'm' with { type: 'json', type: 'css' };", true, ParseErrorKind.DuplicateImportAttribute))
}

test "early errors: F8 deterministic canonical error ranking across phases and offsets" (sys: &System) {
    a := sys.arena

    // 1. Direct unit check of SelectCanonicalError across all 4 ErrorPhases and offsets:
    // Plant Module@2, Resolution@5, BodyAnalysis@20, Syntax@50 -> Syntax@50 MUST win!
    d_mod := ParseDiagnostic(phase: ErrorPhase.Module, kind: ParseErrorKind.UndefinedExport, pos: 2, len: 1)
    d_res := ParseDiagnostic(phase: ErrorPhase.Resolution, kind: ParseErrorKind.UndeclaredPrivateName, pos: 5, len: 1)
    d_body_late := ParseDiagnostic(phase: ErrorPhase.BodyAnalysis, kind: ParseErrorKind.VarLexicalConflict, pos: 30, len: 1)
    d_body_early := ParseDiagnostic(phase: ErrorPhase.BodyAnalysis, kind: ParseErrorKind.DuplicateLexicalBinding, pos: 20, len: 1)
    d_syn_late := ParseDiagnostic(phase: ErrorPhase.Syntax, kind: ParseErrorKind.InvalidAssignmentTarget, pos: 50, len: 1)
    d_syn_early := ParseDiagnostic(phase: ErrorPhase.Syntax, kind: ParseErrorKind.StrictOctalInDirective, pos: 12, len: 1)

    diags_no_syn: [4]ParseDiagnostic = [d_mod, d_res, d_body_late, d_body_early]
    w1 := SelectCanonicalError(diags_no_syn[..]).Must()
    Assert(w1.phase == ErrorPhase.BodyAnalysis)
    Assert(w1.pos == 20)
    Assert(w1.kind == ParseErrorKind.DuplicateLexicalBinding)

    diags_with_syn: [6]ParseDiagnostic = [d_mod, d_res, d_body_late, d_body_early, d_syn_late, d_syn_early]
    w2 := SelectCanonicalError(diags_with_syn[..]).Must()
    Assert(w2.phase == ErrorPhase.Syntax)
    Assert(w2.pos == 12)
    Assert(w2.kind == ParseErrorKind.StrictOctalInDirective)

    diags_res_mod: [2]ParseDiagnostic = [d_mod, d_res]
    w3 := SelectCanonicalError(diags_res_mod[..]).Must()
    Assert(w3.phase == ErrorPhase.Resolution)
    Assert(w3.kind == ParseErrorKind.UndeclaredPrivateName)

    // 2. End-to-end planted multi-error module source:
    //    `export { missing };` (Module @ pos 9) + `class C { m() { this.#u; } }` (Resolution @ pos 41) +
    //    `let a = 1; let a = 2;` (BodyAnalysis @ pos 63) -> BodyAnalysis MUST beat earlier Module & Resolution!
    multi := "export { missing }; class C { m() { this.#u; } } let a = 1; let a = 2;"
    u := try ParseModule(a, "f8.mjs", multi, ParseOptions.Default())
    Assert(u.diagnostics.Len() >= 3)
    canon := u.canonical_error.Must()
    Assert(canon.phase == ErrorPhase.BodyAnalysis)
    Assert(canon.kind == ParseErrorKind.DuplicateLexicalBinding)

    // 3. End-to-end Syntax (`StrictOctalInDirective`) vs Resolution (`UseStrictNonSimpleParams`):
    //    `function f(a = 1) { "\01"; "use strict"; }`: the syntax error stops the parse, so it is the
    //    one reported, and a later fatal syntax error cannot outrank it either.
    Assert(ExpectEarly(a, "function f(a = 1) { \"\\01\"; \"use strict\"; }", false, ParseErrorKind.StrictOctalInDirective))
    Assert(ExpectEarly(a, "function f(a = 1) { \"\\01\"; \"use strict\"; ) }", false, ParseErrorKind.StrictOctalInDirective))
    Assert(ExpectEarly(a, "'use strict'; 010; )", false, ParseErrorKind.StrictOctalInDirective))
}

ExpectEarlyWithOpts(a: &Arena, text: str, is_mod: bool, opts: ParseOptions, want_kind: ParseErrorKind): bool {
    unit := if is_mod {
        ParseModule(a, "early.mjs", text, opts) else err {
            match err {
                ParseError(kind: k, pos: _, phase: _) { return k == want_kind }
                _ { return false }
            }
        }
    } else {
        ParseScript(a, "early.js", text, opts) else err {
            match err {
                ParseError(kind: k, pos: _, phase: _) { return k == want_kind }
                _ { return false }
            }
        }
    }
    if d := unit.canonical_error {
        return d.kind == want_kind
    }
    return false
}

test "L6-27 early errors: shared struct lexical conflict and module export checks" (sys: &System) {
    a := sys.arena
    var on := ParseOptions.Default()
    on.experimental_structs = true

    Assert(ExpectEarlyWithOpts(a, "shared struct S {} let S = 1;", false, on, ParseErrorKind.DuplicateLexicalBinding))
    Assert(ExpectEarlyWithOpts(a, "var S = 1; shared struct S {}", false, on, ParseErrorKind.VarLexicalConflict))
    Assert(ExpectEarlyWithOpts(a, "export { Missing }; shared struct S {}", true, on, ParseErrorKind.UndefinedExport))

    u_ok := ParseModule(a, "ok.mjs", "export { S }; shared struct S { x; }", on).Must()
    Assert(u_ok.canonical_error.IsNone() && u_ok.diagnostics.Len() == 0)
}
