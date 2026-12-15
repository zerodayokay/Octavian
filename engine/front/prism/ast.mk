// Why: Defines the compact AST node layout, error diagnostics, function kinds, atom interning, and literal tables produced by Prism.
// What: `ErrorPhase`, `ParseErrorKind`, `ParseDiagnostic`, `ParseError`, `ParseResultError`, `SelectCanonicalError`, `FunctionKind`, `NodeKind`, `NodeFlag*`, `AstNode`, `AtomTable`, `NumberLit`/`BigIntLit`/`StringLit`/`TemplateQuasiLit`/`RegexLit`, and `LiteralTable`.
// How: `AstNode` packs into 16 bytes (`NodeKind` <= 256 variants); `AtomTable` interns script identifiers with keyed SipHash to resist hash flooding; `SelectCanonicalError` ranks errors deterministically by phase then byte offset.

import prism.regexp

/// Error phase used for deterministic error ranking.
/// Priority order: `Syntax` < `BodyAnalysis` < `Resolution` < `Module`.
export enum ErrorPhase {
    /// Lexical or syntactic grammar error.
    Syntax
    /// Per-body static semantic error checked after parsing a body.
    BodyAnalysis
    /// Cross-body resolution early error (parameters, private names).
    Resolution
    /// Module-record early error (`import.meta` outside module, export checks).
    Module
}

/// Specific parse or static early-error kind.
export enum ParseErrorKind {
    /// Unexpected token or malformed syntax.
    UnexpectedToken
    /// Unexpected end of input.
    UnexpectedEof
    /// Native stack reserve or parser recursion limit exceeded (`RangeError`).
    StackOverflow
    /// Malformed numeric/string/template/regex token from lexer.
    LexicalError
    /// Invalid template escape in an untagged template literal.
    InvalidTemplateEscape
    /// Invalid left-hand side in assignment, update, or `for-in`/`for-of`.
    InvalidAssignmentTarget
    /// Cover grammar leftover (`{a = 1}`, `()`, `(...x)` not rewritten to pattern/arrow).
    InvalidCoverGrammar
    /// Mixing `??` with `&&` or `||` without parentheses.
    NullishCoalescingMix
    /// Unparenthesized unary expression on left-hand side of `**`.
    ExponentiationUnaryLhs
    /// Optional chain inside `new` callee or tagged template.
    InvalidOptionalChain
    /// Escaped keyword used in keyword position, or escaped reserved word as identifier.
    EscapedKeyword
    /// Strict-mode `FutureReservedWord` used as identifier in strict code.
    StrictReservedWord
    /// `yield` used illegally or outside/inside generator.
    IllegalYield
    /// `await` used illegally (e.g. module top-level or async body identifier).
    IllegalAwait
    /// `new.target` outside function / class field / static block.
    IllegalNewTarget
    /// `super()` call outside derived class constructor.
    IllegalSuperCall
    /// `super.prop` / `super[expr]` outside method / constructor / field / static block.
    IllegalSuperProperty
    /// `return` statement outside function body.
    IllegalReturn
    /// `break` outside loop/switch or naming an undefined label.
    IllegalBreak
    /// `continue` outside loop or naming a non-loop/undefined label.
    IllegalContinue
    /// Duplicate label in nested labelled statements.
    DuplicateLabel
    /// Labelled declaration where specification forbids it.
    IllegalLabelledDecl
    /// `with` statement in strict mode.
    StrictWithStatement
    /// `delete` of bare identifier in strict mode, or `delete` of private identifier.
    IllegalDelete
    /// Assignment or binding to `eval` or `arguments` in strict mode.
    StrictEvalOrArguments
    /// `let` used as a binding identifier in `let`/`const`/`using`/`await using`.
    LetInLexicalBinding
    /// Duplicate lexical declaration in the same scope.
    DuplicateLexicalBinding
    /// Lexical binding conflicts with `var` or function-scoped declaration.
    VarLexicalConflict
    /// Duplicate formal parameter where forbidden.
    DuplicateParameter
    /// `"use strict"` directive in a function with non-simple parameter list.
    UseStrictNonSimpleParams
    /// Legacy octal literal or escape lexed before the `"use strict"` that makes its code
    /// strict took effect: earlier in the directive prologue, or the token right after it.
    StrictOctalInDirective
    /// Multiple `default` clauses in a `switch` statement.
    MultipleSwitchDefault
    /// Duplicate `__proto__` property definition in an object literal.
    DuplicateProtoProperty
    /// `arguments` referenced directly in a class field initializer or static block.
    ArgumentsInClassFieldOrStatic
    /// Private identifier `#constructor` declared in a class.
    PrivateConstructorName
    /// Duplicate private identifier in the same class body.
    DuplicatePrivateName
    /// Private identifier referenced without an enclosing class declaration.
    UndeclaredPrivateName
    /// `using` or `await using` in a disallowed position or without initializer/identifier.
    InvalidUsingDeclaration
    /// `import` or `export` declaration outside module goal.
    ModuleDeclInScript
    /// `import.meta` outside module goal.
    ImportMetaOutsideModule
    /// Duplicate export name in module.
    DuplicateExport
    /// Exported local name not declared in module.
    UndefinedExport
    /// Duplicate key in import attributes `with { ... }`.
    DuplicateImportAttribute
    /// Missing initializer on `const` declaration.
    MissingConstInitializer
    /// Invalid `for-in` / `for-of` loop head (e.g. initializer in head, `for (async of ...)`).
    InvalidForInOfHead
    /// Unterminated or invalid line terminator after `throw` / `=>` / etc.
    IllegalLineTerminator
    /// Unsupported TypeScript run-time form (`enum`, `namespace`, parameter property, `import x =`, `export =`, or JSX).
    TsRuntimeForm
    /// Unsupported TypeScript/ECMAScript `@decorator` syntax (refused instead of silently erased).
    UnsupportedDecorator
    /// Unsupported TypeScript type-level construct in Velox `schema<T>()` / `route.*<Req, Res>` lowering.
    VeloxSchemaUnsupportedType
    /// Unresolved type identifier in Velox Phase-A single-unit schema lowering.
    VeloxSchemaUnresolvedType
    /// Non-discriminated or invalid union in Velox schema lowering.
    VeloxSchemaInvalidUnion
    /// Invalid type-argument arity on `schema<T>()` or `route.*<Req, Res>`.
    VeloxSchemaInvalidArgs
}

/// Returns true iff `kind` maps to a JavaScript `RangeError`.
export ParseErrorKind.IsRangeError(self): bool {
    return match self {
        .StackOverflow { true }
        _ { false }
    }
}

/// Diagnostic record produced during lexing, parsing, body analysis, or resolution.
export struct ParseDiagnostic {
    /// Phase in which the diagnostic was detected.
    export phase: ErrorPhase
    /// Specific diagnostic kind.
    export kind: ParseErrorKind
    /// Byte offset of the offending token in `Source.bytes`.
    export pos: u32
    /// Byte length of the offending token span.
    export len: u32
}

/// Returns the human-readable error message for `self.kind`.
export ParseDiagnostic.Message(&self): str {
    return self.kind.Message()
}

/// Fatal parse error returned when parsing aborts (e.g. `StackOverflow` or first fatal syntax error).
export error ParseError(kind: ParseErrorKind, pos: u32, phase: ErrorPhase)

/// Returns a concise human-readable message for `self` (`ParseErrorKind`).
export ParseErrorKind.Message(self): str {
    return match self {
        .UnexpectedToken { "Unexpected token" }
        .UnexpectedEof { "Unexpected end of input" }
        .StackOverflow { "Maximum call stack size exceeded" }
        .LexicalError { "Invalid lexical token" }
        .InvalidTemplateEscape { "Invalid escape sequence in untagged template literal" }
        .InvalidAssignmentTarget { "Invalid left-hand side in assignment" }
        .InvalidCoverGrammar { "Invalid cover grammar expression" }
        .NullishCoalescingMix { "Cannot mix '??' with '&&' or '||' without parentheses" }
        .ExponentiationUnaryLhs { "Unary operator used immediately before exponentiation expression" }
        .InvalidOptionalChain { "Invalid optional chain" }
        .EscapedKeyword { "Keyword must not contain escaped characters" }
        .StrictReservedWord { "Unexpected strict mode reserved word" }
        .IllegalYield { "Unexpected 'yield' expression" }
        .IllegalAwait { "Unexpected 'await' expression" }
        .IllegalNewTarget { "new.target expression is not allowed here" }
        .IllegalSuperCall { "super() call unexpected here" }
        .IllegalSuperProperty { "'super' keyword unexpected here" }
        .IllegalReturn { "Illegal return statement" }
        .IllegalBreak { "Illegal break statement" }
        .IllegalContinue { "Illegal continue statement" }
        .DuplicateLabel { "Label has already been declared" }
        .IllegalLabelledDecl { "Labelled declaration not allowed here" }
        .StrictWithStatement { "Strict mode code may not include a with statement" }
        .IllegalDelete { "Delete not allowed" }
        .StrictEvalOrArguments { "Unexpected eval or arguments in strict mode" }
        .LetInLexicalBinding { "let is disallowed as a lexically bound name" }
        .DuplicateLexicalBinding { "Identifier has already been declared" }
        .VarLexicalConflict { "Identifier has already been declared" }
        .DuplicateParameter { "Duplicate parameter name not allowed in this context" }
        .UseStrictNonSimpleParams { "Illegal 'use strict' directive in function with non-simple parameter list" }
        .StrictOctalInDirective { "Octal escape sequences are not allowed in strict mode" }
        .MultipleSwitchDefault { "More than one default clause in switch statement" }
        .DuplicateProtoProperty { "Duplicate __proto__ fields are not allowed in object literals" }
        .ArgumentsInClassFieldOrStatic { "'arguments' is not allowed in class field initializer or static block" }
        .PrivateConstructorName { "Classes may not have a field named '#constructor'" }
        .DuplicatePrivateName { "Private identifier has already been declared" }
        .UndeclaredPrivateName { "Private field must be declared in an enclosing class" }
        .InvalidUsingDeclaration { "Invalid 'using' declaration" }
        .ModuleDeclInScript { "Cannot use import or export statement outside a module" }
        .ImportMetaOutsideModule { "Cannot use 'import.meta' outside a module" }
        .DuplicateExport { "Duplicate export name" }
        .UndefinedExport { "Exported binding is not defined in module" }
        .DuplicateImportAttribute { "Duplicate import attribute key" }
        .MissingConstInitializer { "Missing initializer in const declaration" }
        .InvalidForInOfHead { "Invalid left-hand side in for-in/for-of loop" }
        .IllegalLineTerminator { "Illegal newline after token" }
        .TsRuntimeForm { "TypeScript enum, namespace, parameter property, import or export assignment, or JSX: not supported yet" }
        .UnsupportedDecorator { "Decorators are not supported" }
        .VeloxSchemaUnsupportedType { "Unsupported TypeScript type construct in Velox schema lowering" }
        .VeloxSchemaUnresolvedType { "Unresolved TypeScript type in Velox schema lowering" }
        .VeloxSchemaInvalidUnion { "Union type has no unique string-literal discriminator in Velox schema lowering" }
        .VeloxSchemaInvalidArgs { "Invalid type arguments for Velox schema/route lowering" }
    }
}

/// Combined error union for Prism parsing and skimming entry points.
export type ParseResultError = OutOfMemory | LexError | ParseError

// Returns numeric priority rank for `phase` (smaller rank wins).
PhaseRank(phase: ErrorPhase): int {
    return match phase {
        .Syntax { 0 }
        .BodyAnalysis { 1 }
        .Resolution { 2 }
        .Module { 3 }
    }
}

/// Selects the canonical error among `diags` deterministically:
/// smallest `ErrorPhase` (`Syntax` < `BodyAnalysis` < `Resolution` < `Module`),
/// then smallest byte offset `pos` within that phase.
export SelectCanonicalError(diags: []ParseDiagnostic): ?ParseDiagnostic {
    if diags.Len() == 0 {
        return none
    }
    var best := diags[0]
    var best_rank := PhaseRank(best.phase)
    for i in 1..diags.Len() {
        d := diags[i]
        r := PhaseRank(d.phase)
        if r < best_rank || (r == best_rank && d.pos < best.pos) {
            best = d
            best_rank = r
        }
    }
    return some(best)
}

// Copies a span of the source into `a`, which the unit keeps without `src`.
CopyBytesToArena(a: &Arena, items: []u8): OutOfMemory![]u8 from a {
    out := try a.Slice[u8](items.Len())
    for i in 0..items.Len() {
        out[i] = items[i]
    }
    return out[..]
}

/// Function / body kind for a parsed body.
export enum FunctionKind {
    /// Top-level `Script` body.
    Script
    /// Top-level `Module` body.
    Module
    /// `eval` body.
    Eval
    /// Normal function declaration or expression.
    Function
    /// Arrow function `=>`.
    Arrow
    /// Concise object or class method.
    Method
    /// Property getter `get x()`.
    Getter
    /// Property setter `set x(v)`.
    Setter
    /// Base class `constructor`.
    ClassConstructor
    /// Derived class `constructor` (`extends`).
    DerivedConstructor
    /// Generator function `function*`.
    Generator
    /// Async function `async function`.
    AsyncFunction
    /// Async generator function `async function*`.
    AsyncGenerator
    /// Async arrow function `async (...) =>`.
    AsyncArrow
    /// Async method `async m()`.
    AsyncMethod
    /// Generator method `*m()`.
    GeneratorMethod
    /// Async generator method `async *m()`.
    AsyncGeneratorMethod
    /// Class field initializer expression body.
    ClassFieldInit
    /// Class `static { ... }` block body.
    StaticBlock
}

/// Returns true iff `kind` is an arrow function (`Arrow` or `AsyncArrow`).
export FunctionKind.IsArrow(self): bool {
    return match self {
        .Arrow | .AsyncArrow { true }
        _ { false }
    }
}

/// Returns true iff `kind` is a generator (`Generator`, `AsyncGenerator`, `GeneratorMethod`, `AsyncGeneratorMethod`).
export FunctionKind.IsGenerator(self): bool {
    return match self {
        .Generator | .AsyncGenerator | .GeneratorMethod | .AsyncGeneratorMethod { true }
        _ { false }
    }
}

/// Returns true iff `kind` is an async function (`AsyncFunction`, `AsyncGenerator`, `AsyncArrow`, `AsyncMethod`, `AsyncGeneratorMethod`).
export FunctionKind.IsAsync(self): bool {
    return match self {
        .AsyncFunction | .AsyncGenerator | .AsyncArrow | .AsyncMethod | .AsyncGeneratorMethod { true }
        _ { false }
    }
}

/// Returns true iff `kind` is a method/constructor/getter/setter owning a home object.
export FunctionKind.HasHomeObject(self): bool {
    return match self {
        .Method | .Getter | .Setter | .ClassConstructor | .DerivedConstructor |
            .AsyncMethod | .GeneratorMethod | .AsyncGeneratorMethod { true }
        _ { false }
    }
}

/// AST node kind discriminant (<= 256 variants so `AstNode` fits in 16 bytes).
export enum NodeKind {
    /// Root body node: `a` = extra span of top-level items `(start, count)`, `b` = `params_node`.
    Program
    /// Block `{ ... }`: `a` = extra span `(start, count)`, `b` = scope index or 0.
    Block
    /// Empty statement `;`.
    EmptyStmt
    /// Expression statement: `a` = expr node, `flags` includes `NodeFlagDirective` if directive.
    ExprStmt
    /// `if (cond) then (else alt)`: `a` = cond, `b` = extra index `(then_node, alt_node_or_0)`.
    IfStmt
    /// `while (cond) body`: `a` = cond, `b` = body.
    WhileStmt
    /// `do body while (cond)`: `a` = body, `b` = cond.
    DoWhileStmt
    /// `for (init; test; update) body`: `a` = extra index `(init, test, update, body)`.
    ForStmt
    /// `for (lhs in rhs) body`: `a` = extra index `(lhs, rhs, body)`.
    ForInStmt
    /// `for [await] (lhs of rhs) body`: `a` = extra index `(lhs, rhs, body)`.
    ForOfStmt
    /// `switch (disc) { cases... }`: `a` = disc, `b` = extra span `(start, count)` of `SwitchCase`.
    SwitchStmt
    /// `case test: stmts...` or `default: stmts...`: `a` = test (`0` for `default`), `b` = extra span `(start, count)`.
    SwitchCase
    /// `break [label]`: `a` = label atom (`0` if unlabeled).
    BreakStmt
    /// `continue [label]`: `a` = label atom (`0` if unlabeled).
    ContinueStmt
    /// `return [expr]`: `a` = expr (`0` if none).
    ReturnStmt
    /// `throw expr`: `a` = expr.
    ThrowStmt
    /// `try block [catch] [finally]`: `a` = block, `b` = extra index `(catch_or_0, finally_or_0)`.
    TryStmt
    /// `catch [(param)] block`: `a` = param (`0` if optional catch), `b` = block.
    CatchClause
    /// `with (obj) body`: `a` = obj, `b` = body.
    WithStmt
    /// `debugger;`.
    DebuggerStmt
    /// `label: stmt`: `a` = label atom, `b` = stmt.
    LabelledStmt
    /// `var decls...`: `a` = extra span `(start, count)` of `DeclItem`.
    VarDecl
    /// `let` / `const` / `using` / `await using`: `a` = extra span `(start, count)` of `DeclItem`.
    LexicalDecl
    /// Single declarator `pattern [= init]`: `a` = pattern node, `b` = init node (`0` if none).
    DeclItem
    /// `function` declaration or expression stub: `a` = `body_id`, `b` = `name_atom`.
    FunctionDecl
    /// `function` expression stub: `a` = `body_id`, `b` = `name_atom`.
    FunctionExpr
    /// `(...) => ...` stub: `a` = `body_id`, `b` = param/body summary.
    ArrowExpr
    /// `class [name] [extends] { ... }`: `a` = extra index `(name_atom, super_or_0, elem_start, elem_count)`.
    ClassDecl
    /// `class` expression: `a` = extra index `(name_atom, super_or_0, elem_start, elem_count)`.
    ClassExpr
    /// Class element (method, field, static block): `a` = extra index `(key_or_0, value_or_body_id)`.
    ClassMethod
    /// Class field definition: `a` = key node (`0` if private atom in `b`), `b` = init `body_id` or `0` / extra.
    ClassField
    /// Class static block: `a` = `body_id`.
    ClassStaticBlock
    /// `import ... from "spec"`: `a` = extra index of `(default_atom, ns_atom, spec_lit, spec_count,
    /// specs..., attr_count, attrs...)`; `flags`: `NodeFlagGetter` source phase, `NodeFlagSetter` defer, `NodeFlagDefault` attributes.
    ImportDecl
    /// Import specifier `imported as local`: `a` = imported atom (or lit), `b` = local atom.
    ImportSpecifier
    /// `export ...`: `a` = extra index of `(decl, 0, 0, 0)` for a declaration, or of `(0, src_lit_or_0,
    /// spec_count, specs..., attr_count, attrs...)` for a list; `NodeFlagDefault` when it has `from`.
    ExportDecl
    /// Export specifier `local as exported`: `a` = local atom, `b` = exported atom.
    ExportSpecifier
    /// `export default ...`: `a` = expr or decl node.
    ExportDefaultDecl
    /// `export * [as ns] from "spec"`: `a` = ns atom (`0` if none), `b` = extra index of `(src_lit, attr_count, attrs...)`.
    ExportAll
    /// Import attribute entry `key: "val"`: `a` = key atom, `b` = val literal index.
    ImportAttribute
    /// `null` literal.
    LiteralNull
    /// `true` / `false` literal (`a` = `1` or `0`).
    LiteralBool
    /// Numeric literal: `a` = literal table index.
    LiteralNum
    /// BigInt literal: `a` = literal table index.
    LiteralBigInt
    /// String literal: `a` = literal table index.
    LiteralStr
    /// RegExp literal: `a` = literal table index.
    LiteralRegex
    /// `this` expression.
    ThisExpr
    /// `super` expression (inside `super(...)` or `super.x`).
    SuperExpr
    /// Identifier reference: `a` = atom id, `b` = reference id (assigned during scope prep).
    IdentRef
    /// Private identifier `#name`: `a` = atom id (without `#`).
    PrivateIdentRef
    /// Array literal `[a,, ...b]`: `a` = extra span `(start, count)` of elements.
    ArrayExpr
    /// Elision `,` in array literal or array pattern.
    Elision
    /// Object literal `{ ... }`: `a` = extra span `(start, count)` of `Property` / `SpreadExpr`.
    ObjectExpr
    /// Object property `{ key: val }` / `{ a }` / `{ a = 1 }`: `a` = key node, `b` = value node.
    Property
    /// Object literal method, getter or setter `{ m() {} }`: `a` = key node, `b` = the method's body id;
    /// flags carry async, generator, getter, setter and computed.
    MethodProperty
    /// Spread `...arg`: `a` = arg node.
    SpreadExpr
    /// Template literal `` `a${b}c` ``: `a` = extra span `(start, count)` alternating quasi/expr.
    TemplateExpr
    /// Tagged template `` tag`...` ``: `a` = tag expr, `b` = `TemplateExpr` node.
    TaggedTemplateExpr
    /// Template quasi chunk: `a` = literal table index.
    TemplateQuasi
    /// Unary operator (`+`, `-`, `!`, `~`, `typeof`, `void`, `delete`, `await`): `a` = `TokenKind` ordinal, `b` = operand.
    UnaryExpr
    /// Update operator (`++`, `--`, prefix or postfix via `NodeFlagPostfix`): `a` = `TokenKind` ordinal, `b` = operand.
    UpdateExpr
    /// Binary operator (`+`, `-`, `*`, `/`, `%`, `**`, `<<`, `>>`, `>>>`, `<`, `<=`, `>`, `>=`, `==`, `!=`, `===`, `!==`, `&`, `^`, `|`, `in`, `instanceof`):
    /// `a` = extra index `(op_tok_ord, lhs, rhs)`.
    BinaryExpr
    /// Logical operator (`&&`, `||`, `??`): `a` = extra index `(op_tok_ord, lhs, rhs)`.
    LogicalExpr
    /// Assignment (`=`, `+=`, `&&=`, etc.): `a` = extra index `(op_tok_ord, lhs, rhs)`.
    AssignExpr
    /// Conditional `test ? cons : alt`: `a` = test, `b` = extra index `(cons, alt)`.
    ConditionalExpr
    /// Comma sequence `(a, b, c)`: `a` = extra span `(start, count)`.
    SequenceExpr
    /// Call expression `callee(args...)`: `a` = callee, `b` = extra span `(start, count)`.
    CallExpr
    /// Optional chain wrapper `base?.(...)` / `base?.[...]` / `base?.prop`: `a` = inner chain node.
    OptChainExpr
    /// `new callee(args...)`: `a` = callee, `b` = extra span `(start, count)`.
    NewExpr
    /// Member `obj.prop`: `a` = obj, `b` = property atom.
    MemberExpr
    /// Computed member `obj[key]`: `a` = obj, `b` = key expr.
    KeyedMemberExpr
    /// Private member `obj.#priv`: `a` = obj, `b` = private atom.
    PrivateMemberExpr
    /// `new.target` (`a == 0`) or `import.meta` (`a == 1`).
    MetaProperty
    /// Dynamic `import(spec, [opts])` / `import.source(...)` / `import.defer(...)`: `a` = spec, `b` = opts (`0` if none).
    DynamicImport
    /// `await expr`: `a` = expr.
    AwaitExpr
    /// `yield [expr]` / `yield* expr`: `a` = expr (`0` if bare `yield`).
    YieldExpr
    /// Binding identifier in declarations/patterns/params: `a` = atom id, `b` = binding id (assigned by scope).
    BindingIdent
    /// Array destructuring pattern `[a,, ...rest]`: `a` = extra span `(start, count)`.
    ArrayPattern
    /// Object destructuring pattern `{ a, b: c = 1, ...rest }`: `a` = extra span `(start, count)` of `PropertyPattern`.
    ObjectPattern
    /// Property pattern `key: target` (or shorthand): `a` = key node, `b` = target pattern.
    PropertyPattern
    /// Default value pattern `target = init`: `a` = target pattern, `b` = init expr.
    AssignPattern
    /// Rest element `...target`: `a` = target pattern.
    RestElement
    /// Formal parameter list: `a` = extra span `(start, count)` of `ParamItem` / pattern nodes.
    FormalParams
    /// Inner body stub referencing `body_id` in `a`: `b` = `FunctionKind` ordinal.
    BodyStub
    /// Parenthesized wrapper preserved only when needed (e.g. `(eval)(x)` direct-eval vs indirect): `a` = inner expr.
    ParenExpr
    /// `shared struct Name [extends Base] { ... }`: `a` = extra index `(name_atom, super_or_0, field_count, fields...)`.
    SharedStructDecl
    /// Shared struct field definition (Stage 2 `shared struct`): `a` = key node, `b` = init expr node or `0`.
    SharedStructField
}

/// Node flag bit: strict mode active.
export const NodeFlagStrict: u16 = 0x0001
/// Node flag bit: computed property key `[expr]`.
export const NodeFlagComputed: u16 = 0x0002
/// Node flag bit: shorthand property `{ a }`.
export const NodeFlagShorthand: u16 = 0x0004
/// Node flag bit: static class element.
export const NodeFlagStatic: u16 = 0x0008
/// Node flag bit: async function / method / arrow / `for await`.
export const NodeFlagAsync: u16 = 0x0010
/// Node flag bit: generator (`*`) or `yield*` delegate.
export const NodeFlagGenerator: u16 = 0x0020
/// Node flag bit: optional chaining (`?.`).
export const NodeFlagOptional: u16 = 0x0040
/// Node flag bit: postfix update (`x++` / `x--`).
export const NodeFlagPostfix: u16 = 0x0080
/// Node flag bit: `default` export / switch default.
export const NodeFlagDefault: u16 = 0x0100
/// Node flag bit: `const` lexical declaration.
export const NodeFlagConst: u16 = 0x0200
/// Node flag bit: `using` or `await using` lexical declaration.
export const NodeFlagUsing: u16 = 0x0400
/// Node flag bit: directive prologue string literal.
export const NodeFlagDirective: u16 = 0x0800
/// Node flag bit: private identifier key (`#x`).
export const NodeFlagPrivate: u16 = 0x1000
/// Node flag bit: getter (`get`) or source-phase import.
export const NodeFlagGetter: u16 = 0x2000
/// Node flag bit: setter (`set`) or defer-phase import.
export const NodeFlagSetter: u16 = 0x4000
/// Node flag bit: direct `eval(...)` call or parenthesized expression marker.
export const NodeFlagDirectEval: u16 = 0x8000

/// Canonical AST operator code for simple assignment `=`.
export const AstOpEq: u32 = 1

/// Encodes an operator `TokenKind` into a stable `u32` AST operator payload code.
export TokenKindToOpCode(k: TokenKind): u32 {
    return match k {
        .Eq { AstOpEq }
        .PlusEq { 2 }
        .MinusEq { 3 }
        .StarEq { 4 }
        .SlashEq { 5 }
        .PercentEq { 6 }
        .StarStarEq { 7 }
        .LtLtEq { 8 }
        .GtGtEq { 9 }
        .GtGtGtEq { 10 }
        .AmpEq { 11 }
        .PipeEq { 12 }
        .CaretEq { 13 }
        .AmpAmpEq { 14 }
        .PipePipeEq { 15 }
        .QuestionQuestionEq { 16 }
        .Plus { 17 }
        .Minus { 18 }
        .Star { 19 }
        .Slash { 20 }
        .Percent { 21 }
        .StarStar { 22 }
        .LtLt { 23 }
        .GtGt { 24 }
        .GtGtGt { 25 }
        .Lt { 26 }
        .LtEq { 27 }
        .Gt { 28 }
        .GtEq { 29 }
        .KwIn { 30 }
        .KwInstanceof { 31 }
        .EqEq { 32 }
        .BangEq { 33 }
        .EqEqEq { 34 }
        .BangEqEq { 35 }
        .Amp { 36 }
        .Caret { 37 }
        .Pipe { 38 }
        .AmpAmp { 39 }
        .PipePipe { 40 }
        .QuestionQuestion { 41 }
        .Bang { 42 }
        .Tilde { 43 }
        .KwDelete { 44 }
        .KwVoid { 45 }
        .KwTypeof { 46 }
        .PlusPlus { 47 }
        .MinusMinus { 48 }
        _ { 0 }
    }
}

/// Compact 16-byte AST node.
export struct AstNode {
    /// Node discriminant.
    export kind: NodeKind
    /// Bitset of `NodeFlag*` constants.
    export flags: u16
    /// Byte offset of first token of this node in `Source.bytes`.
    export pos: u32
    /// First payload word (child node index, atom id, literal index, or extra index).
    export a: u32
    /// Second payload word (child node index, atom id, extra count, etc.).
    export b: u32
}

/// Sentinel atom id representing "no atom / anonymous".
export const NoAtom: u32 = 0

/// Arena-backed identifier and property-name interner producing dense `u32` atom ids.
export view struct AtomTable {
    a: &Arena
    names: List[str]
    index_map: Map[str, u32]
}

/// Creates an initialized `AtomTable` in arena `a` (index 0 reserved for `NoAtom`). Its names
/// come from script, so they are hashed with SipHash under `key` to prevent hash-flooding DoS.
export AtomTable.New(a: &Arena, key: HashKey): OutOfMemory!AtomTable from a {
    var names := List[str].New(a)
    try names.Push("") // 0 = NoAtom
    return AtomTable(
        a: a,
        names: names,
        index_map: Map[str, u32].NewKeyed(a, key),
    )
}

/// Interns `name` (copying bytes into `self.a`), returning its unique `u32` atom id (`>= 1`, or `0` if empty).
export AtomTable.Intern(mut self, name: str): OutOfMemory!u32 {
    if name.Len() == 0 {
        return NoAtom
    }
    if existing := self.index_map.Get(&name) {
        return *existing
    }
    dup := try self.a.Dup(name)
    id := Trunc[u32](self.names.Len())
    try self.names.Push(dup)
    try self.index_map.Set(dup, id)
    return id
}

/// Interns cooked string bytes as an atom id: `none` when they are not well-formed
/// Unicode (a lone surrogate in WTF-8), which an atom of this table cannot name yet.
export AtomTable.InternBytes(mut self, bytes: []u8): OutOfMemory!?u32 {
    s := str.From(bytes) else { return none }
    return some(try self.Intern(s))
}

/// Looks up `name` without allocating; returns `NoAtom` (`0`) if not interned.
export AtomTable.Lookup(&self, name: str): u32 {
    if name.Len() == 0 {
        return NoAtom
    }
    if existing := self.index_map.Get(&name) {
        return *existing
    }
    return NoAtom
}

/// Returns the interned `str` for `atom_id`, or `""` if `atom_id` is out of range (G1).
export AtomTable.Name(&self, atom_id: u32): str from self {
    idx := int(atom_id)
    if idx <= 0 || idx >= self.names.Len() {
        return ""
    }
    return self.names.Items()[idx]
}

/// Returns total number of entries in `AtomTable` (including `NoAtom` at 0).
export AtomTable.Count(&self): int {
    return self.names.Len()
}

/// Decoded numeric literal entry in `LiteralTable`.
export struct NumberLit {
    /// IEEE-754 double value computed via `NumericValue`.
    export val: f64
    /// Source byte start offset.
    export start: u32
    /// Source byte length.
    export len: u32
}

/// Decoded BigInt literal entry in `LiteralTable`.
export struct BigIntLit {
    /// Raw digit span (without trailing `n`) in `Source.bytes`.
    export raw_span: []u8
    /// Source byte start offset.
    export start: u32
    /// Source byte length.
    export len: u32
}

/// Decoded string literal entry in `LiteralTable`.
export struct StringLit {
    /// Cooked canonical WTF-8 bytes.
    export cooked: []u8
    /// True iff the literal contained Annex B.1.2 legacy octal escapes or `\8`/`\9`.
    export has_legacy_octal: bool
    /// True iff the literal contained any escape sequence.
    export has_escape: bool
}

/// Decoded template quasi chunk in `LiteralTable`.
export struct TemplateQuasiLit {
    /// Raw template string with CRLF/CR normalized to LF (`TRV`).
    export raw: []u8
    /// Cooked WTF-8 bytes (`none` if the chunk contained `NotEscapeSequence`).
    export cooked: ?[]u8
}

/// Validated regular expression literal entry in `LiteralTable`.
export struct RegexLit {
    /// Pattern bytes between `/.../`.
    export pattern: []u8
    /// Flag bytes after closing `/`.
    export flags_bytes: []u8
    /// Parsed and validated pattern metadata from `prism.regexp`.
    export parsed: regexp.ParsedPattern
}

/// Arena-backed table of parsed literals referenced by `AstNode` payload indexes.
export view struct LiteralTable {
    /// Numeric literals.
    export numbers: List[NumberLit]
    /// BigInt literals.
    export bigints: List[BigIntLit]
    /// String literals.
    export strings: List[StringLit]
    /// Template quasi chunks.
    export quasis: List[TemplateQuasiLit]
    /// Regular expression literals.
    export regexes: List[RegexLit]
}

/// Creates an empty `LiteralTable` in arena `a`.
export LiteralTable.New(a: &Arena): LiteralTable from a {
    return LiteralTable(
        numbers: List[NumberLit].New(a),
        bigints: List[BigIntLit].New(a),
        strings: List[StringLit].New(a),
        quasis: List[TemplateQuasiLit].New(a),
        regexes: List[RegexLit].New(a),
    )
}

/// Appends a `NumberLit` and returns its index.
export LiteralTable.AddNumber(mut self, lit: NumberLit): OutOfMemory!u32 {
    idx := Trunc[u32](self.numbers.Len())
    try self.numbers.Push(lit)
    return idx
}

/// Appends a `BigIntLit` and returns its index.
export LiteralTable.AddBigInt(mut self, lit: BigIntLit into self): OutOfMemory!u32 {
    idx := Trunc[u32](self.bigints.Len())
    try self.bigints.Push(lit)
    return idx
}

/// Appends a `StringLit` and returns its index.
export LiteralTable.AddString(mut self, lit: StringLit into self): OutOfMemory!u32 {
    idx := Trunc[u32](self.strings.Len())
    try self.strings.Push(lit)
    return idx
}

/// Replaces the `StringLit` at `idx` in place (used by deferred Velox schema lowering).
export LiteralTable.SetString(mut self, idx: u32, lit: StringLit into self) {
    at := int(idx)
    if at >= 0 && at < self.strings.Len() {
        self.strings.ItemsMut()[at] = lit
    }
}

/// Appends a `TemplateQuasiLit` and returns its index.
export LiteralTable.AddQuasi(mut self, lit: TemplateQuasiLit into self): OutOfMemory!u32 {
    idx := Trunc[u32](self.quasis.Len())
    try self.quasis.Push(lit)
    return idx
}

/// Appends a `RegexLit` and returns its index.
export LiteralTable.AddRegex(mut self, lit: RegexLit into self): OutOfMemory!u32 {
    idx := Trunc[u32](self.regexes.Len())
    try self.regexes.Push(lit)
    return idx
}
