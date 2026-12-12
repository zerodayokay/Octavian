// Why: An empty script or literal has no bindings to instantiate and cannot
// publish a closure. Emitting permanent code for each one-off eval grows
// the code table, source registry and tiering state without a future use.
// What: Return empty completions and materialize a single literal directly from Prism.
// How: The caller already enforced the host code policy and checked all
// lexical, syntactic and early errors in the caller's context. Keep the
// interrupt poll and use ordinary realm-specific object construction.

import oct_front.lumen
import oct_front.prism
import oct_heap.word

// ECMA-262 19.2.1.1 PerformEval (sec-performeval)
EvalLiteral(env: mut Env, unit: &prism.ParseUnit): ?word.Value {
    if unit.bodies.Len() != 1 {
        return none
    }
    body := &unit.bodies[0]
    // Empty statements preserve the last completion. A source made of
    // comments has no statements at all. Let Prism decide where a line
    // comment ends, including U+2028 and U+2029.
    var expression: ?u32 = none
    for index in body.ProgramItems() {
        stmt := body.nodes[int(index)]
        if stmt.kind == prism.NodeKind.EmptyStmt { continue }
        if stmt.kind != prism.NodeKind.ExprStmt || expression.IsSome() { return none }
        expression = some(stmt.a)
    }
    expr := expression else {
        SafepointIfDue(env)
        return some(if TermPending(&*env) { word.Term } else { word.Undefined })
    }
    var node := body.nodes[int(expr)]
    for node.kind == prism.NodeKind.ParenExpr {
        node = body.nodes[int(node.a)]
    }
    match node.kind {
        .LiteralNull | .LiteralBool | .LiteralNum | .LiteralStr | .LiteralBigInt | .LiteralRegex {}
        _ { return none }
    }
    SafepointIfDue(env)
    if TermPending(&*env) { return some(word.Term) }
    i := int(node.a)
    match node.kind {
        .LiteralNull { return some(word.Null) }
        .LiteralBool { return some(word.BoxBool(node.a != 0)) }
        .LiteralNum { return some(word.Box(unit.lits.numbers.Items()[i].val)) }
        .LiteralBigInt { return some(ParseBigIntLiteral(env, unit.lits.bigints.Items()[i].raw_span)) }
        .LiteralStr {
            str_idx := env.s.NewFlat(unit.lits.strings.Items()[i].cooked) else {
                return some(Fault(env, OutOfMemory))
            }
            return some(word.EncodeStringUnchecked(str_idx))
        }
        .LiteralRegex {
            re := &unit.lits.regexes.Items()[i]
            src := env.s.NewFlat(re.pattern) else {
                return some(Fault(env, OutOfMemory))
            }
            return some(RegExpFromLiteral(env, src, lumen.RegExpFlagBits(re.flags_bytes)))
        }
        _ { return none }
    }
}
