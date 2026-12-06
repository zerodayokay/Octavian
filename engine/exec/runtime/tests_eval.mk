// Why: PerformEval and CreateDynamicFunction edge cases before parsing must short-circuit
// non-strings and apply default compilation hooks consistently.
// What: unit test for PerformEval, HostEnsureCanCompileStrings, and DynamicFunctionSource.
// How: checks non-string eval passthrough, default permissive CSP hook behavior, and
// parameter/body source assembly.

import oct_heap.word
import oct_object.string

EvalBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    // PerformEval step 2: a non-String argument is the result, direct or indirect.
    ck.That(PerformEval(env, word.BoxInt32(4), false, false) == word.BoxInt32(4) && PerformEval(env, word.Null, true, true) == word.Null)
    // The default host hook allows every compilation.
    ck.That(HostEnsureCanCompileStrings(env, NoArgs[..], word.Undefined, true) == word.True)
    // CreateDynamicFunction's source text: the parameters joined with ",", the body between line feeds.
    a1 := Str(env, "a") else {
        ck.That(false)
        return
    }
    body := Str(env, "return a") else {
        ck.That(false)
        return
    }
    src := DynamicFunctionSource(env, [a1, word.BoxInt32(2)][..], body)
    ck.That(IsStr(env, src, "function anonymous(a,2\n) {\nreturn a\n}"))
    ck.That(IsStr(env, DynamicFunctionSource(env, NoArgs[..], word.Undefined), "function anonymous(\n) {\nundefined\n}"))
    // A parameter whose conversion throws (an object with no toString or valueOf) stops the steps: EXC.
    o := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(DynamicFunctionSource(env, [word.EncodeObjectUnchecked(o)][..], body) == word.Exc)
    env.s.agent_cx.pending = word.Undefined
}

test "L1-79 PerformEval's non-String result, the default HostEnsureCanCompileStrings, CreateDynamicFunction's source text" (sys: &System) {
    Assert(try WithEnv(sys, EvalBody))
}
