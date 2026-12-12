// Why: Dynamic functions and evalScript receive JS Strings, which can contain
// UTF-16 units not representable in a host UTF-8 string.
// What: Build a function expression and compile classic scripts from WTF-8.
// How: Concatenate source bytes with the specified line breaks and use the
// same parser, compiler, verifier and frame entry as a file-backed script.

import oct_front.prism
import oct_heap.word

FunctionExpressionBytes(a: &Arena, prefix: str, params: []u8, body: []u8): OutOfMemory![]u8 from a {
    parts := ["(".AsBytes(), prefix.AsBytes(), " anonymous(".AsBytes(), params, "\n) {\n".AsBytes(), body, "\n})".AsBytes()]
    var n := 0
    for part in parts[..] {
        n += part.Len()
    }
    buf := try a.Slice[u8](n)
    var pos := 0
    for part in parts[..] {
        (mut buf[pos..pos + part.Len()]).CopyFrom(part)
        pos += part.Len()
    }
    return buf[..]
}

EvaluateScriptBytes(env: mut Env, code: &ScriptCode, a: &Arena, name: str, text: []u8): ScriptError!word.Value {
    opts := try ScriptParseOptionsIn(a, &*env)
    unit := try ParseSourceBytesChecked(env, a, name, text, prism.SourceKind.Script, prism.ParseGoal.ScriptGoal, &opts)
    map := try InternUnit(env, a, &unit)
    fn_index := try Compile(mut *env.code, code, a, &unit, &map, name, text, mut *env.jobs)
    return try RunScript(env, fn_index, false)
}

/// Execute the String argument to the host's evalScript in its selected realm.
/// Temporary parser data dies on return. Published code owns its source bytes.
export EvalScriptString(env: mut Env, code: &ScriptCode, v: word.Value): word.Value {
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    text := CopyJsSource(env, v, &sc) else {
        return word.Exc
    }
    return EvaluateScriptBytes(env, code, &sc, "evalScript", text) else err {
        match err {
            OutOfMemory { Fault(env, OutOfMemory) }
            ScriptTerminated { word.Term }
            ScriptRefused(why: _) { InternalIn(env) }
            _ { word.Exc }
        }
    }
}
