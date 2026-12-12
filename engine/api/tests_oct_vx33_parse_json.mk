// `Inside.ParseJsonUtf8(bytes)` parses UTF-8 JSON straight into JS values, as `JSON.parse` of the same
// text with no reviver, with no JS String made for the input. A 200-row result of six columns (an integer, a string
// with an escape, a non-ASCII string, a double, a boolean, `null`) parses to an array whose rows all share one shape
// (the agent's JSON shape cache), and whose values a script checks against the ones the test wrote; a second parse
// of another result with the same columns reuses that shape. Malformed JSON, trailing bytes and bytes that are not
// UTF-8 fail with a SyntaxError pending; an empty array and scalars parse. HV1 after the run.

import oct_heap.word

// JSON punctuation the row builder writes, and a lone 0xFF, which is never UTF-8 (the bad input `["<0xFF>"]`).
const I33Lbracket: u8 = 0x5B
const I33Quote: u8 = 0x22
const I33Comma: u8 = 0x2C
const I33NotUtf8Byte: u8 = 0xFF
const I33Rbracket: u8 = 0x5D
// Rows of the first result, and of the second (from `I33SecondBase`), which must reuse the first's shape.
const I33Rows: int = 200
const I33SecondRows: int = 3
const I33SecondBase: int = 1000
// `ParseJsonUtf8`'s answer for the scalar input ` 42 `.
const I33Scalar: i32 = 42

// Row `k` of the test's result: `{"id":k,"sku":"S\"k","name":"Ünï-k","price":k.25,"ok":<k is even>,"note":null}`.
I33RowsJson(a: &Arena, n: int, base: int): str from a {
    var out := List[u8].New(a)
    out.Push(I33Lbracket) else { return "" }
    for i in 0..n {
        if i > 0 {
            out.Push(I33Comma) else { return "" }
        }
        k := base + i
        ks := a.Fmt("{k}", (k: k)) else { return "" }
        even := if k % 2 == 0 { "true" } else { "false" }
        parts: [11]str = ["{\"id\":", ks, ",\"sku\":\"S\\\"", ks, "\",\"name\":\"Ünï-", ks, "\",\"price\":", ks, ".25,\"ok\":", even, ",\"note\":null}"]
        for part in parts {
            out.Extend(part.AsBytes()) else { return "" }
        }
    }
    out.Push(I33Rbracket) else { return "" }
    return str.From(out.Done()[..]) else { "" }
}

// What a script answers about `globalThis.__rows` (n rows from `base`): 1 when every value is the one written.
const I33Check: str = """
(function (n, base) {
    const r = globalThis.__rows;
    if (!Array.isArray(r) || r.length !== n) return -1;
    for (let i = 0; i < n; i++) {
        const k = base + i, o = r[i];
        if (o.id !== k) return -2;
        if (o.sku !== 'S"' + k) return -3;
        if (o.name !== "Ünï-" + k) return -4;
        if (o.price !== k + 0.25) return -5;
        if (o.ok !== (k % 2 === 0)) return -6;
        if (o.note !== null || !("note" in o)) return -7;
        if (Object.keys(o).join(",") !== "id,sku,name,price,ok,note") return -8;
    }
    return 1;
})
"""

I33Body(w: mut Inside, p: mut &Probe) {
    var sc := w.a.Sub() else {
        p.That(false)
        return
    }
    defer sc.Free()
    src := I33RowsJson(&sc, I33Rows, 0)
    p.That(src.Len() > 0)
    v := w.ParseJsonUtf8(src.AsBytes()) else {
        p.That(false)
        return
    }
    p.That(word.IsObject(v))
    w.SetGlobal("__rows", v) else { p.That(false) }
    check1 := sc.Fmt("{c}({n}, 0)", (c: I33Check, n: I33Rows)) else { "" }
    verdict := w.Eval("i33c.js", check1) else { word.Undefined }
    p.That(word.IsInt32(verdict) && word.UnboxInt32(verdict) == 1)
    // Every row has the first row's shape, and a second result with the same columns reuses it.
    // Each word is read at once: an unrooted word is not held across the next `Eval`, which may collect.
    first := w.Eval("i33s.js", "globalThis.__rows[0]") else { word.Undefined }
    sid0 := w.ObjectShapeId(first) else { 0 }
    last := w.Eval("i33s.js", "globalThis.__rows[globalThis.__rows.length - 1]") else { word.Undefined }
    sid1 := w.ObjectShapeId(last) else { 1 }
    p.That(sid0 != 0 && sid0 == sid1)
    src2 := I33RowsJson(&sc, I33SecondRows, I33SecondBase)
    v2 := w.ParseJsonUtf8(src2.AsBytes()) else {
        p.That(false)
        return
    }
    w.SetGlobal("__rows", v2) else { p.That(false) }
    check2 := sc.Fmt("{c}({n}, {b})", (c: I33Check, n: I33SecondRows, b: I33SecondBase)) else { "" }
    verdict2 := w.Eval("i33c.js", check2) else { word.Undefined }
    p.That(word.IsInt32(verdict2) && word.UnboxInt32(verdict2) == 1)
    again := w.Eval("i33s.js", "globalThis.__rows[globalThis.__rows.length - 1]") else { word.Undefined }
    sid2 := w.ObjectShapeId(again) else { 2 }
    p.That(sid2 == sid0)
    // Scalars and an empty array.
    e := w.ParseJsonUtf8("[]".AsBytes()) else { word.Undefined }
    p.That(word.IsObject(e))
    n := w.ParseJsonUtf8(" 42 ".AsBytes()) else { word.Undefined }
    p.That(word.IsInt32(n) && word.UnboxInt32(n) == I33Scalar)
    s := w.ParseJsonUtf8("\"x\"".AsBytes()) else { word.Undefined }
    p.That(word.IsString(s))
    // Malformed text, trailing bytes and invalid UTF-8: a SyntaxError, pending.
    not_utf8: [5]u8 = [I33Lbracket, I33Quote, I33NotUtf8Byte, I33Quote, I33Rbracket]
    bad_inputs: [3][]u8 = ["[1,]".AsBytes(), "{} x".AsBytes(), not_utf8[0..5]]
    for bad in bad_inputs {
        var failed := false
        r := w.ParseJsonUtf8(bad) else {
            failed = true
            word.Undefined
        }
        _ = r
        p.That(failed)
        exc := w.TakeException()
        w.SetGlobal("__exc", exc) else { p.That(false) }
        is_syntax := w.Eval("i33e.js", "globalThis.__exc instanceof SyntaxError") else { word.Undefined }
        p.That(is_syntax == word.True)
    }
    hv := w.VerifyHeap() else { 1 }
    p.That(hv == 0)
}

test "Inside.ParseJsonUtf8: 200 rows share one shape, exact values, scalars, and a pending SyntaxError for bad input" (sys: &System) {
    Assert(RunInside(sys, I33Body))
}
