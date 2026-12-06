// Why: Annex B String.prototype HTML wrapper methods format tag and optional attribute markup around strings.
//
// What: StringProtoAnchor, StringProtoBig, StringProtoBlink, StringProtoBold, StringProtoFixed, StringProtoFontcolor, StringProtoFontsize, StringProtoItalics, StringProtoLink, StringProtoSmall, StringProtoStrike, StringProtoSub, and StringProtoSup.
//
// How: Routes all 13 methods through a single CreateHTML helper that coerces `this` before the optional attribute value and escapes U+0022 as "&quot;".

import oct_heap.word
import runtime

const HtmlStrSlot: u64 = 0
const HtmlValSlot: u64 = 1
const HtmlCells: u64 = 2

// ECMA-262 B.2.2.2.1 CreateHTML (sec-createhtml)
CreateHTML(env: mut runtime.Env, fp: u64, tag: str, attr: str): word.Value {
    has_attr := attr.Len() > 0
    arity: u32 = if has_attr { 1 } else { 0 }
    t := runtime.Reserve(env, fp, arity, HtmlCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    // 1-2. RequireObjectCoercible(this) + ToString.
    s := ThisStr(env, fp)
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, HtmlStrSlot, s)
    // 4.a. Coerce value argument ONLY when attribute is non-empty (and strictly after step 2).
    if has_attr {
        v := ArgStr(env, fp, 0)
        if word.IsSentinel(v) {
            return v
        }
        t.Store(mut *env.vs, HtmlValSlot, v)
    }
    // Flatten both rooted strings before reading their WTF-8 bytes (flattening may collect).
    if !Flatten(env, t.Load(&*env.vs, HtmlStrSlot)) {
        return runtime.InternalIn(env)
    }
    if has_attr && !Flatten(env, t.Load(&*env.vs, HtmlValSlot)) {
        return runtime.InternalIn(env)
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var out := List[u8].New(&sc)
    tag_b := tag.AsBytes()
    out.Push(b'<') else { return runtime.InternalIn(env) }
    out.Extend(tag_b) else { return runtime.InternalIn(env) }
    if has_attr {
        v_span := SpanNow(&*env, t.Load(&*env.vs, HtmlValSlot)) else {
            return runtime.InternalIn(env)
        }
        v_b := env.s.Cells().SpanBytes(v_span) else {
            return runtime.InternalIn(env)
        }
        out.Push(b' ') else { return runtime.InternalIn(env) }
        out.Extend(attr.AsBytes()) else { return runtime.InternalIn(env) }
        out.Extend("=\"".AsBytes()) else { return runtime.InternalIn(env) }
        // 4.b. Escape every U+0022 (") as "&quot;" while preserving all WTF-8 bytes verbatim.
        for c in v_b {
            if c == b'"' {
                out.Extend("&quot;".AsBytes()) else { return runtime.InternalIn(env) }
            } else {
                out.Push(c) else { return runtime.InternalIn(env) }
            }
        }
        out.Push(b'"') else { return runtime.InternalIn(env) }
    }
    s_span := SpanNow(&*env, t.Load(&*env.vs, HtmlStrSlot)) else {
        return runtime.InternalIn(env)
    }
    s_b := env.s.Cells().SpanBytes(s_span) else {
        return runtime.InternalIn(env)
    }
    out.Push(b'>') else { return runtime.InternalIn(env) }
    out.Extend(s_b) else { return runtime.InternalIn(env) }
    out.Extend("</".AsBytes()) else { return runtime.InternalIn(env) }
    out.Extend(tag_b) else { return runtime.InternalIn(env) }
    out.Push(b'>') else { return runtime.InternalIn(env) }
    return NewString(env, out.Items())
}

// ECMA-262 B.2.2.2 String.prototype.anchor (sec-string.prototype.anchor)
/// Annex B `String.prototype.anchor(name)`.
export StringProtoAnchor(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "a", "name")
}

// ECMA-262 B.2.2.3 String.prototype.big (sec-string.prototype.big)
/// Annex B `String.prototype.big()`.
export StringProtoBig(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "big", "")
}

// ECMA-262 B.2.2.4 String.prototype.blink (sec-string.prototype.blink)
/// Annex B `String.prototype.blink()`.
export StringProtoBlink(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "blink", "")
}

// ECMA-262 B.2.2.5 String.prototype.bold (sec-string.prototype.bold)
/// Annex B `String.prototype.bold()`.
export StringProtoBold(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "b", "")
}

// ECMA-262 B.2.2.6 String.prototype.fixed (sec-string.prototype.fixed)
/// Annex B `String.prototype.fixed()`.
export StringProtoFixed(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "tt", "")
}

// ECMA-262 B.2.2.7 String.prototype.fontcolor (sec-string.prototype.fontcolor)
/// Annex B `String.prototype.fontcolor(color)`.
export StringProtoFontcolor(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "font", "color")
}

// ECMA-262 B.2.2.8 String.prototype.fontsize (sec-string.prototype.fontsize)
/// Annex B `String.prototype.fontsize(size)`.
export StringProtoFontsize(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "font", "size")
}

// ECMA-262 B.2.2.9 String.prototype.italics (sec-string.prototype.italics)
/// Annex B `String.prototype.italics()`.
export StringProtoItalics(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "i", "")
}

// ECMA-262 B.2.2.10 String.prototype.link (sec-string.prototype.link)
/// Annex B `String.prototype.link(url)`.
export StringProtoLink(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "a", "href")
}

// ECMA-262 B.2.2.11 String.prototype.small (sec-string.prototype.small)
/// Annex B `String.prototype.small()`.
export StringProtoSmall(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "small", "")
}

// ECMA-262 B.2.2.12 String.prototype.strike (sec-string.prototype.strike)
/// Annex B `String.prototype.strike()`.
export StringProtoStrike(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "strike", "")
}

// ECMA-262 B.2.2.13 String.prototype.sub (sec-string.prototype.sub)
/// Annex B `String.prototype.sub()`.
export StringProtoSub(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "sub", "")
}

// ECMA-262 B.2.2.14 String.prototype.sup (sec-string.prototype.sup)
/// Annex B `String.prototype.sup()`.
export StringProtoSup(env: mut runtime.Env, fp: u64): word.Value {
    return CreateHTML(env, fp, "sup", "")
}
