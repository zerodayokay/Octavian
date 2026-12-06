// Why: Implements replacement substitution expansion (`GetSubstitution`) and `RegExp.prototype[@@replace]`.
// What: `GetSubstitution` and `RegExpProtoSymbolReplace`.
// How: Implements ECMA-262 22.1.3.19.1 and 22.2.6.11, collecting match results and building WTF-8 replacement output while merging split surrogate pairs across chunk boundaries.

import builtins.math
import builtins.object
import oct_heap.word
import oct_object.value
import runtime
import stdmath = std.math
import wtf8 = std.text.wtf8

/// Appends a rooted JS String's WTF-8 bytes into `out` via `wtf8.Concat`-compatible high+low surrogate merging.
AppendStringWordToWtf8(env: mut runtime.Env, out: mut List[u8], s: word.Value): bool {
    if !word.IsString(s) {
        return true
    }
    flat := env.s.Flattened(word.RefIndex(s)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    cl := env.s.Cells()
    span := cl.SpanIn(flat) else {
        _ = runtime.InternalIn(env)
        return false
    }
    b := cl.SpanBytes(span) else {
        _ = runtime.InternalIn(env)
        return false
    }
    if !AppendWtf8BytesMerged(out, b) {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

/// Appends canonical WTF-8 bytes `chunk` to `out`, merging trailing high + leading low surrogate pairs (WTF-8 §5).
AppendWtf8BytesMerged(out: mut List[u8], chunk: []u8): bool {
    cn := chunk.Len()
    if cn == 0 {
        return true
    }
    bn := out.Len()
    if bn >= 3 && cn >= 3 {
        cur := out.Items()
        hi_tail := cur[bn - 3] == 0xED && cur[bn - 2] >= 0xA0 && cur[bn - 2] <= 0xAF
        lo_head := chunk[0] == 0xED && chunk[1] >= 0xB0 && chunk[1] <= 0xBF
        if hi_tail && lo_head {
            hi_bits := (u32(cur[bn - 2] & 0x0F) << 6) | u32(cur[bn - 1] & 0x3F)
            lo_bits := (u32(chunk[1] & 0x0F) << 6) | u32(chunk[2] & 0x3F)
            cp := u32(0x10000) + (hi_bits << 10) + lo_bits
            out.Truncate(bn - 3)
            out.Push(Trunc[u8](0xF0 | (cp >> 18))) else {
                return false
            }
            out.Push(Trunc[u8](0x80 | ((cp >> 12) & 0x3F))) else {
                return false
            }
            out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F))) else {
                return false
            }
            out.Push(Trunc[u8](0x80 | (cp & 0x3F))) else {
                return false
            }
            if cn > 3 {
                out.Extend(chunk[3..cn]) else {
                    return false
                }
            }
            return true
        }
    }
    out.Extend(chunk) else {
        return false
    }
    return true
}

/// Appends UTF-16 substring `[from, to)` of rooted String `s` into `out` (with surrogate merging).
AppendSubWordToWtf8(env: mut runtime.Env, out: mut List[u8], s: word.Value, from: u64, to: u64): bool {
    if from >= to {
        return true
    }
    sub := env.s.Substring(word.RefIndex(s), from, to) else {
        _ = runtime.InternalIn(env)
        return false
    }
    return AppendStringWordToWtf8(env, out, word.EncodeStringUnchecked(sub))
}

const GSMatched: u64 = 0
const GSStr: u64 = 1
const GSCaps: u64 = 2
const GSNamed: u64 = 3
const GSTmpl: u64 = 4
const GSTmp: u64 = 5
const GSCells: u64 = 6

// ECMA-262 22.1.3.19.1 GetSubstitution (sec-getsubstitution)
/// Evaluates a replacement template string (`$$`, `$&`, `` $` ``, `$'`, `$n`, `$nn`, `$<name>`).
/// `captures` is a rooted JS Array of capture Strings/undefined (or `word.Undefined` when `num_captures == 0`).
export GetSubstitution(
    env: mut runtime.Env,
    matched: word.Value,
    s: word.Value,
    position: u64,
    captures: word.Value,
    num_captures: u32,
    named_captures: word.Value,
    template: word.Value,
): word.Value {
    gt := runtime.ReserveTopWith(env, [matched, s, captures, named_captures, template, word.Undefined][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, gt)
    return GetSubstitutionIn(env, &gt, position, num_captures)
}

GetSubstitutionIn(env: mut runtime.Env, gt: &runtime.Temps, position: u64, num_captures: u32): word.Value {
    // Flatten template into a scratch UTF-8/WTF-8 copy so `$<name>` JS callbacks cannot invalidate our byte slice!
    flat := env.s.Flattened(word.RefIndex(gt.Load(&*env.vs, GSTmpl))) else {
        return runtime.InternalIn(env)
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    cl := env.s.Cells()
    span := cl.SpanIn(flat) else {
        return runtime.InternalIn(env)
    }
    raw_b := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    // Fast path: no `$` byte in template -> return template unchanged!
    var has_dollar := false
    for c in raw_b {
        if c == b'$' {
            has_dollar = true
            break
        }
    }
    if !has_dollar {
        return gt.Load(&*env.vs, GSTmpl)
    }
    // Copy template bytes into `&sc` so subsequent allocations / JS getters on `namedCaptures` cannot move it.
    tmpl_buf := sc.Slice[u8](raw_b.Len()) else {
        return runtime.InternalIn(env)
    }
    tmpl_buf.CopyFrom(raw_b)
    tmpl := tmpl_buf[..]
    var out := List[u8].New(&sc)
    var str_len: u64 = 0
    str_len = u64(env.s.Cells().Units(word.RefIndex(gt.Load(&*env.vs, GSStr))))
    var matched_len: u64 = 0
    matched_len = u64(env.s.Cells().Units(word.RefIndex(gt.Load(&*env.vs, GSMatched))))
    tail_pos := position + matched_len

    var i := 0
    var seg_start := 0
    for i < tmpl.Len() {
        if tmpl[i] != b'$' || i + 1 >= tmpl.Len() {
            i += 1
            continue
        }
        nxt := tmpl[i + 1]
        if nxt == b'$' {
            if !AppendWtf8BytesMerged(mut out, tmpl[seg_start..i]) { return runtime.InternalIn(env) }
            out.Push(b'$') else { return runtime.InternalIn(env) }
            i += 2
            seg_start = i
            continue
        }
        if nxt == b'&' {
            if !AppendWtf8BytesMerged(mut out, tmpl[seg_start..i]) { return runtime.InternalIn(env) }
            if !AppendStringWordToWtf8(env, mut out, gt.Load(&*env.vs, GSMatched)) { return word.Exc }
            i += 2
            seg_start = i
            continue
        }
        if nxt == b'`' {
            if !AppendWtf8BytesMerged(mut out, tmpl[seg_start..i]) { return runtime.InternalIn(env) }
            if !AppendSubWordToWtf8(env, mut out, gt.Load(&*env.vs, GSStr), 0, position) { return word.Exc }
            i += 2
            seg_start = i
            continue
        }
        if nxt == b'\'' {
            if !AppendWtf8BytesMerged(mut out, tmpl[seg_start..i]) { return runtime.InternalIn(env) }
            if tail_pos < str_len {
                if !AppendSubWordToWtf8(env, mut out, gt.Load(&*env.vs, GSStr), tail_pos, str_len) { return word.Exc }
            }
            i += 2
            seg_start = i
            continue
        }
        if nxt >= b'0' && nxt <= b'9' && num_captures > 0 {
            d1 := u32(nxt - b'0')
            var cap_idx: u32 = 0
            var step := 0
            if i + 2 < tmpl.Len() && tmpl[i + 2] >= b'0' && tmpl[i + 2] <= b'9' {
                nn := d1 * 10 + u32(tmpl[i + 2] - b'0')
                if nn >= 1 && nn <= num_captures {
                    cap_idx = nn
                    step = 3
                }
            }
            if step == 0 && d1 >= 1 && d1 <= num_captures {
                cap_idx = d1
                step = 2
            }
            if step > 0 {
                if !AppendWtf8BytesMerged(mut out, tmpl[seg_start..i]) { return runtime.InternalIn(env) }
                cap_val := runtime.ItemIn(env, gt, GSCaps, cap_idx - 1)
                if !word.IsUndefined(cap_val) {
                    if !AppendStringWordToWtf8(env, mut out, cap_val) { return word.Exc }
                }
                i += step
                seg_start = i
                continue
            }
        }
        if nxt == b'<' && !word.IsUndefined(gt.Load(&*env.vs, GSNamed)) {
            // Find closing `>` starting at i + 2.
            var gt_pos := -1
            for j in i + 2..tmpl.Len() {
                if tmpl[j] == b'>' {
                    gt_pos = j
                    break
                }
            }
            if gt_pos >= 0 {
                if !AppendWtf8BytesMerged(mut out, tmpl[seg_start..i]) { return runtime.InternalIn(env) }
                group_name := tmpl[i + 2..gt_pos]
                name_atom := env.s.InternBytes(env.atoms, group_name) else {
                    return runtime.InternalIn(env)
                }
                cap_v := runtime.GenericGetNamed(env, gt.Load(&*env.vs, GSNamed), name_atom)
                if word.IsSentinel(cap_v) {
                    return cap_v
                }
                if !word.IsUndefined(cap_v) {
                    cap_s := runtime.ToString(env, cap_v)
                    if word.IsSentinel(cap_s) {
                        return cap_s
                    }
                    gt.Store(mut *env.vs, GSTmp, cap_s)
                    if !AppendStringWordToWtf8(env, mut out, gt.Load(&*env.vs, GSTmp)) { return word.Exc }
                }
                i = gt_pos + 1
                seg_start = i
                continue
            }
        }
        i += 1
    }
    if seg_start < tmpl.Len() {
        if !AppendWtf8BytesMerged(mut out, tmpl[seg_start..tmpl.Len()]) { return runtime.InternalIn(env) }
    }
    _ = wtf8.Wtf8.From(out.Items()) else {
        return runtime.InternalIn(env)
    }
    return object.NewString(env, out.Items())
}

const RepRx: u64 = 0
const RepS: u64 = 1
const RepVal: u64 = 2
const RepFlags: u64 = 3
const RepResults: u64 = 4
const RepCur: u64 = 5
const RepMatched: u64 = 6
const RepCaps: u64 = 7
const RepNamed: u64 = 8
const RepPiece: u64 = 9
const RepCells: u64 = 10

// ECMA-262 22.2.6.11 RegExp.prototype [ %Symbol.replace% ] (sec-regexp.prototype-%symbol.replace%)
/// `RegExp.prototype[Symbol.replace](string, replaceValue)`: replaces RegExp matches in `string`.
export RegExpProtoSymbolReplace(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let rx be the this value. 2. If rx is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp.prototype[Symbol.replace] called on non-object")
    }
    t := runtime.Reserve(env, fp, 2, RepCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, RepRx, runtime.ThisArg(&*env, fp))
    // 3. Let S be ? ToString(string).
    s := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, RepS, s)
    // 5. Let functionalReplace be IsCallable(replaceValue).
    t.Store(mut *env.vs, RepVal, runtime.Arg(&*env, fp, 1))
    var functional: bool = false
    functional = runtime.IsCallable(env, t.Load(&*env.vs, RepVal))
    if !functional {
        rv := runtime.ToString(env, t.Load(&*env.vs, RepVal))
        if word.IsSentinel(rv) {
            return rv
        }
        t.Store(mut *env.vs, RepVal, rv)
    }
    // 6. Let flags be ? ToString(? Get(rx, "flags")).
    flags_atom := env.s.InternBytes(env.atoms, "flags".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    flags_v := runtime.GenericGetNamed(env, t.Load(&*env.vs, RepRx), flags_atom)
    if word.IsSentinel(flags_v) {
        return flags_v
    }
    flags_s := runtime.ToString(env, flags_v)
    if word.IsSentinel(flags_s) {
        return flags_s
    }
    t.Store(mut *env.vs, RepFlags, flags_s)
    var global: bool = false
    global = StringWordContainsByte(env, t.Load(&*env.vs, RepFlags), b'g')
    var full_unicode: bool = false
    if global {
        full_unicode = StringWordContainsByte(env, t.Load(&*env.vs, RepFlags), b'u') || StringWordContainsByte(env, t.Load(&*env.vs, RepFlags), b'v')
        li_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        set0 := runtime.GenericSetNamed(env, t.Load(&*env.vs, RepRx), li_atom, word.BoxInt32(0), true)
        if word.IsSentinel(set0) {
            return set0
        }
    }
    // 8-9. Collect all match result objects in rooted Array `RepResults`.
    if !runtime.NewListIn(env, &t, RepResults) {
        return word.Exc
    }
    var result_count: u32 = 0
    for {
        if (result_count & 4095) == 4095 && runtime.TermPending(&*env) {
            return word.Term
        }
        res := RegExpExec(env, &t, RepRx, RepS)
        if word.IsSentinel(res) {
            return res
        }
        if res == word.Null {
            break
        }
        t.Store(mut *env.vs, RepCur, res)
        if !runtime.SetItemIn(env, &t, RepResults, result_count, t.Load(&*env.vs, RepCur)) {
            return word.Exc
        }
        result_count += 1
        if !global {
            break
        }
        // 9.c.iii.1. Let matchStr be ? ToString(? Get(result, "0")).
        m0 := GetIndexOn(env, &t, RepCur, 0)
        if word.IsSentinel(m0) {
            return m0
        }
        ms := runtime.ToString(env, m0)
        if word.IsSentinel(ms) {
            return ms
        }
        if env.s.Cells().Units(word.RefIndex(ms)) == 0 {
            li_a := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
                return runtime.InternalIn(env)
            }
            cur_li := runtime.GenericGetNamed(env, t.Load(&*env.vs, RepRx), li_a)
            if word.IsSentinel(cur_li) {
                return cur_li
            }
            li_len := runtime.ToLength(env, cur_li)
            if word.IsSentinel(li_len) {
                return li_len
            }
            var next_idx: u64 = 0
            next_idx = AdvanceStringIndex(env, t.Load(&*env.vs, RepS), Cast[u64](value.NumberValue(li_len)), full_unicode) else {
                return word.Exc
            }
            li_a2 := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
                return runtime.InternalIn(env)
            }
            set_n := runtime.GenericSetNamed(env, t.Load(&*env.vs, RepRx), li_a2, value.FromNumber(Cast[f64](next_idx)), true)
            if word.IsSentinel(set_n) {
                return set_n
            }
        }
    }
    if result_count == 0 {
        return t.Load(&*env.vs, RepS)
    }
    // 10-12. Build accumulated result string across all collected match results.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var acc := List[u8].New(&sc)
    var length_s: u64 = 0
    length_s = u64(env.s.Cells().Units(word.RefIndex(t.Load(&*env.vs, RepS))))
    var next_src_pos: u64 = 0
    for idx in 0..result_count {
        if (idx & 4095) == 4095 && runtime.TermPending(&*env) {
            return word.Term
        }
        t.Store(mut *env.vs, RepCur, runtime.ItemIn(env, &t, RepResults, idx))
        // 14.a. Let resultLength be ? LengthOfArrayLike(result).
        var sent := word.Undefined
        raw_rlen := LengthOfArrayLikeIn(env, &t, RepCur, mut sent) else {
            return sent
        }
        n_captures: u32 = if raw_rlen > 1 {
            if raw_rlen - 1 > 0xFFFF_FFFF { 0xFFFF_FFFF } else { Trunc[u32](raw_rlen - 1) }
        } else {
            0
        }
        // 14.c. Let matched be ? ToString(? Get(result, "0")).
        m0 := GetIndexOn(env, &t, RepCur, 0)
        if word.IsSentinel(m0) {
            return m0
        }
        matched := runtime.ToString(env, m0)
        if word.IsSentinel(matched) {
            return matched
        }
        t.Store(mut *env.vs, RepMatched, matched)
        // 14.e. Let position be ? ToIntegerOrInfinity(? Get(result, "index")), clamped to [0, lengthS].
        idx_atom := env.s.InternBytes(env.atoms, "index".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        pos_v := runtime.GenericGetNamed(env, t.Load(&*env.vs, RepCur), idx_atom)
        if word.IsSentinel(pos_v) {
            return pos_v
        }
        pos_num := runtime.ToNumber(env, pos_v)
        if word.IsSentinel(pos_num) {
            return pos_num
        }
        pos_d := math.IntegerOrInfinity(value.NumberValue(pos_num))
        position: u64 = if !stdmath.IsFinite(pos_d) {
            if pos_d > 0.0 { length_s } else { 0 }
        } else if pos_d <= 0.0 {
            0
        } else if pos_d >= Cast[f64](length_s) {
            length_s
        } else {
            Cast[u64](pos_d)
        }
        // 14.g. Collect captures[1..n_captures] into rooted Array `RepCaps`.
        if !runtime.NewListIn(env, &t, RepCaps) {
            return word.Exc
        }
        for c_i in 0..n_captures {
            cap_raw := GetIndexOn(env, &t, RepCur, u64(c_i) + 1)
            if word.IsSentinel(cap_raw) {
                return cap_raw
            }
            var cap_val := cap_raw
            if !word.IsUndefined(cap_val) {
                cap_s := runtime.ToString(env, cap_val)
                if word.IsSentinel(cap_s) {
                    return cap_s
                }
                cap_val = cap_s
            }
            if !runtime.SetItemIn(env, &t, RepCaps, c_i, cap_val) {
                return word.Exc
            }
        }
        // 14.h. Let namedCaptures be ? Get(result, "groups").
        grp_atom := env.s.InternBytes(env.atoms, "groups".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        named_v := runtime.GenericGetNamed(env, t.Load(&*env.vs, RepCur), grp_atom)
        if word.IsSentinel(named_v) {
            return named_v
        }
        t.Store(mut *env.vs, RepNamed, named_v)
        var replacement := word.Undefined
        if functional {
            // 14.i. Call(replaceValue, undefined, [matched, ...captures, position, S, (namedCaptures?)]).
            var has_named: bool = false
            has_named = !word.IsUndefined(t.Load(&*env.vs, RepNamed))
            extra: int = if has_named { 4 } else { 3 }
            total_args := Cast[int](n_captures) + extra
            var call_sc := env.scratch.Sub() else {
                return runtime.InternalIn(env)
            }
            defer call_sc.Free()
            arg_slice := call_sc.Slice[word.Value](total_args) else {
                return runtime.InternalIn(env)
            }
            arg_slice[0] = t.Load(&*env.vs, RepMatched)
            for c_i in 0..n_captures {
                arg_slice[1 + Cast[int](c_i)] = runtime.ItemIn(env, &t, RepCaps, c_i)
            }
            arg_slice[1 + Cast[int](n_captures)] = value.FromNumber(Cast[f64](position))
            arg_slice[2 + Cast[int](n_captures)] = t.Load(&*env.vs, RepS)
            if has_named {
                arg_slice[3 + Cast[int](n_captures)] = t.Load(&*env.vs, RepNamed)
            }
            call_res := runtime.Call(env, t.Load(&*env.vs, RepVal), word.Undefined, arg_slice[..])
            if word.IsSentinel(call_res) {
                return call_res
            }
            rep_s := runtime.ToString(env, call_res)
            if word.IsSentinel(rep_s) {
                return rep_s
            }
            replacement = rep_s
        } else {
            // 14.j. If namedCaptures is not undefined, Set namedCaptures to ? ToObject(namedCaptures).
            if !word.IsUndefined(t.Load(&*env.vs, RepNamed)) {
                no := runtime.ToObject(env, t.Load(&*env.vs, RepNamed))
                if word.IsSentinel(no) {
                    return no
                }
                t.Store(mut *env.vs, RepNamed, no)
            }
            rep_s := GetSubstitution(
                env,
                t.Load(&*env.vs, RepMatched),
                t.Load(&*env.vs, RepS),
                position,
                t.Load(&*env.vs, RepCaps),
                n_captures,
                t.Load(&*env.vs, RepNamed),
                t.Load(&*env.vs, RepVal),
            )
            if word.IsSentinel(rep_s) {
                return rep_s
            }
            replacement = rep_s
        }
        t.Store(mut *env.vs, RepPiece, replacement)
        // 14.k. If position >= nextSourcePosition, append prefix and replacement.
        if position >= next_src_pos {
            if !AppendSubWordToWtf8(env, mut acc, t.Load(&*env.vs, RepS), next_src_pos, position) {
                return word.Exc
            }
            if !AppendStringWordToWtf8(env, mut acc, t.Load(&*env.vs, RepPiece)) {
                return word.Exc
            }
            match_len := u64(env.s.Cells().Units(word.RefIndex(t.Load(&*env.vs, RepMatched))))
            next_src_pos = position + match_len
        }
    }
    // 15-16. Append remaining suffix S[nextSourcePosition..lengthS].
    if next_src_pos < length_s {
        if !AppendSubWordToWtf8(env, mut acc, t.Load(&*env.vs, RepS), next_src_pos, length_s) {
            return word.Exc
        }
    }
    return object.NewString(env, acc.Items())
}
