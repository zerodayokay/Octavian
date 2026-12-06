// Why: Executes RegExp matching (`exec`, `test`, `RegExpExec`, `RegExpBuiltinExec`, `AdvanceStringIndex`) and builds match-result arrays.
// What: `RegExpProtoExec`, `RegExpProtoTest`, `RegExpExec`, `AdvanceStringIndex`, `RegExpBuiltinExec`, and `RegExpBuiltinExecWithLimit`.
// How: Implements ECMA-262 22.2.5.2, 22.2.5.15, 22.2.7.2, and 22.2.7.8; dispatches eligible flattened UTF-8/WTF-8 subjects via the regex JIT fast path or falls back to `oct_exec.regex` with a rooted `RegExpHost`.

import oct_front.prism.regexp
import oct_heap.cx
import oct_heap.cage
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.shape
import oct_object.string
import oct_object.value
import regex
import runtime
import std.simd

// RegExp.prototype.exec, RegExp.prototype.test, RegExpExec, RegExpBuiltinExec, and AdvanceStringIndex
// (ECMA-262 22.2.5.2, 22.2.5.15, 22.2.7.2). Match-result Array construction lives in `exec_result.mk`.

/// Static `regex.Host` backed by a rooted subject String in `t` at `s_slot` and the agent's poke token.
/// Re-reads the subject's bytes from the rooted temporary on every `Subject()` call so moving collections between
/// polls stay safe.
view struct RegExpHost {
    c: &cage.Cage
    bt: &trusted.BlockTable
    vs: &stack.VmStack
    cx: &cx.Cx
    pk: trusted.AgentPoke
    t: runtime.Temps
    s_slot: u64
}

impl regex.Host for RegExpHost {
    Subject(&self): []u8 {
        s := self.t.Load(self.vs, self.s_slot)
        cl := string.Cells(c: self.c, bt: self.bt)
        resolved := cl.Resolve(word.RefIndex(s))
        span := cl.SpanIn(resolved) else {
            return "".AsBytes()
        }
        return cl.SpanBytes(span) else {
            return "".AsBytes()
        }
    }

    Poll(mut self): regex.Interrupted!void {
        // CT11.1 / BI3: poll TERM bit (bit 0 = 1) on the paired poke record.
        if self.pk.Has(1) && self.pk.Pairs(self.cx) {
            fail regex.Interrupted
        }
    }
}

/// Boxes a non-negative `lastIndex` integer into a JS Number word (`Int32` when in range).
BoxLastIndex(val: u64): word.Value {
    return if val <= 0x7FFF_FFFF { word.BoxInt32(Trunc[i32](val)) } else { value.FromNumber(Cast[f64](val)) }
}

/// Writes `val` to inline slot 0 (`lastIndex`) of the `ThisArg` RegExp in frame `fp`.
StoreFastLastIndexFrame(s: mut string.StrHeap, vs: &stack.VmStack, ss: &shape.ShapeSpace, fp: u64, val: u64): bool {
    var h := runtime.HeapOf(s)
    re_idx := word.RefIndex(vs.ReadFrameCell(fp, stack.CellThis))
    rec := ss.GetShape(h.ShapeId(re_idx))
    size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    return h.StoreValue(re_idx, size, cell.InlineSlotOffset(RegExpInternalWords, 0), BoxLastIndex(val))
}

/// Writes `val` to inline slot 0 (`lastIndex`) of rooted RegExp `et[slot]`.
StoreFastLastIndexTemp(s: mut string.StrHeap, vs: &stack.VmStack, ss: &shape.ShapeSpace, et: &runtime.Temps, slot: u64, val: u64): bool {
    var h := runtime.HeapOf(s)
    re_idx := word.RefIndex(et.Load(vs, slot))
    rec := ss.GetShape(h.ShapeId(re_idx))
    size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    return h.StoreValue(re_idx, size, cell.InlineSlotOffset(RegExpInternalWords, 0), BoxLastIndex(val))
}

/// Inline stack capture buffer capacity (covers up to 15 capture groups with zero arena allocation).
const StackCapsLen: int = 32

/// Zero-`Reserve` fast path for `RegExp.prototype.exec` when `this` is a standard initialized RegExp with cached
/// metadata, unmodified inline-slot-0 `lastIndex` holding an `Int32`, flat source/subject strings, `<= 15` groups,
/// no named groups, and no `hasIndices`. Returns `none` to fall back to `BuiltinExecIn`.
TryFastExecProto(env: mut runtime.Env, fp: u64): ?word.Value {
    info := ThisRegExpConst(&*env, runtime.ThisArg(&*env, fp)) else {
        return none
    }
    if !IsFastLastIndexShape(&info.rec) {
        return none
    }
    flags_word := env.s.bt.CellLoadValue(env.s.c, info.idx, info.size, OffFlags)
    if (flags_word & FlagInitialized) == 0 {
        return some(word.Null)
    }
    reserved := env.s.bt.CellLoadValue(env.s.c, info.idx, info.size, OffReserved)
    if (reserved & MetaValid) == 0 || (reserved & MetaHasNamedGroups) != 0 {
        return none
    }
    mask := flags_word & FlagMaskBits
    if (mask & FlagHasIndices) != 0 {
        return none
    }
    capture_count := Trunc[u32]((reserved >> 16) & u64(MetaMaxCaptureCount))
    nslots := Cast[int](2 * (capture_count + 1))
    if nslots > StackCapsLen {
        return none
    }
    lv := env.s.bt.CellLoadValue(env.s.c, info.idx, info.size, cell.InlineSlotOffset(RegExpInternalWords, 0))
    if !word.IsInt32(lv) {
        return none
    }
    global := (mask & FlagGlobal) != 0
    sticky := (mask & FlagSticky) != 0
    iv := word.UnboxInt32(lv)
    last_index := if !global && !sticky {
        u64(0)
    } else if iv <= 0 {
        u64(0)
    } else {
        Cast[u64](iv)
    }

    subj_w := runtime.Arg(&*env, fp, 0)
    cl := env.s.Cells()
    subj_res := cl.Resolve(word.RefIndex(subj_w))
    if subj_res.form == string.FormRope {
        return none
    }
    subj_units := u64(cl.Units(subj_res.idx))
    if last_index > subj_units {
        if global || sticky {
            if !StoreFastLastIndexFrame(mut *env.s, &*env.vs, env.ss, fp, 0) {
                return some(runtime.InternalIn(env))
            }
        }
        return some(word.Null)
    }
    subj_ascii := (cl.Flags(subj_res.idx) & string.FlagAscii) != 0
    subj_span := cl.SpanIn(subj_res) else {
        return none
    }
    subj_bytes := cl.SpanBytes(subj_span) else {
        return none
    }
    from := if subj_ascii {
        string.Pos(byte: last_index, odd: false)
    } else {
        string.Advance(subj_bytes, string.Pos(byte: 0, odd: false), last_index)
    }

    tier_hooks := env.tier else {
        // Lockdown / no-JIT fast non-match prefilter using cached mandatory-spine required ASCII byte.
        if (reserved & MetaHasRequired) != 0 && subj_bytes.Len() - Cast[int](from.byte) <= regex.ScanWindow {
            req_b := Trunc[u8]((reserved >> 8) & 0xFF)
            if simd.IndexByte(subj_bytes[Cast[int](from.byte)..], req_b).IsNone() {
                if global || sticky {
                    if !StoreFastLastIndexFrame(mut *env.s, &*env.vs, env.ss, fp, 0) {
                        return some(runtime.InternalIn(env))
                    }
                }
                return some(word.Null)
            }
        }
        return none
    }

    src_w := env.s.bt.CellLoadValue(env.s.c, info.idx, info.size, OffOriginalSource)
    if !word.IsString(src_w) {
        return none
    }
    src_res := cl.Resolve(word.RefIndex(src_w))
    if src_res.form == string.FormRope {
        return none
    }
    src_span := cl.SpanIn(src_res) else {
        return none
    }
    src_bytes := cl.SpanBytes(src_span) else {
        return none
    }

    var jit_caps: [StackCapsLen]u32 = [0; StackCapsLen]
    exec_flags := Trunc[u32](mask) | (if subj_ascii { ExecFlagSubjectAscii } else { u32(0) })
    status := tier_hooks.ExecRegex(
        mut *env.code,
        src_bytes,
        exec_flags,
        subj_bytes,
        from.byte,
        from.odd,
        last_index,
        sticky,
        0,
        mut jit_caps[0..nslots],
    )
    if status == 1 {
        if global || sticky {
            if !StoreFastLastIndexFrame(mut *env.s, &*env.vs, env.ss, fp, 0) {
                return some(runtime.InternalIn(env))
            }
        }
        return some(word.Null)
    }
    if status == 3 {
        return some(word.Term)
    }
    if status != 0 {
        return none
    }

    raw_start := u64(jit_caps[0])
    e := u64(jit_caps[1])
    full_unicode := (mask & (FlagUnicode | FlagUnicodeSets)) != 0
    snap_override := full_unicode && from.odd && raw_start < last_index
    match_start := if snap_override { last_index } else { raw_start }
    if global || sticky {
        if !StoreFastLastIndexFrame(mut *env.s, &*env.vs, env.ss, fp, e) {
            return some(runtime.InternalIn(env))
        }
    }

    t := runtime.Reserve(env, fp, 1, 2) else {
        return some(word.Exc)
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    cached_sid := if info_sid := ThisRegExpConst(&*env, runtime.ThisArg(&*env, fp)) {
        Trunc[u32](env.s.bt.CellLoadValue(env.s.c, info_sid.idx, info_sid.size, OffFlags) >> 32)
    } else {
        u32(0)
    }
    return some(BuildFastMatchArray(env, &t, 0, 1, capture_count, cached_sid, jit_caps[0..nslots], match_start, last_index, snap_override))
}

// ECMA-262 22.2.6.2 RegExp.prototype.exec (sec-regexp.prototype.exec)
/// `RegExp.prototype.exec(string)`: executes a search on `ToString(string)` and returns the result Array or `null`.
export RegExpProtoExec(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let R be the this value. 2. Perform ? RequireInternalSlot(R, [[RegExpMatcher]]).
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return NotARegExp(env)
    }
    if word.IsString(runtime.Arg(&*env, fp, 0)) {
        if fast := TryFastExecProto(env, fp) {
            return fast
        }
    }
    if !HasRegExpSlot(env, runtime.ThisArg(&*env, fp)) {
        return NotARegExp(env)
    }
    t := runtime.Reserve(env, fp, 1, ExecCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, ExecR, runtime.ThisArg(&*env, fp))
    // 3. Let S be ? ToString(string).
    a0 := runtime.Arg(&*env, fp, 0)
    if word.IsString(a0) {
        t.Store(mut *env.vs, ExecS, a0)
    } else {
        s := runtime.ToString(env, a0)
        if word.IsSentinel(s) {
            return s
        }
        t.Store(mut *env.vs, ExecS, s)
    }
    // 4. Return ? RegExpBuiltinExec(R, S).
    return BuiltinExecIn(env, &t, 0)
}

// ECMA-262 22.2.6.16 RegExp.prototype.test (sec-regexp.prototype.test)
/// `RegExp.prototype.test(S)`: calls `RegExpExec(this, ToString(S))` and returns `match !== null`.
export RegExpProtoTest(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let R be the this value. 2. If R is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp.prototype.test called on non-object")
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 3. Let string be ? ToString(S).
    a0 := runtime.Arg(&*env, fp, 0)
    if word.IsString(a0) {
        t.Store(mut *env.vs, 1, a0)
    } else {
        s := runtime.ToString(env, a0)
        if word.IsSentinel(s) {
            return s
        }
        t.Store(mut *env.vs, 1, s)
    }
    // 4. Let match be ? RegExpExec(R, string).
    m := RegExpExec(env, &t, 0, 1)
    if word.IsSentinel(m) {
        return m
    }
    // 5. If match is not null, return true; else return false.
    return word.BoxBool(m != word.Null)
}

// ECMA-262 22.2.7.1 RegExpExec (sec-regexpexec)
/// Abstract operation `RegExpExec(R, S)` with `R` at `r_slot` and `S` at `s_slot` of `t`: calls `R.exec` if callable,
/// else falls back to `RegExpBuiltinExec(R, S)`.
export RegExpExec(env: mut runtime.Env, t: &runtime.Temps, r_slot: u64, s_slot: u64): word.Value {
    // 1. Let exec be ? Get(R, "exec").
    exec_atom := env.s.InternBytes(env.atoms, "exec".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    exec_fn := runtime.GenericGetNamed(env, t.Load(&*env.vs, r_slot), exec_atom)
    if word.IsSentinel(exec_fn) {
        return exec_fn
    }
    exec_t := runtime.ReserveTopWith(env, [exec_fn][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, exec_t)
    // 2. If IsCallable(exec) is true, then
    if runtime.IsCallable(env, exec_t.Load(&*env.vs, 0)) {
        // a. Let result be ? Call(exec, R, « S »).
        args := [t.Load(&*env.vs, s_slot)]
        result := runtime.Call(env, exec_t.Load(&*env.vs, 0), t.Load(&*env.vs, r_slot), args[..])
        if word.IsSentinel(result) {
            return result
        }
        // b. If result is not an Object and result is not null, throw a TypeError exception.
        if !word.IsObject(result) && result != word.Null {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp exec method returned something other than an Object or null")
        }
        // c. Return result.
        return result
    }
    // 3. Perform ? RequireInternalSlot(R, [[RegExpMatcher]]).
    if !HasRegExpSlot(env, t.Load(&*env.vs, r_slot)) {
        return NotARegExp(env)
    }
    // 4. Return ? RegExpBuiltinExec(R, S).
    return RegExpBuiltinExec(env, t.Load(&*env.vs, r_slot), t.Load(&*env.vs, s_slot))
}

// ECMA-262 22.2.7.3 AdvanceStringIndex (sec-advancestringindex)
/// Advances `index` by 1 code unit, or by 2 if `unicode` is true and `index` starts a surrogate pair in String `s`.
export AdvanceStringIndex(env: mut runtime.Env, s: word.Value, index: u64, unicode: bool): ?u64 {
    // 1. Assert: index <= 2^53 - 1. 2. If unicode is false, return index + 1.
    if !unicode {
        return some(index +% 1)
    }
    // 3. Let length be the length of S. 4. If index + 1 >= length, return index + 1.
    length := u64(env.s.Cells().Units(word.RefIndex(s)))
    if index +% 1 >= length {
        return some(index +% 1)
    }
    t := runtime.ReserveTopWith(env, [s][..]) else {
        return none
    }
    defer runtime.Release(env, t)
    // 5. Let first be the code unit at index of S.
    first := (env.s.CharCodeAt(word.RefIndex(t.Load(&*env.vs, 0)), index) else {
        _ = runtime.InternalIn(env)
        return none
    }) else {
        return some(index +% 1)
    }
    // 6. If first is not a leading surrogate (0xD800..0xDBFF), return index + 1.
    if first < 0xD800 || first > 0xDBFF {
        return some(index +% 1)
    }
    // 7. Let second be the code unit at index + 1 of S.
    second := (env.s.CharCodeAt(word.RefIndex(t.Load(&*env.vs, 0)), index +% 1) else {
        _ = runtime.InternalIn(env)
        return none
    }) else {
        return some(index +% 1)
    }
    // 8. If second is not a trailing surrogate (0xDC00..0xDFFF), return index + 1.
    if second < 0xDC00 || second > 0xDFFF {
        return some(index +% 1)
    }
    // 9. Return index + 2.
    return some(index +% 2)
}

const ExecR: u64 = 0
const ExecS: u64 = 1
const ExecArr: u64 = 2
const ExecGroups: u64 = 3
const ExecIndices: u64 = 4
const ExecIndicesGroups: u64 = 5
const ExecPair: u64 = 6
const ExecCells: u64 = 7

// ECMA-262 22.2.7.2 RegExpBuiltinExec (sec-regexpbuiltinexec)
/// Executes RegExp `r` against String `s` with no step limit (limit 0).
export RegExpBuiltinExec(env: mut runtime.Env, r: word.Value, s: word.Value): word.Value {
    return RegExpBuiltinExecWithLimit(env, r, s, 0)
}

/// Executes RegExp `r` against String `s` enforcing `limit` steps (`0` disables the step limit, throwing a
/// `RangeError` naming the limit if exceeded).
export RegExpBuiltinExecWithLimit(env: mut runtime.Env, r: word.Value, s: word.Value, limit: u64): word.Value {
    et := runtime.ReserveTopWith(env, [r, s, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, et)
    return BuiltinExecIn(env, &et, limit)
}

/// Writes `lastIndex` on rooted RegExp `et[ExecR]`, using inline slot 0 when unmodified else `GenericSetNamed(..., true)`.
StoreLastIndex(env: mut runtime.Env, et: &runtime.Temps, val: u64): word.Value {
    if info := ThisRegExpConst(&*env, et.Load(&*env.vs, ExecR)) {
        if IsFastLastIndexShape(&info.rec) {
            if !StoreFastLastIndexTemp(mut *env.s, &*env.vs, env.ss, et, ExecR, val) {
                return runtime.InternalIn(env)
            }
            return word.Undefined
        }
    }
    li_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    return runtime.GenericSetNamed(env, et.Load(&*env.vs, ExecR), li_atom, BoxLastIndex(val), true)
}

/// Ensures String `s` is flat, skipping `Flatten` when already flat/slice.
EnsureFlatString(env: mut runtime.Env, s: word.Value): bool {
    if !word.IsString(s) {
        return true
    }
    idx := word.RefIndex(s)
    if env.s.Cells().Resolve(idx).form != string.FormRope {
        return true
    }
    _ = env.s.Flatten(idx) else {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

/// Lazily computes and caches `(OffReserved, OffFlags >> 32)` on rooted RegExp `et[ExecR]` (e.g. for literals
/// created by `ops_literals.mk` with `OffReserved == 0`). Returns updated `(reserved, match_sid)` or `none` on error.
PopulateRegExpMeta(env: mut runtime.Env, et: &runtime.Temps, flags: regexp.RegexFlags, mask: u64): ?(reserved: u64, match_sid: u32) {
    var sc := env.scratch.Sub() else {
        _ = runtime.InternalIn(env)
        return none
    }
    defer sc.Free()
    info := ThisRegExpConst(&*env, et.Load(&*env.vs, ExecR)) else {
        _ = NotARegExp(env)
        return none
    }
    src_val := env.s.bt.CellLoadValue(env.s.c, info.idx, info.size, OffOriginalSource)
    src_bytes := ReadStringBytesHeap(&*env.s, src_val) else {
        _ = runtime.InternalIn(env)
        return none
    }
    parsed := regexp.ParseBytesWithFlags(&sc, src_bytes, flags) else err {
        _ = match err {
            OutOfMemory { runtime.InternalIn(env) }
            regexp.RegexParseError(kind: k) { ThrowRegexSyntaxError(env, k) }
        }
        return none
    }
    meta := PackRegExpMeta(parsed.capture_count, parsed.named_groups.Len() > 0, regex.RequiredByte(&parsed))
    match_sid := GetOrCreateMatchArrayShape(env) else {
        return none
    }
    if info2 := ThisRegExpConst(&*env, et.Load(&*env.vs, ExecR)) {
        StoreRegExpCache(env, info2.idx, info2.size, mask, meta, match_sid)
    }
    return some((reserved: meta, match_sid: match_sid))
}

BuiltinExecIn(env: mut runtime.Env, et: &runtime.Temps, limit: u64): word.Value {
    // 1. Check [[RegExpMatcher]] & [[OriginalFlags]] initialized bit before ToLength.
    info0 := ThisRegExpConst(&*env, et.Load(&*env.vs, ExecR)) else {
        return NotARegExp(env)
    }
    flags_word0 := env.s.bt.CellLoadValue(env.s.c, info0.idx, info0.size, OffFlags)
    if (flags_word0 & FlagInitialized) == 0 {
        return word.Null
    }

    // 3. Let lastIndex be ℝ(? ToLength(? Get(R, "lastIndex"))).
    var last_index: u64 = 0
    var fast_li_done := false
    if IsFastLastIndexShape(&info0.rec) {
        lv := env.s.bt.CellLoadValue(env.s.c, info0.idx, info0.size, cell.InlineSlotOffset(RegExpInternalWords, 0))
        if word.IsInt32(lv) {
            iv := word.UnboxInt32(lv)
            last_index = if iv <= 0 { u64(0) } else { Cast[u64](iv) }
            fast_li_done = true
        }
    }
    if !fast_li_done {
        last_index_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        lv := runtime.GenericGetNamed(env, et.Load(&*env.vs, ExecR), last_index_atom)
        if word.IsSentinel(lv) {
            return lv
        }
        li_num := runtime.ToLength(env, lv)
        if word.IsSentinel(li_num) {
            return li_num
        }
        last_index = Cast[u64](value.NumberValue(li_num))
    }

    // 4-6. Re-read [[OriginalFlags]] after ToLength (handles Annex B `compile` called from lastIndex valueOf).
    info_f := ThisRegExpConst(&*env, et.Load(&*env.vs, ExecR)) else {
        return NotARegExp(env)
    }
    flags_word_f := env.s.bt.CellLoadValue(env.s.c, info_f.idx, info_f.size, OffFlags)
    mask := flags_word_f & FlagMaskBits
    if (mask & FlagInitialized) == 0 {
        return word.Null
    }
    flags := ToRegexFlags(mask)
    global := flags.global
    sticky := flags.sticky
    full_unicode := flags.IsUnicode()

    // 7. If global is false and sticky is false, set lastIndex to 0.
    if !global && !sticky {
        last_index = 0
    }

    // 2. Let length be the length of S (read after ToLength in case user code altered heap state).
    length := u64(env.s.Cells().Units(word.RefIndex(et.Load(&*env.vs, ExecS))))

    // 12.a. If lastIndex > length, then if global is true or sticky is true, Set(R, "lastIndex", +0𝔽, true); return null.
    if last_index > length {
        if global || sticky {
            set := StoreLastIndex(env, et, 0)
            if word.IsSentinel(set) {
                return set
            }
        }
        return word.Null
    }

    // Flatten both S and [[OriginalSource]] only when still a rope.
    if !EnsureFlatString(env, et.Load(&*env.vs, ExecS)) {
        return word.Exc
    }
    info1 := ThisRegExpConst(&*env, et.Load(&*env.vs, ExecR)) else {
        return NotARegExp(env)
    }
    src_w := env.s.bt.CellLoadValue(env.s.c, info1.idx, info1.size, OffOriginalSource)
    if !EnsureFlatString(env, src_w) {
        return word.Exc
    }

    // Read cached pattern metadata (`OffReserved`) and cached `MatchArray` shape id (`OffFlags >> 32`); lazily populate once.
    info2 := ThisRegExpConst(&*env, et.Load(&*env.vs, ExecR)) else {
        return NotARegExp(env)
    }
    flags_word := env.s.bt.CellLoadValue(env.s.c, info2.idx, info2.size, OffFlags)
    var reserved := env.s.bt.CellLoadValue(env.s.c, info2.idx, info2.size, OffReserved)
    var cached_sid := Trunc[u32](flags_word >> 32)
    if (reserved & MetaValid) == 0 {
        pop := PopulateRegExpMeta(env, et, flags, mask) else {
            return word.Exc
        }
        reserved = pop.reserved
        cached_sid = pop.match_sid
    }

    meta_valid := (reserved & MetaValid) != 0
    has_named := (reserved & MetaHasNamedGroups) != 0
    capture_count := Trunc[u32]((reserved >> 16) & u64(MetaMaxCaptureCount))

    // Compute starting Pos & ASCII flag for `last_index` in flattened S right before execution.
    subj_val := et.Load(&*env.vs, ExecS)
    cl := env.s.Cells()
    subj_res := cl.Resolve(word.RefIndex(subj_val))
    subj_ascii := (cl.Flags(subj_res.idx) & string.FlagAscii) != 0
    subj_span := cl.SpanIn(subj_res) else {
        return runtime.InternalIn(env)
    }
    subj_bytes := cl.SpanBytes(subj_span) else {
        return runtime.InternalIn(env)
    }
    from := if subj_ascii {
        string.Pos(byte: last_index, odd: false)
    } else {
        string.Advance(subj_bytes, string.Pos(byte: 0, odd: false), last_index)
    }

    // Fast path: run `jit/rx` FIRST without parsing, compiling, or allocating a `regex.Runner`!
    if meta_valid {
        if tier_hooks := env.tier {
            nslots := Cast[int](2 * (capture_count + 1))
            if nslots <= StackCapsLen {
                info3 := ThisRegExpConst(&*env, et.Load(&*env.vs, ExecR)) else {
                    return NotARegExp(env)
                }
                src_val := env.s.bt.CellLoadValue(env.s.c, info3.idx, info3.size, OffOriginalSource)
                src_bytes := ReadStringBytesHeap(&*env.s, src_val) else {
                    return runtime.InternalIn(env)
                }
                var jit_caps: [StackCapsLen]u32 = [0; StackCapsLen]
                exec_flags := Trunc[u32](mask) | (if subj_ascii { ExecFlagSubjectAscii } else { u32(0) })
                status := tier_hooks.ExecRegex(
                    mut *env.code,
                    src_bytes,
                    exec_flags,
                    subj_bytes,
                    from.byte,
                    from.odd,
                    last_index,
                    sticky,
                    limit,
                    mut jit_caps[0..nslots],
                )
                if status == 1 {
                    if global || sticky {
                        set := StoreLastIndex(env, et, 0)
                        if word.IsSentinel(set) {
                            return set
                        }
                    }
                    return word.Null
                }
                if status == 3 {
                    return word.Term
                }
                if status == 4 {
                    var msg_sc := env.scratch.Sub() else {
                        return runtime.InternalIn(env)
                    }
                    defer msg_sc.Free()
                    msg := regex.StepLimitMessage(&msg_sc, limit) else {
                        return runtime.InternalIn(env)
                    }
                    return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, msg)
                }
                if status == 0 {
                    raw_start := u64(jit_caps[0])
                    e := u64(jit_caps[1])
                    snap_override := full_unicode && from.odd && raw_start < last_index
                    match_start := if snap_override { last_index } else { raw_start }
                    if global || sticky {
                        set := StoreLastIndex(env, et, e)
                        if word.IsSentinel(set) {
                            return set
                        }
                    }
                    if !has_named {
                        return BuildMatchResult(env, et, capture_count, NoNamedGroups[..], cached_sid, jit_caps[0..nslots], match_start, last_index, snap_override, flags.has_indices)
                    }
                    return FinishJitNamedMatch(env, et, flags, cached_sid, jit_caps[0..nslots], match_start, last_index, snap_override)
                }
            }
        } else if (reserved & MetaHasRequired) != 0 && limit == 0 && subj_bytes.Len() - Cast[int](from.byte) <= regex.ScanWindow {
            // Lockdown / no-JIT fast non-match prefilter using cached mandatory-spine required ASCII byte.
            req_b := Trunc[u8]((reserved >> 8) & 0xFF)
            if simd.IndexByte(subj_bytes[Cast[int](from.byte)..], req_b).IsNone() {
                if global || sticky {
                    set := StoreLastIndex(env, et, 0)
                    if word.IsSentinel(set) {
                        return set
                    }
                }
                return word.Null
            }
        }
    }

    // Fallback path: large capture count (>15), lockdown match, unsupported JIT feature, or ReDoS linear-time NFA fallback.
    return BuiltinExecSlow(env, et, flags, mask, cached_sid, last_index, from, subj_ascii, limit)
}

/// Parses `named_groups` on a JIT match for a pattern containing named captures (zero-compile, only on match).
FinishJitNamedMatch(
    env: mut runtime.Env,
    et: &runtime.Temps,
    flags: regexp.RegexFlags,
    cached_sid: u32,
    caps: []u32,
    match_start: u64,
    last_index: u64,
    snap_override: bool,
): word.Value {
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    info := ThisRegExpConst(&*env, et.Load(&*env.vs, ExecR)) else {
        return NotARegExp(env)
    }
    src_val := env.s.bt.CellLoadValue(env.s.c, info.idx, info.size, OffOriginalSource)
    src_bytes := ReadStringBytesHeap(&*env.s, src_val) else {
        return runtime.InternalIn(env)
    }
    parsed := regexp.ParseBytesWithFlags(&sc, src_bytes, flags) else err {
        return match err {
            OutOfMemory { runtime.InternalIn(env) }
            regexp.RegexParseError(kind: k) { ThrowRegexSyntaxError(env, k) }
        }
    }
    return BuildMatchResult(env, et, parsed.capture_count, parsed.named_groups, cached_sid, caps, match_start, last_index, snap_override, flags.has_indices)
}

/// Slow/fallback execution path: parses into scratch sub-arena, tries JIT for >15-capture patterns, else runs
/// `oct_exec.regex.Runner` (linear-time Pike NFA or backtracker).
BuiltinExecSlow(
    env: mut runtime.Env,
    et: &runtime.Temps,
    flags: regexp.RegexFlags,
    mask: u64,
    cached_sid: u32,
    last_index: u64,
    from: string.Pos,
    subj_ascii: bool,
    limit: u64,
): word.Value {
    global := flags.global
    sticky := flags.sticky
    full_unicode := flags.IsUnicode()

    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()

    info := ThisRegExpConst(&*env, et.Load(&*env.vs, ExecR)) else {
        return NotARegExp(env)
    }
    src_val := env.s.bt.CellLoadValue(env.s.c, info.idx, info.size, OffOriginalSource)
    src_bytes := ReadStringBytesHeap(&*env.s, src_val) else {
        return runtime.InternalIn(env)
    }
    parsed := regexp.ParseBytesWithFlags(&sc, src_bytes, flags) else err {
        return match err {
            OutOfMemory { runtime.InternalIn(env) }
            regexp.RegexParseError(kind: k) { ThrowRegexSyntaxError(env, k) }
        }
    }

    // Try JIT for >15 capture group patterns before compiling for interpreter.
    nslots := Cast[int](2 * (parsed.capture_count + 1))
    var jit_caps := sc.Slice[u32](nslots) else {
        return runtime.InternalIn(env)
    }
    var used_jit := false
    var matched := false
    if nslots > StackCapsLen {
        if tier_hooks := env.tier {
            subj_bytes := ReadStringBytesHeap(&*env.s, et.Load(&*env.vs, ExecS)) else {
                return runtime.InternalIn(env)
            }
            exec_flags := Trunc[u32](mask) | (if subj_ascii { ExecFlagSubjectAscii } else { u32(0) })
            status := tier_hooks.ExecRegex(
                mut *env.code,
                src_bytes,
                exec_flags,
                subj_bytes,
                from.byte,
                from.odd,
                last_index,
                sticky,
                limit,
                mut jit_caps[..],
            )
            if status == 0 {
                used_jit = true
                matched = true
            } else if status == 1 {
                used_jit = true
                matched = false
            } else if status == 3 {
                return word.Term
            } else if status == 4 {
                msg := regex.StepLimitMessage(&sc, limit) else {
                    return runtime.InternalIn(env)
                }
                return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, msg)
            }
        }
    }

    if used_jit {
        if !matched {
            if global || sticky {
                set := StoreLastIndex(env, et, 0)
                if word.IsSentinel(set) {
                    return set
                }
            }
            return word.Null
        }
        raw_start := u64(jit_caps[0])
        e := u64(jit_caps[1])
        snap_override := full_unicode && from.odd && raw_start < last_index
        match_start := if snap_override { last_index } else { raw_start }
        if global || sticky {
            set := StoreLastIndex(env, et, e)
            if word.IsSentinel(set) {
                return set
            }
        }
        return BuildMatchResult(env, et, parsed.capture_count, parsed.named_groups, cached_sid, jit_caps[..], match_start, last_index, snap_override, flags.has_indices)
    }

    prog := regex.CompileWithSource(&sc, &parsed, src_bytes) else err {
        return match err {
            OutOfMemory { runtime.InternalIn(env) }
            regex.TooLarge { runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid regular expression: regular expression too large") }
        }
    }
    var runner := regex.Runner.New(&sc, &prog) else {
        return runtime.InternalIn(env)
    }
    var host := RegExpHost(
        c: env.s.c,
        bt: &*env.s.bt,
        vs: &*env.vs,
        cx: &*env.s.agent_cx,
        pk: env.pk,
        t: *et,
        s_slot: ExecS,
    )
    matched = runner.Exec(&prog, mut host, from, last_index, sticky, limit) else err {
        return match err {
            regex.Interrupted { word.Term }
            regex.StepLimit(limit: lim) {
                msg := regex.StepLimitMessage(&sc, lim) else {
                    return runtime.InternalIn(env)
                }
                runtime.ThrowIn(env, runtime.ErrorKind.RangeError, msg)
            }
            OutOfMemory { runtime.InternalIn(env) }
        }
    }

    if !matched {
        if global || sticky {
            set := StoreLastIndex(env, et, 0)
            if word.IsSentinel(set) {
                return set
            }
        }
        return word.Null
    }

    caps := runner.Captures()
    raw_start := u64(caps[0])
    e := u64(caps[1])
    snap_override := full_unicode && from.odd && raw_start < last_index
    match_start := if snap_override { last_index } else { raw_start }

    if global || sticky {
        set := StoreLastIndex(env, et, e)
        if word.IsSentinel(set) {
            return set
        }
    }
    return BuildMatchResult(env, et, parsed.capture_count, parsed.named_groups, cached_sid, caps, match_start, last_index, snap_override, flags.has_indices)
}

/// Reads bytes of flattened String `s` directly from `StrHeap`.
ReadStringBytesHeap(s_heap: &string.StrHeap, s: word.Value): ?[]u8 from s_heap {
    if !word.IsString(s) {
        return some("".AsBytes())
    }
    cl := s_heap.Cells()
    resolved := cl.Resolve(word.RefIndex(s))
    span := cl.SpanIn(resolved) else {
        return none
    }
    return cl.SpanBytes(span)
}
