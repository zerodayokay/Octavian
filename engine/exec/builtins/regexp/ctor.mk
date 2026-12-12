// Why: Implements RegExp construction, initialization, species lookup, and Annex B recompilation.
// What: `RegExpConstructor`, `RegExpCreate`, `RegExpInitialize`, `RegExpSpecies`, and `RegExpProtoCompile`.
// How: Follows ECMA-262 22.2.3, 22.2.4.2, and B.2.5.1, keeping pattern, flags, and object slots rooted in `runtime.Temps` across allocations and reloading locals after collections.

import builtins.object
import oct_front.prism.regexp
import oct_heap.word
import oct_object.cell
import regex
import runtime

// The RegExp constructor, RegExpInitialize, RegExpCreate, RegExp[@@species], and Annex B's RegExp.prototype.compile
// (ECMA-262 22.2.3, 22.2.4.2, B.2.5.1).

const CtorNewTarget: u64 = 0
const CtorPattern: u64 = 1
const CtorFlags: u64 = 2
const CtorObj: u64 = 3
const CtorCells: u64 = 4

// ECMA-262 22.2.4.1 RegExp (sec-regexp-pattern-flags)
/// %RegExp%: constructs or returns a RegExp object from `pattern` and `flags`.
export RegExpConstructor(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 2, CtorCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ConstructIn(env, fp, &t)
}

ConstructIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, CtorNewTarget, runtime.NewTargetArg(&*env, fp))
    t.Store(mut *env.vs, CtorPattern, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, CtorFlags, runtime.Arg(&*env, fp, 1))

    // 1. Let patternIsRegExp be ? IsRegExp(pattern).
    pattern_is_regexp := IsRegExp(env, t.Load(&*env.vs, CtorPattern))
    if word.IsSentinel(pattern_is_regexp) {
        return pattern_is_regexp
    }
    is_re := pattern_is_regexp == word.True

    // 2. If NewTarget is undefined, then
    if word.IsUndefined(t.Load(&*env.vs, CtorNewTarget)) {
        // a. Let newTarget be the active function object.
        t.Store(mut *env.vs, CtorNewTarget, runtime.CalleeArg(&*env, fp))
        // b. If patternIsRegExp is true and flags is undefined, then
        if is_re && word.IsUndefined(t.Load(&*env.vs, CtorFlags)) {
            // i. Let patternConstructor be ? Get(pattern, "constructor").
            pc := runtime.GenericGetNamed(env, t.Load(&*env.vs, CtorPattern), env.names.constructor)
            if word.IsSentinel(pc) {
                return pc
            }
            // ii. If SameValue(newTarget, patternConstructor) is true, return pattern.
            if t.Load(&*env.vs, CtorNewTarget) == pc {
                return t.Load(&*env.vs, CtorPattern)
            }
        }
    }
    // 3. Else, let newTarget be NewTarget.

    // 4. If pattern is an Object and pattern has a [[RegExpMatcher]] internal slot, then
    if re := ThisRegExp(env, t.Load(&*env.vs, CtorPattern)) {
        // a. Let P be pattern.[[OriginalSource]].
        // b. If flags is undefined, let F be pattern.[[OriginalFlags]].
        // c. Else, let F be flags.
        mask := FlagsMask(env, re)
        src := OriginalSource(env, re)
        t.Store(mut *env.vs, CtorPattern, src)
        if word.IsUndefined(t.Load(&*env.vs, CtorFlags)) {
            if (mask & FlagInitialized) == 0 {
                t.Store(mut *env.vs, CtorFlags, word.EncodeStringUnchecked(env.names.empty))
            } else {
                f := FormatCanonicalFlags(env, mask)
                if word.IsSentinel(f) {
                    return f
                }
                t.Store(mut *env.vs, CtorFlags, f)
            }
        }
    } else if is_re {
        // 5. Else if patternIsRegExp is true, then
        // a. Let P be ? Get(pattern, "source").
        src_atom := env.s.InternBytes(env.atoms, "source".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        p_val := runtime.GenericGetNamed(env, t.Load(&*env.vs, CtorPattern), src_atom)
        if word.IsSentinel(p_val) {
            return p_val
        }
        t.Store(mut *env.vs, CtorObj, p_val)
        // b. If flags is undefined, let F be ? Get(pattern, "flags"). c. Else, let F be flags.
        if word.IsUndefined(t.Load(&*env.vs, CtorFlags)) {
            flags_atom := env.s.InternBytes(env.atoms, "flags".AsBytes()) else {
                return runtime.InternalIn(env)
            }
            f_val := runtime.GenericGetNamed(env, t.Load(&*env.vs, CtorPattern), flags_atom)
            if word.IsSentinel(f_val) {
                return f_val
            }
            t.Store(mut *env.vs, CtorFlags, f_val)
        }
        t.Store(mut *env.vs, CtorPattern, t.Load(&*env.vs, CtorObj))
    }
    // 6. Else, let P be pattern and let F be flags (already in CtorPattern, CtorFlags).

    // 7. Let O be ? RegExpAlloc(newTarget).
    obj := RegExpAlloc(env, t.Load(&*env.vs, CtorNewTarget))
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, CtorObj, obj)

    // 8. Return ? RegExpInitialize(O, P, F).
    return RegExpInitialize(env, t, CtorObj, CtorPattern, CtorFlags)
}

// ECMA-262 22.2.3.1 RegExpCreate (sec-regexpcreate)
/// Creates and initializes a RegExp object with `%RegExp.prototype%` from pattern `P` and flags `F`.
export RegExpCreate(env: mut runtime.Env, pattern: word.Value, flags: word.Value): word.Value {
    t := runtime.ReserveTopWith(env, &[word.Undefined, pattern, flags]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    // 1. Let obj be ? RegExpAlloc(%RegExp%).
    obj := RegExpAlloc(env, word.Undefined)
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, 0, obj)
    // 2. Return ? RegExpInitialize(obj, P, F).
    return RegExpInitialize(env, &t, 0, 1, 2)
}

// ECMA-262 22.2.3.3 RegExpInitialize (sec-regexpinitialize)
/// Validates and compiles `pattern` and `flags` into the RegExp object at `obj_slot` of `t`, sets [[OriginalSource]],
/// [[OriginalFlags]], and resets `lastIndex` to `+0`. Returns `obj`, or a sentinel.
export RegExpInitialize(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, pat_slot: u64, flags_slot: u64): word.Value {
    // 1. If pattern is undefined, let P be the empty String. 2. Else, let P be ? ToString(pattern).
    if word.IsUndefined(t.Load(&*env.vs, pat_slot)) {
        t.Store(mut *env.vs, pat_slot, word.EncodeStringUnchecked(env.names.empty))
    } else {
        p := runtime.ToString(env, t.Load(&*env.vs, pat_slot))
        if word.IsSentinel(p) {
            return p
        }
        t.Store(mut *env.vs, pat_slot, p)
    }

    // 3. If flags is undefined, let F be the empty String. 4. Else, let F be ? ToString(flags).
    if word.IsUndefined(t.Load(&*env.vs, flags_slot)) {
        t.Store(mut *env.vs, flags_slot, word.EncodeStringUnchecked(env.names.empty))
    } else {
        f := runtime.ToString(env, t.Load(&*env.vs, flags_slot))
        if word.IsSentinel(f) {
            return f
        }
        t.Store(mut *env.vs, flags_slot, f)
    }

    // 5. If F contains any code unit other than "d", "g", "i", "m", "s", "u", "v", or "y", or if F contains any code
    //    unit more than once, or if F contains both "u" and "v", throw a SyntaxError exception.
    parsed_flags := ParseFlagsWord(env, t.Load(&*env.vs, flags_slot)) else {
        return word.Exc
    }

    // 6-8. Parse P with F (SyntaxError on early error) and compile the pattern.
    var pat_meta: u64 = 0
    if !ValidateAndCompilePattern(env, t, pat_slot, parsed_flags, mut pat_meta) {
        return word.Exc
    }

    // Re-read validated flags after ValidateAndCompilePattern so no local crosses a mut Env call.
    flags_now := ParseFlagsWord(env, t.Load(&*env.vs, flags_slot)) else {
        return word.Exc
    }
    mask := MaskOfFlags(flags_now, true)

    // 7-9. Set obj.[[OriginalSource]] to P, obj.[[OriginalFlags]] to F, and obj.[[RegExpMatcher]] (compiled).
    re := ThisRegExp(env, t.Load(&*env.vs, obj_slot)) else {
        return NotARegExp(env)
    }
    if !SetRegExpSlots(env, re, t, pat_slot, mask) {
        return runtime.InternalIn(env)
    }
    match_sid := GetOrCreateMatchArrayShape(env) else {
        return word.Exc
    }
    if re2 := ThisRegExpConst(&*env, t.Load(&*env.vs, obj_slot)) {
        StoreRegExpCache(env, re2.idx, re2.size, mask, pat_meta, match_sid)
        // 10. Perform ? Set(obj, "lastIndex", +0𝔽, true) — fast path when lastIndex is unmodified inline slot 0.
        if IsFastLastIndexShape(&re2.rec) {
            var h := runtime.HeapOf(mut *env.s)
            if !h.StoreValue(re2.idx, re2.size, cell.InlineSlotOffset(RegExpInternalWords, 0), word.BoxInt32(0)) {
                return runtime.InternalIn(env)
            }
            return t.Load(&*env.vs, obj_slot)
        }
    }

    // 10. Slow path for modified/frozen/reconfigured lastIndex.
    last_index_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    set := runtime.GenericSetNamed(env, t.Load(&*env.vs, obj_slot), last_index_atom, word.BoxInt32(0), true)
    if word.IsSentinel(set) {
        return set
    }
    // 11. Return obj.
    return t.Load(&*env.vs, obj_slot)
}

/// Parses and validates a JS String `flags_word` with `regexp.ParseFlags`; none with a `SyntaxError` (or internal error)
/// pending. Lone surrogates are invalid UTF-8 and therefore invalid flags -> SyntaxError.
ParseFlagsWord(env: mut runtime.Env, flags_word: word.Value): ?regexp.RegexFlags {
    span := object.FlatSpanOf(env, word.RefIndex(flags_word)) else {
        return none
    }
    b := env.s.Cells().SpanBytes(span) else {
        _ = runtime.InternalIn(env)
        return none
    }
    f_str := str.From(b) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid flags supplied to RegExp constructor")
        return none
    }
    parsed := regexp.ParseFlags(f_str) else err {
        msg := match err.kind {
            regexp.RegexErrorKind.DuplicateFlag { "Duplicate RegExp flag" }
            regexp.RegexErrorKind.IncompatibleFlags { "Invalid RegExp flags: 'u' and 'v' cannot both be set" }
            _ { "Invalid flags supplied to RegExp constructor" }
        }
        _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, msg)
        return none
    }
    return some(parsed)
}

/// Parses and compiles the pattern String at `pat_slot` of `t` with `flags`; false with a `SyntaxError` (or internal
/// fault) pending. On success writes packed pattern metadata into `out_meta`.
ValidateAndCompilePattern(env: mut runtime.Env, t: &runtime.Temps, pat_slot: u64, flags: regexp.RegexFlags, out_meta: mut u64): bool {
    span := object.FlatSpanOf(env, word.RefIndex(t.Load(&*env.vs, pat_slot))) else {
        return false
    }
    b := env.s.Cells().SpanBytes(span) else {
        _ = runtime.InternalIn(env)
        return false
    }
    var sc := env.scratch.Sub() else {
        _ = runtime.InternalIn(env)
        return false
    }
    defer sc.Free()
    parsed := regexp.ParseBytesWithFlags(&sc, b, flags) else err {
        match err {
            OutOfMemory {
                _ = runtime.InternalIn(env)
            }
            regexp.RegexParseError(kind: k) {
                _ = ThrowRegexSyntaxError(env, k)
            }
        }
        return false
    }
    prog := regex.CompileWithSource(&sc, &parsed, b) else err {
        match err {
            OutOfMemory {
                _ = runtime.InternalIn(env)
            }
            regex.TooLarge {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid regular expression: regular expression too large")
            }
        }
        return false
    }
    *out_meta = PackRegExpMeta(parsed.capture_count, parsed.named_groups.Len() > 0, prog.analysis.required)
    return true
}

/// Throws a SyntaxError with a descriptive message for `kind`.
ThrowRegexSyntaxError(env: mut runtime.Env, kind: regexp.RegexErrorKind): word.Value {
    msg := match kind {
        regexp.RegexErrorKind.UnmatchedCloseParen { "Invalid regular expression: unmatched ')'" }
        regexp.RegexErrorKind.UnterminatedGroup { "Invalid regular expression: unterminated group" }
        regexp.RegexErrorKind.UnterminatedClass { "Invalid regular expression: unterminated character class" }
        regexp.RegexErrorKind.QuantifierWithoutAtom { "Invalid regular expression: nothing to repeat" }
        regexp.RegexErrorKind.NestedQuantifier { "Invalid regular expression: nested quantifier" }
        regexp.RegexErrorKind.InvalidQuantifierRange { "Invalid regular expression: numbers out of order in {} quantifier" }
        regexp.RegexErrorKind.UnquantifiableAssertion { "Invalid regular expression: assertion cannot be quantified" }
        regexp.RegexErrorKind.LoneQuantifierBracket { "Invalid regular expression: lone quantifier brackets" }
        regexp.RegexErrorKind.LoneCloseBracket { "Invalid regular expression: lone ']'" }
        regexp.RegexErrorKind.TrailingBackslash { "Invalid regular expression: \\ at end of pattern" }
        regexp.RegexErrorKind.InvalidEscape { "Invalid regular expression: invalid escape" }
        regexp.RegexErrorKind.InvalidBackreference { "Invalid regular expression: invalid backreference" }
        regexp.RegexErrorKind.InvalidUnicodeProperty { "Invalid regular expression: invalid property name" }
        regexp.RegexErrorKind.StringPropInUnicodeMode { "Invalid regular expression: properties of strings require 'v' flag" }
        regexp.RegexErrorKind.NegatedStringProp { "Invalid regular expression: negated property of strings" }
        regexp.RegexErrorKind.InvalidClassRange { "Invalid regular expression: range out of order in character class" }
        regexp.RegexErrorKind.DuplicateGroupName { "Invalid regular expression: duplicate capture group name" }
        regexp.RegexErrorKind.EmptyGroupName { "Invalid regular expression: empty capture group name" }
        regexp.RegexErrorKind.InvalidGroupName { "Invalid regular expression: invalid capture group name" }
        regexp.RegexErrorKind.PatternTooDeep { "Invalid regular expression: regular expression too deep" }
        _ { "Invalid regular expression" }
    }
    return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, msg)
}

// ECMA-262 22.2.5.3 get RegExp [ %Symbol.species% ] (sec-get-regexp-%symbol.species%)
/// `get RegExp[@@species]`: returns `this`.
export RegExpSpecies(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Return the this value.
    return runtime.ThisArg(&*env, fp)
}

// ECMA-262 B.2.4.1 RegExp.prototype.compile (sec-regexp.prototype.compile)
/// Annex B `RegExp.prototype.compile(pattern, flags)`: reinitializes an existing RegExp instance.
export RegExpProtoCompile(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be the this value.
    // 2. Perform ? RequireInternalSlot(O, [[RegExpMatcher]]).
    info := ThisRegExpConst(&*env, runtime.ThisArg(&*env, fp)) else {
        return NotARegExp(env)
    }
    if info.rec.realm_subspace != env.realm.Subspace() ||
        (env.s.bt.CellLoadValue(env.s.c, info.idx, info.size, OffFlags) & FlagLegacyDisabled) != 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp.compile requires an ordinary RegExp from this realm")
    }
    t := runtime.Reserve(env, fp, 2, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))

    // 3. If pattern is an Object and pattern has a [[RegExpMatcher]] internal slot, then
    if pat_re := ThisRegExp(env, t.Load(&*env.vs, 1)) {
        // a. If flags is not undefined, throw a TypeError exception.
        if !word.IsUndefined(t.Load(&*env.vs, 2)) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot supply flags when constructing one RegExp from another")
        }
        // b. Let P be pattern.[[OriginalSource]]. c. Let F be pattern.[[OriginalFlags]].
        mask := FlagsMask(env, pat_re)
        src := OriginalSource(env, pat_re)
        t.Store(mut *env.vs, 1, src)
        if (mask & FlagInitialized) == 0 {
            t.Store(mut *env.vs, 2, word.EncodeStringUnchecked(env.names.empty))
        } else {
            f := FormatCanonicalFlags(env, mask)
            if word.IsSentinel(f) {
                return f
            }
            t.Store(mut *env.vs, 2, f)
        }
    }
    // 4. Else, let P be pattern and let F be flags.
    // 5. Return ? RegExpInitialize(O, P, F).
    return RegExpInitialize(env, &t, 0, 1, 2)
}
