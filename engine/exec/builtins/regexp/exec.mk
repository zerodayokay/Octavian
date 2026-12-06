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
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.value
import oct_platform.vm
import regex
import runtime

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
        // Poll TERM bit (bit 0 = 1) on the paired poke record.
        if self.pk.Has(1) && self.pk.Pairs(self.cx) {
            fail regex.Interrupted
        }
    }
}

// ECMA-262 22.2.6.2 RegExp.prototype.exec (sec-regexp.prototype.exec)
/// `RegExp.prototype.exec(string)`: executes a search on `ToString(string)` and returns the result Array or `null`.
export RegExpProtoExec(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let R be the this value. 2. Perform ? RequireInternalSlot(R, [[RegExpMatcher]]).
    if !HasRegExpSlot(env, runtime.ThisArg(&*env, fp)) {
        return NotARegExp(env)
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 3. Let S be ? ToString(string).
    s := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, 1, s)
    // 4. Return ? RegExpBuiltinExec(R, S).
    return RegExpBuiltinExec(env, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1))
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
    s := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, 1, s)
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

BuiltinExecIn(env: mut runtime.Env, et: &runtime.Temps, limit: u64): word.Value {
    re := ThisRegExp(env, et.Load(&*env.vs, ExecR)) else {
        return NotARegExp(env)
    }
    mask := FlagsMask(env, re)
    if (mask & FlagInitialized) == 0 {
        return word.Null
    }
    flags := ToRegexFlags(mask)
    global := flags.global
    sticky := flags.sticky
    full_unicode := flags.IsUnicode()

    // 3. Let lastIndex be ℝ(? ToLength(? Get(R, "lastIndex"))).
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
    var last_index := Cast[u64](value.NumberValue(li_num))

    // 7. If global is false and sticky is false, set lastIndex to 0.
    if !global && !sticky {
        last_index = 0
    }

    // 2. Let length be the length of S (read after ToLength in case user code altered heap state).
    length := u64(env.s.Cells().Units(word.RefIndex(et.Load(&*env.vs, ExecS))))

    // 12.a. If lastIndex > length, then if global is true or sticky is true, Set(R, "lastIndex", +0𝔽, true); return null.
    if last_index > length {
        if global || sticky {
            li_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
                return runtime.InternalIn(env)
            }
            set := runtime.GenericSetNamed(env, et.Load(&*env.vs, ExecR), li_atom, word.BoxInt32(0), true)
            if word.IsSentinel(set) {
                return set
            }
        }
        return word.Null
    }

    // Flatten both S and [[OriginalSource]] before reading their bytes.
    _ = env.s.Flatten(word.RefIndex(et.Load(&*env.vs, ExecS))) else {
        return runtime.InternalIn(env)
    }
    re_now := ThisRegExp(env, et.Load(&*env.vs, ExecR)) else {
        return NotARegExp(env)
    }
    src_w := OriginalSource(env, re_now)
    if word.IsString(src_w) {
        _ = env.s.Flatten(word.RefIndex(src_w)) else {
            return runtime.InternalIn(env)
        }
    }

    // Parse & compile [[OriginalSource]] into a sub-arena of `env.scratch`.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()

    re_src := ThisRegExp(env, et.Load(&*env.vs, ExecR)) else {
        return NotARegExp(env)
    }
    src_val := OriginalSource(env, re_src)
    src_bytes := ReadStringBytesHeap(&*env.s, src_val) else {
        return runtime.InternalIn(env)
    }
    parsed := regexp.ParseBytesWithFlags(&sc, src_bytes, flags) else err {
        return match err {
            OutOfMemory { runtime.InternalIn(env) }
            regexp.RegexParseError(kind: k) { ThrowRegexSyntaxError(env, k) }
        }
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

    // Compute starting Pos for `last_index` in flattened S right before execution.
    subj_val := et.Load(&*env.vs, ExecS)
    from := LocatePos(&*env, subj_val, last_index) else {
        return runtime.InternalIn(env)
    }

    // Fast path : execute via `jit/rx` directly over flattened WTF-8 bytes when eligible.
    var jit_caps := sc.Slice[u32](Cast[int](prog.slots)) else {
        return runtime.InternalIn(env)
    }
    var used_jit := false
    var matched := false
    if tier_hooks := env.tier {
        subj_bytes := ReadStringBytesHeap(&*env.s, subj_val) else {
            return runtime.InternalIn(env)
        }
        status := tier_hooks.ExecRegex(
            mut *env.code,
            src_bytes,
            Trunc[u32](mask),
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

    // 11-12. Fallback to shared `oct_exec.regex` interpreter for lockdown, unsupported features, or non-x64.
    if !used_jit {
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
    }

    if !matched {
        if global || sticky {
            li_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
                return runtime.InternalIn(env)
            }
            set := runtime.GenericSetNamed(env, et.Load(&*env.vs, ExecR), li_atom, word.BoxInt32(0), true)
            if word.IsSentinel(set) {
                return set
            }
        }
        return word.Null
    }

    caps := if used_jit { jit_caps[..] } else { runner.Captures() }
    // 13-15. e = GetStringIndex(S, r.[[EndIndex]]); match_start overrides snapped StartCursor when fullUnicode
    // started inside a surrogate pair.
    raw_start := u64(caps[0])
    e := u64(caps[1])
    snap_override := full_unicode && from.odd && raw_start < last_index
    match_start := if snap_override { last_index } else { raw_start }

    // 14. If global is true or sticky is true, Perform ? Set(R, "lastIndex", 𝔽(e), true).
    if global || sticky {
        li_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        set := runtime.GenericSetNamed(env, et.Load(&*env.vs, ExecR), li_atom, value.FromNumber(Cast[f64](e)), true)
        if word.IsSentinel(set) {
            return set
        }
    }

    return BuildMatchResult(env, et, &parsed, caps, match_start, last_index, snap_override, flags.has_indices)
}

/// Locates UTF-16 code unit `unit` in flattened String `s`.
LocatePos(env: &runtime.Env, s: word.Value, unit: u64): ?string.Pos {
    cl := env.s.Cells()
    resolved := cl.Resolve(word.RefIndex(s))
    if (cl.Flags(resolved.idx) & string.FlagAscii) != 0 {
        return some(string.Pos(byte: unit, odd: false))
    }
    span := cl.SpanIn(resolved) else {
        return none
    }
    b := cl.SpanBytes(span) else {
        return none
    }
    return some(string.Advance(b, string.Pos(byte: 0, odd: false), unit))
}

/// Reads bytes of flattened String `s` directly from `StrHeap` (keeping `*env.code` disjointly borrowable).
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

/// Reads bytes of flattened String `s` (or empty bytes if not a string).
ReadStringBytes(env: &runtime.Env, s: word.Value): ?[]u8 from env {
    return ReadStringBytesHeap(&*env.s, s)
}

/// Creates `OrdinaryObjectCreate(null)` for match `groups` objects.
NewNullProtoObject(env: mut runtime.Env): word.Value {
    return NewNullProtoIn(env) else {
        runtime.InternalIn(env)
    }
}

NewNullProtoIn(env: mut runtime.Env): vm.Error!word.Value {
    root := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 4, 0, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(root)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, root, &rec, elements.KindPackedInt32, closure.NoSlots[..])
    return word.EncodeObject(o.idx) else {
        fail vm.RangeError
    }
}

/// Builds the match result Array (ECMA-262 22.2.7.2 steps 15-29), populating `index`, `input`, `groups`,
/// optional `indices` (`d` flag), and capture substrings.
BuildMatchResult(
    env: mut runtime.Env,
    et: &runtime.Temps,
    parsed: &regexp.ParsedPattern,
    caps: []u32,
    match_start: u64,
    last_index: u64,
    snap_override: bool,
    has_indices: bool,
): word.Value {
    // 15. Let A be ! ArrayCreate(n + 1).
    if !runtime.NewListIn(env, et, ExecArr) {
        return word.Exc
    }

    // 18. Perform ! CreateDataPropertyOrThrow(A, "index", 𝔽(matchIndex)).
    index_atom := env.s.InternBytes(env.atoms, "index".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    if word.IsSentinel(runtime.GenericDefineNamed(env, et.Load(&*env.vs, ExecArr), index_atom, value.FromNumber(Cast[f64](match_start)))) {
        return word.Exc
    }

    // 19. Perform ! CreateDataPropertyOrThrow(A, "input", S).
    input_atom := env.s.InternBytes(env.atoms, "input".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    if word.IsSentinel(runtime.GenericDefineNamed(env, et.Load(&*env.vs, ExecArr), input_atom, et.Load(&*env.vs, ExecS))) {
        return word.Exc
    }

    // 20-22. Named capture groups object (`OrdinaryObjectCreate(null)` or `undefined`).
    has_groups := parsed.named_groups.Len() > 0
    if has_groups {
        g := NewNullProtoObject(env)
        if word.IsSentinel(g) {
            return g
        }
        et.Store(mut *env.vs, ExecGroups, g)
    } else {
        et.Store(mut *env.vs, ExecGroups, word.Undefined)
    }
    groups_atom := env.s.InternBytes(env.atoms, "groups".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    if word.IsSentinel(runtime.GenericDefineNamed(env, et.Load(&*env.vs, ExecArr), groups_atom, et.Load(&*env.vs, ExecGroups))) {
        return word.Exc
    }

    num_groups := parsed.capture_count
    // 23-24. If hasIndices is true, build `indices` array and attach it to A.
    if has_indices {
        if !BuildIndicesArray(env, et, parsed, caps, last_index, snap_override, has_groups) {
            return word.Exc
        }
        indices_atom := env.s.InternBytes(env.atoms, "indices".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        if word.IsSentinel(runtime.GenericDefineNamed(env, et.Load(&*env.vs, ExecArr), indices_atom, et.Load(&*env.vs, ExecIndices))) {
            return word.Exc
        }
    }

    // 25-28. Populate A[0..n] with matched substrings (or `undefined` for non-participating groups).
    for i in 0..Cast[int](num_groups) + 1 {
        cs := caps[2 * i]
        ce := caps[2 * i + 1]
        if cs == regex.NoPos {
            if !runtime.SetItemIn(env, et, ExecArr, Trunc[u32](Cast[u64](i)), word.Undefined) {
                return word.Exc
            }
        } else {
            var s_u := u64(cs)
            var e_u := u64(ce)
            if i == 0 && snap_override {
                s_u = last_index
            }
            if e_u < s_u {
                e_u = s_u
            }
            sub := env.s.Substring(word.RefIndex(et.Load(&*env.vs, ExecS)), s_u, e_u) else {
                return runtime.InternalIn(env)
            }
            if !runtime.SetItemIn(env, et, ExecArr, Trunc[u32](Cast[u64](i)), word.EncodeStringUnchecked(sub)) {
                return word.Exc
            }
        }
    }

    // Populate `groups` in left-to-right declaration order, resolving duplicate named groups across alternatives.
    if has_groups {
        if !PopulateNamedGroups(env, et, parsed.named_groups, caps, ExecGroups, ExecArr) {
            return word.Exc
        }
    }

    // 29. Return A.
    return et.Load(&*env.vs, ExecArr)
}

// ECMA-262 22.2.7.8 MakeMatchIndicesIndexPairArray ( S, indices, groupNames, hasGroups )
/// Builds the `indices` Array for `hasIndices` (`d` flag) in `ExecIndices`.
BuildIndicesArray(
    env: mut runtime.Env,
    et: &runtime.Temps,
    parsed: &regexp.ParsedPattern,
    caps: []u32,
    last_index: u64,
    snap_override: bool,
    has_groups: bool,
): bool {
    if !runtime.NewListIn(env, et, ExecIndices) {
        return false
    }

    if has_groups {
        ig := NewNullProtoObject(env)
        if word.IsSentinel(ig) {
            return false
        }
        et.Store(mut *env.vs, ExecIndicesGroups, ig)
    } else {
        et.Store(mut *env.vs, ExecIndicesGroups, word.Undefined)
    }

    for i in 0..Cast[int](parsed.capture_count) + 1 {
        cs := caps[2 * i]
        ce := caps[2 * i + 1]
        if cs == regex.NoPos {
            if !runtime.SetItemIn(env, et, ExecIndices, Trunc[u32](Cast[u64](i)), word.Undefined) {
                return false
            }
        } else {
            var s_u := u64(cs)
            var e_u := u64(ce)
            if i == 0 && snap_override {
                s_u = last_index
            }
            if e_u < s_u {
                e_u = s_u
            }
            if !runtime.NewListIn(env, et, ExecPair) {
                return false
            }
            if !runtime.SetItemIn(env, et, ExecPair, 0, value.FromNumber(Cast[f64](s_u))) {
                return false
            }
            if !runtime.SetItemIn(env, et, ExecPair, 1, value.FromNumber(Cast[f64](e_u))) {
                return false
            }
            if !runtime.SetItemIn(env, et, ExecIndices, Trunc[u32](Cast[u64](i)), et.Load(&*env.vs, ExecPair)) {
                return false
            }
        }
    }

    if has_groups {
        if !PopulateNamedGroups(env, et, parsed.named_groups, caps, ExecIndicesGroups, ExecIndices) {
            return false
        }
    }

    groups_atom := env.s.InternBytes(env.atoms, "groups".AsBytes()) else {
        _ = runtime.InternalIn(env)
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, et.Load(&*env.vs, ExecIndices), groups_atom, et.Load(&*env.vs, ExecIndicesGroups)))
}

/// Populates `groups_slot` from `src_array_slot` once per unique group name in left-to-right order, selecting the
/// participating alternative when duplicate group names appear.
PopulateNamedGroups(
    env: mut runtime.Env,
    et: &runtime.Temps,
    named_groups: []regexp.NamedGroup,
    caps: []u32,
    groups_slot: u64,
    src_array_slot: u64,
): bool {
    for k in 0..named_groups.Len() {
        name := named_groups[k].name
        // Skip duplicates already emitted at their first occurrence.
        var seen := false
        for prev in 0..k {
            if named_groups[prev].name == name {
                seen = true
                break
            }
        }
        if seen {
            continue
        }
        // Find the first capturing group with `name` that participated in the match.
        var win_idx: ?u32 = none
        for j in k..named_groups.Len() {
            if named_groups[j].name == name {
                gi := named_groups[j].index
                if caps[2 * Cast[int](gi)] != regex.NoPos {
                    win_idx = some(gi)
                    break
                }
            }
        }
        name_atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
            _ = runtime.InternalIn(env)
            return false
        }
        win_val := if idx := win_idx { runtime.ItemIn(env, et, src_array_slot, idx) } else { word.Undefined }
        if word.IsSentinel(runtime.GenericDefineNamed(env, et.Load(&*env.vs, groups_slot), name_atom, win_val)) {
            return false
        }
    }
    return true
}
