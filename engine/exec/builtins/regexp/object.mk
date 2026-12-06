// Why: Defines the `InstanceRegExp` object layout, flag bitmasks, validation helpers, and pattern source escaping.
// What: `FlagHasIndices`..`FlagInitialized`, `RegExpRef`, `ThisRegExp`, `NotARegExp`, `OriginalSource`, `FlagsMask`, `IsInitialized`, `MaskOfFlags`, `ToRegexFlags`, `FormatCanonicalFlags`, `SetRegExpSlots`, `RegExpAlloc`, and `EscapeRegExpPattern`.
// How: Maps ECMA-262 22.2.6 internal slots onto `cell.InstanceRegExp` internal words (`OffOriginalSource`, `OffFlags`, `OffReserved`) and inline `lastIndex` slot 0.

import builtins.object
import oct_front.prism.regexp
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm
import runtime

// RegExp objects (ECMA-262 22.2.6): a cell of instance type `cell.InstanceRegExp` (cell.mk: 3 internal words —
// word 0 FieldKindValue, words 1 and 2 FieldKindRaw; 4 inline slots, slot 0 reserved for `lastIndex`).
// - word 0 (`OffOriginalSource`): [[OriginalSource]] as a String word (`undefined` between RegExpAlloc and
//   RegExpInitialize).
// - word 1 (`OffFlags`): bitmask of the eight flags `dgimsuvy` (`Flag*` bits 0..7) and `FlagInitialized` (bit 8).
// - word 2 (`OffReserved`): 0 (reserved for future compiled-pattern / regex JIT id).

/// Byte offset of [[OriginalSource]], internal word 0 (FieldKindValue).
const OffOriginalSource: u64 = cage.ObjectHeaderBytes
/// Byte offset of the raw flags/state word, internal word 1 (FieldKindRaw).
const OffFlags: u64 = cage.ObjectHeaderBytes +% 8
/// Byte offset of the reserved raw word, internal word 2 (FieldKindRaw).
const OffReserved: u64 = cage.ObjectHeaderBytes +% 16

/// Number of fixed internal words on `InstanceRegExp` (cell.mk).
const RegExpInternalWords: u32 = 3
/// Inline property slots on a fresh RegExp: slot 0 for `lastIndex` plus 3 spare slots for expandos.
const RegExpInlineSlots: u8 = 4

/// Bitmask bits stored in `OffFlags`.
export const FlagHasIndices: u64 = 1 << 0
/// Global flag `g`.
export const FlagGlobal: u64 = 1 << 1
/// IgnoreCase flag `i`.
export const FlagIgnoreCase: u64 = 1 << 2
/// Multiline flag `m`.
export const FlagMultiline: u64 = 1 << 3
/// DotAll flag `s`.
export const FlagDotAll: u64 = 1 << 4
/// Unicode flag `u`.
export const FlagUnicode: u64 = 1 << 5
/// UnicodeSets flag `v`.
export const FlagUnicodeSets: u64 = 1 << 6
/// Sticky flag `y`.
export const FlagSticky: u64 = 1 << 7
/// Set once RegExpInitialize has populated [[OriginalSource]] and [[OriginalFlags]].
export const FlagInitialized: u64 = 1 << 8

/// Canonical flag characters in ECMA-262 order (`dgimsuvy`), matching bit positions 0..7.
const CanonicalFlagBytes: [8]u8 = [0x64, 0x67, 0x69, 0x6D, 0x73, 0x75, 0x76, 0x79]
const CanonicalFlagBits: [8]u64 = [
    FlagHasIndices,
    FlagGlobal,
    FlagIgnoreCase,
    FlagMultiline,
    FlagDotAll,
    FlagUnicode,
    FlagUnicodeSets,
    FlagSticky,
]

/// A validated `InstanceRegExp` cell: its cage index and cell byte size.
export struct RegExpRef {
    /// Cage index of the RegExp object.
    export idx: u32
    /// Total cell size in bytes.
    export size: u64
}

/// RequireInternalSlot(this, [[RegExpMatcher]]) (ECMA-262 10.1.15): the RegExpRef `v` names, or none when `v` is not
/// a RegExp object.
export ThisRegExp(env: mut runtime.Env, v: word.Value): ?RegExpRef {
    if !word.IsObject(v) {
        return none
    }
    idx := word.RefIndex(v)
    var h := runtime.HeapOf(mut *env.s)
    rec := env.ss.GetShape(h.ShapeId(idx))
    if rec.instance_type != cell.InstanceRegExp {
        return none
    }
    return some(RegExpRef(idx: idx, size: cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))))
}

/// Throws a TypeError for a RegExp method/getter called on a non-RegExp receiver.
export NotARegExp(env: mut runtime.Env): word.Value {
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method RegExp.prototype called on incompatible receiver")
}

/// Reads [[OriginalSource]] of RegExp `r`.
export OriginalSource(env: mut runtime.Env, r: RegExpRef): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    return h.LoadValue(r.idx, r.size, OffOriginalSource)
}

/// Reads the raw flags/state word of RegExp `r`.
export FlagsMask(env: mut runtime.Env, r: RegExpRef): u64 {
    var h := runtime.HeapOf(mut *env.s)
    return h.LoadValue(r.idx, r.size, OffFlags)
}

/// True when `r` has completed RegExpInitialize.
export IsInitialized(env: mut runtime.Env, r: RegExpRef): bool {
    return (FlagsMask(env, r) & FlagInitialized) != 0
}

/// Converts a `regexp.RegexFlags` struct to the packed bitmask (with `FlagInitialized` set when `initialized`).
export MaskOfFlags(f: regexp.RegexFlags, initialized: bool): u64 {
    var mask: u64 = if initialized { FlagInitialized } else { 0 }
    if f.has_indices {
        mask = mask | FlagHasIndices
    }
    if f.global {
        mask = mask | FlagGlobal
    }
    if f.ignore_case {
        mask = mask | FlagIgnoreCase
    }
    if f.multiline {
        mask = mask | FlagMultiline
    }
    if f.dot_all {
        mask = mask | FlagDotAll
    }
    if f.unicode {
        mask = mask | FlagUnicode
    }
    if f.unicode_sets {
        mask = mask | FlagUnicodeSets
    }
    if f.sticky {
        mask = mask | FlagSticky
    }
    return mask
}

/// Decodes a packed flags bitmask into `regexp.RegexFlags`.
export ToRegexFlags(mask: u64): regexp.RegexFlags {
    return regexp.RegexFlags(
        has_indices: (mask & FlagHasIndices) != 0,
        global: (mask & FlagGlobal) != 0,
        ignore_case: (mask & FlagIgnoreCase) != 0,
        multiline: (mask & FlagMultiline) != 0,
        dot_all: (mask & FlagDotAll) != 0,
        unicode: (mask & FlagUnicode) != 0,
        unicode_sets: (mask & FlagUnicodeSets) != 0,
        sticky: (mask & FlagSticky) != 0,
    )
}

/// Formats `mask` into canonical flag order `dgimsuvy` as an interned String, or a sentinel.
export FormatCanonicalFlags(env: mut runtime.Env, mask: u64): word.Value {
    var buf: [8]u8 = [0; 8]
    var n := 0
    for i in 0..8 {
        if (mask & CanonicalFlagBits[i]) != 0 {
            buf[n] = CanonicalFlagBytes[i]
            n += 1
        }
    }
    atom := env.s.InternBytes(env.atoms, buf[0..n]) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeStringUnchecked(atom)
}

/// Writes [[OriginalSource]] (from `t` at `src_slot`, barriered store) and the raw flags word on RegExp `r`.
/// Reads `src_slot` after taking `HeapOf` so no raw value word crosses the heap borrow.
export SetRegExpSlots(env: mut runtime.Env, r: RegExpRef, t: &runtime.Temps, src_slot: u64, mask: u64): bool {
    var h := runtime.HeapOf(mut *env.s)
    src := t.Load(&*env.vs, src_slot)
    if !h.StoreValue(r.idx, r.size, OffOriginalSource, src) {
        return false
    }
    return h.StoreRaw64(r.idx, r.size, OffFlags, mask)
}

// ECMA-262 22.2.3.2 RegExpAlloc (sec-regexpalloc)
/// Allocates a new uninitialized RegExp object whose [[Prototype]] comes from `new_target` (or `%RegExp.prototype%`
/// when `new_target` is `undefined` or its `prototype` is not an Object), with `lastIndex` defined as writable,
/// non-enumerable, non-configurable (`+0` initial value).
export RegExpAlloc(env: mut runtime.Env, new_target: word.Value): word.Value {
    var proto := word.Undefined
    if word.IsObject(new_target) {
        // 1. Let obj be ? OrdinaryCreateFromConstructor(newTarget, "%RegExp.prototype%", « [[OriginalSource]],
        //    [[OriginalFlags]], [[RegExpMatcher]] »).
        // 10.1.14 GetPrototypeFromConstructor step 3: Let proto be ? Get(constructor, "prototype").
        proto = runtime.GenericGetNamed(env, new_target, env.names.prototype)
        if word.IsSentinel(proto) {
            return proto
        }
    }
    return AllocRegExpWithProto(env, proto)
}

/// Allocates an uninitialized RegExp cell with `%RegExp.prototype%` when `proto` is not an Object or equals
/// `%RegExp.prototype%`, else with object `proto` as its `[[Prototype]]`.
AllocRegExpWithProto(env: mut runtime.Env, proto: word.Value): word.Value {
    // Root `proto` across InternBytes("lastIndex"), which takes `mut *env.s`.
    t := runtime.ReserveTopWith(env, [proto][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    last_index_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    p := t.Load(&*env.vs, 0)
    return AllocRegExpIn(env, p, last_index_atom) else {
        runtime.InternalIn(env)
    }
}

AllocRegExpIn(env: mut runtime.Env, proto: word.Value, last_index_atom: u32): vm.Error!word.Value {
    var key := realm.EncodeIntrinsicProto(realm.IntrinsicId.RegExpProto)
    var owner: u32 = 0
    if word.IsObject(proto) && proto != env.realm.GetIntrinsic(realm.IntrinsicId.RegExpProto) {
        info := try runtime.PrototypeKey(mut runtime.HeapOf(mut *env.s), env.ss, word.RefIndex(proto))
        key = info.key
        if info.private {
            owner = env.realm.AgentId()
        }
    }
    root := try env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceRegExp, key, RegExpInlineSlots, Trunc[u8](RegExpInternalWords), env.realm.Subspace(), owner))
    // 2. Perform ! DefinePropertyOrThrow(obj, "lastIndex", PropertyDescriptor { [[Writable]]: true,
    //    [[Enumerable]]: false, [[Configurable]]: false }).
    sid := try env.ss.Transition(env.agent, root, trusted.ShapeEdge(kind: shape.EdgeAddData, attrs: shape.AttrWritable, key: u64(last_index_atom)), owner != 0)
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..])
    if !h.InitValue(o.idx, o.size, OffOriginalSource, word.Undefined) || !h.StoreRaw64(o.idx, o.size, OffFlags, 0) || !h.StoreRaw64(o.idx, o.size, OffReserved, 0) {
        fail vm.RangeError
    }
    if !h.InitValue(o.idx, o.size, cell.InlineSlotOffset(RegExpInternalWords, 0), word.BoxInt32(0)) {
        fail vm.RangeError
    }
    // 3. Return obj.
    return word.EncodeObject(o.idx) else {
        fail vm.RangeError
    }
}

// ECMA-262 22.2.6.13.1 EscapeRegExpPattern (sec-escaperegexppattern)
/// Escapes `src` (a String word) so `/result/` is a valid RegularExpressionLiteral with equivalent semantics.
/// Returns `"(?:)"` for the empty string.
export EscapeRegExpPattern(env: mut runtime.Env, src: word.Value): word.Value {
    if !word.IsString(src) {
        return object.AtomString(env, "(?:)")
    }
    if env.s.Cells().Units(word.RefIndex(src)) == 0 {
        return object.AtomString(env, "(?:)")
    }
    t := runtime.ReserveTopWith(env, [src][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return EscapeRooted(env, &t)
}

EscapeRooted(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    flat := env.s.Flattened(word.RefIndex(t.Load(&*env.vs, 0))) else {
        return runtime.InternalIn(env)
    }
    cl := env.s.Cells()
    span := cl.SpanIn(flat) else {
        return runtime.InternalIn(env)
    }
    b := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    if !NeedsEscape(b) {
        return t.Load(&*env.vs, 0)
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var out := List[u8].New(&sc)
    BuildEscaped(b, mut out) else {
        return runtime.InternalIn(env)
    }
    return object.NewString(env, out.Items())
}

/// True when `b` contains `/`, `\n`, `\r`, U+2028, or U+2029.
NeedsEscape(b: []u8): bool {
    for i in 0..b.Len() {
        c := b[i]
        if c == 0x2F || c == 0x0A || c == 0x0D {
            return true
        }
        if c == 0xE2 && i + 2 < b.Len() && b[i + 1] == 0x80 && (b[i + 2] == 0xA8 || b[i + 2] == 0xA9) {
            return true
        }
    }
    return false
}

/// Appends slice `s` into `out`.
PushBytes(out: mut List[u8], s: []u8): OutOfMemory!void {
    for x in s {
        try out.Push(x)
    }
}

/// Escapes unescaped `/` and all unescaped/escaped line terminators from canonical WTF-8 bytes `b` into `out`.
BuildEscaped(b: []u8, out: mut List[u8]): OutOfMemory!void {
    var escaped := false
    var i := 0
    for i < b.Len() {
        c := b[i]
        if escaped {
            escaped = false
            if c == 0x0A {
                try out.Push(0x6E)
                i += 1
                continue
            }
            if c == 0x0D {
                try out.Push(0x72)
                i += 1
                continue
            }
            if c == 0xE2 && i + 2 < b.Len() && b[i + 1] == 0x80 && (b[i + 2] == 0xA8 || b[i + 2] == 0xA9) {
                try PushBytes(out, if b[i + 2] == 0xA8 { "u2028".AsBytes() } else { "u2029".AsBytes() })
                i += 3
                continue
            }
            n := Cast[int](string.SeqLen(c))
            end := if i + n <= b.Len() { i + n } else { b.Len() }
            try PushBytes(out, b[i..end])
            i = end
            continue
        }
        if c == 0x5C {
            escaped = true
            try out.Push(0x5C)
            i += 1
            continue
        }
        if c == 0x2F {
            try out.Push(0x5C)
            try out.Push(0x2F)
            i += 1
            continue
        }
        if c == 0x0A {
            try PushBytes(out, "\\n".AsBytes())
            i += 1
            continue
        }
        if c == 0x0D {
            try PushBytes(out, "\\r".AsBytes())
            i += 1
            continue
        }
        if c == 0xE2 && i + 2 < b.Len() && b[i + 1] == 0x80 && (b[i + 2] == 0xA8 || b[i + 2] == 0xA9) {
            try PushBytes(out, if b[i + 2] == 0xA8 { "\\u2028".AsBytes() } else { "\\u2029".AsBytes() })
            i += 3
            continue
        }
        n := Cast[int](string.SeqLen(c))
        end := if i + n <= b.Len() { i + n } else { b.Len() }
        try PushBytes(out, b[i..end])
        i = end
    }
}
