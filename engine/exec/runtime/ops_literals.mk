// Why: literal array/object/RegExp creation, spread arguments, home-object wiring, and
// per-agent internal caches require heap allocations and rooting across GC safepoints.
// What: GetInternalRegistry, InternalRegGetBytes, InternalRegSetBytes,
// SetClosureHomeObject, CreateIterResultObject, and ReadSpreadArgs.
// How: pins one InstanceGenerator holder cell in JobQueue for internal runtime registries
// and roots all intermediate objects and spread elements in Temps.

import oct_base.bits
import oct_front.lumen
import oct_heap.cage
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.value

/// Magic marker in word 0 of the single agent-private `InstanceGenerator` holder cell pinned in `JobQueue`
/// that keeps per-realm / per-agent internal runtime caches (template sites, generator prototypes, modules)
/// strongly GC-traced without altering `Env` or `JobQueue` struct layouts.
const MagicInternalReg: u64 = 0x4F43_5247_0000_0000

/// RegExp cell layout constants (must match `builtins/regexp/object.mk`).
const ReOffOriginalSource: u64 = cage.ObjectHeaderBytes
const ReOffFlags: u64 = cage.ObjectHeaderBytes +% 8
const ReOffReserved: u64 = cage.ObjectHeaderBytes +% 16
const ReInternalWords: u32 = 3
const ReInlineSlots: u8 = 4
const ReFlagInitialized: u64 = 1 << 8

/// InternalGenerator cell offsets (`cell.mk`: word 0 raw, word 1 value, word 2 ref_lo).
const GenOffMagic: u64 = cage.ObjectHeaderBytes
const GenOffVal: u64 = cage.ObjectHeaderBytes +% 8
const GenOffRef: u64 = cage.ObjectHeaderBytes +% 16
const GenInternalWords: u32 = 3

/// Formats unsigned decimal integer `v` into `out` (appending ASCII digits).
AppendDecimalU64(out: mut List[u8], v: u64): OutOfMemory!void {
    if v == 0 {
        try out.Push(b'0')
        return
    }
    var buf: [24]u8 = [0; 24]
    var n := 0
    var cur := v
    for cur > 0 {
        buf[n] = Trunc[u8](cur % 10) +% b'0'
        n += 1
        cur = cur / 10
    }
    var i := n
    for i > 0 {
        i -= 1
        try out.Push(buf[i])
    }
}

/// Returns the agent's internal GC-rooted null-prototype dictionary object (lazily created and pinned once in
/// `env.jobs.pinned_roots`), or a sentinel on allocation failure.
export GetInternalRegistry(env: mut Env): word.Value {
    gen_sz := cell.ObjectCellSize(GenInternalWords, 0)
    // revalidate the cached holder pin before falling back to the scan below.
    if pin := env.jobs.CachedInternalRegPin() {
        w := GetPinnedJobRoot(&*env, pin)
        if word.IsObject(w) {
            idx := word.RefIndex(w)
            if LookShape(&*env, idx).instance_type == cell.InstanceGenerator && env.s.bt.CellLoadValue(env.s.c, idx, gen_sz, GenOffMagic) == MagicInternalReg {
                return env.s.bt.CellLoadValue(env.s.c, idx, gen_sz, GenOffVal)
            }
        }
    }
    // Scan existing pinned roots for the single `MagicInternalReg` holder cell.
    pinned := env.jobs.pinned_roots.Items()
    for i in 0..pinned.Len() {
        w := pinned[i]
        if !word.IsObject(w) {
            continue
        }
        idx := word.RefIndex(w)
        if LookShape(&*env, idx).instance_type != cell.InstanceGenerator {
            continue
        }
        magic := env.s.bt.CellLoadValue(env.s.c, idx, gen_sz, GenOffMagic)
        if magic == MagicInternalReg {
            env.jobs.CacheInternalRegPin(Trunc[u32](i))
            return env.s.bt.CellLoadValue(env.s.c, idx, gen_sz, GenOffVal)
        }
    }
    // Allocate backing null-proto ordinary object, then wrap it in a tagged `InstanceGenerator` holder cell.
    t := ReserveTop(env, 2) else {
        return word.Exc
    }
    defer Release(env, t)
    reg := NewOrdinaryObjectWithNull(env, word.Null, realm.IntrinsicId.ObjectProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 0, reg)
    root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceGenerator, word.Null, 0, Trunc[u8](GenInternalWords), env.realm.Subspace(), 0)) else err {
        return Fault(env, err)
    }
    rec := env.ss.GetShape(root)
    var h := HeapOf(mut *env.s)
    holder := closure.NewObjectCell(mut h, root, &rec, elements.KindPackedInt32, &closure.NoSlots) else err {
        return Fault(env, err)
    }
    if !h.StoreRaw64(holder.idx, holder.size, GenOffMagic, MagicInternalReg) || !h.InitValue(holder.idx, holder.size, GenOffVal, t.Load(&*env.vs, 0)) || !h.StoreRaw64(holder.idx, holder.size, GenOffRef, 0) {
        return InternalIn(env)
    }
    t.Store(mut *env.vs, 1, word.EncodeObjectUnchecked(holder.idx))
    holder_pin := PinJobRoot(env, t.Load(&*env.vs, 1)) else {
        return Fault(env, OutOfMemory)
    }
    env.jobs.CacheInternalRegPin(holder_pin)
    return t.Load(&*env.vs, 0)
}

/// Reads an entry by ASCII key bytes from the internal registry (`word.Undefined` when absent).
export InternalRegGetBytes(env: mut Env, key_bytes: []u8): word.Value {
    reg := GetInternalRegistry(env)
    if word.IsSentinel(reg) {
        return reg
    }
    t := ReserveTopWith(env, &[reg]) else {
        return word.Exc
    }
    defer Release(env, t)
    atom := env.s.InternBytes(env.atoms, key_bytes) else {
        return Fault(env, OutOfMemory)
    }
    return GenericGetNamed(env, t.Load(&*env.vs, 0), atom)
}

/// Stores `val` under ASCII key bytes in the internal registry.
export InternalRegSetBytes(env: mut Env, key_bytes: []u8, val: word.Value): word.Value {
    t := ReserveTopWith(env, &[val, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    reg := GetInternalRegistry(env)
    if word.IsSentinel(reg) {
        return reg
    }
    t.Store(mut *env.vs, 1, reg)
    atom := env.s.InternBytes(env.atoms, key_bytes) else {
        return Fault(env, OutOfMemory)
    }
    return GenericDefineNamed(env, t.Load(&*env.vs, 1), atom, t.Load(&*env.vs, 0))
}

/// Sets `[[HomeObject]]` on function object `fn_val` to `home_val` (ECMA-262 15.4.5 MakeMethod).
export SetClosureHomeObject(env: mut Env, fn_val: word.Value, home_val: word.Value) {
    if !word.IsObject(fn_val) || (home_val != word.Undefined && !word.IsObject(home_val)) {
        return
    }
    init_h := [fn_val, home_val]
    t := ReserveTopWith(env, &init_h) else {
        return
    }
    defer Release(env, t)
    f_idx := word.RefIndex(t.Load(&*env.vs, 0))
    rec := LookShape(&*env, f_idx)
    if !IsFunctionInstanceType(rec.instance_type) {
        return
    }
    sz := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    var h := HeapOf(mut *env.s)
    _ = closure.SetHomeObject(mut h, word.RefIndex(t.Load(&*env.vs, 0)), sz, t.Load(&*env.vs, 1))
}

/// True when instance type `t` is any JS function cell carrying a `[[HomeObject]]` slot.
IsFunctionInstanceType(t: u16): bool {
    return t == cell.InstanceFunction || t == cell.InstanceArrowFunction || t == cell.InstanceMethodFunction || t == cell.InstanceClassConstructor || t == cell.InstanceGeneratorFunction || t == cell.InstanceAsyncFunction || t == cell.InstanceAsyncGeneratorFunction
}

// CreateIterResultObject (7.4.8): creates an ordinary `{ value, done }` iterator result object, or a sentinel.
/// Creates an ordinary `{ value, done }` iterator result object, or a sentinel.
export CreateIterResultObject(env: mut Env, val: word.Value, done: bool): word.Value {
    t := ReserveTopWith(env, &[val, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    obj := NewOrdinaryObject(env, word.Undefined, realm.IntrinsicId.ObjectProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 1, obj)
    val_atom := env.s.InternBytes(env.atoms, "value".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    done_atom := env.s.InternBytes(env.atoms, "done".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    r1 := GenericDefineNamed(env, t.Load(&*env.vs, 1), val_atom, t.Load(&*env.vs, 0))
    if word.IsSentinel(r1) {
        return r1
    }
    r2 := GenericDefineNamed(env, t.Load(&*env.vs, 1), done_atom, word.BoxBool(done))
    if word.IsSentinel(r2) {
        return r2
    }
    return t.Load(&*env.vs, 1)
}

/// Freezes an Array or Object in place (ECMA-262 7.3.15 SetIntegrityLevel(O, frozen)): marks every own
/// property non-configurable and (if data) non-writable, marks Array `length` non-writable, and prevents extensions.
FreezeObjectIn(env: mut Env, t: &Temps, obj_slot: u64): word.Value {
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    var idxs := List[u32].New(&sc)
    var names := List[word.Value].New(&sc)
    defer {
        _ = idxs.Done()
        _ = names.Done()
    }
    ks := OwnPropertyKeysStatus(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), mut idxs, mut names)
    if word.IsSentinel(ks) {
        return ks
    }
    // Root all string/symbol keys in a temporary JS array so moving GC during DefineOwnProperty cannot stale them.
    key_arr := NewArrayIn(env)
    if word.IsSentinel(key_arr) {
        return key_arr
    }
    kt := ReserveTopWith(env, &[key_arr]) else {
        return word.Exc
    }
    defer Release(env, kt)
    var ni: u32 = 0
    for kw in names.Items() {
        _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(kt.Load(&*env.vs, 0)), ni, kw, true) else err {
            return Fault(env, err)
        }
        ni = ni +% 1
    }
    freeze_data := PropertyDescriptor(present: DescWritable | DescConfigurable, attrs: 0, value: word.Undefined, get: word.Undefined, set: word.Undefined)
    freeze_acc := PropertyDescriptor(present: DescConfigurable, attrs: 0, value: word.Undefined, get: word.Undefined, set: word.Undefined)
    // Freeze indexed elements first.
    for idx in idxs.Items() {
        own := GetOwnPropertyStatus(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), prop.PropertyKey.Index(i: idx))
        if own.outcome == ProxyOwnOutcome.Exc {
            return word.Exc
        }
        if own.outcome == ProxyOwnOutcome.Term {
            return word.Term
        }
        if own.outcome != ProxyOwnOutcome.Found {
            continue
        }
        d := if (own.desc.present & (DescGet | DescSet)) != 0 { &freeze_acc } else { &freeze_data }
        r := DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), prop.PropertyKey.Index(i: idx), d)
        if word.IsSentinel(r) {
            return r
        }
    }
    // Freeze named/symbol properties.
    var j: u32 = 0
    for j < ni {
        var h_el := HeapOf(mut *env.s)
        kw := elements.GetElement(&h_el, word.RefIndex(kt.Load(&*env.vs, 0)), j) else {
            word.Undefined
        }
        k1 := KeyOf(env, kw) else err {
            return Fault(env, err)
        }
        own := GetOwnPropertyStatus(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), k1)
        if own.outcome == ProxyOwnOutcome.Exc {
            return word.Exc
        }
        if own.outcome == ProxyOwnOutcome.Term {
            return word.Term
        }
        if own.outcome != ProxyOwnOutcome.Found {
            j = j +% 1
            continue
        }
        d := if (own.desc.present & (DescGet | DescSet)) != 0 { &freeze_acc } else { &freeze_data }
        var h_el2 := HeapOf(mut *env.s)
        kw2 := elements.GetElement(&h_el2, word.RefIndex(kt.Load(&*env.vs, 0)), j) else {
            word.Undefined
        }
        k2 := KeyOf(env, kw2) else err {
            return Fault(env, err)
        }
        r := DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), k2, d)
        if word.IsSentinel(r) {
            return r
        }
        j = j +% 1
    }
    return PreventExtensions(env, word.RefIndex(t.Load(&*env.vs, obj_slot)))
}

// Reads `(u32_a, blob_copy)` of a constant entry matching `tag` from the frame at `fp`.
CopyConstEntryFromFrame(env: &Env, fp: u64, const_idx: u32, tag: lumen.ConstTag, sc: &Arena): ?(a: u32, blob: []u8) from sc {
    img := FrameImage(&*env.code, &*env.vs, fp) else {
        return none
    }
    bytes := img.Bytes()
    consts := RayRt.Consts(bytes)
    at := lumen.ImageConstBytes * Cast[int](const_idx)
    if at < 0 || at + lumen.ImageConstBytes > consts.Len() || consts[at + 28] != lumen.ConstTagToU8(tag) {
        return none
    }
    u32_a := bits.ReadU32LE(consts, at + 12) else {
        return none
    }
    sec := bits.ReadU32LE(bytes, lumen.ImageDirOffset + 8 * lumen.ImageSecBlob) else {
        return none
    }
    off := bits.ReadU32LE(consts, at + 20) else {
        return none
    }
    len := bits.ReadU32LE(consts, at + 24) else {
        return none
    }
    start := Cast[int](sec) + Cast[int](off)
    end := start + Cast[int](len)
    if start < Cast[int](sec) || end < start || end > bytes.Len() {
        return none
    }
    n := end - start
    out := sc.Slice[u8](n) else {
        return none
    }
    for i in 0..n {
        out[i] = bytes[start + i]
    }
    return some((a: u32_a, blob: out[..]))
}

// ECMA-262 13.2.7.3 RegularExpressionLiteral Evaluation (`Op.NewRegExp d, k`).
/// Constructs a fresh `InstanceRegExp` matching `builtins/regexp/object.mk` from `ConstTag.RegExp` constant `k`.
NewRegExpAt(env: mut Env, fp: u64, const_idx: u32): word.Value {
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    entry := CopyConstEntryFromFrame(&*env, fp, const_idx, lumen.ConstTag.RegExp, &sc) else {
        return InternalIn(env)
    }
    flags_mask := (u64(entry.a) & 0xFF) | ReFlagInitialized
    t := ReserveTop(env, 1) else {
        return word.Exc
    }
    defer Release(env, t)
    // Materialize [[OriginalSource]] string cell (empty pattern stays "", escaped to "(?:)" by .source getter).
    src_atom := env.s.InternBytes(env.atoms, entry.blob) else {
        return Fault(env, OutOfMemory)
    }
    t.Store(mut *env.vs, 0, word.EncodeStringUnchecked(src_atom))
    last_index_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    root := env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceRegExp, realm.EncodeIntrinsicProto(realm.IntrinsicId.RegExpProto), ReInlineSlots, Trunc[u8](ReInternalWords), env.realm.Subspace(), 0)) else err {
        return Fault(env, err)
    }
    sid := env.ss.Transition(env.agent, root, trusted.ShapeEdge(kind: shape.EdgeAddData, attrs: shape.AttrWritable, key: u64(last_index_atom)), false) else err {
        return Fault(env, err)
    }
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else err {
        return Fault(env, err)
    }
    if !h.InitValue(o.idx, o.size, ReOffOriginalSource, t.Load(&*env.vs, 0)) || !h.StoreRaw64(o.idx, o.size, ReOffFlags, flags_mask) || !h.StoreRaw64(o.idx, o.size, ReOffReserved, 0) {
        return InternalIn(env)
    }
    if !h.InitValue(o.idx, o.size, cell.InlineSlotOffset(ReInternalWords, 0), word.BoxInt32(0)) {
        return InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o.idx)
}

// ECMA-262 13.2.4 Array Literal (`Op.NewArray d, k, f`).
NewArrayAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    _ = fp
    _ = x
    return NewArrayIn(env)
}

// ECMA-262 13.2.8.4 GetTemplateObject (`Op.GetTemplateObject d, k`).
/// Decodes `ConstTag.Template` constant `k`, caches per `(realm_id, fn_index, site_id)` in `InternalRegistry`,
/// and returns the frozen template array with its frozen non-enumerable `.raw` array.
GetTemplateObjectAt(env: mut Env, fp: u64, const_idx: u32): word.Value {
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    entry := CopyConstEntryFromFrame(&*env, fp, const_idx, lumen.ConstTag.Template, &sc) else {
        return InternalIn(env)
    }
    fn_index := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    var key_buf := List[u8].New(&sc)
    defer {
        _ = key_buf.Done()
    }
    for b in "__tpl_".AsBytes() {
        key_buf.Push(b) else {
            return Fault(env, OutOfMemory)
        }
    }
    AppendDecimalU64(mut key_buf, u64(env.realm.Id())) else {
        return Fault(env, OutOfMemory)
    }
    key_buf.Push(b'_') else {
        return Fault(env, OutOfMemory)
    }
    AppendDecimalU64(mut key_buf, u64(fn_index)) else {
        return Fault(env, OutOfMemory)
    }
    key_buf.Push(b'_') else {
        return Fault(env, OutOfMemory)
    }
    AppendDecimalU64(mut key_buf, u64(entry.a)) else {
        return Fault(env, OutOfMemory)
    }
    cached := InternalRegGetBytes(env, key_buf.Items())
    if word.IsSentinel(cached) {
        return cached
    }
    if word.IsObject(cached) {
        return cached
    }
    // Decode blob: u32 count, then count * (u32 raw_len, raw_bytes, u8 has_cooked, [u32 cooked_len, cooked_bytes]).
    blob := entry.blob
    count := bits.ReadU32LE(blob, 0) else {
        return InternalIn(env)
    }
    t := ReserveTop(env, 3) else {
        return word.Exc
    }
    defer Release(env, t)
    tpl := NewArrayIn(env)
    if word.IsSentinel(tpl) {
        return tpl
    }
    t.Store(mut *env.vs, 0, tpl)
    raw := NewArrayIn(env)
    if word.IsSentinel(raw) {
        return raw
    }
    t.Store(mut *env.vs, 1, raw)
    var pos := 4
    var i: u32 = 0
    for i < count {
        raw_len := bits.ReadU32LE(blob, pos) else {
            return InternalIn(env)
        }
        pos += 4
        r_end := pos + Cast[int](raw_len)
        if r_end < pos || r_end > blob.Len() {
            return InternalIn(env)
        }
        raw_atom := env.s.InternBytes(env.atoms, blob[pos..r_end]) else {
            return Fault(env, OutOfMemory)
        }
        pos = r_end
        if pos >= blob.Len() {
            return InternalIn(env)
        }
        has_cooked := blob[pos]
        pos += 1
        var cooked_val := word.Undefined
        if has_cooked != 0 {
            cooked_len := bits.ReadU32LE(blob, pos) else {
                return InternalIn(env)
            }
            pos += 4
            c_end := pos + Cast[int](cooked_len)
            if c_end < pos || c_end > blob.Len() {
                return InternalIn(env)
            }
            cooked_atom := env.s.InternBytes(env.atoms, blob[pos..c_end]) else {
                return Fault(env, OutOfMemory)
            }
            pos = c_end
            cooked_val = word.EncodeStringUnchecked(cooked_atom)
        }
        t.Store(mut *env.vs, 2, cooked_val)
        _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 1)), i, word.EncodeStringUnchecked(raw_atom), true) else err {
            return Fault(env, err)
        }
        _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 0)), i, t.Load(&*env.vs, 2), true) else err {
            return Fault(env, err)
        }
        i = i +% 1
    }
    // 10. Perform ! SetIntegrityLevel(rawObj, frozen).
    fr_raw := FreezeObjectIn(env, &t, 1)
    if word.IsSentinel(fr_raw) {
        return fr_raw
    }
    // 11. Perform ! DefinePropertyOrThrow(template, "raw", { [[Value]]: rawObj, [[Writable]]: false, [[Enumerable]]: false, [[Configurable]]: false }).
    raw_key_atom := env.s.InternBytes(env.atoms, "raw".AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    raw_desc := PropertyDescriptor(present: DescValue | DescWritable | DescEnumerable | DescConfigurable, attrs: 0, value: t.Load(&*env.vs, 1), get: word.Undefined, set: word.Undefined)
    def_raw := DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), prop.AtomPropertyKey(env.s.Cells(), raw_key_atom), &raw_desc)
    if word.IsSentinel(def_raw) {
        return def_raw
    }
    // 12. Perform ! SetIntegrityLevel(template, frozen).
    fr_tpl := FreezeObjectIn(env, &t, 0)
    if word.IsSentinel(fr_tpl) {
        return fr_tpl
    }
    // 13. Cache in realm template map.
    stored := InternalRegSetBytes(env, key_buf.Items(), t.Load(&*env.vs, 0))
    if word.IsSentinel(stored) {
        return stored
    }
    return t.Load(&*env.vs, 0)
}

// ECMA-262 13.2.4.1 SpreadElement ArrayAccumulation (`Op.SpreadInto d, s, f`).
/// Iterates `s` via `GetIterator` + `IteratorStepValue` and appends each yielded value to Array `d`,
/// returning `d` (which `Perform` writes back to operand 0).
SpreadIntoAt(env: mut Env, fp: u64, d_reg: u32, s_reg: u32): word.Value {
    d_val := env.vs.ReadReg(fp, d_reg)
    if !word.IsObject(d_val) {
        return InternalIn(env)
    }
    s_val := env.vs.ReadReg(fp, s_reg)
    // Temps: 0=arr, 1=src, 2=iter, 3=next, 4=val, 5=scratch.
    t := ReserveTopWith(env, &[d_val, s_val, word.Undefined, word.Undefined, word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    got := GetIterator(env, &t, 1, 2, 3, 5)
    if word.IsSentinel(got) {
        return got
    }
    for {
        step := IteratorStepValue(env, &t, 2, 3, 4, 5)
        match step {
            IterStep.Done { return t.Load(&*env.vs, 0) }
            IterStep.Throw { return word.Exc }
            IterStep.Term { return word.Term }
            IterStep.Value {
                var h_len := HeapOf(mut *env.s)
                len := elements.ArrayLength(&h_len, word.RefIndex(t.Load(&*env.vs, 0)))
                if len == 0xFFFF_FFFF {
                    return IfAbruptCloseIterator(env, &t, 2, 5, 4, ThrowIn(env, ErrorKind.RangeError, "Invalid array length"))
                }
                _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 0)), len, t.Load(&*env.vs, 4), true) else err {
                    return IfAbruptCloseIterator(env, &t, 2, 5, 4, Fault(env, err))
                }
            }
        }
    }
}

// ECMA-262 7.3.23 CopyDataProperties (`Op.CopyDataProps d, s, excl`).
/// Copies own enumerable properties of `source` into `target`, skipping keys in `excl` (`RegRun`), and returns `target`.
CopyDataPropsAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    target := In(&*env, fp, x, 0)
    if !word.IsObject(target) {
        return InternalIn(env)
    }
    source := In(&*env, fp, x, 1)
    if word.IsUndefinedOrNull(source) {
        return target
    }
    excl_op := x.ins.operands[2]
    excl_first := Trunc[u32](excl_op.val)
    excl_count := Cast[int](excl_op.count)
    // Temps: 0=target, 1=from, 2=excl_arr, 3=keys_arr, 4=cur_key, 5=cur_val.
    t := ReserveTopWith(env, &[target, source, word.Undefined, word.Undefined, word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    // Build rooted array of excluded property keys (already converted via ToPropertyKey or converted here).
    if excl_count > 0 {
        earr := NewArrayIn(env)
        if word.IsSentinel(earr) {
            return earr
        }
        t.Store(mut *env.vs, 2, earr)
        for ei in 0..excl_count {
            raw_k := env.vs.ReadReg(fp, excl_first +% Trunc[u32](Cast[u64](ei)))
            pk := ToPropertyKey(env, raw_k)
            if word.IsSentinel(pk) {
                return pk
            }
            t.Store(mut *env.vs, 4, pk)
            _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 2)), Trunc[u32](Cast[u64](ei)), t.Load(&*env.vs, 4), true) else err {
                return Fault(env, err)
            }
        }
    }
    from := ToObject(env, t.Load(&*env.vs, 1))
    if word.IsSentinel(from) {
        return from
    }
    t.Store(mut *env.vs, 1, from)
    // Collect own property keys and root string/symbol keys before calling GetOwnProperty / Get.
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    var idxs := List[u32].New(&sc)
    var names := List[word.Value].New(&sc)
    defer {
        _ = idxs.Done()
        _ = names.Done()
    }
    ks := OwnPropertyKeysStatus(env, word.RefIndex(t.Load(&*env.vs, 1)), mut idxs, mut names)
    if word.IsSentinel(ks) {
        return ks
    }
    karr := NewArrayIn(env)
    if word.IsSentinel(karr) {
        return karr
    }
    t.Store(mut *env.vs, 3, karr)
    var ncount: u32 = 0
    for kw in names.Items() {
        _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 3)), ncount, kw, true) else err {
            return Fault(env, err)
        }
        ncount = ncount +% 1
    }
    // Copy array-index own enumerable properties.
    for idx in idxs.Items() {
        idx_str := IndexToStringWord(env, idx)
        if word.IsSentinel(idx_str) {
            return idx_str
        }
        t.Store(mut *env.vs, 4, idx_str)
        if IsExcludedKey(env, &t, 2, excl_count, 4) {
            continue
        }
        own := GetOwnPropertyStatus(env, word.RefIndex(t.Load(&*env.vs, 1)), prop.PropertyKey.Index(i: idx))
        if own.outcome == ProxyOwnOutcome.Exc {
            return word.Exc
        }
        if own.outcome == ProxyOwnOutcome.Term {
            return word.Term
        }
        if own.outcome != ProxyOwnOutcome.Found || (own.desc.attrs & shape.AttrEnumerable) == 0 {
            continue
        }
        pv := GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), prop.PropertyKey.Index(i: idx), t.Load(&*env.vs, 1))
        if word.IsSentinel(pv) {
            return pv
        }
        t.Store(mut *env.vs, 5, pv)
        def := GenericDefineKeyed(env, t.Load(&*env.vs, 0), t.Load(&*env.vs, 4), t.Load(&*env.vs, 5))
        if word.IsSentinel(def) {
            return def
        }
    }
    // Copy string and symbol own enumerable properties.
    var ni: u32 = 0
    for ni < ncount {
        var h_el := HeapOf(mut *env.s)
        kw := elements.GetElement(&h_el, word.RefIndex(t.Load(&*env.vs, 3)), ni) else {
            word.Undefined
        }
        t.Store(mut *env.vs, 4, kw)
        if IsExcludedKey(env, &t, 2, excl_count, 4) {
            ni = ni +% 1
            continue
        }
        k1 := KeyOf(env, t.Load(&*env.vs, 4)) else err {
            return Fault(env, err)
        }
        own := GetOwnPropertyStatus(env, word.RefIndex(t.Load(&*env.vs, 1)), k1)
        if own.outcome == ProxyOwnOutcome.Exc {
            return word.Exc
        }
        if own.outcome == ProxyOwnOutcome.Term {
            return word.Term
        }
        if own.outcome != ProxyOwnOutcome.Found || (own.desc.attrs & shape.AttrEnumerable) == 0 {
            ni = ni +% 1
            continue
        }
        k2 := KeyOf(env, t.Load(&*env.vs, 4)) else err {
            return Fault(env, err)
        }
        pv := GetProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), k2, t.Load(&*env.vs, 1))
        if word.IsSentinel(pv) {
            return pv
        }
        t.Store(mut *env.vs, 5, pv)
        def := GenericDefineKeyed(env, t.Load(&*env.vs, 0), t.Load(&*env.vs, 4), t.Load(&*env.vs, 5))
        if word.IsSentinel(def) {
            return def
        }
        ni = ni +% 1
    }
    return t.Load(&*env.vs, 0)
}

IndexToStringWord(env: mut Env, idx: u32): word.Value {
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    var buf := List[u8].New(&sc)
    defer {
        _ = buf.Done()
    }
    AppendDecimalU64(mut buf, u64(idx)) else {
        return Fault(env, OutOfMemory)
    }
    atom := env.s.InternBytes(env.atoms, buf.Items()) else {
        return Fault(env, OutOfMemory)
    }
    return word.EncodeStringUnchecked(atom)
}

IsExcludedKey(env: mut Env, t: &Temps, excl_slot: u64, excl_count: int, key_slot: u64): bool {
    if excl_count <= 0 {
        return false
    }
    for i in 0..excl_count {
        var h_el := HeapOf(mut *env.s)
        ek := elements.GetElement(&h_el, word.RefIndex(t.Load(&*env.vs, excl_slot)), Trunc[u32](Cast[u64](i))) else {
            word.Undefined
        }
        kv := t.Load(&*env.vs, key_slot)
        if ek == kv {
            return true
        }
        if word.IsString(ek) && word.IsString(kv) {
            eq := SameValue(mut *env.s, ek, kv) else {
                false
            }
            if eq {
                return true
            }
        }
    }
    return false
}

// ECMA-262 15.4.5 MethodDefinitionEvaluation (`Op.DefineMethod o, key, fn, flags`).
/// Sets `[[HomeObject]]` on `fn` to `o` and defines `fn` as a writable configurable data property on `o[key]`.
DefineMethodAt(env: mut Env, fp: u64, x: &Exited): word.Value {
    o := In(&*env, fp, x, 0)
    if !word.IsObject(o) {
        return InternalIn(env)
    }
    key := ToPropertyKey(env, In(&*env, fp, x, 1))
    if word.IsSentinel(key) {
        return key
    }
    init_k := [key]
    tk := ReserveTopWith(env, &init_k) else {
        return word.Exc
    }
    defer Release(env, tk)
    SetClosureHomeObject(env, In(&*env, fp, x, 2), In(&*env, fp, x, 0))
    k := KeyOf(env, tk.Load(&*env.vs, 0)) else err {
        return Fault(env, err)
    }
    enumerable := (x.ins.operands[3].val & Cast[i64](lumen.DefineEnumerable)) != 0
    shown: u8 = if enumerable { shape.AttrEnumerable } else { 0 }
    d := PropertyDescriptor(
        present: DescValue | DescWritable | DescEnumerable | DescConfigurable,
        attrs: shape.AttrWritable | shape.AttrConfigurable | shown,
        value: In(&*env, fp, x, 2),
        get: word.Undefined,
        set: word.Undefined,
    )
    r := DefineOwnProperty(env, word.RefIndex(In(&*env, fp, x, 0)), k, &d)
    if word.IsSentinel(r) {
        return r
    }
    return word.Undefined
}

/// Reads all elements of a spread-argument Array `arr_val` into `out` (fast path for dense `InstanceArray`,
/// falling back to `GenericGetKeyed` if mutated), returning `word.Undefined` or a sentinel.
export ReadSpreadArgs(env: mut Env, arr_val: word.Value, out: mut List[word.Value]): word.Value {
    if !word.IsObject(arr_val) {
        return InternalIn(env)
    }
    t := ReserveTopWith(env, &[arr_val]) else {
        return word.Exc
    }
    defer Release(env, t)
    if LookShape(&*env, word.RefIndex(t.Load(&*env.vs, 0))).instance_type == cell.InstanceArray {
        var h := HeapOf(mut *env.s)
        arr_idx := word.RefIndex(t.Load(&*env.vs, 0))
        len := elements.ArrayLength(&h, arr_idx)
        var i: u32 = 0
        for i < len {
            elem := elements.GetElement(&h, arr_idx, i) else {
                word.Undefined
            }
            out.Push(elem) else {
                return Fault(env, OutOfMemory)
            }
            i = i +% 1
        }
        return word.Undefined
    }
    len_v := GenericGetNamed(env, t.Load(&*env.vs, 0), env.names.length)
    if word.IsSentinel(len_v) {
        return len_v
    }
    len_n := ToNumber(env, len_v)
    if word.IsSentinel(len_n) {
        return len_n
    }
    len := ToUint32F64(value.NumberValue(len_n))
    var i: u32 = 0
    for i < len {
        ev := GenericGetKeyed(env, t.Load(&*env.vs, 0), word.BoxInt32(Cast[i32](i)))
        if word.IsSentinel(ev) {
            return ev
        }
        out.Push(ev) else {
            return Fault(env, OutOfMemory)
        }
        i = i +% 1
    }
    return word.Undefined
}

// ECMA-262 13.3.6.2 / 13.3.5.1.1 (`Op.CallSpread d, fn, this, arr, f` and `Op.NewSpread d, fn, nt, arr, f`).
CallSpreadAt(env: mut Env, fp: u64, pc: u32, x: &Exited, is_new: bool): Resume {
    RayRt.Cov(&*env.s.agent_cx, if is_new { CovConstruct } else { CovCall })
    var sc := env.scratch.Sub() else {
        return Resume(fp: fp, pc: pc, raise: InternalIn(env))
    }
    defer sc.Free()
    var args := List[word.Value].New(&sc)
    defer {
        _ = args.Done()
    }
    // Root fn & this_or_nt in case ReadSpreadArgs allocates or invokes JS.
    init_cs := [In(&*env, fp, x, 1), In(&*env, fp, x, 2)]
    t := ReserveTopWith(env, &init_cs) else {
        return Resume(fp: fp, pc: pc, raise: word.Exc)
    }
    defer Release(env, t)
    rd := ReadSpreadArgs(env, In(&*env, fp, x, 3), mut args)
    if word.IsSentinel(rd) {
        return Resume(fp: fp, pc: pc, raise: rd)
    }
    // Note: args elements live in `arr` (still rooted in caller frame register op3!), so moving GC inside
    // `Invoke` reads them cleanly when `Invoke` copies `args` onto the VM stack before running JS.
    var v := word.Undefined
    if is_new {
        v = Construct(env, t.Load(&*env.vs, 0), args.Items(), t.Load(&*env.vs, 1))
    } else {
        v = Call(env, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), args.Items())
    }
    return FinishCallAt(env, fp, pc, x, v)
}
