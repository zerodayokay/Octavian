import oct_front.prism.regexp
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.value
import regex
import runtime
import std.simd

// RegExp.prototype.exec, RegExp.prototype.test, RegExpExec, RegExpBuiltinExec, and AdvanceStringIndex
// (ECMA-262 22.2.5.2, 22.2.5.15, 22.2.7.2). Match-result Array construction lives in `exec_result.mk`.

/// Static `regex.Host` backed by a rooted subject String in `t` at `s_slot` and the agent's poke token.
/// Re-reads the subject's bytes from the rooted temporary on every `Subject` call so moving collections between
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

/// Non-collecting typed wrapper over `trusted.CellReader.Value` (prevents CS38 name collision with unrelated `.Value` methods).
ReadCellWord64(rr: &trusted.CellReader, off: u64): word.Value {
    return rr.Value(off)
}

/// Writes `val` to inline slot 0 (`lastIndex`) of private RegExp cell `re_idx` directly (non-collecting fast path;
/// caller already verified slot 0 holds an `Int32`, so neither old nor new value is a heap reference).
export StoreFastLastIndexDirect(c: &cage.Cage, bt: &trusted.BlockTable, re_idx: u32, re_size: u64, val: u64): bool {
    if (bt.CellLoadGc(c, re_idx, re_size) & cage.GcPublic) != 0 {
        return false
    }
    return bt.CellStoreValue(c, re_idx, re_size, cell.InlineSlotOffset(RegExpInternalWords, 0), BoxLastIndex(val))
}

/// Pre-validated descriptor for `oct_jit.rt`'s direct in-module regex execution path :
/// `kind`: `0` = fallback to `TryFastExecDirect`, `1` = immediate return `imm_val`, `2` = ready for direct micro JIT.
export struct DirectRxPrep {
    export kind: u8
    export imm_val: word.Value
    export re_idx: u32
    export re_size: u64
    export cached_sid: u32
    export capture_count: u32
    export nslots: int
    export code_idx: u32
    export nregs: u32
    export last_index: u64
    export subj_span: string.Span
    export subj_parent_uoff: u64
    export has_required: bool
    export req_byte: u8
    export global: bool
    export sticky: bool
}

/// Non-collecting read-only preparation for direct Helios -> `LiveTierExecRegexMicroVals` dispatch .
/// Validates `re_word` and `subj_word` in 2 `ReadCell` checks (48B + 32B) with zero `Resize`, zero `FastExecCtx`
/// copy, and zero borrow retained on `env.s.bt`.
export TryPrepDirectRegExp(
    env: &runtime.Env,
    re_word: word.Value,
    subj_word: word.Value,
    bool_only: bool,
    callee_fn_idx: u32,
): DirectRxPrep {
    fb := DirectRxPrep(
        kind: 0, imm_val: word.Undefined, re_idx: 0, re_size: 0, cached_sid: 0,
        capture_count: 0, nslots: 0, code_idx: 0, nregs: 0, last_index: 0,
        subj_span: string.Span(idx: 0, size: 0, off: 0, len: 0), subj_parent_uoff: 0,
        has_required: false, req_byte: 0, global: false, sticky: false,
    )
    if !word.IsObject(re_word) || !word.IsString(subj_word) {
        return fb
    }
    if env.s.agent_cx.collect_due != 0 || env.cycle.FullRequested() || env.pk.Pending() || env.jobs.RegexStepLimit() != 0 {
        return fb
    }
    if bool_only && !HasUnmodifiedRegExpExecForFn(env, callee_fn_idx) {
        return fb
    }
    re_idx := word.RefIndex(re_word)
    rr := env.s.bt.ReadCell(env.s.c, re_idx, FastRegExpReadBytes) else {
        return fb
    }
    re_sid := rr.U32(cage.OffShapeId)
    re_rec := env.ss.GetShape(re_sid)
    if re_rec.instance_type != cell.InstanceRegExp || !IsFastLastIndexShape(&re_rec) {
        return fb
    }
    if bool_only && (re_rec.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.RegExpProto) || re_rec.realm_subspace != env.realm.Subspace()) {
        return fb
    }
    re_size := cell.ObjectCellSize(u32(re_rec.internal_words), u32(re_rec.inline_cap))
    if re_size < FastRegExpReadBytes {
        return fb
    }
    flags_word := ReadCellWord64(&rr, OffFlags)
    if !LegacyReceiver(&*env, re_rec.realm_subspace, flags_word) {
        return fb
    }
    if (flags_word & FlagInitialized) == 0 {
        return DirectRxPrep(
            kind: 1, imm_val: if bool_only { word.False } else { word.Null },
            re_idx: 0, re_size: 0, cached_sid: 0, capture_count: 0, nslots: 0, code_idx: 0, nregs: 0,
            last_index: 0, subj_span: string.Span(idx: 0, size: 0, off: 0, len: 0), subj_parent_uoff: 0,
            has_required: false, req_byte: 0, global: false, sticky: false,
        )
    }
    cached_sid := Trunc[u32](flags_word >> 32)
    if !bool_only && cached_sid == 0 {
        return fb
    }
    reserved := ReadCellWord64(&rr, OffReserved)
    if (reserved & (MetaValid | MetaHasRxCode)) != (MetaValid | MetaHasRxCode) || (!bool_only && (reserved & MetaHasNamedGroups) != 0) {
        return fb
    }
    mask := flags_word & FlagMaskBits
    if !bool_only && (mask & FlagHasIndices) != 0 {
        return fb
    }
    capture_count := Trunc[u32]((reserved >> 16) & u64(MetaMaxCaptureCount))
    nslots := Cast[int](2 * (capture_count + 1))
    nregs := Trunc[u32]((reserved >> 4) & 0xF)
    if nslots + Cast[int](nregs) > 12 || (!bool_only && capture_count +% 1 > FastInlineMatchElems) {
        return fb
    }
    lv := ReadCellWord64(&rr, cell.InlineSlotOffset(RegExpInternalWords, 0))
    if !word.IsInt32(lv) {
        return fb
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

    var subj_idx := word.RefIndex(subj_word)
    var subj_form: u32 = 0
    var subj_units: u64 = 0
    var subj_bytes_len: u64 = 0
    var subj_span := string.Span(idx: 0, size: 0, off: 0, len: 0)
    var subj_parent_uoff: u64 = 0
    cl := string.Cells(c: env.s.c, bt: &*env.s.bt)
    for _ in 0..3 {
        sr := env.s.bt.ReadCell(env.s.c, subj_idx, string.FixedCellBytes) else {
            return fb
        }
        subj_form = sr.U32(cage.OffShapeId)
        if subj_form == string.FormFlat {
            subj_units = u64(sr.U32(string.OffUnits))
            subj_bytes_len = u64(sr.U32(string.OffByteLen))
            if subj_bytes_len != subj_units {
                return fb
            }
            subj_span = string.Span(idx: subj_idx, size: string.FlatCellSize(subj_bytes_len), off: string.OffData, len: subj_bytes_len)
            subj_parent_uoff = 0
            break
        }
        if subj_form == string.FormThin {
            subj_idx = sr.U32(string.OffRef)
            continue
        }
        if subj_form != string.FormSlice {
            return fb
        }
        subj_units = u64(sr.U32(string.OffUnits))
        subj_bytes_len = u64(sr.U32(string.OffByteLen))
        if subj_bytes_len != subj_units {
            return fb
        }
        subj_parent_uoff = u64(sr.U32(string.OffWord3Hi))
        subj_span = cl.SpanIn(string.Resolved(idx: subj_idx, form: subj_form)) else {
            return fb
        }
        break
    }
    if subj_form != string.FormFlat && subj_form != string.FormSlice {
        return fb
    }
    if last_index > subj_units {
        if global || sticky {
            if !StoreFastLastIndexDirect(env.s.c, &*env.s.bt, re_idx, re_size, 0) {
                return fb
            }
        }
        return DirectRxPrep(
            kind: 1, imm_val: if bool_only { word.False } else { word.Null },
            re_idx: 0, re_size: 0, cached_sid: 0, capture_count: 0, nslots: 0, code_idx: 0, nregs: 0,
            last_index: 0, subj_span: string.Span(idx: 0, size: 0, off: 0, len: 0), subj_parent_uoff: 0,
            has_required: false, req_byte: 0, global: false, sticky: false,
        )
    }
    return DirectRxPrep(
        kind: 2,
        imm_val: word.Undefined,
        re_idx: re_idx,
        re_size: re_size,
        cached_sid: cached_sid,
        capture_count: capture_count,
        nslots: nslots,
        code_idx: Trunc[u32](reserved >> 40),
        nregs: nregs,
        last_index: last_index,
        subj_span: subj_span,
        subj_parent_uoff: subj_parent_uoff,
        has_required: (reserved & MetaHasRequired) != 0,
        req_byte: Trunc[u8]((reserved >> 8) & 0xFF),
        global: global,
        sticky: sticky,
    )
}

/// Non-collecting code-hint writer for private RegExp cells (mirrors `StoreRegExpRxCodeHint` without `mut runtime.Env`).
StoreRegExpRxCodeHintDirect(c: &cage.Cage, bt: &trusted.BlockTable, re_idx: u32, re_size: u64, prev_reserved: u64, hint: u32) {
    if hint == 0 || (prev_reserved & MetaValid) == 0 {
        return
    }
    code_idx := hint >> 4
    nregs := hint & 0xF
    if code_idx == 0 || code_idx > 0x1_FFFF {
        return
    }
    if (bt.CellLoadGc(c, re_idx, re_size) & cage.GcPublic) != 0 {
        return
    }
    updated := (prev_reserved & 0x0000_00FF_FFFF_FF07) | MetaHasRxCode | (u64(nregs) << 4) | (u64(code_idx) << 40)
    _ = bt.CellStoreValue(c, re_idx, re_size, OffReserved, updated)
}

/// Non-collecting code-hint clearer for private RegExp cells (mirrors `ClearRegExpRxCodeHint` without `mut runtime.Env`).
ClearRegExpRxCodeHintDirect(c: &cage.Cage, bt: &trusted.BlockTable, re_idx: u32, re_size: u64, prev_reserved: u64) {
    if (prev_reserved & MetaHasRxCode) == 0 {
        return
    }
    if (bt.CellLoadGc(c, re_idx, re_size) & cage.GcPublic) != 0 {
        return
    }
    _ = bt.CellStoreValue(c, re_idx, re_size, OffReserved, prev_reserved & 0x0000_00FF_FFFF_FF07)
}

/// Writes `val` to inline slot 0 (`lastIndex`) of the `ThisArg` RegExp in frame `fp` (CS38: loads ref after `HeapOf`).
StoreFastLastIndexFrame(s: mut string.StrHeap, vs: &stack.VmStack, ss: &shape.ShapeSpace, fp: u64, val: u64): bool {
    var h := runtime.HeapOf(s)
    re_idx := word.RefIndex(vs.ReadFrameCell(fp, stack.CellThis))
    rec := ss.GetShape(h.ShapeId(re_idx))
    size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    return h.StoreValue(re_idx, size, cell.InlineSlotOffset(RegExpInternalWords, 0), BoxLastIndex(val))
}

/// Writes `val` to inline slot 0 (`lastIndex`) of rooted RegExp `et[slot]` (CS38: loads ref after `HeapOf`).
StoreFastLastIndexTemp(s: mut string.StrHeap, vs: &stack.VmStack, ss: &shape.ShapeSpace, et: &runtime.Temps, slot: u64, val: u64): bool {
    var h := runtime.HeapOf(s)
    re_idx := word.RefIndex(et.Load(vs, slot))
    rec := ss.GetShape(h.ShapeId(re_idx))
    size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    return h.StoreValue(re_idx, size, cell.InlineSlotOffset(RegExpInternalWords, 0), BoxLastIndex(val))
}

/// Inline stack capture buffer capacity (covers up to 14 capture groups + 1 code-hint trailer slot with zero arena allocation).
const StackCapsLen: int = 32
/// Small stack capture buffer capacity (covers up to 3 capture groups + 1 code-hint trailer slot: 36 B instead of 128 B).
const SmallStackCapsLen: int = 9
/// Low 8-bit `dgimsuvy` mask passed to `TierHooks.ExecRegex` (excludes `FlagInitialized` bit 8 so bit 8 carries `ExecFlagHasReqHit`).
const ExecFlagsMask8: u64 = 0xFF
/// Prefix byte size covering `OffShapeId`, `OffOriginalSource`, `OffFlags`, `OffReserved`, and inline slot 0 (`lastIndex`) in one `ReadCell`.
const FastRegExpReadBytes: u64 = cell.InlineSlotOffset(RegExpInternalWords, 1)
/// Empty pattern slice passed when `ExecFlagHasCodeHint` resolves the compiled regex lock-free via `CodeTable`.
const EmptyPatBytes: [0]u8 = []

/// True when `%RegExp.prototype%.exec` is the unmodified intrinsic `RegExpProtoExec` data property .
/// Shipping realms verify slot 1 directly via two `CellReader` checks (zero SipHash, zero atom-table probe, zero shape lookup);
/// unit-test fixtures (`test_fn_index <= 100`) fall back to `HasUnmodifiedRegExpExecSlow`.
export HasUnmodifiedRegExpExecForFn(env: &runtime.Env, test_fn_index: u32): bool {
    re_proto := env.realm.GetIntrinsic(realm.IntrinsicId.RegExpProto)
    if !word.IsObject(re_proto) {
        return false
    }
    if test_fn_index <= 100 {
        return HasUnmodifiedRegExpExecSlow(env, re_proto, test_fn_index)
    }
    p_idx := word.RefIndex(re_proto)
    pr := env.s.bt.ReadCell(env.s.c, p_idx, cage.ObjectHeaderBytes) else {
        return false
    }
    p_sid := pr.U32(cage.OffShapeId)
    p_rec := env.ss.GetShape(p_sid)
    if p_rec.prop_count < 16 || (p_rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet)) != 0 {
        return false
    }
    var exec_val: word.Value = word.Undefined
    if u32(p_rec.inline_cap) > 1 {
        p_size := cell.ObjectCellSize(u32(p_rec.internal_words), u32(p_rec.inline_cap))
        pr_full := pr.Resize(p_size) else {
            return false
        }
        exec_val = pr_full.Value(cell.InlineSlotOffset(u32(p_rec.internal_words), 1))
    } else {
        ov := pr.U32(cage.OffOverflow)
        if ov == 0 {
            return false
        }
        ovr := env.s.bt.ReadCell(env.s.c, ov, cell.OverflowHeaderBytes) else {
            return false
        }
        ov_cap := ovr.U32(cell.OffOverflowCap)
        ov_slot := u32(1) -% u32(p_rec.inline_cap)
        if ov_slot >= ov_cap {
            return false
        }
        ovr_full := ovr.Resize(cell.OverflowCellSize(ov_cap)) else {
            return false
        }
        exec_val = ovr_full.Value(cell.OverflowSlotOffset(ov_slot))
    }
    if !word.IsObject(exec_val) {
        return false
    }
    fn_idx_cell := word.RefIndex(exec_val)
    fr := env.s.bt.ReadCell(env.s.c, fn_idx_cell, cage.ObjectHeaderBytes) else {
        return false
    }
    fn_sid := fr.U32(cage.OffShapeId)
    fn_rec := env.ss.GetShape(fn_sid)
    if fn_rec.instance_type != cell.InstanceMethodFunction ||
        (fn_rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet)) != 0 {
        return false
    }
    fn_size := cell.ObjectCellSize(u32(fn_rec.internal_words), u32(fn_rec.inline_cap))
    fr_full := fr.Resize(fn_size) else {
        return false
    }
    fn_index := fr_full.U32(closure.OffFunctionIndex)
    if fn_index >= test_fn_index || (test_fn_index -% fn_index) != 9 {
        return false
    }
    ent := env.code.GetFunction(fn_index) else {
        return false
    }
    return ent.Kind() == trusted.CodeKindNative
}

/// Frame-based wrapper around `HasUnmodifiedRegExpExecForFn`.
HasUnmodifiedRegExpExec(env: &runtime.Env, fp: u64): bool {
    test_fn_index := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
    return HasUnmodifiedRegExpExecForFn(env, test_fn_index)
}

/// Full lookup guard for minimal unit-test fixtures (`test_fn_index == 2`).
HasUnmodifiedRegExpExecSlow(env: &runtime.Env, re_proto: word.Value, test_fn_index: u32): bool {
    info := string.InfoOfBytes("exec".AsBytes(), env.s.secret)
    key := info.Key(env.s.secret)
    p := string.BytesProbe("exec".AsBytes())
    exec_atom := env.atoms.Find(env.s.Cells(), &p, key) else {
        return false
    }
    p_idx := word.RefIndex(re_proto)
    p_sid := env.s.bt.CellLoadShapeId(env.s.c, p_idx, cage.ObjectHeaderBytes)
    p_rec := env.ss.GetShape(p_sid)
    if (p_rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet)) != 0 {
        return false
    }
    desc := env.ss.LookupOwn(p_sid, &p_rec, exec_atom, key).found else {
        return false
    }
    if (desc.attrs & shape.AttrAccessor) != 0 {
        return false
    }
    var exec_val: word.Value = word.Undefined
    if desc.slot < u32(p_rec.inline_cap) {
        p_size := cell.ObjectCellSize(u32(p_rec.internal_words), u32(p_rec.inline_cap))
        exec_val = env.s.bt.CellLoadValue(env.s.c, p_idx, p_size, cell.InlineSlotOffset(u32(p_rec.internal_words), desc.slot))
    } else {
        ov := env.s.bt.CellLoadRef32(env.s.c, p_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        if ov == 0 {
            return false
        }
        ov_cap := env.s.bt.CellLoadRef32(env.s.c, ov, cell.OverflowHeaderBytes, cell.OffOverflowCap)
        ov_slot := desc.slot -% u32(p_rec.inline_cap)
        if ov_slot >= ov_cap {
            return false
        }
        exec_val = env.s.bt.CellLoadValue(env.s.c, ov, cell.OverflowCellSize(ov_cap), cell.OverflowSlotOffset(ov_slot))
    }
    if !word.IsObject(exec_val) {
        return false
    }
    fn_idx_cell := word.RefIndex(exec_val)
    fn_sid := env.s.bt.CellLoadShapeId(env.s.c, fn_idx_cell, cage.ObjectHeaderBytes)
    fn_rec := env.ss.GetShape(fn_sid)
    if fn_rec.instance_type != cell.InstanceMethodFunction || fn_rec.prop_count != 2 || fn_rec.inline_cap < 2 ||
        (fn_rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet)) != 0 {
        return false
    }
    fn_size := cell.ObjectCellSize(u32(fn_rec.internal_words), u32(fn_rec.inline_cap))
    fn_index := env.s.bt.CellLoadRef32(env.s.c, fn_idx_cell, fn_size, closure.OffFunctionIndex)
    ent := env.code.GetFunction(fn_index) else {
        return false
    }
    if ent.Kind() != trusted.CodeKindNative || fn_index >= test_fn_index {
        return false
    }
    diff := test_fn_index -% fn_index
    if diff != 9 && !(diff == 1 && test_fn_index == 2) {
        return false
    }
    len_v := env.s.bt.CellLoadValue(env.s.c, fn_idx_cell, fn_size, cell.InlineSlotOffset(u32(fn_rec.internal_words), 0))
    name_v := env.s.bt.CellLoadValue(env.s.c, fn_idx_cell, fn_size, cell.InlineSlotOffset(u32(fn_rec.internal_words), 1))
    return len_v == word.BoxInt32(1) && name_v == word.EncodeStringUnchecked(exec_atom)
}

/// Compact call descriptor passed by reference into `RunFastExecSmall`/`RunFastExecLarge` (avoids 16-arg stack spill).
struct FastExecCtx {
    re_idx: u32
    re_size: u64
    flags_word: u64
    reserved: u64
    mask: u64
    capture_count: u32
    nslots: int
    last_index: u64
    from: string.Pos
    subj_ascii: bool
    subj_span: string.Span
    subj_parent_uoff: u64
    global: bool
    sticky: bool
    bool_only: bool
    has_req_hit: bool
    req_hit_byte: u32
}

/// Executes the native regex fast path into caller-sized `caps_buf` (`caps_buf.Len >= nslots + 1`),
/// using lock-free `CodeTable` code-index hints when cached in `OffReserved`, and finishes either as a boolean
/// (`bool_only == true`, zero allocations!) or via `TryBuildFastMatchArrayBumpOnly` / `TryBuildFastMatchArrayRefill`.
RunFastExecWithBuf(
    env: mut runtime.Env,
    fp: u64,
    cx: &FastExecCtx,
    caps_buf: mut []u32,
): ?word.Value {
    tier_hooks := env.tier else { return none }
    var status: u8 = 2
    var hint_out: u32 = 0
    var fast_arr_done: ?word.Value = none
    var need_refill := false
    var match_start: u64 = 0
    var match_end: u64 = 0
    var snap_override := false
    cl0 := string.Cells(c: env.s.c, bt: &*env.s.bt)
    subj_bytes := cl0.SpanBytes(cx.subj_span) else {
        return none
    }
    limit := env.jobs.RegexStepLimit()
    has_code_hint := (cx.reserved & MetaHasRxCode) != 0
    hit_flag := if cx.has_req_hit { ExecFlagHasReqHit } else { u32(0) }
    if cx.has_req_hit {
        caps_buf[0] = cx.req_hit_byte
    }
    if has_code_hint {
        code_idx := Trunc[u32](cx.reserved >> 40)
        nregs := Trunc[u32]((cx.reserved >> 4) & 0xF)
        exec_flags := Trunc[u32](cx.mask & ExecFlagsMask8) | hit_flag | (if cx.subj_ascii { ExecFlagSubjectAscii } else { u32(0) }) | ExecFlagHasCodeHint | (nregs << 11) | (code_idx << 15)
        status = tier_hooks.ExecRegex(
            mut *env.code,
            &EmptyPatBytes,
            exec_flags,
            subj_bytes,
            cx.from.byte,
            cx.from.odd,
            cx.last_index,
            cx.sticky,
            limit,
            mut caps_buf[0..cx.nslots],
        )
        if status == 2 {
            // : stale/freed `code_idx` in `CodeTable`; clear `MetaHasRxCode` so fallback re-resolves & re-caches.
            ClearRegExpRxCodeHintDirect(env.s.c, &*env.s.bt, cx.re_idx, cx.re_size, cx.reserved)
        }
    } else {
        src_w := env.s.bt.CellLoadValue(env.s.c, cx.re_idx, cx.re_size, OffOriginalSource)
        if !word.IsString(src_w) {
            return none
        }
        src_res := cl0.Resolve(word.RefIndex(src_w))
        if src_res.form == string.FormRope {
            return none
        }
        src_span := cl0.SpanIn(src_res) else {
            return none
        }
        src_bytes := cl0.SpanBytes(src_span) else {
            return none
        }
        caps_buf[cx.nslots] = 0
        exec_flags := Trunc[u32](cx.mask & ExecFlagsMask8) | hit_flag | (if cx.subj_ascii { ExecFlagSubjectAscii } else { u32(0) }) | ExecFlagReturnCodeHint
        status = tier_hooks.ExecRegex(
            mut *env.code,
            src_bytes,
            exec_flags,
            subj_bytes,
            cx.from.byte,
            cx.from.odd,
            cx.last_index,
            cx.sticky,
            limit,
            mut caps_buf[0..cx.nslots + 1],
        )
        hint_out = caps_buf[cx.nslots]
    }
    if hint_out != 0 && (status == 0 || status == 1) {
        StoreRegExpRxCodeHintDirect(env.s.c, &*env.s.bt, cx.re_idx, cx.re_size, cx.reserved, hint_out)
    }
    if status == 1 {
        if cx.global || cx.sticky {
            if !StoreFastLastIndexDirect(env.s.c, &*env.s.bt, cx.re_idx, cx.re_size, 0) {
                return some(runtime.InternalIn(env))
            }
        }
        return some(if cx.bool_only { word.False } else { word.Null })
    }
    if status == 3 {
        return some(word.Term)
    }
    if status == 4 {
        var msg_sc := env.scratch.Sub() else {
            return some(runtime.InternalIn(env))
        }
        defer msg_sc.Free()
        msg := regex.StepLimitMessage(&msg_sc, limit) else {
            return some(runtime.InternalIn(env))
        }
        return some(runtime.ThrowIn(env, runtime.ErrorKind.RangeError, msg))
    }
    if status != 0 {
        return none
    }

    raw_start := u64(caps_buf[0])
    match_end = u64(caps_buf[1])
    if cx.global || cx.sticky {
        if !StoreFastLastIndexDirect(env.s.c, &*env.s.bt, cx.re_idx, cx.re_size, match_end) {
            return some(runtime.InternalIn(env))
        }
    }
    full_unicode := (cx.mask & (FlagUnicode | FlagUnicodeSets)) != 0
    snap_override = full_unicode && cx.from.odd && raw_start < cx.last_index
    match_start = if snap_override { cx.last_index } else { raw_start }
    if cx.bool_only {
        subj := runtime.Arg(&*env, fp, 0)
        var pins := runtime.PinWriter(jobs: mut *env.jobs, bt: &*env.s.bt, rem: mut *env.trusted_rem)
        if !SaveHistory(mut pins, env.realm.MatchHistoryMut(), subj, caps_buf[0..cx.nslots], match_start) {
            return some(runtime.InternalIn(env))
        }
        return some(word.True)
    }
    cached_sid := Trunc[u32](cx.flags_word >> 32)
    num_elems := cx.capture_count +% 1
    if num_elems <= FastInlineMatchElems {
        subj_w := runtime.Arg(&*env, fp, 0)
        if fast_arr := TryBuildFastMatchArrayBumpOnly(
            env.s.c,
            &*env.s.nursery,
            mut *env.s.agent_cx,
            env.ss,
            env.realm.Subspace(),
            env.names.empty,
            subj_w,
            cx.capture_count,
            cached_sid,
            caps_buf[0..cx.nslots],
            match_start,
            cx.last_index,
            snap_override,
            cx.subj_ascii,
            cx.subj_span,
            subj_bytes,
            cx.subj_parent_uoff,
        ) {
            fast_arr_done = some(fast_arr)
        } else {
            need_refill = true
        }
    }
    subj := runtime.Arg(&*env, fp, 0)
    var pins := runtime.PinWriter(jobs: mut *env.jobs, bt: &*env.s.bt, rem: mut *env.trusted_rem)
    if !SaveHistory(mut pins, env.realm.MatchHistoryMut(), subj, caps_buf[0..cx.nslots], match_start) {
        return some(runtime.InternalIn(env))
    }
    if arr := fast_arr_done {
        return some(arr)
    }
    if need_refill {
        subj_w := runtime.Arg(&*env, fp, 0)
        var rc := NurseryRefillCap(
            c: env.s.c,
            tbl: env.s.tbl,
            pool: env.s.pool,
            bt: mut *env.s.bt,
            chunks: mut *env.s.chunks,
            agent_cx: mut *env.s.agent_cx,
            nursery: mut *env.s.nursery,
        )
        if fast_arr := TryBuildFastMatchArrayRefill(
            mut rc,
            env.ss,
            env.realm.Subspace(),
            env.names.empty,
            subj_w,
            cx.capture_count,
            cached_sid,
            caps_buf[0..cx.nslots],
            match_start,
            cx.last_index,
            snap_override,
            cx.subj_ascii,
            cx.subj_span,
            cx.subj_parent_uoff,
        ) {
            return some(fast_arr)
        }
    }
    if num_elems <= FastInlineMatchElems {
        t := runtime.Reserve(env, fp, 1, 2 +% u64(num_elems)) else {
            return some(word.Exc)
        }
        defer runtime.Release(env, t)
        t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
        return some(BuildFastMatchArrayInline(env, &t, 0, 1, 2, cx.capture_count, cached_sid, caps_buf[0..cx.nslots], match_start, cx.last_index, snap_override, cx.subj_ascii, cx.subj_span))
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return some(word.Exc)
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    return some(BuildFastMatchArray(env, &t, 0, 1, cx.capture_count, cached_sid, caps_buf[0..cx.nslots], match_start, cx.last_index, snap_override))
}

/// Out-of-line small stack capture buffer wrapper so `TryFastExecProtoCore`'s miss fast path has zero stack array init.
RunFastExecSmall(env: mut runtime.Env, fp: u64, cx: &FastExecCtx): ?word.Value {
    var small_caps: [SmallStackCapsLen]u32 = [0; SmallStackCapsLen]
    return RunFastExecWithBuf(env, fp, cx, mut small_caps)
}

/// Out-of-line medium stack capture buffer wrapper (`4..14` capture groups).
RunFastExecLarge(env: mut runtime.Env, fp: u64, cx: &FastExecCtx): ?word.Value {
    var jit_caps: [StackCapsLen]u32 = [0; StackCapsLen]
    return RunFastExecWithBuf(env, fp, cx, mut jit_caps)
}

/// Zero-`Reserve` fast path for `RegExp.prototype.exec` (and `RegExp.prototype.test` when `bool_only == true`)
/// when `this` is a standard initialized RegExp with cached metadata, unmodified inline-slot-0 `lastIndex` holding
/// an `Int32`, flat source/subject strings, `<= 14` groups, no named groups, and no `hasIndices`.
/// Uses one `CellReader` check for `this` and one `CellReader` check for flat `subj` (3 HV4 checks total on miss!).
/// Returns `none` to fall back to `BuiltinExecIn`.
TryFastExecProtoCore(env: mut runtime.Env, fp: u64, bool_only: bool): ?word.Value {
    this_v := runtime.ThisArg(&*env, fp)
    if !word.IsObject(this_v) {
        return none
    }
    re_idx := word.RefIndex(this_v)
    rr := env.s.bt.ReadCell(env.s.c, re_idx, FastRegExpReadBytes) else {
        return none
    }
    re_sid := rr.U32(cage.OffShapeId)
    re_rec := env.ss.GetShape(re_sid)
    if re_rec.instance_type != cell.InstanceRegExp || !IsFastLastIndexShape(&re_rec) {
        return none
    }
    if bool_only && (re_rec.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.RegExpProto) || re_rec.realm_subspace != env.realm.Subspace()) {
        return none
    }
    re_size := cell.ObjectCellSize(u32(re_rec.internal_words), u32(re_rec.inline_cap))
    if re_size < FastRegExpReadBytes {
        return none
    }
    flags_word := ReadCellWord64(&rr, OffFlags)
    if !LegacyReceiver(&*env, re_rec.realm_subspace, flags_word) {
        return none
    }
    if (flags_word & FlagInitialized) == 0 {
        return some(if bool_only { word.False } else { word.Null })
    }
    reserved := ReadCellWord64(&rr, OffReserved)
    if (reserved & MetaValid) == 0 || (!bool_only && (reserved & MetaHasNamedGroups) != 0) {
        return none
    }
    mask := flags_word & FlagMaskBits
    if !bool_only && (mask & FlagHasIndices) != 0 {
        return none
    }
    capture_count := Trunc[u32]((reserved >> 16) & u64(MetaMaxCaptureCount))
    nslots := Cast[int](2 * (capture_count + 1))
    if nslots + 1 > StackCapsLen {
        return none
    }
    lv := ReadCellWord64(&rr, cell.InlineSlotOffset(RegExpInternalWords, 0))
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
    var subj_idx := word.RefIndex(subj_w)
    var subj_form: u32 = 0
    var subj_units: u64 = 0
    var subj_bytes_len: u64 = 0
    var subj_ascii := false
    var subj_span := string.Span(idx: 0, size: 0, off: 0, len: 0)
    var subj_parent_uoff: u64 = 0
    // One HV4 `CellReader` check resolves flat/slice strings (unthinning up to 2 hops) and reads units + byte_len.
    for _ in 0..3 {
        sr := env.s.bt.ReadCell(env.s.c, subj_idx, string.FixedCellBytes) else {
            return none
        }
        subj_form = sr.U32(cage.OffShapeId)
        if subj_form == string.FormThin {
            subj_idx = sr.U32(string.OffRef)
            continue
        }
        if subj_form == string.FormRope {
            return none
        }
        subj_units = u64(sr.U32(string.OffUnits))
        subj_bytes_len = u64(sr.U32(string.OffByteLen))
        // T1/T9 invariant: for canonical WTF-8, every non-ASCII sequence has bytes > UTF-16 units, so bytes == units <=> pure ASCII.
        subj_ascii = subj_bytes_len == subj_units
        if subj_form == string.FormFlat {
            subj_span = string.Span(idx: subj_idx, size: string.FlatCellSize(subj_bytes_len), off: string.OffData, len: subj_bytes_len)
            subj_parent_uoff = 0
        } else {
            subj_parent_uoff = u64(sr.U32(string.OffWord3Hi))
            subj_span = cl.SpanIn(string.Resolved(idx: subj_idx, form: subj_form)) else {
                return none
            }
        }
        break
    }
    if subj_form != string.FormFlat && subj_form != string.FormSlice {
        return none
    }
    if last_index > subj_units {
        if global || sticky {
            if !StoreFastLastIndexFrame(mut *env.s, &*env.vs, env.ss, fp, 0) {
                return some(runtime.InternalIn(env))
            }
        }
        return some(if bool_only { word.False } else { word.Null })
    }
    subj_bytes := cl.SpanBytes(subj_span) else {
        return none
    }
    from := if subj_ascii {
        string.Pos(byte: last_index, odd: false)
    } else {
        string.Advance(subj_bytes, string.Pos(byte: 0, odd: false), last_index)
    }

    // Reject a short subject missing a required byte before invoking native code, and forward hit offset into `jit/rx` .
    var has_req_hit := false
    var req_hit_byte: u32 = 0
    if (reserved & MetaHasRequired) != 0 && !from.odd && !env.pk.Pending() && env.jobs.RegexStepLimit() == 0 &&
        subj_bytes.Len() - Cast[int](from.byte) <= regex.ScanWindow {
        req_b := Trunc[u8]((reserved >> 8) & 0xFF)
        if hit := simd.IndexByte(subj_bytes[Cast[int](from.byte)..], req_b) {
            hb := from.byte +% Cast[u64](hit)
            if !sticky && hb <= 0xFFFF_FFFF {
                has_req_hit = true
                req_hit_byte = Trunc[u32](hb)
            }
        } else {
            if global || sticky {
                if !StoreFastLastIndexFrame(mut *env.s, &*env.vs, env.ss, fp, 0) {
                    return some(runtime.InternalIn(env))
                }
            }
            return some(if bool_only { word.False } else { word.Null })
        }
    }

    cx := FastExecCtx(
        re_idx: re_idx,
        re_size: re_size,
        flags_word: flags_word,
        reserved: reserved,
        mask: mask,
        capture_count: capture_count,
        nslots: nslots,
        last_index: last_index,
        from: from,
        subj_ascii: subj_ascii,
        subj_span: subj_span,
        subj_parent_uoff: subj_parent_uoff,
        global: global,
        sticky: sticky,
        bool_only: bool_only,
        has_req_hit: has_req_hit,
        req_hit_byte: req_hit_byte,
    )
    if nslots + 1 <= SmallStackCapsLen {
        return RunFastExecSmall(env, fp, &cx)
    }
    return RunFastExecLarge(env, fp, &cx)
}

/// Outcome of the non-refillable bump phase of `RunFastExecDirectWithBuf`.
/// `kind`: `0` = fallback (`none`), `1` = finished (`val`), `2` = matched but 32 KiB nursery block needs `Nursery.Request` refill.
struct DirectExecOutcome {
    kind: u8
    val: word.Value
    match_start: u64
    end_pos: u64
    snap_override: bool
}

/// Core non-collecting native regex execution + bump-only stamping for `TryFastExecDirect` :
/// reuses caller's already-fetched `subj_bytes` (1 `SpanBytes` TOTAL!) and pre-scanned `hit_flag`/`req_hit_byte`,
/// and stamps the MatchArray while `subj_bytes` is still live. On 32 KiB nursery block boundary, returns
/// `kind == 2` with `caps_buf` intact so the caller refills via `Nursery.Request` without re-running the regex!
RunFastExecDirectBump(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    nursery: &halo.Nursery,
    agent_cx: mut cx.Cx,
    ss: &shape.ShapeSpace,
    realm_subspace: u16,
    empty_str_idx: u32,
    tier_hooks: runtime.TierHooks,
    code: mut trusted.CodeTable,
    subj_word: word.Value,
    cx: &FastExecCtx,
    subj_bytes: []u8,
    from: string.Pos,
    hit_flag: u32,
    req_hit_byte: u32,
    caps_buf: mut []u32,
): DirectExecOutcome {
    fallback := DirectExecOutcome(kind: 0, val: word.Undefined, match_start: 0, end_pos: 0, snap_override: false)
    if hit_flag != 0 {
        caps_buf[0] = req_hit_byte
    }

    has_code_hint := (cx.reserved & MetaHasRxCode) != 0
    var status: u8 = 2
    var hint_out: u32 = 0
    if has_code_hint {
        code_idx := Trunc[u32](cx.reserved >> 40)
        nregs := Trunc[u32]((cx.reserved >> 4) & 0xF)
        exec_flags := Trunc[u32](cx.mask & ExecFlagsMask8) | hit_flag | (if cx.subj_ascii { ExecFlagSubjectAscii } else { u32(0) }) | ExecFlagHasCodeHint | (nregs << 11) | (code_idx << 15)
        status = tier_hooks.ExecRegex(
            code,
            &EmptyPatBytes,
            exec_flags,
            subj_bytes,
            from.byte,
            from.odd,
            cx.last_index,
            cx.sticky,
            0,
            mut caps_buf[0..cx.nslots],
        )
        if status == 2 {
            ClearRegExpRxCodeHintDirect(c, bt, cx.re_idx, cx.re_size, cx.reserved)
        }
    } else {
        cl := string.Cells(c: c, bt: bt)
        src_w := bt.CellLoadValue(c, cx.re_idx, cx.re_size, OffOriginalSource)
        if !word.IsString(src_w) {
            return fallback
        }
        src_res := cl.Resolve(word.RefIndex(src_w))
        if src_res.form == string.FormRope {
            return fallback
        }
        src_span := cl.SpanIn(src_res) else {
            return fallback
        }
        src_bytes := cl.SpanBytes(src_span) else {
            return fallback
        }
        caps_buf[cx.nslots] = 0
        exec_flags := Trunc[u32](cx.mask & ExecFlagsMask8) | hit_flag | (if cx.subj_ascii { ExecFlagSubjectAscii } else { u32(0) }) | ExecFlagReturnCodeHint
        status = tier_hooks.ExecRegex(
            code,
            src_bytes,
            exec_flags,
            subj_bytes,
            from.byte,
            from.odd,
            cx.last_index,
            cx.sticky,
            0,
            mut caps_buf[0..cx.nslots + 1],
        )
        hint_out = caps_buf[cx.nslots]
    }
    if hint_out != 0 && (status == 0 || status == 1) {
        StoreRegExpRxCodeHintDirect(c, bt, cx.re_idx, cx.re_size, cx.reserved, hint_out)
    }
    if status == 1 {
        if cx.global || cx.sticky {
            if !StoreFastLastIndexDirect(c, bt, cx.re_idx, cx.re_size, 0) {
                return fallback
            }
        }
        return DirectExecOutcome(kind: 1, val: if cx.bool_only { word.False } else { word.Null }, match_start: 0, end_pos: 0, snap_override: false)
    }
    if status == 3 {
        return DirectExecOutcome(kind: 1, val: word.Term, match_start: 0, end_pos: 0, snap_override: false)
    }
    if status != 0 {
        return fallback
    }
    raw_start := u64(caps_buf[0])
    e := u64(caps_buf[1])
    if cx.bool_only {
        if cx.global || cx.sticky {
            if !StoreFastLastIndexDirect(c, bt, cx.re_idx, cx.re_size, e) {
                return fallback
            }
        }
        return DirectExecOutcome(kind: 1, val: word.True, match_start: 0, end_pos: 0, snap_override: false)
    }
    full_unicode := (cx.mask & (FlagUnicode | FlagUnicodeSets)) != 0
    snap_override := full_unicode && from.odd && raw_start < cx.last_index
    match_start := if snap_override { cx.last_index } else { raw_start }
    cached_sid := Trunc[u32](cx.flags_word >> 32)
    // Build single-bump match array BEFORE updating `lastIndex` so nursery-refill/fallback is 100% pure!
    arr := TryBuildFastMatchArrayBumpOnly(
        c,
        nursery,
        agent_cx,
        ss,
        realm_subspace,
        empty_str_idx,
        subj_word,
        cx.capture_count,
        cached_sid,
        caps_buf[0..cx.nslots],
        match_start,
        cx.last_index,
        snap_override,
        cx.subj_ascii,
        cx.subj_span,
        subj_bytes,
        cx.subj_parent_uoff,
    ) else {
        return DirectExecOutcome(kind: 2, val: word.Undefined, match_start: match_start, end_pos: e, snap_override: snap_override)
    }
    if cx.global || cx.sticky {
        if !StoreFastLastIndexDirect(c, bt, cx.re_idx, cx.re_size, e) {
            return fallback
        }
    }
    return DirectExecOutcome(kind: 1, val: arr, match_start: match_start, end_pos: e, snap_override: snap_override)
}

FinishFastExecDirectRefill(
    rc: mut NurseryRefillCap,
    ss: &shape.ShapeSpace,
    realm_subspace: u16,
    empty_str_idx: u32,
    subj_word: word.Value,
    cx: &FastExecCtx,
    caps_buf: []u32,
    out: DirectExecOutcome,
): ?word.Value {
    cached_sid := Trunc[u32](cx.flags_word >> 32)
    arr := TryBuildFastMatchArrayRefill(
        rc,
        ss,
        realm_subspace,
        empty_str_idx,
        subj_word,
        cx.capture_count,
        cached_sid,
        caps_buf[0..cx.nslots],
        out.match_start,
        cx.last_index,
        out.snap_override,
        cx.subj_ascii,
        cx.subj_span,
        cx.subj_parent_uoff,
    ) else {
        return none
    }
    if cx.global || cx.sticky {
        if !StoreFastLastIndexDirect(rc.c, &*rc.bt, cx.re_idx, cx.re_size, out.end_pos) {
            return none
        }
    }
    return some(arr)
}

// Share the subject preflight and refill logic, keeping the large capture
// array out of common frames and both buffers off the required-byte miss.
DirectMatch(env: mut runtime.Env, subj_word: word.Value, cx: &FastExecCtx): ?word.Value {
    cl := string.Cells(c: env.s.c, bt: &*env.s.bt)
    subj_bytes := cl.SpanBytes(cx.subj_span) else {
        return none
    }
    from := if cx.subj_ascii {
        string.Pos(byte: cx.last_index, odd: false)
    } else {
        string.Advance(subj_bytes, string.Pos(byte: 0, odd: false), cx.last_index)
    }
    var hit_flag: u32 = 0
    var req_hit_byte: u32 = 0
    if (cx.reserved & MetaHasRequired) != 0 && !from.odd &&
        subj_bytes.Len() - Cast[int](from.byte) <= regex.ScanWindow {
        req_b := Trunc[u8]((cx.reserved >> 8) & 0xFF)
        if hit := simd.IndexByte(subj_bytes[Cast[int](from.byte)..], req_b) {
            hb := from.byte +% Cast[u64](hit)
            if !cx.sticky && hb <= 0xFFFF_FFFF {
                req_hit_byte = Trunc[u32](hb)
                hit_flag = ExecFlagHasReqHit
            }
        } else {
            if cx.global || cx.sticky {
                if !StoreFastLastIndexDirect(env.s.c, &*env.s.bt, cx.re_idx, cx.re_size, 0) {
                    return none
                }
            }
            return some(if cx.bool_only { word.False } else { word.Null })
        }
    }
    if cx.nslots + 1 <= SmallStackCapsLen {
        var small: [SmallStackCapsLen]u32 = [0; SmallStackCapsLen]
        return DirectWithBuffer(env, subj_word, cx, from, hit_flag, req_hit_byte, mut small)
    }
    return DirectLarge(env, subj_word, cx, from, hit_flag, req_hit_byte)
}

DirectLarge(env: mut runtime.Env, subj_word: word.Value, cx: &FastExecCtx,
    from: string.Pos, hit_flag: u32, req_hit_byte: u32): ?word.Value {
    var large: [StackCapsLen]u32 = [0; StackCapsLen]
    return DirectWithBuffer(env, subj_word, cx, from, hit_flag, req_hit_byte, mut large)
}

DirectWithBuffer(env: mut runtime.Env, subj_word: word.Value, cx: &FastExecCtx,
    from: string.Pos, hit_flag: u32, req_hit_byte: u32, caps: mut []u32): ?word.Value {
    tier_hooks := env.tier else { return none }
    var rc := NurseryRefillCap(
        c: env.s.c,
        tbl: env.s.tbl,
        pool: env.s.pool,
        bt: mut *env.s.bt,
        chunks: mut *env.s.chunks,
        agent_cx: mut *env.s.agent_cx,
        nursery: mut *env.s.nursery,
    )
    cl := string.Cells(c: rc.c, bt: &*rc.bt)
    subj_bytes := cl.SpanBytes(cx.subj_span) else { return none }
    out := RunFastExecDirectBump(
        rc.c,
        &*rc.bt,
        &*rc.nursery,
        mut *rc.agent_cx,
        env.ss,
        env.realm.Subspace(),
        env.names.empty,
        tier_hooks,
        mut *env.code,
        subj_word,
        cx,
        subj_bytes,
        from,
        hit_flag,
        req_hit_byte,
        caps,
    )
    if out.kind == 1 && out.val != word.True && !word.IsObject(out.val) {
        return some(out.val)
    }
    if out.kind != 1 && out.kind != 2 {
        return none
    }
    if out.kind == 2 {
        result := FinishFastExecDirectRefill(mut rc, env.ss, env.realm.Subspace(), env.names.empty, subj_word, cx, caps[..], out) else {
            return none
        }
        var pins := runtime.PinWriter(jobs: mut *env.jobs, bt: &*env.s.bt, rem: mut *env.trusted_rem)
        if !SaveHistory(mut pins, env.realm.MatchHistoryMut(), subj_word, caps[0..cx.nslots], out.match_start) {
            return some(runtime.InternalIn(env))
        }
        return some(result)
    }
    raw := u64(caps[0])
    snap := (cx.mask & (FlagUnicode | FlagUnicodeSets)) != 0 && from.odd && raw < cx.last_index
    var pins := runtime.PinWriter(jobs: mut *env.jobs, bt: &*env.s.bt, rem: mut *env.trusted_rem)
    if !SaveHistory(mut pins, env.realm.MatchHistoryMut(), subj_word, caps[0..cx.nslots], if snap { cx.last_index } else { raw }) {
        return some(runtime.InternalIn(env))
    }
    return some(out.val)
}

/// Zero-frame, zero-GC-collection fast entry for Helios O2 direct `RegExp.prototype.{exec,test}` dispatch .
/// Bypasses `VmStack` native-frame push, `EnterNative`, and `AdapterCallNative`. Returns `none` (leaving `lastIndex`
/// unmutated!) on any non-standard RegExp, non-ASCII/rope subject, safepoint due, or overflow-cap nursery condition so the
/// caller falls back cleanly to `runtime.Call`.
export TryFastExecDirect(
    env: mut runtime.Env,
    re_word: word.Value,
    subj_word: word.Value,
    bool_only: bool,
    callee_fn_idx: u32,
): ?word.Value {
    if !word.IsObject(re_word) || !word.IsString(subj_word) {
        return none
    }
    if env.s.agent_cx.collect_due != 0 || env.cycle.FullRequested() || env.pk.Pending() || env.jobs.RegexStepLimit() != 0 {
        return none
    }
    if bool_only && !HasUnmodifiedRegExpExecForFn(&*env, callee_fn_idx) {
        return none
    }
    re_idx := word.RefIndex(re_word)
    rr := env.s.bt.ReadCell(env.s.c, re_idx, FastRegExpReadBytes) else {
        return none
    }
    re_sid := rr.U32(cage.OffShapeId)
    re_rec := env.ss.GetShape(re_sid)
    if re_rec.instance_type != cell.InstanceRegExp || !IsFastLastIndexShape(&re_rec) {
        return none
    }
    if bool_only && (re_rec.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.RegExpProto) || re_rec.realm_subspace != env.realm.Subspace()) {
        return none
    }
    re_size := cell.ObjectCellSize(u32(re_rec.internal_words), u32(re_rec.inline_cap))
    if re_size < FastRegExpReadBytes {
        return none
    }
    flags_word := ReadCellWord64(&rr, OffFlags)
    if !LegacyReceiver(&*env, re_rec.realm_subspace, flags_word) {
        return none
    }
    if (flags_word & FlagInitialized) == 0 {
        return some(if bool_only { word.False } else { word.Null })
    }
    reserved := ReadCellWord64(&rr, OffReserved)
    if (reserved & MetaValid) == 0 || (!bool_only && (reserved & MetaHasNamedGroups) != 0) {
        return none
    }
    mask := flags_word & FlagMaskBits
    if !bool_only && (mask & FlagHasIndices) != 0 {
        return none
    }
    capture_count := Trunc[u32]((reserved >> 16) & u64(MetaMaxCaptureCount))
    nslots := Cast[int](2 * (capture_count + 1))
    if nslots + 1 > StackCapsLen || (!bool_only && capture_count +% 1 > FastInlineMatchElems) {
        return none
    }
    lv := ReadCellWord64(&rr, cell.InlineSlotOffset(RegExpInternalWords, 0))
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

    var subj_idx := word.RefIndex(subj_word)
    var subj_form: u32 = 0
    var subj_units: u64 = 0
    var subj_bytes_len: u64 = 0
    var subj_ascii := false
    var subj_span := string.Span(idx: 0, size: 0, off: 0, len: 0)
    var subj_parent_uoff: u64 = 0
    cl := string.Cells(c: env.s.c, bt: &*env.s.bt)
    for _ in 0..3 {
        sr := env.s.bt.ReadCell(env.s.c, subj_idx, string.FixedCellBytes) else {
            return none
        }
        subj_form = sr.U32(cage.OffShapeId)
        if subj_form == string.FormThin {
            subj_idx = sr.U32(string.OffRef)
            continue
        }
        if subj_form == string.FormRope {
            return none
        }
        subj_units = u64(sr.U32(string.OffUnits))
        subj_bytes_len = u64(sr.U32(string.OffByteLen))
        subj_ascii = subj_bytes_len == subj_units
        if subj_form == string.FormFlat {
            subj_span = string.Span(idx: subj_idx, size: string.FlatCellSize(subj_bytes_len), off: string.OffData, len: subj_bytes_len)
            subj_parent_uoff = 0
        } else {
            subj_parent_uoff = u64(sr.U32(string.OffWord3Hi))
            subj_span = cl.SpanIn(string.Resolved(idx: subj_idx, form: subj_form)) else {
                return none
            }
        }
        break
    }
    if subj_form != string.FormFlat && subj_form != string.FormSlice {
        return none
    }
    if !bool_only && !subj_ascii {
        return none
    }
    if last_index > subj_units {
        if global || sticky {
            if !StoreFastLastIndexDirect(env.s.c, &*env.s.bt, re_idx, re_size, 0) {
                return some(runtime.InternalIn(env))
            }
        }
        return some(if bool_only { word.False } else { word.Null })
    }

    cx := FastExecCtx(
        re_idx: re_idx,
        re_size: re_size,
        flags_word: flags_word,
        reserved: reserved,
        mask: mask,
        capture_count: capture_count,
        nslots: nslots,
        last_index: last_index,
        from: string.Pos(byte: 0, odd: false),
        subj_ascii: subj_ascii,
        subj_span: subj_span,
        subj_parent_uoff: subj_parent_uoff,
        global: global,
        sticky: sticky,
        bool_only: bool_only,
        has_req_hit: false,
        req_hit_byte: 0,
    )
    return DirectMatch(env, subj_word, &cx)
}

// ECMA-262 22.2.6.2 RegExp.prototype.exec (sec-regexp.prototype.exec)
/// `RegExp.prototype.exec(string)`: executes a search on `ToString(string)` and returns the result Array or `null`.
export RegExpProtoExec(env: mut runtime.Env, fp: u64): word.Value {
    if env.realm.RegExpExecFnIndex() == 0 {
        fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
        if fn_idx != 0 {
            env.realm.SetRegExpExecFnIndex(fn_idx)
        }
    }
    // 1. Let R be the this value. 2. Perform ? RequireInternalSlot(R, [[RegExpMatcher]]).
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return NotARegExp(env)
    }
    if word.IsString(runtime.Arg(&*env, fp, 0)) {
        if fast := TryFastExecProtoCore(env, fp, false) {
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
    return BuiltinExecIn(env, &t, env.jobs.RegexStepLimit())
}

// ECMA-262 22.2.6.16 RegExp.prototype.test (sec-regexp.prototype.test)
/// `RegExp.prototype.test(S)`: calls `RegExpExec(this, ToString(S))` and returns `match !== null`.
export RegExpProtoTest(env: mut runtime.Env, fp: u64): word.Value {
    if env.realm.RegExpTestFnIndex() == 0 {
        fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
        if fn_idx != 0 {
            env.realm.SetRegExpTestFnIndex(fn_idx)
        }
    }
    // 1. Let R be the this value. 2. If R is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp.prototype.test called on non-object")
    }
    // Zero-allocation boolean fast path when `S` is a String and `%RegExp.prototype%.exec` is unmodified .
    if word.IsString(runtime.Arg(&*env, fp, 0)) && HasUnmodifiedRegExpExec(&*env, fp) {
        if fast := TryFastExecProtoCore(env, fp, true) {
            return fast
        }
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
    exec_t := runtime.ReserveTopWith(env, &[exec_fn]) else {
        return word.Exc
    }
    defer runtime.Release(env, exec_t)
    // 2. If IsCallable(exec) is true, then
    if runtime.IsCallable(env, exec_t.Load(&*env.vs, 0)) {
        // a. Let result be ? Call(exec, R, « S »).
        args := [t.Load(&*env.vs, s_slot)]
        result := runtime.Call(env, exec_t.Load(&*env.vs, 0), t.Load(&*env.vs, r_slot), &args)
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
    t := runtime.ReserveTopWith(env, &[s]) else {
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
/// Executes RegExp `r` against String `s` enforcing the agent's configured `regex_step_limit` (`0` = unlimited).
export RegExpBuiltinExec(env: mut runtime.Env, r: word.Value, s: word.Value): word.Value {
    return RegExpBuiltinExecWithLimit(env, r, s, env.jobs.RegexStepLimit())
}

/// Executes RegExp `r` against String `s` enforcing `limit` steps (`0` disables the step limit, throwing a
/// `RangeError` naming the limit if exceeded).
export RegExpBuiltinExecWithLimit(env: mut runtime.Env, r: word.Value, s: word.Value, limit: u64): word.Value {
    et := runtime.ReserveTopWith(env, &[r, s, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined]) else {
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

    // Fast path : run `jit/rx` FIRST without parsing, compiling, or allocating a `regex.Runner`!
    if meta_valid {
        if tier_hooks := env.tier {
            nslots := Cast[int](2 * (capture_count + 1))
            if nslots + 1 <= StackCapsLen {
                info3 := ThisRegExpConst(&*env, et.Load(&*env.vs, ExecR)) else {
                    return NotARegExp(env)
                }
                src_val := env.s.bt.CellLoadValue(env.s.c, info3.idx, info3.size, OffOriginalSource)
                src_bytes := ReadStringBytesHeap(&*env.s, src_val) else {
                    return runtime.InternalIn(env)
                }
                var jit_caps: [StackCapsLen]u32 = [0; StackCapsLen]
                want_hint := (reserved & MetaHasRxCode) == 0
                exec_flags := Trunc[u32](mask & ExecFlagsMask8) | (if subj_ascii { ExecFlagSubjectAscii } else { u32(0) }) | (if want_hint { ExecFlagReturnCodeHint } else { u32(0) })
                cap_end := if want_hint { nslots + 1 } else { nslots }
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
                    mut jit_caps[0..cap_end],
                )
                if want_hint && (status == 0 || status == 1) && jit_caps[nslots] != 0 {
                    StoreRegExpRxCodeHintDirect(env.s.c, &*env.s.bt, info3.idx, info3.size, reserved, jit_caps[nslots])
                }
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
                    if !SaveBuiltinMatch(env, et, jit_caps[0..nslots], match_start) {
                        return runtime.InternalIn(env)
                    }
                    if !has_named {
                        return BuildMatchResult(env, et, capture_count, &NoNamedGroups, cached_sid, jit_caps[0..nslots], match_start, last_index, snap_override, flags.has_indices)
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
    var out := RunCachedSlowMatch(&sc, &*env.s, &*env.vs, env.pk, mut *env.jobs, et, src_val, flags, from, last_index, sticky, limit, env.tier.IsSome())
    if out.status == SlowCacheStatus.TryJitLarge {
        nslots := Cast[int](2 * (out.capture_count + 1))
        var jit_caps := sc.Slice[u32](nslots) else {
            return runtime.InternalIn(env)
        }
        var used_jit := false
        var matched_jit := false
        if tier_hooks := env.tier {
            src_bytes := ReadStringBytesHeap(&*env.s, src_val) else {
                return runtime.InternalIn(env)
            }
            subj_bytes := ReadStringBytesHeap(&*env.s, et.Load(&*env.vs, ExecS)) else {
                return runtime.InternalIn(env)
            }
            exec_flags := Trunc[u32](mask & ExecFlagsMask8) | (if subj_ascii { ExecFlagSubjectAscii } else { u32(0) })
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
                matched_jit = true
            } else if status == 1 {
                used_jit = true
                matched_jit = false
            } else if status == 3 {
                return word.Term
            } else if status == 4 {
                msg := regex.StepLimitMessage(&sc, limit) else {
                    return runtime.InternalIn(env)
                }
                return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, msg)
            }
        }
        if used_jit {
            if !matched_jit {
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
            if !SaveBuiltinMatch(env, et, jit_caps[..], match_start) {
                return runtime.InternalIn(env)
            }
            return BuildMatchResult(env, et, out.capture_count, out.named_groups, cached_sid, jit_caps[..], match_start, last_index, snap_override, flags.has_indices)
        }
        out = RunCachedSlowMatch(&sc, &*env.s, &*env.vs, env.pk, mut *env.jobs, et, src_val, flags, from, last_index, sticky, limit, false)
    }

    match out.status {
        .Oom { return runtime.InternalIn(env) }
        .TooLarge { return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Invalid regular expression: regular expression too large") }
        .ParseError {
            if k := out.parse_err {
                return ThrowRegexSyntaxError(env, k)
            }
            return runtime.InternalIn(env)
        }
        .Interrupted { return word.Term }
        .StepLimit {
            msg := regex.StepLimitMessage(&sc, out.step_limit) else {
                return runtime.InternalIn(env)
            }
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, msg)
        }
        .NoMatch {
            if global || sticky {
                set := StoreLastIndex(env, et, 0)
                if word.IsSentinel(set) {
                    return set
                }
            }
            return word.Null
        }
        .Matched | .TryJitLarge {}
    }

    caps := out.caps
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
    if !SaveBuiltinMatch(env, et, caps, match_start) {
        return runtime.InternalIn(env)
    }
    return BuildMatchResult(env, et, out.capture_count, out.named_groups, cached_sid, caps, match_start, last_index, snap_override, flags.has_indices)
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
