// Lexical-scope call-frame expression evaluation (`CDP Debugger.evaluateOnCallFrame`, D3`):
// reads live `SecNames` locals/captures/cells and `this` from a paused call frame (CS38-rooted in `Temps`),
// evaluates `expr` in that lexical scope, and propagates mutations back to mutable `Reg`/`Cell` slots.
// `const`/`using`/import bindings (`lumen.ImageNameIsConst`) are declared `const` in the wrapper and never written back
// (review `B-3`). Each binding's pre-evaluation value is snapshotted in a rooted array, and a binding is written back only
// when the wrapper's copy differs from it by `SameValue` (review `B-4`), so mutations a closure makes to the live slot
// during the evaluation are not clobbered by an unchanged stale copy.
// OCT: copy-in/copy-out, not a live alias: if the expression both assigns a binding and calls a closure that mutates the
// same slot, the expression's own assignment wins.

import oct_exec.runtime
import oct_front.lumen
import oct_heap.stack
import oct_heap.word
import oct_object.closure
import oct_object.string

// ASCII byte bounds used by `IsSafeEvalLocalName`.
const AsciiDollar: u8 = 0x24
const AsciiDigit0: u8 = 0x30
const AsciiDigit9: u8 = 0x39
const AsciiUpperA: u8 = 0x41
const AsciiUpperZ: u8 = 0x5A
const AsciiUnderscore: u8 = 0x5F
const AsciiLowerA: u8 = 0x61
const AsciiLowerZ: u8 = 0x7A
const AsciiMax: u8 = 0x7F

// Rooted `Temps` slot indices for `EvaluateOnCallFrameSplit`.
const EvalFrameSlotPending: u64 = 0
const EvalFrameSlotThis: u64 = 1
const EvalFrameSlotArgsArr: u64 = 2
const EvalFrameSlotExprStr: u64 = 3
const EvalFrameSlotFactoryOrRes: u64 = 4
const EvalFrameSlotWriteVal: u64 = 5
const EvalFrameSlotOldArr: u64 = 6
const EvalFrameSlotOldVal: u64 = 7

struct DebugFrameBinding {
    name: str
    place: lumen.NamePlace
    index: u32
    cap_kind: lumen.CaptureKind
    writable: bool
    // An immutable (`const`/`using`/import) binding: declared `const` in the wrapper, never written back.
    is_const: bool
}

IsAsciiIdentStart(b: u8): bool {
    return (b >= AsciiLowerA && b <= AsciiLowerZ) || (b >= AsciiUpperA && b <= AsciiUpperZ) || b == AsciiUnderscore || b == AsciiDollar || b > AsciiMax
}

IsAsciiIdentPart(b: u8): bool {
    return IsAsciiIdentStart(b) || (b >= AsciiDigit0 && b <= AsciiDigit9)
}

// True iff `name` can be declared as a `let <name>` lexical local inside the frame-eval wrapper without
// colliding with JS reserved keywords, `this`, `arguments`, or `eval`.
IsSafeEvalLocalName(name: str): bool {
    bs := name.AsBytes()
    if bs.Len() == 0 || !IsAsciiIdentStart(bs[0]) {
        return false
    }
    for i in 1..bs.Len() {
        if !IsAsciiIdentPart(bs[i]) {
            return false
        }
    }
    if name == "this" || name == "arguments" || name == "eval" || name == "let" || name == "const" || name == "var" ||
        name == "function" || name == "return" || name == "if" || name == "else" || name == "for" || name == "while" ||
        name == "do" || name == "switch" || name == "case" || name == "default" || name == "break" || name == "continue" ||
        name == "try" || name == "catch" || name == "finally" || name == "throw" || name == "new" || name == "delete" ||
        name == "typeof" || name == "void" || name == "in" || name == "instanceof" || name == "with" || name == "debugger" ||
        name == "class" || name == "extends" || name == "super" || name == "import" || name == "export" || name == "enum" ||
        name == "await" || name == "yield" || name == "true" || name == "false" || name == "null" ||
        name == "implements" || name == "interface" || name == "package" || name == "private" || name == "protected" ||
        name == "public" || name == "static" {
        return false
    }
    return true
}

// Reads the live initialized JS value of binding `(place, index, cap_kind)` in frame `fp`, or `none` if TDZ/uninitialized.
ReadDebugFrameSlot(
    vs: &stack.VmStack,
    s: mut string.StrHeap,
    fp: u64,
    place: lumen.NamePlace,
    index: u32,
    cap_kind: lumen.CaptureKind,
): ?word.Value {
    match place {
        lumen.NamePlace.Private { return none }
        lumen.NamePlace.Reg {
            v := vs.ReadReg(fp, index)
            if word.IsSentinel(v) || closure.IsTdz(v) {
                return none
            }
            return some(v)
        }
        lumen.NamePlace.Cell {
            h := runtime.HeapOf(s)
            cw := vs.ReadReg(fp, index)
            if !word.IsObject(cw) {
                return none
            }
            c_idx := word.RefIndex(cw)
            if h.ShapeId(c_idx) != closure.CellLayout {
                return none
            }
            v := closure.LoadCell(&h, c_idx)
            if word.IsSentinel(v) || closure.IsTdz(v) {
                return none
            }
            return some(v)
        }
        lumen.NamePlace.Capture {
            h := runtime.HeapOf(s)
            callee := vs.ReadFrameCell(fp, stack.CellCallee)
            if !word.IsObject(callee) {
                return none
            }
            cw := closure.LoadCaptureAny(h.Cage(), h.Blocks(), word.RefIndex(callee), index)
            match cap_kind {
                lumen.CaptureKind.Value {
                    if word.IsSentinel(cw) || closure.IsTdz(cw) {
                        return none
                    }
                    return some(cw)
                }
                lumen.CaptureKind.Cell {
                    if !word.IsObject(cw) {
                        return none
                    }
                    c_idx := word.RefIndex(cw)
                    if h.ShapeId(c_idx) != closure.CellLayout {
                        return none
                    }
                    v := closure.LoadCell(&h, c_idx)
                    if word.IsSentinel(v) || closure.IsTdz(v) {
                        return none
                    }
                    return some(v)
                }
                lumen.CaptureKind.ImportCell {
                    return none
                }
            }
        }
    }
}

// Writes rooted `t[val_slot]` back to a mutable `Reg` or `Cell` (local or captured) slot of paused frame `fp`.
WriteDebugFrameSlotRooted(
    env: mut runtime.Env,
    t: &runtime.Temps,
    val_slot: u64,
    fp: u64,
    b: &DebugFrameBinding,
) {
    if !b.writable {
        return
    }
    chk := t.Load(&*env.vs, val_slot)
    if word.IsSentinel(chk) || closure.IsTdz(chk) {
        return
    }
    match b.place {
        lumen.NamePlace.Private { return }
        lumen.NamePlace.Reg {
            env.vs.WriteReg(fp, b.index, t.Load(&*env.vs, val_slot))
        }
        lumen.NamePlace.Cell {
            var h := runtime.HeapOf(mut *env.s)
            cw := env.vs.ReadReg(fp, b.index)
            if !word.IsObject(cw) {
                return
            }
            c_idx := word.RefIndex(cw)
            if h.ShapeId(c_idx) == closure.CellLayout {
                _ = closure.StoreCell(mut h, c_idx, t.Load(&*env.vs, val_slot))
            }
        }
        lumen.NamePlace.Capture {
            if b.cap_kind != lumen.CaptureKind.Cell {
                return
            }
            var h := runtime.HeapOf(mut *env.s)
            callee := env.vs.ReadFrameCell(fp, stack.CellCallee)
            if !word.IsObject(callee) {
                return
            }
            cw := closure.LoadCaptureAny(h.Cage(), h.Blocks(), word.RefIndex(callee), b.index)
            if !word.IsObject(cw) {
                return
            }
            c_idx := word.RefIndex(cw)
            if h.ShapeId(c_idx) == closure.CellLayout {
                _ = closure.StoreCell(mut h, c_idx, t.Load(&*env.vs, val_slot))
            }
        }
    }
}

DebugEvalPushStr(buf: mut List[u8], s: str): OutOfMemory!void {
    for b in s.AsBytes() {
        try buf.Push(b)
    }
}

DebugEvalHasName(bindings: []DebugFrameBinding, candidate: str): bool {
    for b in bindings {
        if b.name == candidate {
            return true
        }
    }
    return false
}

// Picks a synthetic wrapper identifier based on `base` that does not collide with any binding in `bindings`.
PickEvalHelperName(a: &Arena, bindings: []DebugFrameBinding, base: str): OutOfMemory!str from a {
    var name := try a.Dup(base)
    for DebugEvalHasName(bindings, name) {
        name = try a.Fmt("{n}_", (n: name))
    }
    return name
}

/// Returns true iff `err` from `EvaluateOnCallFrameSplit` indicates a missing/invalid call frame id.
export IsEvalFrameRefused(err: EvalError): bool {
    return match err {
        runtime.ScriptRefused { true }
        _ { false }
    }
}

/// Evaluates `expr` on paused call frame `frame_id` (`CDP Debugger.evaluateOnCallFrame`, D3`):
/// resolves `(fn_index, fp)` via `CollectDebugCallFramesMeta`, fails cleanly on invalid `frame_id`,
/// binds live `SecNames` locals/captures/cells and `this` into the evaluation scope (CS38-rooted in `Temps`),
/// and propagates mutations back to mutable `Reg`/`Cell` slots on normal completion.
export EvaluateOnCallFrameSplit(
    env: mut runtime.Env,
    meta: &DebugSessionMeta,
    a: &Arena,
    frame_id: u32,
    expr: str,
): EvalError!word.Value {
    hs := env.script else {
        fail runtime.ScriptRefused(why: runtime.Refusal.Generator)
    }
    var sc := try a.Sub()
    defer sc.Free()

    frames := try CollectDebugCallFramesMeta(&*env, meta, &sc)
    var found := false
    var target_fn: u32 = 0
    var target_fp: u64 = 0
    for fr in frames.Items() {
        if fr.frame_id == frame_id {
            found = true
            target_fn = fr.fn_index
            target_fp = fr.fp
            break
        }
    }
    if !found {
        fail runtime.ScriptRefused(why: runtime.Refusal.Verifier)
    }

    var is_strict := false
    var bindings := List[DebugFrameBinding].New(&sc)
    var this_override: ?DebugFrameBinding = none

    if img := env.code.States().Verified(target_fn) {
        img_bytes := img.Bytes()
        if fmeta := lumen.ImageFunction(img_bytes) {
            is_strict = fmeta.strict
        }
        name_count := lumen.ImageNameCount(img_bytes)
        for ni in 0..name_count {
            slot := lumen.ImageName(img_bytes, ni) else { continue }
            is_const := lumen.ImageNameIsConst(img_bytes, ni)
            var cap_kind := lumen.CaptureKind.Value
            var writable := !is_const
            match slot.place {
                lumen.NamePlace.Capture {
                    cd := lumen.ImageCapture(img_bytes, int(slot.index)) else { continue }
                    cap_kind = cd.kind
                    writable = !is_const && cd.kind == lumen.CaptureKind.Cell
                }
                _ {}
            }
            _ = ReadDebugFrameSlot(&*env.vs, mut *env.s, target_fp, slot.place, slot.index, cap_kind) else { continue }
            cl := env.s.Cells()
            span := cl.SpanOf(slot.atom) else { continue }
            raw := cl.SpanBytes(span) else { continue }
            var ok_utf8 := true
            nm_raw := str.From(raw) else {
                ok_utf8 = false
                ""
            }
            if !ok_utf8 {
                continue
            }
            if nm_raw == "this" {
                this_override = some(DebugFrameBinding(
                    name: "this",
                    place: slot.place,
                    index: slot.index,
                    cap_kind: cap_kind,
                    writable: false,
                    is_const: true,
                ))
                continue
            }
            if !IsSafeEvalLocalName(nm_raw) {
                continue
            }
            nm := try sc.Dup(nm_raw)
            var dup_idx: int = -1
            for bi in 0..bindings.Len() {
                if bindings.Items()[bi].name == nm {
                    dup_idx = bi
                    break
                }
            }
            entry := DebugFrameBinding(
                name: nm,
                place: slot.place,
                index: slot.index,
                cap_kind: cap_kind,
                writable: writable,
                is_const: is_const,
            )
            if dup_idx >= 0 {
                bindings.ItemsMut()[dup_idx] = entry
            } else {
                try bindings.Push(entry)
            }
        }
    }

    saved_fp := env.s.agent_cx.lumen_fp
    saved_pc := env.s.agent_cx.lumen_pc
    saved_code := env.s.agent_cx.code
    saved_pending := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    t := runtime.ReserveTopWith(
        env,
        &[
            saved_pending,
            word.Undefined,
            word.Undefined,
            word.Undefined,
            word.Undefined,
            word.Undefined,
            word.Undefined,
            word.Undefined,
        ],
    ) else {
        fail OutOfMemory
    }
    defer {
        env.s.agent_cx.pending = t.Load(&*env.vs, EvalFrameSlotPending)
        runtime.Release(env, t)
        env.s.agent_cx.lumen_fp = saved_fp
        env.s.agent_cx.lumen_pc = saved_pc
        env.s.agent_cx.code = saved_code
    }

    // Resolve and root `this` directly into `t[EvalFrameSlotThis]` (CS38-safe).
    var resolved_this := env.vs.ReadReg(target_fp, 0)
    if word.IsSentinel(resolved_this) || closure.IsTdz(resolved_this) {
        resolved_this = word.Undefined
    }
    t.Store(mut *env.vs, EvalFrameSlotThis, resolved_this)
    if tov := this_override {
        if tv := ReadDebugFrameSlot(&*env.vs, mut *env.s, target_fp, tov.place, tov.index, tov.cap_kind) {
            t.Store(mut *env.vs, EvalFrameSlotThis, tv)
        }
    }

    arr := runtime.NewArrayIn(env)
    if word.IsSentinel(arr) {
        if arr == word.Term {
            fail runtime.ScriptTerminated
        }
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    t.Store(mut *env.vs, EvalFrameSlotArgsArr, arr)
    old_arr := runtime.NewArrayIn(env)
    if word.IsSentinel(old_arr) {
        if old_arr == word.Term {
            fail runtime.ScriptTerminated
        }
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    t.Store(mut *env.vs, EvalFrameSlotOldArr, old_arr)

    // Copies each binding's live value into the wrapper's argument array and into the private pre-evaluation
    // snapshot (B-4), rooted in `t[EvalFrameSlotWriteVal]` across both stores (CS38).
    b_items := bindings.Items()
    for bi in 0..b_items.Len() {
        b := b_items[bi]
        cur_v := ReadDebugFrameSlot(&*env.vs, mut *env.s, target_fp, b.place, b.index, b.cap_kind) else { word.Undefined }
        t.Store(mut *env.vs, EvalFrameSlotWriteVal, cur_v)
        for dst in [EvalFrameSlotArgsArr, EvalFrameSlotOldArr] {
            sv := runtime.GenericSetKeyed(
                env,
                t.Load(&*env.vs, dst),
                SyncBoxU32(Trunc[u32](bi)),
                t.Load(&*env.vs, EvalFrameSlotWriteVal),
                true,
            )
            if word.IsSentinel(sv) {
                if sv == word.Term {
                    fail runtime.ScriptTerminated
                }
                fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
            }
        }
    }

    expr_str := CapiNewStringInEnv(env, expr.AsBytes()) else {
        fail OutOfMemory
    }
    t.Store(mut *env.vs, EvalFrameSlotExprStr, expr_str)

    s_param := try PickEvalHelperName(&sc, b_items, "__oct_dbg_s__")
    a_param := try PickEvalHelperName(&sc, b_items, "__oct_dbg_a__")
    var src_buf := List[u8].New(&sc)
    try DebugEvalPushStr(mut src_buf, "(function(")
    try DebugEvalPushStr(mut src_buf, s_param)
    try DebugEvalPushStr(mut src_buf, ", ")
    try DebugEvalPushStr(mut src_buf, a_param)
    try DebugEvalPushStr(mut src_buf, ") {")
    if is_strict {
        try DebugEvalPushStr(mut src_buf, " \"use strict\";")
    }
    for bi in 0..b_items.Len() {
        kw := if b_items[bi].is_const { "const" } else { "let" }
        decl := try sc.Fmt(" {kw} {nm} = {ap}[{ix}];", (kw: kw, nm: b_items[bi].name, ap: a_param, ix: bi))
        try DebugEvalPushStr(mut src_buf, decl)
    }
    if b_items.Len() > 0 {
        try DebugEvalPushStr(mut src_buf, " try { return eval(")
        try DebugEvalPushStr(mut src_buf, s_param)
        try DebugEvalPushStr(mut src_buf, "); } finally {")
        for bi in 0..b_items.Len() {
            if b_items[bi].writable {
                wb := try sc.Fmt(" {ap}[{ix}] = {nm};", (ap: a_param, ix: bi, nm: b_items[bi].name))
                try DebugEvalPushStr(mut src_buf, wb)
            }
        }
        try DebugEvalPushStr(mut src_buf, " }")
    } else {
        try DebugEvalPushStr(mut src_buf, " return eval(")
        try DebugEvalPushStr(mut src_buf, s_param)
        try DebugEvalPushStr(mut src_buf, ");")
    }
    try DebugEvalPushStr(mut src_buf, " })")
    wrapper_src := str.From(src_buf.Items()) else {
        fail runtime.ScriptRefused(why: runtime.Refusal.Generator)
    }

    wrapper_fn := try runtime.ScriptEvaluation(env, &hs.code, &sc, "<eval-frame>", wrapper_src)
    t.Store(mut *env.vs, EvalFrameSlotFactoryOrRes, wrapper_fn)

    res := runtime.Call(
        env,
        t.Load(&*env.vs, EvalFrameSlotFactoryOrRes),
        t.Load(&*env.vs, EvalFrameSlotThis),
        &[t.Load(&*env.vs, EvalFrameSlotExprStr), t.Load(&*env.vs, EvalFrameSlotArgsArr)],
    )
    if word.IsSentinel(res) {
        if res == word.Term {
            fail runtime.ScriptTerminated
        }
        fail runtime.ScriptThrow(phase: runtime.Phase.Runtime)
    }
    t.Store(mut *env.vs, EvalFrameSlotFactoryOrRes, res)

    for bi in 0..b_items.Len() {
        b := b_items[bi]
        if !b.writable {
            continue
        }
        updated := runtime.GenericGetKeyed(env, t.Load(&*env.vs, EvalFrameSlotArgsArr), SyncBoxU32(Trunc[u32](bi)))
        if word.IsSentinel(updated) {
            env.s.agent_cx.pending = word.Undefined
            continue
        }
        t.Store(mut *env.vs, EvalFrameSlotWriteVal, updated)
        old := runtime.GenericGetKeyed(env, t.Load(&*env.vs, EvalFrameSlotOldArr), SyncBoxU32(Trunc[u32](bi)))
        if word.IsSentinel(old) {
            env.s.agent_cx.pending = word.Undefined
            continue
        }
        t.Store(mut *env.vs, EvalFrameSlotOldVal, old)
        // B-4: an unchanged copy is not written back, so a closure's mutation of the live slot survives.
        same := try runtime.SameValue(
            mut *env.s,
            t.Load(&*env.vs, EvalFrameSlotWriteVal),
            t.Load(&*env.vs, EvalFrameSlotOldVal),
        )
        if same {
            continue
        }
        WriteDebugFrameSlotRooted(env, &t, EvalFrameSlotWriteVal, target_fp, &b)
    }
    return t.Load(&*env.vs, EvalFrameSlotFactoryOrRes)
}
