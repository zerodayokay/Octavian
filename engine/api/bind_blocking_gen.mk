// Why: embedders need compile-time validation and wrapper generation for off-carrier blocking host functions.
// What: gen BindBlocking, which emits <Fn>Desc, <Fn>BlockingWork, <Fn>Slow, and <Fn>Binding.
// How: inspects Mk parameter and return types at gen time, enforces blocking-safe value types, and wires pack/work/unpack calls.

import oct_exec.agents
import oct_heap.word

const ByteDot: u8 = 46
const ByteLBracket: u8 = 91

StripPrefixAndGenerics(text: str): str from text {
    bytes := text.AsBytes()
    var end := bytes.Len()
    for i in 0..bytes.Len() {
        if bytes[i] == ByteLBracket {
            end = i
            break
        }
    }
    var start := 0
    for i in 0..end {
        if bytes[i] == ByteDot {
            start = i + 1
        }
    }
    return text[start..end]
}

UnwrapRefType(t: Type): Type {
    if t.Kind() == TypeKind.Ref {
        return t.Elem()
    }
    return t
}

CheckBlockingRefusedName(base: str): ?str {
    if base == "Heap" {
        return some("B6: blocking host function refuses Heap parameter")
    }
    if base == "NoScript" {
        return some("B6: blocking host function refuses NoScript parameter")
    }
    if base == "Roots" {
        return some("B6: blocking host function refuses Roots parameter")
    }
    if base == "Local" {
        return some("B6: blocking host function refuses Local parameter")
    }
    if base == "Ref" || base == "RefValue" {
        return some("B6: blocking host function refuses Ref parameter")
    }
    if base == "SharedBytes" {
        return some("B6: blocking host function refuses SharedBytes parameter")
    }
    return none
}

ClassifyBlockingParam(g: mut Gen, p: Param): ?HostParamKind {
    t := p.Type()
    unwrapped := UnwrapRefType(t)
    base := StripPrefixAndGenerics(unwrapped.Text())
    if msg := CheckBlockingRefusedName(base) {
        g.Fail(msg)
        return none
    }
    if t.Kind() == TypeKind.Ref {
        g.Fail("B6: blocking host function refuses borrowed reference parameter")
        return none
    }
    if t.Kind() == TypeKind.Scalar {
        txt := t.Text()
        if txt == "bool" { return some(HostParamKind.Bool) }
        if txt == "i32" { return some(HostParamKind.I32) }
        if txt == "u32" { return some(HostParamKind.U32) }
        if txt == "i64" { return some(HostParamKind.I64) }
        if txt == "u64" { return some(HostParamKind.U64) }
        if txt == "f64" { return some(HostParamKind.F64) }
        if txt == "str" { return some(HostParamKind.Str) }
    }
    if t.Kind() == TypeKind.Slice && t.Text() == "[]u8" {
        return some(HostParamKind.ByteSlice)
    }
    g.Fail("B6: blocking host function accepts only bool, i32, u32, i64, u64, f64, str, and []u8 parameters")
    return none
}

ClassifyBlockingResult(g: mut Gen, r: Type): ?HostResultKind {
    unwrapped := UnwrapRefType(r)
    base := StripPrefixAndGenerics(unwrapped.Text())
    if msg := CheckBlockingRefusedName(base) {
        g.Fail(msg)
        return none
    }
    if r.Kind() == TypeKind.Ref {
        g.Fail("B6: blocking host function cannot return borrowed reference")
        return none
    }
    if r.Kind() == TypeKind.Scalar {
        txt := r.Text()
        if txt == "void" { return some(HostResultKind.Void) }
        if txt == "bool" { return some(HostResultKind.Bool) }
        if txt == "i32" { return some(HostResultKind.I32) }
        if txt == "u32" { return some(HostResultKind.U32) }
        if txt == "i64" { return some(HostResultKind.I64) }
        if txt == "u64" { return some(HostResultKind.U64) }
        if txt == "f64" { return some(HostResultKind.F64) }
        if txt == "str" { return some(HostResultKind.Str) }
    }
    if r.Kind() == TypeKind.Slice && r.Text() == "[]u8" {
        return some(HostResultKind.ByteSlice)
    }
    g.Fail("B6: blocking host function return type must be void, bool, i32, u32, i64, u64, f64, str, or []u8")
    return none
}

EmitBlockingEvalStmt(g: mut Gen, kind: HostParamKind, idx: u32, eval_var: Code, temp_slot: u64): Code {
    i_u32 := idx
    es := g.Fresh("es")
    match kind {
        .Bool {
            return quote {
                (sent: $es, val: $eval_var) := $(BlockingEvalBool)(env, fp, $(i_u32))
                if $es != $(word.Undefined) { return $es }
            }
        }
        .I32 {
            return quote {
                (sent: $es, val: $eval_var) := $(BlockingEvalI32)(env, fp, $(i_u32))
                if $es != $(word.Undefined) { return $es }
            }
        }
        .U32 {
            return quote {
                (sent: $es, val: $eval_var) := $(BlockingEvalU32)(env, fp, $(i_u32))
                if $es != $(word.Undefined) { return $es }
            }
        }
        .I64 {
            return quote {
                (sent: $es, val: $eval_var) := $(BlockingEvalI64)(env, fp, $(i_u32))
                if $es != $(word.Undefined) { return $es }
            }
        }
        .U64 {
            return quote {
                (sent: $es, val: $eval_var) := $(BlockingEvalU64)(env, fp, $(i_u32))
                if $es != $(word.Undefined) { return $es }
            }
        }
        .F64 {
            return quote {
                (sent: $es, val: $eval_var) := $(BlockingEvalF64)(env, fp, $(i_u32))
                if $es != $(word.Undefined) { return $es }
            }
        }
        .Str {
            _ = eval_var
            ts := temp_slot
            return quote {
                $es := $(BlockingEvalStrToTemp)(env, fp, $(i_u32), &t, $ts)
                if $es != $(word.Undefined) { return $es }
            }
        }
        .ByteSlice {
            _ = eval_var
            return quote {
                $es := $(BlockingCheckBytes)(&*env, fp, $(i_u32))
                if $es != 0 { return $(BlockingThrowCode)(env, $es) }
            }
        }
    }
}

EmitBlockingPackStmt(g: mut Gen, kind: HostParamKind, idx: u32, eval_var: Code, temp_slot: u64): Code {
    i_u32 := idx
    perr := g.Fresh("perr")
    match kind {
        .Bool {
            return quote { if err_code == 0 && !$(BlockingPackBool)($eval_var, mut buf) { err_code = 2 } }
        }
        .I32 {
            return quote { if err_code == 0 && !$(BlockingPackI32)($eval_var, mut buf) { err_code = 2 } }
        }
        .U32 {
            return quote { if err_code == 0 && !$(BlockingPackU32)($eval_var, mut buf) { err_code = 2 } }
        }
        .I64 {
            return quote { if err_code == 0 && !$(BlockingPackI64)($eval_var, mut buf) { err_code = 2 } }
        }
        .U64 {
            return quote { if err_code == 0 && !$(BlockingPackU64)($eval_var, mut buf) { err_code = 2 } }
        }
        .F64 {
            return quote { if err_code == 0 && !$(BlockingPackF64)($eval_var, mut buf) { err_code = 2 } }
        }
        .Str {
            _ = eval_var
            ts := temp_slot
            return quote {
                if err_code == 0 && !$(BlockingPackFlatStrFromTemp)(&*env, &arena, &t, $ts, mut buf) {
                    err_code = 2
                }
            }
        }
        .ByteSlice {
            _ = eval_var
            return quote {
                if err_code == 0 {
                    $perr := $(BlockingPackBytes)(&*env, fp, $(i_u32), mut buf)
                    if $perr != 0 {
                        err_code = $perr
                    }
                }
            }
        }
    }
}

EmitWorkUnpackExpr(kind: HostParamKind): Code {
    match kind {
        .Bool { return quote { $(BlockingBufBool)(&wb.p, mut off) } }
        .I32 { return quote { $(BlockingBufI32)(&wb.p, mut off) } }
        .U32 { return quote { $(BlockingBufU32)(&wb.p, mut off) } }
        .I64 { return quote { $(BlockingBufI64)(&wb.p, mut off) } }
        .U64 { return quote { $(BlockingBufU64)(&wb.p, mut off) } }
        .F64 { return quote { $(BlockingBufF64)(&wb.p, mut off) } }
        .Str { return quote { $(BlockingBufStr)(&wb.p, mut off) } }
        .ByteSlice { return quote { $(BlockingBufBytes)(&wb.p, mut off) } }
    }
}

EmitRetConvertFn(kind: HostResultKind): Code {
    match kind {
        .Void { return quote { $(BlockingRetVoidBytes) } }
        .Bool { return quote { $(BlockingRetBoolBytes) } }
        .I32 { return quote { $(BlockingRetI32Bytes) } }
        .U32 { return quote { $(BlockingRetU32Bytes) } }
        .I64 { return quote { $(BlockingRetI64Bytes) } }
        .U64 { return quote { $(BlockingRetU64Bytes) } }
        .F64 { return quote { $(BlockingRetF64Bytes) } }
        .Str { return quote { $(BlockingRetStrBytes) } }
        .ByteSlice { return quote { $(BlockingRetBytesSlice) } }
    }
}

ConcatSuffix(ar: &Arena, base: str, suffix: str): OutOfMemory!str from ar {
    ab := base.AsBytes()
    sb := suffix.AsBytes()
    var out := try ar.Slice[u8](ab.Len() + sb.Len())
    for i in 0..ab.Len() {
        out[i] = ab[i]
    }
    for j in 0..sb.Len() {
        out[ab.Len() + j] = sb[j]
    }
    return str.From(out[..]) else { "" }
}

EmitBlockingBinding(g: mut Gen, f: Method) {
    if f.Generic() {
        g.Fail("B6: BindBlocking refuses generic functions")
        return
    }
    if f.Receiver() != Receiver.Static {
        g.Fail("B6: BindBlocking requires a free function")
        return
    }
    params := f.Params()
    ar := g.Arena()
    var pkinds := List[HostParamKind].New(ar)
    for p in params {
        k := ClassifyBlockingParam(mut *g, p) else { return }
        pkinds.Push(k) else {
            g.Fail("B6: BindBlocking generator out of memory")
            return
        }
    }
    rkind := ClassifyBlockingResult(mut *g, f.Result()) else { return }

    name := f.Name()
    fname := g.Ident(name)
    desc_name := g.Ident(ConcatSuffix(ar, name, "Desc") else {
        g.Fail("B6: BindBlocking generator out of memory")
        return
    })
    slow_name := g.Ident(ConcatSuffix(ar, name, "Slow") else {
        g.Fail("B6: BindBlocking generator out of memory")
        return
    })
    work_name := g.Ident(ConcatSuffix(ar, name, "BlockingWork") else {
        g.Fail("B6: BindBlocking generator out of memory")
        return
    })
    bind_name := g.Ident(ConcatSuffix(ar, name, "Binding") else {
        g.Fail("B6: BindBlocking generator out of memory")
        return
    })

    var eval_stmts := g.Block()
    var pack_stmts := g.Block()
    var call_args := quote {}
    var work_stmts := g.Block()
    var str_slots: u64 = 0
    for idx in 0..pkinds.Len() {
        k := pkinds.Items()[idx]
        evar := g.Fresh("ev")
        var tslot: u64 = 0
        if k == HostParamKind.Str {
            tslot = str_slots
            str_slots = str_slots +% 1
        }
        eval_stmts.Add(EmitBlockingEvalStmt(mut *g, k, Trunc[u32](idx), evar, tslot))
        pack_stmts.Add(EmitBlockingPackStmt(mut *g, k, Trunc[u32](idx), evar, tslot))
        vname := g.Fresh("a")
        unpack := EmitWorkUnpackExpr(k)
        work_stmts.Add(quote { $vname := $unpack })
        if idx > 0 {
            call_args = call_args.Then(quote { , })
        }
        call_args = call_args.Then(vname)
    }
    if str_slots == 0 {
        str_slots = 1
    }

    ret_conv := EmitRetConvertFn(rkind)
    name_lit := g.Str(name)
    arity := Trunc[u32](pkinds.Len())

    var work_tail := quote {}
    match rkind {
        .Void {
            work_tail = quote {
                $fname($call_args)
                res := $(BlockingPackVoidResult)(wb.h)
                $(BlockingWorkBufFree)(wb)
                return res
            }
        }
        .Bool {
            work_tail = quote {
                res_val := $fname($call_args)
                res := $(BlockingPackBoolResult)(wb.h, res_val)
                $(BlockingWorkBufFree)(wb)
                return res
            }
        }
        .I32 {
            work_tail = quote {
                res_val := $fname($call_args)
                res := $(BlockingPackI32Result)(wb.h, res_val)
                $(BlockingWorkBufFree)(wb)
                return res
            }
        }
        .U32 {
            work_tail = quote {
                res_val := $fname($call_args)
                res := $(BlockingPackU32Result)(wb.h, res_val)
                $(BlockingWorkBufFree)(wb)
                return res
            }
        }
        .I64 {
            work_tail = quote {
                res_val := $fname($call_args)
                res := $(BlockingPackI64Result)(wb.h, res_val)
                $(BlockingWorkBufFree)(wb)
                return res
            }
        }
        .U64 {
            work_tail = quote {
                res_val := $fname($call_args)
                res := $(BlockingPackU64Result)(wb.h, res_val)
                $(BlockingWorkBufFree)(wb)
                return res
            }
        }
        .F64 {
            work_tail = quote {
                res_val := $fname($call_args)
                res := $(BlockingPackF64Result)(wb.h, res_val)
                $(BlockingWorkBufFree)(wb)
                return res
            }
        }
        .Str {
            work_tail = quote {
                res_val := $fname($call_args)
                res := $(BlockingPackStrResult)(wb.h, res_val)
                $(BlockingWorkBufFree)(wb)
                return res
            }
        }
        .ByteSlice {
            work_tail = quote {
                res_val := $fname($call_args)
                res := $(BlockingPackBytesResult)(wb.h, res_val)
                $(BlockingWorkBufFree)(wb)
                return res
            }
        }
    }

    g.Emit(quote {
        export const $desc_name: agents.HostFnDesc = $(MakeBlockingHostFnDesc)($name_lit, $arity)

        export $work_name(args: agents.BlockingCallArgs): agents.BlockingCallResult {
            var wb := $(BlockingWorkUnwrap)(args)
            var off := 0
            _ = off
            $work_stmts
            $work_tail
        }

        export $slow_name(env: mut agents.BlockingNativeEnv, fp: u64): u64 {
            pre := $(BlockingPrecheck)(env)
            if pre == 3 {
                return $(word.Term)
            }
            if pre != 0 {
                return $(BlockingThrowCode)(env, pre)
            }
            t := $(BlockingReserveTop)(env, $str_slots) else {
                return $(BlockingThrowRangeError)(env, "blocking host out of memory")
            }
            defer $(BlockingRelease)(env, t)
            $eval_stmts
            var err_code: u32 = 0
            if true {
                var arena := $(BlockingArgsArena)(&*env) else {
                    return $(BlockingThrowArenaError)(env)
                }
                defer arena.Free()
                var buf := List[u8].New(&arena)
                $pack_stmts
                if err_code == 0 {
                    err_code = $(BlockingEnqueueCall)(&*env, $name_lit, buf.Items())
                }
            }
            if err_code != 0 {
                return $(BlockingThrowCode)(env, err_code)
            }
            return $(BlockingAwaitAndConvert)(env, $ret_conv)
        }

        export $bind_name(): agents.HostFnBinding {
            return $(MakeBlockingHostFnBinding)($desc_name, $slow_name, $work_name)
        }
    })
}

/// Binds a `blocking` host function, enforcing parameter rules at gen time
/// and emitting `<Fn>Desc`, `<Fn>BlockingWork`, `<Fn>Slow`, and `<Fn>Binding` for `octavian` consumers.
export BindBlocking(g: mut Gen, f: Method) {
    EmitBlockingBinding(g, f)
}
