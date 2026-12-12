// Why: embedders need zero-boilerplate compile-time generation of type-checked synchronous JS-to-Mk host function bindings.
// What: ErrorKind, HostThrow, SyncHostFnBinding, MakeSyncHostFnDesc, MakeSyncHostFnBinding, MakeSyncHostFnBindingRaw, and gen Bind.
// How: reflects on the Mk function signature at compile time, rejects borrowing []u8 if the function may run script or collect, and emits slow and optional unboxed fast wrappers.

import oct_exec.agents
import oct_exec.runtime
import oct_object.string

/// Re-exported JS error kind for host functions returning `HostThrow!T`.
export type ErrorKind = runtime.ErrorKind

/// Error returned by a synchronous bound host function (`gen octavian.Bind`) to throw a JS error.
export error HostThrow(kind: runtime.ErrorKind, msg: str)

/// Synchronous host function binding pairing its descriptor, JS slow native entry, and fast-entry tag.
export type SyncHostFnBinding = agents.SyncHostFnBinding

/// Throws a `HostThrow` error on `env` and returns `word.Exc`.
export SyncThrowHostErr(env: mut runtime.Env, err: HostThrow): u64 {
    match err {
        HostThrow(kind: ek, msg: em) {
            return SyncThrow(env, ek, em)
        }
    }
}

/// Allocates a `HostThrow` message into `s_heap` prior to freeing temporary string scratch arenas.
export SyncBoxHostErrMsg(s_heap: mut string.StrHeap, err: HostThrow): (kind: runtime.ErrorKind, msg_w: u64) {
    match err {
        HostThrow(kind: ek, msg: em) {
            w := SyncBoxStrInHeap(s_heap, em) else { SyncUndefinedVal }
            return (kind: ek, msg_w: w)
        }
    }
}

/// Direct entry point for eligible synchronous host calls.
export type HostFastFn = runtime.HostFastFn

// ---- `gen octavian.Bind(...)` compile-time type inspection & emitter (`06 B6`-`B9`, `O13`) ----

enum SyncParamKind {
    CtxEnv
    CtxHeap
    Bool
    I32
    U32
    I64
    U64
    F64
    Value
    Str
    ByteSlice
    SharedBytes
}

enum SyncResultKind {
    Void
    Bool
    I32
    U32
    I64
    U64
    F64
    Value
    Str
    ByteSlice
}

ClassifySyncParam(g: mut Gen, p: Param): ?SyncParamKind {
    t := p.Type()
    unwrapped := UnwrapRefType(t)
    base := StripPrefixAndGenerics(unwrapped.Text())
    if t.Kind() == TypeKind.Ref {
        if base == "Env" || base == "NativeEnv" {
            if !t.IsMut() {
                g.Fail("B6: Env parameter in Bind must be `mut runtime.Env` / `mut octavian.NativeEnv`")
                return none
            }
            return some(SyncParamKind.CtxEnv)
        }
        if base == "Heap" {
            return some(SyncParamKind.CtxHeap)
        }
        g.Fail("B6: unsupported borrowed reference parameter in Bind")
        return none
    }
    if base == "SharedBytes" {
        return some(SyncParamKind.SharedBytes)
    }
    if base == "JsValue" || base == "Value" {
        return some(SyncParamKind.Value)
    }
    if t.Kind() == TypeKind.Scalar {
        txt := t.Text()
        if txt == "bool" { return some(SyncParamKind.Bool) }
        if txt == "i32" { return some(SyncParamKind.I32) }
        if txt == "u32" { return some(SyncParamKind.U32) }
        if txt == "i64" { return some(SyncParamKind.I64) }
        if txt == "u64" { return some(SyncParamKind.U64) }
        if txt == "f64" { return some(SyncParamKind.F64) }
        if txt == "str" { return some(SyncParamKind.Str) }
    }
    if t.Kind() == TypeKind.Slice && t.Text() == "[]u8" {
        return some(SyncParamKind.ByteSlice)
    }
    g.Fail("B6: unsupported parameter type in Bind (supported: bool, i32, u32, i64, u64, f64, JsValue, str, []u8, SharedBytes, &Heap, mut NativeEnv)")
    return none
}

ClassifySyncValueResult(g: mut Gen, t: Type): ?SyncResultKind {
    if t.Kind() == TypeKind.Void {
        return some(SyncResultKind.Void)
    }
    base := StripPrefixAndGenerics(t.Text())
    if base == "JsValue" || base == "Value" {
        return some(SyncResultKind.Value)
    }
    if t.Kind() == TypeKind.Scalar {
        txt := t.Text()
        if txt == "void" { return some(SyncResultKind.Void) }
        if txt == "bool" { return some(SyncResultKind.Bool) }
        if txt == "i32" { return some(SyncResultKind.I32) }
        if txt == "u32" { return some(SyncResultKind.U32) }
        if txt == "i64" { return some(SyncResultKind.I64) }
        if txt == "u64" { return some(SyncResultKind.U64) }
        if txt == "f64" { return some(SyncResultKind.F64) }
        if txt == "str" { return some(SyncResultKind.Str) }
    }
    if t.Kind() == TypeKind.Slice && t.Text() == "[]u8" {
        return some(SyncResultKind.ByteSlice)
    }
    g.Fail("B6: unsupported result type in Bind (supported: void, bool, i32, u32, i64, u64, f64, JsValue, str, []u8, or Throw!T)")
    return none
}

IsFastScalarParam(k: SyncParamKind): bool {
    return match k {
        SyncParamKind.CtxHeap { true }
        SyncParamKind.Bool { true }
        SyncParamKind.I32 { true }
        SyncParamKind.U32 { true }
        SyncParamKind.I64 { true }
        SyncParamKind.U64 { true }
        SyncParamKind.F64 { true }
        _ { false }
    }
}

IsFastCallParam(k: SyncParamKind): bool {
    return match k {
        SyncParamKind.CtxHeap | SyncParamKind.Bool | SyncParamKind.I32 | SyncParamKind.U32 |
            SyncParamKind.I64 | SyncParamKind.U64 | SyncParamKind.F64 | SyncParamKind.Value |
            SyncParamKind.Str { true }
        _ { false }
    }
}

FastCallArgGuardNibble(k: SyncParamKind): u64 {
    return match k {
        SyncParamKind.I32 | SyncParamKind.U32 | SyncParamKind.I64 | SyncParamKind.U64 | SyncParamKind.F64 {
            u64(runtime.HostFastArgNumber)
        }
        SyncParamKind.Str { u64(runtime.HostFastArgString) }
        _ { u64(runtime.HostFastArgAny) }
    }
}

IsFastScalarResult(k: SyncResultKind): bool {
    return match k {
        SyncResultKind.Void { true }
        SyncResultKind.Bool { true }
        SyncResultKind.I32 { true }
        SyncResultKind.U32 { true }
        SyncResultKind.I64 { true }
        SyncResultKind.U64 { true }
        SyncResultKind.F64 { true }
        _ { false }
    }
}

EmitSyncBoxExpr(rkind: SyncResultKind, res_var: Code): Code {
    return match rkind {
        SyncResultKind.Void { quote { $(SyncUndefinedVal) } }
        SyncResultKind.Bool { quote { $(SyncBoxBool)($res_var) } }
        SyncResultKind.I32 { quote { $(SyncBoxI32)($res_var) } }
        SyncResultKind.U32 { quote { $(SyncBoxU32)($res_var) } }
        SyncResultKind.I64 { quote { $(SyncBoxI64)($res_var) } }
        SyncResultKind.U64 { quote { $(SyncBoxU64)($res_var) } }
        SyncResultKind.F64 { quote { $(SyncBoxF64)($res_var) } }
        SyncResultKind.Value { quote { $res_var.raw } }
        SyncResultKind.Str { quote { $(SyncBoxStr)(env, $res_var) } }
        SyncResultKind.ByteSlice { quote { $(SyncBoxBytes)(env, $res_var) } }
    }
}

EmitSyncParamTypeCode(k: SyncParamKind): Code {
    return match k {
        SyncParamKind.Bool { quote { bool } }
        SyncParamKind.I32 { quote { i32 } }
        SyncParamKind.U32 { quote { u32 } }
        SyncParamKind.I64 { quote { i64 } }
        SyncParamKind.U64 { quote { u64 } }
        SyncParamKind.F64 { quote { f64 } }
        SyncParamKind.Value { quote { u64 } }
        _ { quote { u64 } }
    }
}

EmitSyncResultTypeCode(k: SyncResultKind): Code {
    return match k {
        SyncResultKind.Void { quote { void } }
        SyncResultKind.Bool { quote { bool } }
        SyncResultKind.I32 { quote { i32 } }
        SyncResultKind.U32 { quote { u32 } }
        SyncResultKind.I64 { quote { i64 } }
        SyncResultKind.U64 { quote { u64 } }
        SyncResultKind.F64 { quote { f64 } }
        SyncResultKind.Value { quote { u64 } }
        _ { quote { u64 } }
    }
}

EmitSyncBinding(g: mut Gen, f: Method) {
    if f.Generic() {
        g.Fail("B6: Bind refuses generic functions")
        return
    }
    if f.Receiver() != Receiver.Static {
        g.Fail("B6: Bind requires a free function")
        return
    }
    params := f.Params()
    ar := g.Arena()
    var pkinds := List[SyncParamKind].New(ar)
    var may_collect := false
    var may_run_script := false
    var has_env_ctx := false
    var has_byte_slice := false
    var has_str := false
    var has_heap_ctx := false
    var js_arity: u32 = 0
    for p in params {
        k := ClassifySyncParam(mut *g, p) else { return }
        pkinds.Push(k) else {
            g.Fail("B6: Bind generator out of memory")
            return
        }
        match k {
            .CtxEnv {
                has_env_ctx = true
                may_collect = true
                may_run_script = true
            }
            .CtxHeap {
                has_heap_ctx = true
            }
            .ByteSlice {
                has_byte_slice = true
                js_arity = js_arity +% 1
            }
            .Str {
                has_str = true
                js_arity = js_arity +% 1
            }
            _ {
                js_arity = js_arity +% 1
            }
        }
    }
    // B8: `[]u8` borrows live cage bytes directly during the host call and is refused whenever the host body itself
    // may run script or collect (`mut NativeEnv`). Return-value boxing (`str`/`[]u8`) runs after the borrow ends.
    if has_byte_slice && (may_run_script || has_env_ctx) {
        g.Fail("B8: []u8 parameter refused when bound host function may run script or collect (takes mut NativeEnv)")
        return
    }

    res_t := f.Result()
    var may_throw := false
    var is_host_throw := false
    var ok_t := res_t
    if res_t.Kind() == TypeKind.Fallible {
        may_throw = true
        ok_t = res_t.Elem()
        rtxt := res_t.Text()
        if rtxt.Len() >= 9 {
            // Check if error part is HostThrow (carries kind + msg) vs bare Throw (pending exception).
            for i in 0..(rtxt.Len() - 8) {
                if rtxt[i..(i + 9)] == "HostThrow" {
                    is_host_throw = true
                    break
                }
            }
        }
    }
    rkind := ClassifySyncValueResult(mut *g, ok_t) else { return }
    if rkind == SyncResultKind.Str || rkind == SyncResultKind.ByteSlice {
        may_collect = true
    }

    // CT2.2 unboxed Mk-to-Mk fast entry (`<Fn>Fast`): pure scalars + optional `&Heap`, non-throwing.
    var unboxed_fast_ok := !may_collect && !may_run_script && !may_throw && IsFastScalarResult(rkind)
    if unboxed_fast_ok {
        for k in pkinds.Items() {
            if !IsFastScalarParam(k) {
                unboxed_fast_ok = false
                break
            }
        }
    }
    // Live Helios zero-`VmStack` `CallFast` trampoline (`<Fn>FastCall`):
    // allows non-collecting, non-script functions over scalars, `JsValue`, `str`, `&Heap`, and `HostThrow`.
    var fast_ok := !may_collect && !may_run_script && js_arity <= runtime.HostFastMaxGuardedArgs &&
        (IsFastScalarResult(rkind) || rkind == SyncResultKind.Value)
    var arg_guards: u64 = 0
    if fast_ok {
        var g_idx: u32 = 0
        for k in pkinds.Items() {
            if !IsFastCallParam(k) {
                fast_ok = false
                break
            }
            if k != SyncParamKind.CtxHeap && k != SyncParamKind.CtxEnv {
                nib := FastCallArgGuardNibble(k)
                arg_guards = arg_guards | (nib << (u64(g_idx) *% runtime.HostFastArgGuardBits))
                g_idx = g_idx +% 1
            }
        }
    }

    name := f.Name()
    fname := g.Ident(name)
    desc_name := g.Ident(ConcatSuffix(ar, name, "Desc") else {
        g.Fail("B6: Bind generator out of memory")
        return
    })
    slow_name := g.Ident(ConcatSuffix(ar, name, "Slow") else {
        g.Fail("B6: Bind generator out of memory")
        return
    })
    bind_name := g.Ident(ConcatSuffix(ar, name, "Binding") else {
        g.Fail("B6: Bind generator out of memory")
        return
    })
    sync_bind_name := g.Ident(ConcatSuffix(ar, name, "SyncBinding") else {
        g.Fail("B6: Bind generator out of memory")
        return
    })
    fast_name := g.Ident(ConcatSuffix(ar, name, "Fast") else {
        g.Fail("B6: Bind generator out of memory")
        return
    })
    fast_call_name := g.Ident(ConcatSuffix(ar, name, "FastCall") else {
        g.Fail("B6: Bind generator out of memory")
        return
    })

    // Phase 1: evaluate/coerce JS arguments (before borrowing any live cage byte/string views!).
    var coerce_stmts := g.Block()
    var resolve_non_str_stmts := g.Block()
    var borrow_non_str_stmts := g.Block()
    var borrow_str_stmts := g.Block()
    needs_copied_str := may_collect || rkind == SyncResultKind.Str || rkind == SyncResultKind.ByteSlice || is_host_throw
    var call_args := quote {}
    var str_slots: u64 = 0
    var js_idx: u32 = 0
    var heap_var := g.Fresh("h")
    var has_arg := false

    for idx in 0..pkinds.Len() {
        k := pkinds.Items()[idx]
        var arg_code := quote {}
        match k {
            .CtxEnv {
                arg_code = quote { env }
            }
            .CtxHeap {
                arg_code = quote { &$heap_var }
            }
            .Bool {
                v := g.Fresh("a")
                es := g.Fresh("es")
                i_u32 := js_idx
                js_idx = js_idx +% 1
                coerce_stmts.Add(quote {
                    (sent: $es, val: $v) := $(BlockingEvalBool)(env, fp, $i_u32)
                    if $es != $(SyncUndefinedVal) { return $es }
                })
                arg_code = v
            }
            .I32 {
                v := g.Fresh("a")
                es := g.Fresh("es")
                i_u32 := js_idx
                js_idx = js_idx +% 1
                coerce_stmts.Add(quote {
                    (sent: $es, val: $v) := $(BlockingEvalI32)(env, fp, $i_u32)
                    if $es != $(SyncUndefinedVal) { return $es }
                })
                arg_code = v
            }
            .U32 {
                v := g.Fresh("a")
                es := g.Fresh("es")
                i_u32 := js_idx
                js_idx = js_idx +% 1
                coerce_stmts.Add(quote {
                    (sent: $es, val: $v) := $(BlockingEvalU32)(env, fp, $i_u32)
                    if $es != $(SyncUndefinedVal) { return $es }
                })
                arg_code = v
            }
            .I64 {
                v := g.Fresh("a")
                es := g.Fresh("es")
                i_u32 := js_idx
                js_idx = js_idx +% 1
                coerce_stmts.Add(quote {
                    (sent: $es, val: $v) := $(BlockingEvalI64)(env, fp, $i_u32)
                    if $es != $(SyncUndefinedVal) { return $es }
                })
                arg_code = v
            }
            .U64 {
                v := g.Fresh("a")
                es := g.Fresh("es")
                i_u32 := js_idx
                js_idx = js_idx +% 1
                coerce_stmts.Add(quote {
                    (sent: $es, val: $v) := $(BlockingEvalU64)(env, fp, $i_u32)
                    if $es != $(SyncUndefinedVal) { return $es }
                })
                arg_code = v
            }
            .F64 {
                v := g.Fresh("a")
                es := g.Fresh("es")
                i_u32 := js_idx
                js_idx = js_idx +% 1
                coerce_stmts.Add(quote {
                    (sent: $es, val: $v) := $(BlockingEvalF64)(env, fp, $i_u32)
                    if $es != $(SyncUndefinedVal) { return $es }
                })
                arg_code = v
            }
            .Value {
                v := g.Fresh("a")
                i_u32 := js_idx
                js_idx = js_idx +% 1
                // Load after all coercions so GC during arg coercion never leaves a stale word (`CS38`, `[B-2]`).
                borrow_non_str_stmts.Add(quote {
                    $v := $(SyncEvalJsValue)(&*env, fp, $i_u32)
                })
                arg_code = v
            }
            .Str {
                v := g.Fresh("a")
                es := g.Fresh("es")
                i_u32 := js_idx
                js_idx = js_idx +% 1
                ts := str_slots
                str_slots = str_slots +% 1
                coerce_stmts.Add(quote {
                    $es := $(BlockingEvalStrToTemp)(env, fp, $i_u32, &t, $ts)
                    if $es != $(SyncUndefinedVal) { return $es }
                })
                if needs_copied_str {
                    borrow_str_stmts.Add(quote {
                        $v := $(SyncDecodeStrCopied)(&*env.s, &*env.vs, &str_ar, &t, $ts) else {
                            str_ar.Free()
                            return $(BlockingThrowRangeError)(env, "host string decode failed")
                        }
                    })
                } else {
                    borrow_str_stmts.Add(quote {
                        $v := $(SyncDecodeStrFromTempDisjoint)(env.s.c, &*env.s.bt, &*env.vs, &str_ar, &t, $ts, false) else {
                            str_ar.Free()
                            return $(BlockingThrowRangeError)(env, "host string decode failed")
                        }
                    })
                }
                arg_code = v
            }
            .ByteSlice {
                v := g.Fresh("a")
                loc := g.Fresh("bl")
                es := g.Fresh("es")
                i_u32 := js_idx
                js_idx = js_idx +% 1
                resolve_non_str_stmts.Add(quote {
                    $loc := $(SyncResolveUnsharedBytes)(&*env, fp, $i_u32)
                    if $loc.err != 0 {
                        return $(SyncThrowBufferTypeError)(env, "host []u8 argument requires attached unshared ArrayBuffer, TypedArray, or DataView")
                    }
                })
                borrow_non_str_stmts.Add(quote {
                    (err: $es, data: $v) := $(SyncViewUnsharedBytes)(env.s.c, &*env.s.bt, &*env.jobs, $loc)
                    if $es != 0 {
                        return $(SyncThrowBufferTypeError)(env, "host []u8 argument requires attached unshared ArrayBuffer, TypedArray, or DataView")
                    }
                })
                arg_code = v
            }
            .SharedBytes {
                v := g.Fresh("a")
                loc := g.Fresh("sl")
                i_u32 := js_idx
                js_idx = js_idx +% 1
                resolve_non_str_stmts.Add(quote {
                    $loc := $(SyncResolveSharedBytes)(&*env, fp, $i_u32) else {
                        return $(SyncThrowBufferTypeError)(env, "host SharedBytes argument requires SharedArrayBuffer or view over one")
                    }
                })
                borrow_non_str_stmts.Add(quote {
                    $v := $(SyncMakeSharedBytes)(env.s.c, $loc)
                })
                arg_code = v
            }
        }
        if has_arg {
            call_args = call_args.Then(quote { , })
        }
        call_args = call_args.Then(arg_code)
        has_arg = true
    }

    var prelude_stmts := g.Block()
    if has_str {
        ts_count := str_slots
        prelude_stmts.Add(quote {
            t := $(BlockingReserveTop)(env, $ts_count) else {
                return $(BlockingThrowRangeError)(env, "host call out of memory")
            }
            defer $(BlockingRelease)(env, t)
        })
    }
    var str_arena_stmts := g.Block()
    if has_str {
        str_arena_stmts.Add(quote {
            var str_ar := env.scratch.Sub() else {
                return $(BlockingThrowRangeError)(env, "host scratch arena out of memory")
            }
        })
    }
    var heap_ctx_stmts := g.Block()
    if has_heap_ctx {
        if has_str {
            heap_ctx_stmts.Add(quote {
                $heap_var := $(SyncMakeHeapFromCx)(mut *env.s.agent_cx, env.pk) else {
                    str_ar.Free()
                    return $(BlockingThrowRangeError)(env, "host heap witness failed")
                }
            })
        } else {
            heap_ctx_stmts.Add(quote {
                $heap_var := $(SyncMakeHeapFromCx)(mut *env.s.agent_cx, env.pk) else {
                    return $(BlockingThrowRangeError)(env, "host heap witness failed")
                }
            })
        }
    }

    free_str_stmt := if has_str { quote { str_ar.Free() } } else { quote {} }
    var call_tail := quote {}
    err_handler := if is_host_throw {
        if has_str {
            quote {
                (kind: ek, msg_w: em_w) := $(SyncBoxHostErrMsg)(mut *env.s, err)
                str_ar.Free()
                return $(SyncThrowWord)(env, ek, em_w)
            }
        } else {
            quote {
                return $(SyncThrowHostErr)(env, err)
            }
        }
    } else {
        quote {
            _ = err
            $free_str_stmt
            return $(SyncExcVal)
        }
    }
    if rkind == SyncResultKind.Void {
        if may_throw {
            call_tail = quote {
                $fname($call_args) else err {
                    $err_handler
                }
                $free_str_stmt
                return $(SyncUndefinedVal)
            }
        } else {
            call_tail = quote {
                $fname($call_args)
                $free_str_stmt
                return $(SyncUndefinedVal)
            }
        }
    } else if has_str && rkind == SyncResultKind.Str {
        res_var := g.Fresh("rv")
        boxed_var := g.Fresh("rw")
        box_and_free := quote {
            $boxed_var := $(SyncBoxStrInHeap)(mut *env.s, $res_var) else {
                str_ar.Free()
                return $(BlockingThrowRangeError)(env, "host string allocation failed")
            }
            str_ar.Free()
            return $boxed_var
        }
        if may_throw {
            call_tail = quote {
                $res_var := $fname($call_args) else err {
                    $err_handler
                }
                $box_and_free
            }
        } else {
            call_tail = quote {
                $res_var := $fname($call_args)
                $box_and_free
            }
        }
    } else if has_str && rkind == SyncResultKind.ByteSlice {
        res_var := g.Fresh("rv")
        stage_and_free := quote {
            if !$(SyncStageBytesToTemp)(mut *env.s, mut *env.vs, &t, 0, $res_var) {
                str_ar.Free()
                return $(BlockingThrowRangeError)(env, "host ArrayBuffer stage failed")
            }
            str_ar.Free()
            return $(SyncBoxStagedBytes)(env, &t, 0)
        }
        if may_throw {
            call_tail = quote {
                $res_var := $fname($call_args) else err {
                    $err_handler
                }
                $stage_and_free
            }
        } else {
            call_tail = quote {
                $res_var := $fname($call_args)
                $stage_and_free
            }
        }
    } else {
        res_var := g.Fresh("rv")
        box_expr := EmitSyncBoxExpr(rkind, res_var)
        if may_throw {
            call_tail = quote {
                $res_var := $fname($call_args) else err {
                    $err_handler
                }
                $free_str_stmt
                return $box_expr
            }
        } else {
            call_tail = quote {
                $res_var := $fname($call_args)
                $free_str_stmt
                return $box_expr
            }
        }
    }

    name_lit := g.Str(name)
    fast_call_opt := if fast_ok { quote { some($fast_call_name) } } else { quote { none } }
    if fast_ok {
        var fc_str_count: int = 0
        var fc_has_val := false
        for k in pkinds.Items() {
            if k == SyncParamKind.Str {
                fc_str_count += 1
            } else if k == SyncParamKind.Value {
                fc_has_val = true
            }
        }
        need_fc_temps := fc_str_count > 1 || (fc_str_count > 0 && fc_has_val)
        var fc_temps_stmts := g.Block()
        if need_fc_temps {
            fc_temps_stmts.Add(quote {
                t_fc := $(SyncFastReserve)(env, args) else {
                    return $(BlockingThrowRangeError)(env, "host fast root reserve failed")
                }
                defer $(SyncFastRelease)(env, t_fc)
            })
        }
        var fc_prep := g.Block()
        var fc_flatten := g.Block()
        var fc_str_decode := g.Block()
        var fc_args := quote {}
        var fc_first := true
        var fc_uses_env := may_throw || has_heap_ctx || has_str || need_fc_temps
        var fc_heap_var := g.Fresh("fh")
        var fc_js_idx: int = 0
        for idx in 0..pkinds.Len() {
            k := pkinds.Items()[idx]
            var ac := quote {}
            match k {
                .CtxHeap {
                    ac = quote { &$fc_heap_var }
                }
                .Bool {
                    v := g.Fresh("fa")
                    ai := fc_js_idx
                    fc_js_idx += 1
                    fc_uses_env = true
                    fc_prep.Add(quote { $v := $(SyncFastBool)(env, args[$ai]) })
                    ac = v
                }
                .I32 {
                    v := g.Fresh("fa")
                    ai := fc_js_idx
                    fc_js_idx += 1
                    fc_prep.Add(quote { $v := $(SyncFastI32)(args[$ai]) })
                    ac = v
                }
                .U32 {
                    v := g.Fresh("fa")
                    ai := fc_js_idx
                    fc_js_idx += 1
                    fc_prep.Add(quote { $v := $(SyncFastU32)(args[$ai]) })
                    ac = v
                }
                .I64 {
                    v := g.Fresh("fa")
                    ai := fc_js_idx
                    fc_js_idx += 1
                    fc_prep.Add(quote { $v := $(SyncFastI64)(args[$ai]) })
                    ac = v
                }
                .U64 {
                    v := g.Fresh("fa")
                    ai := fc_js_idx
                    fc_js_idx += 1
                    fc_prep.Add(quote { $v := $(SyncFastU64)(args[$ai]) })
                    ac = v
                }
                .F64 {
                    v := g.Fresh("fa")
                    ai := fc_js_idx
                    fc_js_idx += 1
                    fc_prep.Add(quote { $v := $(SyncFastF64)(args[$ai]) })
                    ac = v
                }
                .Value {
                    v := g.Fresh("fa")
                    ai := fc_js_idx
                    fc_js_idx += 1
                    if need_fc_temps {
                        fc_str_decode.Add(quote { $v := $(SyncFastLoadJsValue)(&*env.vs, &t_fc, $ai) })
                    } else {
                        fc_prep.Add(quote { $v := $(SyncFastJsValue)(args[$ai]) })
                    }
                    ac = v
                }
                .Str {
                    v := g.Fresh("fa")
                    ai := fc_js_idx
                    fc_js_idx += 1
                    if need_fc_temps {
                        fc_flatten.Add(quote {
                            if !$(SyncFastFlattenInto)(env, &t_fc, $ai) {
                                return $(BlockingThrowRangeError)(env, "host string flatten failed")
                            }
                        })
                        fc_str_decode.Add(quote {
                            $v := $(SyncFastDecodeTemp)(env.s.c, &*env.s.bt, &*env.vs, &str_ar, &t_fc, $ai, $is_host_throw) else {
                                str_ar.Free()
                                return $(BlockingThrowRangeError)(env, "host string decode failed")
                            }
                        })
                    } else {
                        fl := g.Fresh("fl")
                        fc_flatten.Add(quote {
                            $fl := $(SyncFastFlattenStr)(env, args[$ai]) else {
                                return $(BlockingThrowRangeError)(env, "host string flatten failed")
                            }
                        })
                        fc_str_decode.Add(quote {
                            $v := $(SyncFastDecodeFlatStr)(env.s.c, &*env.s.bt, &str_ar, $fl, $is_host_throw) else {
                                str_ar.Free()
                                return $(BlockingThrowRangeError)(env, "host string decode failed")
                            }
                        })
                    }
                    ac = v
                }
                _ {}
            }
            if !fc_first {
                fc_args = fc_args.Then(quote { , })
            }
            fc_first = false
            fc_args = fc_args.Then(ac)
        }
        var fc_heap_stmts := g.Block()
        if has_heap_ctx {
            if has_str {
                fc_heap_stmts.Add(quote {
                    $fc_heap_var := $(SyncMakeHeapFromCx)(mut *env.s.agent_cx, env.pk) else {
                        str_ar.Free()
                        return $(BlockingThrowRangeError)(env, "host heap witness failed")
                    }
                })
            } else {
                fc_heap_stmts.Add(quote {
                    $fc_heap_var := $(SyncMakeHeapFromCx)(mut *env.s.agent_cx, env.pk) else {
                        return $(BlockingThrowRangeError)(env, "host heap witness failed")
                    }
                })
            }
        }
        var fc_tail := quote {}
        if rkind == SyncResultKind.Void {
            if may_throw {
                fc_tail = quote {
                    $fname($fc_args) else err {
                        $err_handler
                    }
                    $free_str_stmt
                    return $(SyncUndefinedVal)
                }
            } else {
                fc_tail = quote {
                    $fname($fc_args)
                    $free_str_stmt
                    return $(SyncUndefinedVal)
                }
            }
        } else {
            rv := g.Fresh("fr")
            bexpr := EmitSyncBoxExpr(rkind, rv)
            if may_throw {
                fc_tail = quote {
                    $rv := $fname($fc_args) else err {
                        $err_handler
                    }
                    $free_str_stmt
                    return $bexpr
                }
            } else {
                fc_tail = quote {
                    $rv := $fname($fc_args)
                    $free_str_stmt
                    return $bexpr
                }
            }
        }
        fc_env_discard := if !fc_uses_env { quote { _ = env } } else { quote {} }
        fc_args_discard := if js_arity == 0 { quote { _ = args } } else { quote {} }
        g.Emit(quote {
            export $fast_call_name(env: mut octavian.NativeEnv, this_val: u64, args: []u64): u64 {
                $fc_env_discard
                _ = this_val
                $fc_args_discard
                $fc_temps_stmts
                $fc_prep
                $fc_flatten
                $str_arena_stmts
                $fc_str_decode
                $fc_heap_stmts
                $fc_tail
            }
        })
    }
    g.Emit(quote {
        export const $desc_name: octavian.HostFnDesc = $(MakeSyncHostFnDesc)($name_lit, $js_arity, $may_throw, $may_collect, $may_run_script, $unboxed_fast_ok)

        export $slow_name(env: mut octavian.NativeEnv, fp: u64): u64 {
            _ = fp
            $prelude_stmts
            $coerce_stmts
            $resolve_non_str_stmts
            $borrow_non_str_stmts
            $str_arena_stmts
            $borrow_str_stmts
            $heap_ctx_stmts
            $call_tail
        }

        export $sync_bind_name(): octavian.SyncHostFnBinding {
            return $(MakeSyncHostFnBindingFull)($desc_name, $slow_name, $fast_ok, $fast_call_opt, $arg_guards)
        }

        export $bind_name(): octavian.HostFnBinding {
            return $(MakeSyncHostFnBindingFast)($desc_name, $slow_name, $fast_call_opt, $arg_guards)
        }
    })

    // Emit direct unboxed `<Fn>Fast` entry when `unboxed_fast_ok` (`CT2.2` / `06 B6`: zero boxing, zero VmStack frame overhead).
    if unboxed_fast_ok {
        var fast_params := quote {}
        var fast_call := quote {}
        var fp_first := true
        for idx in 0..pkinds.Len() {
            k := pkinds.Items()[idx]
            pvar := g.Fresh("p")
            if !fp_first {
                fast_params = fast_params.Then(quote { , })
                fast_call = fast_call.Then(quote { , })
            }
            fp_first = false
            if k == SyncParamKind.CtxHeap {
                fast_params = fast_params.Then(quote { $pvar: &octavian.Heap })
            } else {
                pt := EmitSyncParamTypeCode(k)
                fast_params = fast_params.Then(quote { $pvar: $pt })
            }
            fast_call = fast_call.Then(pvar)
        }
        rt := EmitSyncResultTypeCode(rkind)
        if rkind == SyncResultKind.Void {
            g.Emit(quote {
                export $fast_name($fast_params) {
                    $fname($fast_call)
                }
            })
        } else {
            g.Emit(quote {
                export $fast_name($fast_params): $rt {
                    return $fname($fast_call)
                }
            })
        }
    }
}

/// Binds a synchronous Mk host function (`06-embedding.md` section 3, `B6`-`B9`, `O13`):
/// enforces `B8` (`[]u8` refused when `may_run_script`/`may_collect`), emits `<Fn>Desc`, `<Fn>Slow`,
/// `<Fn>SyncBinding`, `<Fn>Binding`, and direct unboxed `<Fn>Fast` when `fast_ok`.
export Bind(g: mut Gen, f: Method) {
    EmitSyncBinding(g, f)
}
