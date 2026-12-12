// Tier 0 Ray live Inline Cache & Env-powered `$pnone` threaded `become` generator .
//
// Emits `RayDispatchEnv` (`E4Frame`, `E4Handler`, `E4Narrow`, `E4Wide`, `RunFrameEnv`) into `oct_exec.ray_gen`:
// - Keeps every pure leaf op (`Mov`, `Add`, `Sub`, `Mul`, `BitOr`, `Lt`, `JmpFalse`, `Loop`, `Return`, ...)
// 100% LEAF `$pnone` (`<= 12-18` insns, zero spills, zero non-tail calls, `musttail jmp`).
// - Lowers Spectrum IC ops (`GetNamed`, `GetNamedOpt`, `SetNamed`, `GetKeyed`, `SetKeyed`), `GetGlobal`/`SetGlobal`
// (monomorphic `GlobalCell` ICs), `NewObject` (`SlackTracker`), closure/local cell ops, and fast inline Ray-to-Ray
// calls (`Call`, `CallUndefThis`, self-recursion + cross-function fast return) directly inside `$pnone` without
// exiting to `NeedsEnv` / `DecodeInstruction`.

import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import spectrum.ops
import spectrum.sem
import std.runtime
import tuning

/// Returns true iff Spectrum definition `s` declares at least one IC case (03-execution.md section 3.7).
export HasIcCases(s: &sem.Sem): bool {
    for c in s.Cases() {
        if c.is_ic {
            return true
        }
    }
    return false
}

// Returns true iff Spectrum case `c` is an IC-stub case handled by `RayDispatchEnv` / `ic/attach` rather than
// the non-Env pure-value `T4` / `S` fallback loop .
IsIcStubCase(c: &sem.CaseRec): bool {
    return c.is_ic
}

// Dispatch shape descriptor for `RayDispatchEnv` (`E4`: same 5-GP-reg `$pnone` signature as `T4`, carrying `mut Env`).
EnvShape(g: &Gen): Shape {
    return Shape(
        id: tuning.DispatchT4,
        name: "E4",
        pre: 0,
        packed: false,
        reg_win: true,
        narrow: g.Ident("E4Narrow"),
        wide: g.Ident("E4Wide"),
        pre_fn: quote {},
        frame: g.Ident("E4Frame"),
        consts: quote { fr.consts },
        set_thrown: quote {
            fr.thrown = ip
            fr.env.s.agent_cx.lumen_pc = ip
        },
        store_pc: quote { fr.env.s.agent_cx.lumen_pc = ip },
        budget: quote { fr.bud },
        h_arg: quote { mut $(g.Ident("h_run")) },
        vs_expr: quote { fr.env.vs },
        fp_expr: quote { fr.fp },
        cx_mut: quote { fr.env.s.agent_cx },
    )
}

// Lowered Env-powered fast/slow `$pnone` handler pair for one opcode.
struct EnvOpArm {
    has_leaf: bool
    narrow: Code
    slow: Code
}

// Attempts to lower `op` directly inside `RayDispatchEnv` (`E4`) using `lg.env_ops` .
// Returns `none` for ops lowered by `ray.mk`'s standard leaf/slow `$pnone` machinery (`Add`, `Mov`, `Lt`, etc.).
TryLowerEnvOp(g: &Gen, ar: &Arena, lg: &LoopGen, op: ops.Op): ?EnvOpArm {
    eops := lg.env_ops
    ntbl := lg.shape.narrow
    bad := g.Ident("E4Bad")
    flush := g.Ident("E4FlushRegs")
    reload := g.Ident("E4ReloadRegs")
    flush_bud := g.Ident("E4FlushBudget")
    init_lim := g.Ident("E4InitLoopLimit")
    slow_fn := g.Ident(Join2(ar, "E4Slow", ops.OpName(op)))
    ray := lg.ray
    act_call := g.Ident("E4ActionCall")
    act_env := g.Ident("E4ActionEnvExit")
    act_poll := g.Ident("E4ActionPoll")
    act_osr := g.Ident("E4ActionOsr")

    return match op {
        ops.Op.Return {
            some(EnvOpArm(
                has_leaf: true,
                narrow: quote {
                    if runtime.Unlikely(u64(ip) +% 1 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    val := regs[Cast[int](code[Cast[int](u64(ip) +% 1)])]
                    if runtime.Unlikely(fr.self_depth != 0) {
                        fr.ret_val = val
                        become $slow_fn(ip, code, regs, fr)
                    }
                    return val
                },
                slow: quote {
                    d := fr.self_depth -% 1
                    fr.self_depth = d
                    _ = $eops.PopFastRayReturn(mut *fr.env, fr.fp)
                    caller_fp := fr.self_ret_fp[Cast[int](d)]
                    dest := fr.self_ret_dest[Cast[int](d)]
                    next_pc := fr.self_ret_pc[Cast[int](d)]
                    caller_rc := fr.self_ret_rc[Cast[int](d)]
                    fr.fp = caller_fp
                    fr.reg_count = caller_rc
                    $reload(regs, fr)
                    regs[Cast[int](dest)] = fr.ret_val
                    if runtime.Unlikely(u64(next_pc) >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    become $ntbl[Cast[int](code[Cast[int](next_pc)])](next_pc, code, regs, fr)
                },
            ))
        }
        ops.Op.Loop {
            some(EnvOpArm(
                has_leaf: true,
                narrow: quote {
                    if runtime.Unlikely(u64(ip) +% 1 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    off := i32(Trunc[i8](code[Cast[int](u64(ip) +% 1)]))
                    rem := fr.loop_limit -% (1 +% Trunc[i32]((u32(0) -% Trunc[u32](off)) >> 4))
                    fr.loop_limit = rem
                    if runtime.Unlikely(rem <= 0) {
                        become $slow_fn(ip, code, regs, fr)
                    }
                    next_ip := ip +% Trunc[u32](off)
                    if runtime.Unlikely(u64(next_ip) >= Cast[u64](code.Len())) {
                        become $slow_fn(ip, code, regs, fr)
                    }
                    become $ntbl[Cast[int](code[Cast[int](next_ip)])](next_ip, code, regs, fr)
                },
                slow: quote {
                    $flush_bud(fr)
                    off := i32(Trunc[i8](code[Cast[int](u64(ip) +% 1)]))
                    next_ip := ip +% Trunc[u32](off)
                    if runtime.Unlikely($eops.NeedsSafepoint(&*fr.env)) {
                        $flush(&*regs, fr)
                        $eops.Safepoint(mut *fr.env, ip)
                        if runtime.Unlikely(fr.env.pk.Pending()) {
                            fr.thrown = ip
                            fr.env.s.agent_cx.lumen_pc = ip
                            fr.call_next_pc = next_ip
                            fr.call_action = $act_poll
                            return sem.FallbackWord
                        }
                        $reload(regs, fr)
                    }
                    // Live tier-up & loop OSR : fires only on Loop slow arm (every ~256 iterations).
                    if fr.self_depth == 0 {
                        if th := fr.env.tier {
                            var osr := th.OsrEntry(&*fr.env.s.agent_cx, fr.fn_index, next_ip)
                            if osr == 0 {
                                $flush(&*regs, fr)
                                osr = th.OnHot(mut *fr.env, fr.fn_index, 256, next_ip)
                                $reload(regs, fr)
                            }
                            if osr != 0 && u64(next_ip) < Cast[u64](code.Len()) {
                                $flush(&*regs, fr)
                                fr.thrown = next_ip
                                fr.env.s.agent_cx.lumen_pc = next_ip
                                fr.call_next_pc = next_ip
                                fr.call_action = $act_osr
                                return sem.FallbackWord
                            }
                        }
                    }
                    $init_lim(fr)
                    if runtime.Unlikely(u64(next_ip) >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    become $ntbl[Cast[int](code[Cast[int](next_ip)])](next_ip, code, regs, fr)
                },
            ))
        }
        ops.Op.GetGlobal {
            some(EnvOpArm(
                has_leaf: true,
                narrow: quote {
                    next_u64 := u64(ip) +% 4
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    if v := $eops.FastGetGlobalHit(mut *fr.env, fr.fn_index, ip) {
                        d := u32(code[Cast[int](u64(ip) +% 1)])
                        regs[Cast[int](d)] = v
                        become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                    }
                    become $slow_fn(ip, code, regs, fr)
                },
                slow: quote {
                    $flush(&*regs, fr)
                    fr.env.s.agent_cx.lumen_pc = ip
                    d := u32(code[Cast[int](u64(ip) +% 1)])
                    k := u32(code[Cast[int](u64(ip) +% 2)])
                    v := $eops.MissGetGlobal(mut *fr.env, fr.fn_index, ip, fr.consts, k)
                    $reload(regs, fr)
                    if runtime.Unlikely(word.IsSentinel(v)) {
                        fr.thrown = ip
                        fr.env.s.agent_cx.lumen_pc = ip
                        return v
                    }
                    regs[Cast[int](d)] = v
                    next_u64 := u64(ip) +% 4
                    become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                },
            ))
        }
        ops.Op.SetGlobal {
            some(EnvOpArm(
                has_leaf: true,
                narrow: quote {
                    next_u64 := u64(ip) +% 4
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    vr := u32(code[Cast[int](u64(ip) +% 2)])
                    if $eops.FastSetGlobalHit(mut *fr.env, fr.fn_index, ip, regs[Cast[int](vr)]) {
                        become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                    }
                    become $slow_fn(ip, code, regs, fr)
                },
                slow: quote {
                    $flush(&*regs, fr)
                    fr.env.s.agent_cx.lumen_pc = ip
                    k := u32(code[Cast[int](u64(ip) +% 1)])
                    vr := u32(code[Cast[int](u64(ip) +% 2)])
                    r := $eops.MissSetGlobal(mut *fr.env, fr.fp, fr.fn_index, ip, fr.consts, k, fr.strict, vr)
                    $reload(regs, fr)
                    if runtime.Unlikely(word.IsSentinel(r)) {
                        fr.thrown = ip
                        fr.env.s.agent_cx.lumen_pc = ip
                        return r
                    }
                    next_u64 := u64(ip) +% 4
                    become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                },
            ))
        }
        ops.Op.GetNamed | ops.Op.GetNamedOpt {
            opt := op == ops.Op.GetNamedOpt
            some(EnvOpArm(
                has_leaf: true,
                narrow: quote {
                    next_u64 := u64(ip) +% 5
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    o := u32(code[Cast[int](u64(ip) +% 2)])
                    if v := $eops.FastGetNamedHit(mut *fr.env, fr.fn_index, ip, regs[Cast[int](o)], $(opt)) {
                        d := u32(code[Cast[int](u64(ip) +% 1)])
                        regs[Cast[int](d)] = v
                        become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                    }
                    become $slow_fn(ip, code, regs, fr)
                },
                slow: quote {
                    $flush(&*regs, fr)
                    fr.env.s.agent_cx.lumen_pc = ip
                    d := u32(code[Cast[int](u64(ip) +% 1)])
                    o := u32(code[Cast[int](u64(ip) +% 2)])
                    k := u32(code[Cast[int](u64(ip) +% 3)])
                    v := $eops.MissGetNamed(mut *fr.env, fr.fp, fr.fn_index, ip, fr.consts, k, o, $(opt))
                    $reload(regs, fr)
                    if runtime.Unlikely(word.IsSentinel(v)) {
                        fr.thrown = ip
                        fr.env.s.agent_cx.lumen_pc = ip
                        return v
                    }
                    regs[Cast[int](d)] = v
                    next_u64 := u64(ip) +% 5
                    become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                },
            ))
        }
        ops.Op.SetNamed | ops.Op.DefineNamed {
            // Both instructions use the same operands. A definition can take
            // the inline transition but must never fall back to assignment.
            hit := g.Ident(if op == ops.Op.DefineNamed { "FastDefineNamedHit" } else { "FastSetNamedHit" })
            some(EnvOpArm(
                has_leaf: true,
                narrow: quote {
                    next_u64 := u64(ip) +% 5
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    o := u32(code[Cast[int](u64(ip) +% 1)])
                    vr := u32(code[Cast[int](u64(ip) +% 3)])
                    if $eops.$hit(mut *fr.env, fr.fn_index, ip, regs[Cast[int](o)], regs[Cast[int](vr)]) {
                        become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                    }
                    become $slow_fn(ip, code, regs, fr)
                },
                slow: if op == ops.Op.DefineNamed { quote {
                    $flush(&*regs, fr)
                    fr.thrown = ip
                    fr.env.s.agent_cx.lumen_pc = ip
                    fr.call_action = $act_env
                    return sem.FallbackWord
                } } else { quote {
                    $flush(&*regs, fr)
                    fr.env.s.agent_cx.lumen_pc = ip
                    o := u32(code[Cast[int](u64(ip) +% 1)])
                    k := u32(code[Cast[int](u64(ip) +% 2)])
                    vr := u32(code[Cast[int](u64(ip) +% 3)])
                    r := $eops.MissSetNamed(mut *fr.env, fr.fp, fr.fn_index, ip, fr.consts, k, fr.strict, o, vr)
                    $reload(regs, fr)
                    if runtime.Unlikely(word.IsSentinel(r)) {
                        fr.thrown = ip
                        fr.env.s.agent_cx.lumen_pc = ip
                        return r
                    }
                    next_u64 := u64(ip) +% 5
                    become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                } },
            ))
        }
        ops.Op.GetKeyed {
            some(EnvOpArm(
                has_leaf: true,
                narrow: quote {
                    next_u64 := u64(ip) +% 5
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    o := u32(code[Cast[int](u64(ip) +% 2)])
                    kr := u32(code[Cast[int](u64(ip) +% 3)])
                    if v := $eops.FastGetKeyedHit(mut *fr.env, fr.fn_index, ip, regs[Cast[int](o)], regs[Cast[int](kr)]) {
                        d := u32(code[Cast[int](u64(ip) +% 1)])
                        regs[Cast[int](d)] = v
                        become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                    }
                    become $slow_fn(ip, code, regs, fr)
                },
                slow: quote {
                    $flush(&*regs, fr)
                    fr.env.s.agent_cx.lumen_pc = ip
                    d := u32(code[Cast[int](u64(ip) +% 1)])
                    o := u32(code[Cast[int](u64(ip) +% 2)])
                    kr := u32(code[Cast[int](u64(ip) +% 3)])
                    v := $eops.MissGetKeyed(mut *fr.env, fr.fp, fr.fn_index, ip, o, kr)
                    $reload(regs, fr)
                    if runtime.Unlikely(word.IsSentinel(v)) {
                        fr.thrown = ip
                        fr.env.s.agent_cx.lumen_pc = ip
                        return v
                    }
                    regs[Cast[int](d)] = v
                    next_u64 := u64(ip) +% 5
                    become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                },
            ))
        }
        ops.Op.SetKeyed {
            some(EnvOpArm(
                has_leaf: true,
                narrow: quote {
                    next_u64 := u64(ip) +% 5
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    o := u32(code[Cast[int](u64(ip) +% 1)])
                    kr := u32(code[Cast[int](u64(ip) +% 2)])
                    vr := u32(code[Cast[int](u64(ip) +% 3)])
                    if $eops.FastSetKeyedHit(mut *fr.env, fr.fn_index, ip, regs[Cast[int](o)], regs[Cast[int](kr)], regs[Cast[int](vr)]) {
                        become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                    }
                    become $slow_fn(ip, code, regs, fr)
                },
                slow: quote {
                    $flush(&*regs, fr)
                    fr.env.s.agent_cx.lumen_pc = ip
                    o := u32(code[Cast[int](u64(ip) +% 1)])
                    kr := u32(code[Cast[int](u64(ip) +% 2)])
                    vr := u32(code[Cast[int](u64(ip) +% 3)])
                    r := $eops.MissSetKeyed(mut *fr.env, fr.fp, fr.fn_index, ip, fr.strict, o, kr, vr)
                    $reload(regs, fr)
                    if runtime.Unlikely(word.IsSentinel(r)) {
                        fr.thrown = ip
                        fr.env.s.agent_cx.lumen_pc = ip
                        return r
                    }
                    next_u64 := u64(ip) +% 5
                    become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                },
            ))
        }
        ops.Op.NewArrayFromRun {
            some(EnvOpArm(
                has_leaf: false,
                narrow: quote {
                    next_u64 := u64(ip) +% 5
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    d := u32(code[Cast[int](u64(ip) +% 1)])
                    first := u32(code[Cast[int](u64(ip) +% 2)])
                    count := u32(code[Cast[int](u64(ip) +% 3)])
                    if v := $eops.TryArrayLiteral(mut *fr.env, &*regs, d, first, count) {
                        if runtime.Unlikely(word.IsSentinel(v)) {
                            fr.thrown = ip
                            fr.env.s.agent_cx.lumen_pc = ip
                            return v
                        }
                        regs[Cast[int](d)] = v
                        become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                    }
                    $flush(&*regs, fr)
                    fr.thrown = ip
                    fr.env.s.agent_cx.lumen_pc = ip
                    fr.call_action = $act_env
                    return sem.FallbackWord
                },
                slow: quote {},
            ))
        }
        ops.Op.NewObject {
            some(EnvOpArm(
                has_leaf: false,
                narrow: quote {
                    next_u64 := u64(ip) +% 4
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    d := u32(code[Cast[int](u64(ip) +% 1)])
                    if fresh := $eops.TryFreshLiteral(mut *fr.env, fr.fn_index, ip, d, Trunc[u32](next_u64), code, &*regs) {
                        if runtime.Unlikely(word.IsSentinel(fresh.value)) {
                            fr.thrown = ip
                            fr.env.s.agent_cx.lumen_pc = ip
                            return fresh.value
                        }
                        regs[Cast[int](d)] = fresh.value
                        become $ntbl[Cast[int](code[Cast[int](fresh.after)])](fresh.after, code, regs, fr)
                    }
                    $flush(&*regs, fr)
                    fr.env.s.agent_cx.lumen_pc = ip
                    v := $eops.FastNewObject(mut *fr.env, fr.fn_index, ip)
                    $reload(regs, fr)
                    if runtime.Unlikely(word.IsSentinel(v)) {
                        fr.thrown = ip
                        fr.env.s.agent_cx.lumen_pc = ip
                        return v
                    }
                    regs[Cast[int](d)] = v
                    become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                },
                slow: quote {},
            ))
        }
        ops.Op.LdCapture {
            some(EnvOpArm(
                has_leaf: false,
                narrow: quote {
                    next_u64 := u64(ip) +% 3
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    d := u32(code[Cast[int](u64(ip) +% 1)])
                    n := u32(code[Cast[int](u64(ip) +% 2)])
                    regs[Cast[int](d)] = $eops.FastLdCapture(mut *fr.env, fr.fp, n)
                    become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                },
                slow: quote {},
            ))
        }
        ops.Op.LdCell | ops.Op.LdCellChecked {
            checked := op == ops.Op.LdCellChecked
            some(EnvOpArm(
                has_leaf: false,
                narrow: quote {
                    next_u64 := u64(ip) +% 3
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    d := u32(code[Cast[int](u64(ip) +% 1)])
                    n := u32(code[Cast[int](u64(ip) +% 2)])
                    if v := $eops.FastLdCellHit(mut *fr.env, fr.fp, n, $(checked)) {
                        regs[Cast[int](d)] = v
                        become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                    }
                    $flush(&*regs, fr)
                    fr.thrown = ip
                    fr.env.s.agent_cx.lumen_pc = ip
                    fr.call_action = $act_env
                    return sem.FallbackWord
                },
                slow: quote {},
            ))
        }
        ops.Op.StCell | ops.Op.StCellChecked {
            checked := op == ops.Op.StCellChecked
            some(EnvOpArm(
                has_leaf: false,
                narrow: quote {
                    next_u64 := u64(ip) +% 3
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    n := u32(code[Cast[int](u64(ip) +% 1)])
                    vr := u32(code[Cast[int](u64(ip) +% 2)])
                    if $eops.FastStCellHit(mut *fr.env, fr.fp, n, regs[Cast[int](vr)], $(checked)) {
                        become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                    }
                    $flush(&*regs, fr)
                    fr.thrown = ip
                    fr.env.s.agent_cx.lumen_pc = ip
                    fr.call_action = $act_env
                    return sem.FallbackWord
                },
                slow: quote {},
            ))
        }
        ops.Op.LdLocalCell | ops.Op.LdLocalCellChecked {
            checked := op == ops.Op.LdLocalCellChecked
            some(EnvOpArm(
                has_leaf: false,
                narrow: quote {
                    next_u64 := u64(ip) +% 3
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    d := u32(code[Cast[int](u64(ip) +% 1)])
                    cr := u32(code[Cast[int](u64(ip) +% 2)])
                    if v := $eops.FastLdLocalCellHit(mut *fr.env, regs[Cast[int](cr)], $(checked)) {
                        regs[Cast[int](d)] = v
                        become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                    }
                    $flush(&*regs, fr)
                    fr.thrown = ip
                    fr.env.s.agent_cx.lumen_pc = ip
                    fr.call_action = $act_env
                    return sem.FallbackWord
                },
                slow: quote {},
            ))
        }
        ops.Op.StLocalCell | ops.Op.StLocalCellChecked {
            checked := op == ops.Op.StLocalCellChecked
            some(EnvOpArm(
                has_leaf: false,
                narrow: quote {
                    next_u64 := u64(ip) +% 3
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    cr := u32(code[Cast[int](u64(ip) +% 1)])
                    vr := u32(code[Cast[int](u64(ip) +% 2)])
                    if $eops.FastStLocalCellHit(mut *fr.env, regs[Cast[int](cr)], regs[Cast[int](vr)], $(checked)) {
                        become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                    }
                    $flush(&*regs, fr)
                    fr.thrown = ip
                    fr.env.s.agent_cx.lumen_pc = ip
                    fr.call_action = $act_env
                    return sem.FallbackWord
                },
                slow: quote {},
            ))
        }
        ops.Op.Call | ops.Op.CallUndefThis {
            is_undef := op == ops.Op.CallUndefThis
            inst_len: u64 = if is_undef { 6 } else { 7 }
            this_code := if is_undef {
                quote { word.Undefined }
            } else {
                quote { regs[Cast[int](code[Cast[int](u64(ip) +% 3)])] }
            }
            first_off: u64 = if is_undef { 3 } else { 4 }
            count_off: u64 = if is_undef { 4 } else { 5 }
            some(EnvOpArm(
                has_leaf: false,
                narrow: quote {
                    next_u64 := u64(ip) +% $(inst_len)
                    if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
                        become $bad(ip, code, regs, fr)
                    }
                    $flush(&*regs, fr)
                    fr.loop_limit = fr.loop_limit -% 1
                    if runtime.Unlikely(fr.loop_limit <= 0 || $eops.NeedsSafepoint(&*fr.env)) {
                        $flush_bud(fr)
                        $eops.Safepoint(mut *fr.env, ip)
                        if fr.loop_limit <= 0 {
                            if fr.self_depth > 0 {
                                if th := fr.env.tier {
                                    _ = th.OnHot(mut *fr.env, fr.fn_index, 256, 0xFFFF_FFFF)
                                }
                                $init_lim(fr)
                            } else {
                                // Preserve zero limit so the enclosing loop's next `Loop`/`Loop.w`
                                // enters `E4SlowLoop`/`E4SlowWideLoop` with its actual `next_ip` and triggers OSR.
                                fr.loop_limit = 0
                                fr.budget_base = 0
                            }
                        }
                        $reload(regs, fr)
                        $flush(&*regs, fr)
                    }
                    fr.env.s.agent_cx.lumen_pc = ip
                    d := u32(code[Cast[int](u64(ip) +% 1)])
                    fn_reg := u32(code[Cast[int](u64(ip) +% 2)])
                    f_val := regs[Cast[int](fn_reg)]
                    this_val := $this_code
                    first := u32(code[Cast[int](u64(ip) +% $(first_off))])
                    count := u32(code[Cast[int](u64(ip) +% $(count_off))])
                    slot := if runtime.Unlikely((fr.loop_limit & 63) == 0 || fr.loop_limit == 255) {
                        u32(code[Cast[int](next_u64 -% 1)])
                    } else { u32(0xFFFF_FFFF) }
                    push := $eops.TryPushFastRayCall(mut *fr.env, fr.fp, fr.fn_index, ip, f_val, this_val, first, count, slot)
                    if push.ok {
                        if push.same_fn && fr.self_depth < 32 && !fr.env.pk.Pending() {
                            if fr.has_bud && runtime.Unlikely(fr.bud.Spend(1)) {
                                $ray.BudgetOut(fr.bud)
                            }
                            sd := Cast[int](fr.self_depth)
                            fr.self_ret_fp[sd] = fr.fp
                            fr.self_ret_dest[sd] = Trunc[u8](d)
                            fr.self_ret_pc[sd] = Trunc[u32](next_u64)
                            fr.self_ret_rc[sd] = fr.reg_count
                            fr.self_depth = fr.self_depth +% 1
                            fr.fp = push.callee_fp
                            fr.reg_count = push.callee_regs
                            $reload(regs, fr)
                            if runtime.Unlikely(code.Len() == 0) {
                                become $bad(0, code, regs, fr)
                            }
                            become $ntbl[Cast[int](code[0])](0, code, regs, fr)
                        }
                        fr.call_action = $act_call
                        fr.call_fp = push.callee_fp
                        fr.call_fn = push.callee_fn
                        fr.call_dest = d
                        fr.call_next_pc = Trunc[u32](next_u64)
                        fr.call_regs = push.callee_regs
                        return sem.FallbackWord
                    }
                    if result := push.result {
                        if runtime.Unlikely(word.IsSentinel(result)) {
                            fr.thrown = ip
                            fr.env.s.agent_cx.lumen_pc = ip
                            return result
                        }
                        // The call flushed its operands. The result is now
                        // newer than the caller's VM stack copy.
                        regs[Cast[int](d)] = result
                        fr.regs_flushed = false
                        if runtime.Unlikely($eops.NeedsSafepoint(&*fr.env)) {
                            $flush(&*regs, fr)
                            fr.thrown = Trunc[u32](next_u64)
                            fr.call_next_pc = Trunc[u32](next_u64)
                            fr.call_action = $act_poll
                            return sem.FallbackWord
                        }
                        become $ntbl[Cast[int](code[Cast[int](next_u64)])](Trunc[u32](next_u64), code, regs, fr)
                    }
                    fr.thrown = ip
                    fr.call_action = $act_env
                    return sem.FallbackWord
                },
                slow: quote {},
            ))
        }
        _ {
            none
        }
    }
}

// Lowers hot wide Env ops (`Op.Loop`) with a leaf fast backedge and a slow OSR/safepoint sibling (`E4SlowWideLoop`).
TryLowerEnvWideOp(g: &Gen, ar: &Arena, lg: &LoopGen, op: ops.Op): ?EnvOpArm {
    if op != ops.Op.Loop {
        return none
    }
    eops := lg.env_ops
    ntbl := lg.shape.narrow
    bad := g.Ident("E4Bad")
    flush := g.Ident("E4FlushRegs")
    reload := g.Ident("E4ReloadRegs")
    flush_bud := g.Ident("E4FlushBudget")
    init_lim := g.Ident("E4InitLoopLimit")
    slow_wide := g.Ident(Join2(ar, "E4SlowWide", ops.OpName(op)))
    act_poll := g.Ident("E4ActionPoll")
    act_osr := g.Ident("E4ActionOsr")
    return some(EnvOpArm(
        has_leaf: true,
        narrow: quote {
            unit: u32 = if code[Cast[int](ip)] == $(WideCode) { 2 } else { 4 }
            if runtime.Unlikely(u64(ip) +% 2 +% u64(unit) > Cast[u64](code.Len())) {
                become $bad(ip, code, regs, fr)
            }
            at := u64(ip) +% 2
            lo := u32(code[Cast[int](at)]) | (u32(code[Cast[int](at +% 1)]) << 8)
            off: i32 = if unit == 2 {
                i32(Trunc[i16](lo))
            } else {
                Trunc[i32](lo | (u32(code[Cast[int](at +% 2)]) << 16) | (u32(code[Cast[int](at +% 3)]) << 24))
            }
            rem := fr.loop_limit -% (1 +% Trunc[i32]((u32(0) -% Trunc[u32](off)) >> 4))
            fr.loop_limit = rem
            if runtime.Unlikely(rem <= 0 || fr.regs_flushed) {
                become $slow_wide(ip, code, regs, fr)
            }
            next_ip := ip +% Trunc[u32](off)
            if runtime.Unlikely(u64(next_ip) >= Cast[u64](code.Len())) {
                become $bad(ip, code, regs, fr)
            }
            become $ntbl[Cast[int](code[Cast[int](next_ip)])](next_ip, code, regs, fr)
        },
        slow: quote {
            $flush_bud(fr)
            unit: u32 = if code[Cast[int](ip)] == $(WideCode) { 2 } else { 4 }
            at := u64(ip) +% 2
            lo := u32(code[Cast[int](at)]) | (u32(code[Cast[int](at +% 1)]) << 8)
            off: i32 = if unit == 2 {
                i32(Trunc[i16](lo))
            } else {
                Trunc[i32](lo | (u32(code[Cast[int](at +% 2)]) << 16) | (u32(code[Cast[int](at +% 3)]) << 24))
            }
            next_ip := ip +% Trunc[u32](off)
            if runtime.Unlikely($eops.NeedsSafepoint(&*fr.env)) {
                $flush(&*regs, fr)
                $eops.Safepoint(mut *fr.env, ip)
                if runtime.Unlikely(fr.env.pk.Pending()) {
                    fr.thrown = ip
                    fr.env.s.agent_cx.lumen_pc = ip
                    fr.call_next_pc = next_ip
                    fr.call_action = $act_poll
                    return sem.FallbackWord
                }
                $reload(regs, fr)
            }
            // Live tier-up & loop OSR for wide loops : fires on `E4SlowWideLoop` (matching `E4SlowLoop`).
            if fr.self_depth == 0 {
                if th := fr.env.tier {
                    var osr := th.OsrEntry(&*fr.env.s.agent_cx, fr.fn_index, next_ip)
                    if osr == 0 {
                        $flush(&*regs, fr)
                        osr = th.OnHot(mut *fr.env, fr.fn_index, 256, next_ip)
                        $reload(regs, fr)
                    }
                    if osr != 0 && u64(next_ip) < Cast[u64](code.Len()) {
                        $flush(&*regs, fr)
                        fr.thrown = next_ip
                        fr.env.s.agent_cx.lumen_pc = next_ip
                        fr.call_next_pc = next_ip
                        fr.call_action = $act_osr
                        return sem.FallbackWord
                    }
                }
            }
            $init_lim(fr)
            if runtime.Unlikely(fr.regs_flushed) {
                $reload(regs, fr)
            }
            if runtime.Unlikely(u64(next_ip) >= Cast[u64](code.Len())) {
                become $bad(ip, code, regs, fr)
            }
            become $ntbl[Cast[int](code[Cast[int](next_ip)])](next_ip, code, regs, fr)
        },
    ))
}

// Emits the `RayDispatchEnv` `$pnone` threaded `become` engine (`E4Narrow`/`E4Wide` + `RunFrameEnv`) .
EmitBecomeEnv(g: mut Gen, ar: &Arena, lg: &LoopGen, env_ty: Code, sh: &Shape, arms: &Arms) {
    params := Params(sh)
    hty := HandlerType(sh)
    hty_name := g.Ident("E4Handler")
    fr_ty := sh.frame
    ray := lg.ray
    flush_regs := g.Ident("E4FlushRegs")
    reload_regs := g.Ident("E4ReloadRegs")
    flush_bud := g.Ident("E4FlushBudget")
    init_lim := g.Ident("E4InitLoopLimit")
    bad := g.Ident("E4Bad")
    prefix := g.Ident("E4Prefix")
    ntbl := sh.narrow
    wtbl := sh.wide
    set_thrown := sh.set_thrown

    var fns := g.Block()
    var narrow_names: [ops.OpCount]Code = [quote {}; ops.OpCount]
    var wide_names: [ops.OpCount]Code = [quote {}; ops.OpCount]
    var at: [256]int = [-1; 256]

    for k in 0..ops.OpCount {
        at[Cast[int](arms.codes[k])] = k
        nn := g.Ident(ar.Fmt("E4{o}", (o: arms.names[k])) else { "" })
        sn := g.Ident(ar.Fmt("E4Slow{o}", (o: arms.names[k])) else { "" })
        wn := g.Ident(ar.Fmt("E4Wide{o}", (o: arms.names[k])) else { "" })
        nb := arms.narrow[k]
        sb := arms.slow[k]
        wb := arms.wide[k]
        if arms.has_leaf[k] {
            fns.Add(quote {
                $nn($params): word.Value {
                    $nb
                }

                $sn($params): word.Value {
                    $sb
                }
            })
            narrow_names[k] = nn
        } else {
            fns.Add(quote {
                $nn($params): word.Value {
                    $nb
                }
            })
            narrow_names[k] = nn
        }
        fns.Add(quote {
            $wn($params): word.Value {
                $wb
            }
        })
        if arms.has_wide_slow[k] {
            swn := g.Ident(ar.Fmt("E4SlowWide{o}", (o: arms.names[k])) else { "" })
            swb := arms.wide_slow[k]
            fns.Add(quote {
                $swn($params): word.Value {
                    $swb
                }
            })
        }
        wide_names[k] = wn
    }

    n_entries := TableEntries(&narrow_names, &at, bad, prefix, true)
    w_entries := TableEntries(&wide_names, &at, bad, prefix, false)
    eops := lg.env_ops
    loop_code := ops.OpCode(ops.Op.Loop)
    wide_loop := g.Ident("E4WideLoop")
    act_none := g.Ident("E4ActionNone")
    act_call := g.Ident("E4ActionCall")
    act_env := g.Ident("E4ActionEnvExit")
    act_poll := g.Ident("E4ActionPoll")
    act_osr := g.Ident("E4ActionOsr")
    exit_ty := g.Ident("E4Exit")

    g.Emit(quote {
        /// Action codes reported by `RunFrameEnv` via `E4Exit.action` .
        export const $act_none: u8 = 0
        export const $act_call: u8 = 1
        export const $act_env: u8 = 2
        export const $act_poll: u8 = 3
        export const $act_osr: u8 = 4

        /// Exit descriptor populated by `RunFrameEnv` for `ray.RunInEnv` .
        export struct $exit_ty {
            export thrown: u32
            export action: u8
            export caller_fp: u64
            export call_fp: u64
            export call_fn: u32
            export call_dest: u32
            export call_next_pc: u32
            export call_regs: u32
            export loop_limit: i32
        }

        /// Active frame state carried in 1 GP register across Env-powered `$pnone` `E4` handlers .
        /// `loop_limit` sits at offset 0 for single-load `Loop` back-edge checks.
        export view struct $fr_ty {
            export loop_limit: i32
            export budget_base: i32
            export thrown: u32
            export reg_count: u32
            export fn_index: u32
            export strict: bool
            export env: mut $env_ty
            export fp: u64
            export consts: []u8
            export bud: trusted.BudgetSlot
            export has_bud: bool
            export regs_flushed: bool
            export call_action: u8
            export call_fp: u64
            export call_fn: u32
            export call_dest: u32
            export call_next_pc: u32
            export call_regs: u32
            export self_depth: u32
            export ret_val: word.Value
            export self_ret_fp: [32]u64
            export self_ret_dest: [32]u8
            export self_ret_pc: [32]u32
            export self_ret_rc: [32]u32
        }

        /// Env-powered `$pnone` handler function signature (same 5 GP regs as `T4Handler`: `ip`, `code.{ptr,len}`, `regs`, `fr`).
        export type $hty_name = $hty

        // Flushes cached narrow registers to VmStack before any allocation, slow path, wide op, call, or exit.
        $flush_regs(regs: &[256]u64, fr: mut $fr_ty) {
            if fr.regs_flushed {
                return
            }
            n := Cast[int](fr.reg_count)
            var i: int = 0
            for i < n {
                fr.env.vs.WriteReg(fr.fp, Trunc[u32](i), regs[i])
                i = i + 1
            }
            fr.regs_flushed = true
        }

        // Reloads cached narrow registers from VmStack after any slow path, GC safepoint, wide op, or inline call/return.
        $reload_regs(regs: mut [256]u64, fr: mut $fr_ty) {
            n := Cast[int](fr.reg_count)
            var i: int = 0
            for i < n {
                regs[i] = fr.env.vs.ReadReg(fr.fp, Trunc[u32](i))
                i = i + 1
            }
            fr.regs_flushed = false
        }

        // Flushes accumulated Loop budget spend into `fr.bud`.
        $flush_bud(fr: mut $fr_ty) {
            spent := fr.budget_base -% fr.loop_limit
            if spent != 0 && fr.has_bud {
                if runtime.Unlikely(fr.bud.Spend(spent)) {
                    $ray.BudgetOut(fr.bud)
                }
            }
            fr.budget_base = fr.loop_limit
        }

        // Initializes `loop_limit` & `budget_base` from `fr.bud` and current interrupt/collect status.
        $init_lim(fr: mut $fr_ty) {
            var lim: i32 = 256
            if fr.has_bud {
                b := fr.bud.Load().budget
                if b < 0 {
                    lim = 0
                } else if b < lim {
                    lim = b
                }
            }
            if runtime.Unlikely($eops.NeedsSafepoint(&*fr.env)) {
                lim = 0
            }
            fr.loop_limit = lim
            fr.budget_base = lim
        }

        $fns

        $bad($params): word.Value {
            runtime.Cold()
            _ = code
            _ = regs
            $set_thrown
            return sem.FallbackWord
        }

        $prefix($params): word.Value {
            if runtime.Unlikely(u64(ip) +% 1 >= Cast[u64](code.Len())) {
                become $bad(ip, code, regs, fr)
            }
            wop := code[Cast[int](u64(ip) +% 1)]
            if wop == $(loop_code) {
                become $wide_loop(ip, code, regs, fr)
            }
            $flush_regs(&*regs, fr)
            become $wtbl[Cast[int](wop)](ip, code, regs, fr)
        }

        /// Exported `$pnone` Env-powered narrow opcode dispatch table .
        export const $ntbl: [256]$hty_name = [$n_entries]

        /// Exported `$pnone` Env-powered wide opcode dispatch table .
        export const $wtbl: [256]$hty_name = [$w_entries]

        /// Runs the Lumen frame at `fp` from `pc0` using Env-powered `$pnone` threaded `become` with live ICs and fast calls .
        /// Reuses the caller-provided `regs` window so cross-function Ray calls pay zero per-call 2 KiB stack `memset`.
        export RunFrameEnv(
            env: mut $env_ty,
            fp: u64,
            fn_index: u32,
            strict: bool,
            consts: []u8,
            code: []u8,
            pc0: u32,
            regs: mut [256]u64,
            out: mut $exit_ty,
        ): word.Value {
            if runtime.Unlikely(u64(pc0) >= Cast[u64](code.Len())) {
                out.thrown = pc0
                out.action = $act_none
                out.caller_fp = fp
                out.call_fp = fp
                env.s.agent_cx.lumen_pc = pc0
                return sem.FallbackWord
            }
            var bud := trusted.NoBudgetSlot
            if fgb := env.first_glint_budget {
                bud = fgb.table.SlotOf(&*env.s.agent_cx, fn_index)
            }
            if pc0 == 0 && runtime.Unlikely(bud.Spend(1)) {
                $ray.BudgetOutIn(env, bud, fn_index)
            }
            if pc0 == 0 {
                if th := env.tier {
                    _ = th.OnHot(env, fn_index, 1, 0xFFFF_FFFF)
                }
            }
            vm_sp := env.s.agent_cx.vm_sp
            var reg_count: u32 = 0
            if vm_sp > fp {
                cells := (vm_sp -% fp) >> 3
                if cells > stack.CellThis {
                    rc := cells -% stack.CellThis
                    reg_count = if rc > 256 { 256 } else { Trunc[u32](rc) }
                }
            }
            var ri: int = 0
            rn := Cast[int](reg_count)
            for ri < rn {
                regs[ri] = env.vs.ReadReg(fp, Trunc[u32](ri))
                ri = ri + 1
            }
            var fr := $fr_ty(
                loop_limit: 256,
                budget_base: 256,
                thrown: pc0,
                reg_count: reg_count,
                fn_index: fn_index,
                strict: strict,
                env: env,
                fp: fp,
                consts: consts,
                bud: bud,
                has_bud: bud.IsSome(),
                regs_flushed: false,
                call_action: $act_none,
                call_fp: fp,
                call_fn: fn_index,
                call_dest: 0,
                call_next_pc: 0,
                call_regs: 0,
                self_depth: 0,
                ret_val: word.Undefined,
                self_ret_fp: [0; 32],
                self_ret_dest: [0; 32],
                self_ret_pc: [0; 32],
                self_ret_rc: [0; 32],
            )
            $init_lim(mut fr)
            if out.loop_limit >= 0 && out.loop_limit < fr.loop_limit {
                fr.loop_limit = out.loop_limit
                fr.budget_base = out.loop_limit
            }
            res := $ntbl[Cast[int](code[Cast[int](pc0)])](pc0, code, regs, mut fr)
            $flush_regs(&*regs, mut fr)
            $flush_bud(mut fr)
            out.thrown = fr.thrown
            out.action = fr.call_action
            out.caller_fp = fr.fp
            out.call_fp = if fr.call_action == $act_call { fr.call_fp } else { fr.fp }
            out.call_fn = fr.call_fn
            out.call_dest = fr.call_dest
            out.call_next_pc = fr.call_next_pc
            out.call_regs = fr.call_regs
            out.loop_limit = fr.loop_limit
            return res
        }
    })
}

/// Emits Ray's shipping Env-powered `$pnone` threaded `become` engine (`RunFrameEnv` + live GlobalCell/Prop/Array ICs
/// + fast Ray-to-Ray calls & returns) into `oct_exec.ray_gen` .
export RayDispatchEnv(g: mut Gen, rt: Type, ray_rt: Type, env_ty: Type, env_ops: Type) {
    methods := rt.Methods()
    if !CheckRtSurface(g, methods) {
        return
    }
    // INVARIANT X4: EvalArena runs only inside compile-time generators (E0705 forbids native calls).
    ar := EvalArena()
    sh := EnvShape(&*g)
    lg := LoopGen(
        rt_name: rt.Name(),
        ray: ray_rt.Name(),
        fallback_only: false,
        direct_rt: false,
        shape: sh,
        has_cov: false,
        cov: quote {},
        has_env: true,
        env_ops: env_ops.Name(),
    )
    arms := BuildArms(g, ar, methods, &lg) else {
        return
    }
    EmitBecomeEnv(g, ar, &lg, env_ty.Name(), &sh, &arms)
}
