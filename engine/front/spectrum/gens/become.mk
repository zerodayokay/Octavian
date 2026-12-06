// Why: high-throughput interpreter dispatch requires a `$pnone` tail-calling `become` loop that keeps
// hot state in a minimal GP register set.
//
// What: DispatchT4 generation helpers and RayDispatchAlias.
//
// How: emits fixed-signature 5-argument `$pnone` handlers (`T4Frame`, narrow/wide 256-entry dispatch
// tables, and `RunFrame`), keeping cold error paths out of hot handlers and deduplicating test
// dispatch aliases.

import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import spectrum.ops
import spectrum.sem
import std.runtime
import tuning

// Redesigned Mk 0.9 `$pnone` (`preserve_nonecc`) threaded `become` dispatch (`DispatchT4`, `reg_win = true`):
//   T4Handler = fn(ip: int, code: []u8, regs: mut [256]u64, fr: mut T4Frame): word.Value
//
// Only 5 SysV C-ABI GP slots (7 under Win64/Linux `$pnone` <= 10-slot limit):
//   - `ip: int` (1 GP): signed bytecode offset; NEVER resliced into `code[ip..]` (`E0313`).
//   - `code: []u8` (2 GP): passed UNCHANGED on every `become`, keeping pointer+length unpacked in GP registers
//     via Win64 `abi.LowerTail` with `!alias.scope` invariance.
//   - `regs: mut [256]u64` (1 GP): active frame register window (`r0..r255`), so `u8` register indices from narrow
//     instructions have ZERO runtime bounds checks; synced to/from `VmStack` only on frame entry, exit, wide prefix,
//     or slow-path fallback.
//   - `fr: mut T4Frame` (1 GP): stack-allocated frame state (`loop_limit` at offset 0 for single-load Loop polls,
//     `budget_base`, `thrown`, `reg_count`, `h`, `vs`, `fp`, `consts`, `bud`, `has_bud`).
//
// Hot narrow ops (`Mov`, `Add`, `Sub`, `Mul`, `BitOr`, `Lt`, `JmpFalse`, `Loop`, `Return`, ...) are emitted as
// 100% LEAF `$pnone` handlers (zero non-tail `call`s, zero stack frame/spills, single bounds check on `code`,
// inlined `word` bit ops, tail-jumping `become T4Slow<Op>(...)` on guard miss/poll/fallback).
// Dispatch tables (`export const T4Narrow`, `export const T4Wide`) are exported `const` `[256]T4Handler` arrays,
// which Mk 0.9.0 lowers to private `$pnone` companion tables with `musttail jmp`.

// The dispatch shapes, oct_front.tuning's ids 0 to ShapeCount - 1.
const ShapeCount: int = 4

// The largest `fp` packed 64-bit dispatch holds (retained for `--dispatch=t4p` checking tests).
const MaxPackedFp: u64 = 0xFFFF_FFFF

// One dispatch shape as the generator emits it: S's `match` loop or the redesigned `$pnone` `reg_win` `become` loop.
struct Shape {
    id: int
    name: str
    pre: int
    packed: bool
    reg_win: bool
    narrow: Code
    wide: Code
    pre_fn: Code
    frame: Code
    consts: Code
    set_thrown: Code
    store_pc: Code
    budget: Code
    h_arg: Code
    vs_expr: Code
    fp_expr: Code
    cx_mut: Code
}

// The shape of oct_front.tuning id `id`, none for another id.
ShapeOf(g: &Gen, id: int): ?Shape {
    if id == tuning.DispatchS {
        return some(Shape(
            id: id,
            name: "S",
            pre: 0,
            packed: false,
            reg_win: false,
            narrow: quote {},
            wide: quote {},
            pre_fn: quote {},
            frame: quote {},
            consts: quote { consts },
            set_thrown: quote {
                *thrown = pc
                h.CxMut().lumen_pc = pc
            },
            store_pc: quote { h.CxMut().lumen_pc = pc },
            budget: quote { bud },
            h_arg: quote { h },
            vs_expr: quote { vs },
            fp_expr: quote { fp },
            cx_mut: quote { h.CxMut() },
        ))
    }
    if id == tuning.DispatchT4 {
        return some(Shape(
            id: id,
            name: "T4",
            pre: 0,
            packed: false,
            reg_win: true,
            narrow: g.Ident("T4Narrow"),
            wide: g.Ident("T4Wide"),
            pre_fn: quote {},
            frame: g.Ident("T4Frame"),
            consts: quote { fr.consts },
            set_thrown: quote {
                fr.thrown = ip
                fr.h.CxMut().lumen_pc = ip
            },
            store_pc: quote { fr.h.CxMut().lumen_pc = ip },
            budget: quote { fr.bud },
            h_arg: quote { mut *fr.h },
            vs_expr: quote { fr.vs },
            fp_expr: quote { fr.fp },
            cx_mut: quote { fr.h.CxMut() },
        ))
    }
    if id == tuning.DispatchT4p {
        return some(Shape(
            id: id,
            name: "T4p",
            pre: 0,
            packed: true,
            reg_win: true,
            narrow: g.Ident("T4pNarrow"),
            wide: g.Ident("T4pWide"),
            pre_fn: quote {},
            frame: g.Ident("T4pFrame"),
            consts: quote { fr.consts },
            set_thrown: quote {
                fr.thrown = ip
                fr.h.CxMut().lumen_pc = ip
            },
            store_pc: quote { fr.h.CxMut().lumen_pc = ip },
            budget: quote { fr.bud },
            h_arg: quote { mut *fr.h },
            vs_expr: quote { fr.vs },
            fp_expr: quote { fr.fp },
            cx_mut: quote { fr.h.CxMut() },
        ))
    }
    if id == tuning.DispatchT6 {
        return some(Shape(
            id: id,
            name: "T6",
            pre: 0,
            packed: false,
            reg_win: true,
            narrow: g.Ident("T6Narrow"),
            wide: g.Ident("T6Wide"),
            pre_fn: quote {},
            frame: g.Ident("T6Frame"),
            consts: quote { fr.consts },
            set_thrown: quote {
                fr.thrown = ip
                fr.h.CxMut().lumen_pc = ip
            },
            store_pc: quote { fr.h.CxMut().lumen_pc = ip },
            budget: quote { fr.bud },
            h_arg: quote { mut *fr.h },
            vs_expr: quote { fr.vs },
            fp_expr: quote { fr.fp },
            cx_mut: quote { fr.h.CxMut() },
        ))
    }
    return none
}

// Handler parameter list for the `$pnone` reg-window become shape (7 GP slots <= Linux 10 / Win64 11).
// `ip: u32` guarantees `u64(ip) +% L` never overflows `u64` and `u64(ip) >= Cast[u64](code.Len())` is a single unsigned compare.
Params(sh: &Shape): Code {
    fr := sh.frame
    return quote { ip: u32, code: []u8, regs: mut [256]u64, fr: mut $fr }
}

// Handler function type for the `$pnone` reg-window become tables.
HandlerType(sh: &Shape): Code {
    fr := sh.frame
    return quote { fn(u32, []u8, mut [256]u64, mut $fr): word.Value }
}

// Passthrough arguments for same-pc re-dispatch (Break, Wide prefix, leaf->slow tail jump).
Passthrough(sh: &Shape): Code {
    _ = sh
    return quote { ip, code, regs, fr }
}

// Continues execution at bytecode offset `n` (`u32`) whose 64-bit index `idx` (`u64`) is already proven `< code.Len()`.
GotoAt(sh: &Shape, n: Code, idx: Code): Code {
    if sh.id == tuning.DispatchS {
        return quote {
            pc = $n
            continue outer
        }
    }
    tbl := sh.narrow
    return quote {
        become $tbl[Cast[int](code[Cast[int]($idx)])]($n, code, regs, fr)
    }
}

// Continues execution at bytecode offset `n` (a `u32` expression).
Goto(sh: &Shape, n: Code): Code {
    return GotoAt(sh, n, quote { u64($n) })
}

// Bounds-checked `Goto` for jump targets and slow/wide exits where `n` (`u32`) was not pre-validated.
GotoChecked(g: &Gen, ar: &Arena, sh: &Shape, n: Code): Code {
    if sh.id == tuning.DispatchS {
        return quote {
            pc = $n
            continue outer
        }
    }
    tbl := sh.narrow
    bad := g.Ident(Join2(ar, sh.name, "Bad"))
    return quote {
        next_ip := $n
        if runtime.Unlikely(u64(next_ip) >= Cast[u64](code.Len())) {
            become $bad(ip, code, regs, fr)
        }
        become $tbl[Cast[int](code[Cast[int](next_ip)])](next_ip, code, regs, fr)
    }
}

// Re-dispatches opcode `op` at the same `ip` through the narrow or wide `$pnone` table.
Redispatch(sh: &Shape, wide: bool, op: Code): Code {
    tbl := if wide { sh.wide } else { sh.narrow }
    args := Passthrough(sh)
    return quote { become $tbl[Cast[int]($op)]($args) }
}

// The 256 entries of a handler table: `names[at[b]]` for byte `b` with an arm, `other` for the rest.
TableEntries(names: []Code, at: &[256]int, other: Code, prefix: Code, prefixed: bool): Code {
    var out := quote {}
    for b in 0..256 {
        var e := other
        if at[b] >= 0 {
            e = names[at[b]]
        } else if prefixed && (b == Cast[int](WideCode) || b == Cast[int](ExtraWideCode)) {
            e = prefix
        }
        out = if b == 0 { e } else { out.Then(quote { , $e }) }
    }
    return out
}

// Emits the redesigned `$pnone` threaded `become` shape: `export view struct <Name>Frame`,
// `export type <Name>Handler`, leaf narrow handlers + cold sibling slow handlers + wide handlers,
// `export const <Name>Narrow` / `export const <Name>Wide`, and `export <name>` (`RunFrame`).
EmitBecome(g: mut Gen, ar: &Arena, lg: &LoopGen, sh: &Shape, arms: &Arms, name: str) {
    params := Params(sh)
    hty := HandlerType(sh)
    hty_name := g.Ident(Join2(ar, sh.name, "Handler"))
    fr_ty := sh.frame
    ray := lg.ray
    flush_regs := g.Ident(Join2(ar, sh.name, "FlushRegs"))
    reload_regs := g.Ident(Join2(ar, sh.name, "ReloadRegs"))
    flush_bud := g.Ident(Join2(ar, sh.name, "FlushBudget"))
    init_lim := g.Ident(Join2(ar, sh.name, "InitLoopLimit"))
    bad := g.Ident(Join2(ar, sh.name, "Bad"))
    prefix := g.Ident(Join2(ar, sh.name, "Prefix"))
    ntbl := sh.narrow
    wtbl := sh.wide
    set_thrown := sh.set_thrown

    var fns := g.Block()
    var narrow_names: [ops.OpCount]Code = [quote {}; ops.OpCount]
    var wide_names: [ops.OpCount]Code = [quote {}; ops.OpCount]
    var at: [256]int = [-1; 256]

    for k in 0..ops.OpCount {
        at[Cast[int](arms.codes[k])] = k
        nn := g.Ident(ar.Fmt("{s}{o}", (s: sh.name, o: arms.names[k])) else { "" })
        sn := g.Ident(ar.Fmt("{s}Slow{o}", (s: sh.name, o: arms.names[k])) else { "" })
        wn := g.Ident(ar.Fmt("{s}Wide{o}", (s: sh.name, o: arms.names[k])) else { "" })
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
        wide_names[k] = wn
    }

    n_entries := TableEntries(narrow_names[..], &at, bad, prefix, true)
    w_entries := TableEntries(wide_names[..], &at, bad, prefix, false)
    fn_name := g.Ident(name)

    var fp_check := quote {}
    if sh.packed {
        fp_check = quote {
            if fp > $(MaxPackedFp) {
                *thrown = pc0
                h.CxMut().lumen_pc = pc0
                return sem.FallbackWord
            }
        }
    }

    g.Emit(quote {
        /// Active frame state carried in 1 GP register across `$pnone` threaded `become` handlers.
        /// `loop_limit` sits at offset 0 for single-load `Loop` back-edge checks.
        export view struct $fr_ty {
            export loop_limit: i32
            export budget_base: i32
            export thrown: u32
            export reg_count: u32
            export h: mut roots.Heap
            export vs: mut stack.VmStack
            export fp: u64
            export consts: []u8
            export bud: trusted.BudgetSlot
            export has_bud: bool
            export regs_flushed: bool
        }

        /// `$pnone` handler function signature (7 GP slots on x86_64: `ip`, `code.{ptr,len}`, `regs`, `fr`).
        export type $hty_name = $hty

        // Flushes the cached narrow register window back to VmStack before slow paths, wide ops, or exit.
        $flush_regs(regs: &[256]u64, fr: mut $fr_ty) {
            if fr.regs_flushed {
                return
            }
            n := Cast[int](fr.reg_count)
            var i: int = 0
            for i < n {
                fr.vs.WriteReg(fr.fp, Trunc[u32](i), regs[i])
                i = i + 1
            }
            fr.regs_flushed = true
        }

        // Reloads the cached narrow register window from VmStack after slow paths or wide ops (GC-safe).
        $reload_regs(regs: mut [256]u64, fr: mut $fr_ty) {
            n := Cast[int](fr.reg_count)
            var i: int = 0
            for i < n {
                regs[i] = fr.vs.ReadReg(fr.fp, Trunc[u32](i))
                i = i + 1
            }
            fr.regs_flushed = false
        }

        // Flushes accumulated Loop budget spend into `fr.bud` and invokes `BudgetOut` when it goes negative.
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
            if runtime.Unlikely(fr.h.Cx().collect_due != 0 || fr.h.AgentPoke().Pending()) {
                lim = 0
            }
            fr.loop_limit = lim
            fr.budget_base = lim
        }

        $fns

        // Out-of-bounds pc or unknown opcode byte: internal error. Marked Cold so LLVM never
        // inlines its `fr.h.CxMut()` call into leaf `$pnone` handlers.
        $bad($params): word.Value {
            runtime.Cold()
            _ = code
            _ = regs
            $set_thrown
            return sem.FallbackWord
        }

        // Wide / ExtraWide prefix: flush narrow register window to VmStack and dispatch through `$wtbl`.
        $prefix($params): word.Value {
            if runtime.Unlikely(u64(ip) +% 1 >= Cast[u64](code.Len())) {
                become $bad(ip, code, regs, fr)
            }
            $flush_regs(&*regs, fr)
            become $wtbl[Cast[int](code[Cast[int](u64(ip) +% 1)])](ip, code, regs, fr)
        }

        /// Exported `$pnone` narrow opcode dispatch table.
        export const $ntbl: [256]$hty_name = [$n_entries]

        /// Exported `$pnone` wide opcode dispatch table.
        export const $wtbl: [256]$hty_name = [$w_entries]

        /// Runs the Lumen frame at `fp` from `pc0` using `$pnone` threaded `become` dispatch.
        export $fn_name(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc0: u32, thrown: mut u32): word.Value {
            $fp_check
            if runtime.Unlikely(u64(pc0) >= Cast[u64](code.Len())) {
                *thrown = pc0
                h.CxMut().lumen_pc = pc0
                return sem.FallbackWord
            }
            fnx := stack.DecodeFrameFnIndex(vs.ReadFrameCell(fp, stack.CellCodeRecord))
            bud := h.BudgetSlot(fnx)
            if pc0 == 0 && runtime.Unlikely(bud.Spend(1)) {
                $ray.BudgetOut(bud)
            }
            vm_sp := h.Cx().vm_sp
            var reg_count: u32 = 0
            if vm_sp > fp {
                cells := (vm_sp -% fp) >> 3
                if cells > stack.CellThis {
                    rc := cells -% stack.CellThis
                    reg_count = if rc > 256 { 256 } else { Trunc[u32](rc) }
                }
            } else if vs.CommittedBytes() > fp {
                // Direct `RunFrame` invocations on a bare VmStack (without a prior `PushFrame` advancing `vm_sp`)
                // still sync all committed narrow register slots from `fp` onward across `Fallback`/resume.
                cells := (vs.CommittedBytes() -% fp) >> 3
                if cells > stack.CellThis {
                    rc := cells -% stack.CellThis
                    reg_count = if rc > 256 { 256 } else { Trunc[u32](rc) }
                }
            }
            var regs: [256]u64 = [word.Undefined; 256]
            var ri: int = 0
            rn := Cast[int](reg_count)
            for ri < rn {
                regs[ri] = vs.ReadReg(fp, Trunc[u32](ri))
                ri = ri + 1
            }
            var fr := $fr_ty(
                loop_limit: 256,
                budget_base: 256,
                thrown: *thrown,
                reg_count: reg_count,
                h: mut *h,
                vs: mut *vs,
                fp: fp,
                consts: consts,
                bud: bud,
                has_bud: bud.IsSome(),
                regs_flushed: false,
            )
            $init_lim(mut fr)
            res := $ntbl[Cast[int](code[Cast[int](pc0)])](pc0, code, mut regs, mut fr)
            $flush_regs(&regs, mut fr)
            $flush_bud(mut fr)
            *thrown = fr.thrown
            return res
        }
    })
}

/// Emits a deduplicated checking alias (`RunFrameT4p` or `RunFrameT6`) that delegates to `default_loop.Run`
/// without duplicating a full 256-handler `$pnone` dispatch table.
export RayDispatchAlias(g: mut Gen, default_loop: Type, id: int) {
    sh := ShapeOf(&*g, id) else {
        g.Fail("RayDispatchAlias: id names no dispatch shape of oct_front.tuning")
        return
    }
    if id == tuning.DefaultDispatchId {
        return
    }
    // INVARIANT EVAL-ARENA: EvalArena runs only inside compile-time generators (E0705 forbids native calls).
    ar := EvalArena()
    fn_name := g.Ident(Join2(ar, "RunFrame", sh.name))
    dl := default_loop.Name()
    if sh.packed {
        g.Emit(quote {
            /// Deduplicated checking alias for `--dispatch=t4p`, preserving `fp <= MaxPackedFp` check.
            export $fn_name(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc0: u32, thrown: mut u32): word.Value {
                if fp > $(MaxPackedFp) {
                    *thrown = pc0
                    h.CxMut().lumen_pc = pc0
                    return sem.FallbackWord
                }
                return $dl.Run(h, vs, fp, consts, code, pc0, thrown)
            }
        })
        return
    }
    g.Emit(quote {
        /// Deduplicated checking alias delegating to Ray's shipping `$pnone` threaded `become` loop.
        export $fn_name(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc0: u32, thrown: mut u32): word.Value {
            return $dl.Run(h, vs, fp, consts, code, pc0, thrown)
        }
    })
}
