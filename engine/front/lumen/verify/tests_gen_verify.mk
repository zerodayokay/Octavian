// Why: verify end-to-end parity between the Lumen bytecode generator and the verifier across all JS/TS
// constructs.
//
// What: unit tests compiling unit sources, shared structs, generators, async functions, and ES modules
// through WriteImage/ReadImage into Verify.
//
// How: tracks non-vacuity counters for LV10, LV13, and LV14 passes and checks TDZ fixpoint convergence
// bounds.

import lumen
import prism

test "LV1 to LV15 accept every record the generator makes from its unit sources (L1-47, L1-48)" (sys: &System) {
    a := sys.arena
    var v := Verifier.New(a)
    // Records whose TDZ dataflow (LV14), dominator pass (LV13) and exception table (LV10) ran:
    // the acceptance is not vacuous only if each rule met real input.
    var tdz_runs := 0
    var loop_runs := 0
    var handler_runs := 0
    for i in 0..GenUnitSources.Len() {
        unit := prism.ParseScript(a, "t.js", GenUnitSources[i], prism.ParseOptions.Default()).Must()
        var g := GenRecords(a: a, recs: List[lumen.CodeRecord].New(a))
        _ = lumen.GenerateScript(a, &unit, mut g).Must()
        for j in 0..g.recs.Len() {
            rec := &g.recs.Items()[j]
            Verify(mut v, rec, &GenLimits, &g) else {
                r := v.LastRejection()
                sys.Print("source {i} record {j}: {rule} at pc {pc}\n", (i, j, rule: RuleId(r.rule), pc: r.pc)) else {}
                Assert(false)
            }
            // LV14's states are its fixpoint, reached within loop depth + 2 rounds.
            Assert(AtFixpoint(mut v) && v.flow.rounds <= v.flow.bound)
            if v.flow.rounds > 0 {
                tdz_runs += 1
            }
            if v.has_loop {
                loop_runs += 1
            }
            if rec.handlers.Len() > 0 {
                handler_runs += 1
            }
        }
    }
    Assert(tdz_runs > 0 && loop_runs > 0 && handler_runs > 0)
}

test "L6-27 LV1 to LV15 accept shared struct code records emitted by Lumen" (sys: &System) {
    a := sys.arena
    var v := Verifier.New(a)
    var on := prism.ParseOptions.Default()
    on.experimental_structs = true
    for src in [
        "shared struct P { x = 1; y; } shared struct Q extends P { [k] = 2; } new P(1, 2);",
        "function mk() { shared struct S { a = 1; } return () => new S(); } mk()();",
    ] {
        unit := prism.ParseScript(a, "s.js", src, on).Must()
        var g := GenRecords(a: a, recs: List[lumen.CodeRecord].New(a))
        _ = lumen.GenerateScript(a, &unit, mut g).Must()
        for j in 0..g.recs.Len() {
            rec := &g.recs.Items()[j]
            Verify(mut v, rec, &GenLimits, &g) else {
                r := v.LastRejection()
                sys.Print("struct record {j}: {rule} at pc {pc}\n", (j, rule: RuleId(r.rule), pc: r.pc)) else {}
                Assert(false)
            }
            Assert(AtFixpoint(mut v) && v.flow.rounds <= v.flow.bound)
        }
    }
}

test "O05B LV1 to LV15 accept all generated Generator, Async, AsyncGenerator, ES Module, and strict-in-with records" (sys: &System) {
    a := sys.arena
    var v := Verifier.New(a)
    var susp_runs := 0
    script_sources := [
        "function* g(a, b = 1) { let x = a + b; const y = yield x; try { return yield* [y, x]; } finally { x += 1; } }",
        "async function f(p, xs) { await using r = p; let s = 0; for await (const x of xs) { if (!x) break; s += await x; } return s; }",
        "async function* ag(xs) { try { for await (const x of xs) { yield await x; } return yield* xs; } catch (e) { yield e; } }",
        "const aa = async (a = 1, ...r) => await a + r.length;",
        "class C { *gm() { yield 1; } async am() { return await 2; } async *agm() { yield await 3; } }",
        "function outer(o) { with (o) { function strictFn() { 'use strict'; return x; } class S { m() { return y; } } return [strictFn, S]; } }",
    ]
    for i in 0..script_sources.Len() {
        unit := prism.ParseScript(a, "o05b.js", script_sources[i], prism.ParseOptions.Default()).Must()
        var g := GenRecords(a: a, recs: List[lumen.CodeRecord].New(a))
        _ = lumen.GenerateScript(a, &unit, mut g).Must()
        for j in 0..g.recs.Len() {
            rec := &g.recs.Items()[j]
            Verify(mut v, rec, &GenLimits, &g) else {
                r := v.LastRejection()
                sys.Print("o05b script {i} record {j}: {rule} at pc {pc}\n", (i, j, rule: RuleId(r.rule), pc: r.pc)) else {}
                Assert(false)
            }
            Assert(AtFixpoint(mut v) && v.flow.rounds <= v.flow.bound)
            if rec.suspends.Len() > 0 {
                susp_runs += 1
            }
        }
    }

    module_sources := [
        "import def, { a as b } from './dep.mjs'; import * as ns from './ns.mjs'; export let c = b; export function inc() { c += 1; return import.meta; } export { c as total }; export * from './star.mjs'; export * as all from './all.mjs'; const r = await import('./dyn.mjs'); export default def + ns.v + r;",
        "export default function() { return 1; }",
        "export default class { m() { return import.meta; } }",
        "export async function* stream(xs) { for await (const x of xs) { yield x; } }",
    ]
    for i in 0..module_sources.Len() {
        unit := prism.ParseModule(a, "m.mjs", module_sources[i], prism.ParseOptions.Default()).Must()
        var g := GenRecords(a: a, recs: List[lumen.CodeRecord].New(a))
        cm := lumen.GenerateModule(a, &unit, mut g).Must()
        mod_limits := Limits(intrinsics: 0, runtime_fns: 0, messages: lumen.MessageCount, module_vars: cm.module_var_count)
        for j in 0..g.recs.Len() {
            rec := &g.recs.Items()[j]
            Verify(mut v, rec, &mod_limits, &g) else {
                r := v.LastRejection()
                sys.Print("o05b module {i} record {j}: {rule} at pc {pc}\n", (i, j, rule: RuleId(r.rule), pc: r.pc)) else {}
                Assert(false)
            }
            Assert(AtFixpoint(mut v) && v.flow.rounds <= v.flow.bound)
            if rec.suspends.Len() > 0 {
                susp_runs += 1
            }
        }
    }
    Assert(susp_runs >= 6)
}
