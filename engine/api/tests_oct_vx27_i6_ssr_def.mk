// I6: Prism's static-template SSR lowering (`engine/front/prism/parser_jsx_ssr.mk`) with
// `JsxOptions.ssr_template_defs` hoists each template as `const __ssr_tN = __ssrTplDef(Object.freeze([...]))`, with
// `ssrTplDef` imported hygienically from `<import_source>/jsx-runtime`, so the runtime prepares each template once per
// module evaluation. A TSX module of two templates (one reached through `.map`) renders twice with the option on: the
// runtime's `ssrTplDef` runs once per template at evaluation, before any render, on a frozen chunk array; every
// `ssrTpl` call receives the handle it returned; the HTML is what the unlowered form gives; and a user binding named
// `__ssrTplDef` neither shadows the import nor breaks. With the option off the same module keeps the plain frozen
// array, and links against a runtime with no `ssrTplDef` export. HV1 after each run.

import oct_exec.runtime
import oct_heap.halo
import oct_heap.word
import std.atomic
import std.dyn

const I6ModIdRuntime: u32 = 311
const I6ModIdCard: u32 = 312
// The agent seed for both clusters ("I6SD").
const I6Seed: u64 = 0x4936_5344
// `HostModuleHooks.ctx`: which runtime `I6Load` serves.
const I6CtxPlainRuntime: u64 = 0
const I6CtxDefRuntime: u64 = 1
// A small nursery, so the renders and checks collect under `StressVerifyHeap`.
const I6NurseryBlocks: u32 = 8

// The runtime with `ssrTplDef`: a handle wrapping the frozen chunks, counted.
const I6RuntimeDefSrc: str = """
globalThis.__i6 = { defs: 0, tpl: 0, handles: 0, frozenIn: 0, rendersSeen: 0, defBeforeRender: true };
export function ssrTplDef(chunks) {
    globalThis.__i6.defs++;
    if (Object.isFrozen(chunks) && Array.isArray(chunks)) globalThis.__i6.frozenIn++;
    if (globalThis.__i6.tpl !== 0) globalThis.__i6.defBeforeRender = false;
    return { def: true, chunks };
}
export function ssrTpl(t, ...vals) {
    globalThis.__i6.tpl++;
    const chunks = (t && t.def === true) ? (globalThis.__i6.handles++, t.chunks) : t;
    let out = chunks[0];
    for (let i = 0; i < vals.length; i++) out += String(vals[i]) + chunks[i + 1];
    return out;
}
export function jsx(type, props) { return { type, props }; }
export function jsxs(type, props) { return { type, props }; }
export const Fragment = Symbol.for("i6.fragment");
"""

// The runtime with no `ssrTplDef` export: `ssrTpl` must receive the plain frozen array.
const I6RuntimePlainSrc: str = """
globalThis.__i6 = { defs: 0, tpl: 0, handles: 0, frozenTpl: 0 };
export function ssrTpl(chunks, ...vals) {
    globalThis.__i6.tpl++;
    if (Array.isArray(chunks) && Object.isFrozen(chunks)) globalThis.__i6.frozenTpl++;
    let out = chunks[0];
    for (let i = 0; i < vals.length; i++) out += String(vals[i]) + chunks[i + 1];
    return out;
}
export function jsx(type, props) { return { type, props }; }
export function jsxs(type, props) { return { type, props }; }
export const Fragment = Symbol.for("i6.fragment");
"""

const I6CardTsxSrc: str = """
const __ssrTplDef = "user binding";
export function userBinding() { return __ssrTplDef; }
export function Card(props: any) {
  return (
    <div class="card"><h2>{props.title}</h2><ul>{props.items.map((x: any) => <li class="it">{x}</li>)}</ul></div>
  );
}
"""

// What the entry module renders, twice, and the stats after each step.
const I6EntrySrc: str = """
import { Card, userBinding } from "./card.tsx";
const defsAtEval = globalThis.__i6.defs;
const a = Card({ title: "T1", items: ["x", "y"] });
const b = Card({ title: "T2", items: ["z"] });
globalThis.__i6Result = {
    defsAtEval,
    defsAfter: globalThis.__i6.defs,
    tpl: globalThis.__i6.tpl,
    handles: globalThis.__i6.handles,
    frozenIn: globalThis.__i6.frozenIn,
    frozenTpl: globalThis.__i6.frozenTpl,
    defBeforeRender: globalThis.__i6.defBeforeRender,
    user: userBinding(),
    a: Array.isArray(a) ? a.join("") : a,
    b: Array.isArray(b) ? b.join("") : b,
};
"""

I6Resolve(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    referrer_id: u32,
    spec_word: word.Value,
    attrs_word: word.Value,
    out_id: mut u32,
): HostModuleStatus {
    _ = host
    _ = ctx
    _ = referrer_id
    _ = attrs_word
    var sc := env.scratch.Sub() else { return HostModuleStatus.Unsupported }
    defer sc.Free()
    spec := Wave0ReadWordStr(env, &sc, spec_word) else { return HostModuleStatus.Unsupported }
    if spec == "velox/jsx-runtime" {
        *out_id = I6ModIdRuntime
        return HostModuleStatus.Ok
    }
    if spec == "./card.tsx" {
        *out_id = I6ModIdCard
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

// `ctx` picks the runtime with `ssrTplDef` (`I6CtxDefRuntime`) or the plain one.
I6Load(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    module_id: u32,
    out_source: mut List[u8],
    out_kind: mut u8,
): HostModuleStatus {
    _ = host
    _ = env
    if module_id == I6ModIdRuntime {
        *out_kind = HostModuleKindJs
        src := if ctx == I6CtxDefRuntime { I6RuntimeDefSrc } else { I6RuntimePlainSrc }
        out_source.Extend(src.AsBytes()) else { return HostModuleStatus.Unsupported }
        return HostModuleStatus.Ok
    }
    if module_id == I6ModIdCard {
        *out_kind = HostModuleKindTsx
        out_source.Extend(I6CardTsxSrc.AsBytes()) else { return HostModuleStatus.Unsupported }
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

// The check script's answer: 1 when every expectation of the mode held, else the first failed check's negative tag.
// The `.map` result is an array of rendered rows, which `String` joins with ",".
const I6CheckDefs: str = """
(function () {
    const r = globalThis.__i6Result;
    if (!r) return -1;
    if (r.defsAtEval !== 2) return -2;
    if (r.defsAfter !== 2) return -3;
    if (r.frozenIn !== 2) return -4;
    if (!r.defBeforeRender) return -5;
    if (r.tpl !== 5 || r.handles !== 5) return -6;
    if (r.user !== "user binding") return -7;
    if (r.a !== '<div class="card"><h2>T1</h2><ul><li class="it">x</li>,<li class="it">y</li></ul></div>' || r.b !== '<div class="card"><h2>T2</h2><ul><li class="it">z</li></ul></div>') return -8;
    return 1;
})()
"""

const I6CheckPlain: str = """
(function () {
    const r = globalThis.__i6Result;
    if (!r) return -1;
    if (r.defsAfter !== 0) return -2;
    if (r.tpl !== 5 || r.frozenTpl !== 5) return -3;
    if (r.user !== "user binding") return -4;
    if (r.a !== '<div class="card"><h2>T1</h2><ul><li class="it">x</li>,<li class="it">y</li></ul></div>' || r.b !== '<div class="card"><h2>T2</h2><ul><li class="it">z</li></ul></div>') return -5;
    return 1;
})()
"""

I6Verdict(w: mut Inside, check_src: str): i32 {
    v := w.Eval("i6check.js", check_src) else { return 0 }
    return if word.IsInt32(v) { word.UnboxInt32(v) } else { 0 }
}

// Automatic-runtime JSX from `velox`, with the static-template lowering and its `ssrTplDef` wrapping as given.
AutoVeloxJsx(lowering: bool, defs: bool): JsxOptions {
    return JsxOptions(
        mode: JsxMode.Automatic,
        factory: "React.createElement",
        fragment_factory: "React.Fragment",
        import_source: "velox",
        ssr_template_lowering: lowering,
        ssr_template_defs: defs,
    )
}

// One cluster: the option and the runtime both on (`defs`), or both off.
I6Run(e: mut Engine, ctx: &Wave0Ctx, defs: bool) {
    a := ctx.a
    p := ctx.probe
    var opts := ClusterOptions.Default()
    opts.jsx = AutoVeloxJsx(true, defs)
    hooks := EnterHooks(
        event_loop: none,
        module_hooks: some(HostModuleHooks(
            host: none,
            ctx: if defs { I6CtxDefRuntime } else { I6CtxPlainRuntime },
            resolve_module: some(I6Resolve),
            load_module: some(I6Load),
            init_import_meta: none,
            import_dynamic: none,
            ensure_can_compile_strings: none,
        )),
        promise_rejection: none,
        buffer_host: none,
    )
    var run_a := a.Sub() else {
        p.Check(false)
        return
    }
    defer run_a.Free()
    var cl := e.NewCluster(&run_a, opts) else {
        p.Check(false)
        return
    }
    defer cl.Close(mut *e)
    var p_body := p
    if defs {
        census := cl.EnterWithHooks(&*e, &run_a, some(I6Seed), hooks, mut p_body, I6BodyDefs) else {
            p.Check(false)
            return
        }
        p.Check(census.leaked_blocks == 0)
    } else {
        census := cl.EnterWithHooks(&*e, &run_a, some(I6Seed), hooks, mut p_body, I6BodyPlain) else {
            p.Check(false)
            return
        }
        p.Check(census.leaked_blocks == 0)
    }
}

I6BodyDefs(w: mut Inside, p_ref: mut &Wave0Probe) {
    I6Body(w, *p_ref, true)
}

I6BodyPlain(w: mut Inside, p_ref: mut &Wave0Probe) {
    I6Body(w, *p_ref, false)
}

I6Body(w: mut Inside, p: &Wave0Probe, defs: bool) {
    got := w.JsxOptions(w.a) else {
        p.Check(false)
        return
    }
    p.Check(got.ssr_template_lowering && got.ssr_template_defs == defs)
    _ = w.EvalModule("entry.ts", I6EntrySrc, 0) else {
        p.Check(false)
        return
    }
    verdict := I6Verdict(w, if defs { I6CheckDefs } else { I6CheckPlain })
    p.Check(verdict == 1)
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

I6EngineBody(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    I6Run(e, ctx, true)
    I6Run(e, ctx, false)
}

test "I6: ssr_template_defs hoists __ssrTplDef(Object.freeze([...])) once per template; off keeps the plain frozen array" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap),
        coverage: 0,
        nursery_blocks: I6NurseryBlocks,
        cluster_inbox_slots: 0,
    )
    Run[&Wave0Ctx](sys.arena, sys.io, opts, &ctx, I6EngineBody).Must()
    if !probe.Passed() {
        sys.PrintErr("I6 FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}
