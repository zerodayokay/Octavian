// End-to-end review gate tests for D4 (Wave 1B.3 review `B-1`, `B-2`, `NB-1`):
// two classic `.tsx` scripts with `ssr_template_lowering: true` both evaluate through `_jsx` (no realm-global
// `__ssr_t0` hoist), overload/abstract signature bodies with JSX defaults never corrupt the implementation
// reusing their body slot, hoisted chunk arrays arrive frozen at `ssrTpl`, and a module binding its own
// top-level `Object` still evaluates.

import oct_exec.runtime
import oct_heap.halo
import oct_heap.word
import std.atomic
import std.dyn

const SsrRevModIdRuntime: u32 = 311
const SsrRevModIdMain: u32 = 312
const SsrRevModIdShadow: u32 = 313

// Test runtime branding rendered HTML with a module-private Symbol so user data cannot forge trusted HTML.
const SsrRevRuntimeSrc: str = """
const HTML = Symbol("velox.html");
globalThis.__ssrRev = { tpl: 0, frozen: 0, jsx: 0 };
function esc(s) {
    return String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
}
function renderVal(v) {
    if (v === null || v === undefined || v === false) return "";
    if (Array.isArray(v)) { let o = ""; for (let i = 0; i < v.length; i++) o += renderVal(v[i]); return o; }
    if (typeof v === "object" && Object.prototype.hasOwnProperty.call(v, HTML)) return v[HTML];
    return esc(v);
}
export function ssrTpl(chunks, ...vals) {
    globalThis.__ssrRev.tpl++;
    if (Object.isFrozen(chunks)) globalThis.__ssrRev.frozen++;
    let out = chunks[0];
    for (let i = 0; i < vals.length; i++) out += renderVal(vals[i]) + chunks[i + 1];
    return { [HTML]: out };
}
export function toHtml(v) { return renderVal(v); }
export function jsx(type, props) { globalThis.__ssrRev.jsx++; return { type, props }; }
export function jsxs(type, props) { globalThis.__ssrRev.jsx++; return { type, props }; }
export const Fragment = Symbol.for("velox.fragment");
"""

const SsrRevMainTsxSrc: str = """
function f(x = <b>a</b>): void;
function f(x?: any) { return 1 + 2; }
abstract class C { abstract m(x = <b>a</b>): void; n() { return 1 + 2; } }
class K extends C { m(): void {} }
export const overloadSum = f();
export const abstractSum = new K().n();
export const view = <p class="c">{overloadSum}</p>;
"""

const SsrRevShadowTsxSrc: str = """
class Object {}
export const shadowOk = typeof Object === "function";
export const el = <i>z</i>;
"""

SsrRevHostResolve(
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
        *out_id = SsrRevModIdRuntime
        return HostModuleStatus.Ok
    }
    if spec == "./main.tsx" {
        *out_id = SsrRevModIdMain
        return HostModuleStatus.Ok
    }
    if spec == "./shadow.tsx" {
        *out_id = SsrRevModIdShadow
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

SsrRevHostLoad(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    module_id: u32,
    out_source: mut List[u8],
    out_kind: mut u8,
): HostModuleStatus {
    _ = host
    _ = ctx
    _ = env
    var src := ""
    if module_id == SsrRevModIdRuntime {
        *out_kind = HostModuleKindJs
        src = SsrRevRuntimeSrc
    } else if module_id == SsrRevModIdMain {
        *out_kind = HostModuleKindTsx
        src = SsrRevMainTsxSrc
    } else if module_id == SsrRevModIdShadow {
        *out_kind = HostModuleKindTsx
        src = SsrRevShadowTsxSrc
    } else {
        return HostModuleStatus.Unsupported
    }
    out_source.Extend(src.AsBytes()) else { return HostModuleStatus.Unsupported }
    return HostModuleStatus.Ok
}

// Evaluates `src` as script `name` and checks it completes with int32 `1`.
SsrRevExpectOne(w: mut Inside, p: &Wave0Probe, name: str, src: str) {
    v := w.Eval(name, src) else {
        _ = w.TakeException()
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(v) && word.UnboxInt32(v) == 1)
}

BodyJsxSsrReviewInside(w: mut Inside, p_ref: mut &Wave0Probe) {
    p := *p_ref

    // B-1: two classic `.tsx` scripts in one realm. Helpers exist so only a realm-global hoist could fail them.
    SsrRevExpectOne(w, p, "setup.js", "globalThis._jsx = (t, p) => ({ t, p }); globalThis._jsxs = globalThis._jsx; globalThis.__ssrTpl = (c) => ({ c }); 1")
    _ = w.Eval("a.tsx", "var A = <p>a</p>;") else {
        _ = w.TakeException()
        p.Check(false)
        word.Undefined
    }
    _ = w.Eval("b.tsx", "var B = <p>b</p>;") else {
        _ = w.TakeException()
        p.Check(false)
        word.Undefined
    }
    SsrRevExpectOne(w, p, "check-scripts.js", "(typeof A === 'object' && A.t === 'p' && A.p.children === 'a' && B.t === 'p' && B.p.children === 'b' && typeof __ssr_t0 === 'undefined') ? 1 : 0")

    // B-2 + NB-1: overload/abstract JSX defaults are erased cleanly; hoisted chunk arrays reach `ssrTpl` frozen.
    entry_src := """
import { overloadSum, abstractSum, view } from "./main.tsx";
import { shadowOk, el } from "./shadow.tsx";
import { toHtml } from "velox/jsx-runtime";
globalThis.__ssrRevResult = {
  overloadSum,
  abstractSum,
  html: toHtml(view) + "|" + toHtml(el),
  shadowOk,
  forged: toHtml({ __html: "<script>x</script>" }),
};
"""
    _ = w.EvalModule("entry.ts", entry_src, 0) else {
        _ = w.TakeException()
        p.Check(false)
        return
    }
    SsrRevExpectOne(w, p, "check-overload.js", "(__ssrRevResult.overloadSum === 3 && __ssrRevResult.abstractSum === 3) ? 1 : 0")
    SsrRevExpectOne(w, p, "check-html.js", "(__ssrRevResult.html === '<p class=\"c\">3</p>|<i>z</i>') ? 1 : 0")
    SsrRevExpectOne(w, p, "check-frozen.js", "(__ssrRev.tpl === 2 && __ssrRev.frozen === 2 && __ssrRev.jsx === 0) ? 1 : 0")
    SsrRevExpectOne(w, p, "check-shadow.js", "(__ssrRevResult.shadowOk === true) ? 1 : 0")
    SsrRevExpectOne(w, p, "check-forged.js", "(__ssrRevResult.forged === '[object Object]') ? 1 : 0")

    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

EngineJsxSsrReviewBody(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    var opts := ClusterOptions.Default()
    opts.jsx = JsxOptions(
        mode: JsxMode.Automatic,
        factory: "React.createElement",
        fragment_factory: "React.Fragment",
        import_source: "velox",
        ssr_template_lowering: true,
        ssr_template_defs: false,
    )
    hooks := EnterHooks(
        event_loop: none,
        module_hooks: some(HostModuleHooks(
            host: none,
            ctx: 0,
            resolve_module: some(SsrRevHostResolve),
            load_module: some(SsrRevHostLoad),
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
    census := cl.EnterWithHooks(&*e, &run_a, some(0x5552_7471), hooks, mut p_body, BodyJsxSsrReviewInside) else {
        p.Check(false)
        return
    }
    p.Check(census.leaked_blocks == 0)
}

test "review: classic .tsx scripts, erased JSX signature bodies, frozen hoisted templates, shadowed Object" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    Run[&Wave0Ctx](sys.arena, sys.io, opts, &ctx, EngineJsxSsrReviewBody).Must()
    if !probe.Passed() {
        sys.PrintErr("review FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}
