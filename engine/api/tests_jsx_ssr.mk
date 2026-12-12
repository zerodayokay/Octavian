// End-to-end execution gate test for D4:
// Compiles & executes the 200-row `InvoicePage` TSX module with `ssr_template_lowering: true`,
// verifying zero `_jsx`/`_jsxs` calls in the 200-row render loop, hoisted template reuse,
// XSS-safe escaping of dynamic inputs, clean fallback for blocked/dynamic JSX, and `VerifyHeap() == 0`.

import oct_exec.runtime
import oct_heap.halo
import oct_heap.word
import std.atomic
import std.dyn

const SsrModIdRuntime: u32 = 301
const SsrModIdInvoice: u32 = 302

const JsxSsrRuntimeSrc: str = """
globalThis.__ssrStats = { tpl: 0, jsx: 0, jsxs: 0, tplArrays: new Set() };
// Rendered HTML is branded with a module-private Symbol: user data (e.g. a JSON `{ __html }`) can never forge it.
const HTML = Symbol("velox.html");
function esc(s) {
    return String(s)
        .replace(/&/g, "&amp;")
        .replace(/</g, "&lt;")
        .replace(/>/g, "&gt;")
        .replace(/"/g, "&quot;");
}
function renderVal(v) {
    if (v === null || v === undefined || v === false) return "";
    if (Array.isArray(v)) {
        let o = "";
        for (let i = 0; i < v.length; i++) o += renderVal(v[i]);
        return o;
    }
    if (typeof v === "object" && typeof v[HTML] === "string") return v[HTML];
    if (typeof v === "object" && v.__vnode) return "<vnode:" + String(v.type) + ">";
    return esc(v);
}
export function ssrTpl(chunks, ...vals) {
    globalThis.__ssrStats.tpl++;
    globalThis.__ssrStats.tplArrays.add(chunks);
    let out = chunks[0];
    for (let i = 0; i < vals.length; i++) {
        out += renderVal(vals[i]) + chunks[i + 1];
    }
    return { [HTML]: out };
}
export function toHtml(v) {
    return renderVal(v);
}
export function jsx(type, props) {
    globalThis.__ssrStats.jsx++;
    return { __vnode: true, type, props };
}
export function jsxs(type, props) {
    globalThis.__ssrStats.jsxs++;
    return { __vnode: true, type, props };
}
export const Fragment = Symbol.for("velox.fragment");
"""

const JsxSsrInvoiceTsxSrc: str = """
export function InvoicePage(props: any) {
  return (
    <html lang="en">
      <head>
        <meta charset="utf-8" />
        <title>{props.title}</title>
      </head>
      <body>
        <h1>{props.heading}</h1>
        <table>
          <thead>
            <tr><th>#</th><th>SKU</th><th class="num">Qty</th><th class="num">Price</th><th class="num">Total</th></tr>
          </thead>
          <tbody>
            {props.items.map((item: any) => (
              <tr>
                <td>{item.index}</td>
                <td class="sku">{item.sku}</td>
                <td class="num">{item.qty}</td>
                <td class="num">{item.price}</td>
                <td class="num">{item.total}</td>
              </tr>
            ))}
          </tbody>
          <tfoot>
            <tr><td colspan="4">Total</td><td class="num">{props.grandTotal}</td></tr>
          </tfoot>
        </table>
      </body>
    </html>
  );
}
export function UnsafeMix(props: any) {
  const Comp = (p: any) => <span>{p.v}</span>;
  return [
    <script>alert(1)</script>,
    <a href={props.url}>link</a>,
    <button onClick={props.fn}>btn</button>,
    <div {...props.extra}>sp</div>,
    <td class={props.cls}>dyn</td>,
    <Comp v="ok" />,
  ];
}
"""

JsxSsrHostResolve(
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
        *out_id = SsrModIdRuntime
        return HostModuleStatus.Ok
    }
    if spec == "./invoice.tsx" {
        *out_id = SsrModIdInvoice
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

JsxSsrHostLoad(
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
    if module_id == SsrModIdRuntime {
        *out_kind = HostModuleKindJs
        out_source.Extend(JsxSsrRuntimeSrc.AsBytes()) else { return HostModuleStatus.Unsupported }
        return HostModuleStatus.Ok
    }
    if module_id == SsrModIdInvoice {
        *out_kind = HostModuleKindTsx
        out_source.Extend(JsxSsrInvoiceTsxSrc.AsBytes()) else { return HostModuleStatus.Unsupported }
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

BodyJsxSsrInside(w: mut Inside, p_ref: mut &Wave0Probe) {
    p := *p_ref
    got_jsx := w.JsxOptions(w.a) else {
        p.Check(false)
        return
    }
    p.Check(got_jsx.mode == JsxMode.Automatic && got_jsx.import_source == "velox" && got_jsx.ssr_template_lowering)

    entry_src := """
import { InvoicePage, UnsafeMix } from "./invoice.tsx";
import { toHtml } from "velox/jsx-runtime";
const items = [];
for (let i = 0; i < 200; i++) {
  items.push({
    index: i + 1,
    sku: i === 0 ? '<script>x</script>&"' : ("SKU-" + i),
    qty: (i % 5) + 1,
    price: 10,
    total: ((i % 5) + 1) * 10,
  });
}
const page = InvoicePage({ title: "Inv #1", heading: "Invoice", items, grandTotal: 6000 });
const html = toHtml(page);
const tplAfterInvoice = globalThis.__ssrStats.tpl;
const jsxAfterInvoice = globalThis.__ssrStats.jsx;
const jsxsAfterInvoice = globalThis.__ssrStats.jsxs;
const distinctTplArrays = globalThis.__ssrStats.tplArrays.size;
const mix = UnsafeMix({ url: "https://example.com", fn: () => {}, extra: { id: "e" }, cls: "c" });
const jsxAfterMix = globalThis.__ssrStats.jsx;
globalThis.__ssrResult = {
  tplAfterInvoice,
  jsxAfterInvoice,
  jsxsAfterInvoice,
  distinctTplArrays,
  jsxAfterMix,
  mixLen: mix.length,
  hasMeta: html.indexOf('<meta charset="utf-8">') >= 0 && html.indexOf("</meta>") < 0,
  hasEscapedXss: html.indexOf('<td class="sku">&lt;script&gt;x&lt;/script&gt;&amp;&quot;</td>') >= 0,
  hasLastRow: html.indexOf('<tr><td>200</td><td class="sku">SKU-199</td>') >= 0,
  hasFoot: html.indexOf('<tfoot><tr><td colspan="4">Total</td><td class="num">6000</td></tr></tfoot>') >= 0,
  forgedEscaped: toHtml({ __html: '<b>x</b>' }) === '[object Object]' && toHtml([{ __html: '<i>' }, '<']) === '[object Object]&lt;',
};
"""
    _ = w.EvalModule("entry.ts", entry_src, 0) else {
        p.Check(false)
        return
    }
    check_v := w.Eval("verify.js", "(function() { const r = globalThis.__ssrResult; if (!r) return -1; if (r.jsxAfterInvoice !== 0) return -2; if (r.jsxsAfterInvoice !== 0) return -3; if (r.tplAfterInvoice !== 201) return -4; if (r.distinctTplArrays !== 2) return -5; if (!r.hasMeta) return -6; if (!r.hasEscapedXss) return -7; if (!r.hasLastRow) return -8; if (!r.hasFoot) return -9; if (r.mixLen !== 6) return -10; if (r.jsxAfterMix < 6) return -11; if (!r.forgedEscaped) return -12; return 1; })()") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(check_v) && word.UnboxInt32(check_v) == 1)

    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

EngineJsxSsrBody(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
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
            resolve_module: some(JsxSsrHostResolve),
            load_module: some(JsxSsrHostLoad),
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
    census := cl.EnterWithHooks(&*e, &run_a, some(0x5552_7470), hooks, mut p_body, BodyJsxSsrInside) else {
        p.Check(false)
        return
    }
    p.Check(census.leaked_blocks == 0)
}

test "200-row InvoicePage TSX executes with zero _jsx/_jsxs calls and hoisted ssrTpl templates" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    Run[&Wave0Ctx](sys.arena, sys.io, opts, &ctx, EngineJsxSsrBody).Must()
    if !probe.Passed() {
        sys.PrintErr("FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}
