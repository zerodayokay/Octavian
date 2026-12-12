// Gate tests for D4: Prism compile-time zero-VNode static-template TSX SSR lowering.

import prism.ts

ParseTsxModWith(a: &Arena, src_text: str, jsx: ts.JsxOptions): ?ParseUnit from a {
    s := Source.FromStr(a, "page.tsx", src_text, SourceKind.TsxModule, ParseGoal.ModuleGoal) else { return none }
    var o := ParseOptions.Default()
    o.jsx = jsx
    u := ParseSource(a, s, o) else { return none }
    if u.canonical_error.IsSome() || u.diagnostics.Len() > 0 {
        return none
    }
    return some(u)
}

HasStringLit(u: &ParseUnit, needle: str): bool {
    for sl in u.lits.strings.Items() {
        s := str.From(sl.cooked) else { "" }
        if s == needle {
            return true
        }
    }
    return false
}

CountIdentCalls(u: &ParseUnit, body_idx: int, name: str): int {
    target := u.atoms.Lookup(name)
    if target == NoAtom {
        return 0
    }
    nodes := u.bodies[body_idx].nodes
    var n := 0
    for nd in nodes {
        if nd.kind == NodeKind.CallExpr {
            callee := nodes[int(nd.a)]
            if callee.kind == NodeKind.IdentRef && callee.a == target {
                n += 1
            }
        }
    }
    return n
}

SsrAutoOpts(enable_ssr: bool): ts.JsxOptions {
    return ts.JsxOptions(
        mode: ts.JsxMode.Automatic,
        factory: "React.createElement",
        fragment_factory: "React.Fragment",
        import_source: "velox",
        ssr_template_lowering: enable_ssr,
        ssr_template_defs: false,
    )
}

test "InvoicePage TSX hoists static templates and emits zero _jsx/_jsxs inside <tr> loop" (sys: &System) {
    a := sys.arena
    invoice_src := "export function InvoicePage(props: any) { return (<html lang=\"en\"><head><meta charset=\"utf-8\" /><title>{props.title}</title></head><body><h1>{props.heading}</h1><table><thead><tr><th>#</th><th>SKU</th><th class=\"num\">Qty</th><th class=\"num\">Price</th><th class=\"num\">Total</th></tr></thead><tbody>{props.items.map((item: any) => (<tr><td>{item.index}</td><td class=\"sku\">{item.sku}</td><td class=\"num\">{item.qty}</td><td class=\"num\">{item.price}</td><td class=\"num\">{item.total}</td></tr>))}</tbody><tfoot><tr><td colspan=\"4\">Total</td><td class=\"num\">{props.grandTotal}</td></tr></tfoot></table></body></html>); }"

    // 1. With ssr_template_lowering: true -> ONLY `ssrTpl` imported, hoisted `__ssr_t0`/`__ssr_t1`, ZERO `_jsx`/`_jsxs`!
    u := ParseTsxModWith(a, invoice_src, SsrAutoOpts(true)).Must()
    Assert(u.bodies[0].imports.Len() == 1)
    imp := u.bodies[0].imports[0]
    Assert(u.atoms.Name(imp.import_atom) == "ssrTpl")
    Assert(u.atoms.Name(imp.local_atom) == "__ssrTpl")
    Assert(HasStringLit(&u, "velox/jsx-runtime"))
    Assert(u.atoms.Lookup("_jsx") == NoAtom)
    Assert(u.atoms.Lookup("_jsxs") == NoAtom)
    Assert(u.atoms.Lookup("_Fragment") == NoAtom)
    Assert(u.atoms.Lookup("__ssr_t0") != NoAtom)
    Assert(u.atoms.Lookup("__ssr_t1") != NoAtom)

    // Verify hoisted template array chunks for the `<tr>` loop body and outer `<html>` shell.
    Assert(HasStringLit(&u, "<tr><td>"))
    Assert(HasStringLit(&u, "</td><td class=\"sku\">"))
    Assert(HasStringLit(&u, "</td><td class=\"num\">"))
    Assert(HasStringLit(&u, "</td></tr>"))
    Assert(HasStringLit(&u, "<html lang=\"en\"><head><meta charset=\"utf-8\"><title>"))
    Assert(!HasStringLit(&u, "</meta>"))

    // Verify zero `_jsx`/`_jsxs` calls and zero VNode ObjectExprs in the row arrow body (body 2) and page body (body 1).
    Assert(u.bodies.Len() == 3)
    Assert(CountIdentCalls(&u, 1, "__ssrTpl") == 1)
    Assert(CountIdentCalls(&u, 2, "__ssrTpl") == 1)
    Assert(CountNodes(&u, 2, NodeKind.ObjectExpr) == 0)
    Assert(CountNodes(&u, 1, NodeKind.ObjectExpr) == 0)

    // Verify compile-time HTML escaping of static attributes & text.
    esc_src := "export const x = <p title=\"a&b&quot;c<d>e\">1 &lt; 2 &amp; 3</p>;"
    // Note: JSX raw text `<p>a & b</p>` escapes `&` -> `&amp;`, and `title="a&b"` escapes `&` -> `&amp;`.
    _ = esc_src
    esc_src2 := "export const x = <p title=\"a&b'c\">1 & 2</p>;"
    u_esc := ParseTsxModWith(a, esc_src2, SsrAutoOpts(true)).Must()
    Assert(HasStringLit(&u_esc, "<p title=\"a&amp;b&#39;c\">1 &amp; 2</p>"))
    // Static text quotes/apostrophes escape exactly like the runtime escaper.
    u_q := ParseTsxModWith(a, "export const x = <p>Say \"hi\" & 'bye'</p>;", SsrAutoOpts(true)).Must()
    Assert(HasStringLit(&u_q, "<p>Say &quot;hi&quot; &amp; &#39;bye&#39;</p>"))

    // 2. With ssr_template_lowering: false (default) -> ZERO `__ssrTpl`/`__ssr_t0`, standard `_jsx`/`_jsxs`!
    u_off := ParseTsxModWith(a, invoice_src, SsrAutoOpts(false)).Must()
    Assert(u_off.atoms.Lookup("__ssrTpl") == NoAtom)
    Assert(u_off.atoms.Lookup("__ssr_t0") == NoAtom)
    Assert(u_off.atoms.Lookup("_jsx") != NoAtom)
    Assert(u_off.atoms.Lookup("_jsxs") != NoAtom)
}

test "XSS-unsafe tags, URI/event/style/dynamic attrs, spreads, fragments, and components fall back to _jsx/_jsxs" (sys: &System) {
    a := sys.arena
    ssr_on := SsrAutoOpts(true)

    // Every single one of these cases MUST NOT use `__ssrTpl` and MUST fall back cleanly to `_jsx`/`_jsxs`!
    fallbacks := [
        "export const a = <script>alert(1)</script>;",
        "export const a = <iframe title=\"x\"></iframe>;",
        "export const a = <style>body{}</style>;",
        "export const a = <object data=\"x\"></object>;",
        "export const a = <embed />;",
        "export const a = <applet></applet>;",
        "export const a = <base />;",
        "export const a = <a href={x}>click</a>;",
        "export const a = <a href=\"javascript:alert(1)\">click</a>;",
        "export const a = <img src=\"/a.png\" />;",
        "export const a = <form action=\"/submit\"></form>;",
        "export const a = <button formAction=\"/x\">go</button>;",
        "export const a = <img srcSet=\"a 1x\" />;",
        "export const a = <a ping=\"/p\">go</a>;",
        "export const a = <video poster=\"/p.jpg\"></video>;",
        "export const a = <table background=\"/b.jpg\"></table>;",
        "export const a = <button onClick={f}>go</button>;",
        "export const a = <div onclick=\"alert(1)\">go</div>;",
        "export const a = <div style=\"color:red\">go</div>;",
        "export const a = <div srcdoc=\"<b>x</b>\">go</div>;",
        "export const a = <div {...p}>go</div>;",
        "export const a = <td class={cls}>go</td>;",
        "export const a = <li key=\"k1\">go</li>;",
        "export const a = <Comp title=\"hi\" />;",
        "export const a = <><p>1</p></>;",
    ]
    for src in fallbacks {
        u := ParseTsxModWith(a, src, ssr_on).Must()
        // For `<><p>1</p></>`, the fragment itself uses `_jsx`/`_Fragment` while inner `<p>1</p>` is safe;
        // for all other 24 cases, `__ssrTpl` must not appear at all!
        if src != "export const a = <><p>1</p></>;" {
            Assert(u.atoms.Lookup("__ssrTpl") == NoAtom)
            Assert(u.atoms.Lookup("__ssr_t0") == NoAtom)
        } else {
            Assert(u.atoms.Lookup("_Fragment") != NoAtom)
            Assert(u.atoms.Lookup("_jsx") != NoAtom)
        }
        Assert(u.atoms.Lookup("_jsx") != NoAtom || u.atoms.Lookup("_jsxs") != NoAtom)
    }

    // Nested blocked tag inside eligible outer element: `<script>` MUST stay `_jsx("script", ...)`, never flattened!
    nested := ParseTsxModWith(a, "export const x = <div><script>alert(1)</script><span>ok</span></div>;", ssr_on).Must()
    Assert(nested.atoms.Lookup("__ssrTpl") != NoAtom)
    Assert(nested.atoms.Lookup("_jsx") != NoAtom)
    Assert(HasStringLit(&nested, "<div>"))
    Assert(HasStringLit(&nested, "<span>ok</span></div>"))
    Assert(!HasStringLit(&nested, "<script>"))

    // Hygienic collision avoidance when user code defines `__ssrTpl` and `__ssr_t0`!
    hyg := ParseTsxModWith(
        a,
        "const __ssrTpl = 1; const __ssr_t0 = 2; export const el = <div>{__ssrTpl + __ssr_t0}</div>;",
        ssr_on,
    ).Must()
    Assert(hyg.bodies[0].imports.Len() == 1)
    Assert(hyg.atoms.Name(hyg.bodies[0].imports[0].import_atom) == "ssrTpl")
    Assert(hyg.atoms.Name(hyg.bodies[0].imports[0].local_atom) == "__ssrTpl$1")
    Assert(hyg.atoms.Lookup("__ssr_t0$1") != NoAtom)
}

test "[B-8]: data, cite and codebase URI attributes fall back to _jsx on every tag" (sys: &System) {
    a := sys.arena
    ssr_on := SsrAutoOpts(true)

    // The runtime escaper's URI attributes (`vx_bindings/html/escape.mk` `UriAttrNames`): a lowered template would emit
    // their static `javascript:` values verbatim, so each must stay a `_jsx` call the runtime sanitizes.
    uri_fallbacks := [
        "export const a = <object data=\"javascript:alert(1)\"></object>;",
        "export const a = <q cite=\"javascript:alert(1)\">x</q>;",
        "export const a = <applet codebase=\"javascript:alert(1)\"></applet>;",
        "export const a = <div data=\"javascript:alert(1)\">x</div>;",
        "export const a = <div cite=\"javascript:alert(1)\">x</div>;",
        "export const a = <div codebase=\"javascript:alert(1)\">x</div>;",
        "export const a = <blockquote cite=\"javascript:alert(1)\">x</blockquote>;",
        "export const a = <del cite=\"javascript:alert(1)\">x</del>;",
        "export const a = <ins cite=\"javascript:alert(1)\">x</ins>;",
    ]
    for src in uri_fallbacks {
        u := ParseTsxModWith(a, src, ssr_on).Must()
        Assert(u.atoms.Lookup("__ssrTpl") == NoAtom)
        Assert(u.atoms.Lookup("__ssr_t0") == NoAtom)
        Assert(u.atoms.Lookup("_jsx") != NoAtom || u.atoms.Lookup("_jsxs") != NoAtom)
        Assert(!HasStringLit(&u, "javascript:alert(1)\">"))
    }

    // `data-*` attributes are not URI attributes: they still lower.
    data_attr := ParseTsxModWith(a, "export const a = <div data-id=\"7\">x</div>;", ssr_on).Must()
    Assert(data_attr.atoms.Lookup("__ssrTpl") != NoAtom)
    Assert(HasStringLit(&data_attr, "<div data-id=\"7\">x</div>"))
}
