// I6: with `JsxOptions.ssr_template_defs`, the static-template SSR lowering (`parser_jsx_ssr.mk`) wraps each
// hoisted template's frozen chunk array in the hygienic `ssrTplDef` import (`const __ssr_tN = __ssrTplDef(Object.freeze([...]))`).
// The import appears only when the option is on and at least one template was hoisted; a user binding named
// `__ssrTplDef` moves the import to a fresh local; with the option off the output keeps the plain frozen array.

import prism.ts

I6Opts(lowering: bool, defs: bool): ts.JsxOptions {
    return ts.JsxOptions(
        mode: ts.JsxMode.Automatic,
        factory: "React.createElement",
        fragment_factory: "React.Fragment",
        import_source: "velox",
        ssr_template_lowering: lowering,
        ssr_template_defs: defs,
    )
}

// The root body's import whose imported name is `name`, as its local atom's name; `""` when there is none.
I6ImportLocal(u: &ParseUnit, name: str): str from u {
    for imp in u.bodies[0].imports {
        if u.atoms.Name(imp.import_atom) == name {
            return u.atoms.Name(imp.local_atom)
        }
    }
    return ""
}

// Two templates: the card shell (two holes) and the row reached through `.map`.
const I6CardSrc: str = "export function Card(props: any) { return (<div class=\"card\"><h2>{props.title}</h2><ul>{props.items.map((x: any) => <li class=\"it\">{x}</li>)}</ul></div>); }"
const I6Templates: int = 2

test "I6: ssr_template_defs wraps every hoisted template in the hygienic ssrTplDef import" (sys: &System) {
    a := sys.arena

    // On: `ssrTpl` and `ssrTplDef` imported; one `__ssrTplDef(...)` per template, all in the root body.
    u := ParseTsxModWith(a, I6CardSrc, I6Opts(true, true)).Must()
    Assert(u.bodies[0].imports.Len() == 2)
    Assert(I6ImportLocal(&u, "ssrTpl") == "__ssrTpl")
    Assert(I6ImportLocal(&u, "ssrTplDef") == "__ssrTplDef")
    Assert(CountIdentCalls(&u, 0, "__ssrTplDef") == I6Templates)
    Assert(u.atoms.Lookup("__ssr_t0") != NoAtom && u.atoms.Lookup("__ssr_t1") != NoAtom)
    Assert(HasStringLit(&u, "<li class=\"it\">"))
    // The chunk arrays stay frozen inside the wrapper.
    Assert(u.atoms.Lookup("freeze") != NoAtom)

    // A user binding named `__ssrTplDef` keeps its name; the import takes a fresh hygienic local.
    user_src := "const __ssrTplDef = 1; export const k = __ssrTplDef; export const el = <p class=\"x\">{k}</p>;"
    u_user := ParseTsxModWith(a, user_src, I6Opts(true, true)).Must()
    local := I6ImportLocal(&u_user, "ssrTplDef")
    Assert(local != "" && local != "__ssrTplDef")
    Assert(CountIdentCalls(&u_user, 0, local) == 1)
    Assert(CountIdentCalls(&u_user, 0, "__ssrTplDef") == 0)

    // On, but nothing lowers to a template: no `ssrTplDef` import.
    u_none := ParseTsxModWith(a, "export const a = <Comp title=\"hi\" />;", I6Opts(true, true)).Must()
    Assert(I6ImportLocal(&u_none, "ssrTplDef") == "")
    Assert(u_none.atoms.Lookup("__ssrTplDef") == NoAtom)

    // On without the lowering: nothing to wrap.
    u_nolow := ParseTsxModWith(a, I6CardSrc, I6Opts(false, true)).Must()
    Assert(u_nolow.atoms.Lookup("__ssrTplDef") == NoAtom)
    Assert(u_nolow.atoms.Lookup("__ssr_t0") == NoAtom)

    // Off: the plain frozen array, only `ssrTpl` imported.
    u_off := ParseTsxModWith(a, I6CardSrc, I6Opts(true, false)).Must()
    Assert(u_off.bodies[0].imports.Len() == 1)
    Assert(I6ImportLocal(&u_off, "ssrTplDef") == "")
    Assert(u_off.atoms.Lookup("__ssrTplDef") == NoAtom)
    Assert(u_off.atoms.Lookup("__ssr_t0") != NoAtom)
}
