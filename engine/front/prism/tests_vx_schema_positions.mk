// Why: A schema lowering error must point at the type the root module named, or an embedder sends its user to the
// wrong place: offsets inside a type argument were counted from its `<`, and offsets inside another module's
// declaration were applied to the root module's text.
// What: Tests of the position a failed lowering reports, in a type argument, a route's second type argument, a local
// declaration and an imported one.
// How: Parses each module against an index and compares the error's offset with where the bad name stands.

const PosTypesSrc: str = "export interface T {\n  a: string;\n  b: Nope;\n}\n"

// The offset of Prism's lowering error for `src`, parsed as `/app/r.ts` against `/app/t.ts`; -1 if it parsed.
PosOfLoweringError(a: &Arena, src: str): VxspError!int {
    var idx := VxTypeSummaryIndex.New(a)
    try idx.AddSource("/app/t.ts", PosTypesSrc, false)
    psrc := try Source.FromStr(a, "/app/r.ts", src, SourceKind.TypeScriptModule, ParseGoal.ModuleGoal)
    var opts := ParseOptions.Default()
    opts.velox_schema_lowering = true
    opts.vx_type_index = some(&idx)
    opts.vx_module_id = "/app/r.ts"
    unit := ParseSource(a, psrc, opts) else err {
        return match err {
            OutOfMemory { fail OutOfMemory }
            LexError(kind: _, pos) { int(pos) }
            ParseError(kind: _, pos, phase: _) { int(pos) }
        }
    }
    if d := unit.canonical_error {
        return int(d.pos)
    }
    return -1
}

// The offset of the `nth` (0-based) occurrence of `needle` in `hay`, or -1.
PosNth(hay: str, needle: str, nth: int): int {
    var from := 0
    var left := nth
    for {
        at := hay[from..].Find(needle) else {
            return -1
        }
        if left == 0 {
            return from + at
        }
        left -= 1
        from = from + at + needle.Len()
    }
}

test "a schema lowering error points at the name the root module used" (sys: &System) {
    a := sys.arena
    in_arg := "function schema(d) { return d; }\nexport const s = schema<Missing>();\n"
    Assert(PosOfLoweringError(a, in_arg).Must() == PosNth(in_arg, "Missing", 0))

    in_object := "function schema(d) { return d; }\nexport const s = schema<{ a: string; b: Missing }>();\n"
    Assert(PosOfLoweringError(a, in_object).Must() == PosNth(in_object, "Missing", 0))

    route_res := "const route = { post(p, o, h) { return o; } };\ninterface Ok { a: string }\nexport const r = route.post<Ok, { b: Missing }>(\"/x\", {}, (x) => x);\n"
    Assert(PosOfLoweringError(a, route_res).Must() == PosNth(route_res, "Missing", 0))

    local_field := "interface L {\n  a: string;\n  b: Nope;\n}\nfunction schema(d) { return d; }\nexport const s = schema<L>();\n"
    Assert(PosOfLoweringError(a, local_field).Must() == PosNth(local_field, "Nope", 0))

    // `Nope` is in `/app/t.ts`; the error stands at the root's `T` in `schema<T>()`.
    imported := "import type { T } from \"./t.ts\";\nfunction schema(d) { return d; }\nexport const s = schema<T>();\n"
    Assert(PosOfLoweringError(a, imported).Must() == PosNth(imported, "T", 1))
}
