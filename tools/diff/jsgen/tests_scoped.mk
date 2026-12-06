// Why: Verifies determinism, pinned digest, strict/sloppy `with` gating, and pre/post-declaration capture placement for the scoped grammar.
// What: `ScopedSeed7Digest`, `DeclSite`, `DeclAt`, and three `test` blocks covering `GenerateScoped` and `GenerateIn`.
// How: Asserts FNV-1a digest stability for seed 7 and parses generated code to verify capture closures surround each scoped binding declaration before trailing writes.

// The digest of the scoped grammar's seed 7 programs 0 to 9, pinned like
// Seed7Digest (tests_jsgen.mk).
const ScopedSeed7Digest: u64 = 0xD235BF719121A76A

test "scoped: the same seed and index give the same bytes, pinned for seed 7" (sys: &System) {
    a := sys.arena
    for i in 0..20 {
        x := GenerateScoped(a, 99, i).Must()
        Assert(x == GenerateScoped(a, 99, i).Must())
        Assert(x != GenerateScoped(a, 100, i).Must())
        Assert(x.StartsWith("// jsgen scoped: seed 99, program "))
        Assert(x == GenerateIn(a, Grammar.Scoped, 99, i).Must())
    }
    var h: u64 = 0xCBF29CE484222325
    for i in 0..10 {
        h = Digest(h, GenerateScoped(a, 7, i).Must().AsBytes())
    }
    if h != ScopedSeed7Digest {
        sys.PrintErr("scoped seed 7 digest {h:016x}\n", (h)) else {}
        Assert(false)
    }
}

test "scoped: only L1's constructs; with only in sloppy programs; every form is reached" (sys: &System) {
    a := sys.arena
    var all := Text.New(a)
    for i in 0..60 {
        text := GenerateScoped(a, 3, i).Must()
        for x in Excluded {
            // eval and with are what F13's forms are made of.
            if x != "eval(" && x != "with (" && text.Has(x) {
                sys.PrintErr("scoped program {i} holds `{x}`\n", (i, x)) else {}
                Assert(false)
            }
        }
        if text.Has("\"use strict\";") {
            Assert(!text.Has("with (") && !text.Has("eval("))
        }
        Assert(text.EndsWith("print(\"checksum \" + __ck + \" side \" + __side);\n"))
        all.Push(text).Must()
    }
    text := all.Str()
    for f in ["switch (", "default:", "break;", ": {", "break l", "continue;", "with (", "delete v", "eval(\"var ", "eval(\"v", "let v", "const v", "var v", "\"use strict\";", "(function () {"] {
        if !text.Has(f) {
            sys.PrintErr("no scoped program holds `{f}`\n", (f)) else {}
            Assert(false)
        }
    }
}

// Where a binding is declared in a program's text, and with which kind.
struct DeclSite {
    at: int
    kind: str
}

// DeclAt is where binding `v<id>` is declared in text.
DeclAt(a: &Arena, text: str, id: str): ?DeclSite from text {
    for kind in DeclKinds {
        k := text.Find(a.Fmt("{k}{id} = ", (k: kind, id)).Must()) else {
            continue
        }
        return some(DeclSite(at: k, kind: kind))
    }
    return none
}

test "F9: every binding has a capturing closure on each side of its declaration and a write after both" (sys: &System) {
    a := sys.arena
    for seed in 1..4 {
        for i in 0..30 {
            var g := NewGen(a, Cast[u64](seed), i)
            g.F9([F9Shape.Switch, F9Shape.Labelled, F9Shape.Loop][i % 3]).Must()
            text := g.Done()
            var bindings := 0
            for id in 0..20 {
                name := a.Fmt("v{id}", (id)).Must()
                site := DeclAt(a, text, name) else {
                    continue
                }
                // Loop counters and the closure list are control, not the
                // form's bindings.
                if text.Has(a.Fmt("for (let {n} = ", (n: name)).Must()) || text.Has(a.Fmt("var {n} = [];", (n: name)).Must()) {
                    continue
                }
                at := site.at
                kind := site.kind
                bindings += 1
                // A closure names the binding as `return vN ` or `vN = vN + `.
                reader := a.Fmt("return {n} ", (n: name)).Must()
                writer := a.Fmt(".push(function () {{ {n} = {n} + ", (n: name)).Must()
                before := text[..at]
                after := text[at..]
                Assert(before.Has(reader) || before.Has(writer))
                Assert(after.Has(reader) || after.Has(writer))
                if kind != "const " {
                    // The write statement comes after the last closure made
                    // after the declaration.
                    w := after.Find(a.Fmt("  {n} = {n} * 3 + ", (n: name)).Must()) else {
                        sys.PrintErr("seed {s} form {i}: {n} is never written\n", (s: seed, i, n: name)) else {}
                        Assert(false)
                        continue
                    }
                    Assert(after[..w].Has(reader) || after[..w].Has(writer))
                }
            }
            Assert(bindings >= 2)
        }
    }
}
