// Why: Verifies determinism, pinned corpus digests, excluded-construct absence, checksum mixing, and grammar coverage for `jsgen`.
// What: `Digest`, `Seed7Digest`, `Excluded`, and five `test` blocks covering `Generate` and `Rng`.
// How: Checks FNV-1a digest stability for seed 7, scans generated programs against `Excluded`, and confirms every `TopItem` form appears across sample programs.

// Digest is FNV-1a 64 over bs.
Digest(h0: u64, bs: []u8): u64 {
    var h := h0
    for b in bs {
        h = (h ^ u64(b)) *% 0x100000001B3
    }
    return h
}

// The digest of seed 7's programs 0 to 9, pinned: a change to the grammar,
// the weights or the random source changes every seed's programs, and
// must change this line with it.
const Seed7Digest: u64 = 0xC9563EFA0CBF66CB

test "the same seed and index give the same bytes; another seed or index gives others" (sys: &System) {
    a := sys.arena
    for i in 0..20 {
        x := Generate(a, 99, i).Must()
        y := Generate(a, 99, i).Must()
        Assert(x == y)
        Assert(x != Generate(a, 100, i).Must())
        Assert(x != Generate(a, 99, i + 1).Must())
        Assert(x.StartsWith("// jsgen: seed 99, program "))
    }
    // Program 5 does not depend on the programs made before it.
    var fresh := Arena.New(sys.heap).Must()
    defer fresh.Free()
    Assert(Generate(&fresh, 99, 5).Must() == Generate(a, 99, 5).Must())
    var h: u64 = 0xCBF29CE484222325
    for i in 0..10 {
        h = Digest(h, Generate(a, 7, i).Must().AsBytes())
    }
    Assert(h == Seed7Digest)
}

// Text that must never appear in a generated program: higher-tier syntax,
// iterators, regular expressions, nondeterministic/excluded globals,
// implementation-approximated math, error messages, and source text.
const Excluded = [
    "class ", "function*", "async ", "await", "yield", "import", "export", "=>",
    " of ", "...", "Symbol", "Map", "Set(", "Promise", "Proxy", "Reflect", "RegExp", "BigInt",
    "Math.random", "Date", "WeakRef", "FinalizationRegistry", "Atomics", "setTimeout", "setInterval",
    "**", ".sort(", "Math.sin", "Math.cos", "Math.tan", "Math.exp", "Math.log", "Math.pow", "Math.atan", "Math.hypot", "Math.cbrt",
    ".message", ".toString(", "eval(", "with (", "arguments.callee", "new Function",
]

test "generated programs use only L1's constructs and no excluded object" (sys: &System) {
    a := sys.arena
    for seed in 1..4 {
        for i in 0..100 {
            text := Generate(a, Cast[u64](seed), i).Must()
            for x in Excluded {
                if text.Has(x) {
                    sys.PrintErr("seed {s} program {i} holds `{x}`\n", (s: seed, i, x)) else {}
                    Assert(false)
                }
            }
            Assert(text.EndsWith("print(\"checksum \" + __ck + \" side \" + __side);\n"))
            Assert(!text.Has("\r"))
            // Every value reaches the checksum through __mix: `(__ck + x) | 0`
            // would set it to 0 for a NaN x and erase what came before.
            Assert(!text.Has("(__ck + "))
        }
    }
}

test "every binding a program declares is mixed into its checksum, so no value is dead" (sys: &System) {
    a := sys.arena
    for i in 0..60 {
        text := Generate(a, 5, i).Must()
        for kw in ["var v", "let v", "const v"] {
            var rest := text
            for {
                (before, after) := rest.SplitOnce(kw) else {
                    break
                }
                rest = after
                var n := 0
                for n < after.Len() && after.Byte(n) >= 0x30 && after.Byte(n) <= 0x39 {
                    n += 1
                }
                id := a.Fmt("v{d}", (d: after[..n])).Must()
                // Loop counters and countdowns are control, not values.
                counter := before.EndsWith("for (") || text.Has(a.Fmt("while ({id}--", (id)).Must()) || text.Has(a.Fmt("while (--{id} ", (id)).Must())
                if !counter && !text.Has(a.Fmt("__mix({id});", (id)).Must()) {
                    sys.PrintErr("seed 5 program {i}: {id} is never mixed\n", (i, id)) else {}
                    Assert(false)
                }
            }
        }
    }
}

test "the grammar reaches each of 17 4.2's forms over a few programs" (sys: &System) {
    a := sys.arena
    var all := Text.New(a)
    for i in 0..40 {
        all.Push(Generate(a, 3, i).Must()).Must()
    }
    text := all.Str()
    forms := [
        "< 1500; ", "< 600; ", "get g()", "valueOf: function", "} finally {", "switch ((", ": for (let ", "continue l", "break l",
        "throw new RangeError", "delete ", ".push(", "= function (", "\"use strict\";", "typeof x === \"number\"", ".d = 1;", "do {", "while (",
    ]
    for f in forms {
        if !text.Has(f) {
            sys.PrintErr("no program holds `{f}`\n", (f)) else {}
            Assert(false)
        }
    }
}

test "the random source: Below stays in range, Pick follows the weights' zeros" {
    var r := ForProgram(1, 0)
    for i in 0..1000 {
        _ = i
        n := r.Below(7)
        Assert(n >= 0 && n < 7)
        Assert(r.Pick([0, 3, 0, 1][..]) % 2 == 1)
    }
    var s := ForProgram(1, 0)
    var t := ForProgram(1, 0)
    Assert(s.Next() == t.Next() && s.Next() == t.Next())
    Assert(ForProgram(1, 1).Next() != ForProgram(1, 0).Next())
}
