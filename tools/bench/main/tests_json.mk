// Why: Verifies the committed `keys.json` corpus matches `KeyCorpus`, validates 3% hashing and 10% root-shape verdicts, and defines the `json keys sip13` microbenchmark.
// What: `CommittedCorpus`, `HashLeg`, four `test` blocks, and the `"json keys sip13"` `bench` block.
// How: Compares `tests/bench/json/keys.json` byte-for-byte against `KeyCorpus`, checks `JsonKeys` against `KeyVocab`/`KeyIndex`, and exercises `ShareVerdict` and `RootShapeVerdict` boundaries.

import std.fs
import std.testing

// The committed corpus, read from the repository root above the test's directory.
CommittedCorpus(sys: &System): ?str from sys {
    for prefix in ["", "../", "../../"] {
        path := sys.arena.Fmt("{p}{c}", (p: prefix, c: CorpusPath)) else { return none }
        match fs.ReadText(sys.arena, sys.io, path) {
            ok(text) { return some(text) }
            err(_) {}
        }
    }
    return none
}

test "the committed corpus is KeyCorpus's output, and its keys are the sequence the hash leg hashes" (sys: &System) {
    a := sys.arena
    text := CommittedCorpus(sys).Must()
    Assert(text == KeyCorpus(a).Must())
    keys := JsonKeys(a, text).Must()
    Assert(keys.Len() == CorpusKeys && CorpusObjects * KeysPerObject == CorpusKeys)
    var short := 0
    for o in 0..CorpusObjects {
        var seen: u64 = 0
        for j in 0..KeysPerObject {
            k := KeyIndex(o, j)
            Assert(keys.Items()[o * KeysPerObject + j] == KeyVocab[k])
            // An object's keys are distinct.
            Assert((seen & (Cast[u64](1) << Cast[u64](k))) == 0)
            seen |= Cast[u64](1) << Cast[u64](k)
            if KeyVocab[k].Len() < 16 {
                short += 1
            }
        }
    }
    // Most keys are short (< 16 bytes).
    Assert(short * 10 > CorpusKeys * 8)
    Assert(JsonKeys(a, "{\"a\" : 1, \"b\": \"c\", \"d\":[\"e\"]}").Must().Len() == 3)
}

test "HS1's verdict: 3% of JSON.parse's time is within, above it reopens the hash; no parse time is owed" (sys: &System) {
    a := sys.arena
    Assert(ShareVerdict(a, 3.0, 100.0).Must().Has("within HS1's 3%"))
    Assert(ShareVerdict(a, 3.1, 100.0).Must().Has("over HS1's 3%"))
    Assert(ShareVerdict(a, 1.0, 0.0).Must().Has("owed"))
}

test "the parse leg's script holds the corpus as one literal and parses it the given times" (sys: &System) {
    a := sys.arena
    s := ParseScript(a, "[\n{\"a\":1}\n]\n", 7).Must()
    Assert(s == "var text = '' +\n  '[' +\n  '{\"a\":1}' +\n  ']';\nfor (var i = 0; i < 7; i++) JSON.parse(text);\n")
}

test "B9's verdict: function root shapes at 10% keep S9, above it moves k > 8 to the capture block" (sys: &System) {
    a := sys.arena
    within := ParseCensus("# census\nshapes | a.js | 60 | 6\nshapes | b.js | 40 | 4\n").Must()
    Assert(within.programs == 2 && within.shapes == 100 && within.function_roots == 10)
    Assert(RootShapeVerdict(a, &within).Must().Has("within 10%: S9 stays"))
    over := ParseCensus("shapes | a.js | 100 | 11\n").Must()
    Assert(RootShapeVerdict(a, &over).Must().Has("over 10%"))
    Assert(ParseCensus("shapes | a.js | 5 | 6\n").IsNone() && ParseCensus("shape | a.js | 5 | 1\n").IsNone() && ParseCensus("shapes | a.js | x | 1\n").IsNone())
    empty := ParseCensus("").Must()
    Assert(RootShapeVerdict(a, &empty).Must().Has("owed"))
}

// The hash leg: n passes of Sip13 over the corpus's 32,000 key occurrences.
HashLeg(n: int) {
    Assert(HashCorpusKeys(n) != 0 || n == 0)
}

test "json keys sip13" {
    testing.Bench(HashLeg)
}
