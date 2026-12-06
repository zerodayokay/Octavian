// Why: Benchmarks SipHash-1-3 key-hashing share against `JSON.parse` on a deterministic key-heavy JSON corpus.
// What: `KeyVocab`, `CorpusObjects`, `KeysPerObject`, `CorpusKeys`, `CorpusPath`, `HashBench`, `HashShareLimit`, `KeyIndex`, `KeyCorpus`, `JsonKeys`, `HashCorpusKeys`, `ShareVerdict`, `ParseScript`, `RunJson`, and `WriteCorpus`.
// How: Generates the 32,000-key corpus deterministically via a SplitMix64 stride so the hash leg hashes keys in order with `hash.Sip13` while the parse leg times `octavian` running `JSON.parse`, checking against the 3% threshold.

import record
import std.fs
import std.hash

/// The corpus's keys: realistic property names, 1 to 22 bytes, most under 16.
export const KeyVocab: [48]str = [
    "id", "name", "type", "value", "x", "y", "width", "height", "createdAt", "updatedAt", "userId", "email",
    "firstName", "lastName", "isActive", "tags", "score", "rank", "lat", "lon", "city", "country", "zip", "phone",
    "status", "priority", "ownerId", "parentId", "children", "count", "price", "currency", "sku", "title",
    "description", "url", "imageUrl", "thumbnailUrl", "category", "subCategory", "manufacturerPartNumber",
    "lastModifiedTimestamp", "a", "b", "ok", "err", "version", "checksumSha256",
]

/// The corpus's shape: CorpusObjects objects of KeysPerObject distinct keys each.
export const CorpusObjects: int = 2000
/// The distinct keys of each corpus object.
export const KeysPerObject: int = 16
/// The key occurrences of the whole corpus, CorpusObjects times KeysPerObject.
export const CorpusKeys: int = 32000

/// The repository path of the committed corpus.
export const CorpusPath: str = "tests/bench/json/keys.json"

/// The `mk bench` block of the hash leg (tests_json.mk).
export const HashBench: str = "json keys sip13"

/// Threshold above which key hashing warrants a specialized short-key hash (3% of `JSON.parse` time).
export const HashShareLimit: f64 = 0.03

// A stateless 64-bit mix (splitmix64's finalizer), so key j of object o is computable without the text.
Mix(x: u64): u64 {
    var z := x +% 0x9E37_79B9_7F4A_7C15
    z = (z ^ (z >> 30)) *% 0xBF58_476D_1CE4_E5B9
    z = (z ^ (z >> 27)) *% 0x94D0_49BB_1331_11EB
    return z ^ (z >> 31)
}

/// The vocabulary index of key j of object o: a per-object start, then a stride of 7, coprime with 48, so an
/// object's 16 keys are distinct.
export KeyIndex(o: int, j: int): int {
    start := Trunc[int](Mix(Cast[u64](o)) % 48)
    return (start + 7 * j) % 48
}

/// The committed corpus's text: a JSON array of CorpusObjects objects, one a line, each value a number, a short
/// string or a boolean. O(size); allocates in a.
export KeyCorpus(a: &Arena): OutOfMemory!str from a {
    var t := Text.New(a)
    try t.Push("[\n")
    for o in 0..CorpusObjects {
        try t.PushChar('{')
        for j in 0..KeysPerObject {
            if j > 0 {
                try t.PushChar(',')
            }
            v := Mix(Cast[u64](o * KeysPerObject + j) +% 0x5EED)
            key := KeyVocab[KeyIndex(o, j)]
            match v % 3 {
                0 { try t.Push(try a.Fmt("\"{k}\":{n}", (k: key, n: v % 100000))) }
                1 { try t.Push(try a.Fmt("\"{k}\":\"v{n}\"", (k: key, n: v % 1000))) }
                _ { try t.Push(try a.Fmt("\"{k}\":{b}", (k: key, b: if v % 2 == 0 { "true" } else { "false" }))) }
            }
        }
        try t.Push(if o + 1 < CorpusObjects { "},\n" } else { "}\n" })
    }
    try t.Push("]\n")
    return t.Done()
}

/// The object keys of a JSON text in order: each string literal followed by `:`. For the corpus, whose strings
/// hold no escapes; O(text); allocates the list in a.
export JsonKeys(a: &Arena, text: str into a): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    bs := text.AsBytes()
    var i := 0
    for i < bs.Len() {
        if bs[i] != 34 {
            i += 1
            continue
        }
        var end := i + 1
        for end < bs.Len() && bs[end] != 34 {
            end += 1
        }
        var after := end + 1
        for after < bs.Len() && (bs[after] == 32 || bs[after] == 10 || bs[after] == 13 || bs[after] == 9) {
            after += 1
        }
        if after < bs.Len() && bs[after] == 58 {
            try out.Push(text[i + 1..end])
        }
        i = end + 1
    }
    return out
}

/// The hash leg's work: `passes` passes over every key occurrence of the corpus, each hashed with `hash.Sip13`
/// under a fixed key (the cost does not depend on the runtime's random secret). The
/// indices are computed once, outside the passes. Returns a multiply-add fold of the hashes (an xor or a rotate-xor cancels over repeated passes), so the work is used.
export HashCorpusKeys(passes: int): u64 {
    var idx: [32000]u8 = [0; 32000]
    for o in 0..CorpusObjects {
        for j in 0..KeysPerObject {
            idx[o * KeysPerObject + j] = Trunc[u8](KeyIndex(o, j))
        }
    }
    key := HashKey.Of(0x0706_0504_0302_0100, 0x0F0E_0D0C_0B0A_0908)
    var acc: u64 = 0
    for p in 0..passes {
        _ = p
        for k in idx {
            acc = acc *% 0x0000_0100_0000_01B3 +% hash.Sip13(KeyVocab[int(k)].AsBytes(), key)
        }
    }
    return acc
}

/// Verdict on the JSON.parse leg: hashing's share of a parse, and whether it is within 3%.
export ShareVerdict(a: &Arena, hash_ns: f64, parse_ns: f64): OutOfMemory!str from a {
    if parse_ns <= 0.0 {
        return "no parse time: the share is owed"
    }
    share := hash_ns / parse_ns
    pct := Fixed(a, share * 100.0, 2) else { "?" }
    if share > HashShareLimit {
        return try a.Fmt("hashing is {p}% of JSON.parse, over HS1's 3%: a faster keyed hash for keys under 16 bytes may be adopted with a published collision analysis (L-136)", (p: pct))
    }
    return try a.Fmt("hashing is {p}% of JSON.parse, within HS1's 3%: SipHash-1-3 stays (L-136)", (p: pct))
}

/// The parse leg's script: the corpus as a string literal, parsed `passes` times. The corpus holds no `'`, `\` or
/// line break inside a string, so one quoted line per corpus line, joined with `+`, is the literal.
export ParseScript(a: &Arena, corpus: str, passes: int): OutOfMemory!str from a {
    var t := Text.New(a)
    try t.Push("var text = ''")
    for line in corpus.Lines() {
        try t.Push(try a.Fmt(" +\n  '{l}'", (l: line)))
    }
    try t.Push(try a.Fmt(";\nfor (var i = 0; i < {n}; i++) JSON.parse(text);\n", (n: passes)))
    return t.Done()
}

// Writes `src` to a fresh file under the temp directory; none when it cannot.
TempScript(sys: &System, name: str, src: str): ?str from sys {
    dir := fs.TempDir(sys.arena, sys.io) else { return none }
    path := sys.arena.Fmt("{d}/{n}", (d: dir, n: name)) else { return none }
    fs.WriteAll(sys.io, path, src.AsBytes()) else { return none }
    return some(path)
}

/// `oct_bench run json`: the hash leg from `mk bench` (HashBench in ./tools/bench), then the parse leg, `octavian` on
/// the corpus parsed --passes times against the same script parsed 0 times, each --runs runs; prints both legs'
/// medians per pass and the 3% verdict, labelled provisional unless MK_TIMING=1.
RunJson(sys: &System, f: &Flags): int {
    a := sys.arena
    if !f.Only(["octavian", "corpus", "passes", "runs", "mk"][..]) || f.rest.Len() > 0 {
        return -1
    }
    passes := CountFlag(f, "passes", 20) else { return -1 }
    runs := CountFlag(f, "runs", MinRuns) else { return -1 }
    if passes < 1 || runs < MinRuns {
        return -1
    }
    corpus := fs.ReadText(a, sys.io, f.Get("corpus", CorpusPath)) else e {
        return Failed(sys, "run json", a.Fmt("cannot read the corpus: {e}", (e)) else { "cannot read the corpus" })
    }
    var mk := f.All(a, "mk") else { return 1 }
    if mk.Len() == 0 {
        for s in DefaultMk {
            mk.Push(s) else { return 1 }
        }
    }
    mark := if (sys.Env("MK_TIMING") else { "" }) == "1" { "" } else { " (provisional: MK_TIMING unset)" }
    printed := RunMkBench(a, sys.io, mk.Items(), HashBench, "./tools/bench") else { return 1 }
    hash_out := match printed {
        .Printed(text) { text }
        .Failed(why) { return Failed(sys, "run json: hash leg", why) }
        _ { return 1 }
    }
    hash_row := match BenchRow(a, hash_out, HashBench, "json-hash", 0) else { return 1 } {
        .Got(row) { row }
        .Failed(why) { return Failed(sys, "run json: hash leg", why) }
        _ { return 1 }
    }
    sys.Print("json hash leg: {k} keys, median {m} ms per pass{p}\n", (k: CorpusKeys, m: Fixed(a, hash_row.median_ns / 1e6, 3) else { "?" }, p: mark)) else {}
    octavian := f.Get("octavian", DefaultOctavian)
    parse_ns := match ParseLeg(sys, octavian, corpus, passes, runs) else { return 1 } {
        .Got(row) { row.median_ns }
        .Failed(why) { return Failed(sys, "run json: parse leg (owed until the shell runs JSON.parse)", why) }
        _ { return 1 }
    }
    sys.Print("json parse leg: median {m} ms per pass{p}\n", (m: Fixed(a, parse_ns / 1e6, 3) else { "?" }, p: mark)) else {}
    sys.Print("{v}\n", (v: ShareVerdict(a, hash_row.median_ns, parse_ns) else { "?" })) else {}
    return 0
}

// The parse leg: a row whose median is nanoseconds per pass, the median run of `passes` parses less the median
// run of none, over `passes`; Failed says why a run failed.
ParseLeg(sys: &System, octavian: str, corpus: str, passes: int, runs: int): OutOfMemory!Step from sys.arena {
    a := sys.arena
    full := TempScript(sys, "oct_bench_json_full.js", try ParseScript(a, corpus, passes)) else {
        return Step.Failed(why: "cannot write the script")
    }
    empty := TempScript(sys, "oct_bench_json_none.js", try ParseScript(a, corpus, 0)) else {
        return Step.Failed(why: "cannot write the script")
    }
    var medians: [2]f64 = [0.0; 2]
    for i, path in [full, empty] {
        times := match try TimeStartup(a, sys.io, [octavian, path][..], 1, runs) {
            .Times(list) { list }
            .Failed(why) { return Step.Failed(why: why) }
            _ { return Step.Failed(why: "no times") }
        }
        medians[i] = (try MedianCI(a, times.Items())).median
    }
    per := (medians[0] - medians[1]) / Cast[f64](passes)
    return Step.Got(row: record.Row(name: "json-parse", median_ns: per, lo_ns: per, hi_ns: per, ok: false, times_ns: List[f64].New(a), bytes: Cast[i64](corpus.Len()), peer: none))
}

/// `oct_bench corpus [--out <file>]`: writes KeyCorpus to the corpus's path (tests_json.mk checks the committed
/// file is this output).
WriteCorpus(sys: &System, f: &Flags): int {
    a := sys.arena
    if !f.Only(["out"][..]) || f.rest.Len() > 0 {
        return -1
    }
    out := f.Get("out", CorpusPath)
    text := KeyCorpus(a) else { return 1 }
    fs.WriteAll(sys.io, out, text.AsBytes()) else e {
        return Failed(sys, "corpus", a.Fmt("cannot write {o}: {e}", (o: out, e)) else { out })
    }
    sys.Print("wrote {o}: {n} bytes, {k} keys\n", (o: out, n: text.Len(), k: CorpusKeys)) else {}
    return 0
}
