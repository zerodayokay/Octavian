// Why: verify bytecode cache round-trips, key sensitivity, corruption rejection, mandatory
// verification, and fuzz resilience.
//
// What: FuzzBytecode and unit tests covering cache hit/miss behavior, bit-flip/truncation rejection,
// resealed hostile entries, and fuzz corpus targets.
//
// How: compiles test fixtures through LumaWriter, checks image equality and
// verifier acceptance across distinct function numberings, and asserts no panics on arbitrary fuzz
// mutations.

import lumen
import lumen.verify
import oct_base.bits
import oct_heap.trusted
import oct_platform.vm
import prism
import std.hash
import std.mem
import std.simd
import std.testing

// A sink that keeps each function's image and the record read back from it, numbered from `base` (two code
// tables number functions differently), and answers the verifier's questions about them (LV12, LV14).
view struct Images {
    a: &Arena
    base: u32
    imgs: List[List[u8]]
    recs: List[lumen.CodeRecord]
}

impl lumen.RecordSink for Images {
    Make(mut self, rec: &lumen.CodeRecord, body_id: u32): lumen.LumenError!u32 {
        img := try lumen.WriteImage(self.a, rec)
        var kept := List[u8].New(self.a)
        try kept.Resize(img.Len(), 0)
        (mut kept.ItemsMut()[..]).CopyFrom(img)
        try self.imgs.Push(kept)
        try self.recs.Push(try lumen.ReadImage(self.a, img))
        return self.base + Trunc[u32](self.recs.Len() - 1)
    }
}

impl verify.ChildCaptures for Images {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        if fn_index < self.base || int(fn_index - self.base) >= self.recs.Len() {
            return none
        }
        return some(self.recs.Items()[int(fn_index - self.base)].captures.Items())
    }
}

// An empty sink in `a` numbering from 1.
NewImages(a: &Arena): Images from a {
    return ImagesFrom(a, 1)
}

// An empty sink in `a` numbering from `base`.
ImagesFrom(a: &Arena, base: u32): Images from a {
    return Images(a: a, base: base, imgs: List[List[u8]].New(a), recs: List[lumen.CodeRecord].New(a))
}

// A function with no nested functions to ask about.
struct NoKids {
    unused: u8
}

impl verify.ChildCaptures for NoKids {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        return none
    }
}

// lumen/tests_gen.mk's UnitSources, copied (tests are not exported): keep the lists equal.
const UnitSources: [50]str = [
    "var a = 1, b = a + 2 * 3; a = b - 1; a += 2; b++; --a;",
    "function f(x, y) { return x < y ? x : y } f(1, 2); f.call(null, 3, 4);",
    "function g(o) { o.p = o.q; o['r' + 1] = o[0]; delete o.p; return typeof o.r }",
    "function h(a, b) { var c = (a && b || !a) ?? b; c ||= 1; c &&= 2; c ??= 3; return c }",
    "function k() { let x = 1; const y = x + 1; { let z = y; x = z } return x }",
    "function l(n) { var s = 0; for (let i = 0; i < n; i++) { if (i % 2) continue; s += i } return s }",
    "function m(o) { var r = []; for (var k in o) r.push(k); for (const v of o) r.push(v); return r }",
    "function n(v) { switch (v) { case 1: return 'a'; case 2: case 3: return 'b'; default: return 'c' } }",
    "function p(v) { switch (v) { case 'x': v = 1; break; case f(): v = 2 } return v }",
    "function q() { try { a() } catch (e) { return e } finally { b() } }",
    "function r(n) { outer: for (;;) { for (const x of n) { if (x) break outer; continue outer } } }",
    "function s() { for (const x of y) { try { return x } finally { z() } } }",
    "function t(a) { do { a-- } while (a > 0); while (a < 3) a++; return a }",
    "function u() { var a = [1, , 3, ...b, 4]; var o = {x: 1, 'y': 2, [k]: 3, ...o2, m() {}, get g() { return 1 }, set g(v) {}}; return [a, o] }",
    "function v() { return `a${b}c${d}` + tag`x${y}z` }",
    "function w(o) { return o?.a?.[b]?.(c) ?? o.d?.e }",
    "function x(a = 1, {b, c: [d, ...e]} = {}, ...f) { return a + b + d + e.length + f.length }",
    "function y() { let [a, b = 2, , ...c] = z; ({p: a, q: b = 3, ...c} = z); [a, b] = [b, a]; return a }",
    "function z() { var x = 1; var f = function () { return x }; var g = () => this; return f() + g() }",
    "function aa() { let c = 0; return { inc: () => ++c, get: () => c } }",
    "function ab() { var fs = []; for (let i = 0; i < 3; i++) fs.push(() => i); return fs }",
    "function ac(o) { with (o) { x = y + 1; var z = x } return z }",
    "function ad() { return arguments.length + arguments[0] }",
    "function ae() { 'use strict'; return new Foo(1, ...bar) instanceof Foo && 'p' in this && /re/g.test(1n) }",
    "function af(o) { let a = 1; { let b = 2; with (o) { for (;;) { if (a + b) break; q = () => b } } } return a }",
    "function ag(n) { blk: { if (n) break blk; n = 1 } try { try { n() } finally { if (n) return 1 } } catch { n = 2 } return n }",
    "function ah(xs) { a: for (const x of xs) { for (const y of x) { try { if (y) continue a; break a } finally { f(y) } } } }",
    "function ai(v) { var r; switch (v) { case 1: { let t = 1; r = () => t; break } case 2: r = 2; default: r = 3 } return r }",
    "function aj(o) { 'x' in o; ~o; -o; +o; void o; o.a++; o[1]--; o.b += 2; o.c ??= 3; return delete o?.d }",
    "function f1() {} var g1 = function () {}; function f2() { return f1() + g1() }",
    "function ba(a, b) { const c = 1; debugger; if (a) c = 2; if (b) throw a ** b % c / 2 << 1 >> 2 >>> 3 & 4 | 5 ^ 6; return typeof zz }",
    "function bb(o, k) { let {} = o; let {[k]: a, 0: b, c = 1} = o; delete o[k]; delete o.p; return a + b + c }",
    "function bc(o) { with (g()) { typeof x; delete y; z = 1; w++ } return o?.m() + o?.[1]?.n() }",
    "function bd(xs) { for (const [a, b] of xs) { if (a) break; } let [c] = xs; return new F(...xs) + f(...xs) + c }",
    "function be() { let t = 0; const h = () => { t = 1; return t }; const o = {get a() { return 1 }, set a(v) {}, [k]() {}}; return h() + o.a + t }",
    "function bg(a, b) { h(q); let q = a - b; return new F(q) }",
    "var top = () => arguments; function bf(a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q, r, s, t, u, v, w, x, y, z) { delete a.b }",
    "function bh(a = 1, {b} = {}, ...c) { var d = a; let e = b; { let f = c; d = f } return a + b + c + d + e }",
    "function bi(a, b) { return [a == b, a != b, a !== b, a <= b, a >= b] }",
    "function bj([a, b] = [], c = a) { var a2 = a; for (let i = 0; i < c; i++) { let j = i; a2 += j } return a2 + b }",
    "var v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40; function bk(o) { delete o.fresh_name_after_many_atoms }",
    "function bl(o) { with (o) { arguments[0] = 1 } arguments.length; return () => arguments }",
    "1; if (x) { 2 } else { 3 } l: try { 4; break l } finally { 5 } do { 6 } while (0); switch (x) { case 1: 7 }",
    "function bm(v, o) { [o.a, o[v] = 1, ...o.r] = v; ({p: o.q, [v]: o.u = 2, ...o.s} = v); let {...t} = v; return t }",
    "function bn(a, b) { while (a && !b || b) { a-- } for (;;) { if (!(a || b)) break } return a ? b : !a }",
    "var p; p ||= function () {}; var q = {'s': function () {}, 1() {}, get [p]() { return 1 }}",
    "function bo(xs) { for (const x of xs) { try { if (x) continue; return x } finally { xs = 0 } } }",
    "function bp() { return (o) => { with (o) { return arguments } } }",
    "var fe = function bq(n) { return n ? bq(n - 1) : 0 }; let gl = 1; gl + 1; const gc = 2;",
    "function br() { x = 0; h(x); let x = 1; g = () => x }",
]

// The tables outside a record LV7 bounds: the generator names one message (ThrowConstAssign's).
const GenLimits: verify.Limits = verify.Limits(intrinsics: 0, runtime_fns: 0, messages: 1, module_vars: 0)

// The build ids of two builds.
const BuildA: BuildId = [0xA5; 32]
const BuildB: BuildId = [0x5A; 32]

// A script whose root (ordinal 1) names its one nested function (ordinal 0) by a Function constant.
const TwoFns: str = "function f(x) { return x + 1 } f(2)"

// The key of `src` as a classic script under `opts`, by `build`.
ScriptKey(src: str, opts: &prism.ParseOptions, build: &BuildId): Key {
    return KeyOf(src.AsBytes(), prism.SourceKind.Script, prism.ParseGoal.ScriptGoal, opts, &prism.VxNoTypeDeps, build)
}

// An entry and the images the compile that wrote it made.
struct WrittenEntry {
    entry: []u8
    fresh: Images
}

// The entry of `src` compiled as a script by build BuildA, and the images the compile made; none when the source
// does not compile or the writer seals no entry.
Written(a: &Arena, src: str): ?WrittenEntry from a {
    opts := prism.ParseOptions.Default()
    unit := prism.ParseScript(a, "t.js", src, opts) else {
        return none
    }
    var atoms := TestSessionAtoms.New(a, 1)
    map := atoms.MakeAtomMap(a, &unit) else { return none }
    lookup := MapAtomLookup.FromUnit(a, &unit, &map) else { return none }
    var w := LumaWriter.New(a, NewImages(a), lookup) else {
        return none
    }
    root := lumen.GenerateScriptWith(a, &unit, mut w, &map) else {
        return none
    }
    key := ScriptKey(src, &opts, &BuildA)
    (entry, inner) := w.Seal(root, &key, &BuildA)
    sealed := entry else {
        return none
    }
    return some(WrittenEntry(entry: sealed, fresh: inner))
}

// An entry's bytes before its trailer.
Body(entry: []u8): []u8 from entry {
    return entry[0..entry.Len() - TrailerBytes]
}

// Whether `entry` loads as a hit for `key` and BuildA; none when the load fails.
Hits(a: &Arena, entry: []u8, key: &Key): ?bool {
    var into := NewImages(a)
    var atoms := TestSessionAtoms.New(a, 1)
    got := LoadScript(a, entry, some(key), &BuildA, mut into, mut atoms) else {
        return none
    }
    return some(got.IsSome())
}

// The images of `src` compiled with no cache into a sink numbering from `base`, parsed under atom hash key
// `hash_key` (each cluster has its own secret); none when the source does not compile.
Fresh(a: &Arena, src: str, base: u32, hash_key: HashKey, atoms: mut TestSessionAtoms): ?Images from a {
    var opts := prism.ParseOptions.Default()
    opts.hash_key = hash_key
    unit := prism.ParseScript(a, "t.js", src, opts) else {
        return none
    }
    var sink := ImagesFrom(a, base)
    map := atoms.MakeAtomMap(a, &unit) else { return none }
    _ = lumen.GenerateScriptWith(a, &unit, mut sink, &map) else {
        return none
    }
    return some(sink)
}

test "cache: LB8: every unit source compiles, writes its entry, reloads into another numbering as a fresh compile there, and passes Verify" (sys: &System) {
    a := sys.arena
    opts := prism.ParseOptions.Default()
    var v := verify.Verifier.New(a)
    // The writer's functions are numbered from 1; the loading table's from 1000, as another process's would be.
    base: u32 = 1000
    for src in UnitSources {
        w := Written(a, src).Must()
        var loaded := ImagesFrom(a, base)
        key := ScriptKey(src, &opts, &BuildA)
        var atoms := TestSessionAtoms.New(a, base)
        root := LoadScript(a, w.entry, some(&key), &BuildA, mut loaded, mut atoms).Must().Must()
        // A fresh compile in the loading process: its own numbering and its own atom hash key.
        fresh := Fresh(a, src, base, HashKey.Of(0x0123_4567, 0x89AB_CDEF), mut atoms).Must()
        // The root is the script, made last, and every image is byte for byte the fresh compile's, Function
        // constants included.
        Assert(root == base + Trunc[u32](loaded.recs.Len() - 1) && loaded.imgs.Len() == fresh.imgs.Len())
        Assert(loaded.imgs.Len() == w.fresh.imgs.Len())
        for i in 0..loaded.imgs.Len() {
            Assert(simd.Equal(loaded.imgs.Items()[i].Items(), fresh.imgs.Items()[i].Items()))
        }
        for i in 0..loaded.recs.Len() {
            verify.Verify(mut v, &loaded.recs.Items()[i], &GenLimits, &loaded) else {
                Assert(false)
            }
        }
    }
}

test "cache: the key changes with the source, every option, the kind, the goal and the build, and only with them" (sys: &System) {
    src := "var a = 1; a + 2"
    base := prism.ParseOptions.Default()
    k := ScriptKey(src, &base, &BuildA)
    // The same inputs give the same key; the stack bounds and the atom hash key change nothing.
    var same := base
    same.stack_limit = 1 << 30
    same.stack_reserve = 1 << 20
    same.hash_key = HashKey.Of(7, 9)
    Assert(simd.Equal(&k, &ScriptKey(src, &same, &BuildA)))
    // The key is BLAKE3 over the prefix and the source as one stream.
    var whole := List[u8].New(sys.arena)
    whole.Resize(40, 0).Must()
    whole.ItemsMut()[0] = Trunc[u8](lumen.LumenFormatVersion)
    (mut whole.ItemsMut()[8..40]).CopyFrom(&BuildA)
    for b in src.AsBytes() {
        whole.Push(b).Must()
    }
    Assert(simd.Equal(&k, &hash.Blake3(whole.Items())))
    // Each of these changes the key.
    Assert(!simd.Equal(&k, &ScriptKey("var a = 1; a + 3", &base, &BuildA)))
    Assert(!simd.Equal(&k, &ScriptKey(src, &base, &BuildB)))
    var o := base
    o.strict = true
    Assert(!simd.Equal(&k, &ScriptKey(src, &o, &BuildA)))
    o = base
    o.allow_new_target = true
    Assert(!simd.Equal(&k, &ScriptKey(src, &o, &BuildA)))
    o = base
    o.allow_super_prop = true
    Assert(!simd.Equal(&k, &ScriptKey(src, &o, &BuildA)))
    o = base
    o.allow_super_call = true
    Assert(!simd.Equal(&k, &ScriptKey(src, &o, &BuildA)))
    o = base
    o.in_class_field_init = true
    Assert(!simd.Equal(&k, &ScriptKey(src, &o, &BuildA)))
    Assert(!simd.Equal(&k, KeyOf(src.AsBytes(), prism.SourceKind.TypeScript, prism.ParseGoal.ScriptGoal, &base, &prism.VxNoTypeDeps, &BuildA)[..]))
    Assert(!simd.Equal(&k, KeyOf(src.AsBytes(), prism.SourceKind.Script, prism.ParseGoal.EvalGoal, &base, &prism.VxNoTypeDeps, &BuildA)[..]))
}

test "cache: the option bits differ for every source kind, goal and set of flags" (sys: &System) {
    kinds := [
        prism.SourceKind.Script,
        prism.SourceKind.Module,
        prism.SourceKind.TypeScript,
        prism.SourceKind.TypeScriptModule,
        prism.SourceKind.Tsx,
        prism.SourceKind.TsxModule,
    ]
    goals := [prism.ParseGoal.ScriptGoal, prism.ParseGoal.ModuleGoal, prism.ParseGoal.EvalGoal, prism.ParseGoal.FunctionGoal]
    var seen: [1024]bool = [false; 1024]
    var count := 0
    for kind in kinds {
        for goal in goals {
            for mask in 0..32 {
                var o := prism.ParseOptions.Default()
                o.strict = mask & 1 != 0
                o.allow_new_target = mask & 2 != 0
                o.allow_super_prop = mask & 4 != 0
                o.allow_super_call = mask & 8 != 0
                o.in_class_field_init = mask & 16 != 0
                b := int(OptionBits(kind, goal, &o))
                Assert(b < 1024 && !seen[b])
                seen[b] = true
                count += 1
            }
        }
    }
    Assert(count == 6 * 4 * 32)
}

test "cache: a hit under its key; a miss for a changed source, option or build, and for a mismatched header" (sys: &System) {
    a := sys.arena
    w := Written(a, TwoFns).Must()
    opts := prism.ParseOptions.Default()
    key := ScriptKey(TwoFns, &opts, &BuildA)
    Assert(Hits(a, w.entry, &key).Must())
    // The host's hook finds an entry by its key: a changed source or option asks for another key, and the entry
    // read under that key is a miss as well.
    var strict := opts
    strict.strict = true
    other_src := ScriptKey("function f(x) { return x + 2 } f(2)", &opts, &BuildA)
    other_opts := ScriptKey(TwoFns, &strict, &BuildA)
    Assert(!simd.Equal(&other_src, &key) && !simd.Equal(&other_opts, &key))
    Assert(!Hits(a, w.entry, &other_src).Must() && !Hits(a, w.entry, &other_opts).Must())
    // Another build misses, under its own key or under this one.
    other_build := ScriptKey(TwoFns, &opts, &BuildB)
    var into := NewImages(a)
    var atoms := TestSessionAtoms.New(a, 1)
    Assert(LoadScript(a, w.entry, some(&other_build), &BuildB, mut into, mut atoms).Must().IsNone())
    Assert(LoadScript(a, w.entry, some(&key), &BuildB, mut into, mut atoms).Must().IsNone())
    Assert(into.recs.Len() == 0)
}

test "cache: every truncation and every flipped bit of the trailer or the body is a miss, and makes nothing" (sys: &System) {
    a := sys.arena
    src := "var a = [1, 2]; a.length"
    w := Written(a, src).Must()
    opts := prism.ParseOptions.Default()
    key := ScriptKey(src, &opts, &BuildA)
    n := w.entry.Len()
    for cut in 0..n {
        Assert(!Hits(a, w.entry[0..cut], &key).Must())
    }
    var bad := a.Slice[u8](n).Must()
    for i in 0..n {
        for bit in 0..8 {
            bad.CopyFrom(w.entry)
            bad[i] ^= Trunc[u8](1 << bit)
            var into := NewImages(a)
            var atoms := TestSessionAtoms.New(a, 1)
            Assert(LoadScript(a, bad[..], some(&key), &BuildA, mut into, mut atoms).Must().IsNone() && into.recs.Len() == 0)
        }
    }
}

// Whether `w.Make(rec, lumen.NoSourceBody)` fails with BadConstEntry.
MakeRefused(w: mut LumaWriter[Images], rec: &lumen.CodeRecord): bool {
    var refused := false
    _ = w.Make(rec, lumen.NoSourceBody) else err {
        match err {
            lumen.BadConstEntry { refused = true }
            _ {}
        }
    }
    return refused
}

test "cache: the writer refuses a Function constant naming no function made through it before, and seals nothing for a root it did not make" (sys: &System) {
    a := sys.arena
    key: Key = [0; 32]
    var plain_cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Script, 0)
    plain := plain_cb.Build().Must()
    // Function 99 was never made through this writer, so the entry cannot name it by ordinal.
    var stray_cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Script, 0)
    _ = stray_cb.consts.AddFunction(99).Must()
    stray := stray_cb.Build().Must()
    var w_stray := LumaWriter.New(a, NewImages(a), MapAtomLookup.New(a)).Must()
    Assert(MakeRefused(mut w_stray, &stray))
    // A record naming the index the sink is about to give it names no earlier function.
    var self_cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Script, 0)
    _ = self_cb.consts.AddFunction(2).Must()
    names_self := self_cb.Build().Must()
    var w_self := LumaWriter.New(a, NewImages(a), MapAtomLookup.New(a)).Must()
    Assert(w_self.Make(&plain, lumen.NoSourceBody).Must() == 1)
    Assert(MakeRefused(mut w_self, &names_self))
    // A root the writer never made seals no entry.
    var w_root := LumaWriter.New(a, NewImages(a), MapAtomLookup.New(a)).Must()
    made := w_root.Make(&plain, lumen.NoSourceBody).Must()
    Assert(w_root.Seal(made + 1, &key, &BuildA).entry.IsNone())
    // A parent made after the child it names seals, the child named by its ordinal, 0, not its index, 1.
    var w_ok := LumaWriter.New(a, NewImages(a), MapAtomLookup.New(a)).Must()
    child := w_ok.Make(&plain, lumen.NoSourceBody).Must()
    var parent_cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Script, 0)
    _ = parent_cb.consts.AddFunction(child).Must()
    parent_rec := parent_cb.Build().Must()
    parent := w_ok.Make(&parent_rec, lumen.NoSourceBody).Must()
    (entry, inner) := w_ok.Seal(parent, &key, &BuildA)
    body := Body(entry.Must())
    Assert(child == 1 && inner.recs.Len() == 2)
    Assert(U32At(body, OffCount) == 2 && U32At(body, OffRoot) == 1 && U32At(body, FnConstAt(body, 1).Must()) == 0)
}

// Recomputes `entry`'s trailer after an edit, as a hostile writer under the right key would.
Reseal(entry: mut []u8) {
    body := entry.Len() - TrailerBytes
    sum := hash.Blake3(entry[0..body])
    (mut entry[body..]).CopyFrom(&sum)
}

// What a resealed entry loads as: a miss that made nothing, a hit with a record the verifier refused, a hit it
// accepted, or Broken, which must never occur: the load failed other than for want of memory (a record that decoded
// never makes the sink fail), or a miss made records.
enum Reload {
    Miss
    Refused
    Accepted
    Broken
}

// What a hostile writer under the right key can make of `data`, an entry without its trailer: the entry resealed,
// loaded under the key and build its header names into a sink in `a`, and every record of a hit verified.
ResealedLoad(a: &Arena, data: []u8): OutOfMemory!Reload {
    if data.Len() < AtomHeaderBytes {
        return Reload.Miss
    }
    var entry := try a.Slice[u8](data.Len() + TrailerBytes)
    (mut entry[0..data.Len()]).CopyFrom(data)
    Reseal(mut entry[..])
    var key: Key = [0; 32]
    var build: BuildId = [0; 32]
    (mut key).CopyFrom(data[OffKey..OffKey + 32])
    (mut build).CopyFrom(data[OffBuild..OffBuild + 32])
    var into := NewImages(a)
    var atoms := TestSessionAtoms.New(a, 1)
    got := LoadScript(a, entry[..], some(&key), &build, mut into, mut atoms) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            _ { return Reload.Broken }
        }
    }
    if got.IsNone() {
        return if into.recs.Len() == 0 && atoms.entries.Len() == 0 { Reload.Miss } else { Reload.Broken }
    }
    var v := verify.Verifier.New(a)
    var accepted := true
    for i in 0..into.recs.Len() {
        verify.Verify(mut v, &into.recs.Items()[i], &GenLimits, &into) else err {
            match err {
                OutOfMemory { fail OutOfMemory }
                _ { accepted = false }
            }
        }
    }
    return if accepted { Reload.Accepted } else { Reload.Refused }
}

// ResealedLoad of `data` in an arena of its own; none when memory runs out.
LoadAlone(sys: &System, data: []u8): ?Reload {
    var a := Arena.New(sys.heap) else {
        return none
    }
    defer a.Free()
    got := ResealedLoad(&a, data) else {
        return none
    }
    return some(got)
}

// A sweep's index of a load's outcome: 0 a miss, 1 a refused hit, 2 an accepted hit, 3 Broken or out of memory.
OutcomeIndex(got: ?Reload): int {
    r := got else {
        return 3
    }
    return match r {
        Reload.Miss { 0 }
        Reload.Refused { 1 }
        Reload.Accepted { 2 }
        Reload.Broken { 3 }
    }
}

test "cache: any flipped bit or truncation, resealed, loads as a hit or a miss, never a panic; a miss makes nothing and a hit goes to the verifier" (sys: &System) {
    body := Body(Written(sys.arena, TwoFns).Must().entry)
    n := body.Len()
    var bad := sys.arena.Slice[u8](n).Must()
    var outcomes: [4]int = [0, 0, 0, 0]
    for i in 0..n {
        for bit in 0..8 {
            bad.CopyFrom(body)
            bad[i] ^= Trunc[u8](1 << bit)
            outcomes[OutcomeIndex(LoadAlone(sys, bad[..]))] += 1
        }
    }
    for cut in 0..n {
        outcomes[OutcomeIndex(LoadAlone(sys, body[0..cut]))] += 1
    }
    // Every outcome occurs, so the sweep reached the loader's checks and the verifier's; none is Broken.
    Assert(outcomes[0] > 0 && outcomes[1] > 0 && outcomes[2] > 0 && outcomes[3] == 0)
}

// A copy of `body` in `a` with the u32 at `at` set to `v`.
Patched(a: &Arena, body: []u8, at: int, v: u32): OutOfMemory![]u8 from a {
    var out := try a.Slice[u8](body.Len())
    out.CopyFrom(body)
    _ = bits.WriteU32LE(out, at, v)
    return out[..]
}

// A copy of `body` in `a` with `n` zero bytes inserted at `at`.
Gapped(a: &Arena, body: []u8, at: int, n: int): OutOfMemory![]u8 from a {
    var out := try a.Slice[u8](body.Len() + n)
    (mut out[0..at]).CopyFrom(body[0..at])
    (mut out[at..at + n]).Fill(0)
    (mut out[at + n..]).CopyFrom(body[at..])
    return out[..]
}

// The offset in `body`, an entry without its trailer, of the function index in image `ordinal`'s first Function
// constant; none when the image has none.
FnConstAt(body: []u8, ordinal: int): ?int {
    index_at := body.Len() - int(U32At(body, OffAtomSecLen)) - IndexEntryBytes * int(U32At(body, OffCount))
    var at := AtomHeaderBytes
    for i in 0..ordinal {
        at += int(U32At(body, index_at + IndexEntryBytes * i))
    }
    dir := at + lumen.ImageDirOffset + 8 * lumen.ImageSecConsts
    consts := at + int(U32At(body, dir))
    for i in 0..int(U32At(body, dir + 4)) {
        e := consts + i * lumen.ImageConstBytes
        if body[e + ConstTagAt] == lumen.ConstTagToU8(lumen.ConstTag.Function) {
            return some(e + ConstFnAt)
        }
    }
    return none
}

test "cache: a resealed entry whose version, count, root, image index or Function constant is wrong is a miss that makes nothing" (sys: &System) {
    a := sys.arena
    body := Body(Written(a, TwoFns).Must().entry)
    index_at := body.Len() - int(U32At(body, OffAtomSecLen)) - 2 * IndexEntryBytes
    len0 := U32At(body, index_at)
    len1 := U32At(body, index_at + IndexEntryBytes)
    fn_at := FnConstAt(body, 1).Must()
    // As written: two functions, the root last, its Function constant naming its child, ordinal 0.
    Assert(U32At(body, OffCount) == 2 && U32At(body, OffRoot) == 1 && U32At(body, fn_at) == 0)
    Assert(LoadAlone(sys, body).Must() == Reload.Accepted)
    // Format 1 used two operands for CreateArgs. Reject it before decoding any cached function.
    Assert(LoadAlone(sys, Patched(a, body, OffVersion, 1).Must()).Must() == Reload.Miss)
    // Source body IDs are dense and cannot exceed the function count.
    Assert(LoadAlone(sys, Patched(a, body, index_at + BodyIdOffset, U32At(body, OffCount)).Must()).Must() == Reload.Miss)
    // The count, the root, one length.
    Assert(LoadAlone(sys, Patched(a, body, OffCount, 3).Must()).Must() == Reload.Miss)
    Assert(LoadAlone(sys, Patched(a, body, OffCount, 1).Must()).Must() == Reload.Miss)
    Assert(LoadAlone(sys, Patched(a, body, OffRoot, 2).Must()).Must() == Reload.Miss)
    Assert(LoadAlone(sys, Patched(a, body, index_at, len0 + 1).Must()).Must() == Reload.Miss)
    // A length past the entry's end, and bytes between the images and the table that no length covers.
    Assert(LoadAlone(sys, Patched(a, body, index_at + IndexEntryBytes, len1 + 4096).Must()).Must() == Reload.Miss)
    Assert(LoadAlone(sys, Gapped(a, body, index_at, 8).Must()).Must() == Reload.Miss)
    // Lengths that still add up but split the images in the wrong place.
    Assert(LoadAlone(sys, Patched(a, Patched(a, body, index_at, len0 + 8).Must(), index_at + IndexEntryBytes, len1 - 8).Must()).Must() == Reload.Miss)
    // A Function constant naming its own ordinal, a later one, or one far past the count.
    Assert(LoadAlone(sys, Patched(a, body, fn_at, 1).Must()).Must() == Reload.Miss)
    Assert(LoadAlone(sys, Patched(a, body, fn_at, 2).Must()).Must() == Reload.Miss)
    Assert(LoadAlone(sys, Patched(a, body, fn_at, 0xFFFF_FFFF).Must()).Must() == Reload.Miss)
}

test "cache: a hit makes unverified functions, and an entry whose record the verifier refuses is never published (SX19)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 41, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16) else {
        Assert(false)
        _ = cta.Release()
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    var ct := table
    var v := verify.Verifier.New(&a)
    src := "var a = 1; a + 2"
    w := Written(&a, src).Must()
    opts := prism.ParseOptions.Default()
    key := ScriptKey(src, &opts, &BuildA)

    // A hit makes its function unverified; VerifyAndPublish over its trusted image sets the bit.
    var sink := lumen.TrustedSink(code_table: mut ct, store: &cta, a: &a)
    var atoms := TestSessionAtoms.New(&a, 1)
    good := LoadScript(&a, w.entry, some(&key), &BuildA, mut sink, mut atoms).Must().Must()
    Assert(!ct.States().Get(good).Must().IsVerified())
    verify.VerifyAndPublish(mut v, &a, &cap, ct.States(), good, &GenLimits, &NoKids(unused: 0)).Must()
    Assert(ct.States().Get(good).Must().IsVerified())

    // The same entry with the script's register count zeroed and the trailer recomputed still loads, but its
    // record breaks a verifier rule, so its bit stays clear and the runtime compiles the source instead.
    var bad := a.Slice[u8](w.entry.Len()).Must()
    bad.CopyFrom(w.entry)
    bad[AtomHeaderBytes + 8] = 0
    bad[AtomHeaderBytes + 9] = 0
    Reseal(mut bad[..])
    var sink2 := lumen.TrustedSink(code_table: mut ct, store: &cta, a: &a)
    tampered := LoadScript(&a, bad[..], some(&key), &BuildA, mut sink2, mut atoms).Must().Must()
    _ = verify.VerifyAndPublish(mut v, &a, &cap, ct.States(), tampered, &GenLimits, &NoKids(unused: 0)) else {}
    Assert(!ct.States().Get(tampered).Must().IsVerified())

    // A and R at their largest, resealed: the code table takes them unchecked, but the verifier refuses the
    // record (LV1's frame cap), so nothing runs and nothing panics.
    bad.CopyFrom(w.entry)
    for k in 4..6 {
        bad[AtomHeaderBytes + k] = 0xFF
    }
    for k in 8..10 {
        bad[AtomHeaderBytes + k] = 0xFF
    }
    Reseal(mut bad[..])
    var sink3 := lumen.TrustedSink(code_table: mut ct, store: &cta, a: &a)
    huge := LoadScript(&a, bad[..], some(&key), &BuildA, mut sink3, mut atoms).Must().Must()
    _ = verify.VerifyAndPublish(mut v, &a, &cap, ct.States(), huge, &GenLimits, &NoKids(unused: 0)) else {}
    Assert(!ct.States().Get(huge).Must().IsVerified())

    Assert(ct.FreeImages(&cta) == 3)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

// The fuzz target's work on `data` within its 64 KiB fixed heap: ResealedLoad, none when the heap runs out.
FuzzLoad(data: []u8): ?Reload {
    var scratch: [65536]u8 = [0; 65536]
    fh := mem.FixedHeap.New(mut scratch[0..65536])
    var a := Arena.NewIn(fh.Alloc()) else {
        return none
    }
    defer a.Free()
    got := ResealedLoad(&a, data) else {
        return none
    }
    return some(got)
}

/// Fuzz target body for `bytecode`, wired into the shell fuzz harness. Each
/// input runs both halves the front member owns: the cache half (any bytes, resealed and read under the key and
/// build their header names, load as a hit whose records the verifier accepts or refuses, or as a miss that makes
/// nothing) and the verifier half (verify.FuzzBytecodeVerify: a generated record mutated as the bytes say is
/// refused, rejected or accepted, and an accepted one keeps the verifier's invariants) without panicking. The
/// target shares one corpus (`testdata/fuzz/bytecode/`) that seeds both verification and execution fuzzing.
export FuzzBytecode(data: []u8) {
    if got := FuzzLoad(data) {
        // INVARIANT CACHE-RELOAD: a resealed entry loads as a hit for the verifier or as a miss that makes nothing.
        Assert(got != Reload.Broken)
    }
    verify.FuzzBytecodeVerify(data)
}

test "cache: the fuzz target's heap takes a real entry to a hit the verifier accepts" (sys: &System) {
    Assert(FuzzLoad(Body(Written(sys.arena, TwoFns).Must().entry)).Must() == Reload.Accepted)
}

test "bytecode" {
    testing.Fuzz(FuzzBytecode)
}
