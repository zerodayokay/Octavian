// Why: verify that TypeScript type erasure compiles each .ts file standalone without consulting
// external type declarations.
//
// What: CompileKind helper and tests comparing bytecode hashes across JS/TS twins and type-error
// programs.
//
// How: compiles TypeScript snippets with and without ambient declarations and confirms identical
// encoded CodeRecord bytes.

import prism

// Compiles `text` as a script of `kind` named `name`; the sink keeps every record encoded.
CompileKind(a: &Arena, name: str into a, text: str, kind: prism.SourceKind): GenError!KeepSink from a {
    src := prism.Source.FromStr(a, name, text, kind, prism.ParseGoal.ScriptGoal) else {
        fail GenInternal(pos: 0)
    }
    unit := prism.ParseSource(a, src, prism.ParseOptions.Default()) else {
        fail GenInternal(pos: 0)
    }
    if unit.canonical_error.IsSome() {
        fail GenInternal(pos: 0)
    }
    var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
    _ = try GenerateScript(a, &unit, mut sink)
    return sink
}

// FNV-1a over every record's encoding, in order, each prefixed by its length: the unit's bytecode hash.
BytecodeHash(sink: &KeepSink): u64 {
    var h: u64 = 0xCBF2_9CE4_8422_2325
    recs := sink.recs.Items()
    for i in 0..recs.Len() {
        bytes := recs[i].Items()
        var n := Cast[u64](bytes.Len())
        for _ in 0..8 {
            h = (h ^ (n & 0xFF)) *% 0x0000_0100_0000_01B3
            n = n >> 8
        }
        for b in bytes {
            h = (h ^ u64(b)) *% 0x0000_0100_0000_01B3
        }
    }
    return h
}

// A program's file that names `Point` and `Shape`, which another file declares.
const UsesTypes: str = "function area(s: Shape, p: Point): number { return s.w * s.h + p.x } let o: Point = { x: 1, y: 2 } as Point; area({ w: 2, h: 3 }, o!);"
// Its JavaScript twin: every type written as spaces.
const UsesTypesJs: str = "function area(s       , p       )         { return s.w * s.h + p.x } let o        = { x: 1, y: 2 }         ; area({ w: 2, h: 3 }, o );"
// The file declaring them.
const DeclaresTypes: str = "interface Point { x: number; y: number } type Shape = { w: number; h: number }; declare const unit: Point;"

test "TS1: a .ts file's bytecode hash is unchanged when a file declaring its types is added or removed" (sys: &System) {
    a := sys.arena
    first := CompileKind(a, "a.ts", UsesTypes, prism.SourceKind.TypeScript).Must()
    alone := BytecodeHash(&first)
    // The declaring file joins the program (compiled in the same engine, before and after)...
    decls := CompileKind(a, "types.ts", DeclaresTypes, prism.SourceKind.TypeScript).Must()
    Assert(decls.recs.Len() == 1) // its script only: no type leaves code behind
    again := CompileKind(a, "a.ts", UsesTypes, prism.SourceKind.TypeScript).Must()
    Assert(BytecodeHash(&again) == alone)
    // ... and its meaning is its JavaScript twin's, byte for byte.
    Assert(UsesTypes.Len() == UsesTypesJs.Len())
    js := CompileKind(a, "a.ts", UsesTypesJs, prism.SourceKind.Script).Must()
    Assert(BytecodeHash(&js) == alone)
    // The hash sees a change of meaning.
    other := CompileKind(a, "a.ts", "function area(s, p) { return s.w * s.h - p.x } let o = { x: 1, y: 2 }; area({ w: 2, h: 3 }, o);", prism.SourceKind.Script).Must()
    Assert(BytecodeHash(&other) != alone)
}

test "types are never checked: a program the checker would reject still compiles" (sys: &System) {
    a := sys.arena
    // `n` is declared a number and given a string; `Missing` names nothing.
    sink := CompileKind(a, "b.ts", "let n: number = 'x' as any as Missing; n.toFixed<Missing>;", prism.SourceKind.TypeScript).Must()
    Assert(sink.recs.Len() == 1)
}
