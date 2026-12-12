// Why: A large bundle should keep only one live copy of the emitter scratch.
// What: Compile many siblings on a fixed heap and read their saved code after generation.
// How: Parse and retain the output in the test arena. Only generation draws on the budget.

import prism
import std.mem

const BatchFunctions: int = 384
const BatchBodyTerms: int = 48
const EmitterHeapBytes: int = 2 * 1024 * 1024

test "Lumen reuses one emitter arena across sibling bodies" (sys: &System) {
    a := sys.arena
    var source := List[u8].New(a)
    for _ in 0..BatchFunctions {
        try source.Extend("(function (x) {".AsBytes())
        for _ in 0..BatchBodyTerms {
            try source.Extend("x = (x + 3) | 0;".AsBytes())
        }
        try source.Extend("return x; });\n".AsBytes())
    }
    unit := try prism.ParseScript(a, "batch.js", try str.From(source.Items()), prism.ParseOptions.Default())
    Assert(unit.canonical_error.IsNone())
    Assert(unit.bodies.Len() == BatchFunctions + 1)
    var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
    {
        scratch := try a.Slice[u8](EmitterHeapBytes)
        fh := mem.FixedHeap.New(mut scratch[..])
        var work := try Arena.NewIn(fh.Alloc())
        defer work.Free()
        root := try GenerateScript(&work, &unit, mut sink)
        Assert(int(root) == unit.bodies.Len())
    }
    first := try RecordOf(a, &sink, 1)
    last := try RecordOf(a, &sink, Trunc[u32](BatchFunctions))
    Assert(first.param_count == 1 && first.code.Len() > BatchBodyTerms)
    Assert(first.code.Len() == last.code.Len())
    Assert(first.source_start < last.source_start)
}
