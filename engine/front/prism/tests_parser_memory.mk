// Why: A bundle can contain thousands of small closures. Growing the
// builder list and retaining every name table made them needlessly costly.
// What: Exercise body indexing, declaration indexing and captures together.
// How: Count the parser's live allocation, including scope-resolution scratch.

import std.mem

const SiblingPairs: int = 384
const NamesPerClosure: int = 5
const ParseBudgetBytes: int = 4 * 1024 * 1024

test "Prism keeps a bundle of sibling closures inside the parser budget" (sys: &System) {
    var source := List[u8].New(sys.arena)
    for _ in 0..SiblingPairs {
        try source.Extend("(function (p) { let a=p+1,b=a+2,c=b+3,d=c+4; return ()=>p+a+b+c+d; });\n".AsBytes())
    }
    counter := mem.Counting.New(sys.heap.Alloc())
    {
        var a := try Arena.NewIn(counter.Alloc())
        defer a.Free()
        unit := try ParseScript(&a, "siblings.js", try str.From(source.Items()), ParseOptions.Default())
        Assert(unit.canonical_error.IsNone())
        Assert(unit.bodies.Len() == 1 + 2 * SiblingPairs)
        for i in 0..SiblingPairs {
            outer := 1 + 2 * i
            inner := outer + 1
            Assert(unit.bodies[outer].parent_body_id == 0)
            Assert(int(unit.bodies[inner].parent_body_id) == outer)
            Assert(unit.scopes[outer].decls.Len() == NamesPerClosure)
            Assert(unit.scopes[inner].captures.Len() == NamesPerClosure)
        }
        Assert(counter.Peak() <= ParseBudgetBytes)
    }
    Assert(counter.Live() == 0 && counter.Bytes() == 0)
}
