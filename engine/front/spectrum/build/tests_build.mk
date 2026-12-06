// Why: verify that spectrum/build constructs valid, deterministic Sem definitions for every Spectrum
// opcode.
//
// What: unit test iterating over all ops.AllOps variants and comparing repeated Build outputs.
//
// How: builds each op twice into separate Sem instances and checks for zero errors and identical
// case/step counts.

import spectrum.ops
import spectrum.sem

test "spectrum/build builds all 159 ops deterministically (X1, X10, X13)" (sys: &System) {
    Assert(Layer() >= 1)
    var s1 := sem.Sem.New(sys.arena)
    var s2 := sem.Sem.New(sys.arena)
    for op in ops.AllOps {
        Build(mut s1, op)
        Build(mut s2, op)
        Assert(!s1.Failed())
        Assert(!s2.Failed())
        Assert(s1.OpId() == Cast[int](ops.OpCode(op)))
        Assert(s1.CaseCount() == s2.CaseCount())
        Assert(s1.StepCount() == s2.StepCount())
        Assert(s1.Fallback() == s2.Fallback())
        Assert(s1.Fallback().Len() > 0)
        Assert(sem.LookupRtEffects(s1.Fallback()).IsSome())
        for c in s1.Cases() {
            Assert(c.terminated)
        }
    }
}
