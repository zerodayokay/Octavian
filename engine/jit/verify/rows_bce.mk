// Why: bounds-check elimination must only remove checks backed by proofs that still hold on the resulting IR.
//
// What: J34Finding, CheckJ34, and VerifyJ34.
//
// How: delegates each recorded helios.BceProof to helios.BceRecheck against recomputed loop, range,
// and induction facts on the post-BCE Graph and fails CompileError.Verify on any mismatch.

import helios
import helios_ir
import layout

/// One J34 finding: the recorded proof that does not re-check.
export struct J34Finding {
    /// The removed check the proof is about.
    export check: helios_ir.NodeId
    /// The proof's kind.
    export kind: helios.BceProofKind
    /// The proof's position in the record.
    export at: int
}

/// The first recorded proof of `proofs` that does not re-check on `g`, or none. Scratch memory comes from `a`.
/// O(range analysis and the loop tree) plus each proof's re-run (at most `helios.BceAbcdBudget` steps for ABCD's).
export CheckJ34(g: &helios_ir.Graph, proofs: []helios.BceProof, a: &Arena): layout.CompileError!?J34Finding {
    if proofs.Len() == 0 {
        return none
    }
    facts := try helios.BceFacts.Build(a, g)
    var search := try helios.BceSearch.New(a, g.NodeCount())
    for i, p in proofs {
        if !(try helios.BceRecheck(&facts, g, mut search, &p)) {
            return some(J34Finding(check: p.check, kind: p.kind, at: i))
        }
    }
    return none
}

/// Runs J34's row and fails with `CompileError.Verify` at its first finding.
export VerifyJ34(g: &helios_ir.Graph, proofs: []helios.BceProof, a: &Arena): layout.CompileError!void {
    f := try CheckJ34(g, proofs, a)
    if f.IsSome() {
        fail layout.CompileError.Verify()
    }
}
