// Why: when Spectre index masking is enabled, every elements and typed-array access needs a guarded mask.
//
// What: SpectreFindingKind, SpectreFinding, CheckSpectreMask, CheckSpectreMaskWithProofs,
// VerifySpectreMask, and VerifySpectreMaskWithProofs.
//
// How: wraps helios.HeliosCheckSpectreMaskWithProofs to verify bounds-check dominance, mask placement,
// and power-of-two capacity or dynamic bit-smearing masks across reachable blocks.

import helios
import helios_ir
import layout

/// Alias to the Helios Spectre verifier finding kind.
export type SpectreFindingKind = helios.SpectreFindingKind

/// Alias to one Helios Spectre verifier finding.
export type SpectreFinding = helios.SpectreFinding

/// Checks Spectre index-masking invariants across all reachable blocks of `g` without BCE proofs.
/// Returns all findings; an empty slice means valid.
export CheckSpectreMask(g: &helios_ir.Graph, a: &Arena): layout.CompileError![]SpectreFinding from a {
    return try helios.HeliosCheckSpectreMaskWithProofs(a, g, none)
}

/// Checks Spectre index-masking invariants across `g` with recorded BCE proofs `proofs`.
export CheckSpectreMaskWithProofs(
    g: &helios_ir.Graph, proofs: []helios.BceProof, a: &Arena,
): layout.CompileError![]SpectreFinding from a {
    return try helios.HeliosCheckSpectreMaskWithProofs(a, g, some(proofs))
}

/// Verifies Spectre index-masking invariants on `g`, failing with `CompileError.Verify` on any violation.
export VerifySpectreMask(g: &helios_ir.Graph, a: &Arena): layout.CompileError!void {
    try helios.HeliosVerifySpectreMask(a, g)
}

/// Verifies Spectre index-masking invariants on `g` using recorded BCE proofs `proofs`, failing with
/// `CompileError.Verify` on any violation (or if `proofs` fails J34 re-check).
export VerifySpectreMaskWithProofs(g: &helios_ir.Graph, proofs: []helios.BceProof, a: &Arena): layout.CompileError!void {
    try VerifyJ34(g, proofs, a)
    try helios.HeliosVerifySpectreMaskWithProofs(a, g, some(proofs))
}
