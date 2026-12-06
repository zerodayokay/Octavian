// Why: Every generated e-graph rewrite must preserve exact value and representation semantics under arbitrary constant and operand inputs without producing non-canonical NaNs or unbounded growth.
// What: `RulesBounds`, `RulesConsts`, `RulesMaxVars`, `RulesFindingKind`, `RulesFinding`, `RulesNoncanonical`, `RulesEval`, `RulesCheck`, `FuzzRules`, and 1 `test` block (`rules` fuzz target).
// How: Instantiates a rule's left-hand side with parameter nodes and fuzzed constants under `RulesMatch`, evaluates all e-graph IDs via `EvalPure` across boundary and fuzzed vectors, and asserts class-union equivalence.

import helios_ir
import layout
import std.mem
import std.testing

// Operand boundaries: int32 edges 0, 1, -1, 2^31 - 1 and -2^31, plus shift counts 32 and 33
// (0 and 1 once masked to five bits; 31 is -1's and 2^31 - 1's).
const RulesBounds: [7]u64 = [0, 1, 0xFFFF_FFFF, 0x7FFF_FFFF, 0x8000_0000, 32, 33]

// The constants an input picks from for a constant variable (or it gives four bytes of its own): the shift-count
// edges, the int32 edges and a power of two.
const RulesConsts: [12]u32 = [0, 1, 2, 3, 31, 32, 33, 64, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF, 0xFFFF_FFFE]

// The most variables a checked rule has, the most operand vectors an input gives, the ids an instance may make, and
// the fixed heap one input runs in (an instance is a dozen ids before its rewrites; the ids bound what they make).
const RulesMaxVars: int = 8
const RulesMaxVectors: int = 8
const RulesMaxIds: int = 512
const RulesHeapBytes: int = 131072

/// Why the checker refused a rule instance.
enum RulesFindingKind: u8 {
    /// A union's two halves evaluate to different values.
    Differs
    /// A union's two halves have different representations.
    Reps
    /// An e-node the interpreter does not evaluate.
    Unevaluable
    /// The table does not describe a left side, or the instance passed `RulesMaxIds`.
    Malformed
    /// A constant whose immediate is not its value's canonical form: a 32-bit constant with high bits set, or a
    /// `ConstBit` other than 0 or 1. It would not hash-cons with the canonical one, and a lowering that reads the
    /// whole immediate would see another value.
    Noncanonical
}

/// A refused instance: the rule, why, and the id it is about.
struct RulesFinding {
    rule: int
    kind: RulesFindingKind
    id: EgraphId
}

// True when e-node `id` is a constant whose immediate is not canonical (see `Noncanonical`).
RulesNoncanonical(eg: &Egraph, id: EgraphId): bool {
    return match eg.Op(id) {
        .ConstInt32 | .ConstUint32 | .ConstIndex32 { (eg.Imm(id) >> 32) != 0 }
        .ConstBit { eg.Imm(id) > 1 }
        _ { false }
    }
}

// Evaluates every id of `eg` in id order (operands come first) with value variable `k` = `inputs[k]`; returns the
// first union whose halves differ, or an e-node that does not evaluate.
RulesEval(eg: &Egraph, inputs: []u64, vals: mut []u64): ?(kind: RulesFindingKind, id: EgraphId) {
    for i in 0..eg.Count() {
        id := Trunc[u32](i)
        if eg.IsUnion(id) {
            l := eg.Arg(id, 0)
            r := eg.Arg(id, 1)
            if eg.Rep(l) != eg.Rep(r) {
                return some((kind: RulesFindingKind.Reps, id: id))
            }
            if vals[int(l)] != vals[int(r)] {
                return some((kind: RulesFindingKind.Differs, id: id))
            }
            vals[i] = vals[int(l)]
            continue
        }
        if eg.IsLeaf(id) && eg.Op(id) == helios_ir.Op.Param {
            slot := eg.Imm(id)
            vals[i] = if slot < Cast[u64](inputs.Len()) { inputs[Cast[int](slot)] } else { 0 }
            continue
        }
        if !eg.IsNode(id) {
            return some((kind: RulesFindingKind.Unevaluable, id: id))
        }
        if RulesNoncanonical(eg, id) {
            return some((kind: RulesFindingKind.Noncanonical, id: id))
        }
        var x: [3]u64 = [0; 3]
        for k in 0..3 {
            o := eg.Arg(id, k)
            if o != EgraphNone {
                x[k] = vals[int(o)]
            }
        }
        vals[i] = EvalPure(eg.Op(id), eg.Imm(id), x[0], x[1], x[2]) else { return some((kind: RulesFindingKind.Unevaluable, id: id)) }
    }
    return none
}

// The slots of left side `lhs`'s value variables (a rule's slots count its constant variables too), each once.
RulesValueSlots(lhs: []RulesTerm, out: mut [RulesMaxVars]u8): int {
    var n := 0
    for t in lhs {
        if t.kind != RulesTermKind.Var {
            continue
        }
        var seen := false
        for j in 0..n {
            seen = seen || out[j] == t.slot
        }
        if !seen && n < RulesMaxVars {
            out[n] = t.slot
            n += 1
        }
    }
    return n
}

// Operand vector `k` of the boundary sweep: value variable j (slot `slots[j]`) takes `RulesBounds` at digit j of `k`
// in base `RulesBounds.Len()`, a variable past the third the digit of `j % 3`, so every pair of the first three sees
// every pair of boundaries; the other slots are 0.
RulesBoundsVector(k: int, slots: []u8, out: mut []u64) {
    for v in 0..out.Len() {
        out[v] = 0
    }
    for j, s in slots {
        var q := k
        for _ in 0..(j % 3) {
            q /= RulesBounds.Len()
        }
        out[int(s)] = RulesBounds[q % RulesBounds.Len()]
    }
}

/// Checks rule `ri` of `rules`/`terms` under `matcher` with constants `consts`, on the boundary sweep and on the
/// `vectors` (each `RulesMaxVars` values). Returns the first finding, or none. `fired` reports whether the left side's
/// node was rewritten.
RulesCheck(a: &Arena, matcher: EgraphMatcher, rules: []RulesRule, terms: []RulesTerm, ri: int, consts: []u32, vectors: []u64, fired: mut bool): layout.CompileError!?RulesFinding {
    r := rules[ri]
    if int(r.first) + int(r.count) > terms.Len() || int(r.vars) > RulesMaxVars || r.count == 0 {
        return some(RulesFinding(rule: ri, kind: RulesFindingKind.Malformed, id: EgraphNone))
    }
    var eg := try Egraph.WithLimit(a, 16, RulesMaxIds, matcher)
    lhs := terms[int(r.first)..int(r.first) + int(r.count)]
    b := RulesBindParams(mut eg, lhs, consts) else {
        return some(RulesFinding(rule: ri, kind: RulesFindingKind.Malformed, id: EgraphNone))
    }
    built := RulesBuildTerm(mut eg, lhs, 0, &b) else {
        return some(RulesFinding(rule: ri, kind: RulesFindingKind.Malformed, id: EgraphNone))
    }
    // `Make` returns the union of the node and its rewrites, or the node itself when none fired.
    *fired = eg.IsUnion(built.id)
    var vals := a.Slice[u64](eg.Count()) else { fail EgLimit() }
    var ops: [RulesMaxVars]u64 = [0; RulesMaxVars]
    nv := int(r.vars)
    var slots: [RulesMaxVars]u8 = [0; RulesMaxVars]
    nval := RulesValueSlots(lhs, mut slots)
    var sweep := 1
    for _ in 0..(if nval < 3 { nval } else { 3 }) {
        sweep *= RulesBounds.Len()
    }
    for k in 0..sweep {
        RulesBoundsVector(k, slots[0..nval], mut ops[0..nv])
        if f := RulesEval(&eg, ops[0..nv], vals) {
            return some(RulesFinding(rule: ri, kind: f.kind, id: f.id))
        }
    }
    var at := 0
    for at + RulesMaxVars <= vectors.Len() {
        if f := RulesEval(&eg, vectors[at..at + RulesMaxVars], vals) {
            return some(RulesFinding(rule: ri, kind: f.kind, id: f.id))
        }
        at += RulesMaxVars
    }
    return none
}

// ---- The fuzz target ----

// Byte `i` of `d`, or 0 past its end.
RulesByte(d: []u8, i: int): u8 {
    return if i < d.Len() { d[i] } else { 0 }
}

// The little-endian u32 at `d[i..i + 4]`, zero past the end.
RulesWord(d: []u8, i: int): u32 {
    return u32(RulesByte(d, i)) | (u32(RulesByte(d, i + 1)) << 8) | (u32(RulesByte(d, i + 2)) << 16) | (u32(RulesByte(d, i + 3)) << 24)
}

/// The body of the `rules` fuzz target: byte 0 picks a rule; then one byte per variable picks its constant
/// from `RulesConsts`, or, at 0xC0 and above, the next four bytes are the constant; the rest are operand vectors of
/// little-endian int32s, `RulesMaxVars` to a vector. A finding is a wrong rule (or a wrong matcher) and panics.
FuzzRules(data: []u8) {
    if data.Len() == 0 {
        return
    }
    var scratch: [RulesHeapBytes]u8 = [0; RulesHeapBytes]
    fh := mem.FixedHeap.New(mut scratch[0..RulesHeapBytes])
    var arena := Arena.NewIn(fh.Alloc()) else {
        // INVARIANT rules-fuzz-heap: an empty fixed heap of RulesHeapBytes always holds an arena's first block
        Panic("rules: no arena in the fixed heap")
    }
    defer arena.Free()
    ri := int(data[0]) % RulesRules.Len()
    var consts: [RulesMaxVars]u32 = [0; RulesMaxVars]
    var i := 1
    for v in 0..RulesMaxVars {
        b := RulesByte(data, i)
        i += 1
        if b >= 0xC0 {
            consts[v] = RulesWord(data, i)
            i += 4
        } else {
            consts[v] = RulesConsts[int(b) % RulesConsts.Len()]
        }
    }
    var vec: [RulesMaxVars * RulesMaxVectors]u64 = [0; RulesMaxVars * RulesMaxVectors]
    var nvec := 0
    for nvec < RulesMaxVectors && i < data.Len() {
        for v in 0..RulesMaxVars {
            vec[nvec * RulesMaxVars + v] = u64(RulesWord(data, i))
            i += 4
        }
        nvec += 1
    }
    var fired := false
    found := RulesCheck(&arena, RulesMatch, RulesRules[..], RulesTerms[..], ri, consts[..], vec[0..nvec * RulesMaxVars], mut fired) else {
        // INVARIANT rules-fuzz-limit: a rule instance is a dozen ids and its rewrites stay far below RulesMaxIds in RulesHeapBytes, so running out is a finding (a rule set that grows without bound), never a skipped input
        Panic("rules: an instance passed the e-graph's limit or the fixed heap")
    }
    if f := found {
        msg := arena.Fmt("rules: rule {n} refused ({k}) at e-graph id {i}", (n: RulesRules[f.rule].name, k: u8(f.kind), i: f.id)) else { "rules: a rule refused" }
        // INVARIANT rules-fuzz: every rule of ir.rules is true modulo 2^32, so a finding is a wrong rule or a wrong matcher (the planted-rule tests show the checker finds both)
        Panic(msg)
    }
}

test "rules" {
    testing.Fuzz(FuzzRules)
}
