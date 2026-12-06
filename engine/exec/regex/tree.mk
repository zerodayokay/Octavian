// Why: Provides uniform AST accessors, nullability checks, and capture-slot range queries over Prism's `ParsedPattern` tree.
// What: Internal `Tree`, `Slots`, `Inner`, `IsModifierGroup`, and `Tree.{Child,Nullable,AllNullable,AnyNullable,SlotsIn,WidenSlots}`.
// How: Normalizes differences in how `RegNode` variants store child indices (`val` vs `aux_a`) and computes whether nodes can match empty or contain captures.

import oct_front.prism.regexp

/// The pattern tree being compiled or analysed.
plain view struct Tree {
    nodes: []regexp.RegNode
    children: []u32
}

/// Child `k` of a Sequence or Disjunction node.
Tree.Child(&self, n: regexp.RegNode, k: u32): u32 {
    return self.children[Cast[int](n.aux_a + k)]
}

/// The one child of a group, quantifier or lookaround node (a CaptureGroup keeps it in `aux_a`, the others in
/// `val`).
Inner(n: regexp.RegNode): u32 {
    return if n.kind == regexp.RegNodeKind.CaptureGroup { n.aux_a } else { n.val }
}

/// Modifier bits of a `(?ims-ims:...)` group (the parser's `ParseModifierFlags`).
const ModIgnoreCase: u32 = 1
const ModMultiline: u32 = 2
const ModDotAll: u32 = 4

/// True for a NonCaptureGroup that changes modifiers (`flags` bit 0; `aux_a` adds, `aux_b` removes).
IsModifierGroup(n: regexp.RegNode): bool {
    return n.kind == regexp.RegNodeKind.NonCaptureGroup && n.flags & 1 != 0
}

/// True when node `i` can match the empty string (ECMA-262 22.2.2.3.1's empty check needs it only for the bodies
/// of optional iterations).
Tree.Nullable(&self, i: u32): bool {
    n := self.nodes[Cast[int](i)]
    return match n.kind {
        .Literal | .Dot | .BuiltinClass | .UnicodeProp | .CharClass { false }
        .Sequence { self.AllNullable(n) }
        .Disjunction { self.AnyNullable(n) }
        .Quantifier { n.aux_a == 0 || self.Nullable(n.val) }
        .CaptureGroup | .NonCaptureGroup { self.Nullable(Inner(n)) }
        _ { true }
    }
}

Tree.AllNullable(&self, n: regexp.RegNode): bool {
    for k in 0..n.aux_b {
        if !self.Nullable(self.Child(n, k)) {
            return false
        }
    }
    return true
}

Tree.AnyNullable(&self, n: regexp.RegNode): bool {
    for k in 0..n.aux_b {
        if self.Nullable(self.Child(n, k)) {
            return true
        }
    }
    return false
}

/// The capture groups inside node `i`, as the slots `lo .. hi` (empty when `lo == hi`): parenIndex + 1 to
/// parenIndex + parenCount of 22.2.2.3.1 step 4, contiguous because groups are numbered in source order.
struct Slots {
    lo: u32
    hi: u32
}

Tree.SlotsIn(&self, i: u32): Slots {
    var s := Slots(lo: 0xFFFF_FFFF, hi: 0)
    self.WidenSlots(i, mut s)
    if s.hi == 0 {
        return Slots(lo: 0, hi: 0)
    }
    return s
}

Tree.WidenSlots(&self, i: u32, s: mut Slots) {
    n := self.nodes[Cast[int](i)]
    match n.kind {
        .Sequence | .Disjunction {
            for k in 0..n.aux_b {
                self.WidenSlots(self.Child(n, k), s)
            }
        }
        .CaptureGroup {
            if 2 * n.val < s.lo {
                s.lo = 2 * n.val
            }
            if 2 * n.val + 2 > s.hi {
                s.hi = 2 * n.val + 2
            }
            self.WidenSlots(n.aux_a, s)
        }
        .NonCaptureGroup | .Quantifier | .Lookaround {
            self.WidenSlots(n.val, s)
        }
        _ {}
    }
}
