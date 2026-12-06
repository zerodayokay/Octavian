// Why: the heap verifier needs an inductive check confirming every published shape's descriptor prefix matches its parent and transition edge.
// What: S13Failed and VerifyShapeS13Hook.
// How: checks each shape against its immediate parent in O(1) when descriptor arrays are shared and falls back to prefix comparison on copied arrays.

import oct_heap.cx
import oct_heap.trusted

/// The code `VerifyShapeS13Hook` returns for a shape that breaks S13.
export const S13Failed: u32 = cx.InvariantCode(0x53, 13)

/// `VerifyHooks.check_shape` entry: `cx.CheckPassed` when shape `shape_id`'s first n descriptors are its parent's
/// and its own edge's, else `S13Failed`. `ctx` is `ShapeSpace.VerifyCtx()`.
export VerifyShapeS13Hook(ctx: uint, shape_id: u32): u32 {
    if S13Holds(ctx, shape_id) {
        return cx.CheckPassed
    }
    return S13Failed
}

/// S13 checked inductively against the parent alone: a root has no descriptor; an add appends its own
/// descriptor (key, attributes, slot n) to the parent's n; a change of attributes rewrites the last descriptor's
/// attributes and keeps its key and slot; every other edge keeps the parent's n descriptors. Checked over every live
/// shape this is S13 over every chain whose parents end at a root, at O(1) per shape whose array the parent shares
/// and O(n) per shape holding a copy: linear in the shapes plus the copied descriptors, where the chain walk was
/// O(shapes x depth). A parent cycle of edges that keep n, which the bounded chain walk failed, passes here; `parent`
/// is an immutable field, so S1's publication checksum catches its corruption.
S13Holds(ctx: uint, shape_id: u32): bool {
    s := trusted.VerifyReadShape(ctx, shape_id)
    if !s.IsValid() {
        return false
    }
    n := u32(s.prop_count)
    descs := s.descriptors
    if n > descs.Len() {
        return false
    }
    if s.parent == trusted.InvalidShapeId {
        if (s.flags & ShapeFlagNoTransitions) != 0 {
            if s.owner != 0 || s.transition_kind != EdgeNone || (s.flags & ShapeFlagExtensible) != 0 {
                return false
            }
            if (s.instance_type == InstanceMutex || s.instance_type == InstanceCondition) && (n != 0 || s.inline_cap != 0) {
                return false
            }
            var i: u32 = 0
            for i < n {
                d := descs.At(i)
                if DescriptorSlot(d) != i || (DescriptorAttrs(d) & (AttrPrivate | AttrAccessor | AttrConfigurable)) != 0 {
                    return false
                }
                i = i +% 1
            }
            return true
        }
        return n == 0
    }
    if (s.flags & ShapeFlagNoTransitions) != 0 {
        return false
    }
    p := trusted.VerifyReadShape(ctx, s.parent)
    if !p.IsValid() {
        return false
    }
    pn := u32(p.prop_count)
    e := s.Edge()
    if IsAddEdge(e.kind) {
        return n == pn +% 1 && descs.At(pn) == PackDescriptor(Trunc[u32](e.key), e.attrs, pn) && SamePrefix(&s, &p, pn)
    }
    if e.kind == EdgeChangeAttrs {
        if n != pn || n == 0 {
            return false
        }
        last := p.descriptors.At(n -% 1)
        return descs.At(n -% 1) == PackDescriptor(DescriptorKey(last), e.attrs, n -% 1) && SamePrefix(&s, &p, n -% 1)
    }
    return n == pn && SamePrefix(&s, &p, n)
}

/// True when shape `s`'s first `k` descriptors are parent `p`'s: at once when they share one array (append-only, a
/// shape reads only its first n), else entry by entry.
SamePrefix(s: &trusted.ShapeRecord, p: &trusted.ShapeRecord, k: u32): bool {
    if s.descriptors.Token() == p.descriptors.Token() {
        return true
    }
    if k > p.descriptors.Len() {
        return false
    }
    var i: u32 = 0
    for i < k {
        if s.descriptors.At(i) != p.descriptors.At(i) {
            return false
        }
        i = i +% 1
    }
    return true
}
