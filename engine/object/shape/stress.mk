// Why: stress-testing shape transitions and dictionary fallbacks requires deterministic divergence without global mutable state.
// What: StressShapes, ShapeStress, StressDictionaryNow, and ShapeSpace.FreshTransition.
// How: reads the stress bit from cx.stress and creates uninterned fresh shapes or periodic dictionary triggers on slow paths only.

import oct_heap.trusted
import oct_platform.vm
import tuning

/// The shape stress mode's bit of `cx.stress`, read on the
/// runtime's slow paths only; `oct_checking.stress`'s table assigns every bit uniquely and
/// this layer keeps the bit constant it reads.
export const StressShapes: u32 = 1 << 8

/// Returns true when the stress word `stress` has the shape stress mode on (S16).
export ShapeStress(stress: u32): bool {
    return (stress & StressShapes) != 0
}

/// Counts an object made under the shape stress mode in `counter` (the caller's, per allocation site or agent: no
/// global state) and returns true for every `tuning.StressDictionaryEvery`-th, which goes to dictionary mode
/// at once (S16).
export StressDictionaryNow(counter: mut u32): bool {
    *counter = *counter +% 1
    return *counter % tuning.StressDictionaryEvery == 0
}

/// S16's slow-path branch of a transition: the child of `parent_id` along `e`, always a fresh shape (no interning:
/// never looked up in, nor entered into, any transition table), flagged unstable, with its own copy of the parent's
/// descriptors. Published as any shape is (S1). `private_cell` says the edge names a private cell (S12).
export ShapeSpace.FreshTransition(
    &self,
    agent: ?&AgentShapes,
    parent_id: u32,
    e: trusted.ShapeEdge,
    private_cell: bool,
): vm.Error!u32 {
    parent := self.shapes.RefExact(parent_id) else {
        fail vm.RangeError
    }
    prec := parent.Record()
    if (prec.flags & ShapeFlagNoTransitions) != 0 {
        fail vm.RangeError
    }
    var child := try DeriveChild(&prec, parent_id, e)
    child.owner = try ChildOwner(&prec, agent, private_cell || e.kind == EdgeAddPrivate)
    child.flags = child.flags | ShapeFlagUnstable
    child.descriptors = try self.ChildDescriptors(&prec, e, false)
    child.field_feedback = try self.FeedbackRunFor(&prec, child.descriptors)
    try ReserveObjectProto(agent, &child)
    id := try self.shapes.AllocShape(child)
    self.shapes.NoteFreshChild(parent_id)
    self.Published(agent, id, &child)
    return id
}
