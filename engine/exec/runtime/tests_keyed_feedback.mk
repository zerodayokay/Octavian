// A computed write returns its right-hand value. Feedback must not
// depend on that value being the boolean true.

import ic
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.string

KeyedFeedbackBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    fp := PushTestFrame(env, 0) else {
        ck.That(false)
        return
    }
    defer { _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp) }
    key := word.EncodeStringUnchecked(Atom(env, "field") else {
        ck.That(false)
        return
    })
    values := [word.BoxInt32(13), word.False, word.Null, word.Undefined, word.EncodeObjectUnchecked(NewObj(env) else {
        ck.That(false)
        return
    })]
    for i, value in values {
        pc := Trunc[u32](i)
        first := word.EncodeObjectUnchecked(NewPlain(env, realm.ProtoNull) else {
            ck.That(false)
            return
        })
        env.vs.WriteReg(fp, 0, first)
        env.vs.WriteReg(fp, 1, key)
        env.vs.WriteReg(fp, 2, value)
        ck.That(RayEnvOps.MissSetKeyed(env, fp, 7, pc, true, 0, 1, 2) == value)
        second := word.EncodeObjectUnchecked(NewPlain(env, realm.ProtoNull) else {
            ck.That(false)
            return
        })
        ck.That(RayEnvOps.FastSetKeyedHit(env, 7, pc, second, key, value))
        ck.That(GenericGetKeyed(env, second, key) == value)
    }
}

test "computed stores cache repeated transitions for numbers, false, null, undefined and objects" (sys: &System) {
    Assert(WithEnv(sys, KeyedFeedbackBody).Must())
}

FreshCollisionBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    pc: u32 = 10
    first: u32 = 7
    other := first +% Trunc[u32](ic.PropIcCap)
    rid := env.realm.Id()
    size := cell.ObjectCellSize(0, 2)
    var arm := ic.EmptyPropIcEntry
    arm.kind = ic.PropKindDefineInline
    arm.shape_id = 1
    arm.byte_off = Trunc[u32](cell.InlineSlotOffset(0, 0))
    arm.cell_size = Trunc[u32](size)
    arm.target_shape_id = 2
    a := env.jobs.ray_ic.ReservePropSlot(first, pc, rid, 0)
    env.jobs.ray_ic.AttachPropEntry(a, first, pc, 11, rid, arm)
    b := env.jobs.ray_ic.ReservePropSlot(other, pc, rid, 0)
    ck.That(a != b)
    arm.target_shape_id = 3
    env.jobs.ray_ic.AttachPropEntry(b, other, pc, 12, rid, arm)
    ck.That((InlineTarget(&*env, first, pc, 1, size, 0) else { 0 }) == 2)
    ck.That((InlineTarget(&*env, other, pc, 1, size, 0) else { 0 }) == 3)
    ck.That(InlineTarget(&*env, other, pc, 1, size, 1).IsNone())
    ck.That(InlineTarget(&*env, other, pc, 2, size, 0).IsNone())
}

test "literal initialization can reuse either colliding definition" (sys: &System) {
    Assert(WithEnv(sys, FreshCollisionBody).Must())
}
