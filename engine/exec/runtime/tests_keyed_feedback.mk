// A computed write returns its right-hand value. Feedback must not
// depend on that value being the boolean true.

import oct_heap.word
import oct_object.realm
import oct_object.string

KeyedFeedbackBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    fp := PushTestFrame(env, 0).Must()
    defer { _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp) }
    key := word.EncodeStringUnchecked(Atom(env, "field").Must())
    values := [word.BoxInt32(13), word.False, word.Null, word.Undefined, word.EncodeObjectUnchecked(NewObj(env).Must())]
    for i, value in values {
        pc := Trunc[u32](i)
        first := word.EncodeObjectUnchecked(NewPlain(env, realm.ProtoNull).Must())
        env.vs.WriteReg(fp, 0, first)
        env.vs.WriteReg(fp, 1, key)
        env.vs.WriteReg(fp, 2, value)
        ck.That(RayEnvOps.MissSetKeyed(env, fp, 7, pc, true, 0, 1, 2) == value)
        second := word.EncodeObjectUnchecked(NewPlain(env, realm.ProtoNull).Must())
        ck.That(RayEnvOps.FastSetKeyedHit(env, 7, pc, second, key, value))
        ck.That(GenericGetKeyed(env, second, key) == value)
    }
}

test "computed stores cache repeated transitions for numbers, false, null, undefined and objects" (sys: &System) {
    Assert(WithEnv(sys, KeyedFeedbackBody).Must())
}
