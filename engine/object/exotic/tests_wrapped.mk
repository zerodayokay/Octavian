// Why: ShadowRealm WrappedFunction exotic cells must store their target function and realms while remaining callable and non-constructible.
// What: test verifying WrappedFunctionCreateCell, IsWrappedFunction, WrappedTargetFunction, WrappedCallerRealmId, and WrappedTargetRealmId.
// How: constructs a target closure and wrapped cell in a test environment and checks capture slots and constructor flags.

import cell
import closure
import oct_heap.word
import shape

const WrappedTestAttrs: [0]u8 = []
const WrappedNativeIdx: u32 = 999

WrappedBody(env: mut Env, ck: mut Checks) {
    // Target closure object to wrap.
    fn_k := closure.FunctionInternalWords(0)
    fn_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceFunction, 0xFFFF_0000_0000_0001, 0, Trunc[u8](fn_k), 1, 0)) else {
        ck.That(false)
        return
    }
    fn_rec := env.ss.GetShape(fn_sid)
    target_idx := closure.NewFunction(mut *env.h, fn_sid, &fn_rec, 77, word.Undefined, closure.NoSlots[..]) else {
        ck.That(false)
        return
    }
    target_val := word.EncodeObjectUnchecked(target_idx)

    // Wrapped function shape in caller subspace 0 with 4 captures and 0 inline slots.
    wf_k := closure.FunctionInternalWords(WrappedCaptureCount)
    wf_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceMethodFunction, 0xFFFF_0000_0000_0001, 0, Trunc[u8](wf_k), 0, 0)) else {
        ck.That(false)
        return
    }
    wf_rec := env.ss.GetShape(wf_sid)

    wf_idx := WrappedFunctionCreateCell(mut *env.h, wf_sid, &wf_rec, WrappedNativeIdx, target_val, 0x8000_0001, 0x8000_0002) else {
        ck.That(false)
        return
    }
    wf_val := word.EncodeObjectUnchecked(wf_idx)

    ck.That(IsWrappedFunction(&*env.h, env.ss, wf_val, WrappedNativeIdx))
    ck.That(!IsWrappedFunction(&*env.h, env.ss, wf_val, 77))
    ck.That(!IsWrappedFunction(&*env.h, env.ss, target_val, WrappedNativeIdx))
    ck.That(!IsWrappedFunction(&*env.h, env.ss, word.Undefined, WrappedNativeIdx))
    ck.That(WrappedTargetFunction(&*env.h, wf_idx) == target_val)
    ck.That(WrappedCallerRealmId(&*env.h, wf_idx) == 0x8000_0001)
    ck.That(WrappedTargetRealmId(&*env.h, wf_idx) == 0x8000_0002)

    // Flags: callable + extensible, NOT a constructor.
    ck.That((wf_rec.flags & shape.ShapeFlagCallable) != 0)
    ck.That((wf_rec.flags & shape.ShapeFlagExtensible) != 0)
    ck.That((wf_rec.flags & shape.ShapeFlagConstructor) == 0)

    // Rejects invalid instance type or non-object target.
    ord_sid := Shape(&*env, cell.InstanceOrdinary, 0, 0, WrappedTestAttrs[..]) else {
        ck.That(false)
        return
    }
    ord_rec := env.ss.GetShape(ord_sid)
    _ = WrappedFunctionCreateCell(mut *env.h, ord_sid, &ord_rec, WrappedNativeIdx, target_val, 1, 2) else err {
        _ = err
        _ = WrappedFunctionCreateCell(mut *env.h, wf_sid, &wf_rec, WrappedNativeIdx, word.Undefined, 1, 2) else err2 {
            _ = err2
            return
        }
        ck.That(false)
        return
    }
    ck.That(false)
}

test "L8-26: WrappedFunction exotic cell stores [[WrappedTargetFunction]], [[Realm]], and non-constructor callable shape" (sys: &System) {
    ck := WithEnv(sys, WrappedBody)
    Assert(ck.failed == 0 && ck.seen >= 10)
}
