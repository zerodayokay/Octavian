// Why: prototype-chain IC stubs, optional property lookup stubs, and absent-keyed stubs must attach, pass wire verification, and miss immediately on prototype mutation.
// What: unit test exercising AttachGetNamedProto, AttachGetNamedOpt, and AttachHasKeyed (absent-has-keyed) across a 2-hop prototype chain.
// How: builds a 2-hop prototype chain, attaches and verifies each stub via VerifyIcStubInTableX7 and RunIcChain, then mutates the middle prototype and confirms invalidation.

import ic
import oct_front.spectrum.ops
import oct_heap.word
import oct_object.prop
import oct_object.shape
import oct_object.string
import runtime
import std.atomic

test "O09 ic/attach: AttachGetNamedProto, AttachGetNamedOpt, and absent-has-keyed with prototype invalidation" (sys: &System) {
    ok := WithAttachEnv(sys, fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
        am := env.s.InternBytes(env.atoms, "m".AsBytes()) else {
            FailCk(ck)
            return
        }
        az := env.s.InternBytes(env.atoms, "z".AsBytes()) else {
            FailCk(ck)
            return
        }
        sm := word.EncodeStringUnchecked(am)
        sz := word.EncodeStringUnchecked(az)

        // Build 2-hop prototype chain: child -> mid -> root ({ m: 42 }).
        root_idx := NewPlainObj(env, word.Null) else {
            FailCk(ck)
            return
        }
        root_val := word.EncodeObjectUnchecked(root_idx)
        _ = runtime.GenericSetNamed(env, root_val, am, word.BoxInt32(42), true)

        mid_idx := NewPlainObj(env, root_val) else {
            FailCk(ck)
            return
        }
        mid_val := word.EncodeObjectUnchecked(mid_idx)

        child_idx := NewPlainObj(env, mid_val) else {
            FailCk(ck)
            return
        }
        child_val := word.EncodeObjectUnchecked(child_idx)

        // 1. AttachGetNamedProto (case 1: proto-inline-slot) + X7 verify + RunIcChain hit.
        var tbl_get := ic.StubTable.New(ic.StubKindGet, 16, 256) else {
            FailCk(ck)
            return
        }
        defer {
            _ = tbl_get.Release()
        }
        head_get := atomic.Atomic[u32].New(ic.GenericStub)
        ap := AttachGetNamedProto(a, env, &tbl_get, &head_get, child_val, am)
        ck.That(ap.kind == AttachOutcomeKind.Attached && ap.case_id == 1)
        rec_p := tbl_get.Record(ap.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.GetNamed, &tbl_get, &rec_p))
        g_ops: [2]word.Value = [child_val, sm]
        ck.That((RunIcChain(env, &tbl_get, &head_get, g_ops[..]) else { word.Undefined }) == word.BoxInt32(42))

        // 2. AttachGetNamedOpt: nullish (case 0) is inline (refused for IC), case 1 (own), case 2 (proto).
        var tbl_opt := ic.StubTable.New(ic.StubKindGet, 16, 256) else {
            FailCk(ck)
            return
        }
        defer {
            _ = tbl_opt.Release()
        }
        head_opt := atomic.Atomic[u32].New(ic.GenericStub)
        ao0 := AttachGetNamedOpt(a, env, &tbl_opt, &head_opt, word.Null, am)
        ck.That(ao0.kind == AttachOutcomeKind.Refused)

        ao1 := AttachGetNamedOpt(a, env, &tbl_opt, &head_opt, root_val, am)
        ck.That(ao1.kind == AttachOutcomeKind.Attached && ao1.case_id == 1)
        rec_o1 := tbl_opt.Record(ao1.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.GetNamedOpt, &tbl_opt, &rec_o1))

        ao2 := AttachGetNamedOpt(a, env, &tbl_opt, &head_opt, child_val, am)
        ck.That(ao2.kind == AttachOutcomeKind.Attached && ao2.case_id == 2)
        rec_o2 := tbl_opt.Record(ao2.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.GetNamedOpt, &tbl_opt, &rec_o2))

        opt_own: [2]word.Value = [root_val, sm]
        opt_proto: [2]word.Value = [child_val, sm]
        ck.That((RunIcChain(env, &tbl_opt, &head_opt, opt_own[..]) else { word.Undefined }) == word.BoxInt32(42))
        ck.That((RunIcChain(env, &tbl_opt, &head_opt, opt_proto[..]) else { word.Undefined }) == word.BoxInt32(42))

        // 3. AttachHasKeyed absent-has-keyed (case 1) for missing property `z`.
        var tbl_has := ic.StubTable.New(ic.StubKindGet, 16, 256) else {
            FailCk(ck)
            return
        }
        defer {
            _ = tbl_has.Release()
        }
        head_has := atomic.Atomic[u32].New(ic.GenericStub)
        ah := AttachHasKeyed(a, env, &tbl_has, &head_has, child_val, sz)
        ck.That(ah.kind == AttachOutcomeKind.Attached && ah.case_id == 1)
        rec_h := tbl_has.Record(ah.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.HasKeyed, &tbl_has, &rec_h))
        h_ops: [2]word.Value = [child_val, sz]
        ck.That((RunIcChain(env, &tbl_has, &head_has, h_ops[..]) else { word.Undefined }) == word.False)

        // 4. Prototype mutation invalidates the shared prototype-chain validity cell -> proto & absent stubs miss!
        _ = runtime.DefineOwnProperty(env, mid_idx, prop.AtomPropertyKey(env.s.Cells(), az), &runtime.DataDescriptor(word.BoxInt32(7), shape.AttrWritable | shape.AttrEnumerable | shape.AttrConfigurable))
        ck.That(RunIcChain(env, &tbl_get, &head_get, g_ops[..]).IsNone())
        ck.That(RunIcChain(env, &tbl_opt, &head_opt, opt_proto[..]).IsNone())
        ck.That(RunIcChain(env, &tbl_has, &head_has, h_ops[..]).IsNone())
        // Own-slot stub remains unaffected!
        ck.That((RunIcChain(env, &tbl_opt, &head_opt, opt_own[..]) else { word.Undefined }) == word.BoxInt32(42))
    }).Must()
    Assert(ok)
}
