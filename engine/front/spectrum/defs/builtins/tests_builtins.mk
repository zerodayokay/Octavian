// Why: verify Atomics specification table invariants, immediate packing/unpacking, and Sem recording.
//
// What: unit test validating AtomicsSpecs entries, width predicates, PackAtomicImm/UnpackAtomicImm
// round-trips, and RecordAtomicsSem.
//
// How: checks every AtomicsOp variant for valid lowering forms, intrinsic ID bijection, and malformed
// immediate rejection.

import oct_object.elements
import spectrum.sem

test "L6-29 spectrum/defs/builtins: Atomics specification table, widths, and Sem recording" (sys: &System) {
    a := sys.arena
    Assert(Layer() > 0)
    Assert(AtomicsSpecs.Len() == AtomicsOpCount)
    for i in 0..AtomicsOpCount {
        row := AtomicsSpecs[i]
        Assert(int(u8(row.op)) == i)
        found := LookupAtomicsSpec(row.name) else {
            Assert(false)
            row
        }
        Assert(found.op == row.op && found.x64_form == row.x64_form && found.ir_inputs == row.ir_inputs)

        var s := sem.Sem.New(a)
        RecordAtomicsSem(mut s, row.op)
        Assert(!s.Failed())
        Assert(s.Fallback() == row.fallback_name)
    }
    Assert(LookupAtomicsSpec("nonexistent").IsNone())

    // Check x86-64 lowering shapes and shared-struct overloads.
    Assert(AtomicsSpecOf(AtomicsOp.Load).x64_form == AtomicsX64Form.Mov && AtomicsSpecOf(AtomicsOp.Load).supports_shared_struct)
    Assert(AtomicsSpecOf(AtomicsOp.Store).x64_form == AtomicsX64Form.Xchg && AtomicsSpecOf(AtomicsOp.Store).supports_shared_struct)
    Assert(AtomicsSpecOf(AtomicsOp.Exchange).x64_form == AtomicsX64Form.Xchg && AtomicsSpecOf(AtomicsOp.Exchange).supports_shared_struct)
    Assert(AtomicsSpecOf(AtomicsOp.CompareExchange).x64_form == AtomicsX64Form.LockCmpxchg && AtomicsSpecOf(AtomicsOp.CompareExchange).supports_shared_struct)
    Assert(AtomicsSpecOf(AtomicsOp.Add).x64_form == AtomicsX64Form.LockXadd && !AtomicsSpecOf(AtomicsOp.Add).supports_shared_struct)
    Assert(AtomicsSpecOf(AtomicsOp.Sub).x64_form == AtomicsX64Form.LockXadd && !AtomicsSpecOf(AtomicsOp.Sub).supports_shared_struct)
    Assert(AtomicsSpecOf(AtomicsOp.And).x64_form == AtomicsX64Form.LockBitwiseOrCasLoop)
    Assert(AtomicsSpecOf(AtomicsOp.Or).x64_form == AtomicsX64Form.LockBitwiseOrCasLoop)
    Assert(AtomicsSpecOf(AtomicsOp.Xor).x64_form == AtomicsX64Form.LockBitwiseOrCasLoop)

    // Check element widths (1/2/4/8) and integer-only enforcement for Atomics vs TypedArray access.
    Assert(AtomicsTypedWidth(elements.KindTypedInt8).Must() == u8(1))
    Assert(AtomicsTypedWidth(elements.KindTypedUint8).Must() == u8(1))
    Assert(AtomicsTypedWidth(elements.KindTypedInt16).Must() == u8(2))
    Assert(AtomicsTypedWidth(elements.KindTypedUint16).Must() == u8(2))
    Assert(AtomicsTypedWidth(elements.KindTypedInt32).Must() == u8(4))
    Assert(AtomicsTypedWidth(elements.KindTypedUint32).Must() == u8(4))
    Assert(AtomicsTypedWidth(elements.KindTypedBigInt64).Must() == u8(8))
    Assert(AtomicsTypedWidth(elements.KindTypedBigUint64).Must() == u8(8))
    Assert(AtomicsTypedWidth(elements.KindTypedUint8Clamped).IsNone())
    Assert(AtomicsTypedWidth(elements.KindTypedFloat32).IsNone())
    Assert(AtomicsTypedWidth(elements.KindTypedFloat64).IsNone())
    Assert(TypedArrayAccessWidth(elements.KindTypedUint8Clamped).Must() == u8(1))
    Assert(TypedArrayAccessWidth(elements.KindTypedFloat32).Must() == u8(4))
    Assert(TypedArrayAccessWidth(elements.KindTypedFloat64).Must() == u8(8))

    // Pack / Unpack round-trip and malformed immediate rejection without panicking.
    imm := PackAtomicImm(AtomicsOp.Xor, elements.KindTypedUint16, true)
    dec := UnpackAtomicImm(imm) else {
        Assert(false)
        (op: AtomicsOp.Load, kind: 0, result_unused: false)
    }
    Assert(dec.op == AtomicsOp.Xor && dec.kind == elements.KindTypedUint16 && dec.result_unused)
    Assert(UnpackAtomicImm(u64(0xFF) << 8).IsNone())
    Assert(UnpackAtomicImm(u64(1) << 20).IsNone())

    // O12A intrinsic ID round-trip and SharedStruct/SharedArray immediate helpers.
    for i in 0..AtomicsOpCount {
        op := Cast[AtomicsOp](Trunc[u8](i))
        id := AtomicsIntrinsicId(op)
        Assert(AtomicsOpFromIntrinsic(id).Must() == op)
    }
    Assert(AtomicsOpFromIntrinsic(0).IsNone())
    Assert(AtomicsOpFromIntrinsic(AtomicsIntrinsicBase +% u32(AtomicsOpCount)).IsNone())
    ss_imm := PackAtomicImm(AtomicsOp.CompareExchange, SharedStructAtomicKind, false)
    sa_imm := PackAtomicImm(AtomicsOp.Store, SharedArrayAtomicKind, false)
    Assert(IsSharedStructAtomicImm(ss_imm) && !IsSharedArrayAtomicImm(ss_imm))
    Assert(IsSharedArrayAtomicImm(sa_imm) && !IsSharedStructAtomicImm(sa_imm))
    Assert(AtomicsOpWritesSharedStruct(AtomicsOp.Store) && AtomicsOpWritesSharedStruct(AtomicsOp.Exchange) && AtomicsOpWritesSharedStruct(AtomicsOp.CompareExchange))
    Assert(!AtomicsOpWritesSharedStruct(AtomicsOp.Load) && !AtomicsOpWritesSharedStruct(AtomicsOp.Add))
}
