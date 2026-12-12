// Record constructors often copy parameters straight into properties.
// Size the receiver for those writes. Do not infer a shape from arity:
// a function can accept many arguments without storing any of them.

import oct_base.bits
import oct_front.lumen
import oct_front.spectrum.ops

const DefaultReceiverSlots: u8 = 4
const WideReceiverSlots: u8 = 8
const RecordFieldLimit: int = 8

struct FieldCopy {
    atom: u32
    param: u32
}

const EmptyFieldCopy: FieldCopy = FieldCopy(atom: 0, param: 0)

struct RecordConstructor {
    image: uint
    stores: [RecordFieldLimit]FieldCopy
    count: int
    guard: RecordShape
}

const NoRecordConstructor: RecordConstructor = RecordConstructor(
    image: 0, stores: [EmptyFieldCopy; RecordFieldLimit], count: 0, guard: NoRecordShape,
)

// Only admit exact parameter copies followed by a return of undefined.
// The scratch register must be a local. Overwriting an argument can
// change the source of a subsequent store.
RecordConstructor.ReadBody(mut self, bytes: []u8, arity: u32) {
    info := lumen.ImageFunction(bytes) else { return }
    if info.kind != lumen.FunctionKind.BaseCtor || !info.strict { return }
    // CodeOf extends through the sections after the bytecode. Bound the
    // recognizer by the code length in the first directory entry.
    code_len := bits.ReadU32LE(bytes, lumen.ImageDirOffset + 4) else { return }
    var pc: u32 = 0
    var count := 0
    for {
        x := DecodeExited(bytes, pc) else { return }
        dst := Reg(&x, 0)
        if x.ins.op == ops.Op.LdUndef {
            ret := DecodeExited(bytes, x.next) else { return }
            if ret.ins.op == ops.Op.Return && Reg(&ret, 0) == dst && dst > arity &&
                ret.next == code_len {
                self.count = count
            }
            return
        }
        if count == RecordFieldLimit || x.ins.op != ops.Op.Mov || dst <= arity { return }
        src := Reg(&x, 1)
        if src == 0 || src > arity { return }
        set := DecodeExited(bytes, x.next) else { return }
        if set.ins.op != ops.Op.SetNamed || Reg(&set, 0) != 0 || Reg(&set, 2) != dst || set.k == NoAtom { return }
        for i in 0..count {
            if self.stores[i].atom == set.k { return }
        }
        self.stores[count] = FieldCopy(atom: set.k, param: src -% 1)
        count += 1
        pc = set.next
    }
}

// The verified image is immutable and is never reused for another
// function during the agent's lifetime. No object references are cached.
ReceiverCapacity(env: mut Env, fn_index: u32, arity: u16): u8 {
    img := env.code.States().Verified(fn_index) else { return DefaultReceiverSlots }
    address := img.Ref().Addr()
    if env.jobs.record_ctor.image != address {
        env.jobs.record_ctor = NoRecordConstructor
        env.jobs.record_ctor.image = address
        env.jobs.record_ctor.ReadBody(img.Bytes(), u32(arity))
    }
    return if env.jobs.record_ctor.count > Cast[int](DefaultReceiverSlots) { WideReceiverSlots } else { DefaultReceiverSlots }
}
