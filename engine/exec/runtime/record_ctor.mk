// Record constructors often copy parameters straight into properties.
// Size the receiver for those writes. Do not infer a shape from arity:
// a function can accept many arguments without storing any of them.

import oct_base.bits
import oct_front.lumen
import oct_front.spectrum.ops
import oct_object.shape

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

// Count distinct names written through this, including its temporaries.
// The compiler captures this before evaluating a nontrivial right-hand
// side. Track those moves until their destination is overwritten. This
// linear estimate intentionally does not attempt a control-flow join.
// This affects only capacity, never which writes execute. A conditional
// write can overestimate it, and computed keys still use normal growth.
// Keep the estimate stable so one allocation site does not introduce
// multiple receiver shapes as the constructor warms up.
const ReceiverSites: int = 64
const ReceiverSlotLimit: int = Cast[int](shape.MaxInlineCap)
const MaxSizingBytes: u32 = 4096
struct ReceiverSize {
    image: uint
    width: u8
}
const NoReceiverSize: ReceiverSize = ReceiverSize(image: 0, width: DefaultReceiverSlots)

FunctionCapacity(bytes: []u8): u8 {
    len := bits.ReadU32LE(bytes, lumen.ImageDirOffset + 4) else { return DefaultReceiverSlots }
    code := CodeOf(bytes)
    if len > MaxSizingBytes || Cast[int](len) > code.Len() { return DefaultReceiverSlots }
    var names: [ReceiverSlotLimit]u32 = [0; ReceiverSlotLimit]
    var receiver: [ReceiverSlotLimit]bool = [false; ReceiverSlotLimit]
    receiver[0] = true
    var used := 0
    var pc: u32 = 0
    for pc < len && used < ReceiverSlotLimit {
        ins := lumen.DecodeInstruction(code, pc) else { break }
        if ins.len == 0 { break }
        pc = pc +% ins.len
        if ins.operand_count == 0 { continue }
        reg := Trunc[u32](ins.operands[0].val)
        if reg >= Cast[u32](ReceiverSlotLimit) { continue }
        if ops.OpHasDest(ins.op) {
            receiver[Cast[int](reg)] = ins.op == ops.Op.Mov && ins.operands[1].val == 0
            continue
        }
        if ins.op != ops.Op.SetNamed || !receiver[Cast[int](reg)] { continue }
        id := Trunc[u32](ins.operands[1].val)
        var seen := false
        for i in 0..used {
            if names[i] == id {
                seen = true
                break
            }
        }
        if !seen {
            names[used] = id
            used += 1
        }
    }
    if used <= Cast[int](DefaultReceiverSlots) { return DefaultReceiverSlots }
    return Trunc[u8](used)
}

// The verified image is immutable and is never reused for another
// function during the agent's lifetime. No object references are cached.
ReceiverCapacity(env: mut Env, fn_index: u32, arity: u16): u8 {
    img := env.code.States().Verified(fn_index) else {
        env.jobs.record_ctor = NoRecordConstructor
        return DefaultReceiverSlots
    }
    address := img.Ref().Addr()
    slot := Cast[int](fn_index & Cast[u32](ReceiverSites - 1))
    if env.jobs.receivers[slot].image == address {
        if env.jobs.record_ctor.count != 0 { env.jobs.record_ctor = NoRecordConstructor }
        return env.jobs.receivers[slot].width
    }
    if env.jobs.record_ctor.image != address {
        env.jobs.record_ctor = NoRecordConstructor
        env.jobs.record_ctor.image = address
        if info := lumen.ImageFunction(img.Bytes()) {
            if info.kind == lumen.FunctionKind.Normal {
                width := FunctionCapacity(img.Bytes())
                env.jobs.receivers[slot] = ReceiverSize(image: address, width: width)
                return width
            }
        }
        env.jobs.record_ctor.ReadBody(img.Bytes(), u32(arity))
    }
    return if env.jobs.record_ctor.count > Cast[int](DefaultReceiverSlots) { WideReceiverSlots } else { DefaultReceiverSlots }
}
