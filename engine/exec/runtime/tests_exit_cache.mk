// The exit record must outlive a recursive operation that replaces its set.

import oct_front.spectrum.ops

test "exit cache keeps both ways and evicts only the least recently used" {
    Assert(SizeOf[ExitRecord]() == 64)
    var cache: [2]ExitRecord = [EmptyExitRecord; 2]
    var args: [5]ExitOperand = [ExitOperand(val: 0, count: 0); 5]
    args[4] = ExitOperand(val: 255, count: 901)
    x := Exited(ins: ExitInstr(op: ops.Op.Call, pc: 8, operands: args), next: 23, k: NoAtom, strict: true)
    RememberExit(mut cache[..], 0, 16, &x)
    RememberExit(mut cache[..], 0, 32, &x)
    Assert(LookupExit(mut cache[..], 0, 16, 9).IsNone())
    saved := LookupExit(mut cache[..], 0, 16, 8).Must()
    RememberExit(mut cache[..], 0, 48, &x)
    Assert(LookupExit(mut cache[..], 0, 32, 8).IsNone())
    Assert(LookupExit(mut cache[..], 0, 16, 8).IsSome())
    Assert(LookupExit(mut cache[..], 0, 48, 8).IsSome())
    RememberExit(mut cache[..], 0, 64, &x)
    Assert(LookupExit(mut cache[..], 0, 16, 8).IsNone())
    Assert(saved.ins.op == ops.Op.Call && saved.next == 23 && saved.k == NoAtom && saved.strict)
    Assert(saved.ins.operands[4].val == 255 && saved.ins.operands[4].count == 901)
}
