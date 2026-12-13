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

test "exit cache growth rehashes both ways without replacing split sets" (sys: &System) {
    var jobs := JobQueue.New(sys.arena)
    jobs.exits.Resize(ExitSlots, EmptyExitRecord) else {
        Assert(false)
        return
    }
    var saved: [ExitSlots]ExitRecord = [EmptyExitRecord; ExitSlots]
    var count := 0
    for i in 0..(ExitSlots * 4) {
        addr := Trunc[uint](i + 1)
        pc := Trunc[u32](i)
        old := ExitSet(addr, pc, ExitSlots)
        x := Exited(ins: ExitInstr(op: ops.Op.Call, pc: pc, operands: EmptyExitRecord.operands), next: pc +% 1, k: NoAtom, strict: true)
        RememberExit(jobs.exits.ItemsMut(), old, addr, &x)
    }
    for i in 0..ExitSlots {
        saved[i] = jobs.exits.Items()[i]
        if saved[i].address != 0 { count = count + 1 }
    }
    Assert(count > ExitSlots / 2)
    jobs.exit_evictions = ExitEvictionLimit
    GrowExitCache(mut jobs)
    Assert(jobs.exits.Len() == LargeExitSlots && jobs.exit_evictions == 0)
    for i in 0..ExitSlots {
        e := saved[i]
        if e.address == 0 { continue }
        slot := ExitSet(e.address, e.pc, LargeExitSlots)
        hit := LookupExit(jobs.exits.ItemsMut(), slot, e.address, e.pc).Must()
        Assert(hit.ins.op == ops.Op.Call && hit.next == e.next && hit.strict)
        Assert(LookupExit(jobs.exits.ItemsMut(), slot, e.address +% 1, e.pc).IsNone())
    }
}
