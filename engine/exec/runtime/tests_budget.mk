// Why: tier budget counters must transition functions through table/quickening requests
// once per threshold, ignore debugged functions, and resume loops cleanly after polls.
// What: unit tests for OnBudgetInterim, RayRt.BudgetOut, and RayRt.BudgetOutIn.
// How: uses a Recorder implementation of TierRequests and a loop fixture with an armed
// interrupt poll to verify budget refills and header resumption.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.trusted
import oct_heap.word
import tuning

// Recording TierRequests implementation for four functions, including one with a debug copy.
struct Recorder {
    steps: [4]TierStep
    tables: [4]int
    quickens: [4]int
    debug_fn: u32
}

impl TierRequests for Recorder {
    StepOf(&self, fn_index: u32): TierStep {
        if fn_index == self.debug_fn {
            return TierStep.Debug
        }
        return self.steps[Cast[int](fn_index)]
    }

    Advance(mut self, fn_index: u32, next: TierStep) {
        i := Cast[int](fn_index)
        self.steps[i] = next
        if next == TierStep.Table {
            self.tables[i] += 1
        }
        if next == TierStep.Quickened {
            self.quickens[i] += 1
        }
    }
}

// Spends one unit at a time from `fn_index`'s entry, as Ray's calls do, until it goes negative, then runs the interim
// body: the units it took.
SpendOut(slot: trusted.BudgetSlot, fn_index: u32, rec: mut Recorder): i32 {
    var spent: i32 = 0
    for {
        spent += 1
        if slot.Spend(1) {
            OnBudgetInterim(slot, fn_index, mut *rec)
            return spent
        }
    }
}

test "L3-68: past the first threshold the table is asked for, past the next the quickener, each once, with the counts reset" {
    var block := trusted.AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    {
        t := trusted.TierBudgetTable.New(agent.AgentPoke(), 16, 16).Must()
        defer t.Release()
        Assert(t.Install(agent.CxMut()))
        slot := t.SlotOf(agent.Cx(), 1)
        var rec := Recorder(steps: [TierStep.Cold; 4], tables: [0; 4], quickens: [0; 4], debug_fn: 3)

        // The first call takes the fresh entry (0) negative: it arms the first threshold and asks for nothing (8.1).
        OnBudgetInterim(trusted.NoBudgetSlot, 1, mut rec)
        Assert(rec.steps[1] == TierStep.Cold)
        Assert(SpendOut(slot, 1, mut rec) == 1)
        Assert(rec.steps[1] == TierStep.Counting && rec.tables[1] == 0 && rec.quickens[1] == 0)
        Assert(slot.Load().budget == tuning.FeedbackThreshold)

        // About 1 KiB of bytecode later (FeedbackThreshold units, 03 2.7): the feedback table, once; quick_fails reset.
        Assert(SpendOut(slot, 1, mut rec) == tuning.FeedbackThreshold + 1)
        Assert(rec.tables[1] == 1 && rec.quickens[1] == 0 && rec.steps[1] == TierStep.Table)
        e1 := slot.Load()
        Assert(e1.budget == tuning.QuickenThreshold && e1.quick_fails == 0)

        // The next threshold: the quickener, once; the counts reset (a planted quick_fails is cleared with the copy).
        slot.Reset(tuning.QuickenThreshold, 5)
        Assert(SpendOut(slot, 1, mut rec) == tuning.QuickenThreshold + 1)
        Assert(rec.tables[1] == 1 && rec.quickens[1] == 1 && rec.steps[1] == TierStep.Quickened)
        e2 := slot.Load()
        Assert(e2.budget == tuning.BudgetRefill && e2.quick_fails == 0)

        // Past that, nothing more at this tier: the budget is refilled and quick_fails keeps counting.
        slot.Reset(0, 3)
        _ = SpendOut(slot, 1, mut rec)
        Assert(rec.tables[1] == 1 && rec.quickens[1] == 1)
        e3 := slot.Load()
        Assert(e3.budget == tuning.BudgetRefill && e3.quick_fails == 3)

        // A function with a debug copy is left alone: neither request, however often it runs out.
        debug := t.SlotOf(agent.Cx(), 3)
        for _ in 0..3 {
            _ = SpendOut(debug, 3, mut rec)
        }
        Assert(rec.tables[3] == 0 && rec.quickens[3] == 0 && debug.Load().budget == tuning.BudgetRefill)
        // Another function's entry and tier state were never touched.
        Assert(rec.steps[2] == TierStep.Cold && t.SlotOf(agent.Cx(), 2).Load().budget == 0)

        Assert(t.Uninstall(agent.CxMut()))
    }
    _ = block.Free()
}

test "Ray's interim budget refill works on the checked slot" {
    var block := trusted.AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    {
        var t := trusted.TierBudgetTable.New(agent.AgentPoke(), 16, 16).Must()
        defer t.Release()
        Assert(t.Install(agent.CxMut()))
        slot := t.SlotOf(agent.Cx(), 2)
        Assert(slot.Spend(1))
        RayRt.BudgetOut(slot)
        Assert(slot.Load().budget == tuning.BudgetRefill)
        // Without a table the hook does nothing and nothing faults.
        Assert(t.Uninstall(agent.CxMut()))
        RayRt.BudgetOut(trusted.NoBudgetSlot)
    }
    _ = block.Free()
}

test "a Loop's poll exit resumes at the loop's header (drive.mk's arm, L-394 (2))" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var cb := lumen.CodeBuilder.New(&a, lumen.FunctionKind.Normal, 0)
    cb.SetFlags(lumen.FlagStrict)
    cb.SetRegisters(1, 1)
    head := cb.NewLabel().Must()
    slot := cb.AllocSlot(sem.SlotKind.Loop).Must()
    var no_ops: [0]lumen.Operand = []
    cb.BindLabel(head).Must()
    _ = cb.Emit(ops.Op.Nop, &no_ops).Must()
    _ = cb.Emit(ops.Op.Nop, &no_ops).Must()
    at := cb.EmitLoop(head, slot).Must()
    _ = cb.Emit(ops.Op.Return, &[lumen.OpReg(1)]).Must()
    rec := cb.Build().Must()
    code := rec.code.Items()
    ins := lumen.DecodeInstruction(code, at).Must()
    Assert(at == 2 && ins.op == ops.Op.Loop)
    x := Exited(ins: PackExit(&ins), next: at +% ins.len, k: NoAtom, strict: true)
    r := LoopPollAt(48, &x)
    Assert(r.fp == 48 && r.pc == 0 && r.raise == word.Undefined)
}
