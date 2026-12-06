import oct_heap.cx
import oct_heap.trusted

export BudgetLoan(table: trusted.TierBudgetTable, c: &cx.Cx): bool {
    slot := table.SlotOf(c, 0)
    table.Release()
    return slot.IsSome()
}
