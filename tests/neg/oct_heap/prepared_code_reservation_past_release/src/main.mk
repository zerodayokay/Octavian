import oct_heap.trusted

/// A prepared reservation cannot outlive the table that issued it (CT8.8).
export Outlive(ct: trusted.CodeTable, later: &trusted.CodeTable): bool {
    reservation := ct.ReservePreparedCodeObject(trusted.CodeKindGlintFn) else {
        ct.Release()
        return false
    }
    ct.Release()
    return later.CancelPreparedCodeObjectReservation(&reservation)
}
