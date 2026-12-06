import oct_heap.trusted
import oct_object.realm

/// The original table stays exclusively borrowed while the Realm owns the dependency and reservation.
export CancelOwnedReservation(a: &Arena, code: mut trusted.CodeTable, target: mut realm.Realm,
    index: u32, image: trusted.ImageRef) {
    owner := target.BindPendingNoDebug(a, mut *code, index, image) else { return }
    _ = code.CancelPreparedCodeObjectReservation(owner.Input().Reservation())
    _ = owner.Close(0)
}
