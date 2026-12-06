import oct_heap.word
import oct_object.realm

/// RR1 (L-410 Q2): a released Realm's record is read through no accessor, since `Release` consumes the Realm and every
/// accessor takes it. Only the raw word `RecordAddr` gave survives the release, which is why RR1 binds the holders of
/// that word (`cx.realm`, frame cell 4, an entry record's `caller_realm`) and not the type system.
export ReadAfterRelease(r: realm.Realm): word.Value {
    r.Release()
    return r.GetIntrinsic(realm.IntrinsicId.ObjectProto)
}
