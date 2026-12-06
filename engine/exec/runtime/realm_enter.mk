// Why: generated interpreter and JIT code reads the current realm record pointer from
// cx.realm and must stay synchronized with Env.realm.
// What: EnterRealm and RealmMatches.
// How: writes Realm.RecordAddr into cx.realm on agent initialization and checks whether
// cx.realm still matches a given Realm.

import oct_heap.cx
import oct_object.realm

/// Makes `r` the current realm of `c` for generated code: `cx.realm` names its record. `octavian` calls it once per agent,
/// right after the agent's realm is made and before the Cx is lent on.
export EnterRealm(c: mut cx.Cx, r: &realm.Realm) {
    c.realm = Trunc[uint](r.RecordAddr())
}

/// True iff `cx.realm` names `r`'s record: the check that Mk code's realm (`env.realm`) is generated code's.
export RealmMatches(c: &cx.Cx, r: &realm.Realm): bool {
    return u64(c.realm) == r.RecordAddr()
}
