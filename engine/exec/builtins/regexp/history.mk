// Why: the RegExp constructor reflects the last successful built-in
// execution in its realm, including matches with no result array.
// What: UpdateLegacyRegExpStaticProperties and invalidation for subclasses.
// How: retain one traced subject and a bounded set of UTF-16 offsets.
// Materialize substrings only when a static accessor actually reads them.

import oct_heap.word
import oct_object.realm
import runtime

// TC39 legacy RegExp features, RegExpBuiltinExec.
// Only standard same-realm receivers can use a direct fast path.
LegacyReceiver(env: &runtime.Env, subspace: u16, flags: u64): bool {
    return subspace == env.realm.Subspace() && (flags & FlagLegacyDisabled) == 0
}

// Neither a new subject nor an explicit input assignment can displace a
// different generation's root, even when a realm is re-entered.
KeepSubject(pins: mut runtime.PinWriter, history: mut realm.RegExpHistory, subject: word.Value): bool {
    pin := pins.Hold(history.subject, subject) else { return false }
    history.subject = pin
    if history.input != 0 {
        _ = pins.DropPin(history.input)
        history.input = 0
    }
    history.invalid = false
    return true
}

InvalidateHistory(pins: mut runtime.PinWriter, history: mut realm.RegExpHistory) {
    if history.input != 0 {
        _ = pins.DropPin(history.input)
        history.input = 0
    }
    if history.subject != 0 {
        _ = pins.DropPin(history.subject)
        history.subject = 0
    }
    history.invalid = true
}

// The Unicode matcher can start at the second unit of a surrogate pair.
// Save the same adjusted start as the one exposed in the match result.
SaveHistory(pins: mut runtime.PinWriter, history: mut realm.RegExpHistory, subject: word.Value, caps: []u32, start: u64): bool {
    if !KeepSubject(pins, history, subject) {
        return false
    }
    history.groups = caps.Len() / 2 - 1
    history.bounds[0] = Trunc[u32](start)
    history.bounds[1] = caps[1]
    if history.groups == 0 {
        return true
    }
    keep := if history.groups > realm.LegacyCaptureCount { realm.LegacyCaptureCount } else { history.groups }
    for i in 2..2 * (keep + 1) {
        history.bounds[i] = caps[i]
    }
    history.bounds[realm.LastCapture * 2] = caps[caps.Len() - 2]
    history.bounds[realm.LastCapture * 2 + 1] = caps[caps.Len() - 1]
    return true
}

SaveBuiltinMatch(env: mut runtime.Env, t: &runtime.Temps, caps: []u32, start: u64): bool {
    re := ThisRegExpConst(&*env, t.Load(&*env.vs, ExecR)) else { return false }
    if re.rec.realm_subspace != env.realm.Subspace() {
        return true
    }
    var pins := runtime.PinWriter(jobs: mut *env.jobs, bt: &*env.s.bt, rem: mut *env.trusted_rem)
    if (env.s.bt.CellLoadValue(env.s.c, re.idx, re.size, OffFlags) & FlagLegacyDisabled) != 0 {
        InvalidateHistory(mut pins, env.realm.MatchHistoryMut())
        return true
    }
    return SaveHistory(mut pins, env.realm.MatchHistoryMut(), t.Load(&*env.vs, ExecS), caps, start)
}

/// Records the successful same-realm ASCII match from the in-module JIT
/// entry. Positions there are packed byte offsets with one low cursor bit.
export SaveDirectMatch(pins: mut runtime.PinWriter, history: mut realm.RegExpHistory, subject: word.Value, vals: []u64): bool {
    if !KeepSubject(pins, history, subject) {
        return false
    }
    history.groups = vals.Len() / 2 - 1
    for i in 0..vals.Len() {
        if i >= realm.LastCapture * 2 {
            break
        }
        history.bounds[i] = Trunc[u32](vals[i] >> 1)
    }
    if history.groups != 0 {
        history.bounds[realm.LastCapture * 2] = Trunc[u32](vals[vals.Len() - 2] >> 1)
        history.bounds[realm.LastCapture * 2 + 1] = Trunc[u32](vals[vals.Len() - 1] >> 1)
    }
    return true
}
