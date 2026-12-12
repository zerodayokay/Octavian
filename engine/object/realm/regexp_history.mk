// Why: legacy RegExp accessors expose one realm's most recent match.
// What: fixed storage for the whole match, nine groups and lastParen.
// How: keep UTF-16 boundaries and generation-tagged job root handles.
// No heap pointers escape the collector's root tables.

/// RegExp.$1 through RegExp.$9 are the only numbered static properties.
export const LegacyCaptureCount: int = 9
/// The final group can be beyond the range of the numbered properties.
export const LastCapture: int = LegacyCaptureCount + 1
const HistorySlots: int = (LastCapture + 1) * 2

/// Lazy substrings over the previous subject. An explicit input assignment
/// overrides the input accessor without changing the captured substrings.
export struct RegExpHistory {
    export subject: u64
    export input: u64
    export invalid: bool
    export groups: int
    export bounds: [HistorySlots]u32
}

const EmptyRegExpHistory: RegExpHistory = RegExpHistory(
    subject: 0, input: 0, invalid: false, groups: 0, bounds: [0; HistorySlots],
)

/// The current realm's legacy RegExp state, shared by its native accessors.
export Realm.MatchHistory(&self): &RegExpHistory from self {
    return &self.Active().regexp_history
}

/// Updates only the active realm, including inside a cross-realm call.
export Realm.MatchHistoryMut(mut self): mut RegExpHistory from self {
    return mut self.ActiveMut().regexp_history
}
