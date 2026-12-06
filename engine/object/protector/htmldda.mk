// Why: optimizing compilers can fold ToBoolean, typeof, and loose equality on objects as long as no [[IsHTMLDDA]] object exists in the agent.
// What: NoHtmlDdaCell, AgentRealms, HtmlDdaWatch, and NoHtmlDdaYet.
// How: reserves fixed realm validity cell 15 and latches a per-agent flag that invalidates NoHtmlDdaCell across every existing and newly created realm once an [[IsHTMLDDA]] object is instantiated.

/// Fixed realm cell "no `[[IsHTMLDDA]]` object exists in this agent": optimized code folds
/// an object's `ToBoolean`, `typeof` and loose equality on it, and the agent's first such object breaks it in every
/// realm of the agent. It is the last fixed number below the chain cells, the same in every realm (VC2), leaving the
/// numbers after the built-in protectors to additional protectors.
export const NoHtmlDdaCell: u32 = 15

/// The realms of one agent, as an `[[IsHTMLDDA]]` break reaches them; implemented by the runtime.
export interface AgentRealms {
    /// How many realms the agent has.
    RealmCount(&self): u32
    /// Breaks realm cell `cell_id` in the agent's realm `i` (`i < RealmCount()`), setting its dependents' bytes in that
    /// realm (CT12.2); true iff this call broke it.
    BreakRealmCell(mut self, i: u32, cell_id: u32, current_epoch: u64): bool
}

/// Per-agent `[[IsHTMLDDA]]` state: whether an `[[IsHTMLDDA]]` object has been made in it. Monotonic, as the cells it
/// breaks are (VC1).
export struct HtmlDdaWatch {
    made_one: bool
}

/// No `[[IsHTMLDDA]]` object yet: every realm's `NoHtmlDdaCell` holds.
export const NoHtmlDdaYet: HtmlDdaWatch = HtmlDdaWatch(made_one: false)

/// True once the agent has made an `[[IsHTMLDDA]]` object, so every tier tests the shape flag (BW7).
export HtmlDdaWatch.Seen(&self): bool {
    return self.made_one
}

/// Called when the agent makes an object whose shape has the is-htmldda flag (S10): the first one breaks
/// `NoHtmlDdaCell` in each of the agent's realms; later ones find nothing left to break. Returns how many realms
/// this call broke the cell in.
export HtmlDdaWatch.OnHtmlDdaObject[A: AgentRealms](mut self, realms: mut A, current_epoch: u64): u32 {
    if self.made_one {
        return 0
    }
    self.made_one = true
    var broken: u32 = 0
    n := realms.RealmCount()
    for i in 0..n {
        if realms.BreakRealmCell(i, NoHtmlDdaCell, current_epoch) {
            broken = broken +% 1
        }
    }
    return broken
}

/// A realm made after the agent's first `[[IsHTMLDDA]]` object starts with its cell broken (the fact is the
/// agent's). True iff this call broke it.
export HtmlDdaWatch.OnNewRealm[A: AgentRealms](&self, realms: mut A, i: u32, current_epoch: u64): bool {
    return self.made_one && realms.BreakRealmCell(i, NoHtmlDdaCell, current_epoch)
}
