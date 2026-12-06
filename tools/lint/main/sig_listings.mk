// Why: Caches `mk query sig --member <m> --json` outputs within a single `oct_lint` invocation.
// What: `ListingRun`, `SigListings`, `FetchListings`, and `ReportListingFailure`.
// How: Runs `mk query sig --member` once per requested member for an in-process run so `exports` and `raw-across-collect` share listings without stale cross-run state.

// One member's run: the listing's text, or the finding RunMemberQuery made of its failure (its rule left "").
struct ListingRun {
    text: ?str
    failure: ?Finding
}

// The runs of one oct_lint run, by member name.
struct SigListings {
    runs: Map[str, ListingRun]
}

// FetchListings runs the listing of every member of `layout` that `want` names, once each.
FetchListings(a: &Arena, io: Io, mk_exe: str, root: str, layout: &WorkspaceLayout, want: &Set[str]): OutOfMemory!SigListings from a {
    var runs := Map[str, ListingRun].New(a)
    ms := layout.members.Items()
    for mi in 0..ms.Len() {
        m := &ms[mi]
        if !want.Has(&m.name) || runs.Has(&m.name) {
            continue
        }
        var failures := List[Finding].New(a)
        text := try RunMemberQuery(a, io, mk_exe, "sig", root, m, "", mut failures)
        failure: ?Finding = if failures.Len() > 0 { some(failures[0]) } else { none }
        try runs.Set(try DupStr(a, m.name), ListingRun(text: text, failure: failure))
    }
    return SigListings(runs: runs)
}

// ReportListingFailure adds `run`'s failure, if it has one, to `findings` as a finding of `rule`, as RunMemberQuery
// would have when that rule ran the member itself.
ReportListingFailure(a: &Arena into findings, run: &ListingRun, rule: str, findings: mut List[Finding]): OutOfMemory!void {
    if f := run.failure {
        try AddFinding(a, findings, rule, f.file, f.line, f.message)
    }
}
