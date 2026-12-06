// Why: Joins protocol simulation outcomes with external model-checker outcomes into a unified status report.
// What: `ReportLine`, `LineStatus`, `LineStatus.Word`, `BuildReport`, and `ReportStatus`.
// How: Matches each `DueProtocols` entry (plus extra registered protocols) against simulation and model results and fails if any due item is missing or failed.

import models

/// One protocol's line.
export struct ReportLine {
    /// The protocol, as `DueProtocols`, `models.Registered` and models.txt name it.
    export protocol: str
    /// Its row among the simulation rows, or -1.
    export sim: int
    /// Its row among the model rows, or -1.
    export model: int
    /// What the line says about the protocol.
    export status: LineStatus
}

/// A line's verdict.
export enum LineStatus {
    /// Each entry it has passed, and it has both if it is due.
    Ok
    /// Its simulation or its model did not pass.
    Failed
    /// Protocol due by the milestone with no simulation registered.
    NoSimulation
    /// Protocol due by the milestone with no model in `models.txt`.
    NoModel
    /// Protocol due by the milestone with neither simulation nor model.
    NoEntry
}

/// The status's word in the report.
export LineStatus.Word(&self): str {
    return match *self {
        .Ok { "ok" }
        .Failed { "fail" }
        .NoSimulation { "missing simulation" }
        .NoModel { "missing model" }
        .NoEntry { "missing entry" }
    }
}

SimIndex(sims: []models.SimRow, protocol: str): int {
    for at in 0..sims.Len() {
        if sims[at].protocol == protocol {
            return at
        }
    }
    return -1
}

ModelIndex(rows: []ModelRow, protocol: str): int {
    for at in 0..rows.Len() {
        if rows[at].protocol == protocol {
            return at
        }
    }
    return -1
}

// The line of `protocol`: its entries and their verdict.
Line(protocol: str, due: bool, sims: []models.SimRow, rows: []ModelRow, outcomes: []Outcome): ReportLine from protocol {
    sim := SimIndex(sims, protocol)
    model := ModelIndex(rows, protocol)
    var status := LineStatus.Ok
    if (sim >= 0 && !sims[sim].Passed()) || (model >= 0 && outcomes[model] != Outcome.Pass) {
        status = LineStatus.Failed
    } else if due && sim < 0 && model < 0 {
        status = LineStatus.NoEntry
    } else if due && sim < 0 {
        status = LineStatus.NoSimulation
    } else if due && model < 0 {
        status = LineStatus.NoModel
    }
    return ReportLine(protocol: protocol, sim: sim, model: model, status: status)
}

/// The report's lines: every protocol of `due` (one due later only when it has an entry), then every simulated
/// protocol `due` does not name, then every modelled one neither names. `outcomes[i]` is `rows[i]`'s run. The tables
/// hold a few dozen protocols, so the name joins are linear scans.
export BuildReport(
    a: &Arena,
    due: []Due,
    milestone: u32,
    sims: []models.SimRow,
    rows: []ModelRow,
    outcomes: []Outcome,
): OutOfMemory!List[ReportLine] from a *due into a, *sims into a, *rows into a {
    var out := List[ReportLine].New(a)
    for d in due {
        line := Line(d.protocol, d.milestone <= milestone, sims, rows, outcomes)
        if d.milestone <= milestone || line.sim >= 0 || line.model >= 0 {
            try out.Push(line)
        }
    }
    for s in sims {
        if !DueNames(due, s.protocol) {
            try out.Push(Line(s.protocol, false, sims, rows, outcomes))
        }
    }
    for r in rows {
        if !DueNames(due, r.protocol) && SimIndex(sims, r.protocol) < 0 {
            try out.Push(Line(r.protocol, false, sims, rows, outcomes))
        }
    }
    return out
}

DueNames(due: []Due, protocol: str): bool {
    for d in due {
        if d.protocol == protocol {
            return true
        }
    }
    return false
}

/// The report's exit status: 0 when every line is `Ok`, else 1.
export ReportStatus(lines: []ReportLine): int {
    for l in lines {
        if l.status != LineStatus.Ok {
            return 1
        }
    }
    return 0
}
