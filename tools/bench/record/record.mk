// Why: Defines the JSON-serializable benchmark `Record` and `Row` schema as a pure codec leaf module.
// What: `Row`, `Record`, and `gen json.Codec` declarations for both types.
// How: Isolates the data structs with their generated codecs in their own leaf module, keeping file I/O in `oct_tool_bench.main`.

import std.json

/// One measured item of a run: its statistics, every raw time, and, for a
/// throughput row, the bytes one call processes.
export struct Row {
    /// The item: `startup`, or `parse` over the parse corpus.
    export name: str
    /// The median time of one call, in nanoseconds.
    export median_ns: f64
    /// The lower end of the median's 95% interval (stats.mk), in nanoseconds.
    export lo_ns: f64
    /// Its upper end.
    export hi_ns: f64
    /// Whether the interval is a 95% one (at least 6 times).
    export ok: bool
    /// Every measured time, in run order (warm-up runs left out).
    export times_ns: List[f64]
    /// Bytes one call processes (parse: the corpus); 0 for a time row.
    export bytes: i64
    /// The peer engine of a peer row, as tools/bench/peers.txt names its
    /// shell; none for an Octavian row.
    export peer: ?str
}

/// A run of one suite.
export struct Record {
    /// The suite: `startup` or `parse` (tools/bench/suites.txt).
    export suite: str
    /// The command that made the record.
    export command: str
    /// The machine, tools/bench/machine.txt's `name`.
    export machine: str
    /// The Mk commit MK_VERSION names.
    export mk: str
    /// The engine build: `octavian --version`'s first line.
    export build: str
    /// When the run started, RFC 3339 UTC.
    export time: str
    /// Whether MK_TIMING=1 was set: a record without it is provisional and never published.
    export mk_timing: bool
    /// The measured items.
    export rows: List[Row]
}

// Fuel for generated JSON codecs.
gen json.Codec(Row) fuel 4_000_000
gen json.Codec(Record) fuel 4_000_000
