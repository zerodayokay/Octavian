// Why: Reads and writes benchmark JSON records and computes throughput rates for `oct_bench`.
// What: `ReadError`, `ReadRecord`, `RecordJson`, and `Rate`.
// How: Delegates `Row`/`Record` JSON codecs to `oct_tool_bench.record` and converts byte counts and nanosecond medians to MB/s.

import record
import std.fs
import std.json

/// The errors of reading a record.
export type ReadError = fs.Error | json.Error | OutOfMemory

/// ReadRecord reads a record file. O(file); allocates in a.
export ReadRecord(a: &Arena, io: Io, path: str): ReadError!record.Record from a {
    text := try fs.ReadText(a, io, path)
    v := try json.Parse(a, text)
    return try record.Record.FromJson(a, &v)
}

/// RecordJson is r as JSON with a final newline. O(record); allocates in a.
export RecordJson(a: &Arena, r: &record.Record): OutOfMemory!str from a {
    var t := Text.New(a)
    var w := t.Writer()
    r.FormatJson(mut w) else {
        fail OutOfMemory
    }
    w.Flush() else {
        fail OutOfMemory
    }
    try t.PushChar('\n')
    return t.Done()
}

/// Rate is a throughput row's megabytes (10^6 bytes) per second at time ns
/// per call; 0 for a time row.
export Rate(r: &record.Row, ns: f64): f64 {
    if r.bytes <= 0 || ns <= 0.0 {
        return 0.0
    }
    return Cast[f64](r.bytes) * 1000.0 / ns
}
