// Why: Verifies JSON round-tripping and required-field validation for `Row` and `Record` codecs.
// What: Two `test` blocks checking optional `peer` preservation and rejection of incomplete `Record` JSON.
// How: Encodes and decodes `Row` and `Record` structs via `std.json` in an arena.

import std.json

test "record codec: a peer row's peer survives JSON" (sys: &System) {
    a := sys.arena
    var rows := List[Row].New(a)
    rows.Push(Row(name: "startup", median_ns: 2.0, lo_ns: 1.0, hi_ns: 3.0, ok: true, times_ns: List[f64].New(a), bytes: 7, peer: some("qjs"))).Must()
    rec := Record(suite: "startup", command: "c", machine: "m", mk: "x", build: "b", time: "t", mk_timing: true, rows: rows)
    var t := Text.New(a)
    var w := t.Writer()
    rec.FormatJson(mut w).Must()
    w.Flush().Must()
    v := json.Parse(a, t.Done()).Must()
    back := Record.FromJson(a, &v).Must()
    Assert(back.mk_timing && back.rows.Len() == 1 && back.rows[0].bytes == 7)
    if p := back.rows[0].peer {
        Assert(p == "qjs")
    } else {
        Assert(false)
    }
}

test "record codec: a record missing a field is refused" (sys: &System) {
    a := sys.arena
    v := json.Parse(a, "{\"suite\": \"startup\", \"rows\": []}").Must()
    _ = Record.FromJson(a, &v) else {
        return
    }
    Assert(false)
}
