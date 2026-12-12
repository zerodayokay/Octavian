// The codec the gen lines emit: a peer row round-trips its peer, and a
// record missing a field is refused rather than defaulted.

test "record codec: a peer row's peer survives JSON" (sys: &System) {
    a := sys.arena
    var rows := List[Row].New(a)
    rows.Push(Row(name: "startup", median_ns: 2.0, lo_ns: 1.0, hi_ns: 3.0, ok: true, times_ns: List[f64].New(a), bytes: 7, peer: some("qjs"))).Must()
    rec := Record(suite: "startup", command: "c", machine: "m", mk: "x", build: "b", time: "t", mk_timing: true, rows: rows)
    var t := Text.New(a)
    var w := t.Writer()
    rec.FormatJson(mut w).Must()
    w.Flush().Must()
    back := Record.ParseJson(a, t.Done()).Must()
    Assert(back.mk_timing && back.rows.Len() == 1 && back.rows[0].bytes == 7)
    if p := back.rows[0].peer {
        Assert(p == "qjs")
    } else {
        Assert(false)
    }
}

test "record codec: a record missing a field is refused" (sys: &System) {
    a := sys.arena
    _ = Record.ParseJson(a, "{\"suite\": \"startup\", \"rows\": []}") else {
        return
    }
    Assert(false)
}
