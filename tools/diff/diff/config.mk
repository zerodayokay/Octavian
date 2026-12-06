// Why: Parses differential configuration tables (`name | kind | epilogue | command...`) into runnable `Config` rows.
// What: `Kind`, `Config`, `BadTable`, `TableError`, `ParseTable`, and `Find`.
// How: Splits non-comment rows into four pipe-delimited columns, validates `octavian`/`peer` kinds and `hash`/`-` epilogues, and rejects duplicate names or malformed commands.

/// How a configuration's runs are read and compared.
export enum Kind {
    /// An Octavian binary: full exit-status mapping and every observation field compared.
    Octavian
    /// A peer shell: exit 0 or 1, compared on output, outcome and constructor name.
    Peer
}

/// One configuration: a name, how its runs are read, and its command line.
export plain view struct Config {
    /// The configuration's name.
    export name: str
    /// How runs are read and compared.
    export kind: Kind
    /// Whether the global-state hash epilogue is appended to the program.
    export hash: bool
    /// The program and its arguments; the program file is appended at run time.
    export argv: []str
}

/// A configuration table row that does not parse; `line` is 1-based.
export error BadTable(line: int)

/// The errors of ParseTable.
export type TableError = BadTable | OutOfMemory

/// ParseTable reads a configuration table: one row per non-blank line that
/// does not start with `#`. Fails with BadTable on a row without four
/// fields, an unknown kind or epilogue, an empty command or a repeated
/// name. O(text); allocates the rows and their argument lists in a.
export ParseTable(a: &Arena, text: str): TableError!List[Config] from a {
    var rows := List[Config].New(a)
    var line_no := 0
    for raw in text.Lines() {
        line_no += 1
        line := raw.Trim()
        if line.Len() == 0 || line.StartsWith("#") {
            continue
        }
        cfg := ParseRow(a, line) else e {
            match e {
                OutOfMemory { fail OutOfMemory }
                _ { fail BadTable(line: line_no) }
            }
        }
        if Find(rows.Items(), cfg.name).IsSome() {
            fail BadTable(line: line_no)
        }
        try rows.Push(cfg)
    }
    return rows
}

// A row that is malformed; ParseTable adds its line number.
error BadRow

// ParseRow reads one trimmed, non-comment row.
ParseRow(a: &Arena, line: str): BadRow|OutOfMemory!Config from a {
    var cols: [4]str = [""; 4]
    var n := 0
    var rest := line
    for n < 3 {
        (before, after) := rest.SplitOnce("|") else {
            fail BadRow
        }
        cols[n] = before.Trim()
        rest = after
        n += 1
    }
    cols[3] = rest.Trim()
    kind := match cols[1] {
        "octavian" { Kind.Octavian }
        "peer" { Kind.Peer }
        _ { fail BadRow }
    }
    hash := match cols[2] {
        "hash" { true }
        "-" { false }
        _ { fail BadRow }
    }
    var argv := List[str].New(a)
    for w in cols[3].Words() {
        try argv.Push(try a.Dup(w))
    }
    if cols[0].Len() == 0 || argv.Len() == 0 {
        fail BadRow
    }
    return Config(name: try a.Dup(cols[0]), kind: kind, hash: hash, argv: argv.Done()[..])
}

/// Find returns the row named `name`, or none. O(rows); allocates nothing.
export Find(rows: []Config, name: str): ?Config from rows {
    for c in rows {
        if c.name == name {
            return some(c)
        }
    }
    return none
}
