// Why: Parses `tools/bench/peers.txt` and resolves `{peer:<shell>}` placeholders in differential configuration tables.
// What: `Peer`, `PeerConfig`, `BadPeers`, `UnknownPeer`, `ParsePeers`, `FindConfig`, `FindPeer`, and `ResolvePeers`.
// How: Validates 8-column `peers.txt` entries and `name=flags; ...` tier configurations, then rewrites `{peer:<shell>}` arguments in `diff.Config` rows in place.

import diff

/// One pinned peer shell: a row of tools/bench/peers.txt.
export plain view struct Peer {
    /// The engine, e.g. `QuickJS-ng`.
    export engine: str
    /// The shell's name, e.g. `qjs`: what `{peer:<shell>}` names.
    export shell: str
    /// The pinned version.
    export version: str
    /// The pinned executable's path.
    export path: str
    /// Each tier configuration compared and the flags that select it.
    export configs: []PeerConfig
}

/// One tier configuration of a peer: its name
/// and the shell's flags that select it, which may be none.
export plain view struct PeerConfig {
    /// The configuration's name, e.g. `interpreter`.
    export name: str
    /// The flags, in order.
    export flags: []str
}

/// A peers.txt row that does not parse; `line` is 1-based.
export error BadPeers(line: int)

/// A configuration row names `{peer:<shell>}` for a shell peers.txt does not pin.
export error UnknownPeer

/// ParsePeers reads tools/bench/peers.txt: `engine | shell | version |
/// source | file | sha256 | path | configurations` per non-comment line,
/// the last field `name=flags; name=flags` with the flags split on spaces.
/// Fails with BadPeers on a row without eight fields, an empty shell,
/// version or path, or a configurations field with no configuration, an
/// unnamed one or a repeated name. O(text); allocates the rows in a.
export ParsePeers(a: &Arena, text: str): BadPeers|OutOfMemory![]Peer from a {
    var rows := List[Peer].New(a)
    var line_no := 0
    for raw in text.Lines() {
        line_no += 1
        line := raw.Trim()
        if line.Len() == 0 || line.StartsWith("#") {
            continue
        }
        var cols: [8]str = [""; 8]
        var n := 0
        for col in line.Split("|") {
            if n == 8 {
                fail BadPeers(line: line_no)
            }
            cols[n] = col.Trim()
            n += 1
        }
        if n != 8 || cols[1].Len() == 0 || cols[2].Len() == 0 || cols[6].Len() == 0 {
            fail BadPeers(line: line_no)
        }
        configs := ParseConfigs(a, cols[7]) else e {
            match e {
                OutOfMemory { fail OutOfMemory }
                _ { fail BadPeers(line: line_no) }
            }
        }
        try rows.Push(Peer(engine: try a.Dup(cols[0]), shell: try a.Dup(cols[1]), version: try a.Dup(cols[2]), path: try a.Dup(cols[6]), configs: configs))
    }
    return rows.Done()[..]
}

// A configurations field that does not parse; ParsePeers adds its line.
error BadConfigs

// ParseConfigs reads `name=flags; name=flags`: at least one configuration,
// each named once.
ParseConfigs(a: &Arena, field: str): BadConfigs|OutOfMemory![]PeerConfig from a {
    var configs := List[PeerConfig].New(a)
    for part in field.Split(";") {
        (before: name, after: flags) := part.SplitOnce("=") else {
            fail BadConfigs
        }
        n := name.Trim()
        if n.Len() == 0 || FindConfig(configs.Items(), n).IsSome() {
            fail BadConfigs
        }
        var argv := List[str].New(a)
        for w in flags.Words() {
            try argv.Push(try a.Dup(w))
        }
        try configs.Push(PeerConfig(name: try a.Dup(n), flags: argv.Done()[..]))
    }
    return configs.Done()[..]
}

/// FindConfig returns the configuration named `name`, or none.
export FindConfig(configs: []PeerConfig, name: str): ?PeerConfig from configs {
    for c in configs {
        if c.name == name {
            return some(c)
        }
    }
    return none
}

/// FindPeer returns the pinned shell named `shell`, or none.
export FindPeer(peers: []Peer, shell: str): ?Peer from peers {
    for p in peers {
        if p.shell == shell {
            return some(p)
        }
    }
    return none
}

/// ResolvePeers replaces every argument of the form `{peer:<shell>}` in
/// rows with that shell's pinned path, in place. Fails with UnknownPeer
/// when peers pins no such shell. O(arguments × peers); allocates the new
/// argument lists in a. Runs once per table.
export ResolvePeers(a: &Arena into rows, rows: mut []diff.Config, peers: []Peer): UnknownPeer|OutOfMemory!void {
    for row in mut rows {
        var argv := List[str].New(a)
        for arg in row.argv {
            try argv.Push(try ResolveArg(a, arg, peers))
        }
        row.argv = argv.Done()[..]
    }
}

// ResolveArg is a copy in a of arg with `{peer:<shell>}` replaced, or of
// arg itself: the copy, since a parameter takes one `into` (E0604) and
// `a` already flows into the rows.
ResolveArg(a: &Arena, arg: str, peers: []Peer): UnknownPeer|OutOfMemory!str from a {
    if !arg.StartsWith("{peer:") || !arg.EndsWith("}") {
        return try a.Dup(arg)
    }
    p := FindPeer(peers, arg[6..arg.Len() - 1]) else {
        fail UnknownPeer
    }
    return try a.Dup(p.path)
}
