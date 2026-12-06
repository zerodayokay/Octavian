// Why: Discovers installed peer JS shells, builds cross-engine `diff.Config` entries, and classifies raw votes against `tests/xeng/known.txt`.
// What: `XengClass`, `XengClassName`, `ClassifyVote`, `IsXengFailure`, `SelectPeerConfig`, `BuildPeerDiffConfig`, `BuildOctavianDiffConfig`, `DiscoveredPeers`, and `DiscoverInstalledPeers`.
// How: Filters `tools/bench/peers.txt` entries by `fs.Stat` and optional shell allowlists, selects each peer's preferred tier flags, and maps `Vote` plus `Known` entries into `XengClass`.

import diff
import std.fs

/// Final cross-engine differential classification combining `Vote` and `tests/xeng/known.txt`.
export enum XengClass {
    /// Octavian agreed with all participating peers.
    Agree
    /// Octavian differed from peers, and `tests/xeng/known.txt` documents this program ID as a known peer bug.
    KnownPeerBug
    /// Octavian differed from agreeing peers without a known-peer-bug entry: actionable mismatch!
    OctMismatch
    /// Peers disagreed among themselves (review queue, not an Octavian failure).
    PeerSplit
    /// At least one peer or Octavian hit a limit/stack overflow/crash or no peer was available.
    NoVerdict
}

/// Canonical lowercase report tag for `c`.
export XengClassName(c: XengClass): str {
    return match c {
        .Agree { "agree" }
        .KnownPeerBug { "known-peer-bug" }
        .OctMismatch { "octavian-mismatch" }
        .PeerSplit { "peer-split" }
        .NoVerdict { "no-verdict" }
    }
}

/// Classifies a raw `Vote` for `program_id` against the parsed `known` peer-bug table.
export ClassifyVote(v: Vote, program_id: str, known: []Known): XengClass {
    return match v {
        .Agree { XengClass.Agree }
        .PeerSplit { XengClass.PeerSplit }
        .NoVerdict { XengClass.NoVerdict }
        .OctMismatch {
            if FindKnown(known, program_id).IsSome() {
                XengClass.KnownPeerBug
            } else {
                XengClass.OctMismatch
            }
        }
    }
}

/// Returns true iff `c` represents an actionable Octavian differential failure.
export IsXengFailure(c: XengClass): bool {
    return c == XengClass.OctMismatch
}

/// Picks the configuration for `peer`: `preferred` if present on `peer`, else `"full"` if present, else `peer.configs[0]`.
export SelectPeerConfig(peer: &Peer, preferred: str): ?PeerConfig from peer {
    if preferred.Len() > 0 {
        if c := FindConfig(peer.configs, preferred) {
            return some(c)
        }
    }
    if c := FindConfig(peer.configs, "full") {
        return some(c)
    }
    if peer.configs.Len() > 0 {
        return some(peer.configs[0])
    }
    return none
}

/// Builds a `diff.Config` for running `peer` under its selected tier configuration flags.
export BuildPeerDiffConfig(a: &Arena, peer: &Peer, preferred_config: str): OutOfMemory!diff.Config from a {
    var argv := List[str].New(a)
    try argv.Push(try a.Dup(peer.path))
    if cfg := SelectPeerConfig(peer, preferred_config) {
        for flag in cfg.flags {
            try argv.Push(try a.Dup(flag))
        }
    }
    return diff.Config(
        name: try a.Dup(peer.shell),
        kind: diff.Kind.Peer,
        hash: false,
        argv: argv.Done()[..],
    )
}

/// Builds a `diff.Config` for Octavian itself (`octavian_path` + optional `--config=<oct_config>`).
export BuildOctavianDiffConfig(a: &Arena, octavian_path: str, oct_config: str): OutOfMemory!diff.Config from a {
    var argv := List[str].New(a)
    try argv.Push(try a.Dup(octavian_path))
    if oct_config.Len() > 0 {
        try argv.Push(try a.Fmt("--config={c}", (c: oct_config)))
    }
    label := if oct_config.Len() > 0 { try a.Fmt("octavian-{c}", (c: oct_config)) } else { try a.Dup("octavian") }
    return diff.Config(
        name: label,
        kind: diff.Kind.Octavian,
        hash: false,
        argv: argv.Done()[..],
    )
}

/// Result of scanning pinned `peers` against the local filesystem.
export plain view struct DiscoveredPeers {
    /// Ready-to-run `diff.Config` entries for every installed & selected peer shell.
    export installed: []diff.Config
    /// Pinned peer shell names that matched the filter but were not found on disk.
    export missing: []str
}

ShellAllowed(shell: str, filter_csv: str): bool {
    if filter_csv.Len() == 0 {
        return true
    }
    for tok in filter_csv.Split(",") {
        if tok.Trim() == shell {
            return true
        }
    }
    return false
}

/// Discovers which pinned peer shells (`d8`, `jsc`, `js`, `qjs`, `hermes`) exist on disk via `fs.Stat`,
/// honoring optional comma-separated `filter_shells` and tier config name `preferred_config`.
export DiscoverInstalledPeers(
    a: &Arena,
    io: Io,
    peers: []Peer,
    preferred_config: str,
    filter_shells: str,
): OutOfMemory!DiscoveredPeers from a {
    var installed := List[diff.Config].New(a)
    var missing := List[str].New(a)
    for i in 0..peers.Len() {
        p := &peers[i]
        if !ShellAllowed(p.shell, filter_shells) {
            continue
        }
        match fs.Stat(io, p.path) {
            ok(_) {
                try installed.Push(try BuildPeerDiffConfig(a, p, preferred_config))
            }
            err(_) {
                try missing.Push(try a.Dup(p.shell))
            }
        }
    }
    return DiscoveredPeers(installed: installed.Done()[..], missing: missing.Done()[..])
}
