// Why: Implements the `oct_diff xeng` cross-engine differential subcommand across Octavian and installed peer JS engines.
// What: `XengCliOptions`, `ParseXengArgs`, and `XengCommand`.
// How: Discovers installed peer shells from `tools/bench/peers.txt`, executes each `.js` input with the `xeng` prelude via `RunBallot`, votes and classifies against `tests/xeng/known.txt`, and optionally files mismatch directories.

import std.fs
import std.time
import xeng

struct XengCliOptions {
    peers_file: str
    known_file: str
    peer_shells: str
    peer_config: str
    octavian_exe: str
    oct_config: str
    file_dir: str
    work: str
    budget_ms: int
    inputs: List[str]
}

ParseXengArgs(a: &Arena, args: []str): ?XengCliOptions from a, args {
    default_oct := if Target.os == Os.Windows { "./octavian_check.exe" } else { "./octavian_check" }
    var o := XengCliOptions(
        peers_file: "tools/bench/peers.txt",
        known_file: "tests/xeng/known.txt",
        peer_shells: "",
        peer_config: "",
        octavian_exe: default_oct,
        oct_config: "default",
        file_dir: "",
        work: "",
        budget_ms: 10000,
        inputs: List[str].New(a),
    )
    var i := 2
    for i < args.Len() {
        arg := args[i]
        if !arg.StartsWith("--") {
            o.inputs.Push(a.Dup(arg) else { return none }) else { return none }
            i += 1
            continue
        }
        if i + 1 >= args.Len() {
            return none
        }
        v := args[i + 1]
        i += 2
        match arg {
            "--peers" { o.peers_file = v }
            "--known" { o.known_file = v }
            "--peer-shells" { o.peer_shells = v }
            "--peer-config" { o.peer_config = v }
            "--octavian" { o.octavian_exe = v }
            "--oct-config" { o.oct_config = v }
            "--file-dir" { o.file_dir = v }
            "--work" { o.work = v }
            "--budget-ms" { o.budget_ms = Decimal(v, 1) else { return none } }
            _ { return none }
        }
    }
    if o.inputs.Len() == 0 {
        return none
    }
    return some(o)
}

XengCommand(sys: &System, args: []str): int {
    a := sys.arena
    o := ParseXengArgs(a, args) else {
        sys.PrintErr("usage: oct_diff xeng [--peers f] [--known f] [--peer-shells a,b] [--peer-config c] [--octavian exe] [--oct-config c] [--file-dir d] [--budget-ms n] [--work d] <file.js>...\n") else {}
        return 2
    }
    peers_text := fs.ReadText(a, sys.io, o.peers_file) else e {
        sys.PrintErr("oct_diff xeng: cannot read {p}: {e}\n", (p: o.peers_file, e)) else {}
        return 2
    }
    peers := xeng.ParsePeers(a, peers_text) else e {
        sys.PrintErr("oct_diff xeng: malformed {p}: {e}\n", (p: o.peers_file, e)) else {}
        return 2
    }
    empty_known: [0]xeng.Known = []
    var known_list := empty_known[..]
    match fs.ReadText(a, sys.io, o.known_file) {
        ok(k_text) {
            known_list = xeng.ParseKnown(a, k_text) else e {
                sys.PrintErr("oct_diff xeng: malformed {p}: {e}\n", (p: o.known_file, e)) else {}
                return 2
            }
        }
        err(_) {}
    }

    disc := xeng.DiscoverInstalledPeers(a, sys.io, peers, o.peer_config, o.peer_shells) else {
        sys.PrintErr("oct_diff xeng: out of memory\n") else {}
        return 2
    }
    if disc.installed.Len() == 0 {
        sys.PrintErr("oct_diff xeng: no installed peer shells found from {p}\n", (p: o.peers_file)) else {}
        return 2
    }

    oct_cfg := xeng.BuildOctavianDiffConfig(a, o.octavian_exe, o.oct_config) else {
        return 2
    }
    work := if o.work.Len() > 0 {
        o.work
    } else {
        ScratchDir(a, sys.io, "oct_diff_xeng") else { return 2 }
    }
    defer {
        if o.work.Len() == 0 {
            fs.RemoveAll(sys.io, work) else {}
        }
    }

    budget := time.Millis(Cast[i64](o.budget_ms))
    var n_agree := 0
    var n_known := 0
    var n_mismatch := 0
    var n_split := 0
    var n_noverdict := 0

    for path in o.inputs.Items() {
        prog := fs.ReadBytes(a, sys.io, path) else e {
            sys.PrintErr("oct_diff xeng: cannot read {p}: {e}\n", (p: path, e)) else {}
            return 2
        }
        id := xeng.ProgramId(a, prog) else { return 2 }
        runs := xeng.RunBallot(a, sys.io, &oct_cfg, disc.installed, prog, work, budget) else e {
            sys.PrintErr("oct_diff xeng: ballot error on {p}: {e}\n", (p: path, e)) else {}
            return 2
        }
        vote := xeng.CastVote(runs)
        cls := xeng.ClassifyVote(vote, id, known_list)
        match cls {
            .Agree { n_agree += 1 }
            .KnownPeerBug { n_known += 1 }
            .OctMismatch { n_mismatch += 1 }
            .PeerSplit { n_split += 1 }
            .NoVerdict { n_noverdict += 1 }
        }
        sys.Print("xeng | {c} | {id} | {p}\n", (c: xeng.XengClassName(cls), id: id[0..12], p: path)) else {}
        if o.file_dir.Len() > 0 && (cls == xeng.XengClass.OctMismatch || cls == xeng.XengClass.PeerSplit) {
            _ = xeng.FileReport(a, sys.io, o.file_dir, vote, prog, runs, known_list) else {}
        }
    }

    sys.Print(
        "xeng summary: {n} programs, {p} peers: {a} agree, {k} known-peer-bug, {m} octavian-mismatch, {s} peer-split, {v} no-verdict\n",
        (n: o.inputs.Len(), p: disc.installed.Len(), a: n_agree, k: n_known, m: n_mismatch, s: n_split, v: n_noverdict),
    ) else {}
    return if n_mismatch > 0 { 1 } else { 0 }
}
