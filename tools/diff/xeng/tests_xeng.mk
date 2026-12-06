// Why: Verifies `peers.txt` parsing, `{peer:<shell>}` substitution, tier flag configuration lookup, offline peer discovery, and vote classification.
// What: `TestRoot`, `TestPeers`, `TierConfigs`, and four `test` blocks covering `ParsePeers`, `ResolvePeers`, `DiscoverInstalledPeers`, and `ClassifyVote`.
// How: Validates malformed `peers.txt` rejections, cross-checks committed `tools/bench/peers.txt` entries, and exercises synthetic multi-peer discovery offline.

import diff
import std.fs

test "peers.txt rows parse, and malformed rows are refused with their line" (sys: &System) {
    a := sys.arena
    text := "# header\nQuickJS-ng | qjs | 0.18.0 | src | qjs.exe | ff00 | C:\\peers\\qjs.exe | interpreter=--script\n\nV8 | d8 | 13.0 | src | d8.exe | 00ff | C:\\peers\\d8.exe | ignition=--a --b; full=\n"
    peers := ParsePeers(a, text).Must()
    Assert(peers.Len() == 2)
    Assert(peers[0].engine == "QuickJS-ng" && peers[0].shell == "qjs" && peers[0].version == "0.18.0" && peers[0].path == "C:\\peers\\qjs.exe")
    Assert(FindPeer(peers, "d8").Must().path == "C:\\peers\\d8.exe")
    Assert(FindPeer(peers, "jsc").IsNone())
    Assert(peers[0].configs.Len() == 1 && peers[0].configs[0].name == "interpreter" && peers[0].configs[0].flags[0] == "--script")
    ign := FindConfig(peers[1].configs, "ignition").Must()
    Assert(ign.flags.Len() == 2 && ign.flags[0] == "--a" && ign.flags[1] == "--b")
    Assert(FindConfig(peers[1].configs, "full").Must().flags.Len() == 0)
    Assert(FindConfig(peers[1].configs, "maglev").IsNone())
    // Too few fields, no shell, no version, no path, too many fields, no
    // configuration, an unnamed one, a repeated one, an empty one.
    bad := ["a | b | c\n", "E |  | 1 | s | f | h | p | x=\n", "E | s |  | s | f | h | p | x=\n", "E | s | 1 | s | f | h |  | x=\n", "E | s | 1 | s | f | h | p | x= | y\n", "E | s | 1 | s | f | h | p | x\n", "E | s | 1 | s | f | h | p | =--a\n", "E | s | 1 | s | f | h | p | x=; x=--a\n", "E | s | 1 | s | f | h | p | x=;\n"]
    for t in bad {
        match ParsePeers(a, t) {
            ok(_) { Assert(false) }
            err(e) {
                match e {
                    BadPeers(line) { Assert(line == 1) }
                    _ { Assert(false) }
                }
            }
        }
    }
}

test "ResolvePeers replaces {peer:<shell>} and refuses a shell nobody pins" (sys: &System) {
    a := sys.arena
    peers := ParsePeers(a, "QuickJS-ng | qjs | 0.18.0 | s | f | h | /opt/qjs | x=\n").Must()
    var rows := diff.ParseTable(a, "q | peer | - | {peer:qjs} --script {peer:qjs}x\nl | octavian | hash | ./octavian_check.exe\n").Must()
    ResolvePeers(a, rows.ItemsMut(), peers).Must()
    Assert(rows[0].argv[0] == "/opt/qjs" && rows[0].argv[1] == "--script" && rows[0].argv[2] == "{peer:qjs}x")
    Assert(rows[1].argv[0] == "./octavian_check.exe")
    var unknown := diff.ParseTable(a, "j | peer | - | {peer:jsc}\n").Must()
    match ResolvePeers(a, unknown.ItemsMut(), peers) {
        ok(_) { Assert(false) }
        err(e) {
            match e {
                UnknownPeer {}
                _ { Assert(false) }
            }
        }
    }
}

// TestRoot finds the workspace root (the directory holding MK_VERSION)
// from the test's working directory.
TestRoot(a: &Arena, io: Io): str from a {
    for c in [".", "..", "../.."] {
        match fs.Stat(io, a.Fmt("{c}/MK_VERSION", (c)).Must()) {
            ok(_) { return c }
            err(_) {}
        }
    }
    Assert(false)
    return ""
}

// TestPeers reads the pinned tools/bench/peers.txt.
TestPeers(sys: &System): []Peer from sys {
    a := sys.arena
    text := fs.ReadText(a, sys.io, a.Fmt("{r}/tools/bench/peers.txt", (r: TestRoot(a, sys.io))).Must()).Must()
    return ParsePeers(a, text).Must()
}

// TierConfigs lists the tier configurations compared for each peer shell;
// each peers.txt row must supply flags for exactly these names.
TierConfigs(shell: str): str {
    return match shell {
        "d8" { "ignition sparkplug maglev full" }
        "jsc" { "llint baseline dfg full" }
        "js" { "interpreters baseline full" }
        "qjs" | "hermes" { "interpreter" }
        _ { "" }
    }
}

test "PF4: every pinned peer has its version and the flags of each of its tier configurations" (sys: &System) {
    peers := TestPeers(sys)
    Assert(peers.Len() > 0)
    for p in peers {
        Assert(p.version.Len() > 0)
        var n := 0
        for name in TierConfigs(p.shell).Words() {
            Assert(FindConfig(p.configs, name).IsSome())
            n += 1
        }
        Assert(n > 0 && p.configs.Len() == n)
    }
    qjs := FindPeer(peers, "qjs").Must()
    Assert(qjs.version == "0.18.0")
    // `--script` is qjs 0.18.0's `-C --script  load as JS classic script`
    // (its --help, recorded in tools/qjs.version).
    flags := FindConfig(qjs.configs, "interpreter").Must().flags
    Assert(flags.Len() == 1 && flags[0] == "--script")
}

test "O15B xeng harness: multi-peer config builder, offline peer discovery, and known-diff vote classification" (sys: &System) {
    a := sys.arena
    // Multi-peer catalog covering d8, jsc, js, qjs (offline synthetic paths).
    tmp := fs.TempDir(a, sys.io).Must()
    fake_d8 := a.Fmt("{t}/oct_xeng_fake_d8.exe", (t: tmp)).Must()
    fs.WriteAll(sys.io, fake_d8, b"stub").Must()
    defer { fs.RemoveAll(sys.io, fake_d8) else {} }

    peers_txt := a.Fmt(
        "V8 | d8 | 13.0 | s | f | h | {d8} | ignition=--no-opt; full=\nJavaScriptCore | jsc | 18.0 | s | f | h | /nonexistent/jsc | llint=--useJIT=false; full=\nSpiderMonkey | js | 130.0 | s | f | h | /nonexistent/js | interpreters=--no-blinterp; full=\nQuickJS-ng | qjs | 0.18.0 | s | f | h | /nonexistent/qjs | interpreter=--script\n",
        (d8: fake_d8),
    ).Must()
    peers := ParsePeers(a, peers_txt).Must()
    Assert(peers.Len() == 4)

    // Config builder picks preferred config, falling back to full or first config.
    d8_ign := BuildPeerDiffConfig(a, &peers[0], "ignition").Must()
    Assert(d8_ign.name == "d8" && d8_ign.argv.Len() == 2 && d8_ign.argv[1] == "--no-opt")
    jsc_full := BuildPeerDiffConfig(a, &peers[1], "").Must()
    Assert(jsc_full.name == "jsc" && jsc_full.argv.Len() == 1)
    qjs_cfg := BuildPeerDiffConfig(a, &peers[3], "").Must()
    Assert(qjs_cfg.name == "qjs" && qjs_cfg.argv.Len() == 2 && qjs_cfg.argv[1] == "--script")

    // DiscoverInstalledPeers finds fake_d8 and lists jsc/js/qjs as missing cleanly offline.
    disc := DiscoverInstalledPeers(a, sys.io, peers, "ignition", "").Must()
    Assert(disc.installed.Len() == 1 && disc.installed[0].name == "d8")
    Assert(disc.missing.Len() == 3)

    // Filter shells restricts discovery cleanly.
    disc_f := DiscoverInstalledPeers(a, sys.io, peers, "", "jsc,qjs").Must()
    Assert(disc_f.installed.Len() == 0 && disc_f.missing.Len() == 2)

    // ClassifyVote classifies Agree, KnownPeerBug, OctMismatch, PeerSplit, and NoVerdict.
    id := ProgramId(a, b"var x = 1;\n").Must()
    known_txt := a.Fmt("{id} | 13.5.1 | peer bug example\n", (id: id)).Must()
    known := ParseKnown(a, known_txt).Must()
    Assert(ClassifyVote(Vote.Agree, id, known) == XengClass.Agree)
    Assert(ClassifyVote(Vote.OctMismatch, id, known) == XengClass.KnownPeerBug)
    Assert(!IsXengFailure(XengClass.KnownPeerBug))
    Assert(ClassifyVote(Vote.OctMismatch, "0000000000000000000000000000000000000000000000000000000000000000", known) == XengClass.OctMismatch)
    Assert(IsXengFailure(XengClass.OctMismatch))
    Assert(ClassifyVote(Vote.PeerSplit, id, known) == XengClass.PeerSplit)
    Assert(ClassifyVote(Vote.NoVerdict, id, known) == XengClass.NoVerdict)
    Assert(XengClassName(XengClass.KnownPeerBug) == "known-peer-bug")

    oct_c := BuildOctavianDiffConfig(a, "./octavian_check.exe", "ray").Must()
    Assert(oct_c.name == "octavian-ray" && oct_c.argv.Len() == 2 && oct_c.argv[1] == "--config=ray")
}
