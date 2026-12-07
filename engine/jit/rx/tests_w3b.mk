// Focused unit & differential parity tests for Lane `jit/rx` optimizations:
// - Inline ASCII `KindGive` backtracking + non-ASCII/surrogate fallback parity
// - `< 32B` VEX-128 (`L128`) & scalar short-string scan (zero `DirtyYmm`, zero redundant epilogue `vzeroupper`)
// - `OpStar(OpSet)` contiguous range (`\d+`), ASCII letters (`[a-zA-Z]{2,}`), and trailing ASCII-delimiter seek
// - Inline `OpSave` (`KindRestore`) and `OpSplit` leading-ASCII guard (including deterministic `always_matches` tail)
// - `StateFlagHasHit` (`8`) hit-offset forwarding parity across `AnchorLeadClass`, `AnchorLit`, `PhaseRequired`, `PhasePrefix`

import oct_exec.regex
import oct_object.string

// Runs `compiled` in `RxCpu` with `StateFlagHasHit` and `state.scan_at = hit_byte` (matching `tier_live_rx.mk`).
RunCompiledWithHit(
    a: &Arena,
    compiled: &CompiledRegex,
    p: &regex.Program,
    subject: str,
    from_unit: u64,
    hit_byte: u64,
): RunEmuError!JitExecOutcome from a, compiled, p {
    b := subject.AsBytes()
    unicode := p.flags.IsUnicode()
    from_pos := string.Advance(b, string.Pos(byte: 0, odd: false), from_unit)
    var eff_pos := from_pos
    var eff_unit := from_unit
    if unicode && eff_pos.odd && eff_unit > 0 {
        eff_pos = string.Pos(byte: eff_pos.byte, odd: false)
        eff_unit -= 1
    }
    start_loc := LocOfPos(eff_pos)

    var bt_cap := 16
    var bt := try a.Slice[u8](bt_cap * SizeOfStackEntry)
    vals_cnt := Cast[int](p.slots + p.regs)
    var vals_buf := try a.Slice[u8](vals_cnt * SizeOfU64)
    for i in 0..vals_cnt {
        v := if i < Cast[int](p.slots) { regex.NoLoc } else { 0 }
        for k in 0..8 {
            vals_buf[i * 8 + k] = Trunc[u8](v >> Cast[u64](k * 8))
        }
    }
    var poll_buf := try a.Slice[u8](4)
    for k in 0..4 {
        poll_buf[k] = 0
    }

    b_len := Cast[u64](b.Len())
    valid_hit := !eff_pos.odd && !p.flags.sticky && hit_byte >= eff_pos.byte && hit_byte < b_len
    sticky_bits := (if p.flags.sticky { u32(1) } else { u32(0) }) | (if valid_hit { u32(8) } else { u32(0) })
    var state := MatchState(
        stack_ptr: AddrBtBase,
        stack_top: 0,
        stack_cap: Cast[u64](bt_cap),
        vals_ptr: AddrValsBase,
        vals_len: Cast[u64](vals_cnt),
        poll_ptr: AddrPollBase,
        budget: Trunc[i64](regex.PollSteps),
        start_loc: start_loc,
        resume_loc: 0,
        star_n: 0,
        scan_at: if valid_hit { hit_byte } else { u64(0) },
        resume_pc: 0,
        resume: 0,
        phase: 0,
        star_live: 0,
        sticky: sticky_bits,
        pad: 0,
    )

    var matched := false
    for {
        state.budget = Trunc[i64](regex.PollSteps)
        var cpu := try RxCpu.New(a, compiled.bytes, b, AddrInputA, mut bt[..], mut vals_buf[..], mut poll_buf[..])
        cpu.exec_len = compiled.code_len
        cpu.require_ibt = compiled.ibt
        cpu.StoreState(&state)
        cpu.r[3] = 0x1111_2222_3333_4444
        cpu.r[5] = 0x5555_6666_7777_8888
        cpu.r[12] = 0xAAAA_0000_0000_0012
        cpu.r[13] = 0xAAAA_0000_0000_0013
        cpu.r[14] = 0xAAAA_0000_0000_0014
        cpu.r[15] = 0xAAAA_0000_0000_0015
        if compiled.abi == Abi.Win64 {
            cpu.r[6] = 0xAAAA_0000_0000_0006
            cpu.r[7] = 0xAAAA_0000_0000_0007
            cpu.r[1] = AddrInputA
            cpu.r[2] = b_len
            cpu.r[8] = start_loc
            cpu.r[9] = AddrStateBase
        } else {
            cpu.r[7] = AddrInputA
            cpu.r[6] = b_len
            cpu.r[2] = start_loc
            cpu.r[1] = AddrStateBase
        }
        cpu.Run(10_000_000)
        if cpu.halt != RxHalt.Ret {
            fail EmuCheckFailed
        }
        state = cpu.LoadState()
        res := Trunc[u32](cpu.r[0])
        if res == u32(MatchResult.Match) {
            matched = true
            break
        }
        if res == u32(MatchResult.NoMatch) {
            matched = false
            break
        }
        if res == u32(MatchResult.StackFull) {
            new_cap := bt_cap * 2
            var grown := try a.Slice[u8](new_cap * SizeOfStackEntry)
            (mut grown[0..bt.Len()]).CopyFrom(bt[..])
            bt = grown
            bt_cap = new_cap
            state.stack_cap = Cast[u64](bt_cap)
            state.resume = 1
            continue
        }
        if res != u32(MatchResult.Budget) {
            fail EmuCheckFailed
        }
        state.resume = 1
    }

    var caps := try a.Slice[u32](if matched { Cast[int](p.slots) } else { 0 })
    if matched {
        var vals_u64 := try a.Slice[u64](Cast[int](p.slots))
        for i in 0..Cast[int](p.slots) {
            var u: u64 = 0
            for k in 0..8 {
                u |= u64(vals_buf[i * 8 + k]) << Cast[u64](k * 8)
            }
            vals_u64[i] = u
        }
        try ConvertCaptures(a, b, from_pos, from_unit, unicode, vals_u64[..], mut caps[..])
    }
    return JitExecOutcome(
        matched: matched,
        interrupted: false,
        step_limited: false,
        steps: 0,
        polls: 0,
        stack_grows: 0,
        captures: caps[..],
    )
}

AssertHitParity(a: &Arena, pattern: str, flags: str, subject: str, from_unit: u64, hit_byte: u64): RxTestError!void {
    p := try CompileProg(a, pattern, flags, true)
    var runner := try regex.Runner.New(a, &p)
    var h := ParityHost(b: subject.AsBytes())
    pos := string.Advance(subject.AsBytes(), string.Pos(byte: 0, odd: false), from_unit)
    interp_ok := runner.Exec(&p, mut h, pos, from_unit, p.flags.sticky, 0) else {
        fail ParityCheckFailed
    }
    configs: [2]RxOptions = [
        RxOptions.Default(Abi.Win64),
        RxOptions.ForFeatures(Abi.Win64, FeatureV3()),
    ]
    for opts in configs {
        compiled := try Compile(a, &p, opts)
        jit := try RunCompiledWithHit(a, &compiled, &p, subject, from_unit, hit_byte)
        if jit.matched != interp_ok {
            fail ParityCheckFailed
        }
        if interp_ok {
            want := runner.Captures()
            if jit.captures.Len() != want.Len() {
                fail ParityCheckFailed
            }
            for i in 0..want.Len() {
                if jit.captures[i] != want[i] {
                    fail ParityCheckFailed
                }
            }
        }
    }
}

test "W3B: jit/rx ASCII KindGive backtracking and non-ASCII fallback parity" (sys: &System) {
    a := sys.arena
    // Pure ASCII backtracking through KindGive (`lea rcx, [rdi - 2]`).
    try AssertParityAll(a, "([a-z]+)([a-z]+)c", "", "abcdefc", 0)
    try AssertParityAll(a, "a+a+b", "", "aaaaaab", 0)
    try AssertParityAll(a, "([a-z0-9.-]+)\\.([a-z]{2,})", "", "sub.example.co.uk", 0)
    // Backtracking past last `.` when TLD fails (`a.b.1` must match `a` + `b`? No, `.1` fails -> backtrack to `a` + `.b`!).
    try AssertParityAll(a, "([a-z0-9.-]+)\\.([a-z]{2,})", "", "host.co.1", 0)
    try AssertParityAll(a, "([a-z0-9.-]+)\\.([a-z]{2,})", "", "nodothere", 0)
    // Non-ASCII & surrogate-pair KindGive fallback (`give_slow` -> `CallUnitBack`).
    try AssertParityAll(a, "(.+)x", "", "a\u{00E9}\u{20AC}\u{1F600}x", 0)
    try AssertParityAll(a, "(.+)x", "u", "a\u{00E9}\u{20AC}\u{1F600}x", 0)
    try AssertParityAll(a, "(.+)\\.", "", "\u{00E9}.a", 0)
    try AssertParityAll(a, "(.+)\\.", "u", "\u{1F600}.ab", 0)
}

test "W3B: jit/rx <32B VEX-128 short scan and exact boundary parity under AVX2 (zero DirtyYmm)" (sys: &System) {
    a := sys.arena
    // Test lengths 0, 1, 15, 16, 17, 27 (`s4`), 31, 32, 33, 48, 64 with both hits at every boundary and misses!
    v3_win := RxOptions.ForFeatures(Abi.Win64, FeatureV3())
    v3_sysv := RxOptions.ForFeatures(Abi.SysV, FeatureV3())
    subjects: [14]str = [
        "",
        "@",
        "no_match_15byte",
        "0123456789abcde@",
        "0123456789abcdef@",
        "http://localhost/index.html",
        "012345678901234567890123456789@",
        "0123456789012345678901234567890@",
        "01234567890123456789012345678901@",
        "no_match_here_27_bytes_long",
        "01234567890123456789012345678901",
        "012345678901234567890123456789012345678901234567@",
        "0123456789012345678901234567890123456789012345678901234567890123",
        "012345678901234567890123456789012345678901234567890123456789012@",
    ]
    for s in subjects {
        try AssertParityCase(a, "([a-z0-9]+)@([a-z0-9]*)", "", s, 0, true, v3_win)
        try AssertParityCase(a, "([a-z0-9]+)@([a-z0-9]*)", "", s, 0, true, v3_sysv)
        try AssertParityCase(a, "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?", "", s, 0, true, v3_win)
    }
}

test "W3B: jit/rx OpStar range/letters specialization, inline OpSave, and OpSplit leading-ASCII guard" (sys: &System) {
    a := sys.arena
    // Contiguous ASCII range (`\d+`, `[a-z]+`, `[A-Z]+`) and ASCII letters (`[a-zA-Z]{2,}`), including non-ASCII boundary bytes!
    try AssertParityAll(a, "(\\d+)", "", "abc12345\u{00E9}9", 0)
    try AssertParityAll(a, "(\\d{2,4})", "", "123456", 0)
    try AssertParityAll(a, "([a-z]+)", "", "123helloWORLD", 0)
    try AssertParityAll(a, "([A-Z]+)", "", "abCDEFgh", 0)
    try AssertParityAll(a, "([a-zA-Z]{2,})", "", "12aBcDeF\u{00C9}x", 0)
    try AssertParityAll(a, "([a-zA-Z]{2,})", "", "1a2b3", 0)

    // `OpSplit` leading-ASCII guard + `always_matches` tail + backtrack when `:` is NOT followed by digits!
    url_pat := "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?"
    try AssertParityAll(a, url_pat, "", "https://example.com:8443/v1/ok", 0)
    try AssertParityAll(a, url_pat, "", "http://localhost/index.html", 0)
    try AssertParityAll(a, url_pat, "", "http://localhost:notaport/ok", 0)
    try AssertParityAll(a, url_pat, "", "ftp://bare.host", 0)
    // Lookahead containing optional group MUST NOT treat `OpLookEnd` as `OpMatch`!
    try AssertParityAll(a, "(?=(?::(\\d+))?x):12x", "", ":12x", 0)
    try AssertParityAll(a, "(?=(?::(\\d+))?):12", "", ":12", 0)
}

test "W3B: jit/rx StateFlagHasHit hit-offset forwarding parity and never skips earlier matches" (sys: &System) {
    a := sys.arena
    email_pat := "([a-zA-Z0-9._%+-]+)@([a-zA-Z0-9.-]+)\\.([a-zA-Z]{2,})"
    url_pat := "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?"

    // 1. `AnchorLeadClass` (`re1`, anchor `@`): exact hit, hit at index 0 < min_before, false `@` before valid `@`, `from_unit > 0`, bogus hint!
    try AssertHitParity(a, email_pat, "", "contact: alice.smith99@example.co.uk for details", 0, 22)
    try AssertHitParity(a, email_pat, "", "@alice@example.org", 0, 0)
    try AssertHitParity(a, email_pat, "", "bad@no_dot ok_user@host.io", 0, 3)
    try AssertHitParity(a, email_pat, "", "a@b.co c@d.io", 2, 8)
    // Defensive check: even if caller passed a wrong byte offset (not `@`), must not falsely match at non-`@`.
    try AssertHitParity(a, email_pat, "", "contact: alice@example.org", 0, 5)

    // 2. `AnchorLit` (`re2`, `lit = "://"`, `req = '/'` at `req_off = 1`): exact hit, false `/` before URL, false `:` before URL, `from_unit > 0`, `min_before = 0`!
    try AssertHitParity(a, url_pat, "", "visit https://bench.octavian.dev:8443/v1/engine?tier=helios now", 0, 12)
    try AssertHitParity(a, url_pat, "", "http://localhost/index.html", 0, 5)
    try AssertHitParity(a, url_pat, "", "a/b https://ok.io", 0, 1)
    try AssertHitParity(a, url_pat, "", "abcdef/gh https://ok.io/p", 0, 6)
    try AssertHitParity(a, url_pat, "", "x:y https://ok.io", 0, 10)
    try AssertHitParity(a, url_pat, "", "https://a.co ftp://b.co", 1, 6)
    try AssertHitParity(a, "(?:a)?\\/\\/([a-z]+)", "", "//abc", 0, 0)

    // 3. `NeedsPhaseRequired` + `PhasePrefix` (`prefix[0] == req`): exact hit, false prefix start, `from_unit > 0`.
    try AssertHitParity(a, "foo_bar", "", "xx foo_bar yy", 0, 3)
    try AssertHitParity(a, "foo_bar", "", "fxx foo_bar", 0, 0)
    try AssertHitParity(a, "foo_bar", "", "foo_bar foo_bar", 1, 8)
    // Pattern with `required` (`@`) and non-prefix leading wildcard (uses `NeedsPhaseRequired` skipping `PhaseRequired`).
    try AssertHitParity(a, ".*@([a-z]+)", "", "prefix @ok", 0, 7)
}
