import oct_front.prism.regexp
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.string
import regex
import runtime

// Per-agent `regex.ProgramCache` execution helper for `BuiltinExecSlow`.
// Keeps `env.jobs.regex_cache` borrows strictly disjoint from `env.s`, `env.vs`, and `env.pk` so
// `BuiltinExecSlow` can call `StoreLastIndex`, `BuildMatchResult`, or `ThrowIn` cleanly after return.

const EmptySlowCaps: [0]u32 = []

enum SlowCacheStatus: u8 {
    Matched
    NoMatch
    Interrupted
    StepLimit
    TooLarge
    ParseError
    Oom
    TryJitLarge
}

view struct SlowCacheOutcome {
    status: SlowCacheStatus
    step_limit: u64
    parse_err: ?regexp.RegexErrorKind
    capture_count: u32
    named_groups: []regexp.NamedGroup
    caps: []u32
}

CopyCachedNamedGroupsSc(sc: &Arena, cached: &regex.CachedProgram): OutOfMemory![]regexp.NamedGroup from sc {
    n := cached.NamedCount()
    if n == 0 {
        return &NoNamedGroups
    }
    var dst := List[regexp.NamedGroup].New(sc)
    for i in 0..n {
        g := cached.NamedGroupAt(i)
        nb := g.name.AsBytes()
        buf := try sc.Slice[u8](nb.Len())
        buf.CopyFrom(nb)
        ns := str.From(buf[..]) else { "" }
        try dst.Push(regexp.NamedGroup(name: ns, index: g.index))
    }
    return dst.Done()[..]
}

EmptySlowOutcome(st: SlowCacheStatus): SlowCacheOutcome {
    return SlowCacheOutcome(
        status: st,
        step_limit: 0,
        parse_err: none,
        capture_count: 0,
        named_groups: &NoNamedGroups,
        caps: &EmptySlowCaps,
    )
}

RunProgramInSc(
    sc: &Arena,
    s_heap: &string.StrHeap,
    vs: &stack.VmStack,
    pk: trusted.AgentPoke,
    et: &runtime.Temps,
    prog: &regex.Program,
    cap_count: u32,
    named_copy: []regexp.NamedGroup,
    from: string.Pos,
    last_index: u64,
    sticky: bool,
    limit: u64,
    allow_jit_large: bool,
): SlowCacheOutcome from sc, named_copy {
    if allow_jit_large && Cast[int](2 * (cap_count + 1)) > StackCapsLen {
        return SlowCacheOutcome(
            status: SlowCacheStatus.TryJitLarge,
            step_limit: 0,
            parse_err: none,
            capture_count: cap_count,
            named_groups: named_copy,
            caps: &EmptySlowCaps,
        )
    }
    var host := RegExpHost(
        c: s_heap.c,
        bt: &*s_heap.bt,
        vs: vs,
        cx: &*s_heap.agent_cx,
        pk: pk,
        t: *et,
        s_slot: ExecS,
    )
    if Cast[int](prog.slots) <= StackCapsLen {
        if limit == 0 && last_index == 0 && prog.analysis.anchored_start && prog.engine == regex.Engine.Automaton {
            caps := sc.Slice[u32](Cast[int](prog.slots)) else {
                return EmptySlowOutcome(SlowCacheStatus.Oom)
            }
            answer := regex.TryPriority(prog, mut host, caps) else {
                return EmptySlowOutcome(SlowCacheStatus.Interrupted)
            }
            if hit := answer {
                if !hit {
                    return EmptySlowOutcome(SlowCacheStatus.NoMatch)
                }
                return SlowCacheOutcome(
                    status: SlowCacheStatus.Matched,
                    step_limit: 0,
                    parse_err: none,
                    capture_count: cap_count,
                    named_groups: named_copy,
                    caps: caps[..],
                )
            }
        }
    }
    var runner := regex.Runner.New(sc, prog) else {
        return EmptySlowOutcome(SlowCacheStatus.Oom)
    }
    matched := runner.Exec(prog, mut host, from, last_index, sticky, limit) else err {
        return match err {
            regex.Interrupted { EmptySlowOutcome(SlowCacheStatus.Interrupted) }
            regex.StepLimit(limit: lim) {
                SlowCacheOutcome(
                    status: SlowCacheStatus.StepLimit,
                    step_limit: lim,
                    parse_err: none,
                    capture_count: cap_count,
                    named_groups: named_copy,
                    caps: &EmptySlowCaps,
                )
            }
            OutOfMemory { EmptySlowOutcome(SlowCacheStatus.Oom) }
        }
    }
    if !matched {
        return EmptySlowOutcome(SlowCacheStatus.NoMatch)
    }
    rcaps := runner.Captures()
    caps_copy := sc.Slice[u32](rcaps.Len()) else {
        return EmptySlowOutcome(SlowCacheStatus.Oom)
    }
    caps_copy.CopyFrom(rcaps)
    return SlowCacheOutcome(
        status: SlowCacheStatus.Matched,
        step_limit: 0,
        parse_err: none,
        capture_count: cap_count,
        named_groups: named_copy,
        caps: caps_copy[..],
    )
}

/// Looks up or compiles `(src_val, flags)` in `jobs.regex_cache` (or ephemeral `sc` when unattached) and runs `regex.Runner`.
RunCachedSlowMatch(
    sc: &Arena,
    s_heap: &string.StrHeap,
    vs: &stack.VmStack,
    pk: trusted.AgentPoke,
    jobs: mut runtime.JobQueue,
    et: &runtime.Temps,
    src_val: word.Value,
    flags: regexp.RegexFlags,
    from: string.Pos,
    last_index: u64,
    sticky: bool,
    limit: u64,
    allow_jit_large: bool,
): SlowCacheOutcome from sc {
    src_bytes := ReadStringBytesHeap(s_heap, src_val) else {
        return EmptySlowOutcome(SlowCacheStatus.Oom)
    }
    if rc := mut jobs.regex_cache {
        cached := rc.GetOrCompile(src_bytes, flags) else err {
            return match err {
                OutOfMemory { EmptySlowOutcome(SlowCacheStatus.Oom) }
                regex.TooLarge { EmptySlowOutcome(SlowCacheStatus.TooLarge) }
                regexp.RegexParseError(kind: k) {
                    SlowCacheOutcome(
                        status: SlowCacheStatus.ParseError,
                        step_limit: 0,
                        parse_err: some(k),
                        capture_count: 0,
                        named_groups: &NoNamedGroups,
                        caps: &EmptySlowCaps,
                    )
                }
            }
        }
        named_copy := CopyCachedNamedGroupsSc(sc, cached) else {
            return EmptySlowOutcome(SlowCacheStatus.Oom)
        }
        prog := cached.AsProgram()
        return RunProgramInSc(sc, s_heap, vs, pk, et, &prog, cached.capture_count, named_copy, from, last_index, sticky, limit, allow_jit_large)
    }
    parsed := regexp.ParseBytesWithFlags(sc, src_bytes, flags) else err {
        return match err {
            OutOfMemory { EmptySlowOutcome(SlowCacheStatus.Oom) }
            regexp.RegexParseError(kind: k) {
                SlowCacheOutcome(
                    status: SlowCacheStatus.ParseError,
                    step_limit: 0,
                    parse_err: some(k),
                    capture_count: 0,
                    named_groups: &NoNamedGroups,
                    caps: &EmptySlowCaps,
                )
            }
        }
    }
    prog := regex.CompileWithSource(sc, &parsed, src_bytes) else err {
        return match err {
            OutOfMemory { EmptySlowOutcome(SlowCacheStatus.Oom) }
            regex.TooLarge { EmptySlowOutcome(SlowCacheStatus.TooLarge) }
        }
    }
    return RunProgramInSc(sc, s_heap, vs, pk, et, &prog, parsed.capture_count, parsed.named_groups, from, last_index, sticky, limit, allow_jit_large)
}
