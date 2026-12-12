// Why: Provides fuzz target registry parsing, stack-boundedness audit verification, corpus loading, and deterministic byte mutation.
// What: `Layer`, `BadRegistry`, `CorpusIoError`, `BadStackAudit`, `FuzzError`, `TargetStatus`, `TargetSpec`, `StackAuditRow`, `CorpusSeed`, `ParseTargetsTxt`, `ParseStackAuditTxt`, `FindTarget`, `FindAuditRow`, `VerifyStackQueryJson`, `LoadCorpusSeeds`, `MutateBytes`, and `SpliceBytes`.
// How: Parses pipe-delimited `targets.txt` and `stack-audit.txt` tables, verifies `mk query stack` JSON frames and recursion bounds, and mutates/splices buffers above 4 KiB with xorshift64*.

import std.fs
import std.json

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1
}

/// Error raised when fuzz target or stack audit files fail validation.
export error BadRegistry
/// Error raised when a corpus directory cannot be opened or read.
export error CorpusIoError
/// Error raised when a stack query JSON response fails boundedness checks.
export error BadStackAudit

/// Unified error set for `oct_tool_fuzz.drive`.
export type FuzzError = BadRegistry | CorpusIoError | BadStackAudit | OutOfMemory

/// Lifecycle status of a fuzz target row in `tools/fuzz/targets.txt`.
export enum TargetStatus {
    /// Target is implemented and actively enforced in CI.
    Active
    /// Target is staged for a later wave or milestone.
    Planned
}

/// Parsed entry from `tools/fuzz/targets.txt`.
export plain view struct TargetSpec {
    /// Canonical fuzz target name (e.g. `coll`, `parse`, `bytecode`).
    export target: str
    /// Workspace member directory owning the target (e.g. `engine/base`).
    export member_dir: str
    /// Module path inside `member_dir` (e.g. `coll`, `lumen/verify`).
    export module: str
    /// Exported fuzz entry-point function taking `data: []u8`.
    export fuzz_fn: str
    /// `test "<name>"` block name wrapping `testing.Fuzz(<fuzz_fn>)`.
    export test_name: str
    /// Seed corpus directory path (`<member>/testdata/fuzz/<target>`).
    export corpus_dir: str
    /// Milestone in which this target becomes active (`L0`..`L8`).
    export due_milestone: str
    /// Task id owning this target (`L<n>-<nn>`).
    export due_task: str
    /// Current target status (`Active` or `Planned`).
    export status: TargetStatus
}

/// Parsed entry from `tools/fuzz/stack-audit.txt` (G1, `mk query stack`).
export plain view struct StackAuditRow {
    /// Target name matching a row in `tools/fuzz/targets.txt`.
    export target: str
    /// Member directory passed as `--root` to `mk query stack`.
    export member_dir: str
    /// Qualified symbol passed to `mk query stack` (e.g. `coll.FuzzColl`).
    export stack_symbol: str
    /// Audit classification (`bounded` or `audited`).
    export bound_kind: str
    /// Maximum allowed direct call depth reported by `mk query stack`.
    export max_frames: int
    /// Written audit justification.
    export note: str
}

/// Loaded seed input from a target corpus directory.
export view struct CorpusSeed {
    /// Seed file name.
    export name: str
    /// Raw seed bytes.
    export data: List[u8]
}

// Duplicates a string into arena `a`.
DupStr(a: &Arena, s: str): OutOfMemory!str from a {
    return try a.Fmt("{s}", (s: s))
}

// Strips leading and trailing ASCII whitespace.
TrimAscii(s: str): str from s {
    bs := s.AsBytes()
    var lo := 0
    var hi := bs.Len()
    for lo < hi && (bs[lo] == 32 || bs[lo] == 9 || bs[lo] == 13 || bs[lo] == 10) {
        lo += 1
    }
    for hi > lo && (bs[hi - 1] == 32 || bs[hi - 1] == 9 || bs[hi - 1] == 13 || bs[hi - 1] == 10) {
        hi -= 1
    }
    return s[lo..hi]
}

// Splits text into lines, stripping LF/CRLF.
SplitLines(a: &Arena, text: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    bs := text.AsBytes()
    var pos := 0
    for pos < bs.Len() {
        var end := pos
        for end < bs.Len() && bs[end] != 10 {
            end += 1
        }
        line_end := if end > pos && bs[end - 1] == 13 { end - 1 } else { end }
        try out.Push(try DupStr(a, text[pos..line_end]))
        pos = if end < bs.Len() { end + 1 } else { bs.Len() }
    }
    return out
}

// Splits a pipe-delimited row into trimmed fields.
SplitPipe(a: &Arena, line: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    bs := line.AsBytes()
    var start := 0
    var i := 0
    for i <= bs.Len() {
        if i == bs.Len() || bs[i] == 124 {
            try out.Push(try DupStr(a, TrimAscii(line[start..i])))
            start = i + 1
        }
        i += 1
    }
    return out
}

// Parses non-negative ASCII decimal integer.
ParseDec(s: str): ?int {
    bs := s.AsBytes()
    if bs.Len() == 0 || bs.Len() > 9 {
        return none
    }
    var v := 0
    for b in bs {
        if b < 48 || b > 57 {
            return none
        }
        v = v * 10 + int(b - 48)
    }
    return some(v)
}

// Validates milestone format `L<digits>`.
IsValidMilestone(s: str): bool {
    bs := s.AsBytes()
    if bs.Len() < 2 || bs[0] != 76 {
        return false
    }
    return ParseDec(s[1..bs.Len()]).IsSome()
}

// Validates task id format `L<digits>-<digits>`.
IsValidTask(s: str): bool {
    bs := s.AsBytes()
    if bs.Len() < 4 || bs[0] != 76 {
        return false
    }
    var dash := -1
    for i in 1..bs.Len() {
        if bs[i] == 45 {
            dash = i
            break
        }
    }
    if dash <= 1 || dash + 1 >= bs.Len() {
        return false
    }
    return ParseDec(s[1..dash]).IsSome() && ParseDec(s[dash + 1..bs.Len()]).IsSome()
}

// Finds first occurrence of `needle` in `haystack` starting at `start`, or -1.
FindSub(haystack: str, needle: str, start: int): int {
    hb := haystack.AsBytes()
    nb := needle.AsBytes()
    if nb.Len() == 0 {
        return start
    }
    if start < 0 || hb.Len() < nb.Len() || start > hb.Len() - nb.Len() {
        return -1
    }
    limit := hb.Len() - nb.Len() + 1
    var i := start
    for i < limit {
        var ok := true
        for j in 0..nb.Len() {
            if hb[i + j] != nb[j] {
                ok = false
                break
            }
        }
        if ok {
            return i
        }
        i += 1
    }
    return -1
}

/// Parses and validates `tools/fuzz/targets.txt` rows (9 pipe-separated columns, unique targets).
export ParseTargetsTxt(a: &Arena, text: str): FuzzError!List[TargetSpec] from a {
    var out := List[TargetSpec].New(a)
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimAscii(raw)
        if line.Len() == 0 || line.AsBytes()[0] == 35 {
            continue
        }
        cols := try SplitPipe(a, line)
        if cols.Len() != 9 {
            fail BadRegistry
        }
        tgt := cols[0]
        mdir := cols[1]
        mod := cols[2]
        fn_name := cols[3]
        tname := cols[4]
        cdir := cols[5]
        due_m := cols[6]
        due_t := cols[7]
        st_s := cols[8]

        if tgt.Len() == 0 || mdir.Len() == 0 || mod.Len() == 0 || fn_name.Len() == 0 || tname.Len() == 0 || cdir.Len() == 0 {
            fail BadRegistry
        }
        if !IsValidMilestone(due_m) || !IsValidTask(due_t) {
            fail BadRegistry
        }
        st := if st_s == "active" {
            TargetStatus.Active
        } else if st_s == "planned" {
            TargetStatus.Planned
        } else {
            fail BadRegistry
        }
        for prev in out.Items() {
            if prev.target == tgt {
                fail BadRegistry
            }
        }
        try out.Push(TargetSpec(
            target: tgt,
            member_dir: mdir,
            module: mod,
            fuzz_fn: fn_name,
            test_name: tname,
            corpus_dir: cdir,
            due_milestone: due_m,
            due_task: due_t,
            status: st,
        ))
    }
    return out
}

/// Parses and validates `tools/fuzz/stack-audit.txt` rows (6 pipe-separated columns, unique targets).
export ParseStackAuditTxt(a: &Arena, text: str): FuzzError!List[StackAuditRow] from a {
    var out := List[StackAuditRow].New(a)
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimAscii(raw)
        if line.Len() == 0 || line.AsBytes()[0] == 35 {
            continue
        }
        cols := try SplitPipe(a, line)
        if cols.Len() != 6 {
            fail BadRegistry
        }
        tgt := cols[0]
        mdir := cols[1]
        sym := cols[2]
        bkind := cols[3]
        mf_str := cols[4]
        note := cols[5]
        if tgt.Len() == 0 || mdir.Len() == 0 || sym.Len() == 0 || note.Len() == 0 {
            fail BadRegistry
        }
        if bkind != "bounded" && bkind != "audited" {
            fail BadRegistry
        }
        max_f := ParseDec(mf_str) else { fail BadRegistry }
        if max_f <= 0 {
            fail BadRegistry
        }
        for prev in out.Items() {
            if prev.target == tgt {
                fail BadRegistry
            }
        }
        try out.Push(StackAuditRow(
            target: tgt,
            member_dir: mdir,
            stack_symbol: sym,
            bound_kind: bkind,
            max_frames: max_f,
            note: note,
        ))
    }
    return out
}

/// Looks up a target specification by name in `targets`.
export FindTarget(targets: []TargetSpec, name: str): ?TargetSpec from targets {
    for t in targets {
        if t.target == name {
            return some(t)
        }
    }
    return none
}

/// Looks up a stack audit row by target name in `audits`.
export FindAuditRow(audits: []StackAuditRow, target: str): ?StackAuditRow from audits {
    for r in audits {
        if r.target == target {
            return some(r)
        }
    }
    return none
}

/// Validates a `mk query stack --json` output against `bound_kind` (`bounded` | `audited`) and `max_frames`.
/// Returns the observed direct call chain depth on success.
export VerifyStackQueryJson(a: &Arena, json_text: str, bound_kind: str, max_frames: int): FuzzError!int {
    doc := json.ParseDom(a, try DupStr(a, json_text)) else { fail BadStackAudit }
    found_val := doc.Get("found") else { fail BadStackAudit }
    found_b := match found_val {
        .Bool(b) { *b }
        _ { fail BadStackAudit }
    }
    if !found_b {
        fail BadStackAudit
    }
    ans_val := doc.Get("answer") else { fail BadStackAudit }
    var is_bounded := false
    var has_no_static := false
    var has_recursion := false
    var observed_frames := -1
    match ans_val {
        .Array(items) {
            arr := items.Items()
            for idx in 0..arr.Len() {
                line := arr[idx].Str() else { continue }
                if FindSub(line, "bounded:", 0) == 0 {
                    is_bounded = true
                }
                if FindSub(line, "no static bound:", 0) == 0 {
                    has_no_static = true
                }
                if FindSub(line, "deepest direct chain:", 0) != 0 {
                    if FindSub(line, "recursion", 0) >= 0 && FindSub(line, "no recursion", 0) < 0 {
                        has_recursion = true
                    }
                    if FindSub(line, "cycle", 0) >= 0 {
                        has_recursion = true
                    }
                }
                prefix := "deepest direct chain: "
                ppos := FindSub(line, prefix, 0)
                if ppos >= 0 {
                    start := ppos + prefix.Len()
                    var end := start
                    bs := line.AsBytes()
                    for end < bs.Len() && bs[end] >= 48 && bs[end] <= 57 {
                        end += 1
                    }
                    if end > start {
                        if n := ParseDec(line[start..end]) {
                            observed_frames = n
                        }
                    }
                }
            }
        }
        _ { fail BadStackAudit }
    }
    if has_recursion || observed_frames <= 0 || observed_frames > max_frames {
        fail BadStackAudit
    }
    if bound_kind == "bounded" && !is_bounded {
        fail BadStackAudit
    }
    if bound_kind == "audited" && !is_bounded && !has_no_static {
        fail BadStackAudit
    }
    return observed_frames
}

/// Loads all non-hidden seed files from `corpus_dir` into arena `a`.
export LoadCorpusSeeds(a: &Arena, io: Io, corpus_dir: str): FuzzError!List[CorpusSeed] from a {
    var out := List[CorpusSeed].New(a)
    var d := fs.Dir.Open(io, corpus_dir) else { fail CorpusIoError }
    defer d.Close()
    for {
        ent_opt := d.Next(a, io) else { fail CorpusIoError }
        ent := ent_opt else { break }
        if ent.is_dir {
            continue
        }
        name := ent.name.Str() else { continue }
        if name.Len() == 0 || name.AsBytes()[0] == 46 {
            continue
        }
        full := try a.Fmt("{d}/{n}", (d: corpus_dir, n: name))
        bytes := fs.ReadBytes(a, io, full) else { fail CorpusIoError }
        var data := List[u8].New(a)
        for b in bytes {
            try data.Push(b)
        }
        try out.Push(CorpusSeed(name: try DupStr(a, name), data: data))
    }
    return out
}

// Deterministic xorshift64* PRNG step for reproducible mutation.
NextRng(state: mut u64): u64 {
    var x := *state
    if x == 0 {
        x = 0x9E37_79B9_7F4A_7C15
    }
    x = x ^ (x >> 12)
    x = x ^ (x << 25)
    x = x ^ (x >> 27)
    *state = x
    return x *% 0x2545_F491_4F6C_DD1D
}

/// Produces a deterministic mutated byte buffer up to `max_len` bytes.
export MutateBytes(a: &Arena, input: []u8, seed: u64, max_len: int): OutOfMemory!List[u8] from a {
    var out := List[u8].New(a)
    cap := if max_len <= 0 { 1 } else { max_len }
    copy_len := if input.Len() < cap { input.Len() } else { cap }
    for i in 0..copy_len {
        try out.Push(input[i])
    }
    var rng := seed
    if out.Len() == 0 {
        r := NextRng(mut rng)
        try out.Push(Trunc[u8](r))
        return out
    }

    op := NextRng(mut rng) % 4
    if op == 0 {
        // Flip one bit at a random byte offset.
        idx := Cast[int](NextRng(mut rng) % Trunc[u64](out.Len()))
        bit := Trunc[u8](1) << Trunc[u8](NextRng(mut rng) & 7)
        out.ItemsMut()[idx] = out.Items()[idx] ^ bit
    } else if op == 1 {
        // Overwrite a byte with a boundary/random byte.
        idx := Cast[int](NextRng(mut rng) % Trunc[u64](out.Len()))
        out.ItemsMut()[idx] = Trunc[u8](NextRng(mut rng))
    } else if op == 2 && out.Len() < cap {
        // Insert a short block of 1..8 bytes (preserving > 4 KiB growth).
        ins_pos := Cast[int](NextRng(mut rng) % Trunc[u64](out.Len() + 1))
        avail := cap - out.Len()
        raw_cnt := 1 + Cast[int](NextRng(mut rng) % 8)
        cnt := if raw_cnt < avail { raw_cnt } else { avail }
        for _ in 0..cnt {
            try out.Push(0)
        }
        n_cur := out.Len()
        items := out.ItemsMut()
        var j := n_cur - 1
        for j >= ins_pos + cnt {
            items[j] = items[j - cnt]
            j -= 1
        }
        for k in 0..cnt {
            items[ins_pos + k] = Trunc[u8](NextRng(mut rng))
        }
    } else if out.Len() > 1 {
        // Delete 1..4 bytes.
        del_pos := Cast[int](NextRng(mut rng) % Trunc[u64](out.Len()))
        rem := out.Len() - del_pos
        raw_cnt := 1 + Cast[int](NextRng(mut rng) % 4)
        cnt := if raw_cnt >= rem { rem - 1 } else { raw_cnt }
        if cnt > 0 {
            n_cur := out.Len()
            items := out.ItemsMut()
            var j := del_pos
            for j + cnt < n_cur {
                items[j] = items[j + cnt]
                j += 1
            }
            for _ in 0..cnt {
                _ = out.Pop()
            }
        } else {
            idx := Cast[int](NextRng(mut rng) % Trunc[u64](out.Len()))
            out.ItemsMut()[idx] = out.Items()[idx] ^ 0xFF
        }
    }
    return out
}

/// Deterministically splices prefixes of `left` and suffixes of `right` up to `max_len` bytes.
export SpliceBytes(a: &Arena, left: []u8, right: []u8, seed: u64, max_len: int): OutOfMemory!List[u8] from a {
    var out := List[u8].New(a)
    cap := if max_len <= 0 { 1 } else { max_len }
    var rng := seed
    split_l := if left.Len() == 0 { 0 } else { Cast[int](NextRng(mut rng) % Trunc[u64](left.Len() + 1)) }
    split_r := if right.Len() == 0 { 0 } else { Cast[int](NextRng(mut rng) % Trunc[u64](right.Len())) }
    for i in 0..split_l {
        if out.Len() >= cap {
            break
        }
        try out.Push(left[i])
    }
    var j := split_r
    for j < right.Len() {
        if out.Len() >= cap {
            break
        }
        try out.Push(right[j])
        j += 1
    }
    return out
}
