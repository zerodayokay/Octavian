// Focused unit & differential parity tests for Lane regex analysis & JIT optimizations:
// - Extended `Program.IsPossessiveStarSet` past `OpSave`/`OpSplit`
// - Direct-jump `AnchorLeadClass` (email/key-value patterns, `skip_on_fail` true & false, multi-byte anchor)
// - Direct-jump `AnchorLit` (URL prefix alternation, suffix-fail backtracking, non-ASCII, `from_unit > 0`, overlap rejection)
// - Terminal `OpSave` (`LeadsDirectlyToMatch`) and inline `stack_top == 0` `OpSave` fast path

import oct_exec.regex

test "W2C: IsPossessiveStarSet extends past OpSave and OpSplit for URL host and port" (sys: &System) {
    a := sys.arena
    // Host `([a-z0-9.-]+)` is followed by `OpSave` then `OpSplit(':', OpSplit('/', OpMatch))`:
    // every branch is disjoint from `[a-z0-9.-]` (':' and '/' are not in the set, and `OpMatch` terminates).
    p_url := try CompileProg(a, "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?", "", true)
    var possessive_stars := 0
    for ins in p_url.insts {
        if ins.op == regex.OpStar {
            info := Cast[int](ins.x)
            if p_url.pool[info + 0] == u32(regex.OpSet) {
                if p_url.IsPossessiveStarSet(p_url.pool[info + 1], ins.y) {
                    possessive_stars += 1
                }
            }
        }
    }
    // Host `[a-z0-9.-]+`, port `\d+`, and path `[^\s]*` are all possessive.
    Assert(possessive_stars >= 3)

    // Counterexample: `([a-z]+)(?:a|!)?` has overlapping `'a'` in one split branch -> MUST NOT be possessive!
    p_ov := try CompileProg(a, "([a-z]+)(?:a|!)", "", true)
    var ov_possessive := false
    for ins in p_ov.insts {
        if ins.op == regex.OpStar {
            info := Cast[int](ins.x)
            if p_ov.pool[info + 0] == u32(regex.OpSet) {
                if p_ov.IsPossessiveStarSet(p_ov.pool[info + 1], ins.y) {
                    ov_possessive = true
                }
            }
        }
    }
    Assert(!ov_possessive)
    try AssertParityAll(a, "([a-z]+)(?:a|!)", "", "zzza", 0)
}

test "W2C: AnchorLeadClass direct jump plan and JIT/interpreter parity" (sys: &System) {
    a := sys.arena
    email_pat := "([a-zA-Z0-9._%+-]+)@([a-zA-Z0-9.-]+)\\.([a-zA-Z]{2,})"
    p_email := try CompileProg(a, email_pat, "", true)
    plan := regex.AnalyzeProgramPrefilter(&p_email)
    Assert(plan.kind == regex.PrefilterKind.AnchorLeadClass)
    Assert(plan.skip_on_fail)
    Assert(plan.direct_jump)
    Assert(plan.anchor_advance == 1)
    Assert(plan.pre_save_count == 2 && plan.pre_saves[0] == 0 && plan.pre_saves[1] == 2)
    Assert(plan.post_save_count == 1 && plan.post_saves[0] == 3)

    // Matching, suffix-fail backtracking to next `@`, non-ASCII before local-part, `from_unit > 0`, and sticky.
    try AssertParityAll(a, email_pat, "", "contact alice.smith+tag@example.co.uk today", 0)
    try AssertParityAll(a, email_pat, "", "bad@no_dot and good.user@host.org!", 0)
    try AssertParityAll(a, email_pat, "", "bad@x bad2@y ok_3@z.io", 0)
    try AssertParityAll(a, email_pat, "", "café user_1@domain.dev", 0)
    try AssertParityAll(a, email_pat, "", "abc@def.gh", 2)
    try AssertParityAll(a, email_pat, "y", "abc@def.gh", 0)
    try AssertParityAll(a, email_pat, "y", "  abc@def.gh", 0)
    try AssertParityAll(a, email_pat, "", "@invalid no_at_here", 0)

    // Backreference pattern: `skip_on_fail == false`, direct jump must still backtrack across shorter starts before `@`.
    back_pat := "([a-z]+)@\\1"
    p_back := try CompileProg(a, back_pat, "", true)
    plan_back := regex.AnalyzeProgramPrefilter(&p_back)
    Assert(plan_back.kind == regex.PrefilterKind.AnchorLeadClass && !plan_back.skip_on_fail && plan_back.direct_jump)
    try AssertParityAll(a, back_pat, "", "abc@bc", 0)
    try AssertParityAll(a, back_pat, "", "xyz@q ab@ab", 0)

    // Multi-byte anchor (`OpString("@@")`): `anchor_advance == 0`, jumps to `OpString` to verify full literal.
    dbl_pat := "([a-z]+)@@([a-z]+)"
    p_dbl := try CompileProg(a, dbl_pat, "", true)
    plan_dbl := regex.AnalyzeProgramPrefilter(&p_dbl)
    Assert(plan_dbl.kind == regex.PrefilterKind.AnchorLeadClass && plan_dbl.direct_jump && plan_dbl.anchor_advance == 0)
    try AssertParityAll(a, dbl_pat, "", "foo@bar baz@@qux", 0)
}

test "W2C: AnchorLit direct jump plan, backtracking, overlap rejection, and parity" (sys: &System) {
    a := sys.arena
    url_pat := "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?"
    p_url := try CompileProg(a, url_pat, "", true)
    plan := regex.AnalyzeProgramPrefilter(&p_url)
    Assert(plan.kind == regex.PrefilterKind.AnchorLit)
    Assert(plan.direct_jump)
    Assert(plan.alt_count == 3)
    // Sorted descending by length so leftmost match start wins (`https` > `http` > `ftp`).
    Assert(plan.alt_lens[0] == 5 && plan.alt_lens[1] == 4 && plan.alt_lens[2] == 3)

    // Matches for all three schemes, optional port/path combinations, suffix-fail restarts, non-ASCII, and `from_unit`.
    try AssertParityAll(a, url_pat, "", "visit https://example.com:8080/a/b/c now", 0)
    try AssertParityAll(a, url_pat, "", "plain http://sub.domain.org/index.html", 0)
    try AssertParityAll(a, url_pat, "", "mirror ftp://files.net:21", 0)
    try AssertParityAll(a, url_pat, "", "broken ftp://! and http://? then https://ok.io/p", 0)
    try AssertParityAll(a, url_pat, "", "://fake https:/nope http://good.dev", 0)
    try AssertParityAll(a, url_pat, "", "éhttps://unicode.prefix/ok", 0)
    // `from_unit = 1` skips the 'h' of "https://", so it MUST NOT match starting at index 0!
    try AssertParityAll(a, url_pat, "", "https://a.co", 1)
    try AssertParityAll(a, url_pat, "", "https://a.co ftp://b.co", 1)
    try AssertParityAll(a, url_pat, "y", "https://sticky.co/x", 0)
    try AssertParityAll(a, url_pat, "y", " https://sticky.co/x", 0)

    // Overlap counterexample: `lit = "de"` occurs inside `"abde" ++ "de"` at offset 2 < 4 -> MUST reject `direct_jump`!
    ov_pat := "(?:b|abde)de"
    p_ov := try CompileProg(a, ov_pat, "", true)
    plan_ov := regex.AnalyzeProgramPrefilter(&p_ov)
    Assert(plan_ov.kind == regex.PrefilterKind.AnchorLit && !plan_ov.direct_jump)
    try AssertParityAll(a, ov_pat, "", "abdede", 0)
    try AssertParityAll(a, ov_pat, "", "xxabdede", 0)

    // Capturing group inside prefix alternation -> MUST reject `direct_jump` (mid-DAG `OpSave`) and match identically!
    cap_pat := "(https?|ftp):\\/\\/([a-z]+)"
    p_cap := try CompileProg(a, cap_pat, "", true)
    plan_cap := regex.AnalyzeProgramPrefilter(&p_cap)
    Assert(plan_cap.kind == regex.PrefilterKind.AnchorLit && !plan_cap.direct_jump)
    try AssertParityAll(a, cap_pat, "", "go https://abc", 0)
}

test "W2C: OpSave terminal and inline stack_top == 0 fast paths preserve exact capture restores" (sys: &System) {
    a := sys.arena
    // Nested optional groups that save, backtrack, restore to `NoPos`, and end with terminal `OpSave` chain.
    try AssertParityAll(a, "(a(b)?c)|(a(d)e)", "", "ade", 0)
    try AssertParityAll(a, "((x+)(y+))z", "", "xxxyyyz", 0)
    try AssertParityAll(a, "(?:(foo)|(bar))(baz)?", "", "bar", 0)
    try AssertParityAll(a, "(?:(foo)|(bar))(baz)?", "", "foobaz", 0)
    // Backtracking out of a saved group after `stack_top > 0` must restore the previous capture cleanly.
    try AssertParityAll(a, "(a)(?:(b)x|(c)y)", "", "aby", 0)
    try AssertParityAll(a, "(a)(?:(b)x|(c)y)", "", "acy", 0)
}
