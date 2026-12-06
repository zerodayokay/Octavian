// Why: Enforces the `ordering-comments` rule requiring explicit memory orders and pairing comments on atomic operations.
// What: `OrderConsts`, `OrderWords`, `OrderWordsUnspaced`, `AtomicOpNames`, `OrderlessTypes`, `OrderlessRaw`, `OrderCommentProblem`, and `CheckOrderingCommentsFile`.
// How: Walks each file once, checks that every atomic call passes an explicit `Order` constant, and verifies the comment block above names the order and pairing edge or relaxed rationale.

// std.atomic's order constants and the lowercase spelling required in comments.
const OrderConsts: [6]str = ["Relaxed", "Acquire", "Release", "AcqRel", "SeqCst", "Unordered"]
const OrderWords: [6]str = ["relaxed", "acquire", "release", "acq_rel", "seq_cst", "unordered"]
const OrderWordsUnspaced: [6]str = ["relaxed", "acquire", "release", "acqrel", "seqcst", "unordered"]

// Operations that take an order: std.atomic's `Atomic[T]` methods and `Fence`, and oct_base.sync's wrappers,
// which add a `32` form of each.
const AtomicOpNames: [11]str = ["Load", "Store", "Swap", "CompareExchange", "CompareExchangeWeak", "FetchAdd", "FetchSub", "FetchAnd", "FetchOr", "FetchXor", "Fence"]

// Atomic forms whose order is not named at the call: std.atomic's `AtomicInt` and `AtomicBool` (implicitly
// seq_cst) and std.raw's `Atomic[T]` (whose `*Ord` methods take a number), `Fence()` and `FenceOrd(<number>)`
// (`std.raw`). Order-named wrapper stubs state the order in their function name, so
// they take no order argument and are not atomic operations here.
const OrderlessTypes: [2]str = ["AtomicInt", "AtomicBool"]
const OrderlessRaw: [3]str = ["raw.Atomic[", "raw.Fence(", "raw.FenceOrd("]

// IsAtomicOpName returns true if `name` (or `name` without a trailing `32`) is in AtomicOpNames.
IsAtomicOpName(name: str): bool {
    base := if HasSuffix(name, "32") { name[0..name.Len() - 2] } else { name }
    return ListHas(AtomicOpNames[..], base)
}

// OrderAt returns the index into OrderConsts of the `atomic.<Order>` token starting at `pos`, or -1.
OrderAt(code: str, pos: int): int {
    bs := code.AsBytes()
    if pos > 0 && (IsIdentByte(bs[pos - 1]) || bs[pos - 1] == ByteDot) {
        return -1
    }
    name := IdentStartingAt(code, pos + 7)
    for k in 0..OrderConsts.Len() {
        if name == OrderConsts[k] {
            return k
        }
    }
    return -1
}

// NamesOrder returns true if a line of comment text `c` names order `k` as a word before its first `;` (18.7:
// `// release; pairs with the acquire in ...`), so the paired operation's order or a name like `TryAcquire` in
// the rest of the comment does not count.
NamesOrder(c: str, k: int): bool {
    var pos := 0
    for pos < c.Len() {
        end := LineEnd(c, pos)
        line := LineAt(c, pos, end)
        pos = end + 1
        semi := FindByteFrom(line, ByteSemi, 0)
        head := if semi >= 0 { line[0..semi] } else { line }
        if FindLowerWord(head, OrderWords[k]) >= 0 || FindLowerWord(head, OrderWordsUnspaced[k]) >= 0 {
            return true
        }
    }
    return false
}

// FindLowerWord returns the index of `w` (lower case) in `s` as a whole word, ignoring case; -1 if absent.
FindLowerWord(s: str, w: str): int {
    bs := s.AsBytes()
    wb := w.AsBytes()
    var i := 0
    for i + wb.Len() <= bs.Len() {
        var hit := (i == 0 || !IsIdentByte(bs[i - 1])) && (i + wb.Len() == bs.Len() || !IsIdentByte(bs[i + wb.Len()]))
        for j in 0..wb.Len() {
            if !hit {
                break
            }
            hit = ToLowerAscii(bs[i + j]) == wb[j]
        }
        if hit {
            return i
        }
        i += 1
    }
    return -1
}

// HasReasonAfterOrder returns true if `c` has words after its mention of order `k` (a relaxed access's reason).
HasReasonAfterOrder(c: str, k: int): bool {
    at := FindLowerWord(c, OrderWords[k])
    if at < 0 {
        return false
    }
    bs := c.AsBytes()
    for r in at + OrderWords[k].Len()..bs.Len() {
        if IsIdentStart(bs[r]) {
            return true
        }
    }
    return false
}

// OrderCommentProblem returns the ordering-comment violation for order `k` with preceding comment block
// is `c`, or "" if the comment satisfies 18.7.
OrderCommentProblem(c: str, k: int): str from c {
    if !NamesOrder(c, k) {
        return "CS17: atomic operation lacks a comment above it naming its order (18.7: `// release; pairs with the acquire in Flag.Seen`)"
    }
    if k == 0 || k == 5 {
        if !HasReasonAfterOrder(c, k) {
            return "CS17: relaxed or unordered atomic operation's comment gives no reason after the order"
        }
        return ""
    }
    if !ContainsLower(c, "pairs with") {
        return "CS17: atomic operation's comment names no operation it pairs with (`; pairs with the acquire in ...`)"
    }
    return ""
}

// CheckOrderLine checks the atomic operations and order-less atomic forms on one code line; `continues` is true
// when the line continues a call opened on an earlier line.
CheckOrderLine(
    a: &Arena into findings,
    sf: &SourceFile,
    ln: int,
    code: str,
    above: str,
    continues: bool,
    findings: mut List[Finding],
): OutOfMemory!void {
    // Every form below contains `tomic` except std.raw's fences: most lines are passed over by two plain scans.
    if FindSub(code, "tomic", 0) < 0 && FindSub(code, "raw.Fence", 0) < 0 {
        return
    }
    for t in OrderlessTypes {
        if ContainsWord(code, t) {
            try AddFinding(a, findings, "ordering-comments", sf.rel_path, ln, "CS17: order-less atomic type; use `atomic.Atomic[T]` and name the order at each call")
        }
    }
    for t in OrderlessRaw {
        if FindCodeSub(code, t, 0) >= 0 {
            try AddFinding(a, findings, "ordering-comments", sf.rel_path, ln, "CS17: std.raw atomic without a named order; use `atomic.Atomic[T]` and name the order at each call")
        }
    }
    var last_call := -1
    var pos := 0
    for {
        hit := FindCodeSub(code, "atomic.", pos)
        if hit < 0 {
            return
        }
        pos = hit + 7
        k := OrderAt(code, hit)
        if k < 0 {
            continue
        }
        paren := EnclosingParen(code, hit)
        // An order argument whose call opened on an earlier line: the callee and the comment above the call are
        // not on this line, so the call must keep its order on its own line to be checked.
        if paren < 0 && continues {
            try AddFinding(a, findings, "ordering-comments", sf.rel_path, ln, "CS17: an order argument on a continuation line; keep the atomic call's `(` and its order on one line, under its comment")
            continue
        }
        // A CAS's failure order shares its call with the success order, which the comment names.
        if paren < 0 || paren == last_call {
            continue
        }
        last_call = paren
        if !IsAtomicOpName(CalleeBefore(code, paren)) {
            continue
        }
        problem := OrderCommentProblem(above, k)
        if problem.Len() > 0 {
            try AddFinding(a, findings, "ordering-comments", sf.rel_path, ln, problem)
        }
    }
}

// Rule `ordering-comments`: one pass over the file's lines, tracking the comment block above each line.
CheckOrderingCommentsFile(a: &Arena into findings, sf: &SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    if sf.is_test {
        return
    }
    text := sf.text
    var pos := 0
    var ln := 0
    var top := TopDecl(depth: 0, header: 0, in_test: false)
    var open_parens := 0
    var above := CommentBlock(lo: -1, hi: -1)
    for pos < text.Len() {
        end := LineEnd(text, pos)
        line := LineAt(text, pos, end)
        line_pos := pos
        pos = end + 1
        ln += 1
        code := StripLineComment(line)
        trimmed := TrimSpace(code)
        if trimmed.Len() == 0 {
            above.Note(line, line_pos)
            continue
        }
        top.Enter(trimmed)
        block := above.Take(text)
        if !top.in_test {
            try CheckOrderLine(a, sf, ln, code, block, open_parens > 0, findings)
        }
        open_parens += CountParens(code)
        if open_parens < 0 {
            open_parens = 0
        }
        top.Leave(code)
    }
}
