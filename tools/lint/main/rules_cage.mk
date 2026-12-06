// Why: Enforces the `cage-arith` rule forbidding unchecked checked-arithmetic or failing `Cast` on words read from the pointer cage.
// What: `CageWordAccessors`, `CellWordReaders`, `CageModuleReadPrefixes`, `WrappingIntrinsics`, `CheckCageArithFile`, and expression helpers.
// How: Tracks locals initialized from cage/cell readers and reports checked arithmetic or failing `Cast` uses unless widened to `u64` or using wrapping intrinsics.

// Accessors that return a word read from a cage, called on any receiver: oct_heap.cage's cell-header loads, gc
// and aux fetch-ors and forwarding (which return the old byte), compare-and-swaps (which return the observed word
// as `value`), slot loads and byte reads; oct_heap.trusted's BlockTable cell loads, gc fetches and compare-and-swaps;
// `oct_object.cell` inline/overflow slots, and generic cage read names.
const CageWordAccessors: [37]str = [
    "LoadShapeId",
    "LoadShapeIdAcquire",
    "LoadAux8",
    "LoadAux16",
    "LoadGc",
    "LoadRef32",
    "LoadValueSlot",
    "FetchOrAux8",
    "FetchOrGc",
    "FetchOrGcRelease",
    "FetchAndGc",
    "ForwardCell",
    "CasAux16",
    "ReadObjectByte",
    "ReadDataByte",
    "CellLoadShapeId",
    "CellLoadGc",
    "CellLoadRef32",
    "CellLoadValue",
    "CellFetchOrGc",
    "CellFetchAndGc",
    "CellCasAux16",
    "CellCasU32",
    "LoadInlineSlot",
    "LoadOverflowSlot",
    "ReadCage",
    "ReadWord",
    "ReadU64",
    "ReadU32",
    "ReadI32",
    "ReadU16",
    "ReadU8",
    "ReadLen",
    "ReadHeader",
    "ReadShape",
    "ReadSlot",
    "ReadRef",
]

// oct_object.cell's free functions that return a cage word (engine/object/cell/cell.mk): header-field and overflow
// header reads, gc fetch-ors and forwarding (the old byte), the hash16 compare-and-swap and the identity hash. Other
// modules use some of these names for methods, so they count only as `cell.<Name>` calls, or unqualified, which is
// `oct_object.cell` reader functions (no other module declares free functions of these names).
const CellWordReaders: [14]str = [
    "ShapeId",
    "ElementsKind",
    "GcFlags",
    "Hash16",
    "ElementsRef",
    "OverflowRef",
    "OverflowHash",
    "OverflowCapacity",
    "SetGcFlags",
    "ClearGcFlags",
    "ForwardTo",
    "AssignHash16",
    "PrivateObjectIdentityHash",
    "PinnedObjectIdentityHash",
]

// Name prefixes of a `cage.`-qualified call that reads the cage (e.g. `cage.ReadU32(...)`).
const CageModuleReadPrefixes: [6]str = ["Read", "Load", "Decode", "Cell", "Get", "Peek"]

// Overflow-aware arithmetic intrinsics permitted on cage words.
const WrappingIntrinsics: [6]str = ["math.AddOverflow", "math.SubOverflow", "math.MulOverflow", "math.WrapI32", "math.WrapU32", "math.CastSat"]

// CallsCageAccessor returns true if `code` calls a cage-word accessor.
CallsCageAccessor(code: str): bool {
    var pos := 0
    for {
        c := NextCall(code, pos)
        if c.start < 0 {
            return false
        }
        if IsCageRead(code, c) {
            return true
        }
        pos = c.end
    }
}

// IsCageRead returns true if the call `c` on `code` reads a cage word: a CageWordAccessors name on any receiver,
// an `oct_object.cell` reader called as `cell.<Name>` or unqualified, or a `cage.<Prefix>` call.
IsCageRead(code: str, c: CallSpan): bool {
    name := code[c.start..c.end]
    if ListHas(CageWordAccessors[..], name) {
        return true
    }
    q := QualifierOf(code, c.start)
    if q == "cell" || c.start == 0 || code.AsBytes()[c.start - 1] != ByteDot {
        return ListHas(CellWordReaders[..], name)
    }
    if q == "cage" {
        for p in CageModuleReadPrefixes {
            if HasPrefix(name, p) {
                return true
            }
        }
    }
    return false
}

// IsWidenedCageRead returns true if the expression starts by widening to `u64`.
IsWidenedCageRead(rhs: str): bool {
    return HasPrefix(rhs, "Cast[u64](") || HasPrefix(rhs, "u64(")
}

// UsesWrappingIntrinsic returns true if `code` uses one of the overflow-aware intrinsics.
UsesWrappingIntrinsic(code: str): bool {
    for w in WrappingIntrinsics {
        if FindCodeSub(code, w, 0) >= 0 {
            return true
        }
    }
    return false
}

// HasFailingCastOn returns true if `code` holds `Cast[T](...)` with T other than u64 whose argument holds local
// `v`, or, if `v` is empty, reads a cage word (`Cast[int](i -% j)` beside a cage read on the line is not one).
HasFailingCastOn(code: str, v: str): bool {
    var pos := 0
    for {
        idx := FindCodeSub(code, "Cast[", pos)
        if idx < 0 {
            return false
        }
        rb := FindByteFrom(code, ByteRBracket, idx + 5)
        if rb < 0 {
            return false
        }
        pos = rb + 1
        if TrimSpace(code[idx + 5..rb]) == "u64" || rb + 2 >= code.Len() || code.AsBytes()[rb + 1] != ByteLParen {
            continue
        }
        arg := code[rb + 2..EnclosingCloseParen(code, rb + 1)]
        if (v.Len() == 0 && CallsCageAccessor(arg)) || (v.Len() > 0 && FindLocalWord(arg, v, 0) >= 0) {
            return true
        }
    }
}

// EnclosingCloseParen returns the index of the `)` matching the `(` at `open`, or code.Len().
EnclosingCloseParen(code: str, open: int): int {
    bs := code.AsBytes()
    var depth := 0
    for k in open..bs.Len() {
        if bs[k] == ByteLParen {
            depth += 1
        } else if bs[k] == ByteRParen {
            depth -= 1
            if depth == 0 {
                return k
            }
        }
    }
    return bs.Len()
}

// IsCheckedOpAt returns true if bs[i] is a checked `+`, `-` or `*` (not `+%`, `+=`'s wrapping kin, `->`).
IsCheckedOpAt(bs: []u8, i: int): bool {
    b := bs[i]
    if b != BytePlus && b != ByteMinus && b != ByteStar {
        return false
    }
    return !(i + 1 < bs.Len() && bs[i + 1] == BytePercent)
}

// HasCheckedArithOnVar returns true if `code` applies a checked `+`, `-`, `*` (or `+=`, `-=`, `*=` into another
// local) or a failing Cast to `v`, or to a member of it (a compare-and-swap's `r.value`).
HasCheckedArithOnVar(code: str, v: str): bool {
    if UsesWrappingIntrinsic(code) {
        return false
    }
    if HasFailingCastOn(code, v) {
        return true
    }
    bs := code.AsBytes()
    var pos := 0
    for {
        hit := FindLocalWord(code, v, pos)
        if hit < 0 {
            return false
        }
        pos = hit + 1
        var r := hit + v.Len()
        for r + 1 < bs.Len() && bs[r] == ByteDot && IsIdentStart(bs[r + 1]) {
            r += 1 + IdentStartingAt(code, r + 1).Len()
        }
        for r < bs.Len() && IsSpace(bs[r]) {
            r += 1
        }
        if r < bs.Len() && IsCheckedOpAt(bs, r) {
            return true
        }
        var l := hit - 1
        for l >= 0 && IsSpace(bs[l]) {
            l -= 1
        }
        if l >= 0 && (IsCheckedOpAt(bs, l) || (bs[l] == ByteEq && l > 0 && IsCheckedOpAt(bs, l - 1))) {
            return true
        }
    }
}

// HasCheckedOpOutsideCalls returns true if `expr` holds a checked `+`, `-` or `*` outside any call's arguments.
HasCheckedOpOutsideCalls(expr: str): bool {
    if UsesWrappingIntrinsic(expr) {
        return false
    }
    bs := expr.AsBytes()
    var pdepth := 0
    for i in 0..bs.Len() {
        b := bs[i]
        if b == ByteLParen {
            pdepth += 1
        } else if b == ByteRParen {
            pdepth -= 1
        } else if pdepth == 0 && IsCheckedOpAt(bs, i) {
            return true
        }
    }
    return false
}

// CageArithLine checks one body line against the function's cage-word locals and records a new one.
CageArithLine(
    a: &Arena into findings,
    sf: &SourceFile,
    ln: int,
    code: str into cage_vars,
    cage_vars: mut List[str],
    findings: mut List[Finding],
): OutOfMemory!void {
    for cv in cage_vars.Items() {
        if HasCheckedArithOnVar(code, cv) {
            msg := try a.Fmt("CS20/SX6: checked arithmetic or failing Cast on cage word `{v}`; widen with `Cast[u64]` or use wrapping/overflow ops", (v: cv))
            try AddFinding(a, findings, "cage-arith", sf.rel_path, ln, msg)
        }
    }
    asg := SplitAssign(code)
    if asg.target.Len() == 0 {
        if CallsCageAccessor(code) && (HasCheckedOpOutsideCalls(code) || HasFailingCastOn(code, "")) {
            try AddFinding(a, findings, "cage-arith", sf.rel_path, ln, "CS20/SX6: checked arithmetic or failing Cast on cage word")
        }
        return
    }
    if !CallsCageAccessor(asg.rhs) || IsWidenedCageRead(asg.rhs) {
        return
    }
    if HasFailingCastOn(asg.rhs, "") {
        try AddFinding(a, findings, "cage-arith", sf.rel_path, ln, "CS20/SX6: failing Cast on cage word")
    } else if HasCheckedOpOutsideCalls(asg.rhs) {
        try AddFinding(a, findings, "cage-arith", sf.rel_path, ln, "CS20/SX6: checked arithmetic on cage word")
    }
    if !ListHas(cage_vars.Items(), asg.target) {
        try cage_vars.Push(asg.target)
    }
}

// Rule `cage-arith`: forbids checked arithmetic or failing Cast on a cage word in the
// function that reads it.
CheckCageArithFile(a: &Arena into findings, sf: &SourceFile, findings: mut List[Finding]): OutOfMemory!void *sf into a {
    if sf.is_test {
        return
    }
    text := sf.text
    var cage_vars := List[str].New(a)
    var pos := 0
    var ln := 0
    var top := TopDecl(depth: 0, header: 0, in_test: false)
    for pos < text.Len() {
        end := LineEnd(text, pos)
        code := TrimSpace(StripLineComment(LineAt(text, pos, end)))
        pos = end + 1
        ln += 1
        if top.depth == 0 {
            cage_vars.Clear()
        }
        top.Enter(code)
        if !top.in_test && top.depth > 0 {
            try CageArithLine(a, sf, ln, code, mut cage_vars, findings)
        }
        top.Leave(code)
    }
}
