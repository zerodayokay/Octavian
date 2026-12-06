// Why: Parses `tests/xeng/known.txt` and computes SHA-256 `ProgramId` keys so known peer-engine bugs are not refiled as Octavian mismatches.
// What: `Known`, `BadKnown`, `ProgramId`, `ParseKnown`, and `FindKnown`.
// How: Hashes reduced program bytes into 64 lowercase hex digits and parses `id | clause | note` rows while rejecting invalid SHA-256 ids or empty ECMA-262 clause citations.

import std.encoding
import std.hash

/// One known peer bug.
export plain view struct Known {
    /// ProgramId of the reduced program.
    export id: str
    /// The clause that shows Octavian's result correct.
    export clause: str
    /// What the peers do instead.
    export note: str
}

/// A known.txt row that does not parse; `line` is 1-based.
export error BadKnown(line: int)

/// ProgramId names a program by the SHA-256 of its bytes, in lowercase hex.
/// O(program); allocates the 64 characters in a.
export ProgramId(a: &Arena, program: []u8): OutOfMemory!str from a {
    digest := hash.Sha256(program)
    return try encoding.HexEncode(a, digest[..])
}

/// ParseKnown reads known.txt. Fails with BadKnown on a row without three
/// fields, or with an id that is not 64 hex digits or an empty clause.
/// O(text); allocates the rows in a.
export ParseKnown(a: &Arena, text: str): BadKnown|OutOfMemory![]Known from a {
    var rows := List[Known].New(a)
    var line_no := 0
    for raw in text.Lines() {
        line_no += 1
        line := raw.Trim()
        if line.Len() == 0 || line.StartsWith("#") {
            continue
        }
        (before: id, after: rest) := line.SplitOnce("|") else {
            fail BadKnown(line: line_no)
        }
        (before: clause, after: note) := rest.SplitOnce("|") else {
            fail BadKnown(line: line_no)
        }
        k := Known(id: id.Trim(), clause: clause.Trim(), note: note.Trim())
        if !IsHexId(k.id) || k.clause.Len() == 0 {
            fail BadKnown(line: line_no)
        }
        try rows.Push(Known(id: try a.Dup(k.id), clause: try a.Dup(k.clause), note: try a.Dup(k.note)))
    }
    return rows.Done()[..]
}

// IsHexId: 64 lowercase hex digits, ProgramId's form.
IsHexId(s: str): bool {
    if s.Len() != 64 {
        return false
    }
    for b in s.AsBytes() {
        ok := match b {
            0x30..0x3A | 0x61..0x67 { true }
            _ { false }
        }
        if !ok {
            return false
        }
    }
    return true
}

/// FindKnown returns the row whose id is `id`, or none. O(rows); allocates nothing.
export FindKnown(known: []Known, id: str): ?Known from known {
    for k in known {
        if k.id == id {
            return some(k)
        }
    }
    return none
}
