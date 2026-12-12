// Why: Indexes `mk query sig --member --json` outputs by `(source_path, name)` for export checking.
// What: `ListedAnswer`, `NewExportsListingIndex`, `IndexExportListing`, and `ExportListingKey`.
// How: Extracts rendered signatures and capped doc lines from complete member listings so same-named exports in other modules cannot collide.

import std.json

struct ListedAnswer {
    sig: str
    has_doc: bool
}

NewExportsListingIndex(
    a: &Arena,
    layout: &WorkspaceLayout,
    listings: &SigListings,
    queried: &Set[str],
): OutOfMemory!Map[str, ListedAnswer] from a {
    var index := Map[str, ListedAnswer].New(a)
    members := layout.members.Items()
    for i in 0..members.Len() {
        member := &members[i]
        if !queried.Has(&member.name) {
            continue
        }
        run := listings.runs.Get(&member.name) else { continue }
        text := run.text else { continue }
        try IndexExportListing(a, member.dir, text, mut index)
    }
    return index
}

// IndexExportListing reads functions and other exported items from a complete listing.
IndexExportListing(a: &Arena into index, dir: str, text: str, index: mut Map[str, ListedAnswer]): OutOfMemory!void {
    doc := json.ParseDom(a, try DupStr(a, text)) else { return }
    if !IsCompleteListing(&doc) {
        return
    }
    for field in ["functions", "items"] {
        val := doc.Get(field) else { continue }
        match val {
            .Array(items) {
                vals := items.Items()
                for i in 0..vals.Len() {
                    entry := &vals[i]
                    if StrField(entry, "impl").Len() > 0 {
                        continue
                    }
                    exported := entry.Get("exported") else { continue }
                    match exported {
                        .Bool(b) { if !*b { continue } }
                        _ { continue }
                    }
                    name := StrField(entry, "name")
                    file := StrField(entry, "file")
                    sig := StrField(entry, "sig")
                    docs := entry.Get("doc") else { continue }
                    if name.Len() == 0 || file.Len() == 0 || sig.Len() == 0 {
                        continue
                    }
                    match docs {
                        .Array(items: lines) {
                            path := try JoinPath(a, dir, file)
                            key := try ExportListingKey(a, path, name)
                            try index.Set(key, ListedAnswer(sig: try DupStr(a, sig), has_doc: lines.Items().Len() > 0))
                        }
                        _ {}
                    }
                }
            }
            _ {}
        }
    }
}

// The source scanner keeps a receiver's type parameters; the listing names its method as Owner.Method
// Matches the compiler signature query key format (`path` + `name`).
ExportListingKey(a: &Arena, path: str, name: str): OutOfMemory!str from a {
    open := FindByteFrom(name, ByteLBracket, 0)
    if open >= 0 {
        close := FindByteFrom(name, ByteRBracket, open + 1)
        if close > open && close + 1 < name.Len() && name.AsBytes()[close + 1] == ByteDot {
            return try a.Fmt("{p}\n{owner}{method}", (p: path, owner: name[0..open], method: name[close + 1..name.Len()]))
        }
    }
    return try a.Fmt("{p}\n{n}", (p: path, n: name))
}
