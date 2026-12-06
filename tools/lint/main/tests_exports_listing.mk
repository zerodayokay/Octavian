// Why: Tests `exports` rule parity between `mk query sig --member --json` listings and per-item `mk query sig` responses.
// What: `HaloText`, `CageText`, `RootText`, `HeapListing`, per-item JSON fixtures, `SameFindings`, `ListedOnly`, and five `test` blocks.
// How: Verifies identical `exports` findings and raw perimeter export sets, doc-line truncation at 800 bytes, generic receiver matching, and incomplete-listing handling.

// The fixtures' files: a non-perimeter halo with a raw export and an undocumented one, a perimeter cage with a raw
// export, and a member-root file.
const HaloText: str = "/// Doc.\nexport Leak(p: *u8): raw.Ptr { Panic(\"x\") }\nexport NoDoc(): int { return 1 }\n/// Word.\nexport type Word = *u8\n"
const CageText: str = "/// Raw helper.\nexport RawAddr(): *u8 { Panic(\"x\") }\n"
const RootText: str = "/// Doc.\nexport Leak(p: int) {}\n"

// Sample member listing fixture matching `mk query sig --member --json`.
const HeapListing: str = "{\"version\":1,\"query\":\"sig\",\"member\":\"oct_heap\",\"complete\":true,\"missing\":[],\"functions\":[{\"name\":\"RawAddr\",\"file\":\"cage/cage.mk\",\"sig\":\"export RawAddr(): *u8\",\"doc\":[\"/// Raw helper.\"],\"exported\":true},{\"name\":\"Leak\",\"file\":\"halo/halo.mk\",\"sig\":\"export Leak(p: *u8): raw.Ptr\",\"doc\":[\"/// Doc.\"],\"exported\":true},{\"name\":\"NoDoc\",\"file\":\"halo/halo.mk\",\"sig\":\"export NoDoc(): int\",\"doc\":[],\"exported\":true},{\"name\":\"Leak\",\"file\":\"top.mk\",\"sig\":\"export Leak(p: int)\",\"doc\":[\"/// Doc.\"],\"exported\":true},{\"name\":\"Box.Len\",\"file\":\"halo/halo.mk\",\"sig\":\"Box.Len(&self): int\",\"doc\":[],\"impl\":\"Sized\",\"exported\":true}],\"items\":[{\"name\":\"Word\",\"file\":\"halo/halo.mk\",\"sig\":\"export type Word = *u8  (module halo)\",\"doc\":[\"/// Word.\"],\"exported\":true}]}"

// Sample per-item query responses for the same declarations.
const LeakAnswer: str = "{\"query\":\"sig\",\"subject\":\"halo.Leak\",\"found\":true,\"answer\":[\"export Leak(p: *u8): raw.Ptr\",\"module halo\",\"/// Doc.\"],\"truncated\":0}"
const NoDocAnswer: str = "{\"query\":\"sig\",\"subject\":\"halo.NoDoc\",\"found\":true,\"answer\":[\"export NoDoc(): int\",\"    requires true\",\"module halo\"],\"truncated\":0}"
const RawAddrAnswer: str = "{\"query\":\"sig\",\"subject\":\"cage.RawAddr\",\"found\":true,\"answer\":[\"export RawAddr(): *u8\",\"module cage\",\"/// Raw helper.\"],\"truncated\":0}"

const WordAnswer: str = "{\"query\":\"sig\",\"subject\":\"halo.Word\",\"found\":true,\"answer\":[\"export type Word = *u8  (module halo)\",\"/// Word.\"],\"truncated\":0}"
const RootAnswer: str = "{\"query\":\"sig\",\"subject\":\"main.Leak\",\"found\":true,\"answer\":[\"export Leak(p: int)\",\"module main\",\"/// Doc.\"],\"truncated\":0}"

// NewAcc returns an empty exports accumulator.
NewAcc(a: &Arena): ExportsAcc from a {
    return ExportsAcc(raw_perim_exports: List[RawPerimExport].New(a), query_items: List[ExportQueryItem].New(a), findings: List[Finding].New(a))
}

// HeapListings returns the runs of a oct_lint run whose oct_heap listing is `text`.
HeapListings(a: &Arena, text: str into a): OutOfMemory!SigListings from a {
    var runs := Map[str, ListingRun].New(a)
    try runs.Set("oct_heap", ListingRun(text: some(text), failure: none))
    return SigListings(runs: runs)
}

// SameFindings returns true if two accumulators hold the same findings and raw perimeter exports, in order.
SameFindings(x: &ExportsAcc, y: &ExportsAcc): bool {
    xf := x.findings.Items()
    yf := y.findings.Items()
    if xf.Len() != yf.Len() || x.raw_perim_exports.Len() != y.raw_perim_exports.Len() {
        return false
    }
    for i in 0..xf.Len() {
        if xf[i].rule != yf[i].rule || xf[i].file != yf[i].file || xf[i].line != yf[i].line || xf[i].message != yf[i].message {
            return false
        }
    }
    for i in 0..x.raw_perim_exports.Len() {
        p := &x.raw_perim_exports[i]
        q := &y.raw_perim_exports[i]
        if p.member != q.member || p.norm_mod != q.norm_mod || p.item != q.item {
            return false
        }
    }
    return true
}

// ListedOnly checks every query item of `files` (CheckExportsFile's) from listing `text` into a fresh accumulator; an
// item the listing leaves to its own query fails the test.
ListedOnly(sys: &System, layout: &WorkspaceLayout, files: []SourceFile, text: str into sys): ExportsAcc from sys {
    a := sys.arena
    var scan := NewAcc(a)
    for sf in files {
        CheckExportsFile(a, &sf, mut scan).Must()
    }
    listings := HeapListings(a, text).Must()
    var queried := Set[str].New(a)
    _ = queried.Add("oct_heap").Must()
    index := NewExportsListingIndex(a, layout, &listings, &queried).Must()
    var out := NewAcc(a)
    for q in scan.query_items.Items() {
        key := ExportListingKey(a, q.rel_path, q.item).Must()
        ans := index.Get(&key) else { Panic("the listing leaves a fixture item to its own query") }
        CheckExportAnswer(a, &q, ans.sig, ans.has_doc, mut out).Must()
    }
    return out
}

test "exports from a listing: the same findings and raw perimeter exports as each item's own answer" (sys: &System) {
    a := sys.arena
    layout := MakeTestLayout(a).Must()
    halo := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, HaloText)
    cage := MakeSrc("oct_heap", "cage", "engine/heap/cage/cage.mk", "cage.mk", false, true, CageText)
    top := MakeSrc("oct_heap", ".", "engine/heap/top.mk", "top.mk", false, false, RootText)
    files := [halo, cage, top]

    // The per-item path: each item's answer, by subject.
    var scan := NewAcc(a)
    for sf in files {
        CheckExportsFile(a, &sf, mut scan).Must()
    }
    Assert(scan.query_items.Len() == 5)
    var per_item := NewAcc(a)
    for q in scan.query_items.Items() {
        subj := ExportSubject(a, &q).Must()
        answer := match subj {
            "halo.Leak" { LeakAnswer }
            "halo.NoDoc" { NoDocAnswer }
            "halo.Word" { WordAnswer }
            "Leak" { RootAnswer }
            _ { RawAddrAnswer }
        }
        CheckExportSigJson(a, &q, answer, mut per_item).Must()
    }
    // Raw-pointer findings on halo.Leak and Word, missing doc on NoDoc, and RawAddr tracked as a raw perimeter export.
    Assert(per_item.findings.Len() == 3 && per_item.raw_perim_exports.Len() == 1)

    listed := ListedOnly(sys, &layout, files[..], HeapListing)
    Assert(SameFindings(&per_item, &listed))
}

test "exports from a listing: a doc line past the answer's 800 bytes is cut, as `sig` cuts it" (sys: &System) {
    a := sys.arena
    layout := MakeTestLayout(a).Must()
    // A parameter name long enough that the signature, its newline and `module halo` leave no room for `/// Doc.`.
    var name := a.Slice[u8](780).Must()
    for i in 0..name.Len() {
        name[i] = 112
    }
    p := str.From(name[0..name.Len()]).Must()
    text := a.Fmt("/// Doc.\nexport Long({p}: int) {{}}\n", (p: p)).Must()
    sig := a.Fmt("export Long({p}: int)", (p: p)).Must()
    listing := a.Fmt("{{\"version\":1,\"query\":\"sig\",\"member\":\"oct_heap\",\"complete\":true,\"missing\":[],\"functions\":[{{\"name\":\"Long\",\"file\":\"halo/halo.mk\",\"sig\":\"{s}\",\"exported\":true,\"doc\":[],\"truncated\":1}}],\"items\":[]}}", (s: sig)).Must()
    answer := a.Fmt("{{\"query\":\"sig\",\"subject\":\"halo.Long\",\"found\":true,\"answer\":[\"{s}\",\"module halo\"],\"truncated\":1}}", (s: sig)).Must()
    halo := MakeSrc("oct_heap", "halo", "engine/heap/halo/halo.mk", "halo.mk", false, false, text)
    files := [halo]

    var scan := NewAcc(a)
    CheckExportsFile(a, &halo, mut scan).Must()
    var per_item := NewAcc(a)
    q := &scan.query_items[0]
    CheckExportSigJson(a, q, answer, mut per_item).Must()
    Assert(per_item.findings.Len() == 1 && per_item.findings[0].message.Has("CS40"))

    listed := ListedOnly(sys, &layout, files[..], listing)
    Assert(SameFindings(&per_item, &listed))
}

test "exports from a listing: a generic receiver uses the listed name and keeps its spelling in findings" (sys: &System) {
    a := sys.arena
    layout := MakeTestLayout(a).Must()
    text := "/// Returns the pointer.\nexport Table[K, V].Get(&self): *u8 { Panic(\"x\") }\n"
    file := MakeSrc("oct_heap", "halo", "engine/heap/halo/table.mk", "table.mk", false, true, text)
    listing := "{\"version\":1,\"query\":\"sig\",\"member\":\"oct_heap\",\"complete\":true,\"functions\":[{\"name\":\"Table.Get\",\"file\":\"halo/table.mk\",\"sig\":\"export Table.Get(&self): *u8\",\"exported\":true,\"doc\":[\"/// Returns the pointer.\"]}],\"items\":[]}"
    out := ListedOnly(sys, &layout, [file][..], listing)
    Assert(out.findings.Len() == 0 && out.raw_perim_exports.Len() == 1)
    Assert(out.raw_perim_exports[0].item == "Table[K, V].Get")
}

test "exports from a listing: an incomplete listing or a declaration in a different file gives no answer" (sys: &System) {
    a := sys.arena
    layout := MakeTestLayout(a).Must()
    var queried := Set[str].New(a)
    _ = queried.Add("oct_heap").Must()
    listings := HeapListings(a, HeapListing).Must()
    index := NewExportsListingIndex(a, &layout, &listings, &queried).Must()
    wrong_file := ExportListingKey(a, "engine/heap/other/other.mk", "Leak").Must()
    Assert(index.Get(&wrong_file).IsNone())
    impl_method := ExportListingKey(a, "engine/heap/halo/halo.mk", "Box.Len").Must()
    Assert(index.Get(&impl_method).IsNone())

    partial := HeapListings(a, "{\"version\":1,\"query\":\"sig\",\"member\":\"oct_heap\",\"complete\":false,\"missing\":[\"F\"],\"functions\":[]}").Must()
    incomplete := NewExportsListingIndex(a, &layout, &partial, &queried).Must()
    key := ExportListingKey(a, "engine/heap/halo/halo.mk", "Leak").Must()
    Assert(incomplete.Get(&key).IsNone())
}

test "exports: a generic owner's method subject is never found, a plain one may be" (sys: &System) {
    Assert(NeverFoundSubject("coll.OrderedTable[K, V, S].Set"))
    Assert(!NeverFoundSubject("halo.Leak"))
    Assert(!NeverFoundSubject("trusted.ConcurrentTable.Get"))
}
