// Why: Verifies that committed `engine/capi/octavian.h` matches `GenerateOctavianH`, C-form signature parity checks work, and `MK_VERSION` resolves a pinned `mk` binary.
// What: `RepoPath` and three `test` blocks covering committed `octavian.h` parity, `IsCFormType`/`VerifyMkQuerySigJson`, and `FindPinnedMkBinIn`.
// How: Locates repo files relative to the test working directory and tests both valid and rejected JSON signature payloads.

import std.fs

// RepoPath finds `rel` from the directory mk test runs in: the workspace root or a member below it.
RepoPath(a: &Arena, io: Io, rel: str): ?str from a {
    prefixes := ["", "../", "../../"]
    for p in prefixes {
        path := a.Fmt("{p}{r}", (p: p, r: rel)) else {
            return none
        }
        match fs.Stat(io, path) {
            ok(_) { return some(path) }
            err(_) {}
        }
    }
    return none
}

test "L-190: the committed engine/capi/octavian.h is oct_header's output for engine/capi/capi/api*.mk" (sys: &System) {
    api_path := RepoPath(sys.arena, sys.io, "engine/capi/capi/api.mk").Must()
    oct_h_path := RepoPath(sys.arena, sys.io, "engine/capi/octavian.h").Must()
    api_src := ReadApiSources(sys.arena, sys.io, api_path).Must()
    oct_h := fs.ReadText(sys.arena, sys.io, oct_h_path).Must()
    model := ParseApiMk(sys.arena, api_src).Must()
    Assert(model.exports.Len() >= 107)
    Assert(GenerateOctavianH(sys.arena, &model, true).Must() == oct_h)
}

test "K17: IsCFormType and VerifyMkQuerySigJson enforce C-form and 1-to-1 parity" (sys: &System) {
    Assert(IsCFormType("u8"))
    Assert(IsCFormType("i32"))
    Assert(IsCFormType("u64"))
    Assert(IsCFormType("uint"))
    Assert(IsCFormType("*u8"))
    Assert(IsCFormType("void"))
    Assert(!IsCFormType("str"))
    Assert(!IsCFormType("[]u8"))
    Assert(!IsCFormType("&Arena"))

    sample_api := "export extern OctAbiVersion(): u32 { return 1 }\nexport extern oct_demo(a: *u8, n: uint): i32 { return 0 }\n"
    model := ParseApiMk(sys.arena, sample_api).Must()
    good_json := "{\"functions\":[{\"name\":\"OctAbiVersion\",\"sig\":\"export extern OctAbiVersion(): u32\"},{\"name\":\"oct_demo\",\"sig\":\"export extern oct_demo(a: *u8, n: uint): i32\"},{\"name\":\"MkPanicHook\",\"sig\":\"export extern MkPanicHook(info: &PanicInfo)\"}]}"
    Assert(VerifyMkQuerySigJson(sys.arena, &model, good_json))

    // Non-C-form type `str` must be rejected.
    bad_type_json := "{\"functions\":[{\"name\":\"OctAbiVersion\",\"sig\":\"export extern OctAbiVersion(): u32\"},{\"name\":\"oct_demo\",\"sig\":\"export extern oct_demo(a: str, n: uint): i32\"}]}"
    Assert(!VerifyMkQuerySigJson(sys.arena, &model, bad_type_json))

    // Extra unexpected export must be rejected.
    extra_json := "{\"functions\":[{\"name\":\"OctAbiVersion\",\"sig\":\"export extern OctAbiVersion(): u32\"},{\"name\":\"oct_demo\",\"sig\":\"export extern oct_demo(a: *u8, n: uint): i32\"},{\"name\":\"oct_stray\",\"sig\":\"export extern oct_stray(): i32\"}]}"
    Assert(!VerifyMkQuerySigJson(sys.arena, &model, extra_json))
}

test "K17 [B-11]: FindPinnedMkBin resolves real MK_VERSION path: and commit:" (sys: &System) {
    ver_path := RepoPath(sys.arena, sys.io, "MK_VERSION").Must()
    prefix := ver_path[0..(ver_path.AsBytes().Len() - 10)]
    mk_bin := FindPinnedMkBinIn(sys.arena, sys.io, prefix)
    Assert(mk_bin.IsSome())
}
