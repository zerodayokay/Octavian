// Why: Verifies `ParseApiMk`, `GenerateOctavianH`, `ComparePrototypes`, and `CheckHeaders` across valid, stale, and mismatched C header inputs.
// What: Four `test` blocks covering conditional `oct_mk_start` macros, bidirectional C prototype width checks, `clang` `_Static_assert` validation, and `c-sig`/`c-inline` parsing.
// How: Synthesizes temporary `api.mk`, `octavianjs.h`, and `octavian.h` files and runs `ResolveClang`/`CheckHeaders` on both passing and planted-failure cases.

import std.fs

test "oct_header parses api.mk and emits conditional mk_start macros (L-169, L-170)" (sys: &System) {
    sample_api := "export const OctOk: i32 = 0\nexport const OctOutOfMemory: i32 = 4\n/// c: #define OCT_ABI_VERSION (1)\n/// c: typedef int32_t oct_status;\n/// c: typedef uint64_t oct_value;\nexport extern OctAbiVersion(): u32 {\n    return 1\n}\nexport extern MkPanicHook(info: &runtime.PanicInfo) {\n    _ = info\n}\nexport extern oct_engine_main(ctx: *u8): i32 {\n    return 0\n}\n"

    model := ParseApiMk(sys.arena, sample_api).Must()
    Assert(model.consts.Len() == 2)
    Assert(model.consts[0].name == "OCT_OK")
    Assert(model.consts[1].name == "OCT_OUT_OF_MEMORY")
    Assert(model.c_lines.Len() == 3)
    // MkPanicHook and oct_engine_main are excluded from public octavian.h.
    Assert(model.exports.Len() == 1)
    Assert(model.exports[0].name == "OctAbiVersion")
    Assert(model.exports[0].ret_width == 4)

    // With octavianjs_mk_start declared in octavianjs.h -> macros emitted.
    with_start := GenerateOctavianH(sys.arena, &model, true).Must()
    Assert(Contains(with_start, "#define OCT_ABI_VERSION (1)"))
    Assert(Contains(with_start, "#define OCT_OK (0)"))
    Assert(Contains(with_start, "#define OCT_OUT_OF_MEMORY (4)"))
    Assert(Contains(with_start, "typedef int32_t oct_status;"))
    Assert(Contains(with_start, "uint32_t OctAbiVersion(void);"))
    Assert(Contains(with_start, "#define oct_mk_start(opts)"))
    Assert(Contains(with_start, "#define oct_mk_stop()"))
    Assert(!Contains(with_start, "MkPanicHook"))
    Assert(!Contains(with_start, "oct_engine_main"))

    // Without octavianjs_mk_start in octavianjs.h -> macros omitted.
    without_start := GenerateOctavianH(sys.arena, &model, false).Must()
    Assert(!Contains(without_start, "oct_mk_start"))
    Assert(!Contains(without_start, "oct_mk_stop"))
}

test "oct_header compares prototype argument widths bidirectionally against octavianjs.h" (sys: &System) {
    // Verify CTypeWidth handles named C parameters and pointer forms accurately.
    Assert(CTypeWidth("void") == 0)
    Assert(CTypeWidth("bool flag") == 1)
    Assert(CTypeWidth("uint8_t b") == 1)
    Assert(CTypeWidth("int16_t s") == 2)
    Assert(CTypeWidth("float f") == 4)
    Assert(CTypeWidth("int32_t uint64_t_val") == 4)
    Assert(CTypeWidth("double d") == 8)
    Assert(CTypeWidth("size_t len") == 8)
    Assert(CTypeWidth("const uint32_t *ptr") == 8)
    Assert(CTypeWidth("UnknownStruct x") == -1)

    sample_api := "export extern OctAbiVersion(): u32 {\n    return 1\n}\nexport extern oct_eval_stub(a: *u8, len: u64, flag: bool, ratio: f32): i32 {\n    return 0\n}\n"
    model := ParseApiMk(sys.arena, sample_api).Must()

    good_mk := "int32_t octavianjs_mk_start(const OctavianjsMkOptions *options);\nint32_t octavianjs_mk_stop(void);\nuint32_t OctAbiVersion(void);\nint32_t oct_eval_stub(const uint8_t *a, uint64_t len, bool flag, float ratio);\nvoid MkPanicHook(const PanicInfo *info);\n"
    good_protos := ParseMkHeaderProtos(sys.arena, good_mk).Must()
    Assert(ComparePrototypes(&model, &good_protos))

    // Planted width mismatch: u32 instead of u64 on param 2.
    bad_mk := "uint32_t OctAbiVersion(void);\nint32_t oct_eval_stub(const uint8_t *a, uint32_t len, bool flag, float ratio);\n"
    bad_protos := ParseMkHeaderProtos(sys.arena, bad_mk).Must()
    Assert(!ComparePrototypes(&model, &bad_protos))

    // Planted unexpected public export in octavianjs.h absent from api.mk.
    extra_mk := "uint32_t OctAbiVersion(void);\nint32_t oct_eval_stub(const uint8_t *a, uint64_t len, bool flag, float ratio);\nuint32_t UnexpectedExtra(void);\n"
    extra_protos := ParseMkHeaderProtos(sys.arena, extra_mk).Must()
    Assert(!ComparePrototypes(&model, &extra_protos))
}

test "oct_header CheckHeaders runs clang -Wall -Werror on standalone octavian.h and octavianjs.h" (sys: &System) {
    tmp_root := fs.TempDir(sys.arena, sys.io).Must()
    scratch := sys.arena.Fmt("{t}/oct_header_e2e_test", (t: tmp_root)).Must()
    fs.RemoveAll(sys.io, scratch) else {}
    fs.MakeDirAll(sys.io, scratch).Must()
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }

    api_path := sys.arena.Fmt("{d}/api.mk", (d: scratch)).Must()
    mk_h_path := sys.arena.Fmt("{d}/octavianjs.h", (d: scratch)).Must()
    oct_h_path := sys.arena.Fmt("{d}/octavian.h", (d: scratch)).Must()

    api_src := "export const OctOk: i32 = 0\n/// c: #define OCT_ABI_VERSION (1)\n/// c: typedef int32_t oct_status;\n/// c: typedef uint64_t oct_value;\nexport extern OctAbiVersion(): u32 {\n    return 1\n}\n"
    mk_h_src := "#ifndef MK_OCTAVIAN_H\n#define MK_OCTAVIAN_H\n#include <stdint.h>\n#include <stddef.h>\n#include <stdbool.h>\ntypedef struct OctavianjsMkOptions { uint32_t carriers; uint64_t stack_reserve; } OctavianjsMkOptions;\nint32_t octavianjs_mk_start(const OctavianjsMkOptions *options);\nint32_t octavianjs_mk_stop(void);\nuint32_t OctAbiVersion(void);\n#endif\n"

    fs.WriteAll(sys.io, api_path, api_src.AsBytes()).Must()
    fs.WriteAll(sys.io, mk_h_path, mk_h_src.AsBytes()).Must()

    model := ParseApiMk(sys.arena, api_src).Must()
    oct_h_src := GenerateOctavianH(sys.arena, &model, HasMkStartDecl(mk_h_src)).Must()
    fs.WriteAll(sys.io, oct_h_path, oct_h_src.AsBytes()).Must()

    clang := ResolveClang(sys, "").Must()
    CheckHeaders(sys.arena, sys.io, api_path, oct_h_path, mk_h_path, clang).Must()

    // CheckHeaders succeeds when octavianjs.h omits octavianjs_mk_start.
    mk_no_start := "#ifndef MK_OCTAVIAN_H\n#define MK_OCTAVIAN_H\n#include <stdint.h>\n#include <stddef.h>\n#include <stdbool.h>\nuint32_t OctAbiVersion(void);\n#endif\n"
    fs.WriteAll(sys.io, mk_h_path, mk_no_start.AsBytes()).Must()
    oct_no_start := GenerateOctavianH(sys.arena, &model, HasMkStartDecl(mk_no_start)).Must()
    fs.WriteAll(sys.io, oct_h_path, oct_no_start.AsBytes()).Must()
    CheckHeaders(sys.arena, sys.io, api_path, oct_h_path, mk_h_path, clang).Must()

    // Restore hosted-start headers and check planted struct layout mismatch fails _Static_assert.
    bad_struct_mk := "#ifndef MK_OCTAVIAN_H\n#define MK_OCTAVIAN_H\n#include <stdint.h>\n#include <stddef.h>\n#include <stdbool.h>\ntypedef struct OctavianjsMkOptions { uint64_t carriers; uint64_t stack_reserve; } OctavianjsMkOptions;\nint32_t octavianjs_mk_start(const OctavianjsMkOptions *options);\nint32_t octavianjs_mk_stop(void);\nuint32_t OctAbiVersion(void);\n#endif\n"
    fs.WriteAll(sys.io, mk_h_path, bad_struct_mk.AsBytes()).Must()
    fs.WriteAll(sys.io, oct_h_path, oct_h_src.AsBytes()).Must()
    var saw_struct_fail := false
    CheckHeaders(sys.arena, sys.io, api_path, oct_h_path, mk_h_path, clang) else e {
        match e {
            CheckFailed { saw_struct_fail = true }
            _ {}
        }
    }
    Assert(saw_struct_fail)

    // Stale octavian.h is detected.
    fs.WriteAll(sys.io, mk_h_path, mk_h_src.AsBytes()).Must()
    fs.WriteAll(sys.io, oct_h_path, "/* stale */\n".AsBytes()).Must()
    var saw_stale := false
    CheckHeaders(sys.arena, sys.io, api_path, oct_h_path, mk_h_path, clang) else e {
        match e {
            HeaderStale { saw_stale = true }
            _ {}
        }
    }
    Assert(saw_stale)
}

test "oct_header supports c-sig, c-inline, and multi-line export extern signatures" (sys: &System) {
    sample_api := "/// c: typedef struct oct_agent oct_agent;\n/// c: typedef int32_t oct_status;\n/// c: typedef uint64_t oct_value;\n/// c-inline: static inline oct_value oct_id(oct_value v) { return v; }\n/// c-sig: oct_status(oct_agent *agent, const char *name, size_t len, oct_value *out)\nexport extern oct_multi(\n    agent: *u8,\n    name: *u8,\n    len: u64,\n    out: *u64\n): i32 {\n    return 0\n}\n"

    model := ParseApiMk(sys.arena, sample_api).Must()
    Assert(model.exports.Len() == 1)
    Assert(model.exports[0].name == "oct_multi")
    Assert(model.exports[0].ret_c == "oct_status")
    Assert(model.exports[0].params.Len() == 4)
    Assert(model.exports[0].params[0].c_type == "oct_agent *")
    Assert(model.exports[0].params[0].mk_c_type == "void *")
    Assert(model.c_inline_lines.Len() == 1)

    hdr := GenerateOctavianH(sys.arena, &model, false).Must()
    Assert(Contains(hdr, "oct_status oct_multi(oct_agent *agent, const char *name, size_t len, oct_value *out);"))
    Assert(Contains(hdr, "static inline oct_value oct_id(oct_value v) { return v; }"))
    Assert(!Contains(hdr, "void *agent"))

    mk_protos := ParseMkHeaderProtos(sys.arena, "int32_t oct_multi(void *agent, void *name, uint64_t len, void *out);\n").Must()
    Assert(ComparePrototypes(&model, &mk_protos))
}
