/* abitest.c: the C ABI conformance program of K16 & O14 (06-embedding.md 5.1; L-190, L-322, L-331, L3-51, L3-57).
   Runs in all three modes:
   1. In-process via oct_tool_abitest.cdrive (with oct_checking moving-GC stress hooks)
   2. Standalone freestanding C11 host linked dynamically against octavianjs.dll (`octavianjs.lib`)
   3. Standalone freestanding C11 host linked statically (`-DOCT_STATIC`) against `octavianjs_static.lib`
   Exercises the generated C11 interface and runtime entry points. */

#include "abitest_common.h"
#include "abitest_values.h"
#include "abitest_objects.h"
#include "abitest_buffers_async.h"
#include "abitest_host.h"

int32_t abitest_fail_line(int32_t idx) {
    if (idx < 0 || idx >= g_fail_count || idx >= 128) {
        return 0;
    }
    return g_fail_lines[idx];
}

/* =========================================================================
   1. Inline Value Constructors, Readers & ABI Version (K7, K15)
   ========================================================================= */

static void test_abi_and_inline_values(int32_t *failures) {
    check(failures, OctAbiVersion() == OCT_ABI_VERSION);

    double d = 0.0;
    bool b = false;

    oct_value vu = oct_value_undefined();
    oct_value vn = oct_value_null();
    oct_value vt = oct_value_bool(true);
    oct_value vf = oct_value_bool(false);
    oct_value vi0 = oct_value_int32(0);
    oct_value vin = oct_value_int32(-123456);
    oct_value vim = oct_value_int32(INT32_MIN);
    oct_value vd = oct_value_double(3.25);
    oct_value vnan = oct_value_double(oct_make_nan());

    check(failures, oct_value_get_bool(vt, &b) == OCT_OK && b == true);
    check(failures, oct_value_get_bool(vf, &b) == OCT_OK && b == false);
    check(failures, oct_value_get_bool(vu, &b) == OCT_INVALID_ARGUMENT);
    check(failures, oct_value_get_bool(vi0, &b) == OCT_INVALID_ARGUMENT);
    check(failures, oct_value_get_bool(vt, NULL) == OCT_INVALID_ARGUMENT);

    check(failures, oct_value_get_double(vd, &d) == OCT_OK && d == 3.25);
    check(failures, oct_value_get_double(vi0, &d) == OCT_OK && d == 0.0);
    check(failures, oct_value_get_double(vin, &d) == OCT_OK && d == -123456.0);
    check(failures, oct_value_get_double(vim, &d) == OCT_OK && d == (double)INT32_MIN);
    check(failures, oct_value_get_double(vnan, &d) == OCT_OK && (d != d));
    check(failures, oct_value_get_double(vn, &d) == OCT_INVALID_ARGUMENT);
    check(failures, oct_value_get_double(vt, &d) == OCT_INVALID_ARGUMENT);
    check(failures, oct_value_get_double(vd, NULL) == OCT_INVALID_ARGUMENT);
}

/* =========================================================================
   2. Struct Size Versioning (K2) & Engine/Cluster/Agent Options (K15)
   ========================================================================= */

typedef struct {
    int32_t failures;
} noop_ctx;

static oct_status noop_run(void *ctx, oct_agent *a) {
    (void)ctx;
    (void)a;
    return OCT_OK;
}

static void test_struct_sizes_and_options(int32_t *failures) {
    oct_engine *e = NULL;
    check(failures, oct_engine_new(NULL, &e) == OCT_INVALID_ARGUMENT);

    oct_engine_options eo = { .size = 0, .abi_version = OCT_ABI_VERSION };
    check(failures, oct_engine_new(&eo, &e) == OCT_INVALID_ARGUMENT);
    eo.size = 3;
    check(failures, oct_engine_new(&eo, &e) == OCT_INVALID_ARGUMENT);
    eo.size = (uint32_t)sizeof(eo) + 8;
    check(failures, oct_engine_new(&eo, &e) == OCT_VERSION);

    /* Bad abi_version -> OCT_VERSION */
    eo.size = (uint32_t)sizeof(eo);
    eo.abi_version = 0;
    check(failures, oct_engine_new(&eo, &e) == OCT_VERSION);
    eo.abi_version = (2U << 16) | 1U;
    check(failures, oct_engine_new(&eo, &e) == OCT_VERSION);
    eo.abi_version = OCT_ABI_VERSION;
    check(failures, oct_engine_new(&eo, NULL) == OCT_INVALID_ARGUMENT);

    /* Never infer the ABI from a truncated record. */
    eo.size = 4;
    check(failures, oct_engine_new(&eo, &e) == OCT_INVALID_ARGUMENT);
    eo.size = sizeof(eo);
    eo.abi_version = 1;
    check(failures, oct_engine_new(&eo, &e) == OCT_VERSION);
    eo.abi_version = OCT_ABI_VERSION;
    check(failures, oct_engine_new(&eo, &e) == OCT_OK && e != NULL);
    /* Second concurrent engine -> OCT_UNSUPPORTED. */
    oct_engine *e2 = NULL;
    oct_engine_options eo2 = { .size = sizeof(eo2), .abi_version = OCT_ABI_VERSION };
    check(failures, oct_engine_new(&eo2, &e2) == OCT_UNSUPPORTED);
    check(failures, oct_engine_free(e) == OCT_OK);
    check(failures, oct_engine_free(e) == OCT_CLOSED);

    eo.size = 8;
    check(failures, oct_engine_new(&eo, &e) == OCT_INVALID_ARGUMENT);
    eo.size = sizeof(eo);
    eo.abi_version = OCT_ABI_VERSION;
    check(failures, oct_engine_new(&eo, &e) == OCT_OK);

    oct_cluster *c = NULL;
    oct_cluster_options co = { .size = 2 };
    check(failures, oct_cluster_new(e, &co, &c) == OCT_INVALID_ARGUMENT);
    co.size = (uint32_t)sizeof(co) + 8;
    check(failures, oct_cluster_new(e, &co, &c) == OCT_VERSION);
    co.size = (uint32_t)sizeof(co);
    co.preset = 99;
    check(failures, oct_cluster_new(e, &co, &c) == OCT_INVALID_ARGUMENT);

    /* Preset: OCT_CLUSTER_BROWSER_SITE (L3-51) */
    co.preset = OCT_CLUSTER_BROWSER_SITE;
    check(failures, oct_cluster_new(e, &co, &c) == OCT_OK && c != NULL);
    check(failures, oct_cluster_free(c) == OCT_OK);

    /* Preset: OCT_CLUSTER_COMPACT via NULL defaults */
    check(failures, oct_cluster_new(e, NULL, &c) == OCT_OK && c != NULL);

    oct_agent *a = NULL;
    oct_agent_options ao = { .size = 2 };
    check(failures, oct_agent_new(c, &ao, &a) == OCT_INVALID_ARGUMENT);
    ao.size = (uint32_t)sizeof(ao) + 8;
    check(failures, oct_agent_new(c, &ao, &a) == OCT_VERSION);

    ao.size = 4;
    check(failures, oct_agent_new(c, &ao, &a) == OCT_INVALID_ARGUMENT);
    ao.size = sizeof(ao);
    check(failures, oct_agent_new(c, &ao, &a) == OCT_OK && a != NULL);
    check(failures, oct_agent_run(a, noop_run, NULL, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    check(failures, oct_agent_release(a) == OCT_OK);
    check(failures, oct_agent_release(a) == OCT_CLOSED);

    /* Nonzero agent flags and invalid cluster region sizing must return OCT_INVALID_ARGUMENT */
    oct_agent_options bad_ao = { .size = sizeof(bad_ao), .flags = 1 };
    oct_agent *bad_a = NULL;
    check(failures, oct_agent_new(c, &bad_ao, &bad_a) == OCT_INVALID_ARGUMENT);

    /* K8 null / misaligned pointer checks across lifecycle and run APIs */
    check(failures, oct_engine_free(NULL) == OCT_INVALID_ARGUMENT);
    check(failures, oct_engine_free((oct_engine *)((char *)e + 1)) == OCT_INVALID_ARGUMENT);
    check(failures, oct_cluster_free(NULL) == OCT_INVALID_ARGUMENT);
    check(failures, oct_cluster_free((oct_cluster *)((char *)c + 1)) == OCT_INVALID_ARGUMENT);
    check(failures, oct_agent_release(NULL) == OCT_INVALID_ARGUMENT);
    check(failures, oct_agent_release((oct_agent *)((char *)a + 1)) == OCT_INVALID_ARGUMENT);
    check(failures, oct_agent_set_deadline(NULL, 1, 0) == OCT_INVALID_ARGUMENT);
    oct_run bad_ticket = 0;
    check(failures, oct_run_begin(NULL, noop_run, NULL, &bad_ticket) == OCT_INVALID_ARGUMENT);
    check(failures, oct_run_begin(a, NULL, NULL, &bad_ticket) == OCT_INVALID_ARGUMENT);
    check(failures, oct_run_begin(a, noop_run, NULL, NULL) == OCT_INVALID_ARGUMENT);
    oct_request bad_req = { .size = 4 };
    check(failures, oct_run_next(0, 0, &bad_req) == OCT_INVALID_ARGUMENT);
    check(failures, oct_run_next(1, 0, NULL) == OCT_INVALID_ARGUMENT);
    check(failures, oct_run_next(1, 0, &bad_req) == OCT_INVALID_ARGUMENT);
    bad_req.size = 64;
    check(failures, oct_run_next(1, 0, &bad_req) == OCT_VERSION);
    check(failures, oct_run_detach(0, NULL) == OCT_INVALID_ARGUMENT);
    check(failures, oct_run_reply(0, OCT_OK) == OCT_INVALID_ARGUMENT);

    check(failures, oct_cluster_free(c) == OCT_OK);
    oct_cluster_options bad_co = { .size = sizeof(bad_co), .image_region_size = 4096 };
    oct_cluster *bad_c = NULL;
    check(failures, oct_cluster_new(e, &bad_co, &bad_c) == OCT_INVALID_ARGUMENT);
    check(failures, oct_engine_free(e) == OCT_OK);

    /* Non-8-byte-aligned options structs with u64 fields must return OCT_INVALID_ARGUMENT */
    uint64_t mis_backing[8];
    oct_memset(mis_backing, 0, sizeof(mis_backing));
    char *mis4 = (char *)mis_backing + 4;
    uint32_t mis_sz32 = 32;
    uint32_t mis_ver = OCT_ABI_VERSION;
    oct_memcpy(mis4, &mis_sz32, sizeof(mis_sz32));
    oct_memcpy(mis4 + 4, &mis_ver, sizeof(mis_ver));
    oct_engine *mis_e = NULL;
    check(failures, oct_engine_new((const oct_engine_options *)mis4, &mis_e) == OCT_INVALID_ARGUMENT);

    uint32_t mis_sz8 = 8;
    oct_memcpy(mis4, &mis_sz8, sizeof(mis_sz8));
    check(failures, oct_engine_new((const oct_engine_options *)mis4, &mis_e) == OCT_INVALID_ARGUMENT);
    check(failures, oct_engine_new(&eo, &mis_e) == OCT_OK && mis_e != NULL);

    uint32_t zero_u32 = 0;
    oct_memcpy(mis4, &mis_sz32, sizeof(mis_sz32));
    oct_memcpy(mis4 + 4, &zero_u32, sizeof(zero_u32));
    oct_cluster *mis_c = NULL;
    check(failures, oct_cluster_new(mis_e, (const oct_cluster_options *)mis4, &mis_c) == OCT_INVALID_ARGUMENT);
    check(failures, oct_cluster_new(mis_e, NULL, &mis_c) == OCT_OK && mis_c != NULL);

    uint32_t mis_agent_size = sizeof(oct_agent_options);
    oct_memcpy(mis4, &mis_agent_size, sizeof(mis_agent_size));
    oct_agent *mis_a = NULL;
    check(failures, oct_agent_new(mis_c, (const oct_agent_options *)mis4, &mis_a) == OCT_INVALID_ARGUMENT);
    check(failures, oct_cluster_free(mis_c) == OCT_OK);
    check(failures, oct_engine_free(mis_e) == OCT_OK);
}

/* =========================================================================
   3. Scopes (K9), Values, Strings (K5), Eval, Call, Exceptions (K3)
   ========================================================================= */

typedef struct {
    int32_t failures;
    oct_global saved_global;
    int32_t run_phase;
} inside_suite_ctx;

static oct_status run_inside_suite(void *raw_ctx, oct_agent *a) {
    inside_suite_ctx *ctx = (inside_suite_ctx *)raw_ctx;
    int32_t *f = &ctx->failures;

    if (ctx->run_phase == 1) {
        oct_scope s1;
        check(f, oct_scope_open(a, &s1) == OCT_OK);

        /* Test oct_value_kind on every JS kind */
        oct_kind kind = 99;
        check(f, oct_value_kind(a, oct_value_undefined(), &kind) == OCT_OK && kind == OCT_KIND_UNDEFINED);
        check(f, oct_value_kind(a, oct_value_null(), &kind) == OCT_OK && kind == OCT_KIND_NULL);
        check(f, oct_value_kind(a, oct_value_bool(true), &kind) == OCT_OK && kind == OCT_KIND_BOOLEAN);
        check(f, oct_value_kind(a, oct_value_int32(7), &kind) == OCT_OK && kind == OCT_KIND_NUMBER);
        check(f, oct_value_kind(a, oct_value_double(1.5), &kind) == OCT_OK && kind == OCT_KIND_NUMBER);

        oct_value v_str = 0, v_obj = 0, v_fn = 0, v_sym = 0, v_bi = 0;
        const char *str_src = "\"hello\"";
        check(f, oct_eval(a, "t.js", 4, str_src, oct_strlen(str_src), &v_str) == OCT_OK);
        check(f, oct_value_kind(a, v_str, &kind) == OCT_OK && kind == OCT_KIND_STRING);

        const char *obj_src = "({ base: 100 })";
        check(f, oct_eval(a, "t.js", 4, obj_src, oct_strlen(obj_src), &v_obj) == OCT_OK);
        check(f, oct_value_kind(a, v_obj, &kind) == OCT_OK && kind == OCT_KIND_OBJECT);

        const char *fn_src = "(function(x, y) { return this.base + x + y; })";
        check(f, oct_eval(a, "t.js", 4, fn_src, oct_strlen(fn_src), &v_fn) == OCT_OK);
        check(f, oct_value_kind(a, v_fn, &kind) == OCT_OK && kind == OCT_KIND_FUNCTION);

        const char *sym_src = "Symbol.iterator";
        check(f, oct_eval(a, "t.js", 4, sym_src, oct_strlen(sym_src), &v_sym) == OCT_OK);
        check(f, oct_value_kind(a, v_sym, &kind) == OCT_OK && kind == OCT_KIND_SYMBOL);

        const char *bi_src = "BigInt(123)";
        check(f, oct_eval(a, "t.js", 4, bi_src, oct_strlen(bi_src), &v_bi) == OCT_OK);
        check(f, oct_value_kind(a, v_bi, &kind) == OCT_OK && kind == OCT_KIND_BIG_INT);

        /* Test oct_call with receiver + args */
        oct_value args[2] = { oct_value_int32(20), oct_value_double(22.5) };
        oct_value call_res = 0;
        double d = 0.0;
        check(f, oct_call(a, v_fn, v_obj, args, 2, &call_res) == OCT_OK);
        check(f, oct_value_get_double(call_res, &d) == OCT_OK && d == 142.5);

        /* Non-callable target throws TypeError -> OCT_THROWN + oct_take_exception */
        oct_value ex = 0;
        check(f, oct_call(a, oct_value_int32(5), oct_value_undefined(), NULL, 0, &call_res) == OCT_THROWN);
        check(f, oct_take_exception(a, &ex) == OCT_OK);
        check(f, oct_value_kind(a, ex, &kind) == OCT_OK && kind == OCT_KIND_OBJECT);
        check(f, oct_take_exception(a, &ex) == OCT_OK && ex == oct_value_undefined());

        /* Script parse error and runtime throw */
        const char *bad_src = "function (";
        check(f, oct_eval(a, "bad.js", 6, bad_src, oct_strlen(bad_src), &call_res) == OCT_THROWN);
        check(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());
        const char *throw_src = "throw 'err_str';";
        check(f, oct_eval(a, "th.js", 5, throw_src, oct_strlen(throw_src), &call_res) == OCT_THROWN);
        check(f, oct_take_exception(a, &ex) == OCT_OK);
        check(f, oct_value_kind(a, ex, &kind) == OCT_OK && kind == OCT_KIND_STRING);

        /* K9 Scope Escape and Out-of-order LIFO Close */
        oct_scope s2;
        check(f, oct_scope_open(a, &s2) == OCT_OK);
        oct_value inner_s = 0, dropped_s = 0, escaped_s = 0;
        check(f, oct_string_new_utf8(a, "kept_val", 8, &inner_s) == OCT_OK);
        check(f, oct_string_new_utf8(a, "drop_val", 8, &dropped_s) == OCT_OK);
        check(f, oct_scope_escape(a, &s2, inner_s, &escaped_s) == OCT_OK);
        /* Second escape in same scope fails */
        check(f, oct_scope_escape(a, &s2, dropped_s, &escaped_s) == OCT_INVALID_ARGUMENT);
        check(f, oct_scope_close(a, &s2) == OCT_OK);
        /* Escaped handle survives in s1; non-escaped dropped_s fails with OCT_WRONG_AGENT */
        size_t len_out = 0;
        check(f, oct_string_length(a, escaped_s, &len_out) == OCT_OK && len_out == 8);
        check(f, oct_string_length(a, dropped_s, &len_out) == OCT_WRONG_AGENT);

        /* Save escaped_s into global for phase 2 */
        check(f, oct_global_new(a, escaped_s, &ctx->saved_global) == OCT_OK);

        /* Out-of-order close: open s_mid and s_leaf under s1, then close s1 directly -> OCT_INVALID_ARGUMENT */
        oct_scope s_mid, s_leaf;
        check(f, oct_scope_open(a, &s_mid) == OCT_OK);
        oct_value mid_v = 0, leaf_v = 0;
        check(f, oct_string_new_utf8(a, "mid", 3, &mid_v) == OCT_OK);
        check(f, oct_scope_open(a, &s_leaf) == OCT_OK);
        check(f, oct_string_new_utf8(a, "leaf", 4, &leaf_v) == OCT_OK);
        /* Closing s_mid while s_leaf is open returns OCT_INVALID_ARGUMENT AND closes s_leaf + s_mid */
        check(f, oct_scope_close(a, &s_mid) == OCT_INVALID_ARGUMENT);
        check(f, oct_string_length(a, leaf_v, &len_out) == OCT_WRONG_AGENT);
        check(f, oct_string_length(a, mid_v, &len_out) == OCT_WRONG_AGENT);
        check(f, oct_scope_close(a, &s_leaf) == OCT_INVALID_ARGUMENT);

        /* K5 Strings: UTF-8 replacement, WTF-8 lone surrogates, UTF-16 round trips, view */
        const uint8_t bad_utf8[5] = { 'A', 0xFF, 0xE2, 0x82, 'B' };
        oct_value u8s = 0;
        check(f, oct_string_new_utf8(a, bad_utf8, 5, &u8s) == OCT_OK);
        uint16_t u16_buf[16];
        size_t u16_len = 0;
        check(f, oct_string_copy_utf16(a, u8s, u16_buf, 16, &u16_len) == OCT_OK);
        check(f, u16_len == 4 && u16_buf[0] == 'A' && u16_buf[1] == 0xFFFD && u16_buf[2] == 0xFFFD && u16_buf[3] == 'B');

        /* Encoded UTF-16 surrogate in UTF-8 input is replaced per maximal-subpart rule with U+FFFD */
        const uint8_t surr_utf8[3] = { 0xED, 0xA0, 0x80 };
        oct_value u8_surr = 0;
        check(f, oct_string_new_utf8(a, surr_utf8, 3, &u8_surr) == OCT_OK);
        check(f, oct_string_copy_utf16(a, u8_surr, u16_buf, 16, &u16_len) == OCT_OK);
        check(f, u16_len == 3 && u16_buf[0] == 0xFFFD && u16_buf[1] == 0xFFFD && u16_buf[2] == 0xFFFD);

        /* WTF-8 preserves lone surrogates; invalid WTF-8 rejected */
        const uint8_t wtf8_lone[5] = { 'x', 0xED, 0xA0, 0x80, 'y' };
        oct_value w8s = 0;
        check(f, oct_string_new_wtf8(a, wtf8_lone, 5, &w8s) == OCT_OK);
        check(f, oct_string_copy_utf16(a, w8s, u16_buf, 16, &u16_len) == OCT_OK);
        check(f, u16_len == 3 && u16_buf[0] == 'x' && u16_buf[1] == 0xD800 && u16_buf[2] == 'y');
        const uint8_t bad_wtf8[6] = { 0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80 }; /* uncombined high+low */
        oct_value w8_bad = 0;
        check(f, oct_string_new_wtf8(a, bad_wtf8, 6, &w8_bad) == OCT_INVALID_ARGUMENT);

        /* UTF-16 round trip covering lone high, valid pair, lone low at every position */
        const uint16_t mixed_u16[6] = { 'a', 0xD800, 0xD83D, 0xDE80, 0xDC00, 'z' };
        oct_value u16s = 0;
        check(f, oct_string_new_utf16(a, mixed_u16, 6, &u16s) == OCT_OK);
        check(f, oct_string_length(a, u16s, &len_out) == OCT_OK && len_out == 6);
        /* Cap smaller than length copies cap and reports total length */
        check(f, oct_string_copy_utf16(a, u16s, u16_buf, 2, &u16_len) == OCT_OK && u16_len == 6);
        check(f, u16_buf[0] == 'a' && u16_buf[1] == 0xD800);
        /* Full copy */
        oct_memset(u16_buf, 0, sizeof(u16_buf));
        check(f, oct_string_copy_utf16(a, u16s, u16_buf, 16, &u16_len) == OCT_OK && u16_len == 6);
        check(f, oct_memcmp(u16_buf, mixed_u16, sizeof(mixed_u16)) == 0);

        /* oct_string_view: flat UTF-8 fast path and lone-surrogate replacement copy */
        const char *view_ptr = NULL;
        size_t view_len = 0;
        check(f, oct_string_view(a, inner_s, &view_ptr, &view_len) == OCT_WRONG_AGENT); /* inner_s was from closed s2! */
        check(f, oct_string_view(a, escaped_s, &view_ptr, &view_len) == OCT_OK);
        check(f, view_len == 8 && oct_memcmp(view_ptr, "kept_val", 8) == 0);
        check(f, oct_string_view(a, w8s, &view_ptr, &view_len) == OCT_OK);
        check(f, view_len == 5 && view_ptr[0] == 'x' && (uint8_t)view_ptr[1] == 0xEF && (uint8_t)view_ptr[2] == 0xBF && (uint8_t)view_ptr[3] == 0xBD && view_ptr[4] == 'y');

        /* Nested scope loop checks handle top stays clean */
        for (int round = 0; round < 50; round++) {
            oct_scope rs;
            check(f, oct_scope_open(a, &rs) == OCT_OK);
            for (int k = 0; k < 20; k++) {
                oct_value tmp = 0;
                check(f, oct_string_new_utf8(a, "loop_str", 8, &tmp) == OCT_OK);
            }
            check(f, oct_scope_close(a, &rs) == OCT_OK);
        }

        /* Re-entrant oct_agent_run on same agent -> OCT_BUSY */
        check(f, oct_agent_run(a, noop_run, NULL, OCT_NO_TIMEOUT, NULL) == OCT_BUSY);

        /* K9 primitive second escape in one scope must return OCT_INVALID_ARGUMENT */
        oct_scope ps;
        check(f, oct_scope_open(a, &ps) == OCT_OK);
        oct_value ep1 = 0, ep2 = 0;
        check(f, oct_scope_escape(a, &ps, oct_value_int32(42), &ep1) == OCT_OK && ep1 == oct_value_int32(42));
        check(f, oct_scope_escape(a, &ps, oct_value_int32(99), &ep2) == OCT_INVALID_ARGUMENT);
        check(f, oct_scope_close(a, &ps) == OCT_OK);

        /* Empty strings (NULL + len=0) and canonical vs non-canonical NaN bits */
        oct_value empty_u8 = 0;
        check(f, oct_string_new_utf8(a, NULL, 0, &empty_u8) == OCT_OK);
        size_t elen = 99;
        check(f, oct_string_length(a, empty_u8, &elen) == OCT_OK && elen == 0);
        const char *evp = NULL;
        size_t evl = 99;
        check(f, oct_string_view(a, empty_u8, &evp, &evl) == OCT_OK && evl == 0);
        check(f, oct_string_copy_utf16(a, empty_u8, NULL, 0, &elen) == OCT_OK && elen == 0);

        check(f, oct_value_kind(a, 0x7FF8000000000000ULL, &kind) == OCT_OK && kind == OCT_KIND_NUMBER);
        check(f, oct_value_kind(a, 0xFFF8000000000000ULL, &kind) == OCT_OK && kind == OCT_KIND_NUMBER);
        check(f, oct_value_kind(a, 0x7FF0000000000001ULL, &kind) == OCT_WRONG_AGENT);
        check(f, oct_value_kind(a, 0xFFF0000000000001ULL, &kind) == OCT_WRONG_AGENT);
        check(f, oct_value_kind(a, 0xFFF8000000000001ULL, &kind) == OCT_WRONG_AGENT);

        /* oct_call >16 args (Sub-arena path) */
        const char *sum20_src = "(function(a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9){ return a0+a9+b9; })";
        oct_value fn20 = 0;
        check(f, oct_eval(a, "s20.js", 6, sum20_src, oct_strlen(sum20_src), &fn20) == OCT_OK);
        oct_value args20[20];
        for (int j = 0; j < 20; j++) {
            args20[j] = oct_value_int32(j + 1);
        }
        oct_value sum20_res = 0;
        double s20d = 0.0;
        check(f, oct_call(a, fn20, oct_value_undefined(), args20, 20, &sum20_res) == OCT_OK);
        check(f, oct_value_get_double(sum20_res, &s20d) == OCT_OK && s20d == 31.0);

        /* Fixed 32 MiB VmPool regression: repeated eval + invalid-UTF8 string + call inside loops must not exhaust arena */
        for (int it = 0; it < 200; it++) {
            oct_scope ls;
            check(f, oct_scope_open(a, &ls) == OCT_OK);
            oct_value ls_v = 0, ls_s = 0;
            const uint8_t rep_in[3] = { 'k', 0xFF, 'v' };
            check(f, oct_string_new_utf8(a, rep_in, 3, &ls_s) == OCT_OK);
            check(f, oct_eval(a, "it.js", 5, "1 + 2", 5, &ls_v) == OCT_OK);
            check(f, oct_call(a, fn20, oct_value_undefined(), args20, 20, &ls_v) == OCT_OK);
            check(f, oct_scope_close(a, &ls) == OCT_OK);
        }

        check(f, oct_scope_close(a, &s1) == OCT_OK);
        return OCT_OK;
    }

    if (ctx->run_phase == 2) {
        /* Phase 2: global survived across separate oct_agent_run invocations! */
        oct_scope s;
        check(f, oct_scope_open(a, &s) == OCT_OK);
        oct_value gv = 0;
        check(f, oct_global_get(a, ctx->saved_global, &gv) == OCT_OK);
        const char *vp = NULL;
        size_t vl = 0;
        check(f, oct_string_view(a, gv, &vp, &vl) == OCT_OK);
        check(f, vl == 8 && oct_memcmp(vp, "kept_val", 8) == 0);
        check(f, oct_scope_close(a, &s) == OCT_OK);
        return OCT_OK;
    }

    return OCT_OK;
}

static void test_scopes_strings_eval_call_globals(int32_t *failures) {
    oct_engine_options eo = {
        .size = sizeof(eo),
        .abi_version = OCT_ABI_VERSION,
        .checks_slot = abitest_checking_slot(),
    };
    oct_engine *e = NULL;
    oct_cluster *c = NULL;
    oct_agent *a = NULL;
    check(failures, oct_engine_new(&eo, &e) == OCT_OK);
    check(failures, oct_cluster_new(e, NULL, &c) == OCT_OK);
    check(failures, oct_agent_new(c, NULL, &a) == OCT_OK);

    /* Outside calls to inside-only functions return OCT_NOT_INSIDE (B5 / K1) */
    oct_scope os;
    oct_value ov = 0;
    check(failures, oct_scope_open(a, &os) == OCT_NOT_INSIDE);
    check(failures, oct_eval(a, "o.js", 4, "1", 1, &ov) == OCT_NOT_INSIDE);
    check(failures, oct_string_new_utf8(a, "abc", 3, &ov) == OCT_NOT_INSIDE);
    check(failures, oct_take_exception(a, &ov) == OCT_NOT_INSIDE);

    inside_suite_ctx ctx = { .failures = 0, .saved_global = 0, .run_phase = 1 };
    check(failures, oct_agent_run(a, run_inside_suite, &ctx, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    ctx.run_phase = 2;
    check(failures, oct_agent_run(a, run_inside_suite, &ctx, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    *failures += ctx.failures;

    /* Outside oct_global_free works while agent lives; after release, using stale global returns OCT_CLOSED (K4) */
    check(failures, oct_global_free(a, ctx.saved_global) == OCT_OK);
    check(failures, oct_global_free(a, ctx.saved_global) == OCT_CLOSED);

    /* Create one more global and let agent end, then check OCT_CLOSED (K4) */
    ctx.failures = 0;
    ctx.run_phase = 1;
    check(failures, oct_agent_run(a, run_inside_suite, &ctx, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    *failures += ctx.failures;

    check(failures, oct_agent_release(a) == OCT_OK);
    check(failures, oct_global_free(a, ctx.saved_global) == OCT_CLOSED);

    /* Stale oct_agent* after cluster slot reused beyond 256 cycles returns OCT_CLOSED (K1) */
    oct_agent *a_first = NULL;
    check(failures, oct_agent_new(c, NULL, &a_first) == OCT_OK);
    inside_suite_ctx gctx = { .failures = 0, .saved_global = 0, .run_phase = 1 };
    check(failures, oct_agent_run(a_first, run_inside_suite, &gctx, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    *failures += gctx.failures;
    oct_global leaked_from_first = gctx.saved_global;
    check(failures, oct_agent_release(a_first) == OCT_OK);

    oct_agent *a_last = NULL;
    for (int cyc = 0; cyc < 300; cyc++) {
        oct_agent *tmp_a = NULL;
        check(failures, oct_agent_new(c, NULL, &tmp_a) == OCT_OK && tmp_a != NULL);
        if (cyc == 0 || cyc == 150 || cyc == 299) {
            check(failures, oct_agent_run(a, noop_run, NULL, OCT_NO_TIMEOUT, NULL) == OCT_CLOSED);
            check(failures, oct_agent_run(a_first, noop_run, NULL, OCT_NO_TIMEOUT, NULL) == OCT_CLOSED);
            check(failures, oct_agent_release(a_first) == OCT_CLOSED);
            check(failures, oct_global_free(a_first, leaked_from_first) == OCT_CLOSED);
        }
        if (cyc == 299) {
            a_last = tmp_a;
        } else {
            check(failures, oct_agent_release(tmp_a) == OCT_OK);
        }
    }
    /* K4: unfreed global handle from closed agent never collides with later agent slot 0 */
    check(failures, oct_global_free(a_last, leaked_from_first) == OCT_CLOSED);
    check(failures, oct_agent_release(a_last) == OCT_OK);

    check(failures, oct_cluster_free(c) == OCT_OK);
    check(failures, oct_engine_free(e) == OCT_OK);
}

/* =========================================================================
   4. K4b: Stale Handle After 2^16 Wrapped Generations & Garbage Handles
   ========================================================================= */

static oct_status run_k4b(void *raw_ctx, oct_agent *a) {
    int32_t *f = (int32_t *)raw_ctx;
    oct_scope s0;
    check(f, oct_scope_open(a, &s0) == OCT_OK);
    oct_value stale_h = 0;
    check(f, oct_string_new_utf8(a, "stale", 5, &stale_h) == OCT_OK);
    uint16_t target_gen16 = (uint16_t)((stale_h >> 32) & 0xFFFFU);
    check(f, target_gen16 != 0 && target_gen16 != 0xFFFFU);
    check(f, oct_scope_close(a, &s0) == OCT_OK);

    /* Open and close 65536 scopes, finding the wrapped generation collision. */
    bool saw_wrap = false;
    for (uint32_t i = 0; i < 65536U; i++) {
        oct_scope sc;
        if (oct_scope_open(a, &sc) != OCT_OK) {
            (*f)++;
            break;
        }
        oct_value nh = 0;
        if (oct_string_new_utf8(a, "x", 1, &nh) != OCT_OK) {
            (*f)++;
            oct_scope_close(a, &sc);
            break;
        }
        if (i > 100 && ((uint16_t)((nh >> 32) & 0xFFFFU) == target_gen16)) {
            saw_wrap = true;
            /* With exact handle checking active (`checks_slot != 0` or non-Release), wrapped 16-bit gen16 MUST return OCT_WRONG_AGENT (K4b).
               In bare Release without checking hooks (`cdrive` unit test), 16-bit gen16 is defined to wrap at 2^16. */
            if (abitest_exact_handles() != 0) {
                oct_kind kd = 0;
                size_t slen = 0;
                check(f, oct_value_kind(a, stale_h, &kd) == OCT_WRONG_AGENT);
                check(f, oct_string_length(a, stale_h, &slen) == OCT_WRONG_AGENT);
            }
        }
        if (oct_scope_close(a, &sc) != OCT_OK) {
            (*f)++;
            break;
        }
    }
    check(f, saw_wrap);

    /* Arbitrary corrupted / forged 64-bit bit patterns never crash and return OCT_WRONG_AGENT (K4b). */
    const oct_value garbage[5] = {
        0xFFFF000100009999ULL,
        0xFFFFFFFFFFFFFFFFULL,
        0xFFFFFFFFFFFFFFFEULL,
        0xFFFB000000000001ULL,
        0xFFFA000000000004ULL,
    };
    for (int i = 0; i < 5; i++) {
        oct_kind kd = 0;
        check(f, oct_value_kind(a, garbage[i], &kd) == OCT_WRONG_AGENT);
    }
    return OCT_OK;
}

static void test_k4b_wrapped_gen(int32_t *failures) {
    oct_engine_options eo = {
        .size = sizeof(eo),
        .abi_version = OCT_ABI_VERSION,
        .checks_slot = abitest_checking_slot(),
    };
    oct_engine *e = NULL;
    check(failures, oct_engine_new(&eo, &e) == OCT_OK);
    /* Exercise multiple cluster and k4b agent lifecycles on one engine to catch any VmPool arena leak. */
    for (int cl_rep = 0; cl_rep < 2; cl_rep++) {
        oct_cluster *c = NULL;
        check(failures, oct_cluster_new(e, NULL, &c) == OCT_OK);
        for (int ag_rep = 0; ag_rep < 4; ag_rep++) {
            oct_agent *a = NULL;
            check(failures, oct_agent_new(c, NULL, &a) == OCT_OK);
            int32_t sub_fail = 0;
            check(failures, oct_agent_run(a, run_k4b, &sub_fail, OCT_NO_TIMEOUT, NULL) == OCT_OK);
            *failures += sub_fail;
            check(failures, oct_agent_release(a) == OCT_OK);
        }
        check(failures, oct_cluster_free(c) == OCT_OK);
    }
    check(failures, oct_engine_free(e) == OCT_OK);
}

/* =========================================================================
   5. K10: Moving GC Survival Under StressGcEveryAlloc | StressVerifyHeap + nursery=8
   ========================================================================= */

static oct_status run_k10_gc(void *raw_ctx, oct_agent *a) {
    int32_t *f = (int32_t *)raw_ctx;
    oct_scope s;
    check(f, oct_scope_open(a, &s) == OCT_OK);

    oct_value kept_s1 = 0, kept_rope = 0, kept_fn = 0, kept_obj = 0;
    check(f, oct_string_new_utf8(a, "gc_survivor_alpha", 17, &kept_s1) == OCT_OK);
    const char *rope_src = "var r = 'rope_0'; for (var j = 1; j <= 6; j++) r += '_' + j; r;";
    check(f, oct_eval(a, "rope.js", 7, rope_src, oct_strlen(rope_src), &kept_rope) == OCT_OK);
    const char *fn_src = "(function(n) { var t = ''; for (var i = 0; i < 30; i++) t += 'q'; return this.v + n + t.length; })";
    const char *obj_src = "({ v: 1000 })";
    check(f, oct_eval(a, "g1.js", 5, fn_src, oct_strlen(fn_src), &kept_fn) == OCT_OK);
    check(f, oct_eval(a, "g2.js", 5, obj_src, oct_strlen(obj_src), &kept_obj) == OCT_OK);

    oct_global g_obj = 0;
    check(f, oct_global_new(a, kept_obj, &g_obj) == OCT_OK);

    /* Churn >256 KiB when stress bits are off (e.g. cdrive test) so real nursery collections always run. */
    const char *churn_src = "var arr = []; for (var i = 0; i < 80; i++) { arr.push({ a: i, s: 'churn_' + i }); } arr.length;";
    const int churn_iters = (abitest_stress_gc_bits() == 0) ? 120 : 5;
    for (int iter = 0; iter < churn_iters; iter++) {
        oct_value churn_res = 0;
        double d = 0.0;
        check(f, oct_eval(a, "churn.js", 8, churn_src, oct_strlen(churn_src), &churn_res) == OCT_OK);
        check(f, oct_value_get_double(churn_res, &d) == OCT_OK && d == 80.0);
    }

    /* Verify every kept handle, rope string, and global moved cleanly and still evaluates/reads accurately. */
    const char *vp = NULL;
    size_t vl = 0;
    check(f, oct_string_view(a, kept_s1, &vp, &vl) == OCT_OK);
    check(f, vl == 17 && oct_memcmp(vp, "gc_survivor_alpha", 17) == 0);

    size_t rope_len = 0;
    const char *rope_view = NULL;
    size_t rope_vlen = 0;
    uint16_t rope_u16[32];
    size_t rope_u16_len = 0;
    const char *expected_rope = "rope_0_1_2_3_4_5_6";
    check(f, oct_string_length(a, kept_rope, &rope_len) == OCT_OK && rope_len == 18);
    check(f, oct_string_view(a, kept_rope, &rope_view, &rope_vlen) == OCT_OK);
    check(f, rope_vlen == 18 && oct_memcmp(rope_view, expected_rope, 18) == 0);
    check(f, oct_string_copy_utf16(a, kept_rope, rope_u16, 32, &rope_u16_len) == OCT_OK && rope_u16_len == 18);
    for (size_t k = 0; k < 18; k++) {
        check(f, rope_u16[k] == (uint16_t)(unsigned char)expected_rope[k]);
    }

    oct_value reloaded_obj = 0;
    check(f, oct_global_get(a, g_obj, &reloaded_obj) == OCT_OK);
    oct_value arg = oct_value_int32(12);
    oct_value call_out = 0;
    double cd = 0.0;
    check(f, oct_call(a, kept_fn, reloaded_obj, &arg, 1, &call_out) == OCT_OK);
    check(f, oct_value_get_double(call_out, &cd) == OCT_OK && cd == 1042.0);

    /* Escape handle and pending caught exception must both survive subsequent moving GC churn */
    oct_scope esc_s;
    check(f, oct_scope_open(a, &esc_s) == OCT_OK);
    oct_value inner_obj = 0, escaped_obj = 0, taken_ex = 0, escaped_ex = 0;
    const char *eobj_src = "({ val: 777 })";
    const char *ex_src = "throw ({ tag: 'gc_ex', code: 88 });";
    check(f, oct_eval(a, "eo.js", 5, eobj_src, oct_strlen(eobj_src), &inner_obj) == OCT_OK);
    check(f, oct_scope_escape(a, &esc_s, inner_obj, &escaped_obj) == OCT_OK);
    check(f, oct_scope_close(a, &esc_s) == OCT_OK);
    check(f, oct_eval(a, "ex.js", 5, ex_src, oct_strlen(ex_src), &taken_ex) == OCT_THROWN);
    check(f, oct_take_exception(a, &taken_ex) == OCT_OK);

    oct_scope ex_sc;
    check(f, oct_scope_open(a, &ex_sc) == OCT_OK);
    check(f, oct_scope_escape(a, &ex_sc, taken_ex, &escaped_ex) == OCT_OK);
    check(f, oct_scope_close(a, &ex_sc) == OCT_OK);

    for (int iter = 0; iter < 5; iter++) {
        oct_value churn_res2 = 0;
        check(f, oct_eval(a, "churn2.js", 9, churn_src, oct_strlen(churn_src), &churn_res2) == OCT_OK);
    }

    const char *verify_src = "(function(o, ex) { return o.val + ex.code; })";
    oct_value vfn = 0, vargs[2] = { escaped_obj, escaped_ex }, vres = 0;
    double vd = 0.0;
    check(f, oct_eval(a, "vf.js", 5, verify_src, oct_strlen(verify_src), &vfn) == OCT_OK);
    check(f, oct_call(a, vfn, oct_value_undefined(), vargs, 2, &vres) == OCT_OK);
    check(f, oct_value_get_double(vres, &vd) == OCT_OK && vd == 865.0);

    check(f, oct_global_free(a, g_obj) == OCT_OK);
    oct_stats k10_st;
    oct_memset(&k10_st, 0, sizeof(k10_st));
    k10_st.size = sizeof(k10_st);
    check(f, oct_agent_stats(a, &k10_st) == OCT_OK && k10_st.collections > 0 && k10_st.heap_lost == 0);
    check(f, oct_scope_close(a, &s) == OCT_OK);
    return OCT_OK;
}

static void test_k10_moving_gc_mode(int32_t *failures, int m) {
    const uint64_t modes[2] = { abitest_stress_gc_bits(), abitest_stress_evacuate_bits() };
    const uint32_t nurseries[2] = { 8, 2 };
    oct_engine_options eo = {
        .size = sizeof(eo),
        .abi_version = OCT_ABI_VERSION,
        .nursery_blocks = nurseries[m],
        .checks_slot = abitest_checking_slot(),
        .stress = modes[m],
    };
    oct_engine *e = NULL;
    oct_cluster *c = NULL;
    oct_agent *a = NULL;
    check(failures, oct_engine_new(&eo, &e) == OCT_OK);
    check(failures, oct_cluster_new(e, NULL, &c) == OCT_OK);
    check(failures, oct_agent_new(c, NULL, &a) == OCT_OK);
    int32_t sub_fail = 0;
    check(failures, oct_agent_run(a, run_k10_gc, &sub_fail, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    *failures += sub_fail;
    check(failures, abitest_collection_count() > 0 && abitest_heap_lost() == 0);
    check(failures, oct_agent_release(a) == OCT_OK);
    check(failures, oct_cluster_free(c) == OCT_OK);
    check(failures, oct_engine_free(e) == OCT_OK);
}

/* =========================================================================
   6. K1 Cross-Thread Concurrency Race (OCT_BUSY & OCT_NOT_INSIDE)
   ========================================================================= */

typedef struct {
    int32_t failures;
    int32_t saw_terminated;
} deadline_ctx;

static oct_status run_infinite_deadline(void *raw_ctx, oct_agent *a) {
    deadline_ctx *ctx = (deadline_ctx *)raw_ctx;
    int32_t *f = &ctx->failures;
    oct_scope s;
    check(f, oct_scope_open(a, &s) == OCT_OK);
    oct_value res = 0;
    const char *spin = "for (;;) {}";
    oct_status st = oct_eval(a, "inf.js", 6, spin, oct_strlen(spin), &res);
    check(f, st == OCT_TERMINATED);
    if (st == OCT_TERMINATED) {
        ctx->saw_terminated = 1;
    }
    /* K3: termination carries no pending exception value */
    oct_value ex = 0;
    check(f, oct_take_exception(a, &ex) == OCT_OK && ex == oct_value_undefined());
    /* Subsequent execution calls after termination return OCT_CLOSED */
    check(f, oct_eval(a, "after.js", 8, "1", 1, &res) == OCT_CLOSED);
    check(f, oct_scope_close(a, &s) == OCT_OK);
    return st;
}

typedef struct {
    oct_engine *engine;
    oct_cluster *cluster;
    oct_agent *agent;
    oct_agent *out_agents[2];
    oct_engine *out_engines[2];
    int32_t kind;
    int32_t entered;
    int32_t stop_worker0;
    int32_t ok_count;
    int32_t closed_count;
    int32_t busy_count;
    int32_t unsupported_count;
} race_state_t;

static race_state_t g_race;

static oct_status race_holder_cb(void *ctx, oct_agent *a) {
    (void)ctx;
    (void)a;
    __atomic_store_n(&g_race.entered, 1, __ATOMIC_RELEASE);
    while (__atomic_load_n(&g_race.stop_worker0, __ATOMIC_ACQUIRE) == 0) {
        /* Wait briefly until worker 1 finishes concurrent assertions. */
    }
    return OCT_OK;
}

int32_t abitest_race_worker(int32_t role) {
    int32_t f = 0;
    if (g_race.kind == 0) {
        if (role == 0) {
            oct_status st = oct_agent_run(g_race.agent, race_holder_cb, NULL, OCT_NO_TIMEOUT, NULL);
            check(&f, st == OCT_OK);
        } else {
            while (__atomic_load_n(&g_race.entered, __ATOMIC_ACQUIRE) == 0) {
            }
            /* Thread 1 runs concurrently while Thread 0 holds agent: must get OCT_BUSY and OCT_NOT_INSIDE. */
            check(&f, oct_agent_run(g_race.agent, noop_run, NULL, OCT_NO_TIMEOUT, NULL) == OCT_BUSY);
            oct_scope sc;
            check(&f, oct_scope_open(g_race.agent, &sc) == OCT_NOT_INSIDE);
            oct_value v = 0;
            check(&f, oct_eval(g_race.agent, "r.js", 4, "1", 1, &v) == OCT_NOT_INSIDE);
            __atomic_store_n(&g_race.stop_worker0, 1, __ATOMIC_RELEASE);
        }
    } else if (g_race.kind == 1) {
        oct_status st = oct_agent_release(g_race.agent);
        if (st == OCT_OK) {
            __atomic_fetch_add(&g_race.ok_count, 1, __ATOMIC_RELAXED);
        } else if (st == OCT_CLOSED) {
            __atomic_fetch_add(&g_race.closed_count, 1, __ATOMIC_RELAXED);
        } else {
            f++;
        }
    } else if (g_race.kind == 2) {
        oct_status st = oct_engine_free(g_race.engine);
        if (st == OCT_OK) {
            __atomic_fetch_add(&g_race.ok_count, 1, __ATOMIC_RELAXED);
        } else if (st == OCT_CLOSED) {
            __atomic_fetch_add(&g_race.closed_count, 1, __ATOMIC_RELAXED);
        } else {
            f++;
        }
    } else if (g_race.kind == 3) {
        if (role == 0) {
            deadline_ctx dc = { .failures = 0, .saw_terminated = 0 };
            __atomic_store_n(&g_race.entered, 1, __ATOMIC_RELEASE);
            oct_status st = oct_agent_run(g_race.agent, run_infinite_deadline, &dc, OCT_NO_TIMEOUT, NULL);
            check(&f, st == OCT_TERMINATED && dc.saw_terminated == 1);
            f += dc.failures;
        } else {
            while (__atomic_load_n(&g_race.entered, __ATOMIC_ACQUIRE) == 0) {
            }
            /* Hard-only deadline race (`soft_ns = 0`): verifies hard termination (`OCT_TERMINATED`);
               soft-deadline `OCT_THROWN` (`RangeError`) is verified separately in `abitest_host.h`. */
            check(&f, oct_agent_set_deadline(g_race.agent, 15000000ULL, 0ULL) == OCT_OK);
        }
    } else if (g_race.kind == 4) {
        oct_agent *a_tmp = NULL;
        oct_status st = oct_agent_new(g_race.cluster, NULL, &a_tmp);
        if (st == OCT_OK && a_tmp != NULL) {
            g_race.out_agents[role] = a_tmp;
            __atomic_fetch_add(&g_race.ok_count, 1, __ATOMIC_RELAXED);
        } else if (st == OCT_BUSY) {
            check(&f, a_tmp == NULL);
            __atomic_fetch_add(&g_race.busy_count, 1, __ATOMIC_RELAXED);
        } else {
            f++;
        }
    } else if (g_race.kind == 5) {
        if (role == 0) {
            oct_status st = oct_engine_free(g_race.engine);
            if (st == OCT_OK) {
                __atomic_fetch_add(&g_race.ok_count, 1, __ATOMIC_RELAXED);
            } else {
                f++;
            }
        } else {
            oct_engine_options eo = { .size = sizeof(eo), .abi_version = OCT_ABI_VERSION };
            oct_engine *e_tmp = NULL;
            oct_status st = oct_engine_new(&eo, &e_tmp);
            if (st == OCT_OK && e_tmp != NULL) {
                g_race.out_engines[1] = e_tmp;
                __atomic_fetch_add(&g_race.ok_count, 1, __ATOMIC_RELAXED);
            } else if (st == OCT_UNSUPPORTED) {
                check(&f, e_tmp == NULL);
                __atomic_fetch_add(&g_race.unsupported_count, 1, __ATOMIC_RELAXED);
            } else {
                f++;
            }
        }
    }
    return f;
}

static void test_k1_concurrent_race(int32_t *failures) {
    oct_engine_options eo = { .size = sizeof(eo), .abi_version = OCT_ABI_VERSION };
    oct_engine *e = NULL;
    oct_cluster *c = NULL;
    oct_agent *a = NULL;
    check(failures, oct_engine_new(&eo, &e) == OCT_OK);
    check(failures, oct_cluster_new(e, NULL, &c) == OCT_OK);
    check(failures, oct_agent_new(c, NULL, &a) == OCT_OK);

    oct_memset(&g_race, 0, sizeof(g_race));
    g_race.agent = a;
    g_race.kind = 0;
    check(failures, abitest_run_race() == 0);

    /* Concurrent double oct_agent_release -> exactly 1 OCT_OK, 1 OCT_CLOSED */
    oct_memset(&g_race, 0, sizeof(g_race));
    g_race.agent = a;
    g_race.kind = 1;
    check(failures, abitest_run_race() == 0);
    check(failures, g_race.ok_count == 1 && g_race.closed_count == 1);

    /* Concurrent oct_agent_new -> exactly 1 OCT_OK, 1 OCT_BUSY, zero deadlock */
    for (int rep = 0; rep < 5; rep++) {
        oct_memset(&g_race, 0, sizeof(g_race));
        g_race.cluster = c;
        g_race.kind = 4;
        check(failures, abitest_run_race() == 0);
        check(failures, g_race.ok_count == 1 && g_race.busy_count == 1);
        for (int r = 0; r < 2; r++) {
            if (g_race.out_agents[r] != NULL) {
                check(failures, oct_agent_release(g_race.out_agents[r]) == OCT_OK);
            }
        }
    }

    check(failures, oct_cluster_free(c) == OCT_OK);

    /* Concurrent double oct_engine_free -> exactly 1 OCT_OK, 1 OCT_CLOSED */
    oct_memset(&g_race, 0, sizeof(g_race));
    g_race.engine = e;
    g_race.kind = 2;
    check(failures, abitest_run_race() == 0);
    check(failures, g_race.ok_count == 1 && g_race.closed_count == 1);

    /* Concurrent oct_engine_free + oct_engine_new -> zero deadlock or thread-handle steal */
    for (int rep = 0; rep < 5; rep++) {
        oct_engine *e_race = NULL;
        check(failures, oct_engine_new(&eo, &e_race) == OCT_OK);
        oct_memset(&g_race, 0, sizeof(g_race));
        g_race.engine = e_race;
        g_race.kind = 5;
        check(failures, abitest_run_race() == 0);
        check(failures, (g_race.ok_count == 2 && g_race.unsupported_count == 0)
            || (g_race.ok_count == 1 && g_race.unsupported_count == 1));
        if (g_race.out_engines[1] != NULL) {
            check(failures, oct_engine_free(g_race.out_engines[1]) == OCT_OK);
        }
    }
}

/* =========================================================================
   7. K3 Agent Deadline Termination & Timeout/Detach Run Loop
   ========================================================================= */

typedef struct {
    int32_t stop_spin;
    int32_t on_done_called;
    oct_status on_done_status;
} detach_ctx;

static oct_status detach_spin_run(void *raw_ctx, oct_agent *a) {
    (void)a;
    detach_ctx *ctx = (detach_ctx *)raw_ctx;
    while (__atomic_load_n(&ctx->stop_spin, __ATOMIC_ACQUIRE) == 0) {
    }
    return OCT_OK;
}

static oct_status detach_on_done(void *raw_ctx, oct_status st) {
    detach_ctx *ctx = (detach_ctx *)raw_ctx;
    ctx->on_done_status = st;
    __atomic_store_n(&ctx->on_done_called, 1, __ATOMIC_RELEASE);
    return OCT_OK;
}

static void test_k3_deadlines_and_detach(int32_t *failures) {
    oct_engine_options eo = { .size = sizeof(eo), .abi_version = OCT_ABI_VERSION };
    oct_engine *e = NULL;
    oct_cluster *c = NULL;
    check(failures, oct_engine_new(&eo, &e) == OCT_OK);
    check(failures, oct_cluster_new(e, NULL, &c) == OCT_OK);

    /* Subtest A: deadline set in oct_agent_options (K3 / L3-51) */
    oct_agent_options ao = {
        .size = sizeof(ao),
        .hard_deadline_ns = 25000000ULL,
    };
    oct_agent *a = NULL;
    check(failures, oct_agent_new(c, &ao, &a) == OCT_OK);
    deadline_ctx dctx = { .failures = 0, .saw_terminated = 0 };
    oct_status rst = oct_agent_run(a, run_infinite_deadline, &dctx, OCT_NO_TIMEOUT, NULL);
    check(failures, rst == OCT_TERMINATED && dctx.saw_terminated == 1);
    *failures += dctx.failures;
    /* Later calls on terminated agent return OCT_CLOSED */
    check(failures, oct_agent_run(a, noop_run, NULL, OCT_NO_TIMEOUT, NULL) == OCT_CLOSED);
    check(failures, oct_agent_set_deadline(a, 1000000ULL, 0) == OCT_CLOSED);
    check(failures, oct_agent_release(a) == OCT_OK);

    /* Subtest B: oct_agent_set_deadline + timeout + oct_run_detach */
    oct_agent *a2 = NULL;
    check(failures, oct_agent_new(c, NULL, &a2) == OCT_OK);
    detach_ctx dt = { .stop_spin = 0, .on_done_called = 0, .on_done_status = OCT_INVALID_ARGUMENT };
    oct_run ticket = 0;
    check(failures, oct_agent_run(a2, detach_spin_run, &dt, 5000000ULL, &ticket) == OCT_TIMEOUT && ticket != 0);
    check(failures, oct_run_detach(ticket, detach_on_done) == OCT_OK);
    __atomic_store_n(&dt.stop_spin, 1, __ATOMIC_RELEASE);
    /* Releasing agent waits for current run + detach callback to complete cleanly. */
    check(failures, oct_agent_release(a2) == OCT_OK);
    check(failures, __atomic_load_n(&dt.on_done_called, __ATOMIC_ACQUIRE) == 1 && dt.on_done_status == OCT_OK);

    /* Subtest C: dynamic oct_agent_set_deadline while idle, then infinite JS loop terminates */
    oct_agent *a3 = NULL;
    check(failures, oct_agent_new(c, NULL, &a3) == OCT_OK);
    check(failures, oct_agent_set_deadline(a3, 25000000ULL, 0) == OCT_OK);
    deadline_ctx dctx3 = { .failures = 0, .saw_terminated = 0 };
    check(failures, oct_agent_run(a3, run_infinite_deadline, &dctx3, OCT_NO_TIMEOUT, NULL) == OCT_TERMINATED);
    *failures += dctx3.failures;
    check(failures, oct_agent_release(a3) == OCT_OK);

    /* Subtest D: detach after ticket completed (TicketDone -> TicketDetachPending -> release drain) */
    oct_agent *a4 = NULL;
    check(failures, oct_agent_new(c, NULL, &a4) == OCT_OK);
    detach_ctx dt4 = { .stop_spin = 1, .on_done_called = 0, .on_done_status = OCT_INVALID_ARGUMENT };
    oct_run t4 = 0;
    oct_status rs4 = oct_agent_run(a4, detach_spin_run, &dt4, 0, &t4);
    if (rs4 == OCT_TIMEOUT) {
        for (int spin_wait = 0; spin_wait < 5000000; spin_wait++) {
            __atomic_thread_fence(__ATOMIC_SEQ_CST);
        }
        check(failures, oct_run_detach(t4, detach_on_done) == OCT_OK);
    } else {
        check(failures, rs4 == OCT_OK);
        dt4.on_done_called = 1;
        dt4.on_done_status = OCT_OK;
    }
    check(failures, oct_agent_release(a4) == OCT_OK);
    check(failures, __atomic_load_n(&dt4.on_done_called, __ATOMIC_ACQUIRE) == 1 && dt4.on_done_status == OCT_OK);

    /* Subtest E: dynamic cross-thread oct_agent_set_deadline while infinite JS eval runs */
    oct_agent *a5 = NULL;
    check(failures, oct_agent_new(c, NULL, &a5) == OCT_OK);
    oct_memset(&g_race, 0, sizeof(g_race));
    g_race.agent = a5;
    g_race.kind = 3;
    check(failures, abitest_run_race() == 0);
    check(failures, oct_agent_release(a5) == OCT_OK);

    check(failures, oct_cluster_free(c) == OCT_OK);
    check(failures, oct_engine_free(e) == OCT_OK);
}

int32_t abitest_main_part(int32_t part) {
    __atomic_store_n(&g_fail_count, 0, __ATOMIC_RELAXED);
    int32_t failures = 0;
    if (part == 0 || part == 1) {
        test_abi_and_inline_values(&failures);
        test_struct_sizes_and_options(&failures);
        test_scopes_strings_eval_call_globals(&failures);
        test_k4b_wrapped_gen(&failures);
        test_k10_moving_gc_mode(&failures, 0);
        test_k1_concurrent_race(&failures);
        test_k3_deadlines_and_detach(&failures);
    }
    if (part == 0 || part == 2) {
        test_k10_moving_gc_mode(&failures, 1);
        test_values_suite(&failures);
        test_objects_suite(&failures);
        test_buffers_and_async_suite(&failures);
        test_host_browser_and_tools_suite(&failures);
    }
    return failures;
}

int32_t abitest_main(void) {
    return abitest_main_part(0);
}
