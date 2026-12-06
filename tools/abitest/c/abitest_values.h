/* abitest_values.h: C11 conformance tests for Values, Comparisons, Coercions,
   Weak Globals, Symbols, BigInt, Throw/Pending Exception, and Errors (fid = 1). */
#ifndef OCT_ABITEST_VALUES_H
#define OCT_ABITEST_VALUES_H

#include "abitest_common.h"

#define VCHK(f, ok) check_f((f), 1, (ok))

typedef struct {
    oct_agent *agent;
    int32_t calls;
    int32_t free_ok;
} weak_cb_ctx;

static void abi_weak_cb(void *raw_ctx, oct_global g) {
    weak_cb_ctx *wc = (weak_cb_ctx *)raw_ctx;
    if (wc != NULL) {
        __atomic_fetch_add(&wc->calls, 1, __ATOMIC_ACQ_REL);
        /* [B-5]: calling oct_global_free inside oct_weak_fn MUST succeed synchronously without self-deadlock! */
        if (wc->agent != NULL && oct_global_free(wc->agent, g) == OCT_OK) {
            __atomic_fetch_add(&wc->free_ok, 1, __ATOMIC_ACQ_REL);
        }
    }
}

static oct_status run_values_suite(void *raw_ctx, oct_agent *a) {
    int32_t *f = (int32_t *)raw_ctx;
    oct_scope s;
    VCHK(f, oct_scope_open(a, &s) == OCT_OK);

    /* 1. Comparisons: SameValue, StrictEquals, LooseEquals */
    oct_value v_nan = oct_value_double(oct_make_nan());
    oct_value v_p0 = oct_value_double(0.0);
    oct_value v_n0 = oct_value_double(oct_make_neg_zero());
    oct_value v_s1 = 0;
    VCHK(f, oct_string_new_utf8(a, "1", 1, &v_s1) == OCT_OK);

    bool eq = false;
    VCHK(f, oct_same_value(a, v_nan, v_nan, &eq) == OCT_OK && eq == true);
    VCHK(f, oct_same_value(a, v_p0, v_n0, &eq) == OCT_OK && eq == false);
    VCHK(f, oct_same_value(a, v_p0, v_p0, &eq) == OCT_OK && eq == true);
    VCHK(f, oct_same_value(a, v_p0, v_p0, NULL) == OCT_INVALID_ARGUMENT);

    VCHK(f, oct_strict_equals(a, v_nan, v_nan, &eq) == OCT_OK && eq == false);
    VCHK(f, oct_strict_equals(a, v_p0, v_n0, &eq) == OCT_OK && eq == true);
    VCHK(f, oct_strict_equals(a, oct_value_int32(1), v_s1, &eq) == OCT_OK && eq == false);
    VCHK(f, oct_strict_equals(a, v_p0, v_p0, NULL) == OCT_INVALID_ARGUMENT);

    VCHK(f, oct_loose_equals(a, oct_value_int32(1), v_s1, &eq) == OCT_OK && eq == true);
    VCHK(f, oct_loose_equals(a, oct_value_null(), oct_value_undefined(), &eq) == OCT_OK && eq == true);
    VCHK(f, oct_loose_equals(a, oct_value_int32(1), oct_value_int32(2), &eq) == OCT_OK && eq == false);
    VCHK(f, oct_loose_equals(a, v_p0, v_p0, NULL) == OCT_INVALID_ARGUMENT);

    /* 2. Coercions: ToBoolean, ToNumber, ToInt32, ToBigInt, ToString, ToObject, ToPropertyKey */
    bool bval = true;
    VCHK(f, oct_to_boolean(a, oct_value_int32(0), &bval) == OCT_OK && bval == false);
    VCHK(f, oct_to_boolean(a, oct_value_int32(42), &bval) == OCT_OK && bval == true);
    VCHK(f, oct_to_boolean(a, oct_value_null(), &bval) == OCT_OK && bval == false);
    VCHK(f, oct_to_boolean(a, v_s1, &bval) == OCT_OK && bval == true);
    VCHK(f, oct_to_boolean(a, v_s1, NULL) == OCT_INVALID_ARGUMENT);

    oct_value v_numstr = 0, v_numout = 0;
    double d = 0.0;
    VCHK(f, oct_string_new_utf8(a, "42.5", 4, &v_numstr) == OCT_OK);
    VCHK(f, oct_to_number(a, v_numstr, &v_numout) == OCT_OK);
    VCHK(f, oct_value_get_double(v_numout, &d) == OCT_OK && d == 42.5);
    VCHK(f, oct_to_number(a, oct_value_bool(true), &v_numout) == OCT_OK);
    VCHK(f, oct_value_get_double(v_numout, &d) == OCT_OK && d == 1.0);
    VCHK(f, oct_to_number(a, v_numstr, NULL) == OCT_INVALID_ARGUMENT);

    int32_t i32 = 0;
    VCHK(f, oct_to_int32(a, oct_value_double(3.9), &i32) == OCT_OK && i32 == 3);
    VCHK(f, oct_to_int32(a, oct_value_double(-1.2), &i32) == OCT_OK && i32 == -1);
    VCHK(f, oct_to_int32(a, oct_value_double(4294967296.0), &i32) == OCT_OK && i32 == 0);
    VCHK(f, oct_to_int32(a, v_nan, &i32) == OCT_OK && i32 == 0);
    oct_value v_neg7 = 0;
    VCHK(f, oct_string_new_utf8(a, " -7 ", 4, &v_neg7) == OCT_OK);
    VCHK(f, oct_to_int32(a, v_neg7, &i32) == OCT_OK && i32 == -7);
    VCHK(f, oct_to_int32(a, v_neg7, NULL) == OCT_INVALID_ARGUMENT);

    oct_value v_bi_src = 0, v_bi_out = 0;
    VCHK(f, oct_string_new_utf8(a, "1234567890", 10, &v_bi_src) == OCT_OK);
    VCHK(f, oct_to_bigint(a, v_bi_src, &v_bi_out) == OCT_OK);
    oct_kind kd = 99;
    VCHK(f, oct_value_kind(a, v_bi_out, &kd) == OCT_OK && kd == OCT_KIND_BIG_INT);
    oct_value v_bad_bi = 0;
    VCHK(f, oct_string_new_utf8(a, "not_a_bigint", 12, &v_bad_bi) == OCT_OK);
    VCHK(f, oct_to_bigint(a, v_bad_bi, &v_bi_out) == OCT_THROWN);
    oct_value ex = 0;
    VCHK(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());

    oct_value v_str42 = 0;
    VCHK(f, oct_to_string(a, oct_value_int32(42), &v_str42) == OCT_OK);
    const char *vp = NULL;
    size_t vl = 0;
    VCHK(f, oct_string_view(a, v_str42, &vp, &vl) == OCT_OK && vl == 2 && oct_memcmp(vp, "42", 2) == 0);

    oct_value v_boxed = 0;
    VCHK(f, oct_to_object(a, oct_value_int32(7), &v_boxed) == OCT_OK);
    VCHK(f, oct_value_kind(a, v_boxed, &kd) == OCT_OK && kd == OCT_KIND_OBJECT);
    VCHK(f, oct_to_object(a, oct_value_null(), &v_boxed) == OCT_THROWN);
    VCHK(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());
    VCHK(f, oct_to_object(a, oct_value_undefined(), &v_boxed) == OCT_THROWN);
    VCHK(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());

    /* 3. Symbols & ToPropertyKey */
    oct_value sym_desc = 0, sym1 = 0, sym2 = 0, sym_anon = 0;
    VCHK(f, oct_string_new_utf8(a, "mySym", 5, &sym_desc) == OCT_OK);
    VCHK(f, oct_symbol_new(a, sym_desc, &sym1) == OCT_OK);
    VCHK(f, oct_symbol_new(a, sym_desc, &sym2) == OCT_OK);
    VCHK(f, oct_symbol_new(a, oct_value_undefined(), &sym_anon) == OCT_OK);
    VCHK(f, oct_value_kind(a, sym1, &kd) == OCT_OK && kd == OCT_KIND_SYMBOL);
    VCHK(f, oct_value_kind(a, sym_anon, &kd) == OCT_OK && kd == OCT_KIND_SYMBOL);
    VCHK(f, oct_strict_equals(a, sym1, sym2, &eq) == OCT_OK && eq == false);
    VCHK(f, oct_symbol_new(a, sym_desc, NULL) == OCT_INVALID_ARGUMENT);
    /* ToNumber/ToString on Symbol throws TypeError */
    VCHK(f, oct_to_number(a, sym1, &v_numout) == OCT_THROWN);
    VCHK(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());
    VCHK(f, oct_to_string(a, sym1, &v_str42) == OCT_THROWN);
    VCHK(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());

    oct_value pk1 = 0, pk2 = 0;
    VCHK(f, oct_to_property_key(a, oct_value_int32(99), &pk1) == OCT_OK);
    VCHK(f, oct_string_view(a, pk1, &vp, &vl) == OCT_OK && vl == 2 && oct_memcmp(vp, "99", 2) == 0);
    VCHK(f, oct_to_property_key(a, sym1, &pk2) == OCT_OK);
    VCHK(f, oct_strict_equals(a, pk2, sym1, &eq) == OCT_OK && eq == true);

    /* 4. BigInt New & Read (zero, positive 1-limb, negative 2-limb 128-bit) */
    oct_value bi_zero = 0, bi_pos = 0, bi_neg128 = 0;
    uint64_t limbs_in[2] = { 0x1122334455667788ULL, 0x0000000000000005ULL };
    VCHK(f, oct_bigint_new(a, 0, NULL, 0, &bi_zero) == OCT_OK);
    VCHK(f, oct_bigint_new(a, 1, &limbs_in[0], 1, &bi_pos) == OCT_OK);
    VCHK(f, oct_bigint_new(a, -1, limbs_in, 2, &bi_neg128) == OCT_OK);
    VCHK(f, oct_bigint_new(a, 1, NULL, 1, &bi_pos) == OCT_INVALID_ARGUMENT);
    VCHK(f, oct_bigint_new(a, 1, limbs_in, 2, NULL) == OCT_INVALID_ARGUMENT);

    int32_t out_sign = 99;
    uint64_t limbs_out[4] = { 0, 0, 0, 0 };
    size_t out_cnt = 99;
    VCHK(f, oct_bigint_read(a, bi_zero, &out_sign, limbs_out, 4, &out_cnt) == OCT_OK && out_sign == 0 && out_cnt == 0);
    VCHK(f, oct_bigint_read(a, bi_pos, &out_sign, limbs_out, 4, &out_cnt) == OCT_OK && out_sign == 1 && out_cnt == 1 && limbs_out[0] == 0x1122334455667788ULL);
    /* Small cap=1 reports total count=2 and writes first limb */
    limbs_out[0] = 0;
    limbs_out[1] = 0;
    VCHK(f, oct_bigint_read(a, bi_neg128, &out_sign, limbs_out, 1, &out_cnt) == OCT_OK && out_sign == -1 && out_cnt == 2 && limbs_out[0] == limbs_in[0]);
    VCHK(f, oct_bigint_read(a, bi_neg128, &out_sign, limbs_out, 4, &out_cnt) == OCT_OK && out_sign == -1 && out_cnt == 2 && limbs_out[0] == limbs_in[0] && limbs_out[1] == limbs_in[1]);
    /* Non-BigInt rejected */
    VCHK(f, oct_bigint_read(a, oct_value_int32(5), &out_sign, limbs_out, 4, &out_cnt) == OCT_INVALID_ARGUMENT);

    /* 5. Throw, Exception Pending, Error New & Error Message */
    bool pend = true;
    VCHK(f, oct_exception_pending(a, &pend) == OCT_OK && pend == false);
    VCHK(f, oct_exception_pending(a, NULL) == OCT_INVALID_ARGUMENT);

    oct_value err_val = 0;
    const char *emsg = "custom C type failure";
    VCHK(f, oct_error_new(a, OCT_ERROR_TYPE, emsg, oct_strlen(emsg), &err_val) == OCT_OK);
    VCHK(f, oct_error_new(a, 99, emsg, oct_strlen(emsg), &err_val) == OCT_INVALID_ARGUMENT);
    VCHK(f, oct_error_new(a, OCT_ERROR_RANGE, NULL, 5, &err_val) == OCT_INVALID_ARGUMENT);
    VCHK(f, oct_error_new(a, OCT_ERROR_EVAL, emsg, oct_strlen(emsg), NULL) == OCT_INVALID_ARGUMENT);

    char msg_buf[128];
    size_t msg_len = 0;
    VCHK(f, oct_error_message(a, err_val, msg_buf, sizeof(msg_buf), &msg_len) == OCT_OK);
    VCHK(f, msg_len > 0 && oct_mem_contains(msg_buf, msg_len < sizeof(msg_buf) ? msg_len : sizeof(msg_buf), "custom C type failure"));
    /* Truncation check: small cap reports full length */
    char tiny_buf[4];
    size_t tiny_len = 0;
    VCHK(f, oct_error_message(a, err_val, tiny_buf, sizeof(tiny_buf), &tiny_len) == OCT_OK && tiny_len == msg_len);
    VCHK(f, oct_error_message(a, err_val, msg_buf, sizeof(msg_buf), NULL) == OCT_INVALID_ARGUMENT);

    VCHK(f, oct_throw(a, err_val) == OCT_OK);
    VCHK(f, oct_exception_pending(a, &pend) == OCT_OK && pend == true);
    VCHK(f, oct_take_exception(a, &ex) == OCT_OK);
    VCHK(f, oct_strict_equals(a, ex, err_val, &eq) == OCT_OK && eq == true);
    VCHK(f, oct_exception_pending(a, &pend) == OCT_OK && pend == false);

    /* 6. Weak Globals (`oct_global_new_weak` + [B-5] oct_global_free inside oct_weak_fn) */
    weak_cb_ctx wc_ctx = { .agent = a, .calls = 0, .free_ok = 0 };
    oct_global wg_keep = 0, wg_die = 0;
    oct_value kept_obj = 0;
    VCHK(f, oct_object_new(a, NULL, OCT_DEFAULT, &kept_obj) == OCT_OK);
    VCHK(f, oct_global_new_weak(a, kept_obj, abi_weak_cb, &wc_ctx, &wg_keep) == OCT_OK);
    VCHK(f, oct_global_new_weak(a, oct_value_int32(5), NULL, NULL, &wg_die) == OCT_INVALID_ARGUMENT);
    VCHK(f, oct_global_new_weak(a, kept_obj, NULL, NULL, NULL) == OCT_INVALID_ARGUMENT);

    {
        oct_scope inner;
        VCHK(f, oct_scope_open(a, &inner) == OCT_OK);
        oct_value temp_obj = 0;
        VCHK(f, oct_object_new(a, NULL, OCT_DEFAULT, &temp_obj) == OCT_OK);
        VCHK(f, oct_global_new_weak(a, temp_obj, abi_weak_cb, &wc_ctx, &wg_die) == OCT_OK);
        oct_value probe = 0;
        VCHK(f, oct_global_get(a, wg_die, &probe) == OCT_OK);
        VCHK(f, oct_strict_equals(a, probe, temp_obj, &eq) == OCT_OK && eq == true);
        VCHK(f, oct_scope_close(a, &inner) == OCT_OK);
    }

    /* Full GC reclaims unreferenced `temp_obj` while `kept_obj` remains live in `s`. */
    VCHK(f, oct_agent_gc(a, OCT_GC_FULL) == OCT_OK);
    oct_value kept_read = 0;
    VCHK(f, oct_global_get(a, wg_keep, &kept_read) == OCT_OK);
    VCHK(f, oct_strict_equals(a, kept_read, kept_obj, &eq) == OCT_OK && eq == true);
    VCHK(f, oct_global_free(a, wg_keep) == OCT_OK);
    VCHK(f, oct_global_free(a, wg_keep) == OCT_CLOSED);
    /* If weak callback fired, it freed wg_die inside oct_weak_fn without self-deadlock (`[B-5]`). */
    if (__atomic_load_n(&wc_ctx.calls, __ATOMIC_ACQUIRE) > 0) {
        VCHK(f, __atomic_load_n(&wc_ctx.free_ok, __ATOMIC_ACQUIRE) > 0);
        VCHK(f, oct_global_free(a, wg_die) == OCT_CLOSED);
    } else {
        oct_status wg_st = oct_global_free(a, wg_die);
        VCHK(f, wg_st == OCT_OK || wg_st == OCT_CLOSED);
    }

    VCHK(f, oct_scope_close(a, &s) == OCT_OK);
    return OCT_OK;
}

static void test_values_suite(int32_t *failures) {
    oct_engine_options eo = { .size = sizeof(eo), .abi_version = OCT_ABI_VERSION };
    oct_engine *e = NULL;
    oct_cluster *c = NULL;
    oct_agent *a = NULL;
    VCHK(failures, oct_engine_new(&eo, &e) == OCT_OK);
    VCHK(failures, oct_cluster_new(e, NULL, &c) == OCT_OK);
    VCHK(failures, oct_agent_new(c, NULL, &a) == OCT_OK);
    int32_t sub = 0;
    VCHK(failures, oct_agent_run(a, run_values_suite, &sub, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    *failures += sub;
    VCHK(failures, oct_agent_release(a) == OCT_OK);
    VCHK(failures, oct_cluster_free(c) == OCT_OK);
    VCHK(failures, oct_engine_free(e) == OCT_OK);
}

#undef VCHK
#endif /* OCT_ABITEST_VALUES_H */
