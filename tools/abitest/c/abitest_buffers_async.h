/* abitest_buffers_async.h: C11 conformance tests for ArrayBuffer, External Buffers,
   SharedArrayBuffer atomics, TypedArray, DataView, Promises, Microtasks, Event Loop,
   AsyncContext, ES Modules, HK1 load_finish, and Browser CSP (fid = 3). */
#ifndef OCT_ABITEST_BUFFERS_ASYNC_H
#define OCT_ABITEST_BUFFERS_ASYNC_H

#include "abitest_common.h"

#define BCHK(f, ok) check_f((f), 3, (ok))

static uint8_t g_ext_backing[16] = { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 };

typedef struct {
    oct_agent *agent;
    int32_t free_calls;
    int32_t reentrant_poll_ok;
    void *freed_ptr;
    size_t freed_len;
} ext_free_ctx;

static void abi_ext_buf_free(void *raw_ctx, void *bytes, size_t len) {
    ext_free_ctx *ec = (ext_free_ctx *)raw_ctx;
    ec->free_calls++;
    ec->freed_ptr = bytes;
    ec->freed_len = len;
    /* [B-5]: re-entrant oct_poll_buffer_finalizers inside oct_free_fn MUST NOT double-fire or crash! */
    if (ec->agent != NULL) {
        uint32_t inner_ran = 0;
        if (oct_poll_buffer_finalizers(ec->agent, &inner_ran) == OCT_OK && inner_ran == 0) {
            ec->reentrant_poll_ok = 1;
        }
    }
}

typedef struct {
    int32_t wake_calls;
    int32_t enq_calls;
    uint64_t cur_tok;
    uint64_t entered_tok;
    int32_t leave_calls;
    int32_t rej_unhandled;
    int32_t rej_handled;
    int32_t csp_calls;
    int32_t csp_block;
} async_hooks_ctx;

static oct_status abi_el_wake(void *raw_ctx, oct_agent *a, uint64_t arg) {
    (void)a;
    (void)arg;
    ((async_hooks_ctx *)raw_ctx)->wake_calls++;
    return OCT_OK;
}

static oct_status abi_el_enq(void *raw_ctx, oct_agent *a, uint64_t arg) {
    (void)a;
    (void)arg;
    ((async_hooks_ctx *)raw_ctx)->enq_calls++;
    return OCT_OK;
}

static oct_status abi_el_snap(void *raw_ctx, oct_agent *a, uint64_t arg) {
    (void)a;
    async_hooks_ctx *hc = (async_hooks_ctx *)raw_ctx;
    if (arg != 0) {
        *(uint64_t *)(uintptr_t)arg = hc->cur_tok;
    }
    return OCT_OK;
}

static oct_status abi_el_enter(void *raw_ctx, oct_agent *a, uint64_t arg) {
    (void)a;
    async_hooks_ctx *hc = (async_hooks_ctx *)raw_ctx;
    hc->entered_tok = arg;
    hc->cur_tok = arg;
    return OCT_OK;
}

static oct_status abi_el_leave(void *raw_ctx, oct_agent *a, uint64_t arg) {
    (void)a;
    async_hooks_ctx *hc = (async_hooks_ctx *)raw_ctx;
    hc->cur_tok = arg;
    hc->leave_calls++;
    return OCT_OK;
}

static void abi_pr_hook(void *raw_ctx, oct_agent *a, oct_value promise, uint32_t op) {
    (void)a;
    (void)promise;
    async_hooks_ctx *hc = (async_hooks_ctx *)raw_ctx;
    if (op == OCT_REJECTION_UNHANDLED) {
        hc->rej_unhandled++;
    } else if (op == OCT_REJECTION_HANDLED) {
        hc->rej_handled++;
    }
}

static int32_t abi_csp_hook(void *raw_ctx, oct_agent *a, const char *src, size_t len, uint32_t kind) {
    (void)a;
    (void)src;
    (void)len;
    (void)kind;
    async_hooks_ctx *hc = (async_hooks_ctx *)raw_ctx;
    hc->csp_calls++;
    return hc->csp_block ? 0 : 1;
}

static oct_status abi_mod_resolve(
    void *ctx,
    oct_agent *a,
    uint32_t ref_id,
    const char *spec,
    size_t spec_len,
    char *out_key,
    size_t out_cap,
    size_t *out_len
) {
    (void)ctx;
    (void)a;
    (void)ref_id;
    const char *key = NULL;
    if (spec_len == 8 && oct_memcmp(spec, "app:main", 8) == 0) {
        key = "key:main";
    } else if (spec_len == 9 && oct_memcmp(spec, "./dep.mjs", 9) == 0) {
        key = "key:dep";
    } else {
        return OCT_UNSUPPORTED;
    }
    size_t klen = oct_strlen(key);
    if (klen > out_cap) {
        return OCT_OUT_OF_MEMORY;
    }
    oct_memcpy(out_key, key, klen);
    *out_len = klen;
    return OCT_OK;
}

static oct_status abi_mod_load(
    void *ctx,
    oct_agent *a,
    const char *key,
    size_t key_len,
    char *out_src,
    size_t out_cap,
    size_t *out_len
) {
    (void)ctx;
    (void)a;
    const char *src = NULL;
    if (key_len == 8 && oct_memcmp(key, "key:main", 8) == 0) {
        src = "import { base } from './dep.mjs'; export const total = base + 30;";
    } else if (key_len == 7 && oct_memcmp(key, "key:dep", 7) == 0) {
        static const char dep[] = "export const base = await Promise.resolve(12);";
        const size_t bytes = 32 * 1024;
        *out_len = bytes;
        if (out_cap >= bytes) {
            oct_memset(out_src, ' ', bytes);
            oct_memcpy(out_src, dep, sizeof(dep) - 1);
        }
        return OCT_OK;
    } else {
        return OCT_UNSUPPORTED;
    }
    size_t slen = oct_strlen(src);
    if (slen > out_cap) {
        return OCT_OUT_OF_MEMORY;
    }
    oct_memcpy(out_src, src, slen);
    *out_len = slen;
    return OCT_OK;
}

static oct_status run_buffers_async_suite(void *raw_ctx, oct_agent *a) {
    int32_t *f = (int32_t *)raw_ctx;
    for (size_t i = 0; i < sizeof(g_ext_backing); i++) {
        g_ext_backing[i] = (uint8_t)(i + 1);
    }
    oct_scope s;
    BCHK(f, oct_scope_open(a, &s) == OCT_OK);

    /* 1. ArrayBuffer, External ArrayBuffer, Data, Detach exact-once finalizer, PollBufferFinalizers */
    oct_value ab_fix = 0, ab_res = 0, ab_ext = 0;
    BCHK(f, oct_arraybuffer_new(a, 16, 0, &ab_fix) == OCT_OK);
    BCHK(f, oct_arraybuffer_new(a, 8, 32, &ab_res) == OCT_OK);
    BCHK(f, oct_arraybuffer_new(a, 16, 8, &ab_fix) == OCT_INVALID_ARGUMENT); /* len > max_len */

    void *ab_ptr = NULL;
    size_t ab_len = 0;
    BCHK(f, oct_arraybuffer_data(a, ab_fix, &ab_ptr, &ab_len) == OCT_OK && ab_ptr != NULL && ab_len == 16);
    ((uint8_t *)ab_ptr)[0] = 0xAB;
    ((uint8_t *)ab_ptr)[15] = 0xCD;

    ext_free_ctx efc = { .agent = a, .free_calls = 0, .reentrant_poll_ok = 0, .freed_ptr = NULL, .freed_len = 0 };
    BCHK(f, oct_arraybuffer_new_external(a, g_ext_backing, 16, abi_ext_buf_free, &efc, &ab_ext) == OCT_OK);
    BCHK(f, oct_arraybuffer_new_external(a, NULL, 16, abi_ext_buf_free, &efc, &ab_ext) == OCT_INVALID_ARGUMENT);
    void *ep = NULL;
    size_t el = 0;
    BCHK(f, oct_arraybuffer_data(a, ab_ext, &ep, &el) == OCT_OK && ep != NULL && el == 16);
    BCHK(f, ((uint8_t *)ep)[0] == 1 && ((uint8_t *)ep)[15] == 16);
    ((uint8_t *)ep)[1] = 0x77;

    oct_stats st_buf;
    oct_memset(&st_buf, 0, sizeof(st_buf));
    st_buf.size = sizeof(st_buf);
    BCHK(f, oct_agent_stats(a, &st_buf) == OCT_OK && st_buf.live_external_buffers >= 1);

    BCHK(f, oct_arraybuffer_detach(a, ab_ext) == OCT_OK);
    BCHK(f, efc.free_calls == 1 && efc.reentrant_poll_ok == 1 && efc.freed_ptr == g_ext_backing && efc.freed_len == 16);
    /* Post-detach data access fails cleanly with OCT_INVALID_ARGUMENT */
    BCHK(f, oct_arraybuffer_data(a, ab_ext, &ep, &el) == OCT_INVALID_ARGUMENT);
    uint32_t ran = 99;
    BCHK(f, oct_poll_buffer_finalizers(a, &ran) == OCT_OK);
    BCHK(f, efc.free_calls == 1); /* Must NEVER double-fire! */

    /* 2. TypedArray & DataView */
    oct_value ta = 0, ta_track = 0, dv = 0;
    BCHK(f, oct_typedarray_new(a, OCT_TA_UINT8, ab_fix, 0, 16, &ta) == OCT_OK);
    BCHK(f, oct_typedarray_new(a, OCT_TA_UINT8, ab_res, 0, OCT_LENGTH_TRACKING, &ta_track) == OCT_OK);
    BCHK(f, oct_typedarray_new(a, 99, ab_fix, 0, 4, &ta) == OCT_INVALID_ARGUMENT);

    oct_typedarray_info_t ti;
    oct_memset(&ti, 0, sizeof(ti));
    ti.size = sizeof(ti);
    BCHK(f, oct_typedarray_info(a, ta, &ti) == OCT_OK);
    BCHK(f, ti.kind == OCT_TA_UINT8 && ti.byte_offset == 0 && ti.byte_length == 16 && ti.length == 16 && ti.length_tracking == 0);
    ti.size = 4;
    BCHK(f, oct_typedarray_info(a, ta, &ti) == OCT_INVALID_ARGUMENT);
    ti.size = sizeof(ti) + 8;
    BCHK(f, oct_typedarray_info(a, ta, &ti) == OCT_VERSION);
    ti.size = sizeof(ti);
    BCHK(f, oct_typedarray_info(a, ta_track, &ti) == OCT_OK && ti.length_tracking == 1 && ti.byte_length == 8);

    BCHK(f, oct_dataview_new(a, ab_fix, 0, 16, &dv) == OCT_OK);
    oct_value gobj = 0, k_dv = 0, dv_res = 0;
    bool ok = false;
    double d = 0.0;
    BCHK(f, oct_realm_global(a, NULL, &gobj) == OCT_OK);
    BCHK(f, oct_string_new_utf8(a, "_dv", 3, &k_dv) == OCT_OK);
    BCHK(f, oct_set(a, gobj, k_dv, dv, &ok) == OCT_OK && ok);
    const char *dv_src = "_dv.getUint8(0) === 0xAB && _dv.getUint8(15) === 0xCD";
    BCHK(f, oct_eval(a, "dv.js", 5, dv_src, oct_strlen(dv_src), &dv_res) == OCT_OK);
    bool bval = false;
    BCHK(f, oct_value_get_bool(dv_res, &bval) == OCT_OK && bval == true);

    /* 3. SharedArrayBuffer + Tear-Free Shared Load/Store/CAS (B9) */
    oct_value sab = 0;
    BCHK(f, oct_sharedarraybuffer_new(a, 16, 0, &sab) == OCT_OK);
    uint64_t sval = 0, prev = 0;
    BCHK(f, oct_shared_store(a, sab, 0, 4, OCT_ORDER_SEQ_CST, 0x12345678ULL) == OCT_OK);
    BCHK(f, oct_shared_load(a, sab, 0, 4, OCT_ORDER_SEQ_CST, &sval) == OCT_OK && sval == 0x12345678ULL);
    BCHK(f, oct_shared_cas(a, sab, 0, 4, 0x12345678ULL, 0x9ABCDEF0ULL, &prev) == OCT_OK && prev == 0x12345678ULL);
    BCHK(f, oct_shared_load(a, sab, 0, 4, OCT_ORDER_UNORDERED, &sval) == OCT_OK && sval == 0x9ABCDEF0ULL);
    /* Failing CAS returns current without mutating */
    BCHK(f, oct_shared_cas(a, sab, 0, 4, 0x11111111ULL, 0x22222222ULL, &prev) == OCT_OK && prev == 0x9ABCDEF0ULL);
    /* 64-bit aligned access */
    BCHK(f, oct_shared_store(a, sab, 8, 8, OCT_ORDER_SEQ_CST, 0xCAFEBABE11223344ULL) == OCT_OK);
    BCHK(f, oct_shared_load(a, sab, 8, 8, OCT_ORDER_SEQ_CST, &sval) == OCT_OK && sval == 0xCAFEBABE11223344ULL);
    /* Misaligned / OOB / invalid width (including [B-8] 0x00010004U truncation guard) rejected cleanly */
    BCHK(f, oct_shared_load(a, sab, 1, 4, OCT_ORDER_SEQ_CST, &sval) == OCT_INVALID_ARGUMENT);
    BCHK(f, oct_shared_store(a, sab, 16, 4, OCT_ORDER_SEQ_CST, 1) == OCT_INVALID_ARGUMENT);
    BCHK(f, oct_shared_cas(a, sab, 0, 3, 0, 1, &prev) == OCT_INVALID_ARGUMENT);
    BCHK(f, oct_shared_store(a, sab, 0, 0x00010004U, OCT_ORDER_SEQ_CST, 1) == OCT_INVALID_ARGUMENT);
    BCHK(f, oct_shared_load(a, sab, 0, 0x00010004U, OCT_ORDER_SEQ_CST, &sval) == OCT_INVALID_ARGUMENT);
    BCHK(f, oct_shared_cas(a, sab, 0, 0x00010004U, 0, 1, &prev) == OCT_INVALID_ARGUMENT);

    /* 4. Promises, Microtasks, Event Loop Hooks, AsyncContext, Promise Rejection Hook */
    bool empty = false;
    BCHK(f, oct_context_stack_empty(a, &empty) == OCT_OK && empty == true);

    async_hooks_ctx ahc;
    oct_memset(&ahc, 0, sizeof(ahc));
    ahc.cur_tok = 0x55550001ULL;

    oct_event_loop_hooks elh;
    oct_memset(&elh, 0, sizeof(elh));
    elh.size = sizeof(elh);
    elh.wake = abi_el_wake;
    elh.on_enqueue_microtask = abi_el_enq;
    elh.async_snapshot = abi_el_snap;
    elh.async_enter = abi_el_enter;
    elh.async_leave = abi_el_leave;
    elh.ctx = &ahc;
    BCHK(f, oct_set_event_loop_hooks(a, &elh) == OCT_OK);
    BCHK(f, oct_set_promise_rejection_hook(a, abi_pr_hook, &ahc) == OCT_OK);

    /* AsyncContext snapshot / enter / leave */
    uint64_t tok = 0, prior = 0;
    BCHK(f, oct_async_context_snapshot(a, &tok) == OCT_OK && tok == 0x55550001ULL);
    BCHK(f, oct_async_context_enter(a, 0x99990002ULL, &prior) == OCT_OK && prior == 0x55550001ULL);
    BCHK(f, oct_async_context_snapshot(a, &tok) == OCT_OK && tok == 0x99990002ULL);
    BCHK(f, oct_async_context_leave(a, prior) == OCT_OK);
    BCHK(f, oct_async_context_snapshot(a, &tok) == OCT_OK && tok == 0x55550001ULL);

    /* Fulfilled Promise + Microtask Checkpoint */
    oct_value p1 = 0, p_res = 0;
    oct_resolver r1 = 0;
    oct_promise_state_t pst = 99;
    BCHK(f, oct_promise_new(a, &p1, &r1) == OCT_OK && r1 != 0);
    BCHK(f, oct_promise_state(a, p1, &pst, &p_res) == OCT_OK && pst == OCT_PROMISE_PENDING);
    oct_value k_p1 = 0;
    BCHK(f, oct_string_new_utf8(a, "_p1", 3, &k_p1) == OCT_OK);
    BCHK(f, oct_set(a, gobj, k_p1, p1, &ok) == OCT_OK && ok);
    const char *p1_js = "globalThis._p1Out = 0; _p1.then(function(v){ globalThis._p1Out = v + 2; });";
    BCHK(f, oct_eval(a, "p1.js", 5, p1_js, oct_strlen(p1_js), &dv_res) == OCT_OK);
    BCHK(f, oct_promise_resolve(a, r1, oct_value_int32(40)) == OCT_OK);
    /* Double resolve returns OCT_CLOSED */
    BCHK(f, oct_promise_resolve(a, r1, oct_value_int32(99)) == OCT_CLOSED);
    BCHK(f, oct_promise_state(a, p1, &pst, &p_res) == OCT_OK && pst == OCT_PROMISE_FULFILLED);
    BCHK(f, oct_value_get_double(p_res, &d) == OCT_OK && d == 40.0);
    BCHK(f, oct_microtask_checkpoint(a) == OCT_OK);
    BCHK(f, oct_eval(a, "p1c.js", 6, "globalThis._p1Out", 17, &dv_res) == OCT_OK);
    BCHK(f, oct_value_get_double(dv_res, &d) == OCT_OK && d == 42.0);

    /* Rejected Promise + PromiseRejectionHook */
    oct_value p2 = 0, reason_s = 0;
    oct_resolver r2 = 0;
    BCHK(f, oct_promise_new(a, &p2, &r2) == OCT_OK && r2 != 0);
    BCHK(f, oct_string_new_utf8(a, "boom", 4, &reason_s) == OCT_OK);
    BCHK(f, oct_promise_reject(a, r2, reason_s) == OCT_OK);
    BCHK(f, oct_promise_reject(a, r2, reason_s) == OCT_CLOSED);
    BCHK(f, oct_promise_state(a, p2, &pst, &p_res) == OCT_OK && pst == OCT_PROMISE_REJECTED);
    BCHK(f, ahc.rej_unhandled >= 1);
    oct_value k_p2 = 0;
    BCHK(f, oct_string_new_utf8(a, "_p2", 3, &k_p2) == OCT_OK);
    BCHK(f, oct_set(a, gobj, k_p2, p2, &ok) == OCT_OK && ok);
    const char *p2_js = "_p2.catch(function(){});";
    BCHK(f, oct_eval(a, "p2.js", 5, p2_js, oct_strlen(p2_js), &dv_res) == OCT_OK);
    BCHK(f, oct_microtask_checkpoint(a) == OCT_OK);
    BCHK(f, ahc.rej_handled >= 1);

    BCHK(f, oct_set_event_loop_hooks(a, NULL) == OCT_OK);
    BCHK(f, oct_set_promise_rejection_hook(a, NULL, NULL) == OCT_OK);

    /* Modules resolve to the live namespace, including delayed and rejected entries. */
    oct_value mod_p = 0, mod_ns = 0, k_ans = 0, ans_v = 0;
    static const char src[] = "export const ans = await Promise.resolve(42);";
    BCHK(f, oct_eval_module(a, "m1.mjs", 6, src, sizeof(src) - 1, &mod_p) == OCT_OK);
    BCHK(f, oct_promise_state(a, mod_p, &pst, NULL) == OCT_OK && pst == OCT_PROMISE_PENDING);
    BCHK(f, oct_agent_gc(a, OCT_GC_FULL) == OCT_OK);
    BCHK(f, oct_microtask_checkpoint(a) == OCT_OK);
    BCHK(f, oct_promise_state(a, mod_p, &pst, &mod_ns) == OCT_OK && pst == OCT_PROMISE_FULFILLED);
    BCHK(f, oct_string_new_utf8(a, "ans", 3, &k_ans) == OCT_OK);
    BCHK(f, oct_get(a, mod_ns, k_ans, &ans_v) == OCT_OK && oct_value_get_double(ans_v, &d) == OCT_OK && d == 42.0);

    static const char rejected[] = "await Promise.reject(73);";
    BCHK(f, oct_eval_module(a, "fail.mjs", 8, rejected, sizeof(rejected) - 1, &mod_p) == OCT_OK);
    BCHK(f, oct_microtask_checkpoint(a) == OCT_OK);
    BCHK(f, oct_promise_state(a, mod_p, &pst, &ans_v) == OCT_OK && pst == OCT_PROMISE_REJECTED);
    BCHK(f, oct_value_get_double(ans_v, &d) == OCT_OK && d == 73.0);

    oct_value bad_mod_ex = 0;
    BCHK(f, oct_eval_module(a, "bad.mjs", 7, "export const = ;", 16, &mod_p) == OCT_THROWN);
    BCHK(f, oct_take_exception(a, &bad_mod_ex) == OCT_OK && bad_mod_ex != oct_value_undefined());
    static const char sync_src[] = "export const ans = 7 * 6;";
    BCHK(f, oct_eval_module(a, "em.mjs", 6, sync_src, sizeof(sync_src) - 1, &mod_p) == OCT_OK);
    BCHK(f, oct_promise_state(a, mod_p, &pst, &mod_ns) == OCT_OK && pst == OCT_PROMISE_FULFILLED);
    BCHK(f, oct_get(a, mod_ns, k_ans, &ans_v) == OCT_OK && oct_value_get_double(ans_v, &d) == OCT_OK && d == 42.0);

    /* oct_set_module_hooks + oct_import_module */
    oct_module_hooks mh;
    oct_memset(&mh, 0, sizeof(mh));
    mh.size = sizeof(mh);
    mh.resolve = abi_mod_resolve;
    mh.load = abi_mod_load;
    mh.ctx = &ahc;
    BCHK(f, oct_set_module_hooks(a, &mh) == OCT_OK);
    oct_value imp_ns = 0, k_tot = 0;
    BCHK(f, oct_import_module(a, "app:main", 8, &mod_p) == OCT_OK);
    BCHK(f, oct_promise_state(a, mod_p, &pst, NULL) == OCT_OK && pst == OCT_PROMISE_PENDING);
    BCHK(f, oct_microtask_checkpoint(a) == OCT_OK);
    BCHK(f, oct_promise_state(a, mod_p, &pst, &imp_ns) == OCT_OK && pst == OCT_PROMISE_FULFILLED);
    BCHK(f, oct_string_new_utf8(a, "total", 5, &k_tot) == OCT_OK);
    BCHK(f, oct_get(a, imp_ns, k_tot, &ans_v) == OCT_OK && oct_value_get_double(ans_v, &d) == OCT_OK && d == 42.0);
    BCHK(f, oct_set_module_hooks(a, NULL) == OCT_OK);

    /* 6. Browser CSP (`oct_set_ensure_can_compile_strings_hook`, BW6) */
    ahc.csp_calls = 0;
    ahc.csp_block = 1;
    BCHK(f, oct_set_ensure_can_compile_strings_hook(a, abi_csp_hook, &ahc) == OCT_OK);
    oct_value csp_out = 0, ex = 0;
    BCHK(f, oct_eval(a, "csp1.js", 7, "eval('1 + 1')", 13, &csp_out) == OCT_THROWN);
    BCHK(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());
    BCHK(f, oct_eval(a, "csp2.js", 7, "new Function('return 1')()", 26, &csp_out) == OCT_THROWN);
    BCHK(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());
    BCHK(f, ahc.csp_calls >= 2);
    /* Clear CSP hook -> eval succeeds again */
    BCHK(f, oct_set_ensure_can_compile_strings_hook(a, NULL, NULL) == OCT_OK);
    BCHK(f, oct_eval(a, "csp3.js", 7, "eval('20 + 22')", 15, &csp_out) == OCT_OK);
    BCHK(f, oct_value_get_double(csp_out, &d) == OCT_OK && d == 42.0);

    BCHK(f, oct_scope_close(a, &s) == OCT_OK);
    return OCT_OK;
}

static void test_buffers_and_async_suite(int32_t *failures) {
    oct_engine_options eo = { .size = sizeof(eo), .abi_version = OCT_ABI_VERSION };
    oct_cluster_options co;
    oct_memset(&co, 0, sizeof(co));
    co.size = sizeof(co);
    co.shared_memory = 1;
    oct_engine *e = NULL;
    oct_cluster *c = NULL;
    oct_agent *a = NULL;
    BCHK(failures, oct_engine_new(&eo, &e) == OCT_OK);
    BCHK(failures, oct_cluster_new(e, &co, &c) == OCT_OK);
    BCHK(failures, oct_agent_new(c, NULL, &a) == OCT_OK);
    int32_t sub = 0;
    BCHK(failures, oct_agent_run(a, run_buffers_async_suite, &sub, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    *failures += sub;
    BCHK(failures, oct_agent_release(a) == OCT_OK);
    BCHK(failures, oct_cluster_free(c) == OCT_OK);
    BCHK(failures, oct_engine_free(e) == OCT_OK);
}

#undef BCHK
#endif /* OCT_ABITEST_BUFFERS_ASYNC_H */
