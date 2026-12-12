/* abitest_host.h: C11 conformance tests for Native Classes (EM5/K18), Realms,
   WindowProxy, HTML §11.6 Script Contexts, Serialization, Images, Inspector CDP,
   Debugger, CPU Profiler, Heap Snapshot, Alloc Tracking, Trace Events, Crash Hook,
   Interrupts, Posted Tasks, and Agent Termination/Closed Info (fid = 4). */
#ifndef OCT_ABITEST_HOST_H
#define OCT_ABITEST_HOST_H

#include "abitest_common.h"

#define HCHK(f, ok) check_f((f), 4, (ok))

typedef struct {
    oct_member ref;
    uint64_t magic;
} dom_node_ext;

static int32_t g_trace_calls = 0;
static int32_t g_trace_visit_ok = 0;
static int32_t g_trace_eval_blocked = 0;
static int32_t g_trace_wrap_rejected = 0;
static int32_t g_finalize_calls = 0;
static oct_agent *g_trace_agent = NULL;

static void abi_dom_trace(oct_visitor *v, void *raw_ext) {
    dom_node_ext *ext = (dom_node_ext *)raw_ext;
    __atomic_fetch_add(&g_trace_calls, 1, __ATOMIC_ACQ_REL);
    if (ext != NULL && oct_visit(v, &ext->ref) == OCT_OK) {
        __atomic_fetch_add(&g_trace_visit_ok, 1, __ATOMIC_ACQ_REL);
    }
    /* [B-1]: u64 wraparound pointer MUST return OCT_INVALID_ARGUMENT without crashing! */
    oct_member *wrap_m = (oct_member *)(uintptr_t)0xFFFFFFFFFFFFFFF8ULL;
    if (oct_visit(v, wrap_m) == OCT_INVALID_ARGUMENT) {
        __atomic_fetch_add(&g_trace_wrap_rejected, 1, __ATOMIC_ACQ_REL);
    }
    /* EM5: inside-only oct_eval called during GC tracing MUST return OCT_NOT_INSIDE! */
    if (g_trace_agent != NULL) {
        oct_value tmp = 0;
        if (oct_eval(g_trace_agent, "em5.js", 6, "1", 1, &tmp) == OCT_NOT_INSIDE) {
            __atomic_fetch_add(&g_trace_eval_blocked, 1, __ATOMIC_ACQ_REL);
        }
    }
}

static void abi_dom_finalize(void *ctx, void *raw_ext) {
    (void)ctx;
    (void)raw_ext;
    __atomic_fetch_add(&g_finalize_calls, 1, __ATOMIC_ACQ_REL);
}

static void abi_dummy_crash_hook(
    void *ctx,
    uint32_t code,
    const char *file,
    size_t file_len,
    uint32_t line,
    uint32_t col,
    const char *msg,
    size_t msg_len
) {
    (void)ctx;
    (void)code;
    (void)file;
    (void)file_len;
    (void)line;
    (void)col;
    (void)msg;
    (void)msg_len;
}

static int32_t g_access_check_calls = 0;
static uint32_t g_ac_last_caller = 0;
static uint32_t g_ac_last_target = 0;
static uint32_t g_ac_last_op = 99;

static int32_t abi_access_check(void *ctx, uint32_t caller_origin, uint32_t target_origin, uint32_t op) {
    (void)ctx;
    __atomic_store_n(&g_ac_last_caller, caller_origin, __ATOMIC_RELEASE);
    __atomic_store_n(&g_ac_last_target, target_origin, __ATOMIC_RELEASE);
    __atomic_store_n(&g_ac_last_op, op, __ATOMIC_RELEASE);
    __atomic_fetch_add(&g_access_check_calls, 1, __ATOMIC_ACQ_REL);
    return (caller_origin == target_origin) ? 1 : 0;
}

typedef struct {
    char buf[8192];
    size_t len;
    int32_t msgs;
} cdp_recv_buf;

static void abi_cdp_send(void *raw_ctx, const char *json, size_t len) {
    cdp_recv_buf *cb = (cdp_recv_buf *)raw_ctx;
    cb->msgs++;
    if (cb->len + len < sizeof(cb->buf)) {
        oct_memcpy(cb->buf + cb->len, json, len);
        cb->len += len;
        cb->buf[cb->len] = '\0';
    }
}

static int32_t g_post_calls = 0;
static void abi_post_cb(void *ctx, oct_agent *a) {
    (void)a;
    int32_t *cnt = (int32_t *)ctx;
    if (cnt != NULL) {
        __atomic_fetch_add(cnt, 1, __ATOMIC_ACQ_REL);
    }
}

static int32_t g_int_calls = 0;
static oct_status abi_interrupt_cb(void *ctx, oct_agent *a) {
    (void)a;
    int32_t *cnt = (int32_t *)ctx;
    if (cnt != NULL) {
        __atomic_fetch_add(cnt, 1, __ATOMIC_ACQ_REL);
    }
    return OCT_OK;
}

typedef struct {
    size_t total_bytes;
    uint32_t calls;
    uint8_t head[64];
    size_t head_len;
} abi_stream_counter;

static oct_status abi_count_writer(void *raw_ctx, const void *data, size_t len) {
    abi_stream_counter *sc = (abi_stream_counter *)raw_ctx;
    sc->calls++;
    const uint8_t *p = (const uint8_t *)data;
    for (size_t i = 0; i < len && sc->head_len < sizeof(sc->head); i++) {
        sc->head[sc->head_len++] = p[i];
    }
    sc->total_bytes += len;
    return OCT_OK;
}

typedef struct {
    int32_t failures;
    oct_class_id cluster_cls_id;
    abi_writer_buf ser_buf;
    abi_writer_buf prof_buf;
    abi_stream_counter snap_cnt;
} host_suite_ctx;

static oct_status run_host_suite(void *raw_ctx, oct_agent *a) {
    host_suite_ctx *hc = (host_suite_ctx *)raw_ctx;
    int32_t *f = &hc->failures;
    oct_scope s;
    HCHK(f, oct_scope_open(a, &s) == OCT_OK);

    /* 1. EM5 negative: oct_visit outside GC trace MUST fail cleanly! */
    oct_member fake_m = { .slot_pin = 0 };
    HCHK(f, oct_visit(NULL, &fake_m) == OCT_INVALID_ARGUMENT);
    HCHK(f, oct_visit((oct_visitor *)a, NULL) == OCT_INVALID_ARGUMENT);
    HCHK(f, oct_visit((oct_visitor *)a, &fake_m) == OCT_NOT_INSIDE);

    /* 2. Native Classes (Cluster class + Batch register + NativeNew + AllocOld + K18 + EM5 Trace) */
    __atomic_store_n(&g_trace_calls, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&g_trace_visit_ok, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&g_trace_eval_blocked, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&g_trace_wrap_rejected, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&g_finalize_calls, 0, __ATOMIC_RELEASE);
    g_trace_agent = a;

    oct_class_descriptor descs[2];
    oct_memset(descs, 0, sizeof(descs));
    descs[0].size = sizeof(oct_class_descriptor);
    descs[0].name = "DomDda";
    descs[0].name_len = 6;
    descs[0].slot_count = 1;
    descs[0].flags = OCT_CLASS_HTMLDDA;

    descs[1].size = sizeof(oct_class_descriptor);
    descs[1].name = "DomBase";
    descs[1].name_len = 7;
    descs[1].slot_count = 2;
    descs[1].external_bytes = (uint32_t)sizeof(dom_node_ext);
    descs[1].trace = abi_dom_trace;
    descs[1].finalize = abi_dom_finalize;

    oct_class_id batch_ids[2] = { 0, 0 };
    HCHK(f, oct_class_register_batch(a, descs, 2, batch_ids) == OCT_OK);
    oct_class_id dda_id = batch_ids[0];
    oct_class_id base_id = batch_ids[1];
    HCHK(f, base_id != 0 && dda_id != 0 && base_id != dda_id);

    /* [B-10]: Multi-branch sibling hierarchy batch under trailing base_id ("DomBase") */
    oct_class_descriptor branches[2];
    oct_memset(branches, 0, sizeof(branches));
    branches[0].size = sizeof(oct_class_descriptor);
    branches[0].name = "DomBranchA";
    branches[0].name_len = 10;
    branches[0].parent_id = base_id;
    branches[0].slot_count = 2;
    branches[0].external_bytes = (uint32_t)sizeof(dom_node_ext);
    branches[1].size = sizeof(oct_class_descriptor);
    branches[1].name = "DomBranchB";
    branches[1].name_len = 10;
    branches[1].parent_id = base_id;
    branches[1].slot_count = 2;
    branches[1].external_bytes = (uint32_t)sizeof(dom_node_ext);
    oct_class_id branch_ids[2] = { 0, 0 };
    HCHK(f, oct_class_register_batch(a, branches, 2, branch_ids) == OCT_OK);
    HCHK(f, branch_ids[0] != 0 && branch_ids[1] != 0 && branch_ids[0] != branch_ids[1]);

    oct_value inst_young = 0, inst_old = 0, inst_cluster = 0, inst_dda = 0, inst_ba = 0, inst_bb = 0;
    HCHK(f, oct_native_new(a, NULL, base_id, &inst_young) == OCT_OK);
    HCHK(f, oct_alloc_old(a, NULL, base_id, &inst_old) == OCT_OK);
    HCHK(f, oct_native_new(a, NULL, hc->cluster_cls_id, &inst_cluster) == OCT_OK);
    HCHK(f, oct_native_new(a, NULL, dda_id, &inst_dda) == OCT_OK);
    HCHK(f, oct_native_new(a, NULL, branch_ids[0], &inst_ba) == OCT_OK);
    HCHK(f, oct_native_new(a, NULL, branch_ids[1], &inst_bb) == OCT_OK);
    /* Brand-range inheritance check: both sibling branches pass oct_native_external for parent DomBase! */
    void *ba_ext = NULL, *bb_ext = NULL;
    HCHK(f, oct_native_external(a, inst_ba, base_id, &ba_ext) == OCT_OK && ba_ext != NULL);
    HCHK(f, oct_native_external(a, inst_bb, base_id, &bb_ext) == OCT_OK && bb_ext != NULL);

    /* [B-10]: OCT_CLASS_HTMLDDA JS semantics (`typeof === 'undefined'`, falsy, `== null`, `!== null`)! */
    oct_value g_dda = 0, k_dda = 0, dda_res = 0;
    bool dda_ok = false, dda_bool = false;
    HCHK(f, oct_realm_global(a, NULL, &g_dda) == OCT_OK);
    HCHK(f, oct_string_new_utf8(a, "_dda", 4, &k_dda) == OCT_OK);
    HCHK(f, oct_set(a, g_dda, k_dda, inst_dda, &dda_ok) == OCT_OK && dda_ok);
    const char *dda_js = "typeof _dda === 'undefined' && !_dda && _dda == null && _dda !== null && Boolean(_dda) === false";
    HCHK(f, oct_eval(a, "dda.js", 6, dda_js, oct_strlen(dda_js), &dda_res) == OCT_OK);
    HCHK(f, oct_value_get_bool(dda_res, &dda_bool) == OCT_OK && dda_bool == true);

    /* Internal slots get/set + OOB rejection (including hidden bag slot at index == slot_count!) */
    HCHK(f, oct_native_set_slot(a, inst_young, 0, oct_value_int32(777)) == OCT_OK);
    HCHK(f, oct_native_set_slot(a, inst_young, 2, oct_value_int32(1)) == OCT_INVALID_ARGUMENT);
    HCHK(f, oct_native_set_slot(a, inst_young, 9, oct_value_int32(1)) == OCT_INVALID_ARGUMENT);
    oct_value slot0 = 0;
    double d = 0.0;
    HCHK(f, oct_native_get_slot(a, inst_young, 0, &slot0) == OCT_OK && oct_value_get_double(slot0, &d) == OCT_OK && d == 777.0);
    HCHK(f, oct_native_get_slot(a, inst_young, 2, &slot0) == OCT_INVALID_ARGUMENT);
    HCHK(f, oct_native_get_slot(a, inst_young, 9, &slot0) == OCT_INVALID_ARGUMENT);

    /* External payload + K18 oct_member_set / moving-GC survival / oct_member_get + [B-1] wraparound + [B-4] forgery isolation */
    void *ext_p = NULL, *ext_old_p = NULL;
    HCHK(f, oct_native_external(a, inst_young, base_id, &ext_p) == OCT_OK && ext_p != NULL);
    HCHK(f, oct_native_external(a, inst_old, base_id, &ext_old_p) == OCT_OK && ext_old_p != NULL);
    void *wrong_ext = NULL;
    HCHK(f, oct_native_external(a, inst_young, dda_id, &wrong_ext) == OCT_INVALID_ARGUMENT);
    dom_node_ext *dext = (dom_node_ext *)ext_p;
    dom_node_ext *dext_old = (dom_node_ext *)ext_old_p;
    dext->magic = 0xDEADBEEF12345678ULL;

    oct_value p_guard = 0;
    oct_resolver r_guard = 0;
    HCHK(f, oct_promise_new(a, &p_guard, &r_guard) == OCT_OK && r_guard != 0);

    oct_value payload_str = 0;
    HCHK(f, oct_string_new_utf8(a, "survived_gc", 11, &payload_str) == OCT_OK);
    HCHK(f, oct_member_set(a, inst_young, &dext->ref, payload_str) == OCT_OK);
    /* Out-of-bounds & [B-1] wraparound oct_member pointers rejected cleanly without crash */
    oct_member *wrap_m = (oct_member *)(uintptr_t)0xFFFFFFFFFFFFFFF8ULL;
    HCHK(f, oct_member_set(a, inst_young, &fake_m, payload_str) == OCT_INVALID_ARGUMENT);
    HCHK(f, oct_member_get(a, inst_young, &fake_m, &slot0) == OCT_INVALID_ARGUMENT);
    HCHK(f, oct_member_set(a, inst_young, wrap_m, payload_str) == OCT_INVALID_ARGUMENT);
    HCHK(f, oct_member_get(a, inst_young, wrap_m, &slot0) == OCT_INVALID_ARGUMENT);

    /* [B-4]: forging/copying raw slot_pin bytes MUST NEVER read or corrupt unrelated pins or other instances! */
    dext_old->ref.slot_pin = dext->ref.slot_pin;
    dext->ref.slot_pin = 1;
    oct_value forged_read = 0;
    HCHK(f, oct_member_get(a, inst_old, &dext_old->ref, &forged_read) == OCT_OK && forged_read == oct_value_undefined());
    HCHK(f, oct_member_set(a, inst_old, &dext_old->ref, oct_value_int32(123)) == OCT_OK);
    oct_promise_state_t pg_st = 99;
    HCHK(f, oct_promise_state(a, p_guard, &pg_st, NULL) == OCT_OK && pg_st == OCT_PROMISE_PENDING);
    HCHK(f, oct_promise_resolve(a, r_guard, oct_value_undefined()) == OCT_OK);

    /* Trigger Full Moving GC -> invokes abi_dom_trace + oct_visit + [B-1] wrap check + EM5 check + preserves moved string! */
    HCHK(f, oct_agent_gc(a, OCT_GC_MINOR) == OCT_OK);
    HCHK(f, oct_agent_gc(a, OCT_GC_MAJOR) == OCT_OK);
    HCHK(f, oct_agent_gc(a, OCT_GC_FULL) == OCT_OK);
    HCHK(f, oct_agent_gc(a, 99) == OCT_INVALID_ARGUMENT);
    g_trace_agent = NULL;

    HCHK(f, __atomic_load_n(&g_trace_calls, __ATOMIC_ACQUIRE) > 0);
    HCHK(f, __atomic_load_n(&g_trace_visit_ok, __ATOMIC_ACQUIRE) > 0);
    HCHK(f, __atomic_load_n(&g_trace_eval_blocked, __ATOMIC_ACQUIRE) > 0);
    HCHK(f, __atomic_load_n(&g_trace_wrap_rejected, __ATOMIC_ACQUIRE) > 0);

    oct_value after_gc = 0;
    const char *vp = NULL;
    size_t vl = 0;
    HCHK(f, oct_member_get(a, inst_young, &dext->ref, &after_gc) == OCT_OK);
    HCHK(f, oct_string_view(a, after_gc, &vp, &vl) == OCT_OK && vl == 11 && oct_memcmp(vp, "survived_gc", 11) == 0);

    oct_stats stats;
    oct_memset(&stats, 0, sizeof(stats));
    stats.size = sizeof(stats);
    HCHK(f, oct_agent_stats(a, &stats) == OCT_OK);
    HCHK(f, stats.native_classes >= 3 && stats.trace_visited > 0 && stats.heap_lost == 0);
    stats.size = 8;
    HCHK(f, oct_agent_stats(a, &stats) == OCT_INVALID_ARGUMENT);
    stats.size = sizeof(stats) + 8;
    HCHK(f, oct_agent_stats(a, &stats) == OCT_VERSION);

    /* 3. Realms, WindowProxy, Origin Key, AccessCheckHooks, HTML §11.6 */
    oct_realm *primary_r = NULL, *r_a = NULL, *r_b = NULL;
    HCHK(f, oct_current_realm(a, &primary_r) == OCT_OK && primary_r != NULL);
    HCHK(f, oct_realm_set_host_data(a, primary_r, 0x1122334455667788ULL) == OCT_OK);
    uint64_t hd = 0;
    HCHK(f, oct_realm_get_host_data(a, primary_r, &hd) == OCT_OK && hd == 0x1122334455667788ULL);
    HCHK(f, oct_realm_set_origin_key(a, primary_r, 100) == OCT_OK);

    oct_realm_options ro_a = { .size = sizeof(ro_a), .origin_key = 100, .host_data = 0xAA01ULL };
    oct_realm_options ro_b = { .size = sizeof(ro_b), .origin_key = 200, .host_data = 0xBB02ULL };
    HCHK(f, oct_realm_new(a, &ro_a, &r_a) == OCT_OK && r_a != NULL);
    HCHK(f, oct_realm_new(a, &ro_b, &r_b) == OCT_OK && r_b != NULL);
    HCHK(f, oct_realm_get_host_data(a, r_a, &hd) == OCT_OK && hd == 0xAA01ULL);
    HCHK(f, oct_realm_get_host_data(a, r_b, &hd) == OCT_OK && hd == 0xBB02ULL);

    oct_value g_main = 0, g_a = 0, g_b = 0, wp = 0;
    HCHK(f, oct_realm_global(a, primary_r, &g_main) == OCT_OK);
    HCHK(f, oct_realm_global(a, r_a, &g_a) == OCT_OK);
    HCHK(f, oct_realm_global(a, r_b, &g_b) == OCT_OK);

    oct_value k_page = 0, v_pa = 0, v_pb = 0, k_wp = 0;
    bool ok = false;
    HCHK(f, oct_string_new_utf8(a, "page", 4, &k_page) == OCT_OK);
    HCHK(f, oct_string_new_utf8(a, "A", 1, &v_pa) == OCT_OK);
    HCHK(f, oct_string_new_utf8(a, "B", 1, &v_pb) == OCT_OK);
    HCHK(f, oct_string_new_utf8(a, "_wp", 3, &k_wp) == OCT_OK);
    HCHK(f, oct_set(a, g_a, k_page, v_pa, &ok) == OCT_OK && ok);
    HCHK(f, oct_set(a, g_b, k_page, v_pb, &ok) == OCT_OK && ok);

    HCHK(f, oct_window_proxy_new(a, g_a, &wp) == OCT_OK);
    HCHK(f, oct_set(a, g_main, k_wp, wp, &ok) == OCT_OK && ok);
    oct_value wp_res = 0;
    bool bval = false;
    HCHK(f, oct_eval(a, "wp1.js", 6, "_wp.page === 'A'", 16, &wp_res) == OCT_OK);
    HCHK(f, oct_value_get_bool(wp_res, &bval) == OCT_OK && bval == true);

    /* Swap to cross-origin Realm B + install oct_agent_set_hooks / oct_realm_set_hooks */
    HCHK(f, oct_window_proxy_swap(a, wp, g_b) == OCT_OK);
    __atomic_store_n(&g_access_check_calls, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&g_ac_last_caller, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&g_ac_last_target, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&g_ac_last_op, 99, __ATOMIC_RELEASE);
    oct_hooks hk;
    oct_memset(&hk, 0, sizeof(hk));
    hk.size = sizeof(hk);
    hk.access_check = abi_access_check;
    HCHK(f, oct_agent_set_hooks(a, &hk) == OCT_OK);
    HCHK(f, oct_realm_set_hooks(a, r_b, &hk) == OCT_OK);
    const char *xorig_js = "(function(){ try { void _wp.page; return false; } catch (e) { return true; } })()";
    HCHK(f, oct_eval(a, "wp2.js", 6, xorig_js, oct_strlen(xorig_js), &wp_res) == OCT_OK);
    HCHK(f, oct_value_get_bool(wp_res, &bval) == OCT_OK && bval == true);
    HCHK(f, __atomic_load_n(&g_access_check_calls, __ATOMIC_ACQUIRE) > 0);
    /* [B-9]: access_check MUST receive exact origin_keys (100, 200) and op == 0! */
    HCHK(f, __atomic_load_n(&g_ac_last_caller, __ATOMIC_ACQUIRE) == 100);
    HCHK(f, __atomic_load_n(&g_ac_last_target, __ATOMIC_ACQUIRE) == 200);
    HCHK(f, __atomic_load_n(&g_ac_last_op, __ATOMIC_ACQUIRE) == 0);
    /* Align origin_key -> Realm B readable! */
    HCHK(f, oct_realm_set_origin_key(a, r_b, 100) == OCT_OK);
    HCHK(f, oct_eval(a, "wp3.js", 6, "_wp.page === 'B'", 16, &wp_res) == OCT_OK);
    HCHK(f, oct_value_get_bool(wp_res, &bval) == OCT_OK && bval == true);
    HCHK(f, oct_realm_set_hooks(a, r_b, NULL) == OCT_OK);
    HCHK(f, oct_agent_set_hooks(a, NULL) == OCT_OK);

    /* HTML §11.6 Script Entry/Incumbent/Context Stack */
    oct_realm *er = NULL, *ir = NULL;
    HCHK(f, oct_prepare_to_run_script(a, r_a) == OCT_OK);
    HCHK(f, oct_entry_realm(a, &er) == OCT_OK && er == r_a);
    HCHK(f, oct_push_script_context(a, r_b, 0x13572468ULL) == OCT_OK);
    uint64_t act_sw = 0;
    HCHK(f, oct_active_script(a, &act_sw) == OCT_OK && act_sw == 0x13572468ULL);
    HCHK(f, oct_incumbent_realm(a, &ir) == OCT_OK && ir == r_b);
    HCHK(f, oct_skip_incumbent_add(a, 1) == OCT_OK);
    HCHK(f, oct_skip_incumbent_add(a, -1) == OCT_OK);
    HCHK(f, oct_skip_incumbent_add(a, -1) == OCT_INVALID_ARGUMENT); /* underflow rejected */
    HCHK(f, oct_pop_script_context(a) == OCT_OK);
    HCHK(f, oct_pop_script_context(a) == OCT_INVALID_ARGUMENT); /* empty pop rejected */
    HCHK(f, oct_clean_up_after_running_script(a, r_b) == OCT_INVALID_ARGUMENT); /* wrong realm */
    HCHK(f, oct_clean_up_after_running_script(a, r_a) == OCT_OK);
    HCHK(f, oct_clean_up_after_running_script(a, r_a) == OCT_INVALID_ARGUMENT); /* unbalanced */

    /* 4. Structured Serialization & Deserialization */
    oct_value src_obj = 0, deser_obj = 0;
    const char *ser_src = "({ num: 42, label: 'octavian', list: [1, 2, 3] })";
    HCHK(f, oct_eval(a, "ser.js", 6, ser_src, oct_strlen(ser_src), &src_obj) == OCT_OK);
    oct_memset(&hc->ser_buf, 0, sizeof(hc->ser_buf));
    HCHK(f, oct_serialize(a, src_obj, NULL, 0, OCT_SERIALIZE_FOR_STORAGE, abi_collect_writer, &hc->ser_buf) == OCT_OK);
    HCHK(f, hc->ser_buf.len >= 8 && !hc->ser_buf.overflow);
    HCHK(f, oct_deserialize(a, primary_r, hc->ser_buf.buf, hc->ser_buf.len, OCT_SERIALIZE_FOR_STORAGE, &deser_obj) == OCT_OK);
    oct_value k_num = 0, v_num = 0;
    HCHK(f, oct_string_new_utf8(a, "num", 3, &k_num) == OCT_OK);
    HCHK(f, oct_get(a, deser_obj, k_num, &v_num) == OCT_OK && oct_value_get_double(v_num, &d) == OCT_OK && d == 42.0);
    /* Corrupted magic bytes rejected cleanly with OCT_VERSION */
    const uint8_t bad_ser[8] = { 'B', 'A', 'D', '!', 0, 0, 0, 0 };
    HCHK(f, oct_deserialize(a, NULL, bad_ser, 8, 0, &deser_obj) == OCT_VERSION);

    /* [B-3]: oct_serialize with non-empty transfer array (transferring an ArrayBuffer under GC!) */
    oct_value xfer_ab = 0, xfer_out = 0;
    HCHK(f, oct_arraybuffer_new(a, 8, 0, &xfer_ab) == OCT_OK);
    void *xp = NULL;
    size_t xl = 0;
    HCHK(f, oct_arraybuffer_data(a, xfer_ab, &xp, &xl) == OCT_OK && xp != NULL && xl == 8);
    ((uint8_t *)xp)[0] = 0x5A;
    ((uint8_t *)xp)[7] = 0xA5;
    oct_value xfer_list[1] = { xfer_ab };
    oct_memset(&hc->ser_buf, 0, sizeof(hc->ser_buf));
    HCHK(f, oct_serialize(a, xfer_ab, xfer_list, 1, 0, abi_collect_writer, &hc->ser_buf) == OCT_OK);
    HCHK(f, hc->ser_buf.len >= 8 && !hc->ser_buf.overflow);
    /* Source buffer MUST be detached after transfer; deserialized buffer retains transferred bytes! */
    HCHK(f, oct_arraybuffer_data(a, xfer_ab, &xp, &xl) == OCT_INVALID_ARGUMENT);
    HCHK(f, oct_deserialize(a, primary_r, hc->ser_buf.buf, hc->ser_buf.len, 0, &xfer_out) == OCT_OK);
    HCHK(f, oct_arraybuffer_data(a, xfer_out, &xp, &xl) == OCT_OK && xp != NULL && xl == 8 && ((uint8_t *)xp)[0] == 0x5A && ((uint8_t *)xp)[7] == 0xA5);

    /* This agent owns multiple realms and native pointers. They cannot cross the image boundary. */
    HCHK(f, oct_image_capture(a, 0, abi_collect_writer, &hc->ser_buf) == OCT_UNSUPPORTED);

    /* 6. Inspector CDP Connect / Dispatch / Close */
    static cdp_recv_buf cdp_out;
    oct_memset(&cdp_out, 0, sizeof(cdp_out));
    oct_session *sess = NULL;
    HCHK(f, oct_inspector_connect(a, abi_cdp_send, &cdp_out, &sess) == OCT_OK && sess != NULL);
    const char *cdp_msg = "{\"id\":1,\"method\":\"Runtime.evaluate\",\"params\":{\"expression\":\"40 + 2\"}}";
    HCHK(f, oct_inspector_dispatch(sess, cdp_msg, oct_strlen(cdp_msg)) == OCT_OK);
    HCHK(f, cdp_out.msgs >= 1 && oct_mem_contains(cdp_out.buf, cdp_out.len, "42"));
    HCHK(f, oct_inspector_close(sess) == OCT_OK);
    HCHK(f, oct_inspector_close(sess) == OCT_CLOSED);
    HCHK(f, oct_inspector_dispatch(sess, cdp_msg, oct_strlen(cdp_msg)) == OCT_CLOSED);

    /* 7. Debugger Attach/SetBreakpoint/Step/Resume/RemoveBreakpoint/Detach */
    uint32_t bp_id = 0;
    HCHK(f, oct_debugger_step(a, OCT_STEP_OVER) == OCT_CLOSED); /* detached */
    HCHK(f, oct_debugger_attach(a) == OCT_OK);
    oct_script *dbg_scr = NULL;
    const char *dbg_src = "function dbgFn() {\n  let x = 20;\n  return x + 22;\n}\ndbgFn();\n";
    HCHK(f, oct_script_compile(a, "https://dbg.test/app.js", 23, dbg_src, oct_strlen(dbg_src), &dbg_scr) == OCT_OK);
    HCHK(f, oct_debugger_set_breakpoint(a, "https://dbg.test/app.js", 23, 2, 1, &bp_id) == OCT_OK && bp_id != 0);
    HCHK(f, oct_debugger_step(a, OCT_STEP_INTO) == OCT_OK);
    HCHK(f, oct_debugger_step(a, OCT_STEP_OVER) == OCT_OK);
    HCHK(f, oct_debugger_step(a, OCT_STEP_OUT) == OCT_OK);
    HCHK(f, oct_debugger_step(a, 99) == OCT_INVALID_ARGUMENT);
    HCHK(f, oct_debugger_resume(a) == OCT_OK);
    HCHK(f, oct_debugger_remove_breakpoint(a, bp_id) == OCT_OK);
    HCHK(f, oct_debugger_remove_breakpoint(a, bp_id) == OCT_INVALID_ARGUMENT);
    HCHK(f, oct_script_free(a, dbg_scr) == OCT_OK);
    HCHK(f, oct_debugger_detach(a) == OCT_OK);

    /* 8. CPU Profiler, Heap Snapshot, Allocation Tracking */
    HCHK(f, oct_alloc_tracking(a, true) == OCT_OK);
    HCHK(f, oct_profiler_start(a, 1000) == OCT_OK);
    HCHK(f, oct_eval(a, "work.js", 7, "let s = 0; for (let i = 0; i < 50; i++) s += i; s;", 50, &wp_res) == OCT_OK);
    oct_memset(&hc->prof_buf, 0, sizeof(hc->prof_buf));
    HCHK(f, oct_profiler_stop(a, abi_collect_writer, &hc->prof_buf) == OCT_OK);
    HCHK(f, hc->prof_buf.len > 2 && hc->prof_buf.buf[0] == '{');

    oct_memset(&hc->snap_cnt, 0, sizeof(hc->snap_cnt));
    HCHK(f, oct_heap_snapshot(a, abi_count_writer, &hc->snap_cnt) == OCT_OK);
    HCHK(f, hc->snap_cnt.total_bytes > 2 && hc->snap_cnt.head_len > 0 && hc->snap_cnt.head[0] == '{');
    HCHK(f, oct_alloc_tracking(a, false) == OCT_OK);

    HCHK(f, oct_scope_close(a, &s) == OCT_OK);
    return OCT_OK;
}

static oct_status run_post_drain_noop(void *ctx, oct_agent *a) {
    (void)ctx;
    (void)a;
    return OCT_OK;
}

static oct_status run_soft_deadline_eval(void *raw_ctx, oct_agent *a) {
    int32_t *f = (int32_t *)raw_ctx;
    oct_scope s;
    HCHK(f, oct_scope_open(a, &s) == OCT_OK);
    oct_value res = 0;
    const char *spin = "for (;;) {}";
    oct_status st = oct_eval(a, "soft.js", 7, spin, oct_strlen(spin), &res);
    HCHK(f, st == OCT_THROWN);
    oct_value ex = 0;
    HCHK(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());
    HCHK(f, oct_scope_close(a, &s) == OCT_OK);
    return OCT_OK;
}

static oct_status run_terminate_eval(void *raw_ctx, oct_agent *a) {
    int32_t *f = (int32_t *)raw_ctx;
    oct_scope s;
    HCHK(f, oct_scope_open(a, &s) == OCT_OK);
    /* Self-request interrupt & immediate terminate from inside callback to exercise both symbols cleanly. */
    HCHK(f, oct_agent_terminate(a) == OCT_OK);
    oct_value res = 0;
    oct_status st = oct_eval(a, "term.js", 7, "for (;;) {}", 11, &res);
    HCHK(f, st == OCT_TERMINATED || st == OCT_CLOSED);
    HCHK(f, oct_scope_close(a, &s) == OCT_OK);
    return OCT_TERMINATED;
}

typedef struct {
    int32_t failures;
    oct_session *sess;
    cdp_recv_buf *out;
} foreign_cdp_ctx;

static oct_status run_connect_foreign_cdp(void *raw_ctx, oct_agent *a) {
    foreign_cdp_ctx *fc = (foreign_cdp_ctx *)raw_ctx;
    HCHK(&fc->failures, oct_inspector_connect(a, abi_cdp_send, fc->out, &fc->sess) == OCT_OK && fc->sess != NULL);
    return OCT_OK;
}

static oct_status run_close_foreign_cdp(void *raw_ctx, oct_agent *a) {
    (void)a;
    foreign_cdp_ctx *fc = (foreign_cdp_ctx *)raw_ctx;
    HCHK(&fc->failures, oct_inspector_close(fc->sess) == OCT_OK);
    return OCT_OK;
}

typedef struct {
    int32_t failures;
    abi_writer_buf ser_buf;
} gc_stress_ctx;

static oct_status run_moving_gc_stress_b3(void *raw_ctx, oct_agent *a) {
    gc_stress_ctx *sc = (gc_stress_ctx *)raw_ctx;
    int32_t *f = &sc->failures;
    oct_scope s;
    HCHK(f, oct_scope_open(a, &s) == OCT_OK);
    oct_class_descriptor desc;
    oct_memset(&desc, 0, sizeof(desc));
    desc.size = sizeof(desc);
    desc.name = "StressNode";
    desc.name_len = 10;
    desc.slot_count = 1;
    desc.external_bytes = (uint32_t)sizeof(dom_node_ext);
    oct_class_id cid = 0;
    HCHK(f, oct_class_register_batch(a, &desc, 1, &cid) == OCT_OK && cid != 0);
    /* [B-3]: Repeated oct_native_new + oct_serialize(transfer) under StressEvacuateAll! */
    for (int i = 0; i < 8; i++) {
        oct_value inst = 0, ab = 0, out_ab = 0;
        HCHK(f, oct_native_new(a, NULL, cid, &inst) == OCT_OK);
        HCHK(f, oct_native_set_slot(a, inst, 0, oct_value_int32(i + 1)) == OCT_OK);
        HCHK(f, oct_arraybuffer_new(a, 16, 0, &ab) == OCT_OK);
        void *bp = NULL;
        size_t bl = 0;
        HCHK(f, oct_arraybuffer_data(a, ab, &bp, &bl) == OCT_OK && bp != NULL && bl == 16);
        ((uint8_t *)bp)[0] = (uint8_t)(0x40 + i);
        oct_value xfer[1] = { ab };
        oct_memset(&sc->ser_buf, 0, sizeof(sc->ser_buf));
        HCHK(f, oct_serialize(a, ab, xfer, 1, 0, abi_collect_writer, &sc->ser_buf) == OCT_OK);
        HCHK(f, oct_deserialize(a, NULL, sc->ser_buf.buf, sc->ser_buf.len, 0, &out_ab) == OCT_OK);
        HCHK(f, oct_arraybuffer_data(a, out_ab, &bp, &bl) == OCT_OK && bp != NULL && ((uint8_t *)bp)[0] == (uint8_t)(0x40 + i));
    }
    oct_stats st;
    oct_memset(&st, 0, sizeof(st));
    st.size = sizeof(st);
    HCHK(f, oct_agent_stats(a, &st) == OCT_OK && st.heap_lost == 0);
    HCHK(f, oct_scope_close(a, &s) == OCT_OK);
    return OCT_OK;
}

/* Keep large output off the engine thread's stack. */
static uint8_t snapshot_bytes[4 * 1024 * 1024];

static oct_status save_snapshot(void *ctx, const void *data, size_t len) {
    size_t *written = (size_t *)ctx;
    if (len > sizeof(snapshot_bytes) - *written) return OCT_OUT_OF_MEMORY;
    oct_memcpy(snapshot_bytes + *written, data, len);
    *written += len;
    return OCT_OK;
}

typedef struct {
    int32_t failures;
    size_t written;
} image_test;

static oct_status capture_order(void *ctx, oct_agent *a) {
    image_test *t = (image_test *)ctx;
    int32_t *f = &t->failures;
    oct_scope s;
    oct_value result = 0;
    static abi_writer_buf trace;
    static const char src[] = "Promise.resolve(2).then(n => { globalThis.taxed = x => x + n; })";
    HCHK(f, oct_scope_open(a, &s) == OCT_OK);
    HCHK(f, oct_image_capture(a, 1, save_snapshot, &t->written) == OCT_INVALID_ARGUMENT);
    HCHK(f, oct_eval(a, "boot.js", 7, src, sizeof(src) - 1, &result) == OCT_OK);
    HCHK(f, oct_image_capture(a, 0, save_snapshot, &t->written) == OCT_BUSY && t->written == 0);
    trace.len = 0;
    HCHK(f, oct_agent_trace_counters(a, abi_collect_writer, &trace) == OCT_OK);
    HCHK(f, oct_mem_contains((const char *)trace.buf, trace.len, "\"pendingMicrotasks\":1"));
    HCHK(f, oct_microtask_checkpoint(a) == OCT_OK);
    trace.len = 0;
    HCHK(f, oct_agent_trace_counters(a, abi_collect_writer, &trace) == OCT_OK);
    HCHK(f, oct_mem_contains((const char *)trace.buf, trace.len, "\"pendingMicrotasks\":0"));
    HCHK(f, oct_mem_contains((const char *)trace.buf, trace.len, "\"ph\":\"C\""));
    HCHK(f, !oct_mem_contains((const char *)trace.buf, trace.len, "\"ts\":0,"));
    HCHK(f, oct_scope_close(a, &s) == OCT_OK);
    return oct_image_capture(a, 0, save_snapshot, &t->written);
}

static oct_status check_order(void *ctx, oct_agent *a) {
    int32_t *f = (int32_t *)ctx;
    oct_scope s;
    oct_value result = 0;
    int32_t amount = 0;
    HCHK(f, oct_scope_open(a, &s) == OCT_OK);
    HCHK(f, oct_agent_gc(a, OCT_GC_FULL) == OCT_OK);
    HCHK(f, oct_eval(a, "read.js", 7, "taxed(40)", 9, &result) == OCT_OK);
    HCHK(f, oct_to_int32(a, result, &amount) == OCT_OK && amount == 42);
    HCHK(f, oct_scope_close(a, &s) == OCT_OK);
    return OCT_OK;
}

static void test_image_roundtrip(oct_cluster *c, int32_t *f) {
    oct_agent *a = NULL;
    image_test t = {0};
    HCHK(f, oct_agent_new(c, NULL, &a) == OCT_OK);
    HCHK(f, oct_agent_run(a, capture_order, &t, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    HCHK(f, oct_agent_release(a) == OCT_OK);
    *f += t.failures;
    HCHK(f, t.written > 16 && oct_memcmp(snapshot_bytes, "OCTI", 4) == 0);
    if (t.written <= 16) return;
    a = NULL;
    oct_agent_options opts = {.size = sizeof(opts), .snapshot = snapshot_bytes};
    HCHK(f, oct_agent_new(c, &opts, &a) == OCT_INVALID_ARGUMENT);
    opts.snapshot_len = 16;
    opts.snapshot = NULL;
    HCHK(f, oct_agent_new(c, &opts, &a) == OCT_INVALID_ARGUMENT);
    opts.snapshot = snapshot_bytes;
    HCHK(f, oct_agent_new(c, &opts, &a) == OCT_VERSION && a == NULL);
    opts.snapshot_len = t.written;
    snapshot_bytes[t.written - 1] ^= 1;
    HCHK(f, oct_agent_new(c, &opts, &a) == OCT_VERSION && a == NULL);
    snapshot_bytes[t.written - 1] ^= 1;
    HCHK(f, oct_agent_new(c, &opts, &a) == OCT_OK && a != NULL);
    oct_memset(snapshot_bytes, 0, t.written);
    HCHK(f, oct_agent_run(a, check_order, f, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    HCHK(f, oct_agent_release(a) == OCT_OK);
}

static void test_host_browser_and_tools_suite(int32_t *failures) {
    /* 1. Crash hook set & clear */
    HCHK(failures, oct_set_crash_hook(abi_dummy_crash_hook, NULL) == OCT_OK);
    HCHK(failures, oct_set_crash_hook(NULL, NULL) == OCT_OK);

    oct_engine_options eo = { .size = sizeof(eo), .abi_version = OCT_ABI_VERSION };
    oct_engine *e = NULL;
    oct_cluster *c = NULL;
    oct_agent *a = NULL;
    HCHK(failures, oct_engine_new(&eo, &e) == OCT_OK);
    HCHK(failures, oct_cluster_new(e, NULL, &c) == OCT_OK);

    test_image_roundtrip(c, failures);

    /* Cluster-level class registration inherited by new agent */
    oct_class_descriptor cl_desc;
    oct_memset(&cl_desc, 0, sizeof(cl_desc));
    cl_desc.size = sizeof(cl_desc);
    cl_desc.name = "ClusterWidget";
    cl_desc.name_len = 13;
    cl_desc.slot_count = 1;
    oct_class_id cl_cls_id = 0;
    HCHK(failures, oct_cluster_register_class(c, &cl_desc, &cl_cls_id) == OCT_OK && cl_cls_id != 0);

    HCHK(failures, oct_agent_new(c, NULL, &a) == OCT_OK);

    /* oct_agent_closed on live agent -> OCT_BUSY */
    oct_exit_info einfo;
    oct_memset(&einfo, 0, sizeof(einfo));
    einfo.size = sizeof(einfo);
    HCHK(failures, oct_agent_closed(a, &einfo) == OCT_BUSY);

    /* oct_agent_post & oct_agent_request_interrupt ([B-7] NULL fn rejected!) */
    __atomic_store_n(&g_post_calls, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&g_int_calls, 0, __ATOMIC_RELEASE);
    HCHK(failures, oct_agent_post(a, NULL, NULL) == OCT_INVALID_ARGUMENT);
    HCHK(failures, oct_agent_request_interrupt(a, NULL, NULL) == OCT_INVALID_ARGUMENT);
    HCHK(failures, oct_agent_post(a, abi_post_cb, &g_post_calls) == OCT_OK);
    HCHK(failures, oct_agent_request_interrupt(a, abi_interrupt_cb, &g_int_calls) == OCT_OK);
    HCHK(failures, oct_agent_run(a, run_post_drain_noop, NULL, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    HCHK(failures, __atomic_load_n(&g_post_calls, __ATOMIC_ACQUIRE) >= 1);

    /* Run main host suite (static storage to stay light on Win32 stack!) */
    static host_suite_ctx hc;
    oct_memset(&hc, 0, sizeof(hc));
    hc.cluster_cls_id = cl_cls_id;
    HCHK(failures, oct_agent_run(a, run_host_suite, &hc, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    *failures += hc.failures;

    /* [B-12]: Foreign-thread oct_inspector_dispatch (called OUTSIDE oct_agent_run with armed callback bounds!) */
    static cdp_recv_buf cdp_foreign_out;
    oct_memset(&cdp_foreign_out, 0, sizeof(cdp_foreign_out));
    foreign_cdp_ctx fcc = { .failures = 0, .sess = NULL, .out = &cdp_foreign_out };
    HCHK(failures, oct_agent_run(a, run_connect_foreign_cdp, &fcc, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    const char *foreign_cdp_msg = "{\"id\":2,\"method\":\"Runtime.evaluate\",\"params\":{\"expression\":\"20 + 22\"}}";
    HCHK(failures, oct_inspector_dispatch(fcc.sess, foreign_cdp_msg, oct_strlen(foreign_cdp_msg)) == OCT_OK);
    HCHK(failures, cdp_foreign_out.msgs >= 1 && oct_mem_contains(cdp_foreign_out.buf, cdp_foreign_out.len, "42"));
    HCHK(failures, oct_agent_run(a, run_close_foreign_cdp, &fcc, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    *failures += fcc.failures;

    HCHK(failures, oct_agent_release(a) == OCT_OK);
    /* Finalizers for uncollected native instances run on agent teardown */
    HCHK(failures, __atomic_load_n(&g_finalize_calls, __ATOMIC_ACQUIRE) >= 1);
    /* oct_agent_closed after release returns OCT_OK */
    HCHK(failures, oct_agent_closed(a, &einfo) == OCT_OK);

    /* Soft-deadline test (O08 InterruptHooks fires RangeError -> OCT_THROWN, agent stays alive!) */
    oct_agent *a_soft = NULL;
    HCHK(failures, oct_agent_new(c, NULL, &a_soft) == OCT_OK);
    HCHK(failures, oct_agent_set_deadline(a_soft, 0, 5000000ULL) == OCT_OK);
    int32_t soft_fail = 0;
    HCHK(failures, oct_agent_run(a_soft, run_soft_deadline_eval, &soft_fail, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    *failures += soft_fail;
    HCHK(failures, oct_agent_release(a_soft) == OCT_OK);

    /* Explicit oct_agent_terminate + oct_agent_closed verification */
    oct_agent *a_term = NULL;
    HCHK(failures, oct_agent_new(c, NULL, &a_term) == OCT_OK);
    int32_t term_fail = 0;
    oct_status tst = oct_agent_run(a_term, run_terminate_eval, &term_fail, OCT_NO_TIMEOUT, NULL);
    HCHK(failures, tst == OCT_TERMINATED);
    *failures += term_fail;
    oct_memset(&einfo, 0, sizeof(einfo));
    einfo.size = sizeof(einfo);
    HCHK(failures, oct_agent_closed(a_term, &einfo) == OCT_OK && einfo.reason == (uint32_t)OCT_TERMINATED);
    HCHK(failures, oct_agent_release(a_term) == OCT_OK);

    HCHK(failures, oct_cluster_free(c) == OCT_OK);
    HCHK(failures, oct_engine_free(e) == OCT_OK);

    /* [B-3]: Moving-GC stress (`stress = 1` / StressEvacuateAll) covering oct_native_new + oct_serialize(transfer)! */
    oct_engine_options eo_st = { .size = sizeof(eo_st), .abi_version = OCT_ABI_VERSION, .stress = 1 };
    oct_engine *e_st = NULL;
    oct_cluster *c_st = NULL;
    oct_agent *a_st = NULL;
    HCHK(failures, oct_engine_new(&eo_st, &e_st) == OCT_OK);
    HCHK(failures, oct_cluster_new(e_st, NULL, &c_st) == OCT_OK);
    HCHK(failures, oct_agent_new(c_st, NULL, &a_st) == OCT_OK);
    static gc_stress_ctx gsc;
    oct_memset(&gsc, 0, sizeof(gsc));
    HCHK(failures, oct_agent_run(a_st, run_moving_gc_stress_b3, &gsc, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    *failures += gsc.failures;
    HCHK(failures, oct_agent_release(a_st) == OCT_OK);
    HCHK(failures, oct_cluster_free(c_st) == OCT_OK);
    HCHK(failures, oct_engine_free(e_st) == OCT_OK);
}

#undef HCHK
#endif /* OCT_ABITEST_HOST_H */
