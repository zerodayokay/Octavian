/* abitest_objects.h: C11 conformance tests for Objects, Arrays, Properties,
   Prototypes, Integrity, Functions, K11 Caller-Thread Forwarding, K12 Depth Guard,
   and Compiled Scripts (fid = 2). */
#ifndef OCT_ABITEST_OBJECTS_H
#define OCT_ABITEST_OBJECTS_H

#include "abitest_common.h"

#define OCHK(f, ok) check_f((f), 2, (ok))

typedef struct {
    int32_t calls;
    int32_t bias;
} host_add_ctx;

static oct_status abi_host_add(void *raw_ctx, oct_agent *a, oct_value this_val, const oct_value *args, size_t argc, oct_value *out) {
    (void)this_val;
    host_add_ctx *hc = (host_add_ctx *)raw_ctx;
    hc->calls++;
    double sum = (double)hc->bias;
    for (size_t i = 0; i < argc; i++) {
        double v = 0.0;
        if (oct_value_get_double(args[i], &v) == OCT_OK) {
            sum += v;
        }
    }
    /* Verify oct_context_stack_empty reports false inside JS -> C host call! */
    bool empty = true;
    if (oct_context_stack_empty(a, &empty) != OCT_OK || empty != false) {
        return OCT_INVALID_ARGUMENT;
    }
    *out = oct_value_double(sum);
    return OCT_OK;
}

static oct_status abi_host_thrower(void *raw_ctx, oct_agent *a, oct_value this_val, const oct_value *args, size_t argc, oct_value *out) {
    (void)raw_ctx;
    (void)this_val;
    (void)args;
    (void)argc;
    (void)out;
    oct_value err = 0;
    if (oct_error_new(a, OCT_ERROR_RANGE, "c_thrown_range", 14, &err) != OCT_OK) {
        return OCT_INVALID_ARGUMENT;
    }
    (void)oct_throw(a, err);
    return OCT_THROWN;
}

static oct_status abi_host_ctor(void *raw_ctx, oct_agent *a, oct_value this_val, const oct_value *args, size_t argc, oct_value *out) {
    (void)raw_ctx;
    oct_value obj = 0;
    if (oct_object_new(a, NULL, OCT_DEFAULT, &obj) != OCT_OK) {
        return OCT_OUT_OF_MEMORY;
    }
    oct_value k = 0;
    bool ok = false;
    (void)oct_string_new_utf8(a, "tag", 3, &k);
    (void)oct_set(a, obj, k, argc > 0 ? args[0] : this_val, &ok);
    *out = obj;
    return OCT_OK;
}

typedef struct {
    oct_value js_fn;
    int32_t max_depth;
} k12_recurse_ctx;

static oct_status abi_k12_recurse(void *raw_ctx, oct_agent *a, oct_value this_val, const oct_value *args, size_t argc, oct_value *out) {
    (void)this_val;
    (void)args;
    (void)argc;
    k12_recurse_ctx *rc = (k12_recurse_ctx *)raw_ctx;
    oct_stats st;
    oct_memset(&st, 0, sizeof(st));
    st.size = sizeof(st);
    if (oct_agent_stats(a, &st) == OCT_OK) {
        if ((int32_t)st.c_frame_depth > rc->max_depth) {
            rc->max_depth = (int32_t)st.c_frame_depth;
        }
    }
    return oct_call(a, rc->js_fn, oct_value_undefined(), NULL, 0, out);
}

typedef struct {
    int32_t calls;
    int32_t saw_not_inside;
    double factor;
} k11_caller_ctx;

static oct_status abi_k11_caller_fn(void *raw_ctx, oct_agent *a, oct_value this_val, const oct_value *args, size_t argc, oct_value *out) {
    (void)this_val;
    k11_caller_ctx *kc = (k11_caller_ctx *)raw_ctx;
    kc->calls++;
    /* On caller OS thread, inside-only oct_eval MUST be rejected with OCT_NOT_INSIDE! */
    oct_value dummy = 0;
    if (oct_eval(a, "k11.js", 6, "1", 1, &dummy) == OCT_NOT_INSIDE) {
        kc->saw_not_inside = 1;
    }
    double x = 0.0;
    if (argc > 0) {
        (void)oct_value_get_double(args[0], &x);
    }
    *out = oct_value_double(x * kc->factor);
    return OCT_OK;
}

static oct_status run_objects_suite(void *raw_ctx, oct_agent *a) {
    int32_t *f = (int32_t *)raw_ctx;
    oct_scope s;
    OCHK(f, oct_scope_open(a, &s) == OCT_OK);

    /* 1. Object creation, prototypes, Get/Set/Has/HasOwn/Delete */
    oct_value base_proto = 0, child = 0, null_obj = 0, got = 0;
    OCHK(f, oct_object_new(a, NULL, OCT_DEFAULT, &base_proto) == OCT_OK);
    OCHK(f, oct_object_new(a, NULL, base_proto, &child) == OCT_OK);
    OCHK(f, oct_object_new(a, NULL, oct_value_null(), &null_obj) == OCT_OK);
    OCHK(f, oct_object_new(a, NULL, OCT_DEFAULT, NULL) == OCT_INVALID_ARGUMENT);

    oct_value k_inh = 0, k_own = 0, k_del = 0;
    OCHK(f, oct_string_new_utf8(a, "inherited", 9, &k_inh) == OCT_OK);
    OCHK(f, oct_string_new_utf8(a, "own", 3, &k_own) == OCT_OK);
    OCHK(f, oct_string_new_utf8(a, "temp", 4, &k_del) == OCT_OK);

    bool ok = false;
    OCHK(f, oct_set(a, base_proto, k_inh, oct_value_int32(111), &ok) == OCT_OK && ok);
    OCHK(f, oct_set(a, child, k_own, oct_value_int32(222), &ok) == OCT_OK && ok);
    OCHK(f, oct_set(a, child, k_del, oct_value_int32(333), &ok) == OCT_OK && ok);

    double d = 0.0;
    OCHK(f, oct_get(a, child, k_inh, &got) == OCT_OK && oct_value_get_double(got, &d) == OCT_OK && d == 111.0);
    OCHK(f, oct_get(a, child, k_own, &got) == OCT_OK && oct_value_get_double(got, &d) == OCT_OK && d == 222.0);

    bool has_v = false;
    OCHK(f, oct_has(a, child, k_inh, &has_v) == OCT_OK && has_v == true);
    OCHK(f, oct_has_own(a, child, k_inh, &has_v) == OCT_OK && has_v == false);
    OCHK(f, oct_has_own(a, child, k_own, &has_v) == OCT_OK && has_v == true);
    OCHK(f, oct_delete(a, child, k_del, &ok) == OCT_OK && ok == true);
    OCHK(f, oct_has_own(a, child, k_del, &has_v) == OCT_OK && has_v == false);

    /* GetPrototype & SetPrototype */
    oct_value p_got = 0;
    bool eq = false;
    OCHK(f, oct_get_prototype(a, child, &p_got) == OCT_OK);
    OCHK(f, oct_strict_equals(a, p_got, base_proto, &eq) == OCT_OK && eq == true);
    OCHK(f, oct_get_prototype(a, null_obj, &p_got) == OCT_OK && p_got == oct_value_null());

    oct_value alt_proto = 0;
    OCHK(f, oct_object_new(a, NULL, OCT_DEFAULT, &alt_proto) == OCT_OK);
    OCHK(f, oct_set(a, alt_proto, k_inh, oct_value_int32(555), &ok) == OCT_OK && ok);
    OCHK(f, oct_set_prototype(a, child, alt_proto, &ok) == OCT_OK && ok);
    OCHK(f, oct_get(a, child, k_inh, &got) == OCT_OK && oct_value_get_double(got, &d) == OCT_OK && d == 555.0);

    /* 2. Arrays: New, Length, GetIndex, SetIndex, InstanceOf */
    oct_value arr = 0;
    uint64_t alen = 0;
    OCHK(f, oct_array_new(a, 3, &arr) == OCT_OK);
    OCHK(f, oct_array_length(a, arr, &alen) == OCT_OK && alen == 3);
    OCHK(f, oct_set_index(a, arr, 0, oct_value_int32(10), &ok) == OCT_OK && ok);
    OCHK(f, oct_set_index(a, arr, 4, oct_value_int32(50), &ok) == OCT_OK && ok);
    OCHK(f, oct_array_length(a, arr, &alen) == OCT_OK && alen == 5);
    OCHK(f, oct_get_index(a, arr, 0, &got) == OCT_OK && oct_value_get_double(got, &d) == OCT_OK && d == 10.0);
    OCHK(f, oct_get_index(a, arr, 4, &got) == OCT_OK && oct_value_get_double(got, &d) == OCT_OK && d == 50.0);

    oct_value arr_ctor = 0;
    OCHK(f, oct_eval(a, "arr.js", 6, "Array", 5, &arr_ctor) == OCT_OK);
    bool is_inst = false;
    OCHK(f, oct_instance_of(a, arr, arr_ctor, &is_inst) == OCT_OK && is_inst == true);
    OCHK(f, oct_instance_of(a, child, arr_ctor, &is_inst) == OCT_OK && is_inst == false);
    /* Non-object RHS throws TypeError */
    OCHK(f, oct_instance_of(a, arr, oct_value_int32(1), &is_inst) == OCT_THROWN);
    oct_value ex = 0;
    OCHK(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());

    /* 3. DefineProperty, GetOwnProperty, OwnKeys */
    oct_value sym_k = 0;
    OCHK(f, oct_symbol_new(a, k_own, &sym_k) == OCT_OK);
    OCHK(f, oct_set(a, child, sym_k, oct_value_int32(77), &ok) == OCT_OK && ok);

    oct_value k_ro = 0;
    OCHK(f, oct_string_new_utf8(a, "ro", 2, &k_ro) == OCT_OK);
    oct_property_descriptor pd;
    oct_memset(&pd, 0, sizeof(pd));
    pd.size = sizeof(pd);
    pd.flags = OCT_PROP_HAS_VALUE | OCT_PROP_HAS_WRITABLE | OCT_PROP_HAS_ENUMERABLE | OCT_PROP_HAS_CONFIGURABLE;
    pd.value = oct_value_int32(999);
    OCHK(f, oct_define_property(a, child, k_ro, &pd, &ok) == OCT_OK && ok == true);
    /* Bad descriptor sizes */
    pd.size = 4;
    OCHK(f, oct_define_property(a, child, k_ro, &pd, &ok) == OCT_INVALID_ARGUMENT);
    pd.size = sizeof(pd) + 8;
    OCHK(f, oct_define_property(a, child, k_ro, &pd, &ok) == OCT_VERSION);

    oct_property_descriptor got_pd;
    oct_memset(&got_pd, 0, sizeof(got_pd));
    got_pd.size = sizeof(got_pd);
    bool found = false;
    OCHK(f, oct_get_own_property(a, child, k_ro, &got_pd, &found) == OCT_OK && found == true);
    OCHK(f, (got_pd.flags & OCT_PROP_HAS_VALUE) != 0);
    OCHK(f, (got_pd.flags & OCT_PROP_WRITABLE) == 0 && (got_pd.flags & OCT_PROP_ENUMERABLE) == 0);
    OCHK(f, oct_value_get_double(got_pd.value, &d) == OCT_OK && d == 999.0);
    /* Non-configurable property cannot be deleted */
    OCHK(f, oct_delete(a, child, k_ro, &ok) == OCT_OK && ok == false);
    /* Missing property -> found == false */
    OCHK(f, oct_get_own_property(a, child, k_del, &got_pd, &found) == OCT_OK && found == false);

    oct_value keys_all = 0, keys_enum = 0, keys_sym = 0;
    uint64_t kl_all = 0, kl_enum = 0, kl_sym = 0;
    OCHK(f, oct_own_keys(a, child, OCT_OWN_KEYS_STRINGS, &keys_all) == OCT_OK);
    OCHK(f, oct_own_keys(a, child, OCT_OWN_KEYS_STRINGS | OCT_OWN_KEYS_ENUMERABLE_ONLY, &keys_enum) == OCT_OK);
    OCHK(f, oct_own_keys(a, child, OCT_OWN_KEYS_SYMBOLS, &keys_sym) == OCT_OK);
    OCHK(f, oct_array_length(a, keys_all, &kl_all) == OCT_OK && kl_all == 2);   /* "own" + "ro" */
    OCHK(f, oct_array_length(a, keys_enum, &kl_enum) == OCT_OK && kl_enum == 1); /* "own" only */
    OCHK(f, oct_array_length(a, keys_sym, &kl_sym) == OCT_OK && kl_sym == 1);   /* sym_k */

    /* 4. Integrity: IsExtensible, PreventExtensions, Seal, Freeze */
    oct_value o_ext = 0, o_seal = 0, o_frz = 0;
    OCHK(f, oct_object_new(a, NULL, OCT_DEFAULT, &o_ext) == OCT_OK);
    OCHK(f, oct_object_new(a, NULL, OCT_DEFAULT, &o_seal) == OCT_OK);
    OCHK(f, oct_object_new(a, NULL, OCT_DEFAULT, &o_frz) == OCT_OK);
    OCHK(f, oct_set(a, o_seal, k_own, oct_value_int32(1), &ok) == OCT_OK && ok);
    OCHK(f, oct_set(a, o_frz, k_own, oct_value_int32(2), &ok) == OCT_OK && ok);

    bool ext = false;
    OCHK(f, oct_is_extensible(a, o_ext, &ext) == OCT_OK && ext == true);
    OCHK(f, oct_prevent_extensions(a, o_ext, &ok) == OCT_OK && ok == true);
    OCHK(f, oct_is_extensible(a, o_ext, &ext) == OCT_OK && ext == false);

    OCHK(f, oct_seal(a, o_seal, &ok) == OCT_OK && ok == true);
    OCHK(f, oct_is_extensible(a, o_seal, &ext) == OCT_OK && ext == false);
    OCHK(f, oct_delete(a, o_seal, k_own, &ok) == OCT_OK && ok == false);

    OCHK(f, oct_freeze(a, o_frz, &ok) == OCT_OK && ok == true);
    OCHK(f, oct_is_extensible(a, o_frz, &ext) == OCT_OK && ext == false);
    OCHK(f, oct_set(a, o_frz, k_own, oct_value_int32(99), &ok) == OCT_OK && ok == false);

    /* [B-3]: oct_freeze / oct_seal MUST work via internal SetIntegrityLevel even if JS hijacks Object.freeze/seal! */
    const char *hijack_js = "const _origFrz = Object.freeze, _origSeal = Object.seal; Object.freeze = function(){}; Object.seal = function(){};";
    OCHK(f, oct_eval(a, "hijack.js", 9, hijack_js, oct_strlen(hijack_js), &got) == OCT_OK);
    oct_value o_hij_frz = 0, o_hij_seal = 0;
    OCHK(f, oct_object_new(a, NULL, OCT_DEFAULT, &o_hij_frz) == OCT_OK);
    OCHK(f, oct_object_new(a, NULL, OCT_DEFAULT, &o_hij_seal) == OCT_OK);
    OCHK(f, oct_set(a, o_hij_frz, k_own, oct_value_int32(7), &ok) == OCT_OK && ok);
    OCHK(f, oct_freeze(a, o_hij_frz, &ok) == OCT_OK && ok == true);
    OCHK(f, oct_is_extensible(a, o_hij_frz, &ext) == OCT_OK && ext == false);
    OCHK(f, oct_set(a, o_hij_frz, k_own, oct_value_int32(8), &ok) == OCT_OK && ok == false);
    OCHK(f, oct_seal(a, o_hij_seal, &ok) == OCT_OK && ok == true);
    OCHK(f, oct_is_extensible(a, o_hij_seal, &ext) == OCT_OK && ext == false);
    const char *restore_js = "Object.freeze = _origFrz; Object.seal = _origSeal;";
    OCHK(f, oct_eval(a, "restore.js", 10, restore_js, oct_strlen(restore_js), &got) == OCT_OK);

    /* 5. oct_construct + oct_function_new (regular, throwing, constructor) */
    oct_value js_ctor = 0, constructed = 0;
    const char *ctor_src = "(function Box(v) { this.v = v; })";
    OCHK(f, oct_eval(a, "ctor.js", 7, ctor_src, oct_strlen(ctor_src), &js_ctor) == OCT_OK);
    oct_value cargs[1] = { oct_value_int32(84) };
    OCHK(f, oct_construct(a, js_ctor, cargs, 1, OCT_DEFAULT, &constructed) == OCT_OK);
    oct_value kv = 0;
    OCHK(f, oct_string_new_utf8(a, "v", 1, &kv) == OCT_OK);
    OCHK(f, oct_get(a, constructed, kv, &got) == OCT_OK && oct_value_get_double(got, &d) == OCT_OK && d == 84.0);
    /* Non-constructor throws TypeError */
    OCHK(f, oct_construct(a, oct_value_int32(5), NULL, 0, OCT_DEFAULT, &constructed) == OCT_THROWN);
    OCHK(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());

    host_add_ctx add_ctx = { .calls = 0, .bias = 10 };
    oct_fn_descriptor fd;
    oct_memset(&fd, 0, sizeof(fd));
    fd.size = sizeof(fd);
    fd.arity = 2;
    fd.name = "cAdd";
    fd.name_len = 4;
    oct_value fn_add = 0, fn_throw = 0, fn_ctor = 0;
    OCHK(f, oct_function_new(a, NULL, &fd, abi_host_add, &add_ctx, &fn_add) == OCT_OK);
    oct_value call_args[2] = { oct_value_int32(15), oct_value_int32(17) };
    OCHK(f, oct_call(a, fn_add, oct_value_undefined(), call_args, 2, &got) == OCT_OK);
    OCHK(f, add_ctx.calls == 1 && oct_value_get_double(got, &d) == OCT_OK && d == 42.0);

    fd.name = "cThrow";
    fd.name_len = 6;
    OCHK(f, oct_function_new(a, NULL, &fd, abi_host_thrower, NULL, &fn_throw) == OCT_OK);
    oct_value gobj = 0, k_ct = 0;
    OCHK(f, oct_realm_global(a, NULL, &gobj) == OCT_OK);
    OCHK(f, oct_string_new_utf8(a, "cThrow", 6, &k_ct) == OCT_OK);
    OCHK(f, oct_set(a, gobj, k_ct, fn_throw, &ok) == OCT_OK && ok);
    const char *catch_src = "(function(){ try { cThrow(); return 'no'; } catch (e) { return e.message; } })()";
    OCHK(f, oct_eval(a, "ct.js", 5, catch_src, oct_strlen(catch_src), &got) == OCT_OK);
    const char *vp = NULL;
    size_t vl = 0;
    OCHK(f, oct_string_view(a, got, &vp, &vl) == OCT_OK && vl == 14 && oct_memcmp(vp, "c_thrown_range", 14) == 0);

    fd.name = "cCtor";
    fd.name_len = 5;
    fd.flags = OCT_FN_CONSTRUCTOR;
    OCHK(f, oct_function_new(a, NULL, &fd, abi_host_ctor, NULL, &fn_ctor) == OCT_OK);
    oct_value c_inst = 0;
    OCHK(f, oct_construct(a, fn_ctor, cargs, 1, OCT_DEFAULT, &c_inst) == OCT_OK);
    oct_value k_tag = 0;
    OCHK(f, oct_string_new_utf8(a, "tag", 3, &k_tag) == OCT_OK);
    OCHK(f, oct_get(a, c_inst, k_tag, &got) == OCT_OK && oct_value_get_double(got, &d) == OCT_OK && d == 84.0);

    /* 6. K12 C-frame depth guard (must catch RangeError at depth <= 64, zero stack overflow!) */
    k12_recurse_ctx rctx = { .js_fn = 0, .max_depth = 0 };
    fd.name = "cRec";
    fd.name_len = 4;
    fd.flags = 0;
    oct_value fn_rec = 0;
    OCHK(f, oct_function_new(a, NULL, &fd, abi_k12_recurse, &rctx, &fn_rec) == OCT_OK);
    oct_value k_crec = 0;
    OCHK(f, oct_string_new_utf8(a, "cRec", 4, &k_crec) == OCT_OK);
    OCHK(f, oct_set(a, gobj, k_crec, fn_rec, &ok) == OCT_OK && ok);
    const char *js_bounce = "(function bounce() { return cRec(); })";
    OCHK(f, oct_eval(a, "k12.js", 6, js_bounce, oct_strlen(js_bounce), &rctx.js_fn) == OCT_OK);
    OCHK(f, oct_call(a, rctx.js_fn, oct_value_undefined(), NULL, 0, &got) == OCT_THROWN);
    OCHK(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());
    OCHK(f, rctx.max_depth > 0 && rctx.max_depth <= 64);

    /* 7. K11 OCT_FN_CALLER_THREAD (runs on caller OS thread via oct_run_wait!) */
    k11_caller_ctx k11 = { .calls = 0, .saw_not_inside = 0, .factor = 6.0 };
    fd.name = "cCaller";
    fd.name_len = 7;
    fd.flags = OCT_FN_CALLER_THREAD;
    oct_value fn_k11 = 0;
    OCHK(f, oct_function_new(a, NULL, &fd, abi_k11_caller_fn, &k11, &fn_k11) == OCT_OK);
    oct_value k11_arg[1] = { oct_value_int32(7) };
    OCHK(f, oct_call(a, fn_k11, oct_value_undefined(), k11_arg, 1, &got) == OCT_OK);
    OCHK(f, k11.calls == 1 && k11.saw_not_inside == 1);
    OCHK(f, oct_value_get_double(got, &d) == OCT_OK && d == 42.0);

    /* 8. Compiled Scripts: oct_script_compile / run / free */
    oct_script *scr = NULL;
    const char *sc_src = "globalThis._scN = (globalThis._scN || 0) + 10; globalThis._scN;";
    OCHK(f, oct_script_compile(a, "inc.js", 6, sc_src, oct_strlen(sc_src), &scr) == OCT_OK && scr != NULL);
    OCHK(f, oct_script_run(a, scr, &got) == OCT_OK && oct_value_get_double(got, &d) == OCT_OK && d == 10.0);
    OCHK(f, oct_script_run(a, scr, &got) == OCT_OK && oct_value_get_double(got, &d) == OCT_OK && d == 20.0);
    OCHK(f, oct_script_free(a, scr) == OCT_OK);
    OCHK(f, oct_script_free(a, scr) == OCT_CLOSED);
    OCHK(f, oct_script_run(a, scr, &got) == OCT_CLOSED);
    /* Bad syntax script */
    oct_script *bad_scr = NULL;
    OCHK(f, oct_script_compile(a, "bad.js", 6, "let = ;", 7, &bad_scr) == OCT_THROWN);
    OCHK(f, oct_take_exception(a, &ex) == OCT_OK && ex != oct_value_undefined());

    OCHK(f, oct_scope_close(a, &s) == OCT_OK);
    return OCT_OK;
}

static oct_status run_k11_race_check(void *raw_ctx, oct_agent *a) {
    int32_t *f = (int32_t *)raw_ctx;
    oct_scope s;
    OCHK(f, oct_scope_open(a, &s) == OCT_OK);
    k11_caller_ctx k11 = { .calls = 0, .saw_not_inside = 0, .factor = 3.0 };
    oct_fn_descriptor fd;
    oct_memset(&fd, 0, sizeof(fd));
    fd.size = sizeof(fd);
    fd.arity = 1;
    fd.name = "cK11";
    fd.name_len = 4;
    fd.flags = OCT_FN_CALLER_THREAD;
    oct_value fn_k11 = 0, got = 0;
    OCHK(f, oct_function_new(a, NULL, &fd, abi_k11_caller_fn, &k11, &fn_k11) == OCT_OK);
    oct_value arg1[1] = { oct_value_int32(14) };
    OCHK(f, oct_call(a, fn_k11, oct_value_undefined(), arg1, 1, &got) == OCT_OK);
    double d = 0.0;
    OCHK(f, k11.calls == 1 && oct_value_get_double(got, &d) == OCT_OK && d == 42.0);
    OCHK(f, oct_scope_close(a, &s) == OCT_OK);
    return OCT_OK;
}

static oct_status abi_k11_noop_done(void *ctx, oct_status st) {
    (void)ctx;
    (void)st;
    return OCT_OK;
}

static void test_objects_suite(int32_t *failures) {
    oct_engine_options eo = { .size = sizeof(eo), .abi_version = OCT_ABI_VERSION };
    oct_engine *e = NULL;
    oct_cluster *c = NULL;
    oct_agent *a = NULL;
    OCHK(failures, oct_engine_new(&eo, &e) == OCT_OK);
    OCHK(failures, oct_cluster_new(e, NULL, &c) == OCT_OK);
    OCHK(failures, oct_agent_new(c, NULL, &a) == OCT_OK);
    int32_t sub = 0;
    OCHK(failures, oct_agent_run(a, run_objects_suite, &sub, OCT_NO_TIMEOUT, NULL) == OCT_OK);
    *failures += sub;

    /* [B-2]: K11 duplicate oct_run_next & oct_run_detach while forward in flight MUST return OCT_BUSY! */
    int32_t k11_sub = 0;
    oct_run r = 0;
    OCHK(failures, oct_run_begin(a, run_k11_race_check, &k11_sub, &r) == OCT_OK && r != 0);
    oct_request req = { .size = sizeof(req) };
    OCHK(failures, oct_run_next(r, OCT_NO_TIMEOUT, &req) == OCT_OK && req.kind == OCT_REQUEST_FORWARD_HOST);
    oct_request req2 = { .size = sizeof(req2) };
    OCHK(failures, oct_run_next(r, 0, &req2) == OCT_BUSY);
    OCHK(failures, oct_run_detach(r, abi_k11_noop_done) == OCT_BUSY);
    const oct_forward_host_args *fa = (const oct_forward_host_args *)req.args;
    oct_status cb_st = ((oct_host_fn)req.fn)(fa->ctx, fa->agent, fa->this_val, fa->args, fa->argc, fa->out);
    OCHK(failures, oct_run_reply(r, cb_st) == OCT_OK);
    OCHK(failures, oct_run_reply(r, cb_st) == OCT_INVALID_ARGUMENT); /* duplicate reply rejected */
    oct_request done_req = { .size = sizeof(done_req) };
    OCHK(failures, oct_run_next(r, OCT_NO_TIMEOUT, &done_req) == OCT_OK && done_req.kind == OCT_REQUEST_DONE);
    *failures += k11_sub;

    OCHK(failures, oct_agent_release(a) == OCT_OK);
    OCHK(failures, oct_cluster_free(c) == OCT_OK);
    OCHK(failures, oct_engine_free(e) == OCT_OK);
}

#undef OCHK
#endif /* OCT_ABITEST_OBJECTS_H */
