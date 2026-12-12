// End-to-end gate tests for D1: WebAssembly `compileStreaming` / `instantiateStreaming`
// full two-stage async `Promise<Response>` chaining, Response validation (`ok`/`status`/`content-type`),
// BufferSource compat fallback, inner/outer Promise rejection propagation, and moving-GC CS38 safety.

import oct_heap.halo
import oct_heap.word

BuildWasmStreamTestJs(a: &Arena): str from a {
    lines: [66]str = [
        "const addModBytes = new Uint8Array([0x00,0x61,0x73,0x6D,0x01,0x00,0x00,0x00,0x01,0x07,0x01,0x60,0x02,0x7F,0x7F,0x01,0x7F,0x03,0x02,0x01,0x00,0x07,0x07,0x01,0x03,0x61,0x64,0x64,0x00,0x00,0x0A,0x09,0x01,0x07,0x00,0x20,0x00,0x20,0x01,0x6A,0x0B]);",
        "const impModBytes = new Uint8Array([0x00,0x61,0x73,0x6D,0x01,0x00,0x00,0x00,0x01,0x0C,0x02,0x60,0x01,0x7F,0x01,0x7F,0x60,0x02,0x7F,0x7F,0x01,0x7F,0x02,0x0E,0x01,0x03,0x65,0x6E,0x76,0x06,0x6F,0x66,0x66,0x73,0x65,0x74,0x00,0x00,0x03,0x02,0x01,0x01,0x07,0x0D,0x01,0x09,0x61,0x64,0x64,0x4F,0x66,0x66,0x73,0x65,0x74,0x00,0x01,0x0A,0x0B,0x01,0x09,0x00,0x20,0x00,0x10,0x00,0x20,0x01,0x6A,0x0B]);",
        "function makeResp(bytes, opts) {",
        "  const o = opts || {};",
        "  const mime = 'mime' in o ? o.mime : 'application/wasm';",
        "  const resp = {",
        "    arrayBuffer() {",
        "      if (o.rejectAb) return Promise.reject(o.rejectAb);",
        "      if (o.throwAb) throw o.throwAb;",
        "      const buf = 'rawAb' in o ? o.rawAb : bytes.buffer;",
        "      return o.syncAb ? buf : Promise.resolve(buf);",
        "    }",
        "  };",
        "  if ('ok' in o) resp.ok = o.ok;",
        "  if ('status' in o) resp.status = o.status;",
        "  if (mime !== undefined) resp.headers = { get(k) { return k === 'content-type' ? mime : null; } };",
        "  if ('hdrs' in o) resp.headers = o.hdrs;",
        "  return resp;",
        "}",
        "var results = { done: false, ok: false, err: '' };",
        "(async function runAll() {",
        "  const m1 = await WebAssembly.compileStreaming(Promise.resolve(makeResp(addModBytes, { ok: true, mime: 'APPLICATION/WASM' })));",
        "  if (!(m1 instanceof WebAssembly.Module)) throw new Error('m1 not Module');",
        "  if (new WebAssembly.Instance(m1).exports.add(19, 23) !== 42) throw new Error('i1 add failed');",
        "  const delayedResp = Promise.resolve().then(() => makeResp(impModBytes, { ok: true }));",
        "  const imports = { env: { offset: (x) => x + 100 } };",
        "  const r2 = await WebAssembly.instantiateStreaming(delayedResp, imports);",
        "  if (!(r2.module instanceof WebAssembly.Module)) throw new Error('r2.module not Module');",
        "  if (!(r2.instance instanceof WebAssembly.Instance)) throw new Error('r2.instance not Instance');",
        "  if (r2.instance.exports.addOffset(23, 19) !== 142) throw new Error('r2 addOffset failed');",
        "  const m3 = await WebAssembly.compileStreaming(Promise.resolve(addModBytes));",
        "  if (new WebAssembly.Instance(m3).exports.add(7, 8) !== 15) throw new Error('m3 failed');",
        "  let caught = null;",
        "  try { await WebAssembly.compileStreaming(Promise.resolve(makeResp(addModBytes, { ok: false, status: 404 }))); } catch (e) { caught = e; }",
        "  if (!(caught instanceof TypeError)) throw new Error('not-ok should reject TypeError');",
        "  caught = null;",
        "  try { await WebAssembly.instantiateStreaming(Promise.resolve(makeResp(addModBytes, { status: 500 }))); } catch (e) { caught = e; }",
        "  if (!(caught instanceof TypeError)) throw new Error('status 500 should reject TypeError');",
        "  const badMimes = ['text/plain', 'application/octet-stream', 'application/wasm-extra', null, 5, 'application/wasm; charset=utf-8',",
        "    'application/wasm;', 'application/wasm junk', '\\napplication/wasm', 'application/wasm\\r', ''];",
        "  for (const badMime of badMimes) {",
        "    caught = null;",
        "    try { await WebAssembly.compileStreaming(Promise.resolve(makeResp(addModBytes, { ok: true, mime: badMime }))); } catch (e) { caught = e; }",
        "    if (!(caught instanceof TypeError)) throw new Error('bad mime should reject TypeError: ' + JSON.stringify(badMime));",
        "  }",
        "  for (const badHdrs of [undefined, null, {}, { get: 5 }, { get() { return undefined; } }]) {",
        "    caught = null;",
        "    try { await WebAssembly.instantiateStreaming(Promise.resolve(makeResp(addModBytes, { ok: true, mime: undefined, hdrs: badHdrs }))); } catch (e) { caught = e; }",
        "    if (!(caught instanceof TypeError)) throw new Error('missing content-type should reject TypeError');",
        "  }",
        "  const mWs = await WebAssembly.compileStreaming(Promise.resolve(makeResp(addModBytes, { ok: true, mime: ' \\tApplication/Wasm\\t ' })));",
        "  if (!(mWs instanceof WebAssembly.Module)) throw new Error('HTTP-whitespace-trimmed mime should be accepted');",
        "  const outerErr = new RangeError('network down');",
        "  caught = null;",
        "  try { await WebAssembly.compileStreaming(Promise.reject(outerErr)); } catch (e) { caught = e; }",
        "  if (caught !== outerErr) throw new Error('outer reject mismatch');",
        "  const innerErr = new RangeError('body stream aborted');",
        "  caught = null;",
        "  try { await WebAssembly.instantiateStreaming(Promise.resolve(makeResp(addModBytes, { ok: true, rejectAb: innerErr })), imports); } catch (e) { caught = e; }",
        "  if (caught !== innerErr) throw new Error('inner reject mismatch');",
        "  caught = null;",
        "  try { await WebAssembly.compileStreaming(Promise.resolve(makeResp(new Uint8Array([0xDE,0xAD,0xBE,0xEF]), { ok: true }))); } catch (e) { caught = e; }",
        "  if (!(caught instanceof WebAssembly.CompileError)) throw new Error('invalid wasm should reject CompileError');",
        "  caught = null;",
        "  try { await WebAssembly.compileStreaming(Promise.resolve(makeResp(addModBytes, { ok: true, rawAb: 'not-a-buffer' }))); } catch (e) { caught = e; }",
        "  if (!(caught instanceof TypeError)) throw new Error('non-buffer ab should reject TypeError');",
    ]
    tail: [3]str = [
        "  results.ok = true;",
        "})().catch((e) => { results.err = String(e && e.message ? e.message : e); }).finally(() => { results.done = true; });",
        "",
    ]
    var out := List[u8].New(a)
    for ln in lines {
        out.Extend(ln.AsBytes()) else {}
        out.Push(0x0A) else {}
    }
    for ln in tail {
        out.Extend(ln.AsBytes()) else {}
        out.Push(0x0A) else {}
    }
    return str.From(out.Done()[..]) else { "" }
}

view struct WasmStreamCheck {
    a: &Arena
    ok: bool
    stage: int
    err_msg: str
    verify_failures: u32
}

WasmStreamEnter(w: mut Inside, st: mut WasmStreamCheck) {
    // Enable moving nursery GC stress to prove CS38 rooting of outer Promise + importObject across async ticks!
    w.env.s.agent_cx.stress = halo.StressGcEveryN | halo.StressEvacuateAll | halo.StressVerifyHeap
    src := BuildWasmStreamTestJs(st.a)
    st.stage = 1
    _ = w.Eval("wasm_streaming.js", src) else {
        ex := w.TakeException()
        st.err_msg = w.FormatErrorMessage(st.a, ex) else { "eval failed" }
        return
    }
    st.stage = 2
    w.MicrotaskCheckpoint() else {
        ex := w.TakeException()
        st.err_msg = w.FormatErrorMessage(st.a, ex) else { "microtask failed" }
        return
    }
    st.stage = 3
    err_v := w.Eval("check_err.js", "results.err") else { return }
    if opt_s := (w.ReadJsString(st.a, err_v) else { none }) {
        st.err_msg = opt_s
    }
    done_v := w.Eval("check_done.js", "results.done && results.ok") else { return }
    st.stage = 4
    st.verify_failures = w.VerifyHeap() else { u32(999) }
    st.ok = done_v == word.True && st.verify_failures == 0 && !w.HeapLost()
}

WasmStreamRoot(e: mut Engine, sc: &Scope, st: mut WasmStreamCheck) {
    _ = sc
    var cl := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    defer cl.Close(e)
    _ = cl.Enter(&*e, st.a, none, mut *st, WasmStreamEnter) else {}
}

test "WebAssembly.compileStreaming & instantiateStreaming async Promise<Response> chaining" (sys: &System) {
    var st := WasmStreamCheck(a: sys.arena, ok: false, stage: 0, err_msg: "", verify_failures: 999)
    RunWithHeap[mut WasmStreamCheck](sys.arena, sys.heap, sys.io, Options.Default(), mut st, WasmStreamRoot) else {
        Assert(false)
        return
    }
    if !st.ok {
        sys.Print("D1 fail stage={s} vf={vf} err={e}\n", (s: st.stage, vf: st.verify_failures, e: st.err_msg)) else {}
    }
    Assert(st.verify_failures == 0)
    Assert(st.ok)
}
