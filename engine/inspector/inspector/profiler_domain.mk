// Why: Implements the CDP `Profiler` and `HeapProfiler` domains over Octavian's CPU sampler and heap snapshot streamer.
// What: `CdpHeapSnapshotSink`, `CdpProtocol.HandleProfilerMethod`, `StreamSnapshotToSink`, and `CdpProtocol.HandleHeapProfilerMethod`.
// How: Streams `.heapsnapshot` chunks incrementally into `HeapProfiler.addHeapSnapshotChunk` events using short-lived sub-arenas, and delegates CPU profiling and GC requests to `octavian`.

import octavian
import std.json

view struct CdpHeapSnapshotSink[S: CdpSink] {
    a: &Arena
    sink: mut S
}

impl[S: CdpSink] octavian.HeapSnapshotSink for CdpHeapSnapshotSink[S] {
    WriteChunk(mut self, chunk: []u8): bool {
        var sc := self.a.Sub() else { return false }
        defer sc.Free()
        chunk_s := str.From(chunk) else { return false }
        var buf := List[u8].New(&sc)
        PushStr(mut buf, "{\"chunk\":") else { return false }
        AppendJsonStr(mut buf, chunk_s) else { return false }
        PushStr(mut buf, "}") else { return false }
        params_json := str.From(buf.Items()) else { return false }
        SendCdpEvent(&sc, "HeapProfiler.addHeapSnapshotChunk", params_json, mut *self.sink)
        return true
    }
}

CdpProtocol.HandleProfilerMethod[S: CdpSink](
    mut self,
    a: &Arena,
    env: mut octavian.NativeEnv,
    meta: mut octavian.DebugSessionMeta,
    req_id: i64,
    method: str,
    params: ?&json.DomValue,
    sink: mut S,
) {
    if method == "Profiler.enable" {
        self.profiler_enabled = true
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Profiler.disable" {
        self.profiler_enabled = false
        meta.cpu_profiling = false
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Profiler.setSamplingInterval" {
        if p := params {
            if iv := p.Get("interval") {
                if us := iv.Int() {
                    if us > 0 {
                        meta.cpu_sampling_interval_us = Trunc[u64](us)
                    }
                }
            }
        }
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Profiler.start" {
        octavian.StartCpuProfilerMeta(&*env, meta)
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "Profiler.stop" {
        prof_json := octavian.StopCpuProfilerJsonMeta(&*env, meta, a) else {
            SendCdpError(a, req_id, -32000, "Failed to serialize CPU profile", sink)
            return
        }
        res := a.Fmt("{{\"profile\":{p}}}", (p: prof_json)) else {
            SendCdpError(a, req_id, -32000, "Out of memory", sink)
            return
        }
        SendCdpResult(a, req_id, res, sink)
        return
    }
    SendCdpError(a, req_id, -32601, "Unknown Profiler method", sink)
}

StreamSnapshotToSink[S: CdpSink](env: mut octavian.NativeEnv, a: &Arena, sink: mut S): bool {
    var hs_sink := CdpHeapSnapshotSink[S](a: a, sink: sink)
    _ = octavian.TakeHeapSnapshotChunksInEnv(env, a, mut hs_sink) else {
        return false
    }
    return true
}

CdpProtocol.HandleHeapProfilerMethod[S: CdpSink](
    mut self,
    a: &Arena,
    env: mut octavian.NativeEnv,
    req_id: i64,
    method: str,
    params: ?&json.DomValue,
    sink: mut S,
) {
    _ = params
    if method == "HeapProfiler.enable" {
        self.heap_profiler_enabled = true
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "HeapProfiler.disable" {
        self.heap_profiler_enabled = false
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "HeapProfiler.collectGarbage" {
        octavian.RequestGcInEnv(env)
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    if method == "HeapProfiler.takeHeapSnapshot" {
        if !StreamSnapshotToSink(env, a, mut *sink) {
            SendCdpError(a, req_id, -32000, "Heap snapshot failed", sink)
            return
        }
        SendCdpResult(a, req_id, "{}", sink)
        return
    }
    SendCdpError(a, req_id, -32601, "Unknown HeapProfiler method", sink)
}
