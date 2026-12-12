// Why: Provides the bounded iterative CDP JSON-RPC 2.0 fuzz target and live `CdpSession` smoke runner.
// What: `CdpFuzzMaxLen`, `FuzzCdpJsonRpc`, `BodyCdp`, and `RunLiveCdpSmoke`.
// How: Validates JSON-RPC 2.0 envelopes and CDP method/objectId syntax iteratively with bounded nesting depth (zero recursion) and exercises `std.json.Parse` plus `CdpSession.HandleMessage`.

import oct_checking.targets
import oct_inspector.inspector
import octavian
import std.atomic
import std.json
import std.mem

// CDP JSON-RPC 2.0 fuzz target (`O13`, `O15B`, G1 panic-free).
// `FuzzCdpJsonRpc` uses an explicit depth-bounded iterative JSON-RPC 2.0 envelope scanner + CDP
// domain/method/remote-object-id validator (`mk query stack`: strictly bounded, zero recursion),
// while `BodyCdp` exercises both the iterative scanner and `std.json.ParseDom` in the persistent child,
// and `RunLiveCdpSmoke` exercises `oct_inspector.inspector.CdpSession.HandleMessage` end-to-end.

/// Input cap for CDP JSON-RPC fuzzing.
export const CdpFuzzMaxLen: int = 8192

const MaxJsonNestDepth: int = 32

ClassifyCdpDomain(method: []u8): u32 {
    if StartsWithBytes(method, b"Runtime.") { return 1 }
    if StartsWithBytes(method, b"Debugger.") { return 2 }
    if StartsWithBytes(method, b"Profiler.") { return 3 }
    if StartsWithBytes(method, b"HeapProfiler.") { return 4 }
    return 0
}

StartsWithBytes(a: []u8, pre: []u8): bool {
    if a.Len() < pre.Len() {
        return false
    }
    for i in 0..pre.Len() {
        if a[i] != pre[i] {
            return false
        }
    }
    return true
}

IsHexDigit(b: u8): bool {
    return (b >= 48 && b <= 57) || (b >= 65 && b <= 70) || (b >= 97 && b <= 102)
}

ScanJsonString(data: []u8, start: int): ?int {
    // `start` points at opening '"'. Returns index immediately after closing '"', or none.
    var i := start + 1
    for i < data.Len() {
        b := data[i]
        if b == 34 {
            return some(i + 1)
        }
        if b < 0x20 {
            return none
        }
        if b == 92 {
            if i + 1 >= data.Len() {
                return none
            }
            esc := data[i + 1]
            if esc == 117 {
                if i + 6 > data.Len() {
                    return none
                }
                for k in 2..6 {
                    if !IsHexDigit(data[i + k]) {
                        return none
                    }
                }
                i += 6
                continue
            }
            if esc == 34 || esc == 92 || esc == 47 || esc == 98 || esc == 102 || esc == 110 || esc == 114 || esc == 116 {
                i += 2
                continue
            }
            return none
        }
        i += 1
    }
    return none
}

ParseCdpRemoteObjId(s: []u8): ?u32 {
    if !StartsWithBytes(s, b"oct-obj-") || s.Len() <= 8 || s.Len() > 18 {
        return none
    }
    var v: u64 = 0
    for i in 8..s.Len() {
        b := s[i]
        if b < 48 || b > 57 {
            return none
        }
        v = v *% 10 +% u64(b - 48)
        if v > 0xFFFF_FFFF {
            return none
        }
    }
    return some(Trunc[u32](v))
}

/// Bounded iterative CDP JSON-RPC 2.0 envelope parser & domain/objectId validator (panic-free).
export FuzzCdpJsonRpc(data: []u8) {
    var stack: [MaxJsonNestDepth]u8 = [0; MaxJsonNestDepth]
    var depth := 0
    var i := 0
    var domain_hits: u32 = 0
    var saw_id := false
    var saw_method := false
    var saw_params := false

    for i < data.Len() {
        b := data[i]
        if b == 32 || b == 9 || b == 10 || b == 13 || b == 44 || b == 58 {
            i += 1
            continue
        }
        if b == 123 || b == 91 {
            if depth >= MaxJsonNestDepth {
                return
            }
            stack[depth] = if b == 123 { 125 } else { 93 }
            depth += 1
            i += 1
            continue
        }
        if b == 125 || b == 93 {
            if depth == 0 || stack[depth - 1] != b {
                return
            }
            depth -= 1
            i += 1
            continue
        }
        if b == 34 {
            end := ScanJsonString(data, i) else { return }
            inner := data[i + 1..end - 1]
            if inner.Len() == 2 && inner[0] == 105 && inner[1] == 100 {
                saw_id = true
            } else if StartsWithBytes(inner, b"method") && inner.Len() == 6 {
                saw_method = true
            } else if StartsWithBytes(inner, b"params") && inner.Len() == 6 {
                saw_params = true
            } else {
                d := ClassifyCdpDomain(inner)
                if d != 0 {
                    domain_hits = domain_hits | (u32(1) << d)
                }
                _ = ParseCdpRemoteObjId(inner)
            }
            i = end
            continue
        }
        i += 1
    }
    _ = domain_hits
    _ = saw_id
    _ = saw_method
    _ = saw_params
}

/// Guided persistent-child target wrapper for `"cdp"` (runs both iterative validator and `std.json.ParseDom`).
export BodyCdp(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x2100)
    FuzzCdpJsonRpc(data)
    var scratch: [65536]u8 = [0; 65536]
    fh := mem.FixedHeap.New(mut scratch[..])
    var a := Arena.NewIn(fh.Alloc()) else { return }
    defer a.Free()

    match str.From(data) {
        ok(raw) {
            match json.ParseDom(&a, raw) {
                ok(val) {
                    hits.Hit(0x2101)
                    if m_v := val.Get("method") {
                        if m_str := m_v.Str() {
                            dom := ClassifyCdpDomain(m_str.AsBytes())
                            hits.Hit(0x2110 +% dom)
                        }
                    }
                }
                err(_) {}
            }
        }
        err(_) {}
    }
}

view struct CdpSmokeState {
    sys: &System
    msgs: []str
    responses: atomic.Atomic[u32]
}

CdpSmokeEngineBody(e: mut octavian.Engine, sc: &Scope, st: &CdpSmokeState into sc) {
    _ = sc
    var cl := e.NewCluster(st.sys.arena, octavian.ClusterOptions.Default()) else { return }
    var cur := st
    _ = cl.Enter(&*e, st.sys.arena, some(7), mut cur, CdpSmokeInside) else {}
    cl.Close(e)
}

CdpSmokeInside(w: mut octavian.Inside, st_ptr: mut &CdpSmokeState) {
    st := *st_ptr
    var sess := inspector.CdpSession.New(st.sys.arena, 1)
    var sink := inspector.BufferCdpSink.New(st.sys.arena)
    for m in st.msgs {
        sess.HandleMessage(w, m, mut sink)
    }
    sess.ReleaseAllRemoteObjects(w.EnvMut())
    // relaxed; read after octavian.Run joins synchronously in RunLiveCdpSmoke.
    st.responses.Store(Trunc[u32](sink.Messages().Len()), atomic.Relaxed)
}

/// Runs a live `oct_inspector.inspector.CdpSession.HandleMessage` sequence against an `octavian.Engine`
/// and returns how many JSON-RPC responses/events were produced.
export RunLiveCdpSmoke(sys: &System, msgs: []str): u32 {
    st := CdpSmokeState(sys: sys, msgs: msgs, responses: atomic.Atomic[u32].New(0))
    octavian.Run[&CdpSmokeState](sys.arena, sys.io, octavian.Options.Default(), &st, CdpSmokeEngineBody) else {
        return 0
    }
    // relaxed; written before octavian.Run returned synchronously above.
    return st.responses.Load(atomic.Relaxed)
}
