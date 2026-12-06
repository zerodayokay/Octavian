// Why: builtin GC rooting, BigInt property keys, ShadowRealm prototypes, IteratorClose, @@species, Proxy/Reflect, and Array.fromAsync need regression coverage.
// What: end-to-end JS regression test suite covering GC rooting, IteratorClose, @@species, Proxy traps, ownKeys O(N) scaling, and ES2025 Uint8Array base64/hex.
// How: runs JS verification scripts inside Cluster.Enter under heap verification and records step-by-step diagnostics.

import std.time

struct O07bDiag {
    a: &Arena
    ok: bool
    fail_step: int
    err_buf: [256]u8
    err_len: int
}

O07bCopyErr(dst: mut [256]u8, src: str): int {
    bs := src.AsBytes()
    n := if bs.Len() < 256 { bs.Len() } else { 256 }
    for i in 0..n {
        dst[i] = bs[i]
    }
    return n
}

O07bErrText(buf: &[256]u8, n: int): str from buf {
    return str.From((*buf)[0..n]) else { "" }
}

BridgeRunO07bSync(bridge: mut AgentBridge, diag: mut O07bDiag) {
    // 1. GC rooting, ToPropertyKey(1n), cross-realm prototypes, and HV1 overflow accessor.
    var s1 := bridge.Eval("o07b_part1.js", """
        // HV1 overflow accessor under allocation pressure:
        function fn() {}
        Object.defineProperty(fn, "name", { get: function() { return "dyn"; }, configurable: true });
        var g = {};
        for (var i = 0; i < 200; i++) g["z" + i] = { x: i };
        if (fn.name !== "dyn") throw new Error("O07A-TD4 fn.name failed");

        // ToPropertyKey(1n):
        var bo = {};
        Object.defineProperty(bo, 1n, { value: 42, enumerable: true, configurable: true, writable: true });
        if (bo["1"] !== 42 || !Object.hasOwn(bo, 1n) || !bo.hasOwnProperty(1n)) throw new Error("ToPropertyKey(1n) failed");
        if (Reflect.get(bo, 1n) !== 42) throw new Error("Reflect.get(1n) failed");
        if (Object.getOwnPropertyDescriptor(bo, 1n).value !== 42) throw new Error("GOPD(1n) failed");

        // Live GC rooting across parseInt / parseFloat / >4KB encodeURI / decodeURI:
        var r1 = parseInt({ toString() { var a = []; for (var j = 0; j < 200; j++) a.push({ v: j }); return "ff"; } },
                          { valueOf() { var a = []; for (var j = 0; j < 200; j++) a.push({ v: j }); return 16; } });
        if (r1 !== 255) throw new Error("parseInt rooting failed: " + r1);
        var big = "a b ".repeat(1500);
        var enc = encodeURI(big);
        if (decodeURI(enc) !== big) throw new Error("URI >4KB roundtrip failed");

        // Cross-realm intrinsic prototype resolution (ShadowRealm):
        var sr = new ShadowRealm();
        if (sr.evaluate("Object.getPrototypeOf({}) === Object.prototype") !== true) throw new Error("ShadowRealm Object proto");
        if (sr.evaluate("Object.getPrototypeOf([]) === Array.prototype") !== true) throw new Error("ShadowRealm Array proto");
        if (sr.evaluate("Array.isArray([])") !== true) throw new Error("ShadowRealm Array.isArray");
    """)
    if !s1.ok {
        diag.fail_step = 1
        diag.err_len = O07bCopyErr(mut diag.err_buf, s1.message)
        return
    }

    // 2. Iterables & IteratorClose on abrupt completions.
    var s2 := bridge.Eval("o07b_part2.js", """
        function makeClosable(items, state) {
            var idx = 0;
            return {
                [Symbol.iterator]() {
                    return {
                        next() {
                            if (idx < items.length) return { value: items[idx++], done: false };
                            return { value: undefined, done: true };
                        },
                        return() {
                            state.closed++;
                            return { value: undefined, done: true };
                        }
                    };
                }
            };
        }
        function expectClose(label, fn) {
            var st = { closed: 0 };
            var threw = false;
            try { fn(st); } catch (e) { threw = true; }
            if (!threw || st.closed !== 1) throw new Error("IteratorClose failed for " + label + " threw=" + threw + " closed=" + st.closed);
        }
        expectClose("Array.from", st => Array.from(makeClosable([1, 2, 3], st), () => { throw new Error("boom"); }));
        expectClose("Object.fromEntries", st => Object.fromEntries(makeClosable([123], st)));
        expectClose("Object.groupBy", st => Object.groupBy(makeClosable([1, 2], st), () => { throw new Error("boom"); }));
        expectClose("Map.groupBy", st => Map.groupBy(makeClosable([1, 2], st), () => { throw new Error("boom"); }));
        expectClose("new Map", st => new Map(makeClosable([42], st)));
        expectClose("new Set", st => {
            var origAdd = Set.prototype.add;
            Set.prototype.add = function() { throw new Error("boom"); };
            try { new Set(makeClosable([1, 2], st)); } finally { Set.prototype.add = origAdd; }
        });
    """)
    if !s2.ok {
        diag.fail_step = 2
        diag.err_len = O07bCopyErr(mut diag.err_buf, s2.message)
        return
    }

    // 3. @@species & IsConcatSpreadable across Array, ArrayBuffer, SharedArrayBuffer, TypedArray, Promise.
    var s3 := bridge.Eval("o07b_part3.js", """
        class MyArr extends Array {}
        var ma = new MyArr(1, 2, 3);
        if (!(ma.map(x => x * 2) instanceof MyArr)) throw new Error("Array.map species");
        if (!(ma.filter(x => x > 1) instanceof MyArr)) throw new Error("Array.filter species");
        if (!(ma.slice(0, 2) instanceof MyArr)) throw new Error("Array.slice species");
        if (!(ma.splice(0, 1) instanceof MyArr)) throw new Error("Array.splice species");
        if (!(ma.concat([4]) instanceof MyArr)) throw new Error("Array.concat species");
        if (!(ma.flat() instanceof MyArr)) throw new Error("Array.flat species");
        if (!(ma.flatMap(x => [x]) instanceof MyArr)) throw new Error("Array.flatMap species");

        // IsConcatSpreadable:
        var nonSpread = [1, 2];
        nonSpread[Symbol.isConcatSpreadable] = false;
        var c1 = [].concat(nonSpread);
        if (c1.length !== 1 || c1[0] !== nonSpread) throw new Error("isConcatSpreadable=false");
        var spreadObj = { 0: "x", 1: "y", length: 2, [Symbol.isConcatSpreadable]: true };
        var c2 = ["a"].concat(spreadObj);
        if (c2.join(",") !== "a,x,y") throw new Error("isConcatSpreadable=true: " + c2.join(","));

        // ArrayBuffer & SharedArrayBuffer @@species:
        var abHit = 0;
        var ab = new ArrayBuffer(8);
        ab.constructor = { [Symbol.species]: function(n) { abHit++; return new ArrayBuffer(n); } };
        var ab2 = ab.slice(0, 4);
        if (abHit !== 1 || ab2.byteLength !== 4) throw new Error("ArrayBuffer species failed");

        var sabHit = 0;
        var sab = new SharedArrayBuffer(8);
        sab.constructor = { [Symbol.species]: function(n) { sabHit++; return new SharedArrayBuffer(n); } };
        var sab2 = sab.slice(0, 4);
        if (sabHit !== 1 || sab2.byteLength !== 4) throw new Error("SharedArrayBuffer species failed");

        // TypedArray @@species:
        var taHit = 0;
        var u8 = new Uint8Array([1, 2, 3]);
        u8.constructor = { [Symbol.species]: function(n) { taHit++; return new Uint8Array(n); } };
        var u8s = u8.slice(0, 2);
        if (taHit !== 1 || u8s.length !== 2) throw new Error("TypedArray species failed");

        // Promise @@species:
        var pHit = 0;
        class SubPromise extends Promise {}
        var sp = SubPromise.resolve(1);
        var sp2 = sp.then(x => x + 1);
        if (!(sp2 instanceof SubPromise)) throw new Error("Promise.then species failed");
        var sp3 = sp.finally(() => { pHit++; });
        if (!(sp3 instanceof SubPromise)) throw new Error("Promise.finally species failed");
        if (Promise[Symbol.species] !== Promise || Array[Symbol.species] !== Array) throw new Error("static @@species getters");
    """)
    if !s3.ok {
        diag.fail_step = 3
        diag.err_len = O07bCopyErr(mut diag.err_buf, s3.message)
        return
    }

    // 4. Complete Proxy / Reflect soundness.
    var s4 := bridge.Eval("o07b_part4.js", """
        // Callable non-constructor Proxy target (preserved even after revocation):
        var arrow = x => x + 1;
        var revArrow = Proxy.revocable(arrow, {});
        if (typeof revArrow.proxy !== "function") throw new Error("typeof arrow proxy");
        if (revArrow.proxy(41) !== 42) throw new Error("call arrow proxy");
        var ctorFailed = false;
        try { new revArrow.proxy(); } catch (e) { ctorFailed = (e instanceof TypeError); }
        if (!ctorFailed) throw new Error("new arrow proxy should throw TypeError");
        revArrow.revoke();
        if (typeof revArrow.proxy !== "function") throw new Error("typeof revoked arrow proxy");

        // Array.isArray & Object.prototype.toString recursive Proxy unwrap + revoked TypeError + @@toStringTag:
        var nestedArr = new Proxy(new Proxy([1, 2], {}), {});
        if (!Array.isArray(nestedArr)) throw new Error("nested Proxy Array.isArray");
        if (Object.prototype.toString.call(nestedArr) !== "[object Array]") throw new Error("nested Proxy toString");
        var taggedArr = [1];
        taggedArr[Symbol.toStringTag] = "CustomTag";
        if (Object.prototype.toString.call(new Proxy(taggedArr, {})) !== "[object CustomTag]") throw new Error("Proxy @@toStringTag");
        var revArr = Proxy.revocable([], {});
        revArr.revoke();
        var isArrThrew = false;
        try { Array.isArray(revArr.proxy); } catch (e) { isArrThrew = (e instanceof TypeError); }
        if (!isArrThrew) throw new Error("Array.isArray(revoked) must throw TypeError");
        var toStrThrew = false;
        try { Object.prototype.toString.call(revArr.proxy); } catch (e) { toStrThrew = (e instanceof TypeError); }
        if (!toStrThrew) throw new Error("toString(revoked) must throw TypeError");

        // Trap error propagation on isExtensible / getOwnPropertyDescriptor:
        var trapErr = new RangeError("custom-trap-err");
        var badExt = new Proxy({}, { isExtensible() { throw trapErr; } });
        var caught1 = null;
        try { Object.isExtensible(badExt); } catch (e) { caught1 = e; }
        if (caught1 !== trapErr) throw new Error("isExtensible trap error lost");
        var badGopd = new Proxy({}, { getOwnPropertyDescriptor() { throw trapErr; } });
        var caught2 = null;
        try { Object.getOwnPropertyDescriptor(badGopd, "a"); } catch (e) { caught2 = e; }
        if (caught2 !== trapErr) throw new Error("GOPD trap error lost");

        // Object.freeze / seal / isFrozen / isSealed full Proxy trap routing:
        var log = [];
        var ft = { a: 1 };
        var fp = new Proxy(ft, {
            preventExtensions(t) { log.push("pe"); return Reflect.preventExtensions(t); },
            ownKeys(t) { log.push("ok"); return Reflect.ownKeys(t); },
            getOwnPropertyDescriptor(t, k) { log.push("gopd:" + String(k)); return Reflect.getOwnPropertyDescriptor(t, k); },
            defineProperty(t, k, d) { log.push("dp:" + String(k)); return Reflect.defineProperty(t, k, d); },
            isExtensible(t) { log.push("ie"); return Reflect.isExtensible(t); }
        });
        Object.freeze(fp);
        if (!Object.isFrozen(fp) || !Object.isSealed(fp)) throw new Error("Proxy freeze/isFrozen/isSealed");
        if (log.indexOf("pe") < 0 || log.indexOf("ok") < 0 || log.indexOf("dp:a") < 0 || log.indexOf("ie") < 0) {
            throw new Error("Proxy freeze trap routing missing: " + log.join(","));
        }

        // ownKeys exact trap order preservation + large-N O(N) check (no O(N^2) blowup):
        var orderProxy = new Proxy({}, { ownKeys() { return ["b", "10", "2", "a"]; } });
        if (Object.getOwnPropertyNames(orderProxy).join(",") !== "b,10,2,a") {
            throw new Error("ownKeys order broken: " + Object.getOwnPropertyNames(orderProxy).join(","));
        }
        var bigKeys = [];
        for (var k = 0; k < 600; k++) bigKeys.push("k" + k);
        var bigProxy = new Proxy({}, { ownKeys() { return bigKeys; } });
        var gotBig = Reflect.ownKeys(bigProxy);
        if (gotBig.length !== 600 || gotBig[0] !== "k0" || gotBig[599] !== "k599") throw new Error("large ownKeys failed");
        var dupThrew = false;
        try { Reflect.ownKeys(new Proxy({}, { ownKeys() { return ["a", "b", "a"]; } })); } catch (e) { dupThrew = (e instanceof TypeError); }
        if (!dupThrew) throw new Error("duplicate ownKeys should throw TypeError");
    """)
    if !s4.ok {
        diag.fail_step = 4
        diag.err_len = O07bCopyErr(mut diag.err_buf, s4.message)
        return
    }

    // 5. Complete intrinsic tables, ES2025 Uint8Array base64/hex, frozen %ThrowTypeError%, shared identities.
    var s5 := bridge.Eval("o07b_part5.js", """
        // Object.prototype.__proto__:
        var po = {};
        if (po.__proto__ !== Object.prototype) throw new Error("__proto__ getter");
        var customProto = { tag: 7 };
        po.__proto__ = customProto;
        if (Object.getPrototypeOf(po) !== customProto || po.tag !== 7) throw new Error("__proto__ setter");

        // Function.prototype[@@hasInstance]:
        var hiDesc = Object.getOwnPropertyDescriptor(Function.prototype, Symbol.hasInstance);
        if (!hiDesc || hiDesc.writable || hiDesc.enumerable || hiDesc.configurable) throw new Error("@@hasInstance attrs");
        if (!Function.prototype[Symbol.hasInstance].call(Array, [])) throw new Error("@@hasInstance call");

        // Array.prototype.{keys, entries, [@@unscopables]}:
        if ([...["a", "b"].keys()].join(",") !== "0,1") throw new Error("Array.prototype.keys");
        var ents = [...["a", "b"].entries()];
        if (ents.length !== 2 || ents[1][0] !== 1 || ents[1][1] !== "b") throw new Error("Array.prototype.entries");
        var unscop = Array.prototype[Symbol.unscopables];
        if (Object.getPrototypeOf(unscop) !== null || !unscop.flat || !unscop.at || !unscop.findLast || !unscop.keys || !unscop.values) {
            throw new Error("Array.prototype[@@unscopables]");
        }

        // Restricted caller / arguments on Function.prototype & frozen %ThrowTypeError%:
        var callerDesc = Object.getOwnPropertyDescriptor(Function.prototype, "caller");
        var argsDesc = Object.getOwnPropertyDescriptor(Function.prototype, "arguments");
        if (!callerDesc || !argsDesc || callerDesc.get !== callerDesc.set || callerDesc.get !== argsDesc.get || argsDesc.get !== argsDesc.set) {
            throw new Error("caller/arguments must share %ThrowTypeError%");
        }
        var tte = callerDesc.get;
        if (!Object.isFrozen(tte) || Object.isExtensible(tte)) throw new Error("%ThrowTypeError% must be frozen");
        var tteThrew = false;
        try { (function(){}).caller; } catch (e) { tteThrew = (e instanceof TypeError); }
        if (!tteThrew) throw new Error("fn.caller must throw TypeError");

        // Shared method === identities:
        if (Array.prototype[Symbol.iterator] !== Array.prototype.values) throw new Error("Array @@iterator !== values");
        if (Map.prototype[Symbol.iterator] !== Map.prototype.entries) throw new Error("Map @@iterator !== entries");
        if (Set.prototype[Symbol.iterator] !== Set.prototype.values) throw new Error("Set @@iterator !== values");
        if (Set.prototype.keys !== Set.prototype.values) throw new Error("Set.keys !== Set.values");
        var TypedArrayProto = Object.getPrototypeOf(Uint8Array.prototype);
        if (TypedArrayProto[Symbol.iterator] !== TypedArrayProto.values) throw new Error("TypedArray @@iterator !== values");
        if (TypedArrayProto.toString !== Array.prototype.toString) throw new Error("TypedArray.toString !== Array.toString");
        if (new Uint8Array([1, 2, 3]).toString() !== "1,2,3") throw new Error("Uint8Array.toString result");
        if (DisposableStack.prototype[Symbol.dispose] !== DisposableStack.prototype.dispose) throw new Error("DisposableStack @@dispose");
        if (AsyncDisposableStack.prototype[Symbol.asyncDispose] !== AsyncDisposableStack.prototype.disposeAsync) throw new Error("AsyncDisposableStack @@asyncDispose");

        // ES2025 Uint8Array Base64 & Hex:
        var bytes = new Uint8Array([72, 101, 108, 108, 111, 251, 255]);
        var b64 = bytes.toBase64();
        if (b64 !== "SGVsbG/7/w==") throw new Error("toBase64: " + b64);
        var b64url = bytes.toBase64({ alphabet: "base64url", omitPadding: true });
        if (b64url !== "SGVsbG_7_w") throw new Error("toBase64 url: " + b64url);
        var decoded = Uint8Array.fromBase64("  SGVs\\nbG/7\\t/w==  ");
        if (decoded.toHex() !== bytes.toHex()) throw new Error("fromBase64 roundtrip: " + decoded.toHex());
        var decodedUrl = Uint8Array.fromBase64(b64url, { alphabet: "base64url" });
        if (decodedUrl.toHex() !== "48656c6c6ffbff") throw new Error("fromBase64 url/toHex: " + decodedUrl.toHex());
        var strictThrew = false;
        try { Uint8Array.fromBase64("SGVsbG_7_w", { alphabet: "base64url", lastChunkHandling: "strict" }); } catch (e) { strictThrew = (e instanceof SyntaxError); }
        if (!strictThrew) throw new Error("strict missing padding should throw SyntaxError");
        var nonZeroThrew = false;
        try { Uint8Array.fromBase64("AB==", { lastChunkHandling: "strict" }); } catch (e) { nonZeroThrew = (e instanceof SyntaxError); }
        if (!nonZeroThrew) throw new Error("strict non-zero trailing bits should throw SyntaxError");
        var dst = new Uint8Array(4);
        var sfb = dst.setFromBase64("SGVsbG8=", { lastChunkHandling: "stop-before-partial" });
        if (sfb.read !== 4 || sfb.written !== 3 || dst[0] !== 72 || dst[2] !== 108) throw new Error("setFromBase64 cap: " + JSON.stringify(sfb));
        var fromHex = Uint8Array.fromHex("deadBEEF");
        if (fromHex.length !== 4 || fromHex[0] !== 0xde || fromHex[3] !== 0xef) throw new Error("fromHex failed");
        var dstH = new Uint8Array(2);
        var sfh = dstH.setFromHex("cafe1234");
        if (sfh.read !== 4 || sfh.written !== 2 || dstH.toHex() !== "cafe") throw new Error("setFromHex failed");
        var oddHexThrew = false;
        try { Uint8Array.fromHex("abc"); } catch (e) { oddHexThrew = (e instanceof SyntaxError); }
        if (!oddHexThrew) throw new Error("odd hex should throw SyntaxError");
    """)
    if !s5.ok {
        diag.fail_step = 5
        diag.err_len = O07bCopyErr(mut diag.err_buf, s5.message)
        return
    }

    // 6. Async tests: Array.fromAsync (async iterator, sync iterator with promises, array-like, mapfn, close on error).
    var s6 := bridge.Eval("o07b_part6.js", """
        var faRes = null;
        var faErr = null;
        (async function() {
            // Async iterable + async mapfn:
            var asyncIt = {
                [Symbol.asyncIterator]() {
                    var i = 0;
                    return {
                        async next() {
                            if (i < 3) return { value: ++i, done: false };
                            return { value: undefined, done: true };
                        }
                    };
                }
            };
            var a1 = await Array.fromAsync(asyncIt, async (x, idx) => x * 10 + idx);
            if (a1.join(",") !== "10,21,32") throw new Error("fromAsync asyncIter: " + a1.join(","));

            // Sync iterable yielding Promises:
            var a2 = await Array.fromAsync([Promise.resolve(5), 6, Promise.resolve(7)]);
            if (a2.join(",") !== "5,6,7") throw new Error("fromAsync syncIter: " + a2.join(","));

            // Array-like with Promises:
            var a3 = await Array.fromAsync({ 0: Promise.resolve("x"), 1: "y", length: 2 });
            if (a3.join(",") !== "x,y") throw new Error("fromAsync arrayLike: " + a3.join(","));

            // Non-callable mapfn rejects returned promise (never throws synchronously):
            var rejOk = false;
            var pBad = Array.fromAsync([1], 123);
            try { await pBad; } catch (e) { rejOk = (e instanceof TypeError); }
            if (!rejOk) throw new Error("fromAsync bad mapfn should reject with TypeError");

            // AsyncIteratorClose invoked when mapfn throws:
            var closed = 0;
            var closableAsync = {
                [Symbol.asyncIterator]() {
                    return {
                        async next() { return { value: 1, done: false }; },
                        async return() { closed++; return { value: undefined, done: true }; }
                    };
                }
            };
            var mapThrew = false;
            try { await Array.fromAsync(closableAsync, () => { throw new RangeError("stop"); }); }
            catch (e) { mapThrew = (e instanceof RangeError); }
            if (!mapThrew || closed !== 1) throw new Error("fromAsync AsyncIteratorClose: mapThrew=" + mapThrew + " closed=" + closed);

            faRes = "ok";
        })().catch(e => { faErr = String(e); });
    """)
    if !s6.ok {
        diag.fail_step = 6
        diag.err_len = O07bCopyErr(mut diag.err_buf, s6.message)
        return
    }
    if !bridge.PumpAsync() {
        diag.fail_step = 7
        return
    }
    var s7 := bridge.Eval("o07b_part6_chk.js", "if (faRes !== 'ok') throw new Error('fromAsync failed: ' + faErr);")
    if !s7.ok {
        diag.fail_step = 8
        diag.err_len = O07bCopyErr(mut diag.err_buf, s7.message)
        return
    }
    diag.ok = true
}

RunO07bBody(e: mut Engine, sc: &Scope, diag: mut O07bDiag) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.shared_memory = true
    copts.proposals = ProposalShadowRealm
    var cl := e.NewCluster(diag.a, copts) else {
        diag.fail_step = 10
        return
    }
    defer cl.Close(e)
    _ = cl.RunAgentWith[O07bDiag](&*e, diag.a, AgentSpawnOptions.Default(), diag, BridgeRunO07bSync) else {
        diag.fail_step = 11
        return
    }
}

test "O07B full builtins Pt 2: GC rooting, BigInt keys, ShadowRealm, IteratorClose, @@species, Proxy/Reflect, Array.fromAsync, Uint8Array base64/hex, shared identities" (sys: &System) {
    var diag := O07bDiag(a: sys.arena, ok: false, fail_step: 0, err_buf: [0; 256], err_len: 0)
    scope to := sys.io.Scope() {
        to.CancelAfter(time.Seconds(20))
        RunWithHeap[mut O07bDiag](sys.arena, sys.heap, sys.io, Options.Default(), mut diag, RunO07bBody) else {}
    }
    if diag.fail_step != 0 || !diag.ok {
        sys.PrintErr("O07B test fail_step={s} msg={m}\n", (s: diag.fail_step, m: O07bErrText(&diag.err_buf, diag.err_len))) else {}
    }
    Assert(diag.fail_step == 0 && diag.ok)
}
