// Train 101 Atomics.waitAsync cross-agent litmus test (sync not-equal/timed-out + async notify + async finite timeout).
var litmusOk = false;
var litmusErr = null;
(function () {
    var sab = new SharedArrayBuffer(64);
    var ia = new Int32Array(sab);

    // 1. Synchronous not-equal and timeout=0:
    var rNe = Atomics.waitAsync(ia, 0, 7, 100);
    if (rNe.async !== false || rNe.value !== "not-equal") {
        throw new Error("waitAsync sync not-equal failed");
    }
    var rTo0 = Atomics.waitAsync(ia, 0, 0, 0);
    if (rTo0.async !== false || rTo0.value !== "timed-out") {
        throw new Error("waitAsync sync timed-out failed");
    }

    // 2. Async finite timeout:
    var rFin = Atomics.waitAsync(ia, 1, 0, 25);
    if (rFin.async !== true) {
        throw new Error("waitAsync finite timeout should be async");
    }

    // 3. Async cross-agent notification:
    var rNotify = Atomics.waitAsync(ia, 0, 0, 5000);
    if (rNotify.async !== true) {
        throw new Error("waitAsync cross-agent wait should be async");
    }

    var notifierSrc =
        "self.onmessage = function(e) {" +
        "  var ia = new Int32Array(e.data);" +
        "  Atomics.store(ia, 0, 1);" +
        "  Atomics.notify(ia, 0, 1);" +
        "};";

    la.Agent.spawn(notifierSrc, { keepAlive: true }).then(function (w) {
        w.post(sab);
        return Promise.all([rNotify.value, rFin.value]).then(function (vals) {
            w.terminate();
            if (vals[0] !== "ok") {
                throw new Error("waitAsync expected ok, got " + vals[0]);
            }
            if (vals[1] !== "timed-out") {
                throw new Error("waitAsync finite expected timed-out, got " + vals[1]);
            }
            litmusOk = true;
        });
    }).catch(function (e) {
        litmusErr = String(e);
    });
})();
