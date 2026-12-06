// Train 101 Atomics.wait / Atomics.notify / Atomics.pause cross-agent litmus test (Int32Array & BigInt64Array).
// Layout in SharedArrayBuffer(64):
//   Int32Array[0] = round wait cell, Int32Array[1] = ready/ack, Int32Array[2] = result code (1=ok, >1=err)
//   Int32Array[3] = guaranteed-blocking cell, Int32Array[4] = blocked ready flag, Int32Array[5] = sleeper scratch
//   BigInt64Array[4] (byte offset 32) = i64 wait cell
var litmusOk = false;
var litmusErr = null;
(function () {
    var sab = new SharedArrayBuffer(64);
    var ia = new Int32Array(sab);
    var bi = new BigInt64Array(sab);

    // Immediate non-blocking cases on caller:
    if (Atomics.wait(ia, 0, 99, 100) !== "not-equal") {
        throw new Error("expected immediate not-equal on Int32Array");
    }
    if (Atomics.wait(ia, 0, 0, 0) !== "timed-out") {
        throw new Error("expected immediate timed-out on timeout=0");
    }
    if (Atomics.wait(bi, 4, BigInt(123), 100) !== "not-equal") {
        throw new Error("expected immediate not-equal on BigInt64Array");
    }

    var waiterSrc =
        "self.onmessage = function(e) {" +
        "  var ia = new Int32Array(e.data);" +
        "  var bi = new BigInt64Array(e.data);" +
        "  for (var r = 1; r <= 8; r++) {" +
        "    Atomics.store(ia, 1, r);" +
        "    var res = Atomics.wait(ia, 0, r - 1, 5000);" +
        "    if (res !== 'ok' && !(res === 'not-equal' && Atomics.load(ia, 0) === r)) {" +
        "      Atomics.store(ia, 2, 9); return;" +
        "    }" +
        "  }" +
        "  Atomics.store(ia, 4, 1);" +
        "  var resBlock = Atomics.wait(ia, 3, 0, 5000);" +
        "  if (resBlock !== 'ok') { Atomics.store(ia, 2, 7); return; }" +
        "  Atomics.store(ia, 1, 100);" +
        "  var res64 = Atomics.wait(bi, 4, BigInt(0), 5000);" +
        "  if (res64 !== 'ok' && !(res64 === 'not-equal' && Atomics.load(bi, 4) === BigInt(42))) {" +
        "    Atomics.store(ia, 2, 8); return;" +
        "  }" +
        "  Atomics.store(ia, 2, 1);" +
        "};";

    la.Agent.spawn(waiterSrc, { keepAlive: true, canBlock: true }).then(function (w) {
        w.post(sab);
        for (var r = 1; r <= 8; r++) {
            while (Atomics.load(ia, 1) < r && Atomics.load(ia, 2) === 0) {
                Atomics.pause();
            }
            Atomics.store(ia, 0, r);
            Atomics.notify(ia, 0, 1);
        }
        // Wait until worker reaches guaranteed-blocking wait, then sleep 30 ms before notifying.
        while (Atomics.load(ia, 4) === 0 && Atomics.load(ia, 2) === 0) {
            Atomics.pause();
        }
        Atomics.wait(ia, 5, 0, 30);
        Atomics.store(ia, 3, 1);
        var woke = Atomics.notify(ia, 3, 1);
        if (woke !== 1) {
            Atomics.store(ia, 2, 6);
        }
        while (Atomics.load(ia, 1) < 100 && Atomics.load(ia, 2) === 0) {
            Atomics.pause();
        }
        Atomics.wait(ia, 5, 0, 20);
        Atomics.store(bi, 4, BigInt(42));
        Atomics.notify(bi, 4, 1);
        while (Atomics.load(ia, 2) === 0) {
            Atomics.pause();
        }
        var code = Atomics.load(ia, 2);
        w.terminate();
        if (code !== 1) {
            throw new Error("wait_notify worker failed with code=" + code);
        }
        litmusOk = true;
    }).catch(function (e) {
        litmusErr = String(e);
    });
})();
