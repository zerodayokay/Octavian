// Store Buffering (SB) SeqCst litmus test across two real concurrent agents (ECMA-262 §29.8).
// Layout in Int32Array(sab):
//   [0] = x, [1] = y, [2] = r0, [3] = r1, [4] = go0, [5] = go1, [6] = done0, [7] = done1
var litmusOk = false;
var litmusErr = null;
(function () {
    var sab = new SharedArrayBuffer(64);
    var ia = new Int32Array(sab);
    var rounds = 64;

    var w0Src =
        "self.onmessage = function(e) {" +
        "  var ia = new Int32Array(e.data);" +
        "  for (var r = 1; r <= " + rounds + "; r++) {" +
        "    while (Atomics.load(ia, 4) < r) { Atomics.pause(); }" +
        "    Atomics.store(ia, 0, 1);" +
        "    var seen = Atomics.load(ia, 1);" +
        "    Atomics.store(ia, 2, seen);" +
        "    Atomics.store(ia, 6, r);" +
        "  }" +
        "};";

    var w1Src =
        "self.onmessage = function(e) {" +
        "  var ia = new Int32Array(e.data);" +
        "  for (var r = 1; r <= " + rounds + "; r++) {" +
        "    while (Atomics.load(ia, 5) < r) { Atomics.pause(); }" +
        "    Atomics.store(ia, 1, 1);" +
        "    var seen = Atomics.load(ia, 0);" +
        "    Atomics.store(ia, 3, seen);" +
        "    Atomics.store(ia, 7, r);" +
        "  }" +
        "};";

    Promise.all([
        la.Agent.spawn(w0Src, { keepAlive: true }),
        la.Agent.spawn(w1Src, { keepAlive: true }),
    ]).then(function (ws) {
        var w0 = ws[0];
        var w1 = ws[1];
        w0.post(sab);
        w1.post(sab);
        for (var r = 1; r <= rounds; r++) {
            Atomics.store(ia, 0, 0);
            Atomics.store(ia, 1, 0);
            Atomics.store(ia, 2, -1);
            Atomics.store(ia, 3, -1);
            Atomics.store(ia, 4, r);
            Atomics.store(ia, 5, r);
            while (Atomics.load(ia, 6) < r || Atomics.load(ia, 7) < r) {
                Atomics.pause();
            }
            var r0 = Atomics.load(ia, 2);
            var r1 = Atomics.load(ia, 3);
            if (r0 === 0 && r1 === 0) {
                w0.terminate();
                w1.terminate();
                throw new Error("SB SeqCst violation at round " + r + ": r0=0, r1=0");
            }
        }
        w0.terminate();
        w1.terminate();
        litmusOk = true;
    }).catch(function (e) {
        litmusErr = String(e);
    });
})();
