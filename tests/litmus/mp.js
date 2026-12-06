// Message Passing (MP) release/acquire litmus test across two real concurrent agents (ECMA-262 §29.8).
// Layout in Int32Array(sab):
//   [0] = payload0, [1] = payload1, [2] = flag, [3] = ack, [4] = badCount
var litmusOk = false;
var litmusErr = null;
(function () {
    var sab = new SharedArrayBuffer(64);
    var ia = new Int32Array(sab);
    var rounds = 64;

    var consumerSrc =
        "self.onmessage = function(e) {" +
        "  var ia = new Int32Array(e.data);" +
        "  for (var r = 1; r <= " + rounds + "; r++) {" +
        "    while (Atomics.load(ia, 2) < r) { Atomics.pause(); }" +
        "    var p0 = ia[0];" +
        "    var p1 = ia[1];" +
        "    if (p0 !== r * 10 || p1 !== r * 100 + 7) {" +
        "      Atomics.add(ia, 4, 1);" +
        "    }" +
        "    Atomics.store(ia, 3, r);" +
        "  }" +
        "};";

    la.Agent.spawn(consumerSrc, { keepAlive: true }).then(function (w) {
        w.post(sab);
        for (var r = 1; r <= rounds; r++) {
            ia[0] = r * 10;
            ia[1] = r * 100 + 7;
            Atomics.store(ia, 2, r);
            while (Atomics.load(ia, 3) < r) {
                Atomics.pause();
            }
        }
        var bad = Atomics.load(ia, 4);
        w.terminate();
        if (bad !== 0) {
            throw new Error("MP release/acquire violation: bad=" + bad);
        }
        litmusOk = true;
    }).catch(function (e) {
        litmusErr = String(e);
    });
})();
