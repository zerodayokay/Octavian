// CoRR coherence + atomic RMW (Atomics.add & Atomics.compareExchange) linearizability litmus test.
// Layout in Int32Array(sab):
//   [0] = addCounter, [1] = casCounter, [2] = doneCount
var litmusOk = false;
var litmusErr = null;
(function () {
    var sab = new SharedArrayBuffer(64);
    var ia = new Int32Array(sab);
    var iters = 500;

    var workerSrc =
        "self.onmessage = function(e) {" +
        "  var ia = new Int32Array(e.data);" +
        "  for (var i = 0; i < " + iters + "; i++) {" +
        "    Atomics.add(ia, 0, 1);" +
        "    for (;;) {" +
        "      var cur = Atomics.load(ia, 1);" +
        "      if (Atomics.compareExchange(ia, 1, cur, cur + 1) === cur) break;" +
        "    }" +
        "  }" +
        "  Atomics.add(ia, 2, 1);" +
        "};";

    Promise.all([
        la.Agent.spawn(workerSrc, { keepAlive: true }),
        la.Agent.spawn(workerSrc, { keepAlive: true }),
    ]).then(function (ws) {
        ws[0].post(sab);
        ws[1].post(sab);
        while (Atomics.load(ia, 2) < 2) {
            Atomics.pause();
        }
        var sumAdd = Atomics.load(ia, 0);
        var sumCas = Atomics.load(ia, 1);
        ws[0].terminate();
        ws[1].terminate();
        if (sumAdd !== iters * 2 || sumCas !== iters * 2) {
            throw new Error("Coherence/RMW mismatch: add=" + sumAdd + " cas=" + sumCas);
        }
        litmusOk = true;
    }).catch(function (e) {
        litmusErr = String(e);
    });
})();
