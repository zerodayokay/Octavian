// warmBatchSize == 0 selects calibration in a separate process.
(function () {
    var write = typeof print === "function" ? print : console.log;
    var precise = typeof performance !== "undefined" && typeof performance.now === "function";
    function now() { return precise ? performance.now() : Date.now(); }
    function batch(count, start) {
        var begin = now();
        for (var i = 0; i < count; i++) warmKernel(start + i);
        var elapsed = now() - begin;
        if (elapsed < 0) throw new Error("clock moved backwards");
        return elapsed;
    }
    if (warmBatchSize === 0) {
        for (var n = 1; n <= 1048576; n *= 2) {
            batch(n, 0);
            if (batch(n, n) >= (precise ? 1 : 30)) { write(n); return; }
        }
        throw new Error("unable to calibrate batch");
    }
    var first = batch(1, 0);
    var samples = [];
    for (var k = 0; k < 16; k++) samples.push(batch(warmBatchSize, 1 + k * warmBatchSize));
    write(JSON.stringify([first].concat(samples)));
})();
