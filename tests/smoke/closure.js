// Smoke (L-361): a counter closure called twice.
// expect-exit: 0
// expect-stdout: 2
function makeCounter() {
    var n = 0;
    return function () {
        n = n + 1;
        return n;
    };
}
var c = makeCounter();
c();
print(c());
