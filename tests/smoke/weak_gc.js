// Smoke (WK1-WK6): Halo weak & ephemeron collection, KeptObjects lifetime, and FinalizationRegistry cleanup.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: sync 123
// expect-stdout: fr held-ok
// expect-stdout: after undefined
// expect-stdout: chain 1000 1000 true true undefined

var fwd = new WeakMap();
var rev = new WeakMap();
var ws = new WeakSet();
var root = { tag: 0 };
ws.add(root);

var deadChainWr = null;
(function () {
    var nodes = [root];
    for (var i = 1; i <= 1000; i++) {
        var o = { tag: i };
        nodes.push(o);
        fwd.set(nodes[i - 1], o);
    }
    for (var i = 1000; i >= 1; i--) {
        rev.set(nodes[i - 1], nodes[i]);
    }
    var dead = [];
    for (var j = 0; j < 20; j++) {
        dead.push({ d: j });
    }
    for (var j = 0; j < 19; j++) {
        rev.set(dead[j], dead[j + 1]);
    }
    deadChainWr = new WeakRef(dead[0]);
    ws.add(dead[0]);
})();

var wrSync = null;
(function () {
    wrSync = new WeakRef({ v: 123 });
})();

var fr = new FinalizationRegistry(function (held) {
    print("fr", held.tag);
});
(function () {
    fr.register({ gone: 1 }, { tag: "held-ok" });
})();

$262.gc();
for (var k = 0; k < 4; k++) {}
print("sync", wrSync.deref().v);

Promise.resolve().then(function () {
    $262.gc();
    for (var k = 0; k < 4; k++) {}
    print("after", String(wrSync.deref()));
    var cf = root;
    for (var i = 0; i < 1000; i++) {
        cf = fwd.get(cf);
    }
    var cr = root;
    for (var i = 0; i < 1000; i++) {
        cr = rev.get(cr);
    }
    print("chain", cf.tag, cr.tag, fwd.has(root), ws.has(root), String(deadChainWr.deref()));
});
