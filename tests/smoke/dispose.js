// Smoke (L3-BI1): SuppressedError, DisposableStack, AsyncDisposableStack, [Symbol.dispose], [Symbol.asyncDispose], and [Symbol.toStringTag].
// expect-exit: 0
// expect-stdout: sup SuppressedError e1 s1 msg true true SuppressedError
// expect-stdout: sync false true r-use,r-adopt:42,r-defer true true ReferenceError
// expect-stdout: move false true moved-1
// expect-stdout: suppress true first second
// expect-stdout: tags DisposableStack AsyncDisposableStack true true
// expect-stdout: errs TypeError TypeError
// expect-stdout: async false true a-sync,a-async:7,a-defer function disposeAsync
var se = new SuppressedError("e1", "s1", "msg");
var seNoNew = SuppressedError("e2", "s2");
print("sup",
    se.name,
    se.error,
    se.suppressed,
    se.message,
    se instanceof Error,
    se instanceof SuppressedError,
    seNoNew.name);

var syncLog = [];
var ds = new DisposableStack();
var d0 = ds.disposed;
var used = ds.use({
    tag: "r-use",
    [Symbol.dispose]: function () { syncLog.push(this.tag); }
});
var adopted = ds.adopt(42, function (v) { syncLog.push("r-adopt:" + v); });
ds.defer(function () { syncLog.push("r-defer"); });
// LIFO order: defer, then adopt, then use.
ds[Symbol.dispose]();
ds.dispose();
var eAfter = "ok";
try { ds.defer(function () {}); } catch (e) { eAfter = e.name; }
print("sync", d0, ds.disposed, syncLog.reverse().join(","), used.tag === "r-use", adopted === 42, eAfter);

var moveLog = [];
var ds1 = new DisposableStack();
ds1.defer(function () { moveLog.push("moved-1"); });
var ds2 = ds1.move();
print("move", ds2.disposed, ds1.disposed, (ds2.dispose(), moveLog.join(",")));

var supStack = new DisposableStack();
supStack.defer(function () { throw "first"; });
supStack.defer(function () { throw "second"; });
var caughtSup = null;
try {
    supStack.dispose();
} catch (e) {
    caughtSup = e;
}
print("suppress", caughtSup instanceof SuppressedError, caughtSup.error, caughtSup.suppressed);

print("tags",
    DisposableStack.prototype[Symbol.toStringTag],
    AsyncDisposableStack.prototype[Symbol.toStringTag],
    (new DisposableStack())[Symbol.toStringTag] === "DisposableStack",
    (new AsyncDisposableStack())[Symbol.toStringTag] === "AsyncDisposableStack");

var eSyncNoNew = "ok", eAsyncNoNew = "ok";
try { DisposableStack(); } catch (e) { eSyncNoNew = e.name; }
try { AsyncDisposableStack(); } catch (e) { eAsyncNoNew = e.name; }
print("errs", eSyncNoNew, eAsyncNoNew);

var asyncLog = [];
var ads = new AsyncDisposableStack();
var a0 = ads.disposed;
ads.use({
    [Symbol.dispose]: function () { asyncLog.push("a-sync"); }
});
ads.adopt(7, function (v) {
    return Promise.resolve(v).then(function (n) { asyncLog.push("a-async:" + n); });
});
ads.defer(function () { asyncLog.push("a-defer"); });
ads[Symbol.asyncDispose]().then(function () {
    print("async", a0, ads.disposed, asyncLog.reverse().join(","),
        typeof AsyncDisposableStack.prototype[Symbol.asyncDispose],
        AsyncDisposableStack.prototype[Symbol.asyncDispose].name);
});
