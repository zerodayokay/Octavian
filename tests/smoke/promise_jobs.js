// L3-38 BI12: the installed Promise core runs jobs FIFO after the script, including thenable adoption.
// expect-exit: 0
// expect-stdout: function 1 true true
// expect-stdout: 2 1 1 1 1 1 0
// expect-stdout: resolve identity true
// expect-stdout: resolve 10
// expect-stdout: try args 2 3
// expect-stdout: executor metadata 2 7 length,marker
// expect-stdout: custom capability 42
// expect-stdout: script done
// expect-stdout: pending first 10
// expect-stdout: pending second 10
// expect-stdout: reject reason
// expect-stdout: thenable call
// expect-stdout: try result 5
// expect-stdout: try error true
// expect-stdout: finally callback
// expect-stdout: chain 11
// expect-stdout: adopted 20
// expect-stdout: throw in thenable true
// expect-stdout: finally value 10
print(typeof Promise, Promise.length, Promise.prototype.constructor === Promise,
    Object.getPrototypeOf(Promise.prototype) === Object.prototype);
print(Promise.prototype.then.length, Promise.prototype.catch.length, Promise.prototype.finally.length,
    Promise.resolve.length, Promise.reject.length, Promise.try.length, Promise.withResolvers.length);

var pending = Promise.withResolvers();
print("resolve identity", Promise.resolve(pending.promise) === pending.promise);
pending.promise.then(function (value) {
    print("pending first", value);
    return value + 1;
}).then(function (value) { print("chain", value); });
pending.promise.then(function (value) { print("pending second", value); });
new Promise(function (resolve) {
    print("resolve", 10);
    resolve(10);
}).then(pending.resolve);
pending.resolve(10);
pending.reject("too late");

Promise.reject("reason").catch(function (reason) { print("reject", reason); });
Promise.resolve({
    then: function (resolve, reject) {
        print("thenable call");
        resolve(20);
        reject("too late");
    }
}).then(function (value) { print("adopted", value); });

Promise.try(function (a, b) {
    print("try args", a, b);
    return a + b;
}, 2, 3).then(function (value) { print("try result", value); });
Promise.try().catch(function (error) { print("try error", error instanceof TypeError); });

Promise.resolve(pending.promise).finally(function () {
    print("finally callback");
}).then(function (value) { print("finally value", value); });

var capability = Promise.withResolvers.call(function (executor) {
    executor.marker = 7;
    delete executor.name;
    Object.freeze(executor);
    executor(function (value) { return value; }, function (reason) { throw reason; });
    print("executor metadata", executor.length, executor.marker, Object.getOwnPropertyNames(executor).join(","));
});
print("custom capability", capability.resolve(42));

var abrupt = {};
Promise.resolve({ then: function () { throw abrupt; } }).catch(function (error) {
    print("throw in thenable", error === abrupt);
});
print("script done");
