// A throwing conversion cannot leave half a line or swallow reentrant output.
// expect-exit: 0
// expect-stdout: log 7 true null
// expect-stdout: info Symbol(ticket)
// expect-stdout: nested
// expect-stdout: before after
// expect-stdout: caught TypeError
// expect-stdout: debug undefined
// expect-stdout: finished
// expect-stderr-contains: Assertion failed: quantity 0
const log = console.log;
log("log", 7, true, null);
console.info("info", Symbol("ticket"));
log("before", { toString() { console.log("nested"); return "after"; } });
try {
    print("incomplete", { toString() { throw new TypeError("stop"); } });
} catch (e) {
    log("caught", e.name);
}
console.debug("debug", undefined);
console.assert(true, { toString() { throw new Error("unreachable"); } });
console.assert(false, "quantity", 0);
console.warn("order", 15);
console.error("cancelled");
Promise.resolve().then(() => console.log("finished"));
