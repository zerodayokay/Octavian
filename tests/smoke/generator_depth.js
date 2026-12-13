// Why: The caller can fit on the stack when the generator body cannot.
// What: Retry a synchronous resume and settle every async request in order.
// How: Request the next value while unwinding from the JS depth limit.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: generator depth ok
function nearLimit(iterator) {
    let result;
    let failure;
    let attempts = 0;
    function descend() {
        try {
            descend();
        } catch (error) {
            // Even checking instanceof here would need another stack frame.
            failure = error;
            if (++attempts > 8) throw error;
        }
        if (!result) result = iterator.next();
    }
    descend();
    if (!(failure instanceof RangeError)) throw new Error("missing depth error");
    return result;
}
const sync = (function* () { yield 1; yield 2; return 3; })();
sync.next();
const resumed = nearLimit(sync);
if (resumed.done || resumed.value !== 2 || sync.next().value !== 3)
    throw new Error("lost synchronous suspension");
const stream = (async function* () { yield 4; yield 5; return 6; })();
const first = nearLimit(stream);
const second = stream.next();
$262.gc();
Promise.allSettled([first, second]).then(([a, b]) => {
    const refused = a.status === "rejected";
    if (refused ? !(a.reason instanceof RangeError) : a.value.done || a.value.value !== 4)
        throw new Error("first request");
    if (b.status !== "fulfilled" || b.value.done || b.value.value !== (refused ? 4 : 5))
        throw new Error("second request");
    print("generator depth ok");
});
