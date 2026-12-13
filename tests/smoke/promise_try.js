// Why: Promise.try can reuse its callback's promise, and subclass constructors run user code.
// What: Receiver checks, callback ordering, identity and rooted rejection reasons.
// How: Observe a subclass under collection and force an exception in PromiseResolve.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: promise try ok
function check(ok, where) {
    if (!ok) throw new Error(where);
}
const log = [];
class Child extends Promise {
    constructor(executor) {
        log.push("new");
        $262.gc();
        super(executor);
    }
}
const child = Child.resolve(8);
log.length = 0;
check(Child.try(() => child) === child && !log.length, "identity");
const reason = {};
const failure = Child.try((x, y) => {
    log.push("call");
    check(x === 1 && y === 2, "arguments");
    throw reason;
}, 1, 2);
check(log.join() === "call,new", "construction order");
let calls = 0;
function count() { ++calls; }
try { Promise.try.call(null, count); } catch (e) { check(e instanceof TypeError, "receiver"); }
check(calls === 0, "object check");
try { Promise.try.call({}, count); } catch (e) { check(e instanceof TypeError, "constructor"); }
check(calls === 1, "callback before capability");
const broken = Promise.resolve();
Object.defineProperty(broken, "constructor", {get() { throw reason; }});
let caught;
try { Promise.try(() => broken); } catch (e) { caught = e; }
check(caught === reason, "abrupt PromiseResolve");
failure.then(() => print("fulfilled"), e => {
    if (e === reason) print("promise try ok");
});
