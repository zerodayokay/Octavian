// Why: A property replacement need not change the receiver's shape.
// What: Warm the intrinsic constructor and species checks, then mutate both.
// How: Check getter calls, constructor identity and exceptions through GC.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: promise guards ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
const ready = Promise.resolve(42);
const chain = () => ready.then(n => n + 1);
class Derived extends Promise {}
const original = Object.getOwnPropertyDescriptor(Promise, Symbol.species);
async function exercise() {
    for (let i = 0; i < 20; ++i) check(await chain() === 43, "warm");
    Promise.prototype.constructor = Derived;
    let child;
    try { child = chain(); } finally { Promise.prototype.constructor = Promise; }
    check(child instanceof Derived && await child === 43, "constructor");
    let gets = 0;
    Object.defineProperty(Promise, Symbol.species, {
        configurable: true,
        get() {
            ++gets;
            $262.gc();
            return Derived;
        }
    });
    try { child = chain(); } finally { Object.defineProperty(Promise, Symbol.species, original); }
    check(gets === 1 && child instanceof Derived && await child === 43, "species");
    const failure = {};
    let caught = false;
    Object.defineProperty(ready, "constructor", {
        configurable: true,
        get() { throw failure; }
    });
    try { await ready; } catch (e) { caught = e === failure; }
    check(caught, "await");
    caught = false;
    try { chain(); } catch (e) { caught = e === failure; }
    check(caught, "then");
    delete ready.constructor;
    check(await chain() === 43, "after delete");
}
exercise().then(() => print("promise guards ok"), e => { throw e; });
