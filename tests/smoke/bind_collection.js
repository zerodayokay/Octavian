// Why: A Proxy's getPrototypeOf trap may move a young object while bind is running.
// What: Retain argument and receiver identity through the trap and a later collection.
// How: Exercise empty, short and large argument lists, nested binds and a throwing trap.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: bind collection ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
let calls = 0;
const handler = {
    getPrototypeOf(target) {
        ++calls;
        $262.gc();
        return Reflect.getPrototypeOf(target);
    }
};
function trial(count) {
    const receiver = {count};
    const first = {value: 1};
    const last = {value: 2};
    const tail = {value: 3};
    const args = Array(count).fill(first);
    if (count) args[count - 1] = last;
    function target() {
        check(this === receiver, "receiver");
        check(arguments.length === count + 1 && arguments[count] === tail, "trailing argument");
        if (count) {
            check(arguments[0] === first && arguments[count - 1] === last, "bound identities");
            for (let i = 1; i < count - 1; ++i) check(arguments[i] === first, "middle");
        }
    }
    const bound = new Proxy(target, handler).bind(receiver, ...args);
    $262.gc();
    bound.bind(null, tail)();
}
trial(2);
trial(0);
trial(96);
trial(8192);
check(calls === 4, "getPrototypeOf count");
const marker = {};
const rejected = new Proxy(function () {}, {
    getPrototypeOf() {
        $262.gc();
        throw marker;
    }
});
let caught;
try { rejected.bind({}, {}); } catch (e) { caught = e; }
check(caught === marker, "trap exception");
function Example(a, b, c) {
    this.ok = a === marker && b === receiver && c === end;
}
const receiver = {};
const end = {};
const nt = new Proxy(Example, {
    get(target, key, recv) {
        if (key === "prototype") $262.gc();
        return Reflect.get(target, key, recv);
    }
});
check(Reflect.construct(Example, [marker, receiver, end], nt).ok, "construction arguments");
const chain = Example.bind(null, marker).bind(null, receiver);
check(Reflect.construct(chain, [end], nt).ok, "bound constructor arguments");
const target = new Proxy(Example, {
    get apply() {
        $262.gc();
        return function (fn, self, args) {
            check(args.length === 8192 && args[0] === marker && args[8191] === end, "trap arguments");
            return self;
        };
    }
});
const many = Array(8192).fill(marker);
many[8191] = end;
check(target.apply(receiver, many) === receiver, "large call");
print("bind collection ok");
