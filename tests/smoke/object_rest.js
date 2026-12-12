// Why: Numeric property keys and reordered Proxy traps exercise different key representations.
// What: Object rest and spread copy enumerable own keys once, in source order, across GC.
// How: Check exclusions, a mutating getter, a large key set and observable trap calls.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: object rest ok
function check(value, label) {
    if (!value) throw new Error(label);
}
for (const k of [0, -0, 1, 2147483648, 4294967294, 4294967295, -1, 1.5, NaN, Infinity, 7n]) {
    let conversions = 0;
    const key = {
        [Symbol.toPrimitive](hint) {
            check(hint === "string", "hint");
            ++conversions;
            $262.gc();
            return k;
        }
    };
    const {[key]: picked, ...rest} = {[k]: "yes", keep: 2};
    check(conversions === 1 && picked === "yes", "coercion");
    check(Reflect.ownKeys(rest).join() === "keep" && rest.keep === 2, "excluded " + String(k));
}
const secret = Symbol("secret"), kept = Symbol("secret");
const events = [];
const source = new Proxy({0: 1, 1: 2, a: 3, [secret]: 4, [kept]: 5}, {
    ownKeys() { return [kept, "a", "0", secret, "1"]; },
    getOwnPropertyDescriptor(obj, k) {
        events.push("own " + String(k));
        $262.gc();
        return Reflect.getOwnPropertyDescriptor(obj, k);
    },
    get(obj, k) {
        events.push("get " + String(k));
        $262.gc();
        return obj[k];
    }
});
const {0: zero, [secret]: hidden, ...other} = source;
check(zero === 1 && hidden === 4 && other[kept] === 5 && !(secret in other), "symbol identity");
check(events.join() === "get 0,get Symbol(secret),own Symbol(secret),get Symbol(secret),own a,get a,own 1,get 1", "order");
const records = {
    get first() {
        delete this.later;
        this.extra = 1;
        $262.gc();
        return this;
    },
    later: 2,
    ["__proto__"]: 7
};
const copy = {...records};
check(copy.first === records && !("later" in copy) && !("extra" in copy), "snapshot");
check(copy.__proto__ === 7 && Object.getPrototypeOf(copy) === Object.prototype, "data property");
for (const values of [[4, 8, 15], [2.5, -0, NaN], [{}, {}, {}], ["x", undefined, 1n]]) {
    const expected = values.slice();
    Object.defineProperty(values, "after", {enumerable: true, get() {
        values[1] = "changed";
        $262.gc();
        return 42;
    }});
    const copied = {...values};
    $262.gc();
    check(Object.keys(copied).join() === "0,1,2,after" && copied.after === 42, "index order");
    check(expected.every((v, i) => Object.is(copied[i], v)), "independent storage");
}
const shifted = [{id: 0}, {id: 1}, {id: 2}];
shifted.shift();
const shiftedCopy = {...Object.freeze(shifted)};
shiftedCopy[0] = 33;
check(shifted[0].id === 1 && shiftedCopy[0] === 33 && shiftedCopy[1] === shifted[1], "start and attributes");
const {1: one, ...tail} = [10, 11, 12];
check(one === 11 && !(1 in tail) && tail[2] === 12, "exclude an index");
const merged = {0: -1, 2: 42, ...[7, 9]};
check(merged[0] === 7 && merged[2] === 42, "existing indices");
const sparse = {...[1, , 3]};
check(!(1 in sparse) && sparse[2] === 3, "holes");
const hiddenIndex = {...Object.defineProperty({0: 1}, 1, {value: 2})};
check(!(1 in hiddenIndex) && hiddenIndex[0] === 1, "nonenumerable index");
const many = {get start() { $262.gc(); return 1; }};
const count = 4200;
for (let i = 0; i < count; ++i) many["k" + i] = i;
const clone = {...many};
check(clone.start === 1 && clone.k4199 === count - 1 && Object.keys(clone).length === count + 1, "large");
print("object rest ok");
