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
const many = {get start() { $262.gc(); return 1; }};
const count = 4200;
for (let i = 0; i < count; ++i) many["k" + i] = i;
const clone = {...many};
check(clone.start === 1 && clone.k4199 === count - 1 && Object.keys(clone).length === count + 1, "large");
print("object rest ok");
