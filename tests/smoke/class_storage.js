// Why: A class's instance definitions must outlive GC and be invisible to reflection.
// What: Check the inline capture limit, dictionary objects, and both accessor orders.
// How: Keep the class and instances across collections, then stamp a frozen object.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: class storage ok
function check(x, label) {
    if (!x) throw new Error(label);
}
function captured(n) {
    const names = Array.from({length:n}, (_, i) => "x" + i);
    const init = names.map((name, i) => "let " + name + "=" + (i + 1) + ";").join("");
    const sum = names.join("+") || "0";
    return Function(init + "return class { field = 3; #inc() { return this.field + 2; }" +
        " constructor() { this.value = this.#inc() + (" + sum + "); } }")();
}
for (const n of [0, 1, 2, 62, 63, 64, 65, 129]) {
    const C = captured(n);
    $262.gc();
    const a = new C();
    $262.gc();
    const b = new C();
    check(a.value === 5 + n * (n + 1) / 2 && a.value === b.value, "captures " + n);
    check(Reflect.ownKeys(C).join() === "length,name,prototype", "hidden plan");
}
class Base { constructor(obj) { return obj; } }
class Stamp extends Base {
    #value = 0;
    get #x() { return this.#value; }
    set #x(v) { this.#value = v; }
    static set #n(v) { this.count = v; }
    static get #n() { return this.count; }
    static write(o, v) { this.#n = v; o.#x = this.#n; }
    static read(o) { return o.#x; }
}
const frozen = new Stamp(Object.freeze({}));
const dict = {remove: 1, keep: 2};
delete dict.remove;
new Stamp(dict);
Stamp.write(frozen, 9);
Stamp.write(dict, 12);
$262.gc();
check(Stamp.read(frozen) === 9 && Stamp.read(dict) === 12, "distinct instances");
check(!Reflect.ownKeys(frozen).length && Object.keys(dict).join() === "keep", "reflection");
let duplicate = false;
try { new Stamp(dict); } catch (e) { duplicate = e instanceof TypeError; }
check(duplicate && Stamp.read(dict) === 12, "no duplicate stamps");
print("class storage ok");
