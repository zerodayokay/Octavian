// Why: Object literal definitions must ignore inherited setters even at
// a site warmed by many generator resumptions.
// What: Check fresh definitions, a duplicate key and resumption values.
// How: Change prototypes, collect and send references through next().
// expect-exit: 0
// expect-stdout: resumed definitions ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
let writes = 0;
const accessor = {set data(value) { ++writes; }};
const frozen = Object.defineProperty({}, "data", {value: 3});
function* records() {
    let prior = null;
    for (let i = 0; i < 256; ++i) {
        const proto = i < 128 ? accessor : frozen;
        const item = {__proto__: proto, data: prior, index: i};
        prior = yield {item, data: 0, data: prior};
    }
    return prior;
}
const stream = records();
let input = null;
for (let i = 0; i < 256; ++i) {
    const result = stream.next(input);
    if (i === 80 || i === 192) $262.gc();
    const row = result.value;
    check(!result.done && row.item.index === i && row.data === input, "record");
    const desc = Object.getOwnPropertyDescriptor(row.item, "data");
    check(desc.value === input && desc.writable && desc.configurable && desc.enumerable, "definition");
    check(Object.getPrototypeOf(row.item) === (i < 128 ? accessor : frozen), "prototype");
    input = {key: i};
}
const end = stream.next(input);
check(end.done && end.value === input && writes === 0, "completion");
print("resumed definitions ok");
