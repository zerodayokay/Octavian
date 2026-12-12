// Why: A prototype can gain indexed data without changing its named properties.
// What: Check holes, toJSON getters and callable members after a cached traversal.
// How: Prime the shape pair, mutate one prototype at a time, then undo each change.
// expect-exit: 0
// expect-stdout: JSON guards ok
function eq(actual, expected) {
    if (actual !== expected) throw new Error(actual + " vs " + expected);
}
const data = { rows: [1, , 3], type: "table" };
const base = '{"rows":[1,null,3],"type":"table"}';
for (let i = 0; i < 4000; ++i) eq(JSON.stringify(data), base);
Array.prototype[1] = 2;
eq(JSON.stringify(data), '{"rows":[1,2,3],"type":"table"}');
delete Array.prototype[1];
eq(JSON.stringify(data), base);
Object.prototype[1] = "inherited";
eq(JSON.stringify(data), '{"rows":[1,"inherited",3],"type":"table"}');
delete Object.prototype[1];
eq(JSON.stringify(data), base);
let reads = 0;
Object.defineProperty(Array.prototype, "toJSON", {
    get() { reads++; return function (key) { return key + this.length; }; },
    configurable: true
});
eq(JSON.stringify(data), '{"rows":"rows3","type":"table"}');
eq(reads, 1);
delete Array.prototype.toJSON;
eq(JSON.stringify(data), base);
Object.defineProperty(Object.prototype, "toJSON", {
    value(key) { return key === "" ? "root" : this; }, configurable: true
});
eq(JSON.stringify(data), '"root"');
delete Object.prototype.toJSON;
eq(JSON.stringify(data), base);
function f() {}
const obj = { a: 2, b: f, c: [f] };
eq(JSON.stringify(obj), '{"a":2,"c":[null]}');
f.toJSON = function (key) { return key; };
eq(JSON.stringify(obj), '{"a":2,"b":"b","c":["0"]}');
delete f.toJSON;
eq(JSON.stringify(obj), '{"a":2,"c":[null]}');
let count = 0;
const withGetter = { a: data, get b() { ++count; return f; }, c: 1 };
eq(JSON.stringify(withGetter), '{"a":' + base + ',"c":1}');
eq(count, 1);
print("JSON guards ok");
