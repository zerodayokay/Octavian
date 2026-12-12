// Why: Variadic functions use arguments to inspect large batches from another library.
// What: Repeatedly pass 1,024 mixed values and retain the argument object for a caller.
// How: Validate the original object identity and sample different indices on each pass.
const size = 1024;
const batches = 1600;
const marker = {id: 7};
const args = Array(size).fill(marker);
args[0] = 12;
args[size - 1] = 17;
function capture() {
    "use strict";
    return arguments;
}
function run() {
    let total = 0;
    for (let i = 0; i < batches; ++i) {
        const values = capture.apply(null, args);
        const middle = 1 + i % (size - 2);
        if (values.length !== size || values[middle] !== marker) throw new Error("capture");
        total += values[0] + values[middle].id + values[size - 1];
    }
    return total;
}
const sum = run();
if (sum !== batches * (12 + marker.id + 17)) throw new Error("sum");
print(sum);
