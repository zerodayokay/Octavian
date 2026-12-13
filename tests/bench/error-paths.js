// Why: Deeply nested failures need a stack even when a catch never reads it.
// What: Build and catch 50,000 four-frame errors during request validation.
// How: Check the message at the outer boundary and count every caught failure.
const requests = 50000;
function validate(id) {
    if (id < 0) throw new TypeError("invalid id");
    return id;
}
function resolve(id) {
    return validate(id);
}
function handle(id) {
    return resolve(id);
}
let caught = 0;
for (let i = 1; i <= requests; ++i) {
    try { handle(-i); }
    catch (err) {
        if (err.name !== "TypeError" || err.message !== "invalid id") throw err;
        ++caught;
    }
}
if (caught !== requests) throw new Error("missed exception");
print(caught);
