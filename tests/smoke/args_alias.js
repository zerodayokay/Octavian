// Smoke (L-361): a sloppy function's mapped arguments object aliases its parameters (10.4.4.7).
// expect-exit: 0
// expect-stdout: 9
// expect-stdout: 8
// expect-stdout: true
// expect-stdout: true
// expect-stdout: 1
// expect-stdout: 2
// expect-stdout: 1
// expect-stdout: true
// expect-stdout: true
// expect-stdout: true
// expect-stdout: true
function f(a) { arguments[0] = 9; return a; }
print(f(1));

// Parameter writes reach the object, even when both outlive their original call.
function escaped(a) { return [arguments, (v) => { a = v; }]; }
var pair = escaped(1);
pair[1](8);
print(pair[0][0]);

// Only the last occurrence maps. An omitted last occurrence still suppresses the first.
function duplicate(a, a) {
    arguments[0] = 7;
    var before = a;
    arguments[1] = 9;
    return before === 2 && a === 9 && arguments[0] === 7;
}
function missing(a, a) {
    a = 9;
    return arguments[0] === 1 && arguments[1] === undefined;
}
print(duplicate(1, 2));
print(missing(1));

// Strict and non-simple functions retain independent copies.
function strictCopy(a) { "use strict"; arguments[0] = 9; return a; }
function defaultCopy(a = 5) { arguments[0] = 9; return a; }
print(strictCopy(1));
print(defaultCopy(2));

// Deleting a mapped index severs the alias.
function unmap(a) {
    delete arguments[0];
    arguments[0] = 9;
    return a;
}
print(unmap(1));

// The last formal and an overflow argument straddle the stack buffer.
function large(
    a0, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    a30, a31, a32, a33, a34, a35, a36, a37, a38, a39,
    a40, a41, a42, a43, a44, a45, a46, a47, a48, a49,
    a50, a51, a52, a53, a54, a55, a56, a57, a58, a59,
    a60, a61, a62, a63, a64
) {
    arguments[64] = 9;
    return a64 === 9 && arguments[65] === 4;
}
print(large(
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 3, 4
));

// A mapped object without formals still copies the callee and any extra arguments.
function noFormals() {
    return arguments.callee === noFormals && arguments.length === 1 && arguments[0] === 7;
}
print(noFormals(7));

// A rejected deletion keeps the alias. Changing an index to non-writable copies its last cell value.
function descriptors(a) {
    Object.seal(arguments);
    if (delete arguments[0]) return false;
    a = {value: 7};
    Object.defineProperty(arguments, "0", {writable: false});
    a = {value: 9};
    return arguments[0].value === 7 && Object.getOwnPropertyDescriptor(arguments, "0").writable === false;
}
print(descriptors({}));

function frozen(a) {
    a = {value: 7};
    Object.freeze(arguments);
    a = {value: 9};
    return arguments[0].value === 7;
}
print(frozen({}));
