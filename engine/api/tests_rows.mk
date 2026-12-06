// Why: realm 1 builtins, lexical TDZ/cell ops, scratch-arena natives, ToPrimitive, and for-in/arguments must work end to end.
// What: tests for closure cells, TDZ ReferenceErrors, builtin Math/String/Error prototypes, key walks, ToPrimitive conversions, and for-in loops.
// How: evaluates JS snippets via Cluster.Enter and compares printed output against expected lines.

ClosureBody(w: mut Inside, p: mut &Probe) {
    // NewCell, StLocalCell and a closure's LdCell/StCell over its captured cell: the counter is shared.
    p.That(Prints(w, "function mk() { var n = 0; return function () { return ++n; }; } var c = mk(); c(); print(c());", "2\n"))
    // A block's `let` read before its declaration: LdHole, then CheckTdz's ReferenceError (a real one).
    p.That(Prints(w, "try { y; let y = 1; } catch (e) { print(e instanceof ReferenceError, e.message); }", "true y is not initialized\n"))
    p.That(Prints(w, "function f() { let a = 1; return () => a + 1; } print(f()());", "2\n"))
    // Top-level let and const (InitGlobalLexical), and an array literal (NewArrayFromRun) with push and length.
    p.That(Prints(w, "let x = 1; const z = 2; print(x + z);", "3\n"))
    p.That(Prints(w, "var a = [1, 2]; a.push(3); print(a.length, a[2]);", "3 3\n"))
}

test "octavian performs the cell, TDZ and array-literal ops the environment owns" (sys: &System) {
    Assert(RunInside(sys, ClosureBody))
}

BuiltinsBody(w: mut Inside, p: mut &Probe) {
    p.That(Prints(w, "print(Math.abs(-3), Math.max(1, 5), String(12), 'Hi'.toUpperCase());", "3 5 12 HI\n"))
    p.That(Prints(w, "print(JSON.stringify({ a: [1, 'x', null], b: true }));", "{\"a\":[1,\"x\",null],\"b\":true}\n"))
    // Function intrinsics have `length` and `name` before their rows; methods are named after their property.
    p.That(Prints(w, "print(Array.name, Array.length, Math.max.name, Math.max.length, typeof Array.isArray);", "Array 1 max 2 function\n"))
    // The error prototypes' `name` and `message` rows, and Error.prototype.toString.
    p.That(Prints(w, "print(String(new TypeError('t')), RangeError.prototype.name, Error.prototype.message === '');", "TypeError: t RangeError true\n"))
    // The comparisons Ray leaves to the environment.
    p.That(Prints(w, "print(1 < 2, 'b' > 'a', 2 <= 1, 'a' >= 'a', 1 == '1', null == undefined, ({}) < 1);", "true true false true true true false\n"))
}

test "octavian installs realm 1 from the builtin table: methods, function names and lengths, error prototypes" (sys: &System) {
    Assert(RunInside(sys, BuiltinsBody))
}

ScratchBody(w: mut Inside, p: mut &Probe) {
    // The natives that take a scratch arena of their own (Env.scratch): key walks, number layouts, full case maps,
    // normalization, and argument lists past the stack buffer.
    p.That(Prints(w, "print(Object.keys({a: 1, b: 2}).length, Object.values({a: 1, b: 2}).join(), JSON.stringify(Object.entries({x: 1})));", "2 1,2 [[\"x\",1]]\n"))
    p.That(Prints(w, "print(Object.assign({}, {p: 1}, {q: 2}).q, Object.create({z: 9}).z, Object.getOwnPropertyNames({m: 1}).length, Object.isFrozen(Object.freeze({})));", "2 9 1 true\n"))
    p.That(Prints(w, "print((1.005).toFixed(2), (255).toString(16), (1.5).toExponential(2), (123.456).toPrecision(4));", "1.00 ff 1.50e+0 123.5\n"))
    p.That(Prints(w, "print('stra\\u00dfe'.toUpperCase(), '\\u00c0'.toLowerCase() === '\\u00e0', 'e\\u0301'.normalize('NFC').length);", "STRASSE true 1\n"))
    // A getter that calls a scratch native while Object.keys's list is live: the inner call frees only its own.
    p.That(Prints(w, "var o = {}; Object.defineProperty(o, 'g', {enumerable: true, get: function () { return Object.keys({u: 1, v: 2}).length; }}); o.h = 3; print(Object.values(o).join());", "2,3\n"))
    p.That(Prints(w, "var a = []; for (var i = 0; i < 100; i++) a.push(i); print(Math.max.apply(null, a), Math.min.call.apply(Math.min, [null].concat(a)));", "99 0\n"))
}

test "octavian's scratch-arena natives: key walks, number layouts, case maps, normalize, long argument lists" (sys: &System) {
    Assert(RunInside(sys, ScratchBody))
}

ConversionBody(w: mut Inside, p: mut &Probe) {
    // The comparisons and conversions the environment performs (13.10, 7.2.14, 7.1.19): an Object's ToPrimitive runs
    // (and its throw propagates) before the comparison, Strings compare by code units, a keyed access converts an
    // Object key through its toString.
    p.That(Prints(w, "try { ({valueOf: function () { throw 7; }}) < 1; } catch (e) { print('threw', e); }", "threw 7\n"))
    p.That(Prints(w, "print(({valueOf: function () { return 3; }}) > 2, '10' < '9', [2] == 2, null >= 0, undefined == 0, NaN <= NaN);", "true true true true false false\n"))
    p.That(Prints(w, "var o = {}; var k = {toString: function () { return 'k'; }}; o[k] = 5; print(o.k, o[k], k in o, +'3', -'2');", "5 5 true 3 -2\n"))
}

test "octavian's comparisons and conversions run an Object's ToPrimitive and convert Object keys" (sys: &System) {
    Assert(RunInside(sys, ConversionBody))
}

ForInBody(w: mut Inside, p: mut &Probe) {
    // for-in (14.7.5.9): own keys first, then the prototype's not shadowed, each once; nothing for null; a key deleted
    // before its visit is skipped; an Array's indexes as Strings. `arguments` (CreateArgs) counts the call's arguments.
    p.That(Prints(w, "var o = {a: 1, b: 2}; var q = Object.create(o); q.c = 3; q.a = 4; var s = ''; for (var k in q) s += k; print(s);", "cab\n"))
    p.That(Prints(w, "for (var j in null) print('no'); var r = {x: 1, y: 2}; for (var k in r) { delete r.y; print(k); }", "x\n"))
    p.That(Prints(w, "var arr = [7, 8]; for (var i in arr) print(i, typeof i);", "0 string\n1 string\n"))
    p.That(Prints(w, "function f() { return arguments.length + arguments[1]; } print(f(1, 2, 3));", "5\n"))
}

test "octavian runs for-in over own and inherited keys, and arguments objects" (sys: &System) {
    Assert(RunInside(sys, ForInBody))
}
