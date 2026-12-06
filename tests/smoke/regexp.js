// Smoke (L3-BI4): RegExp constructor, accessors, exec, test, toString, compile, named groups, and indices.
// expect-exit: 0
// expect-stdout: function 2 true true
// expect-stdout: 1 1 0 2 function get source undefined false true
// expect-stdout: (?:) true undefined
// expect-stdout: (\w+)-(\d+) dgimsuy true true true true true true true false
// expect-stdout: /(\w+)-(\d+)/dgimsuy
// expect-stdout: exec foo-12 foo 12 6 true 13
// expect-stdout: groups bar 99 0 3 4 6
// expect-stdout: compiled true 123
// expect-stdout: badflag SyntaxError
print(typeof RegExp, RegExp.length, RegExp.prototype.constructor === RegExp,
    Object.getPrototypeOf(RegExp.prototype) === Object.prototype);
var srcDesc = Object.getOwnPropertyDescriptor(RegExp.prototype, "source");
print(RegExp.prototype.exec.length, RegExp.prototype.test.length, RegExp.prototype.toString.length,
    RegExp.prototype.compile.length, typeof srcDesc.get, srcDesc.get.name, srcDesc.set,
    srcDesc.enumerable, srcDesc.configurable);
print(RegExp.prototype.source, RegExp.prototype.flags === "", RegExp.prototype.global);

var re = new RegExp("(\\w+)-(\\d+)", "dgimsuy");
print(re.source, re.flags, re.hasIndices, re.global, re.ignoreCase, re.multiline,
    re.dotAll, re.unicode, re.sticky, re.unicodeSets);
print(re.toString());

var re2 = new RegExp("(\\w+)-(\\d+)", "g");
var m = re2.exec("foo-12 bar-34");
print("exec", m[0], m[1], m[2], re2.lastIndex, re2.test("foo-12 bar-34"), re2.lastIndex);

var named = new RegExp("(?<word>[a-z]+)-(?<num>\\d+)", "d");
var nm = named.exec("bar-99");
print("groups", nm.groups.word, nm.groups.num, nm.indices[1][0], nm.indices[1][1],
    nm.indices.groups.num[0], nm.indices.groups.num[1]);

re2.compile("\\d+", "");
print("compiled", re2.test("abc123"), re2.exec("abc123")[0]);

try {
    new RegExp("a", "gg");
    print("badflag", "no throw");
} catch (e) {
    print("badflag", e.name);
}
