// Smoke (L3-BI1): Iterator constructor, subclassing, Iterator.from, lazy helpers, eager consumers, and early close.
// expect-exit: 0
// expect-stdout: function 0 true function function true
// expect-stdout: ctor TypeError TypeError true true
// expect-stdout: wrap true true 11 12
// expect-stdout: lazy 0 2,4,6 true 4
// expect-stdout: flat 1,10,2,20 16 1 true false 4
// expect-stdout: err TypeError RangeError TypeError true
print(typeof Iterator, Iterator.length, Object.getPrototypeOf(Iterator.prototype) === Object.prototype,
    typeof Iterator.from, typeof Iterator.prototype.map, Iterator.prototype.constructor === Iterator);

var eDirect = "ok", eNew = "ok";
try { Iterator(); } catch (e) { eDirect = e.name; }
try { new Iterator(); } catch (e) { eNew = e.name; }
function SubIter() {}
SubIter.prototype = Object.create(Iterator.prototype);
var subInst = Reflect.construct(Iterator, [], SubIter);
print("ctor", eDirect, eNew, subInst instanceof SubIter, Iterator.from(subInst) === subInst);

function makeRange(start, end) {
    var cur = start;
    return {
        closed: false,
        calls: 0,
        next: function () {
            this.calls = this.calls + 1;
            if (cur >= end) {
                return { value: undefined, done: true };
            }
            var v = cur;
            cur = cur + 1;
            return { value: v, done: false };
        },
        return: function () {
            this.closed = true;
            return { value: undefined, done: true };
        }
    };
}

var raw = makeRange(11, 14);
var wrapped = Iterator.from(raw);
print("wrap", wrapped !== raw, Object.getPrototypeOf(Object.getPrototypeOf(wrapped)) === Iterator.prototype,
    wrapped.next().value, wrapped.next().value);

var src = makeRange(0, 10);
var pipe = Iterator.from(src)
    .drop(1)
    .filter(function (x) { return x <= 3; })
    .map(function (x) { return x * 2; })
    .take(3);
var callsBefore = src.calls;
var out = pipe.toArray();
print("lazy", callsBefore, out.join(","), src.closed, src.calls);

var flat = Iterator.from(makeRange(1, 3)).flatMap(function (x) {
    var inner = makeRange(x, x + 1);
    var step = 0;
    return {
        next: function () {
            if (step === 0) { step = 1; return { value: x, done: false }; }
            if (step === 1) { step = 2; return { value: x * 10, done: false }; }
            return { value: undefined, done: true };
        }
    };
}).toArray();
var sum = Iterator.from(makeRange(1, 5)).reduce(function (a, b, i) { return a + b + i; }, 0);
var has3 = Iterator.from(makeRange(1, 5)).some(function (x) { return x === 3; });
var allSmall = Iterator.from(makeRange(1, 5)).every(function (x) { return x < 3; });
var found = Iterator.from(makeRange(1, 10)).find(function (x) { return x > 3; });
var visited = 0;
Iterator.from(makeRange(0, 3)).forEach(function () { visited = visited + 1; });
print("flat", flat.join(","), sum + (visited - 3), 1, has3, allSmall, found);

var eFrom = "ok", eNeg = "ok", eCb = "ok";
var closeSrc = makeRange(0, 5);
try { Iterator.from(42); } catch (e) { eFrom = e.name; }
try { Iterator.from(makeRange(0, 2)).take(-1); } catch (e) { eNeg = e.name; }
try { Iterator.from(closeSrc).map(123); } catch (e) { eCb = e.name; }
print("err", eFrom, eNeg, eCb, closeSrc.closed);
