// Why: A receiver size estimate must never change which stores take effect.
// What: Exercise a wide, conditional initializer and a different new.target.
// How: Warm the ordinary constructor, then intercept a field and collect.
// expect-exit: 0
// expect-stdout: ordinary constructors ok
function verify(ok) { if (!ok) throw Error("constructor capacity"); }
function Row(n, value) {
    this.head = n;
    if (n < 0) return;
    this.a = 1; this.b = 2; this.c = 3; this.d = 4; this.e = 5; this.f = 6;
    this.mid = value;
    this.g = 7; this.h = 8; this.i = 9; this.j = 10; this.k = 11; this.l = 12;
    this.tail = new.target;
    this.head = n + 1;
}
const item = {};
for (let n = 0; n < 3200; n++) {
    const row = new Row(n, item);
    verify(row.head === n + 1 && row.mid === item && row.tail === Row);
}
verify(Object.keys(new Row(-1, item)).join() === "head");
function Alternate() {}
Object.defineProperty(Alternate.prototype, "mid", {set(x) {
    verify(this.f === 6 && !("g" in this));
    $262.gc();
    this.intercepted = x;
}});
const other = Reflect.construct(Row, [7, item], Alternate);
verify(other instanceof Alternate && other.tail === Alternate);
verify(!Object.hasOwn(other, "mid") && other.intercepted === item);
verify(other.head === 8 && other.l === 12);
const names = Array.from({length: 70}, (_, i) => "field" + i);
const Wide = Function("v", names.map(name => "this." + name + "=v").join(";"));
const wide = new Wide(item);
$262.gc();
verify(Object.keys(wide).join() === names.join() && wide.field69 === item);
print("ordinary constructors ok");
