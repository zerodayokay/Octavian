// Why: A base constructor may store more properties than a small receiver holds.
// What: Exercise inherited setters, duplicate names, missing arguments and new.target.
// How: Warm the receiver, then change its prototype and intercept a middle store.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: record constructors ok
function check(test) { if (!test) throw new Error("bad receiver"); }
class Entry {
    constructor(a,b,c,d,e,f) {
        this.a = a; this.b = b; this.c = c; this.d = d; this.e = e; this.f = f;
    }
}
class Child extends Entry {
    extra = this.f?.id;
    constructor(n, owner) { super(n, n+1, true, "ok", -0, owner); }
}
const owner = { id: 4 };
for (let i = 0; i < 18000; ++i) {
    const o = new Child(i, owner);
    check(o.a === i && o.b === i+1 && o.c && o.d === "ok" && Object.is(o.e,-0));
    check(o.f === owner && o.extra === 4);
}
let called = 0;
Object.defineProperty(Entry.prototype,"c",{
    set(value) {
        check(value === true && this.b === this.a+1);
        check(Object.keys(this).join(",") === "a,b");
        ++called;
        $262.gc();
        this.mark = 12;
    },
    configurable:true
});
const intercepted = new Child(2, owner);
check(called === 1 && intercepted.mark === 12 && !Object.hasOwn(intercepted,"c"));
check(intercepted.f === owner && intercepted.extra === 4);
delete Entry.prototype.c;
check(new Child(4, owner).c === true);
Object.defineProperty(Child.prototype,"f",{value: 0, configurable:true});
let threw = false;
try { new Child(2,owner); } catch (e) { threw = e instanceof TypeError; }
check(threw);
delete Child.prototype.f;
const alt = Reflect.construct(Entry, [1], function Alt(){});
check(alt.a === 1 && alt.f === undefined && Object.keys(alt).join(",") === "a,b,c,d,e,f");
const Bound = Entry.bind(null,4,5).bind(null,6);
const b = new Bound(7,8,owner);
check(b.a === 4 && b.c === 6 && b.f === owner && b instanceof Entry);
class Duplicate { constructor(a,b,c,d,e) { this.a=a;this.b=b;this.c=c;this.d=d;this.a=e; } }
const d = new Duplicate(1,2,3,4,5); check(d.a === 5 && Object.keys(d).length === 4);
class Fields {
    #token = owner;
    constructor(a,b,c,d,e) { this.a=a;this.b=b;this.c=c;this.d=d;this.e=e; }
    token() {return this.#token;}
}
const v = new Fields(1,2,3,4,owner); $262.gc();
check(v.token() === owner && v.e === owner);
function Sink() {}
let initialized = 0;
class Target {
    tag = ++initialized;
    constructor(x) {
        this.value = x;
        this.who = new.target;
    }
}
for (let i=0; i<12000; ++i) check(new Target(i).who === Target);
const before = initialized;
Object.defineProperty(Target.prototype,"value",{
    set(v) { this.written = v; }, configurable:true
});
const late = new Target(19);
check(late.written === 19 && late.who === Target && late.tag === before + 1);
check(initialized === before + 1);
const custom = Reflect.construct(Target, [10], Sink);
check(custom.who === Sink && custom.value === 10 && initialized === before + 2);
print("record constructors ok");
