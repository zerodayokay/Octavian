// Why: Middleware often wraps a callable in a transparent Proxy or intercepts apply.
// What: Compare two levels of forwarding with a trap that uses all four arguments.
// How: Alternate both paths, checking argument order, the receiver and final sum.
const count = 120000;
const receiver = {base: 7};
function compute(a, b, c, d) {
    return this.base + a + b * 2 + c * 3 + d * 4;
}
const passthrough = new Proxy(new Proxy(compute, {}), {});
const wrapped = new Proxy(compute, {
    apply(fn, self, args) {
        if (fn !== compute || args.length !== 4) throw new Error("trap");
        return self.base + args[0] + args[1] * 2 + args[2] * 3 + args[3] * 4;
    }
});
function run() {
    let sum = 0;
    for (let i = 0; i < count; ++i) {
        const f = i & 1 ? passthrough : wrapped;
        sum += f.call(receiver, i, 2, 3, 4);
    }
    return sum;
}
const sum = run();
const expected = count * (count - 1) / 2 + count * (receiver.base + 4 + 9 + 16);
if (sum !== expected) throw new Error("proxy forwarding");
print(sum);
