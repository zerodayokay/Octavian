// Why: A suspension may have fewer or more live values than Ray can cache.
// What: Repeated and interleaved awaits restore every local after collection.
// How: Generate different frame sizes, retaining object references and overflow args.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: resume registers ok
function make(size) {
    const lines = [], tests = [];
    for (let i = 0; i < size; ++i) {
        lines.push("const x" + i + " = { n: seed + " + i + " };");
        tests.push("if (x" + i + ".n !== seed + " + i + ") throw new Error('slot " + i + "');");
    }
    return Function(`return async function (seed) {
        ${lines.join("\n")}
        const tail = arguments[2];
        for (let i = 0; i < 5; ++i) {
            const value = await {seed, i};
            if (value.i !== i || value.seed !== seed || arguments[2] !== tail)
                throw new Error('resume value');
            ${tests.join("\n")}
            if (i === 2) $262.gc();
        }
        return tail;
    }`)();
}
async function check() {
    const jobs = [], values = [];
    for (const size of [2, 24, 80, 280]) {
        const fn = make(size);
        const value = {};
        jobs.push(fn(size, null, value));
        values.push(value);
    }
    for (let i = 0; i < jobs.length; ++i) {
        if (await jobs[i] !== values[i]) throw new Error("identity");
    }
    print("resume registers ok");
}
check();
