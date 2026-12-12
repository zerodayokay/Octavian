// Why: A drain may resume many unrelated bytecode images at the same PC.
// What: Check the constants and handler paths after eviction and collection.
// How: Generate more functions than fit in the cache, then interleave them.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: await images ok
function make(i) {
    return Function(`return async function(run) {
        const initial = await run;
        try {
            await 0;
            if (initial === 1) throw ${i};
            return initial + ${i};
        } catch (error) {
            return (await error) - 1;
        } finally {
            await 0;
        }
    }`)();
}
async function exercise() {
    const functions = [];
    for (let i = 0; i < 9; ++i) functions.push(make(i));
    for (let run = 0; run < 3; ++run) {
        const jobs = functions.map(f => f(run));
        Promise.resolve().then(() => $262.gc());
        for (let i = 0; i < jobs.length; ++i) {
            if (await jobs[i] !== (run === 1 ? i - 1 : i + run)) {
                throw new Error("wrong continuation");
            }
        }
    }
}
exercise().then(() => print("await images ok"), e => { throw e; });
