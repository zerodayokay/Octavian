// Why: A settled parent and its callback may move while a job waits.
// What: Check recovery, identity, chaining and self-resolution across GC.
// How: Grow a mixed queue, create more work inside it and collect after
// earlier entries have been retired.
// expect-args: --nursery=8
// expect-exit: 0
// expect-stdout: settled queue ok
function check(ok, label) {
    if (!ok) throw new Error(label);
}
async function exercise() {
    const count = 257;
    let calls = 0;
    const work = [];
    function take(i) {
        return item => {
            check(i === calls++ && item.i === i, "FIFO " + i);
            if (i % 61 === 0) $262.gc();
            if (i % 5 === 0) return {then(resolve) { resolve(item); }};
            if (i % 3 === 0) throw item;
            return item;
        };
    }
    for (let i = 0; i < count; ++i) {
        const value = {i};
        const p = i % 2 ? Promise.reject(value) : Promise.resolve(value);
        const q = p.then(take(i), take(i));
        work.push(q.then(undefined, error => error));
    }
    $262.gc();
    const items = await Promise.all(work);
    check(calls === count, "cardinality");
    for (let i = 0; i < count; ++i) check(items[i].i === i, "result " + i);
    const marker = {};
    check(await Promise.resolve(marker).then() === marker, "identity");
    check(await Promise.reject(marker).then(null, null).catch(e => e) === marker, "thrower");
    const loop = Promise.resolve(0).then(() => loop);
    check(await loop.then(() => false, e => e instanceof TypeError), "self resolution");
    const nested = [];
    const done = Promise.resolve();
    done.then(() => {
        nested.push(1);
        done.then(() => nested.push(3));
        $262.gc();
    });
    done.then(() => nested.push(2));
    await done;
    await done;
    check(nested.join() === "1,2,3", "nested enqueue");
}
exercise().then(() => print("settled queue ok"), e => { print("FAIL", e); throw e; });
