// Keep the amount of work fixed as the number of pending reads changes.
// The runner sets windowSize. Each execution asks for 30,000 records and
// makes one final next() call to check completion.
const windowSize = 8;
const count = 30000;

async function* source() {
    for (let i = 0; i < count; ++i) yield {index: i};
}

async function drain() {
    const stream = source();
    const pending = [];
    for (let i = 0; i < windowSize; ++i) pending.push(stream.next());
    let sum = 0;
    for (let i = 0; i < count; ++i) {
        const slot = i % windowSize;
        const result = await pending[slot];
        if (result.done || result.value.index !== i) throw new Error("order");
        sum += result.value.index;
        pending[slot] = i + windowSize < count ? stream.next() : null;
    }
    if (!(await stream.next()).done || sum !== count * (count - 1) / 2) {
        throw new Error("incomplete stream");
    }
    print(sum);
}
drain();
