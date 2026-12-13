// Why: A scheduler can feed more work into a queue while draining it.
// What: Process records in short promise turns with one pending successor.
// How: Keep the parent settled, schedule the next chunk, and check the final checksum.
const ready = Promise.resolve(0);
const total = 250000;
let done = 0, checksum = 0;
function consume() {
    const record = {id: done++, weight: 7};
    checksum = (checksum + record.weight * record.id) | 0;
    if (done < total) ready.then(consume);
    else print(done, checksum);
}
ready.then(consume);
