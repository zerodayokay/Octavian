// Why: identity checks on transient keys should not attach storage to all objects visited.
// What: probe a WeakSet and a Map with the same 200,000 retained objects.
// How: insert only the first object, then count the two expected hits.
function visit(entries) {
    const seen = new WeakSet();
    const map = new Map();
    seen.add(entries[0]);
    map.set(entries[0], true);
    let found = 0;
    for (let i = 0; i < entries.length; i++) {
        const key = entries[i];
        if (seen.has(key)) found++;
        if (map.has(key)) found++;
    }
    return found;
}
const data = [];
for (let i = 0; i < 200000; i++) data.push({});
const hits = visit(data);
if (hits !== 2) throw new Error("incorrect hit count");
print(hits, data.length);
