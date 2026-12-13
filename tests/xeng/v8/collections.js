// Why: Identity, insertion order and weak keys need to survive table growth.
// What: Compare a Map with a Set and a WeakMap with a WeakSet at each step.
// How: Print a checksum of lookups and the order of values for each seed.
const keys = [0, -0, NaN, Infinity, -Infinity, undefined, null, true, false, 1n,
    2147483648n, "1", "abc", "", {}, Symbol("x"), Symbol.for("s"), 1e57, 1.25];
for (let i = 0; i < 256; ++i) keys.push(i % 11 === 0 ? {key: i} : i);

function exercise(seed) {
    const map = new Map(), set = new Set();
    const weak = new WeakMap(), weakSet = new WeakSet();
    let x = seed, hash = 0;
    for (let i = 0; i < 2048; ++i) {
        x = (Math.imul(x, 1664525) + 1013904223) | 0;
        const key = keys[(x >>> 9) % keys.length];
        if ((x & 2047) === 0) {
            set.clear();
            map.clear();
        }
        if ((x & 7) < 3) {
            if (set.delete(key) !== map.delete(key)) throw Error("delete");
        } else if ((x & 7) < 6) {
            map.set(key, i);
            set.add(key);
        } else if (map.has(key)) {
            map.set(key, -i);
        }
        if (map.size !== set.size || map.has(key) !== set.has(key)) throw Error("membership");
        if (weak.has(key) !== weakSet.has(key)) throw Error("weak membership");
        // Keep the full key pool live so GC timing cannot affect the answer.
        if (key && (typeof key === "object" || (typeof key === "symbol" && !Symbol.keyFor(key)))) {
            if (x & 1) {
                weak.set(key, i);
                weakSet.add(key);
            } else if (weak.delete(key) !== weakSet.delete(key)) throw Error("weak delete");
        }
        hash = Math.imul(hash ^ map.size ^ (map.get(key) | 0) ^ (weak.get(key) | 0), 109);
        if (i % 223 === 6) {
            const iter = set.values();
            for (const [k, value] of map) {
                const item = iter.next();
                if (item.done || !Object.is(item.value, k)) throw Error("key order");
                hash = Math.imul(hash ^ value, 53);
            }
            if (!iter.next().done) throw Error("extra key");
        }
    }
    print(seed, map.size, hash);
}
for (let seed = 1; seed <= 64; ++seed) exercise(seed);
