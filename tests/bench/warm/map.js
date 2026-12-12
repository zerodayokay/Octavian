// Insert 256 records with repeated ids. Keep the last price for each key.
const prices = new Map();

function warmKernel(iteration) {
    for (let i = 0; i < 256; ++i) prices.set((iteration + i) & 127, i + iteration);
    if (prices.size !== 128 || prices.get(iteration & 127) !== iteration + 128)
        throw new Error("key");
    let sum = 0;
    for (const value of prices.values()) sum += value;
    prices.clear();
    if (sum !== 24512 + iteration * 128) throw new Error("sum");
    return sum;
}
