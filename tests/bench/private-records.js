// Why: Private accessors and methods share identity across class instances.
// What: Construct records, initialize a private value and consume a private method.
// How: Check the checksum against the sum of the first n positive integers.
class Record {
    #value = 0;
    get #quantity() { return this.#value; }
    set #quantity(n) { this.#value = n; }
    #total() { return this.#quantity + 1; }
    constructor(n) { this.#quantity = n; }
    read() { return this.#total(); }
}
const records = 50000;
let sum = 0;
for (let i = 0; i < records; ++i) sum += new Record(i).read();
if (sum !== records * (records + 1) / 2) throw new Error("wrong total");
print(sum);
