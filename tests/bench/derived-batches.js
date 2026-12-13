// Why: Inheritance is a common way to extend domain records.
// What: Construct derived records with a base argument list and a field initializer.
// How: Check the inherited data and the per-instance field after each construction.
class Row {
    constructor(id, text, next, flag, value, owner) {
        this.id = id;
        this.text = text;
        this.next = next;
        this.flag = flag;
        this.value = value;
        this.owner = owner;
    }
}
class Scored extends Row {
    score = this.value + this.id;
    constructor(id, owner) {
        super(id, "ready", id + 1, true, 35, owner);
    }
}
const owner = {name: "queue"};
const count = 60000;
let sum = 0;
for (let i = 0; i < count; ++i) {
    const result = new Scored(i, owner);
    if (result.next !== i + 1 || result.owner !== owner) throw new Error("corrupt");
    sum += result.score;
}
if (sum !== count * (count - 1) / 2 + count * 35) throw new Error("score");
print(sum);
