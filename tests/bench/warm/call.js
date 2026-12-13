var inputs = [];
for (var j = 0; j < 256; j++) inputs.push(j);

function add(a, b) { return a + b; }

function warmKernel(iteration) {
    var change = (iteration * 17) & 255;
    inputs[0] = change;
    var sum = 0;
    for (var i = 0; i < 262144; i++) sum = add(sum, inputs[i & 255]) | 0;
    if (sum !== (32640 + change) * 1024) throw new Error("call checksum");
    return sum;
}
