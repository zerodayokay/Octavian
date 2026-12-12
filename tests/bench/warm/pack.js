// Write a changing array into an existing view with a non-zero offset.
const readings = [];
for (let i = 0; i < 4096; ++i) readings.push(((19 * i) & 65535) - 32768 + 0.25);
const view = new Int16Array(readings.length + 2);

function warmKernel(iteration) {
    const index = iteration & 4095;
    readings[index] = (iteration & 16383) + 0.5;
    view.set(readings, 1);
    if (view[index + 1] !== (iteration & 16383) || view[0] || view[4097])
        throw new Error("view");
    let check = 0;
    for (let j = 1; j <= 4096; j += 31) check = (check * 33 ^ view[j]) | 0;
    return check;
}
