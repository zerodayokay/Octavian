// Date.now is available in both shells. Time whole batches and print results
// only after the last one. The harness compares checksums for every batch.
(function () {
    const timings = [];
    const checks = [];
    let iteration = 0;
    for (let batch = 0; batch < batchCount; ++batch) {
        let sum = 0;
        const begin = Date.now();
        for (let i = 0; i < batchSize; ++i) {
            const result = warmKernel(iteration++);
            sum = (Math.imul(sum, 31) + result) | 0;
        }
        timings.push(Date.now() - begin);
        checks.push(sum);
    }
    print(JSON.stringify({timings, checks}));
})();
