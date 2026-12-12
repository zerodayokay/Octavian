# Reporting a security issue

[Open a private report](https://github.com/zerodayokay/Octavian/security/advisories/new) while signed in to GitHub. Please keep the details out of public issues and pull requests. Use the private thread to share a reproducer and test a fix.

Include the following if you can.

- The complete output of `octavian --version`, or a source commit
- The operating system, CPU architecture and command-line flags
- The smallest input or host program that shows the problem
- What happened, what you expected and what it would let another party do

Remove credentials, personal data and private source code before sending a report. There is no bug bounty.

## What to report here

Report a crash, memory safety problem, violation of an engine limit, incorrect JIT behavior with security impact, or an isolation failure in the engine, shipping shell, C interface or debugger. This includes failures while reading source, binary data or a stored image.

The [security guide](https://zerodayokay.github.io/Octavian/security) explains what the engine checks and which limits a host must supply. A debugger client can evaluate code by design. A host must keep native memory valid and set limits for workloads it doesn't trust.

For defects in a compiler, operating system or third-party tool, contact the corresponding maintainers. For ordinary bugs in examples, tests and benchmark scripts, use the [issue tracker](https://github.com/zerodayokay/Octavian/issues). When in doubt about the impact, start with a private report.
