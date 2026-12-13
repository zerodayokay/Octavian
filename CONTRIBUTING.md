# Contributing to Octavian

Start with [Build and test](https://zerodayokay.github.io/Octavian/building) and the [Mk code style guide](https://zerodayokay.github.io/Octavian/style). For the instructions at this exact commit, read the [manual in this checkout](doc/README.md).

## Send a change

1. Keep a short example of the problem. Record the exact command, the unexpected output and the version that produced it. Report security issues [privately](SECURITY.md).
2. Add a regression test in the affected package. For a shell bug, include a [smoke case](tests/smoke/manifest.txt). Run the relevant interpreter and compiler configurations.
3. Fix the smallest layer that owns the behavior. Keep the engine, shell and runtime tools in Mk. The C files in the test harnesses and protocol models stay outside the engine.
4. Update the corresponding page under [doc/](doc/README.md). Put user-visible changes in the [changelog](CHANGELOG.md). Register runnable guide examples in [the documentation test](tests/docs/run.py).
5. Run the [pre-merge checks](doc/building.md#before-merging). Include the commands and results in your pull request. For performance claims include raw samples and follow the [measurement guide](doc/measurement-guide.md).

The [website](doc/building.md#edit-the-manual) publishes the same Markdown. Keep the project README short enough for someone to find a download and run a program.

By contributing, you agree to license your changes under the [Apache License 2.0](LICENSE).
