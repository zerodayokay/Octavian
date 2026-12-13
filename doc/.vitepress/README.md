# Octavian manual

Edit the Markdown in [doc/](../README.md). VitePress builds those files in place. The navigation lives in [chapters.ts](chapters.ts) and the version comes from [version.mk](../../engine/api/version.mk).

Run these commands from `doc/` with Node.js 22.12 or later in the 22.x series.

```sh
npm ci --ignore-scripts
npm run dev
npm run check
npm run preview
```

Open the address printed by the server, including `/Octavian/`. Use `OCTAVIAN_BASE=/` for a root deployment. The check builds the site and verifies links, section anchors, image assets and the release links in the project README. Run `python3 -I -X utf8 ../tests/bench/verify.py` from `doc/` to check the published raw results. The [manual workflow](../../.github/workflows/docs.yml) publishes the checked output from `main`.

The [example runner](../../tests/docs/run.py) reads the fenced source immediately after each `<!-- example: filename -->` marker. Register the expected output there. The regular engine CI job runs these programs on Windows and Linux.

The Mk syntax grammar in [languages/mk/](languages/mk/) comes from the [Mk editor extension](https://github.com/zerodayokay/Mk-Lang/blob/fc139dede466529e56e885d3c5eee6da1bd83dea/editors/vscode/syntaxes/mk.tmLanguage.json). Its license is included alongside the grammar.
