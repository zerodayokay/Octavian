# Cut a release

A tag selects the exact source, version and release notes. A tagged build creates a draft with five files. Publishing the draft is a separate step.

## Prepare the commit

1. Set `Version` in [engine/api/version.mk](../engine/api/version.mk) to the new version without the leading `v`. For a pre-alpha use a string such as `0.5.1-prealpha.4`.
2. Check [MK_VERSION](../MK_VERSION) against both compiler bundles. When changing that pin, regenerate the shell stamp with `oct_ci stamp`. Check `octavian --version` on both platforms.
3. Write a `## <version>` section at the top of [CHANGELOG.md](../CHANGELOG.md). The workflow copies its body into the release. Call out changes to the C ABI, Mk API, snapshots, cached code and shell behavior.
4. Update the [installation instructions](./install.md), README links, [language results](./conformance.md) and [measurements](./changes.md) using the same source. Keep the raw samples, compiler flags and peer versions.
5. Run the [build and test checks](./building.md#before-merging) and `npm run check` in `website/`. Merge into `main` and wait for CI and the manual deployment to pass on that commit.

## Tag the tested commit

Use a clean checkout. Check that `HEAD` is the commit whose checks passed. Confirm that the tag is unused.

```sh
version=$(sed -n 's/^export const Version: str = "\(.*\)"$/\1/p' engine/api/version.mk)
git tag -a "v$version" -m "Octavian $version" HEAD
git push origin "v$version"
```

The [release workflow](../.github/workflows/release.yml) checks that the tag belongs to `main`, matches the source version and has release notes. A manual workflow run can exercise the build and checksum jobs without publishing a draft.

Both builders compile the shell and C library in release mode. They check the shell version, run smoke programs under the default and Ray policies and compile the manual's C host. The Linux build also checks the shared library's SONAME. The checksum job compares the archives with digests returned by the builders. The final job repeats that verification before creating the draft.

## Verify the draft

Download the draft assets into an empty directory using an account with repository access.

```sh
gh release download "v$version" --repo zerodayokay/Octavian --dir release-check
cd release-check
sha256sum -c SHA256SUMS.txt
```

Expect a Windows ZIP, a Linux tarball, `SHA256SUMS.txt`, `install.ps1` and `install.sh`. The checksum file covers the two archives. Compare the two installers directly with the tagged files under `tools/install/`.

On each platform, unpack the archive, check `--version` and run the [shell and host examples](./building.md#edit-the-manual). Pass `--lib` to point the runner at the extracted library and header. For Linux check that `liboctavianjs.so` links to the versioned library. For Windows check that the import library resolves the packaged DLL.

## Publish

Read the notes and open the links from the draft. Mark a pre-alpha as a **prerelease** and leave the stable release selected as latest. Once the assets are public, exercise both [installers](./install.md) in fresh directories with the exact version. Check the release URL and the [manual](https://zerodayokay.github.io/Octavian/) without an authenticated session.

If a published artifact needs a correction, issue a new version so existing downloads keep their checksum and source reference.
