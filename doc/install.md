# Install Octavian

Pre-alpha 7 ships for **x86-64 Windows, x86-64 Linux, and Apple Silicon (aarch64) macOS**. Windows and Linux archives include the shell, C header and libraries; the macOS archive ships the standalone `octavian` shell. Mk is only needed to build Octavian or write a native Mk host.

Use [the versioned release](https://github.com/zerodayokay/Octavian/releases/tag/v0.5.1-prealpha.7) for this manual. GitHub's “latest” link can point to a different, stable release.

## Windows

In PowerShell, download the installer into a working directory. The version argument selects the archive as well as the script.

```powershell
$version = '0.5.1-prealpha.7'
$base = "https://github.com/zerodayokay/Octavian/releases/download/v$version"
Invoke-WebRequest "$base/install.ps1" -OutFile .\install.ps1
.\install.ps1 -Version $version -NoModifyPath
$env:Path = "$env:LOCALAPPDATA\octavian\current;$env:Path"
octavian --version
```

This changes the path for this terminal only. Omit `-NoModifyPath` if you want the installer to add the directory to your user path. Open a new terminal to pick up that change.

If your environment restricts PowerShell scripts, download `octavian-0.5.1-prealpha.7-x86_64-windows.zip` and `SHA256SUMS.txt` from the same release. Compare the output of `Get-FileHash -Algorithm SHA256` with the matching entry, extract the archive and run `.\octavian.exe` from the extracted directory.

## Linux and macOS (Apple Silicon)

The installer uses a POSIX shell, a downloader (`curl` or `wget`), a SHA-256 utility, `gzip` and `tar`. The commands below use `curl`.

```sh
version=0.5.1-prealpha.7
base="https://github.com/zerodayokay/Octavian/releases/download/v$version"
curl -fL "$base/install.sh" -o install.sh
sh install.sh --version "$version" --no-modify-path
export PATH="$HOME/.local/share/octavian/current:$PATH"
octavian --version
```

For a persistent path entry, omit `--no-modify-path`. To install by hand on Linux (or substitute `aarch64-macos` and `shasum -a 256 -c -` on Apple Silicon macOS), keep the archive and `SHA256SUMS.txt` in one directory and run the following.

```sh
name=octavian-0.5.1-prealpha.7-x86_64-linux
grep -F "  $name.tar.gz" SHA256SUMS.txt | sha256sum -c -
tar -xzf "$name.tar.gz"
"./$name/octavian" --version
```

## Verify the installation

The first two fields of `octavian --version` should read `octavian 0.5.1-prealpha.7`. The remainder identifies the Mk commit and the platform-specific compiler build. Include that entire line when reporting a bug.

```sh
octavian -e 'print(6 * 7)'
```

You should see `42`. Continue with [your first program](./start.md).

## Keep versions separate

Both installers verify the archive against the release checksums. They unpack it under `versions/<version>` and update `current`. Choose another installation root with `-Root` on Windows or `--root` on Linux. Point `PATH` at that root's `current` directory.

An application that links the C library should take its header and library from the same archive. Rebuild bytecode caches and snapshots when changing versions. See [caches and snapshots](./snapshots.md) for the checks the engine performs.
