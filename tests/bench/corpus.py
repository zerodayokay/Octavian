"""Fetch only the verified JavaScript files needed for the shell comparison."""
import argparse
import hashlib
import io
from pathlib import Path
import tarfile
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
SUITES = HERE.parents[1] / "tools/bench/suites.txt"
PACKAGES = {
    "acorn": "acorn",
    "esprima": "esprima",
    "babel": "@babel/standalone",
    "typescript": "typescript",
    "prettier": "prettier",
}
PROGRAMS = {"library-" + name: [name] for name in PACKAGES}
PROGRAMS["library-prettier"] += ["prettier-babel", "prettier-estree"]
ARCHIVE_LIMIT = 64 * 1024 * 1024


def pins():
    result = {}
    for line in SUITES.read_text(encoding="utf-8").splitlines():
        if not line.startswith("parse | "):
            continue
        _, name, version, _, path, size, digest = line.split(" | ")
        package = PACKAGES.get(name.split("-")[0])
        if not package:
            continue
        # Octavian's native parser also uses this pin file. Only the part
        # inside the package is relevant to a portable corpus checkout.
        entry = "package/" + path.split("/package/")[1]
        directory = package.replace("@", "").replace("/", "-") + "-" + version
        file = package.split("/")[-1] + "-" + version + ".tgz"
        url = f"https://registry.npmjs.org/{package}/-/{file}"
        result[name] = (url, directory, entry, int(size), digest)
    return result


PINS = pins()


def verify(name, data):
    _, _, _, size, digest = PINS[name]
    if len(data) != size or hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"unexpected contents for {name}, see tools/bench/suites.txt")


def source(root, name):
    _, directory, entry, _, _ = PINS[name]
    data = (root / directory / entry).read_bytes()
    verify(name, data)
    return data.decode("utf-8")


def program(root, folder, name):
    libraries = [source(root, x) for x in PROGRAMS[name]]
    probe = (HERE / "programs" / (name + ".js")).read_text(encoding="utf-8")
    path = folder / (name + ".js")
    path.write_bytes("\n;\n".join(libraries + [probe]).encode())
    return path


def fetch(root):
    archives = {}
    for name, (url, directory, entry, size, _) in PINS.items():
        dest = root / directory / entry
        if dest.exists():
            verify(name, dest.read_bytes())
            print("verified", dest)
            continue
        if url not in archives:
            with urlopen(url, timeout=90) as response:
                data = response.read(ARCHIVE_LIMIT + 1)
            if len(data) > ARCHIVE_LIMIT:
                raise ValueError(f"oversized archive for {name}")
            archives[url] = data
        # Never unpack arbitrary paths or run package installation scripts.
        with tarfile.open(fileobj=io.BytesIO(archives[url]), mode="r:gz") as archive:
            member = archive.getmember(entry)
            if not member.isfile() or member.size != size:
                raise ValueError(f"unexpected archive entry for {name}")
            with archive.extractfile(member) as f:
                data = f.read(size)
        verify(name, data)
        dest.parent.mkdir(exist_ok=True, parents=True)
        with dest.open("xb") as f:
            f.write(data)
        print("verified", dest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--emit", type=Path, help="also write the five runnable library programs here")
    args = parser.parse_args()
    fetch(args.root)
    if args.emit is not None:
        args.emit.mkdir(parents=True, exist_ok=True)
        for name in PROGRAMS:
            print("wrote", program(args.root, args.emit, name))
