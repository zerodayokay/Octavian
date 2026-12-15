#!/bin/sh
# Why: A Linux user needs one command that installs a released Octavian binary
# and C11 SDK without root, Mk, Go, or LLVM.
#
# What: Installs Octavian on x86_64 Linux using POSIX sh with curl or wget,
# sha256sum or shasum, gzip, and tar.
#   curl -fsSL https://github.com/zerodayokay/Octavian/releases/latest/download/install.sh | sh
#   sh install.sh [--version 0.1.0] [--root <dir>] [--releases <url>] [--no-modify-path]
#
# How: Downloads SHA256SUMS.txt over HTTPS from the newest release (or
# --version), selects the x86_64-linux archive, verifies its SHA-256 before
# unpacking into <root>/versions/<version>, atomically points <root>/current
# at it, and adds `export PATH="<root>/current:$PATH"` to ~/.profile (and
# ~/.bashrc / ~/.zshrc when present) unless --no-modify-path is given.
# Root defaults to ~/.local/share/octavian. Options may also come from
# OCTAVIAN_VERSION, OCTAVIAN_HOME, OCTAVIAN_RELEASES, and
# OCTAVIAN_NO_MODIFY_PATH=1.

set -eu

main() {

version="${OCTAVIAN_VERSION:-}"
root="${OCTAVIAN_HOME:-}"
releases="${OCTAVIAN_RELEASES:-https://github.com/zerodayokay/Octavian/releases}"
modify_path=1
[ "${OCTAVIAN_NO_MODIFY_PATH:-}" = 1 ] && modify_path=0

die() {
	echo "install.sh: $*" >&2
	exit 1
}

usage() {
	echo "usage: install.sh [--version <v>] [--root <dir>] [--releases <url>] [--no-modify-path]"
}

while [ $# -gt 0 ]; do
	case "$1" in
	--version) [ $# -ge 2 ] || die "--version needs a value"; version=$2; shift 2 ;;
	--version=*) version=${1#*=}; shift ;;
	--root) [ $# -ge 2 ] || die "--root needs a value"; root=$2; shift 2 ;;
	--root=*) root=${1#*=}; shift ;;
	--releases) [ $# -ge 2 ] || die "--releases needs a value"; releases=$2; shift 2 ;;
	--releases=*) releases=${1#*=}; shift ;;
	--no-modify-path) modify_path=0; shift ;;
	-h | --help) usage; exit 0 ;;
	*) usage >&2; die "unknown option $1" ;;
	esac
done

[ -n "$root" ] || root="$HOME/.local/share/octavian"
case "$root" in
/* | [A-Za-z]:[\\/]*) ;;
*) root="$(pwd)/$root" ;;
esac
version=${version#v}
if [ -n "$version" ] && ! printf '%s\n' "$version" | grep -Eqx '[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.]+)?'; then
	die "--version $version is not a version (major.minor.patch[-pre])"
fi
if [ "$modify_path" = 1 ]; then
	case "$root" in
	*'"'* | *'$'* | *'`'*) die "the root $root holds a quote, $ or a backquote, which a profile line cannot hold; pass --no-modify-path and set PATH by hand" ;;
	esac
fi

loopback() {
	case "$1" in
	http://*) ;;
	*) return 1 ;;
	esac
	a=${1#http://}
	a=${a%%/*}
	a=${a%%\?*}
	a=${a%%#*}
	case "$a" in
	*@*) return 1 ;;
	esac
	case "$a" in
	127.0.0.1 | localhost | \[::1\]) return 0 ;;
	127.0.0.1:* | localhost:* | \[::1\]:*) ;;
	*) return 1 ;;
	esac
	port=${a##*:}
	case "$port" in
	'' | *[!0-9]*) return 1 ;;
	esac
	return 0
}

case "$releases" in
https://*) ;;
*) loopback "$releases" || die "the release address $releases is not https" ;;
esac

os=$(uname -s)
arch=$(uname -m)
host=
case "$os" in
Linux)
	case "$arch" in
	x86_64 | amd64) host=x86_64-linux ;;
	esac
	;;
Darwin)
	case "$arch" in
	arm64 | aarch64) host=aarch64-macos ;;
	esac
	;;
esac
if [ -z "$host" ]; then
	case "$os" in
	MINGW* | MSYS* | CYGWIN*) die "on Windows, install with PowerShell: irm https://github.com/zerodayokay/Octavian/releases/latest/download/install.ps1 | iex" ;;
	esac
	die "releases carry no pre-built binary for $os $arch yet (currently x86_64 Linux, aarch64 macOS, and x86_64 Windows); build from source with the Mk release pinned in MK_VERSION"
fi

file_url() {
	if [ -n "$1" ]; then
		echo "${releases%/}/download/v$1/$2"
	else
		echo "${releases%/}/latest/download/$2"
	fi
}

fetch() {
	url=$1
	n=0
	while :; do
		case "$url" in
		https://*) ;;
		*) loopback "$url" || die "redirected to $url, which is not https; nothing was installed" ;;
		esac
		if command -v curl >/dev/null 2>&1; then
			loc=$(curl -fsS --proto '=https,http' -o "$2" -w '%{redirect_url}' "$url") || die "downloading $url failed"
		elif command -v wget >/dev/null 2>&1; then
			if hdr=$(wget -q -S --max-redirect=0 -O "$2" "$url" 2>&1); then
				loc=
			else
				loc=$(printf '%s\n' "$hdr" | sed -n 's/^ *[Ll]ocation: *//p' | tail -n 1 | tr -d '\r')
				[ -n "$loc" ] || die "downloading $url failed"
			fi
		else
			die "neither curl nor wget is installed"
		fi
		[ -n "$loc" ] || return 0
		case "$loc" in
		*://*) url=$loc ;;
		/*) url="$(printf '%s' "$url" | sed -E 's#^([A-Za-z]+://[^/]+).*#\1#')$loc" ;;
		*) die "downloading $url: a relative redirect to $loc" ;;
		esac
		n=$((n + 1))
		[ "$n" -le 10 ] || die "more than 10 redirects"
	done
}

sha256() {
	if command -v sha256sum >/dev/null 2>&1; then
		sha256sum <"$1" | cut -d" " -f1
	elif command -v shasum >/dev/null 2>&1; then
		shasum -a 256 <"$1" | cut -d" " -f1
	else
		die "neither sha256sum nor shasum is installed"
	fi
}

versions="$root/versions"
mkdir -p "$versions"
work=$(mktemp -d "$versions/.install-XXXXXX")
trap 'rm -rf "$work"' EXIT INT TERM

fetch "$(file_url "$version" SHA256SUMS.txt)" "$work/SHA256SUMS.txt"

tok='[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.]+)?'
grep -E "^[0-9a-f]{64}  octavian-$tok-$host\.tar\.gz\$" "$work/SHA256SUMS.txt" |
	sed -E "s/^([0-9a-f]{64})  (octavian-($tok)-$host\.tar\.gz)\$/\1 \2 \3/" >"$work/list" || true
if [ -n "$version" ]; then
	line=$(awk -v v="$version" '$3 == v { print; exit }' "$work/list")
	[ -n "$line" ] || die "octavian $version has no $host archive in its SHA256SUMS.txt"
else
	line=$(awk '{ split($3, a, "-"); split(a[1], n, "."); pre = (a[2] == "") ? 1 : 0;
		printf "%d %d %d %d %s %s\n", n[1], n[2], n[3], pre, (a[2] == "") ? "~" : a[2], $0 }' "$work/list" |
		sort -k1,1n -k2,2n -k3,3n -k4,4n -k5,5 | tail -n 1 | cut -d' ' -f6-)
	[ -n "$line" ] || die "the release has no $host archive in its SHA256SUMS.txt"
fi
want=$(echo "$line" | cut -d' ' -f1)
name=$(echo "$line" | cut -d' ' -f2)
ver=$(echo "$line" | cut -d' ' -f3)
dest="$versions/$ver"

if [ -e "$dest" ]; then
	echo "octavian $ver is already in $dest"
else
	fetch "$(file_url "$ver" "$name")" "$work/$name"
	got=$(sha256 "$work/$name")
	[ "$got" = "$want" ] || die "$name: SHA-256 $got, but SHA256SUMS.txt says $want; nothing was installed"
	mkdir "$work/tree"
	(cd "$work/tree" && gzip -dc | tar -xf -) <"$work/$name"
	top="$work/tree/octavian-$ver-$host"
	[ -f "$top/octavian" ] || die "$name holds no octavian binary; nothing was installed"
	mv "$top" "$dest"
	echo "unpacked octavian $ver to $dest"
fi

if mv --help 2>/dev/null | grep -q -- '-T'; then
	ln -s "$dest" "$root/.current-new.$$"
	mv -T "$root/.current-new.$$" "$root/current"
else
	ln -sfn "$dest" "$root/current"
fi
echo "current is octavian $ver"

rootq=$(printf '%s\n' "$root" | sed 's/\\/\\\\/g')
line="export PATH=\"$rootq/current:\$PATH\""
add_line() {
	if [ -f "$1" ] && grep -qxF "$line" "$1"; then
		echo "$1 already has: $line"
	else
		printf '\n# Octavian (install.sh)\n%s\n' "$line" >>"$1"
		echo "added to $1: $line"
	fi
}
if [ "$modify_path" = 1 ]; then
	add_line "$HOME/.profile"
	if [ -f "$HOME/.bashrc" ]; then
		add_line "$HOME/.bashrc"
	fi
	if [ -f "$HOME/.zshrc" ]; then
		add_line "$HOME/.zshrc"
	fi
	echo "open a new terminal (or run: $line) and try: octavian --version"
else
	echo "no shell profile was changed; add this line to your shell profile: $line"
fi

}

main "$@"
