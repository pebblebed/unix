#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# Build musl 1.2.5 for x86_64 with the kernel's clang, statically, into
# a private prefix: the libc the differential tests link against
# (syscall/ABI.md). Usage: tools/musl-build.sh [srcdir] [prefix]
# Default: ~/src/musl-src/musl and ~/src/musl-src/prefix. Needs curl
# or git, tar, clang, llvm-ar and llvm-ranlib: Homebrew's keg-only llvm
# where it is installed, otherwise whatever PATH finds (HACKING.md).
#
# The source is pinned (Linear PEB-1154). A missing source tree is
# unpacked from the release tarball, which must have the SHA-256
# below: this repository's own copy of it (third_party/; musl's file
# and not Pebblebed's, see COPYRIGHT) is tried first, so that nothing
# is fetched; without it the tarball is fetched from musl's site; if
# that host does not answer, the git tag is cloned, which must be the
# commit below. The two are the same 2697 files (compared 2026-12-03).
# On every run the tree's files are compared with the pinned ones
# before anything is built, and a tree that differs is refused: a git
# checkout by its commit and tracked files, any other tree file by
# file against the tarball, which is kept beside it. A tarball
# already there is used without a fetch if it has the pinned SHA-256:
# that is how to build when neither host answers.
set -eu
src=${1:-$HOME/src/musl-src/musl}
prefix=${2:-$HOME/src/musl-src/prefix}
ver=1.2.5
tarsum=a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4
commit=0784374d561435f7c787a555aeab8ede699ed298
tarurl=https://musl.libc.org/releases/musl-$ver.tar.gz
giturl=https://git.musl-libc.org/git/musl
tarball=$(dirname "$src")/musl-$ver.tar.gz
kept=$(cd "$(dirname "$0")/.." && pwd)/third_party/musl-$ver.tar.gz
llvm=/opt/homebrew/opt/llvm/bin
[ -x "$llvm/clang" ] || llvm=$(dirname "$(command -v clang)")

die() { echo "musl-build: $*" >&2; exit 1; }
sha256=sha256sum
command -v sha256sum >/dev/null 2>&1 || sha256="shasum -a 256"
# The tarball, present and the pinned one; if it is not there, copied
# from this repository's copy, or fetched where that is missing.
have_tarball() {
    if [ ! -f "$tarball" ]; then
        if [ -f "$kept" ]; then
            cp "$kept" "$tarball.part"
        else
            curl -sSfL -o "$tarball.part" "$tarurl" || { rm -f "$tarball.part"; return 1; }
        fi
        mv "$tarball.part" "$tarball"
    fi
    got=$($sha256 "$tarball" | cut -d' ' -f1)
    [ "$got" = "$tarsum" ] ||
        die "$tarball has SHA-256 $got, not the pinned $tarsum; remove it"
}

tmp=
trap '[ -z "$tmp" ] || rm -rf "$tmp"' EXIT
mkdir -p "$(dirname "$src")"
if [ ! -d "$src" ]; then
    if have_tarball; then
        tmp=$(mktemp -d "$(dirname "$src")/musl-x.XXXXXX")
        tar xzf "$tarball" -C "$tmp"
        mv "$tmp/musl-$ver" "$src"
    else
        echo "musl-build: no tarball from $tarurl; cloning the tag" >&2
        git clone -q --depth 1 --branch "v$ver" "$giturl" "$src" ||
            die "neither $tarurl nor $giturl answers; nothing is built.
A copy of the release tarball at $tarball is used if it has the pinned SHA-256"
    fi
fi

# Refuse a tree that is not the pinned one.
if [ -d "$src/.git" ]; then
    got=$(git -C "$src" rev-parse HEAD)
    [ "$got" = "$commit" ] ||
        die "$src is at commit $got, not the pinned $commit"
    git -C "$src" diff --quiet HEAD ||
        die "$src has tracked files changed from commit $commit"
else
    have_tarball ||
        die "$src is no git checkout and $tarurl does not answer: cannot check it"
    [ -n "$tmp" ] || tmp=$(mktemp -d "$(dirname "$src")/musl-x.XXXXXX")
    rm -rf "$tmp/pristine"; mkdir "$tmp/pristine"
    tar xzf "$tarball" -C "$tmp/pristine"
    (cd "$tmp/pristine/musl-$ver" && find . -type f | sort | xargs $sha256) > "$tmp/sums"
    (cd "$src" && $sha256 -c "$tmp/sums" >"$tmp/out" 2>&1) || {
        grep -v ': OK$' "$tmp/out" | head -5 >&2
        die "$src differs from the pinned release tarball"
    }
fi

cd "$src"
CC="$llvm/clang --target=x86_64-linux-musl" AR="$llvm/llvm-ar" RANLIB="$llvm/llvm-ranlib" \
  CFLAGS="-O2" ./configure --target=x86_64-linux-musl --prefix="$prefix" --disable-shared
make -j"$(sysctl -n hw.ncpu 2>/dev/null || nproc)"
make install
echo "musl installed in $prefix: crt1.o, libc.a and the headers"
