#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# Build musl 1.2.5 for x86_64 with the kernel's clang, statically, into
# a private prefix: the libc the differential tests link against
# (syscall/ABI.md). Usage: tools/musl-build.sh [srcdir] [prefix]
# Default: ~/src/musl-src/musl and ~/src/musl-src/prefix. Needs git,
# clang, llvm-ar and llvm-ranlib: Homebrew's keg-only llvm where it is
# installed, otherwise whatever PATH finds (HACKING.md).
set -eu
src=${1:-$HOME/src/musl-src/musl}
prefix=${2:-$HOME/src/musl-src/prefix}
llvm=/opt/homebrew/opt/llvm/bin
[ -x "$llvm/clang" ] || llvm=$(dirname "$(command -v clang)")
if [ ! -d "$src" ]; then
    mkdir -p "$(dirname "$src")"
    git clone -q --depth 1 --branch v1.2.5 https://git.musl-libc.org/git/musl "$src"
fi
cd "$src"
CC="$llvm/clang --target=x86_64-linux-musl" AR="$llvm/llvm-ar" RANLIB="$llvm/llvm-ranlib" \
  CFLAGS="-O2" ./configure --target=x86_64-linux-musl --prefix="$prefix" --disable-shared
make -j"$(sysctl -n hw.ncpu 2>/dev/null || nproc)"
make install
echo "musl installed in $prefix: crt1.o, libc.a and the headers"
