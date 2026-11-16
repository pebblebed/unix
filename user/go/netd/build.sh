#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# Builds netd (PLAN.md, n1k; doc/netd.md), static for linux/amd64
# with cgo off, to OUT (default build/netd/netd). Nebula comes from
# the Go module proxy at NEBULA_VERSION; its module copy is put under
# build/netd/nebula, nebula.patch applied, and go.mod's `replace`
# points there. Nothing of Nebula or gVisor is kept in this
# repository, and nothing built is committed. Not in the gate.
# Usage: user/go/netd/build.sh [OUT]
set -eu
NEBULA_VERSION=v1.12.0          # the version nebula.patch applies to
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
out=${1:-$root/build/netd/netd}
export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.4} CGO_ENABLED=0 GOOS=linux GOARCH=amd64
src=$(cd "$here" && go mod download -json "github.com/slackhq/nebula@$NEBULA_VERSION" |
    sed -n 's/^[[:space:]]*"Dir": "\(.*\)",$/\1/p')
[ -d "$src" ] || { echo "build.sh: no module copy of nebula $NEBULA_VERSION" >&2; exit 1; }
dst=$root/build/netd/nebula
rm -rf "$dst"
mkdir -p "$(dirname "$dst")"
cp -R "$src" "$dst"
chmod -R u+w "$dst"
patch -s -p1 -d "$dst" < "$here/nebula.patch"
mkdir -p "$(dirname "$out")"
# Built as Go builds it by default: its 4382 file-backed pages are
# under this kernel's EXEC_MAX_PAGES since n1k2 (8192, proc/exec.c;
# PLAN.md). NETD_GCFLAGS passes -gcflags if set (all=-l, inlining
# off, was the default while the bound was 4096).
(cd "$here" && go build -trimpath ${NETD_GCFLAGS+-gcflags="$NETD_GCFLAGS"} -o "$out" .)
echo "netd: $out"
