#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
set -eu
kernel=${1:?usage: test/alpine/shell.sh build/kernel.bin [--net]}
shift
# run.sh honors ALPINE_MEM (e.g. 512M for live package installs).
exec "$(dirname "$0")/run.sh" "$kernel" --shell "$@"
