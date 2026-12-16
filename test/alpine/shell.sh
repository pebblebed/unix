#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
set -eu
kernel=${1:?usage: test/alpine/shell.sh build/kernel.bin [--net]}
shift
exec "$(dirname "$0")/run.sh" "$kernel" --shell "$@"
