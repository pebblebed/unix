#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
set -eu
exec "$(dirname "$0")/run.sh" "${1:?usage: test/alpine/shell.sh build/kernel.bin}" --shell
