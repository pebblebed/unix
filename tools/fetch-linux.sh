#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# Fetch the reference Linux kernel the differential tests boot under
# QEMU (syscall/ABI.md): Alpine Linux 3.21's linux-virt, a stock
# 6.12 bzImage with the serial console and initramfs support built
# in. Usage: tools/fetch-linux.sh [dir]; default ~/src/linux-images.
set -eu
dir=${1:-$HOME/src/linux-images}/alpine-3.21
mkdir -p "$dir"
curl -sSfL -o "$dir/vmlinuz-virt" \
  https://dl-cdn.alpinelinux.org/alpine/v3.21/releases/x86_64/netboot/vmlinuz-virt
file "$dir/vmlinuz-virt"
echo "kernel in $dir/vmlinuz-virt; test/diff/run.sh reads LINUX_KERNEL or this path"
