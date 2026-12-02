#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The placement probes of PLAN.md's sp1 (doc/sched-survey.md), out
# of the gate: nothing in test/boot or test/diff names them. Builds
# t_spread against musl and t_gospin with the gate's Go toolchain,
# makes an image of the gate's manifest and the two, and boots each
# PROBE as init on the reference kernel and on KERNEL under the
# differential test's QEMU (-smp 4 -m 128M, TCG), the monitor on a
# socket that test/sched/sample.py reads for placement. Writes
# OUTDIR/<kernel>-<probe>.log (the serial log), .r (the "r: " lines)
# and .place (the sampler's table).
# Usage: test/sched/run.sh OUTDIR KERNEL [PROBE...]   (t_spread t_gospin)
# SCHED_KERNELS="punix" boots one; PUNIX_ARGS adds to its command line.
set -eu
. "$(dirname "$0")/../../tools/accel.sh"
out=$(mkdir -p "$1" && cd "$1" && pwd)
kernel=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
shift 2
probes=${*:-t_spread t_gospin}
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
MUSL=${MUSL:-$HOME/src/musl-src/prefix}
linux=${LINUX_KERNEL:-$HOME/src/linux-images/alpine-3.21/vmlinuz-virt}
wait_s=${SCHED_WAIT:-400}
kernels=${SCHED_KERNELS:-linux punix}    # which to boot
PUNIX_ARGS=${PUNIX_ARGS:-}               # more of this kernel's command line

clang --target=x86_64-linux-musl -std=c11 -D_GNU_SOURCE -nostdinc -isystem "$MUSL/include" \
    -fno-pic -fno-pie -fno-stack-protector -O2 -Wall -Wextra -Werror \
    -c "$here/t_spread.c" -o "$out/t_spread.o"
ld.lld -static -z separate-code -o "$out/t_spread.elf" "$MUSL/lib/crt1.o" "$MUSL/lib/crti.o" \
    "$out/t_spread.o" "$MUSL/lib/libc.a" "$MUSL/lib/crtn.o"
(cd "$here/gospin" && GOTOOLCHAIN=go1.27.4 CGO_ENABLED=0 GOOS=linux GOARCH=amd64 GOFLAGS= GOWORK=off \
    go build -trimpath -buildvcs=false -o "$out/t_gospin.elf" .)
{
    cat "$root/user/initramfs.manifest"
    echo "file bin/t_spread 755 $out/t_spread.elf"
    echo "file bin/t_gospin 755 $out/t_gospin.elf"
} > "$out/manifest"
(cd "$root" && python3 -I tools/mkinitrd.py "$out/manifest" "$out/initramfs.cpio")

# boot NAME PROBE QEMU-ARGS...: until the probe prints "t: done" or
# $wait_s seconds
boot() {
    name=$1; probe=$2; shift 2
    log=$out/$name-$probe.log
    sock=$out/$name-$probe.sock
    rm -f "$log" "$sock"
    qemu-system-x86_64 $qemu_accel -cpu max -smp 4 -m 128M -display none -no-reboot \
        -serial "file:$log" -monitor "unix:$sock,server,nowait" "$@" > /dev/null 2>&1 &
    qemu=$!
    python3 -I "$here/sample.py" "$sock" "$log" "$out/$name-$probe.place" &
    sampler=$!
    waited=0
    while kill -0 $qemu 2>/dev/null && [ $waited -lt "$wait_s" ]; do
        if [ -f "$log" ] && tr -d '\r' < "$log" | grep -q '^t: done'; then
            sleep 1
            break
        fi
        sleep 1
        waited=$((waited + 1))
    done
    kill $qemu 2>/dev/null || true
    wait $qemu 2>/dev/null || true
    wait $sampler 2>/dev/null || true
    tr -d '\r' < "$log" | grep -a '^[rdw]: ' > "$out/$name-$probe.r" || true
    echo "$name $probe: $(wc -l < "$out/$name-$probe.r") result lines in ${waited}s"
}

for p in $probes; do
    case " $kernels " in *" linux "*)
        boot linux "$p" -kernel "$linux" -initrd "$out/initramfs.cpio" \
            -append "console=ttyS0 rdinit=/bin/$p panic=-1 quiet loglevel=1" ;;
    esac
    case " $kernels " in *" punix "*)
        boot punix "$p" -kernel "$kernel" -initrd "$out/initramfs.cpio" -append "init=/bin/$p $PUNIX_ARGS" ;;
    esac
done
