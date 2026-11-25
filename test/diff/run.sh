#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The differential harness (syscall/ABI.md): run a static program as
# init on the reference Linux kernel and on this one, both headless
# under QEMU, and compare the lines the program prints (those that
# begin "t: "); a line of this kernel's run that begins "note: " is
# shown and not compared. A program fails too when this kernel's
# serial log has a panic, an exception report or a halt anywhere
# (`kfault`, below), the line shown. Exit 0 when every program's lines agree
# and none failed so. Usage:
#   test/diff/run.sh build/kernel.bin [program...]
# The programs are user/bin/NAME.elf, embedded in the kernel and
# started by the command line "init=NAME" (which also stops the boot
# exercise's kernel threads reporting, so the console carries only
# the program's lines); on Linux the same file is
# /init of an initramfs. LINUX_KERNEL names the reference bzImage,
# default ~/src/linux-images/alpine-3.21/vmlinuz-virt
# (tools/fetch-linux.sh).
set -u
kernel=$1; shift
kernel=$(cd "$(dirname "$kernel")" && pwd)/$(basename "$kernel")
initrd=${INITRD:-$(dirname "$kernel")/initramfs.cpio}
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
linux=${LINUX_KERNEL:-$HOME/src/linux-images/alpine-3.21/vmlinuz-virt}
progs=${*:-t_abi t_musl t_thread t_file t_tty t_job t_poll t_fault t_cow t_exec t_sigret t_region t_mmap t_bss t_bssexec t_bigroexec t_oom t_random t_eventfd t_epoll t_grow t_link t_gohello t_gotimers t_wait t_range t_storm t_anon t_fixed t_fusemount t_fusehello t_fusebad t_dontneed t_trim t_initsig t_tmpfs t_tmpmount t_tmplink t_getcwd t_rdfault t_unix t_vmshare t_udp sh}
settle=${DIFF_SETTLE:-12}     # seconds before each boot is abandoned
# What fails a program whatever its lines say: this kernel's panic
# (lib/panic.c, "panic: ..."; an exception in the kernel is "panic:
# exception N (...)" and "panic: unhandled exception", hal/trap.c),
# or a halt. Matched anywhere in a line of its serial log, since a
# panic's text can land inside a line another CPU began. The
# reference kernel's log is not read for it.
kfault='panic:|unhandled|halt'

if [ ! -f "$linux" ]; then
    echo "no reference kernel at $linux: run tools/fetch-linux.sh"
    exit 2
fi
if [ ! -f "$initrd" ]; then
    echo "no initramfs at $initrd: make builds it"
    exit 2
fi

# boot_lines <serial file> <stdin file or ""> <qemu args...>: run QEMU
# for $settle seconds at most, then print the program's lines. With a
# stdin file, the serial port is a pipe chardev (two FIFOs beside the
# log): its output is copied to the log, and the file is written into
# the port once the program has printed "t: ready" (or the pattern in
# user/NAME.ready: the shell's prompt, user/sh.ready), so both kernels
# receive the same bytes while the program reads (user/t_tty.c).
boot_lines() {
    serial=$1; input=$2; shift 2
    if [ -n "$input" ]; then
        mkfifo "$serial.in" "$serial.out"
        cat "$serial.out" > "$serial" &
        qemu-system-x86_64 -cpu max -smp 4 -m 128M -display none -no-reboot \
            -chardev pipe,id=c0,path="$serial" -serial chardev:c0 -monitor none "$@" > /dev/null 2>&1 &
    else
        qemu-system-x86_64 -cpu max -smp 4 -m 128M -display none -no-reboot \
            -serial "file:$serial" -monitor none "$@" > /dev/null 2>&1 &
    fi
    qemu=$!
    waited=0
    fed=0
    while kill -0 $qemu 2>/dev/null; do
        if [ -n "$input" ] && [ $fed -eq 0 ] && grep -q "$ready" "$serial" 2>/dev/null; then
            cat "$input" > "$serial.in"
            fed=1
            waited=0                         # the clock starts again for the reads
        fi
        if [ $waited -ge $settle ]; then
            kill $qemu 2>/dev/null
            break
        fi
        sleep 1
        waited=$((waited + 1))
    done
    wait $qemu 2>/dev/null
    tr -d '\r' < "$serial" | grep '^t: '
}

# lines_of <txt> <serial file> <stdin file or ""> <qemu args...>: the
# program's lines into <txt>; if none came, once more with twice the
# time (a boot that did not reach init on a loaded machine).
lines_of() {
    txt=$1; shift
    boot_lines "$@" > "$txt"
    if [ ! -s "$txt" ]; then
        rm -f "$1" "$1.in" "$1.out"
        settle=$((settle * 2))
        boot_lines "$@" > "$txt"
        settle=$((settle / 2))
    fi
}

status=0
for p in $progs; do
    out=$(mktemp -d)
    echo "program: $p"
    input=$root/user/$p.stdin
    [ -f "$input" ] || input=
    ready=$(cat "$root/user/$p.ready" 2>/dev/null || echo '^t: ready')
    # A program with a manifest of its own (user/NAME.manifest) boots
    # an image of the gate's manifest, less the other test programs
    # (below), and those lines, so what only
    # it needs (t_bigroexec's 20 MB image) costs no other boot memory.
    img=$initrd
    # The FUSE judges' images carry the reference kernel's fuse.ko
    # (user/fuse/refmod.py: from Alpine's netboot initramfs, fetched
    # once beside the bzImage).
    case $p in
    t_fuse*)
        if [ ! -f "$root/build/fuse.ko" ]; then
            python3 -I "$root/user/fuse/refmod.py" "$linux" "$root/build/fuse.ko" || status=1
        fi ;;
    # t_udp's image carries netd (PLAN.md, n2c), built here as the
    # netd judge builds it (Go's build cache makes a second build
    # seconds; Nebula's module comes from the module proxy once).
    t_udp)
        "$root/user/go/netd/build.sh" "$root/build/netd/netd" > /dev/null || status=1 ;;
    esac
    if [ -f "$root/user/$p.manifest" ]; then
        img=$out/initramfs.cpio
        # Of the gate's manifest, every test program but this one is
        # left out (the "file bin/t_NAME" lines and the links to
        # them); what the program runs beside itself, its own
        # manifest names. The reference kernel unpacks the image into
        # its root, which at the machine's 128 MB stopped holding the
        # gate's programs and t_bigroexec's 20 MB together on
        # 2026-11-16 (30.5 MB of files: "Initramfs unpacking failed",
        # and nothing printed; 30.3 MB had passed), as each new test
        # program would make it again. Without the others the image
        # is that program's own files and the system's, whatever the
        # gate carries, and the machine stays the suite's.
        awk -v own="bin/$p" '
            $1 == "file" && $2 ~ /^bin\/t_/ && $2 != own { next }
            $1 == "link" && $3 ~ /^bin\/t_/ && $3 != own { next }
            { print }' "$root/user/initramfs.manifest" > "$out/manifest"
        cat "$root/user/$p.manifest" >> "$out/manifest"
        (cd "$root" && python3 -I tools/mkinitrd.py "$out/manifest" "$img") || status=1
    fi
    # The reference kernel's own messages share the port and can land
    # inside a program's line, which takes the line out of the
    # comparison. loglevel=1 quiets most; the report of an unhandled
    # fault (the "segfault at" line and its "Code:" line) it does not,
    # since x86 prints it at KERN_EMERG when the task is pid 1, which
    # the program is: debug.exception-trace=0 turns that report off.
    lines_of "$out/linux.txt" "$out/linux.log" "$input" -kernel "$linux" -initrd "$img" \
        -append "console=ttyS0 rdinit=/bin/$p panic=-1 quiet loglevel=1 sysctl.debug.exception-trace=0"
    lines_of "$out/ours.txt" "$out/ours.log" "$input" -kernel "$kernel" -initrd "$img" -append "init=/bin/$p"
    # The check of this kernel's log comes first and does not stop the
    # comparison: a panic after the last line is a failure all the same.
    if tr -d '\r' < "$out/ours.log" | grep -Eq "$kfault"; then
        echo "  this kernel reported:"
        tr -d '\r' < "$out/ours.log" | grep -E "$kfault" | head -5 | sed 's/^/    /'
        status=1
    fi
    if [ ! -s "$out/linux.txt" ]; then
        echo "  linux printed nothing"
        status=1
    elif [ ! -s "$out/ours.txt" ]; then
        # no line at all is a boot that did not reach init within
        # $settle seconds (a loaded machine), not a divergence: the
        # serial log's tail says where it got to
        echo "  ours printed nothing in $settle s; the serial log ends:"
        tr -d '\r' < "$out/ours.log" | tail -3 | sed 's/^/    /'
        status=1
    elif diff "$out/linux.txt" "$out/ours.txt" > "$out/diff.txt"; then
        echo "  $(wc -l < "$out/linux.txt" | tr -d ' ') lines agree"
    else
        echo "  lines differ (< linux, > ours):"
        sed 's/^/  /' "$out/diff.txt"
        status=1
    fi
    # What a program says of its own run, not compared (a line that
    # begins "note: "; t_dontneed's rounds, PLAN.md j2): shown.
    tr -d '\r' < "$out/ours.log" | grep '^note: ' | sed 's/^/  ours, /'
    if [ -n "${DIFF_KEEP:-}" ]; then           # keep the serial logs for a look (DIFF_KEEP=dir)
        mkdir -p "$DIFF_KEEP/$p"
        cp "$out"/*.log "$out"/*.txt "$DIFF_KEEP/$p/" 2>/dev/null
    fi
    rm -rf "$out"
done
[ $status -eq 0 ] && echo "PASS"
exit $status
