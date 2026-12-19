#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# The differential harness (syscall/ABI.md): run a static program as
# init on the reference Linux kernel and on this one, both headless
# under QEMU, and compare the lines the program prints (those that
# begin "t: "); a line of this kernel's run that begins "note: " is
# shown and not compared. A program fails too when this kernel's
# serial log has a panic, an exception report or a halt anywhere
# (`kfault`, below), the line shown. Exit 0 when every program's lines agree
# and none failed so. A failure is said as one of two kinds, both
# failures: "out of time", a run whose lines all agree with the other
# kernel's as far as they go and stop short (it was slow, or stuck),
# and "lines differ", a wrong answer; the last line counts each. Usage:
#   test/diff/run.sh build/kernel.bin [program...]
# The programs are user/bin/NAME.elf, embedded in the kernel and
# started by the command line "init=NAME" (which also stops the boot
# exercise's kernel threads reporting, so the console carries only
# the program's lines); on Linux the same file is
# /init of an initramfs. LINUX_KERNEL names the reference bzImage,
# default ~/src/linux-images/alpine-3.21/vmlinuz-virt
# (tools/fetch-linux.sh).
set -u
. "$(dirname "$0")/../../tools/accel.sh"
poison=
if [ "${PUNIX_POISON:-0}" = 1 ]; then
    poison=" poison=1"
fi
kernel=$1; shift
kernel=$(cd "$(dirname "$kernel")" && pwd)/$(basename "$kernel")
initrd=${INITRD:-$(dirname "$kernel")/initramfs.cpio}
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
linux=${LINUX_KERNEL:-$HOME/src/linux-images/alpine-3.21/vmlinuz-virt}
progs=${*:-t_abi t_musl t_thread t_file t_statx t_copyrange t_flock t_tty t_pty t_cred t_job t_poll t_fault t_cow t_exec t_sigret t_itimer t_region t_mmap t_mmapfile t_mapshared t_mappressure t_mremap t_bss t_bssexec t_bigroexec t_oom t_random t_eventfd t_epoll t_grow t_blkdev_diff t_blkro t_link t_gohello t_gotimers t_wait t_range t_storm t_anon t_fixed t_fusemount t_fusehello t_fusebad t_fusewrite t_fusesetattr t_fusedir t_fusehold t_dontneed t_trim t_sigkill t_initsig t_prctl t_procfs t_tmpfs t_tmpmount t_chroot t_exitwait t_orphanwait t_clonetid t_tmplink t_tmprename t_getcwd t_rdfault t_unix t_unixname t_vmshare t_execrace t_execimg t_demandexec t_stackgrow t_dynexec t_udp t_spread_c sh}
settle=${DIFF_SETTLE:-12}     # seconds before each boot is abandoned
# What fails a program whatever its lines say: this kernel's panic
# (lib/panic.c, "panic: ..."; an exception in the kernel is "panic:
# exception N (...)" and "panic: unhandled exception", hal/trap.c),
# or a halt. Matched anywhere in a line of its serial log, since a
# panic's text can land inside a line another CPU began. The
# reference kernel's log is not read for it.
kfault='panic:|unhandled|halt'

# filter_log <own|ref> < log: the log's whole lines, the kernel's own
# messages taken out wherever they stand (test/diff/filter.py; PLAN.md,
# x-gate-chance-failures; PEB-1151).
# For this kernel (`own`), a program's line can reach the console in
# more than one write: musl writes a line of a line-buffered stdout as
# writev(buffered text, the rest from the newline), and this kernel's
# writev writes its iovecs one at a time (syscall/dispatch.lean,
# vecBody), each a console_write under the console lock; a printk of
# another CPU, as whole a message as the lock makes it, can come
# between the two (2026-11-16, t_job: "t: nocldstop stop 1 0vm: region
# pool high-water 2 of 11 records; ..." and the newline after).
# For the reference kernel (`ref`), loglevel=1 and
# debug.exception-trace=0 quiet most messages, but a panic or other
# emergency printk still reaches the serial console and can land
# mid-line (PEB-1151: t_fusemount, t_grow). printk.time=1 pins Linux's
# "[ seconds.micro]" prefix on every printk line, and filter.py strips
# each timestamped line whole, from "[" to its newline, so program
# bytes before or after it stay in their order.
# In both modes, a line with no newline, the one a stop of the machine
# cut, is not a line and is left out: no program line is compared cut.
# The log itself is kept as it was, for `kfault` and the tail shown.
filter_log() {
    python3 -I "$here/filter.py" "$1"
}

if [ ! -f "$linux" ]; then
    echo "no reference kernel at $linux: run tools/fetch-linux.sh"
    exit 2
fi
if [ ! -f "$initrd" ]; then
    echo "no initramfs at $initrd: make builds it"
    exit 2
fi

# boot_lines <own|ref> <serial file> <stdin file or ""> <qemu args...>:
# run QEMU for $settle seconds (or as user/NAME.settle says, below),
# then print the program's lines. With a
# stdin file, the serial port is a pipe chardev (two FIFOs beside the
# log): its output is copied to the log, and the file is written into
# the port once the program has printed "t: ready" (or the pattern in
# user/NAME.ready: the shell's prompt, user/sh.ready), so both kernels
# receive the same bytes while the program reads (user/t_tty.c).
boot_lines() {
    kind=$1; serial=$2; input=$3; shift 3
    # Reference Linux hangs or trips QEMU assertions under multi-threaded
    # TCG (PEB-1251). Run only the reference side single-threaded under
    # TCG, leaving Punix on several threads and PUNIX_ACCEL=kvm working.
    # t_spread_c is the one exception: it requires four vCPUs to spin in
    # the same 10 ms wall-clock slots, which single-threaded round-robin
    # TCG cannot satisfy (measured: occupied ~1.96, all four in 0).
    accel=$qemu_accel
    if [ "$kind" = ref ] && [ "${PUNIX_ACCEL:-tcg}" = tcg ] && [ "$p" != t_spread_c ]; then
        accel="-accel tcg,thread=single"
    fi
    # Start each boot (including a retry) with a fresh 2 MiB disk.
    if [ -n "$disk_ro" ]; then
        dd if=/dev/zero of="$serial.raw" bs=1048576 count=2 2>/dev/null || exit 2
        set -- "$@" -drive "file=$serial.raw,format=raw,if=none,id=d0,readonly=$disk_ro" \
            -device virtio-blk-pci,addr=5,drive=d0,disable-legacy=on
    fi
    if [ -n "$input" ]; then
        mkfifo "$serial.in" "$serial.out"
        cat "$serial.out" > "$serial" &
        copier=$!
        qemu-system-x86_64 $accel -cpu max -smp 4 -m 128M -display none -no-reboot \
            -chardev pipe,id=c0,path="$serial" -serial chardev:c0 -monitor none "$@" > /dev/null 2>&1 &
    else
        qemu-system-x86_64 $accel -cpu max -smp 4 -m 128M -display none -no-reboot \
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
        # At $settle the boot ends, unless the program has a settle of
        # its own (user/NAME.settle, $own) and has not yet printed
        # "t: done": then at that line or at $own, whichever is first.
        if [ $waited -ge $settle ] && { [ $waited -ge $own ] ||
                tr -d '\r' < "$serial" | grep -q '^t: done$'; }; then
            kill $qemu 2>/dev/null
            break
        fi
        sleep 1
        waited=$((waited + 1))
    done
    wait $qemu 2>/dev/null
    # The copy from the pipe ends at QEMU's close of it; read the log
    # before then and its last bytes are not in it yet.
    [ -n "$input" ] && wait $copier 2>/dev/null
    filter_log "$kind" < "$serial" | grep '^t: '
}

# lines_of <own|ref> <txt> <serial file> <stdin file or ""> <qemu args...>:
# the program's lines into <txt>; if none came, report it, keep the
# first serial log as <serial>.first, and try once more with twice
# the time (a boot that did not reach init on a loaded machine;
# PEB-1251).
lines_of() {
    kind=$1; txt=$2; shift 2
    boot_lines "$kind" "$@" > "$txt"
    if [ ! -s "$txt" ]; then
        retried=1
        [ -e "$1" ] && mv "$1" "$1.first"
        rm -f "$1.in" "$1.out"
        first_limit=$settle
        [ "$own" -gt "$first_limit" ] && first_limit=$own
        settle=$((settle * 2))
        retry_limit=$settle
        [ "$own" -gt "$retry_limit" ] && retry_limit=$own
        echo "  retry: $kind printed nothing in $first_limit s; trying again with $retry_limit s (first log: $1.first)"
        boot_lines "$kind" "$@" > "$txt"
        settle=$((settle / 2))
    fi
}

# short <a> <b>: the lines of <a> are the first lines of <b>, and <b>
# has more.
short() {
    [ "$(wc -l < "$1")" -lt "$(wc -l < "$2")" ] && head -n "$(wc -l < "$1")" "$2" | cmp -s - "$1"
}

status=0
late=           # programs that ran out of time
wrong=          # programs that failed otherwise
kept=           # the failed programs' directories, a line each
kept_retry=     # passing programs that retried a silent boot
for p in $progs; do
    bad=0
    retried=0
    out=$(mktemp -d)
    echo "program: $p"
    input=$root/user/$p.stdin
    [ -f "$input" ] || input=
    ready=$(cat "$root/user/$p.ready" 2>/dev/null || echo '^t: ready')
    # A program whose work can outlast $settle on a loaded machine
    # names the most seconds its boot may take in user/NAME.settle
    # (its first word; the reason is in the file). Its boot runs at
    # least $settle seconds, as every program's does, so a panic after
    # its last line is caught as before, and past $settle ends at its
    # "t: done" line: it costs the gate nothing when the program is
    # quick and waits for it when it is not.
    own=$(awk 'NR == 1 {print $1}' "$root/user/$p.settle" 2>/dev/null)
    own=${own:-0}
    # A program with a manifest of its own (user/NAME.manifest) boots
    # an image of the gate's manifest, less the other test programs
    # (below), and those lines, so what only
    # it needs (t_bigroexec's 20 MB image) costs no other boot memory.
    img=$initrd
    disk_ro=
    manifest=$root/user/$p.manifest
    case $p in
    # Alpine 6.12 builds virtio PCI in. modules.dep lists no
    # dependencies for virtio_blk. Run the same ELF in both modes.
    t_blkdev_diff|t_blkro)
        disk_ro=off
        [ "$p" = t_blkro ] && disk_ro=on
        python3 -I "$root/user/fuse/refmod.py" "$linux" "$out/virtio_blk.ko" \
            drivers/block/virtio_blk.ko || exit 2
        manifest=$out/block.manifest
        echo "file bin/$p 755 user/bin/t_blkdev_diff.elf" > "$manifest"
        echo "file lib/virtio_blk.ko 644 $out/virtio_blk.ko" >> "$manifest" ;;
    # The FUSE judges' images carry the reference kernel's fuse.ko
    # (user/fuse/refmod.py: from Alpine's netboot initramfs, fetched
    # once beside the bzImage).
    t_fuse*|t_sigkill)
        if [ ! -f "$root/build/fuse.ko" ]; then
            python3 -I "$root/user/fuse/refmod.py" "$linux" "$root/build/fuse.ko" || bad=1
        fi ;;
    # t_udp's image carries netd (PLAN.md, n2c), built here as the
    # netd judge builds it (Go's build cache makes a second build
    # seconds; Nebula's module comes from the module proxy once).
    t_udp)
        "$root/user/go/netd/build.sh" "$root/build/netd/netd" > /dev/null || bad=1 ;;
    esac
    if [ -f "$manifest" ]; then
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
        cat "$manifest" >> "$out/manifest"
        (cd "$root" && python3 -I tools/mkinitrd.py "$out/manifest" "$img") || bad=1
    fi
    # The reference kernel's own messages share the port and can land
    # inside a program's line, which takes the line out of the
    # comparison. loglevel=1 quiets most; the report of an unhandled
    # fault (the "segfault at" line and its "Code:" line) it does not,
    # since x86 prints it at KERN_EMERG when the task is pid 1, which
    # the program is: debug.exception-trace=0 turns that report off.
    # Panics and other emergency messages still print; printk.time=1
    # pins their "[ seconds.micro]" prefix so filter_log ref can strip
    # every line of them wherever it starts (PEB-1151).
    lines_of ref "$out/linux.txt" "$out/linux.log" "$input" -kernel "$linux" -initrd "$img" \
        -append "console=ttyS0 rdinit=/bin/$p panic=-1 quiet loglevel=1 sysctl.debug.exception-trace=0 printk.time=1"
    # Give the wait inventory an idle frame device, as in test/boot.
    nic=
    if [ "$p" = t_sigkill ]; then
        nic="-netdev user,id=n0,ipv6=off -device virtio-net-pci,addr=4,netdev=n0"
    fi
    lines_of own "$out/ours.txt" "$out/ours.log" "$input" -kernel "$kernel" -initrd "$img" -append "init=/bin/$p$poison" $nic
    # The check of this kernel's log comes first and does not stop the
    # comparison: a panic after the last line is a failure all the same.
    limit=$settle
    [ "$own" -gt "$limit" ] && limit=$own
    if tr -d '\r' < "$out/ours.log" | grep -Eq "$kfault"; then
        echo "  this kernel reported:"
        tr -d '\r' < "$out/ours.log" | grep -E "$kfault" | head -5 | sed 's/^/    /'
        bad=1
    fi
    if [ ! -s "$out/linux.txt" ]; then
        echo "  out of time: linux printed nothing"
        [ $bad -eq 0 ] && bad=2
    elif [ ! -s "$out/ours.txt" ]; then
        # no line at all is a boot that did not reach init within
        # $settle seconds (a loaded machine), not a divergence: the
        # serial log's tail says where it got to
        echo "  out of time: ours printed nothing in $settle s; the serial log ends:"
        tr -d '\r' < "$out/ours.log" | tail -3 | sed 's/^/    /'
        [ $bad -eq 0 ] && bad=2
    elif diff "$out/linux.txt" "$out/ours.txt" > "$out/diff.txt"; then
        echo "  $(wc -l < "$out/linux.txt" | tr -d ' ') lines agree"
    elif short "$out/ours.txt" "$out/linux.txt"; then
        # Every line this kernel printed is the reference's, and the
        # reference printed more: no answer was wrong, the rest did
        # not come in the time. Slow and stuck look the same here;
        # the line waited for is shown.
        n=$(wc -l < "$out/ours.txt" | tr -d ' ')
        echo "  out of time: ours printed $n of linux's $(wc -l < "$out/linux.txt" | tr -d ' ') lines in $limit s, all agreeing; the next was to be:"
        sed -n "$((n + 1))p" "$out/linux.txt" | sed 's/^/    /'
        [ $bad -eq 0 ] && bad=2
    elif short "$out/linux.txt" "$out/ours.txt"; then
        n=$(wc -l < "$out/linux.txt" | tr -d ' ')
        echo "  out of time: linux printed $n of ours' $(wc -l < "$out/ours.txt" | tr -d ' ') lines in $limit s, all agreeing; ours went on:"
        sed -n "$((n + 1))p" "$out/ours.txt" | sed 's/^/    /'
        [ $bad -eq 0 ] && bad=2
    else
        echo "  lines differ (< linux, > ours):"
        sed 's/^/  /' "$out/diff.txt"
        bad=1
    fi
    # Matching prefixes alone could hide a hang or a setup failure.
    if { [ "$p" = t_sigkill ] || [ "$p" = t_prctl ] || [ "$p" = t_cred ] || [ -n "$disk_ro" ]; } && [ "$bad" = 0 ]; then
        if ! grep -qx 't: done' "$out/ours.txt" || grep -q '^t: FAIL' "$out/ours.txt"; then
            echo "  $p failed or incomplete"
            bad=1
        fi
    fi
    if [ -n "$disk_ro" ] && [ "$bad" = 0 ] &&
            ! grep -qx "t: readonly $disk_ro" "$out/ours.txt"; then
        echo "  expected readonly=$disk_ro"
        bad=1
    fi
    case $bad in
    1) wrong="$wrong $p"; status=1 ;;
    2) late="$late $p"; status=1 ;;
    esac
    # What a program says of its own run, not compared (a line that
    # begins "note: "; t_dontneed's rounds, PLAN.md j2): shown.
    filter_log own < "$out/ours.log" | grep '^note: ' | sed 's/^/  ours, /'
    if [ -n "${DIFF_KEEP:-}" ]; then           # keep the serial logs for a look (DIFF_KEEP=dir)
        mkdir -p "$DIFF_KEEP/$p"
        for f in "$out"/*.log "$out"/*.log.first "$out"/*.txt; do
            [ -f "$f" ] && cp "$f" "$DIFF_KEEP/$p/"
        done
    fi
    # A failed or retried program's logs are kept and named in the
    # run's last lines (Linear PEB-1143, PEB-1251; test/boot/run.sh
    # has the same); its image, when it had one of its own, is not.
    if [ $bad -ne 0 ]; then
        rm -f "$out/initramfs.cpio"
        kept="$kept
  $p: $out"
    elif [ $retried -ne 0 ]; then
        rm -f "$out/initramfs.cpio"
        kept_retry="$kept_retry
  $p: $out"
    else
        rm -rf "$out"
    fi
done
if [ -n "$kept_retry" ]; then
    echo "retried logs kept (program: directory):$kept_retry"
fi
[ $status -eq 0 ] && echo "PASS"
if [ $status -ne 0 ]; then
    echo "logs kept (program: directory):$kept"
    echo "FAIL: out of time:${late:- none}; wrong:${wrong:- none}"
fi
exit $status
