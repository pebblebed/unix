#!/bin/sh
# Boot harness. Each case boots the kernel headless with a command
# line, captures serial output, snapshots the VGA text buffer through
# the QEMU monitor, and checks both against expectations. Exit 0 if
# every case passes.
set -u
. "$(dirname "$0")/../../tools/accel.sh"
kernel=$1
kernel=$(cd "$(dirname "$kernel")" && pwd)/$(basename "$kernel")
initrd=${INITRD:-$(dirname "$kernel")/initramfs.cpio}   # the initramfs, the kernel's root (files/)
banner="Hello from Punix"
settle=3          # seconds to let the kernel boot before snapshotting
settle_max=12     # seconds to wait for a line a case names, at most
deadline=20       # seconds before a case is abandoned
min_rounds=6      # kthread lines expected in the settle time
# A virtio-net device at slot 4 of bus 0, for the PCI scan's line
# (devices/pci; PLAN.md, n1h) and, since n1i, driven (devices/virtio):
# QEMU's user-mode network behind it, whose gateway 10.0.2.2 answers
# the judge's ARP requests; IPv6 off, so the network sends nothing
# unasked (no router advertisements among the counted frames). This
# kernel's boot test only; the differential test's machine has no
# network device and is as it was.
net_dev="-netdev user,id=n0,ipv6=off -device virtio-net-pci,addr=4,netdev=n0"

# whole_lines -> $serial becomes the log's whole lines, CR LF made LF,
# and $cut the file of what followed the last newline (PLAN.md,
# x-gate-chance-failures). QEMU writes each byte to the file as the
# kernel sends it (the UART is polled, hal/serial.c), so a log holds
# all the kernel sent by the quit; what the kernel was still sending
# then is a line cut short, which a check counting a line's start and
# its whole apart reads as one of the first and not the second (the
# storm case, 2026-11-25). Every check reads whole lines; no_fault
# reads the cut part too, so a panic being printed at the quit fails
# all the same.
whole_lines() {
    tr -d '\r' < "$serial" > "$serial.txt"
    cut=$serial.cut
    : > "$cut"
    if [ -n "$(tail -c 1 "$serial.txt")" ]; then
        tail -n 1 "$serial.txt" > "$cut"
        sed '$d' "$serial.txt" > "$serial.whole" && mv "$serial.whole" "$serial.txt"
    fi
    serial=$serial.txt
}

# boot <cmdline> [<pattern> [QEMU options...]] fills $serial and $vga.
# With a pattern, wait for a serial line that matches it, up to
# settle_max seconds, in place of the fixed settle: init's exercise
# ends between 2.3 and 3.8 seconds into a boot on a four-core host
# (eight boots, 2026-11-11), so a fixed four-second run cut it short
# in one boot of twelve.
boot() {
    out=$(mktemp -d)
    cut=
    serial=$out/serial.log
    vga=$out/vga.bin
    # QEMU runs with cwd=$out so the monitor gets a bare filename: its
    # expression parser reads "4000 /var/..." as a division.
    (
        if [ -n "${2:-}" ]; then
            polls=0
            while [ $polls -lt $((settle_max * 5)) ] && ! grep -q "$2" "$serial" 2>/dev/null; do
                sleep 0.2
                polls=$((polls + 1))
            done
            sleep 1
        else
            sleep $settle
        fi
        echo "pmemsave 0xb8000 4000 vga.bin"
        sleep 1
        echo "quit"
    ) | (
        cmdline=$1
        shift
        if [ "$#" -gt 0 ]; then shift; fi
        cd "$out" && qemu-system-x86_64 "$@" \
            $qemu_accel -cpu max -smp 4 -m 128M $net_dev \
            -kernel "$kernel" -initrd "$initrd" -append "$cmdline" \
            -serial "file:$serial" \
            -monitor stdio \
            -display none \
            -no-reboot \
            > "$out/monitor.log" 2>&1) &
    qemu=$!
    waited=0
    while kill -0 $qemu 2>/dev/null; do
        if [ $waited -ge $deadline ]; then
            echo "  out of time: qemu did not exit within ${deadline}s"
            late=$((late + 1))
            kill $qemu 2>/dev/null
            return 1
        fi
        sleep 1
        waited=$((waited + 1))
    done
    # The UART driver sends CR LF; normalise so $ anchors work.
    whole_lines
    # The line waited for never came: the case ran out of time, which
    # fails it by itself and is said apart from a wrong line, so a run
    # that is slow reads differently from one that is wrong. The
    # checks after still run and say what did come.
    if [ -n "${2:-}" ] && ! cat "$serial" "$cut" | grep -q "$2"; then
        echo "  out of time: no line \"$2\" within ${settle_max}s"
        late=$((late + 1))
        return 1
    fi
    return 0
}

# boot_keys <cmdline> <key...> -> boots, waits for the shell, sends the
# keys through the monitor (the PS/2 keyboard, IRQ 1), snapshots VGA.
boot_keys() {
    out=$(mktemp -d)
    cut=
    serial=$out/serial.log
    vga=$out/vga.bin
    cmdline=$1; shift
    (
        sleep 6                       # the shell's prompt is up (keys before it are dropped)
        for k in "$@"; do echo "sendkey $k"; sleep 0.2; done
        sleep 1
        echo "pmemsave 0xb8000 4000 vga.bin"
        sleep 1
        echo "quit"
    ) | (cd "$out" && qemu-system-x86_64 \
            $qemu_accel -cpu max -smp 4 -m 128M $net_dev \
            -kernel "$kernel" -initrd "$initrd" -append "$cmdline" \
            -serial "file:$serial" \
            -monitor stdio \
            -display none \
            -no-reboot \
            > "$out/monitor.log" 2>&1) &
    qemu=$!
    waited=0
    while kill -0 $qemu 2>/dev/null; do
        if [ $waited -ge $deadline ]; then
            echo "  out of time: qemu did not exit within ${deadline}s"
            late=$((late + 1))
            kill $qemu 2>/dev/null
            return 1
        fi
        sleep 1
        waited=$((waited + 1))
    done
    whole_lines
    return 0
}

# vga_has <text> -> 0 if some row of the text buffer contains it
vga_has() {
    [ -s "$vga" ] && python3 -I - "$vga" "$1" <<'PY'
import sys
data = open(sys.argv[1], "rb").read()
text = bytes(data[0::2]).decode("cp437", "replace")
rows = [text[i:i + 80].rstrip() for i in range(0, len(text), 80)]
sys.exit(0 if any(sys.argv[2] in r for r in rows) else 1)
PY
}

# expect <where> <description> <command...> -> prints ok/FAIL, sets $fail
expect() {
    where=$1; what=$2; shift 2
    if "$@"; then
        echo "  $where: $what: ok"
    else
        echo "  $where: $what: FAIL"
        fail=1
        failed="$failed
  $casename: $where: $what"
    fi
}

# no_fault -> 0 unless the serial log has this kernel's panic, an
# exception report or a halt anywhere in a line (a panic's text can
# land inside a line another CPU began); prints each such line. Every
# case runs it but the six that provoke a panic, selftest=div0,
# selftest=stop, selftest=overrun, the two selftest=untouched-* and
# selftest=stray, which check theirs by name.
kfault='panic:|unhandled|halt'
no_fault() {
    if cat "$serial" "${cut:-/dev/null}" | grep -Eq "$kfault"; then
        cat "$serial" "${cut:-/dev/null}" | grep -E "$kfault" | head -5 | sed 's/^/    /'
        return 1
    fi
    return 0
}

late=0             # cases that ran out of time (boot, above)

dump() {
    echo "--- serial ---"; cat "$serial" 2>/dev/null
    echo "--- monitor ---"; grep -v '^(qemu)' "$out/monitor.log" | tr -d '\033' | head -20
}

status=0

# A failed run names what failed and keeps what it read (Linear
# PEB-1143: a gate run failed once, its output cut to four lines, and
# the case was lost). begin_case names the case; expect (above) and
# boot_failed record each failure under it; end_case keeps a failed
# case's directory (serial.log, monitor.log, vga.bin) and removes a
# passed one's. The run's last lines are the failures, each with its
# case, then the directories kept, then FAIL.
failed=            # the failed checks, a line each
kept=              # the failed cases' directories, a line each
casename=
begin_case() {
    casename=$1
    echo "case: $1"
}
boot_failed() {
    fail=1
    failed="$failed
  $casename: boot: out of time (said above)"
}
finish() {
    [ $status -eq 0 ] && echo "PASS"
    if [ $status -ne 0 ]; then
        echo "failed checks (case: where: what):$failed"
        echo "logs kept (case: directory):$kept"
        echo "FAIL: $late of the failing cases ran out of time (\"out of time\", above); the rest gave a wrong line"
    fi
    exit $status
}
end_case() {
    # BOOT_KEEP=dir keeps every case's serial log there, passed or
    # failed, under the case's first word and the time (as the diff
    # test's DIFF_KEEP does).
    if [ -n "${BOOT_KEEP:-}" ]; then
        mkdir -p "$BOOT_KEEP"
        cp "$serial" "$BOOT_KEEP/${casename%%[ ,]*}.$(date +%s).$$.log" 2>/dev/null
    fi
    if [ $fail -ne 0 ]; then
        dump
        status=1
        kept="$kept
  $casename: $out"
    else
        rm -rf "$out"
    fi
}

# The requeue case, a function so that REQUEUE_ONLY=1 runs it alone
# (Linear PEB-1143: its rounds measured over many boots; with
# BOOT_KEEP, above, each boot's serial log is kept).
# The reporter of the requeue's count (boot word "lendback"; the
# case of that name below): the last figure printed, and the check
# the cases on the locks' own loans make of it.
lendback_last() { grep '^lendback: ' "$serial" | tail -1 | tr -d '\r' | sed 's/.*so far: //'; }
lendback_le1() { n=$(lendback_last); [ -n "$n" ] && [ "$n" -le 1 ]; }
case_requeue() {
begin_case "requeue (requeues and enqueues from several CPUs at once)"
# PLAN.md, G8p: with "requeue" on the command line eight threads of
# one level yield for ever, each yield an enqueue that reads the
# thread's level under the queue's lock (sched_enqueue_lent), and a
# mover pinned on each CPU counts a loan to a thread it draws, calls
# sched_requeue_lent, counts the loan back and calls it again. At the
# end of a round, the movers stopped and every loan counted back,
# each thread found on a queue under that queue's lock must stand at
# its base. Then a quiet stretch, no requeue in it, in which every
# yielder must run, RQX_QUIET ticks at most (start.c: twice the FIFO
# bound over every thread of the yielders' level in the boot).
# Judged, of every round with movers on two CPUs or more: some
# requeue answered 1 (it moved a queued thread or found it placed)
# and some answered 0 (the thread was running or on its way to a
# queue); none was found off its level; no yielder is LOST (on no
# queue and running on no CPU at two looks, or its qof naming a
# queue none of whose lists holds it, read under that queue's lock:
# the kernel's lines of that name, the property the yielders are
# there for, since a thread dropped from every queue never runs
# again). The case waits for three such rounds.
# Out of time, and said apart from a wrong line: a round in which
# some yielder had not run by the quiet stretch's end and is not
# lost. The kernel's line for it says where it is queued, behind
# what, what that CPU runs and the tick's counts there.
# Not judged, a note in the line (Linear PEB-1143): how many rounds
# a yielder has gone without running BESIDE the movers. It was
# judged, at two rounds, and failed 3 boots of 40 before PEB-1137's
# fix and 8 of 40 after it, with no thread lost: a requeue that
# changes a queued thread's level links it at the tail of the new
# one, so each loan made and counted back, some thousands a round for
# each yielder, sends it behind every thread of its base level on
# that queue. Where that queue also holds several of the boot's six
# busy threads (the yielders' level, a slice each, never blocking,
# and nothing pulls from a busy CPU) the yielder is sent back faster
# than they rotate and runs only when a pass on its CPU falls inside
# one of its loans. In each boot measured it was the same two
# yielders, on one CPU's queue, levels 0 and 1 empty there: peers at
# their own level, not priority and not a lost thread. Eleven rounds
# were seen in a hundred. No theorem bounds it (a requeue of the
# thread itself restarts the FIFO bound), and two rounds was a
# margin.
# Init is /bin/hello, which exits at once (PLAN.md,
# x-requeue-boot-check): the default init's processes run at
# USER_THREAD_PRIO 1, better than the yielders' RQX_BASE 2, on the
# CPU that forks them, and the yielders there wait as long as they
# run; that is priority, and the quiet stretch's limit does not
# count it.
fail=0
settle_max=40; deadline=50
boot "lendback requeue init=/bin/hello" "^requeue: round .* [3-9] rounds from several cpus\|panic:" || boot_failed
settle_max=12; deadline=20
expect serial "banner"           grep -q "$banner" "$serial"
expect serial "three rounds with movers on several cpus" sh -c "[ \$(grep -c '^requeue: round [0-9]*, movers on [2-9] cpus' '$serial') -ge 3 ]"
expect serial "every such round requeued both ways, none off its level" sh -c "[ \$(grep -c '^requeue: round [0-9]*, movers on [2-9] cpus, [1-9][0-9]* requeues answered 1 and [1-9][0-9]* answered 0, [0-9] of 8 threads ran beside the movers and none has waited more than [0-9]* rounds (a note), [0-9]* looked at on a queue, 0 not at their level' '$serial') -eq \$(grep -c '^requeue: round [0-9]*, movers on [2-9] cpus' '$serial') ]"
expect serial "some thread was looked at on a queue" grep -q "^requeue: round [0-9]*, movers on [2-9] cpus, .* [1-9][0-9]* looked at on a queue" "$serial"
expect serial "no yielder is lost" sh -c "! grep -q '^requeue: round [0-9]*, LOST' '$serial'"
# PEB-1099: in each round a mover also requeues as a lender's walk
# does at a hop, holding two sleep-queue chain locks in index order,
# and the lock-order checker lets the run-queue lock be taken under
# them (RQ_UNDER_LENT; a panic is the case's own "no panic" line).
expect serial "a requeue under two sleep-queue locks, as a lender's" grep -q "^requeue: round [0-9]*, [1-9][0-9]* requeues as a lender's, under two sleep-queue locks" "$serial"
# Every yielder ran in each round's quiet stretch, or the case is out
# of time: the kernel's "out of time" line for each that had not and
# is still queued or running. A lost one is the wrong line above and
# is not counted here.
if grep -q '^requeue: round [0-9]*, out of time' "$serial"; then
    echo "  out of time: a yielder had not run by a quiet stretch's end:"
    grep '^requeue: round [0-9]*, out of time' "$serial" | sed 's/^/    /'
    late=$((late + 1))
    fail=1
    failed="$failed
  $casename: serial: out of time: every yielder ran in each quiet stretch"
else
    expect serial "every yielder ran in each quiet stretch, or is lost" sh -c "[ \$(grep -c '^requeue: round [0-9]*, movers on [2-9] cpus, .* 8 of 8 ran in the quiet stretch' '$serial') -eq \$(( \$(grep -c '^requeue: round [0-9]*, movers on [2-9] cpus' '$serial') - \$(grep '^requeue: round [0-9]*, LOST' '$serial' | cut -d, -f1 | sort -u | wc -l) )) ]"
fi
# The requeue's count here is of loans made by hand without pause,
# no lock's (PEB-1143's shape: the same threads moved to the tail
# again and again). A note, not a check; thousands were seen, and
# this boot is set apart from the kernel's limit of 1 for that
# (scheduler/sched.h, sched_loans_by_hand).
echo "  note: the exercise's hand-made loans, not the locks': $(lendback_last) taken back in one ended stay"
expect serial "no panic, exception or halt" no_fault
end_case
}
[ -n "${REQUEUE_ONLY:-}" ] && { case_requeue; finish; }

# Two fresh QEMU processes share one raw image. The second has a
# read-only backend so the guest cannot repair a missing write.
case_blkdev() {
    begin_case "init=/bin/t_blkdev, no disk"
    fail=0
    boot "init=/bin/t_blkdev" "^t: blk done\|panic:" || boot_failed
    expect serial "open returns ENXIO" grep -q "^t: blk absent$" "$serial"
    expect serial "no panic, exception or halt" no_fault
    end_case

    diskdir=$(mktemp -d) || exit 1
    disk=$diskdir/disk.img
    for phase in written persisted 4k; do
        begin_case "init=/bin/t_blkdev, $phase"
        fail=0
        opts=readonly=off
        slot=3
        sector=512
        flush=1
        device_opts=
        expected=written
        if [ "$phase" = persisted ]; then
            opts=readonly=on
            slot=5
            expected=persisted
        else
            dd if=/dev/zero of="$disk" bs=1048576 count=2 2>/dev/null || exit 1
        fi
        if [ "$phase" = 4k ]; then
            sector=4096
            flush=0
            device_opts=",logical_block_size=4096,physical_block_size=4096,write-cache=off,config-wce=off"
        fi
        boot "init=/bin/t_blkdev" "^t: blk done\|panic:" \
            -drive "file=$disk,format=raw,if=none,id=d0,$opts" \
            -device "virtio-blk-pci,addr=$slot,drive=d0,disable-legacy=on$device_opts" || boot_failed
        expect serial "modern block disk, sector $sector, flush $flush" grep -q "^virtio-blk: 2097152 bytes, sector $sector, flush $flush," "$serial"
        expect serial "disk $phase and frame census stable" grep -q "^t: blk $expected sector $sector$" "$serial"
        expect serial "no panic, exception or halt" no_fault
        expect host "raw disk agrees byte for byte" python3 -I - "$disk" <<'PY'
import sys
expected = bytearray(2 * 1024 * 1024)
expected[:8] = b"PEB-1254"
for i in range(65536 + 17):
    expected[4093 + i] = (i * 37 + (i >> 8) + 19) & 255
expected[-1] = ord("Z")
with open(sys.argv[1], "rb") as disk:
    sys.exit(disk.read() != expected)
PY
        if [ "$fail" -ne 0 ]; then
            mv "$disk" "$out/disk.img"
            end_case
            break
        fi
        end_case
    done
    rm -rf "$diskdir"
}
[ -n "${BLKDEV_ONLY:-}" ] && { case_blkdev; finish; }

# Frames come back across process lifetimes (PLAN.md, m2): user/
# t_frames.c's check, eight rounds of fifty processes that exec, map,
# open a pipe and files and make a thread, all reaped, the count read
# by /dev/null's MEM_GETFRAMES at a quiet moment after each. The
# frames only a process holds come back to their level every round,
# and a round that made no new thread unit moves no frame but the
# slab's kept ones; the program says which. FRAMES_ONLY=1 runs this
# case alone.
begin_case "init=/bin/t_frames_check, frames across process lifetimes"
fail=0
settle_max=100; deadline=110
boot "init=/bin/t_frames_check" "^t: done\|panic:" || boot_failed
settle_max=12; deadline=20
expect serial "eight rounds, every child as asked" sh -c "! grep -q 'a child failed' '$serial' && grep -q '^t: frames check round 8 ' '$serial'"
expect serial "the level held" grep -q "^t: frames check level held: " "$serial"
expect serial "done" grep -q "^t: done$" "$serial"
expect serial "no panic, exception or halt" no_fault
end_case
[ -n "${FRAMES_ONLY:-}" ] && finish

# The cap on threads reached and given back (PLAN.md, t2): a boot
# with a small cap, threads=$cap_small on the command line, and
# user/t_cap.c as init. Three rounds: threads made until one is
# refused, the limit held a second, the threads let go. The kernel's
# line says the cap it fixed; the program says how many threads were
# alive at the limit, which is that cap, in every round; that each
# refusal was EAGAIN; that after each round the live threads were as
# many as at the start (every thread reaped); and that a round after
# the first moved no frame (MEM_GETFRAMES). CAP_ONLY=1 runs this
# case alone.
cap_small=160
begin_case "init=/bin/t_cap threads=$cap_small, the cap reached and given back"
fail=0
settle_max=100; deadline=110
boot "init=/bin/t_cap threads=$cap_small" "^t: done\|panic:" || boot_failed
settle_max=12; deadline=20
expect serial "the cap is the one asked" grep -q "^threads: cap $cap_small, from [1-9][0-9]* frames free .*; threads=$cap_small asked\$" "$serial"
expect serial "refused with EAGAIN at the cap, three rounds" sh -c "[ \$(grep -c '^t: cap round [1-3]: refused with EAGAIN, $cap_small alive at the limit, made many 1\$' '$serial') -eq 3 ]"
expect serial "every thread reaped, frames back" grep -q "^t: cap held: $cap_small alive at the limit in each of 3 rounds, every thread reaped, frames back\$" "$serial"
expect serial "done" grep -q "^t: done\$" "$serial"
expect serial "no panic, exception or halt" no_fault
end_case
[ -n "${CAP_ONLY:-}" ] && exit $status

# The first touch of private anonymous memory makes no cross-call
# (PLAN.md, m5b): user/t_touch.c. Its control, N pages read and then
# written, must have run the flush handler at least once a page (the
# kernel's count, /dev/null's MEM_GETTOUCH, counts); N first writes,
# N first reads, a protect and an unmap of untouched pages and N
# first touches by the kernel's own write must have run it not once,
# and four threads racing for one range's first writes lose no byte,
# in a making that was a race by the program's measure (two of them
# on CPUs at once). How many CPUs the process's space was loaded on
# is shown and not judged: where threads are put is t_spread_c's to
# judge (test/diff/run.sh; PLAN.md, sp2), and it failed this case by
# chance when it was asked here (`[PEB-1133]`). TOUCH_ONLY=1 runs
# this case alone.
begin_case "init=/bin/t_touch, first touches and cross-calls"
fail=0
settle_max=100; deadline=110
boot "init=/bin/t_touch" "^t: done\|panic:" || boot_failed
settle_max=12; deadline=20
grep '^t: touch control: ' "$serial" | sed 's/^t: touch control: /  serial: the control, shown: /'
expect serial "the flush count counts" grep -q "^t: touch the count counts 1, " "$serial"
expect serial "1024 first writes took 1024 frames and no cross-call" grep -q "^t: touch N first writes: writes 1024 reads 0 flushes 0 ok 1$" "$serial"
expect serial "1024 first reads made no cross-call" grep -q "^t: touch N first reads: writes 0 reads 1024 flushes 0 ok 1$" "$serial"
expect serial "no first touch made a cross-call, the race lost no byte" grep -q "no first touch made a cross-call 1, the race whole 1 and a race [01]$" "$serial"
expect serial "the race was a race (threads on two cpus at once)" grep -q "the race whole [01] and a race 1$" "$serial"
expect serial "done" grep -q "^t: done$" "$serial"
expect serial "no panic, exception or halt" no_fault
end_case
[ -n "${TOUCH_ONLY:-}" ] && exit $status

# A slice's end keeps the level (PEB-1137; scheduler/INVARIANTS.md,
# "Preemption is bounded"): user/t_slice_c.c. Four user spinners
# beside the boot exercise's busy threads of a worse level; the
# counts are the kernel's own, the tick's (/dev/null's
# MEM_GETSCHED), so the host's load is in none of them. The control
# says the stretch was one: the ticks came, and at a tenth or more a
# thread ran on past its slice over a worse level. Only beside it is
# the fact judged, that a better level waited at a tenth of the
# ticks or fewer; a control that fails is said as "out of time" (the
# stretch did not come), and fails the run as that. SLICE_ONLY=1
# runs this case alone.
echo "case: init=/bin/t_slice_c, a slice's end and a worse level"
fail=0
settle_max=60; deadline=70
boot "init=/bin/t_slice_c" "^t: done\|panic:" || fail=1
settle_max=12; deadline=20
grep '^r: ' "$serial" | sed 's/^r: /  serial: shown: /'
expect serial "four spinners were made" grep -q "^t: slice four spinners made each time: 1$" "$serial"
if grep -q "^t: slice the control, .*: 1$" "$serial"; then
    echo "  serial: the control (the ticks came, slices were kept): ok"
    expect serial "a better level waited at a tenth of the ticks or fewer" grep -q "^t: slice a better level waited at a tenth of the ticks or fewer: 1$" "$serial"
else
    echo "  out of time: the control failed, the stretch judged nothing"
    late=$((late + 1)); fail=1
fi
# Strict, and of the scheduler's passes alone (Linear PEB-726): no
# pass switched from a thread that stays runnable to a thread of a
# worse level. The kernel counts each (ccb.worse_picks); before the
# limited pick a wake's pass did so at about three ticks in a
# hundred.
expect serial "no pass gave a cpu to a worse level" grep -q "^t: slice no pass gave a cpu to a worse level than the thread it took it from: 1$" "$serial"
expect serial "done" grep -q "^t: done$" "$serial"
expect serial "no panic, exception or halt" no_fault
[ $fail -ne 0 ] && { dump; status=1; }
rm -rf "$out"
[ -n "${SLICE_ONLY:-}" ] && exit $status

# The tmpfs under several CPUs (PLAN.md, w2b): user/t_tmpstress.c as
# init. Four threads create, write, append, read, stat, look up and
# unlink files under the same eight names of /tmp, every operation
# racing the others on one directory and on the files' pages; an
# answer no race allows, or a page read back that is no one writer's,
# is a FAIL line. At the end every name is unlinked: the directory
# has no name left, no frame is a tmpfs's (the census of owners 14
# and 15: exactly none), and the accounted frames (free + test +
# thread units + stack cache, read quietly in m2's sense) hold every
# non-slab, non-unit tag exact and stay within the symbolic slab
# bound (SLAB_SLACK = SLAB_CLASSES empty-frame slack + BUSY_SLAB_FRAMES
# for kthread_busy, plus new thread units' slab share; PEB-1119). Since w2f four threads
# race hard and symbolic links on six names and one file too, and
# the free nodes statfs reports (nr_inodes' count, a name more for
# each hard link) are back exactly. TMPSTRESS_ONLY=1 stops the run
# after this case.
case_tmpstress() {
begin_case "$1, a tmpfs's names and pages under four threads"
fail=0
settle_max=60; deadline=70
boot "$1" "^t: stress done\|panic:" || boot_failed
settle_max=12; deadline=20
if [ "$2" = on ]; then
    expect serial "poison enabled" grep -q '^mem: poison on$' "$serial"
    expect serial "allocator selftest" grep -q '^mem: selftest ok,' "$serial"
else
    expect serial "poison disabled" sh -c "! grep -q '^mem: poison on$' '$serial'"
fi
expect serial "no answer a race does not allow" sh -c "! grep -q '^t: stress FAIL' '$serial'"
expect serial "no name left" grep -q "^t: stress names 0\$" "$serial"
expect serial "the free nodes back" grep -q "^t: stress nodes back\$" "$serial"
expect serial "no frame a tmpfs's" grep -q "^t: stress tmpfs frames 0\$" "$serial"
expect serial "the free frames back" grep -q "^t: stress frames back\$" "$serial"
expect serial "done" grep -q "^t: stress done\$" "$serial"
expect serial "no panic, exception or halt" no_fault
end_case
}
case_tmpstress "init=/bin/t_tmpstress" off
[ -n "${TMPSTRESS_ONLY:-}" ] && exit $status
case_tmpstress "poison=1 init=/bin/t_tmpstress" on

begin_case "plain boot, 4 cpus"
fail=0
boot "" "^init: done" || boot_failed
expect serial "banner"            grep -q "$banner" "$serial"
expect serial "scheduler up"      grep -q "^sched: cpu 0 idle is thread 1" "$serial"
expect serial "timer started"     grep -q "^timer: x2APIC" "$serial"
expect serial "4 cpus online"     grep -q "^smp: 4 cpus online" "$serial"
expect serial "each AP reports"   sh -c "[ \$(grep -c '^cpu [1-3]: up' '$serial') -eq 3 ]"
expect serial "each AP has idle"  sh -c "[ \$(grep -c '^sched: cpu [1-3] idle is thread' '$serial') -eq 3 ]"
expect serial "timer calibrated"  grep -q "^timer: calibrated [0-9]* counts per 10 ms against the PIT; T = 10 ms" "$serial"
expect serial "timer thread per cpu" sh -c "[ \$(grep -c '^sched: cpu [0-3] timer is thread' '$serial') -eq 4 ]"
expect serial "sleeper wakes on time" sh -c "grep -q '^sleeper: round [0-9]*, asked 50 ticks, slept 5[0-3] on cpu' '$serial'"
expect serial "sleeper keeps waking" sh -c "[ \$(grep -c '^sleeper: round' '$serial') -ge 3 ]"
# Most rounds, not one: a sleep that is a slice late every time but
# once passed the line above for four gates (PLAN.md, X12a (i): the
# woken sleeper waited for a timer thread that could not run).
expect serial "sleeper mostly on time" sh -c "[ \$((2 * \$(grep -c '^sleeper: round [0-9]*, asked 50 ticks, slept 5[0-3] on cpu' '$serial'))) -ge \$(grep -c '^sleeper: round' '$serial') ]"
# Many callouts due on one tick (PLAN.md, X12c): each round of the
# burst arms 64 on one CPU for one tick. Most rounds, not one: all 64
# ran, and the last no more than a tick after the deadline.
expect serial "a burst of callouts mostly on time" sh -c "[ \$(grep -c '^burst: round' '$serial') -ge 2 ] && [ \$((2 * \$(grep -c '^burst: round [0-9]*, 64 callouts due at one tick on cpu [0-3], 64 ran, the last [01] ticks late' '$serial'))) -ge \$(grep -c '^burst: round' '$serial') ]"
expect serial "remote wake by ipi" sh -c "grep -q '^remote: created for cpu 2, first ran on cpu [0-3], cpu 2 took [1-9][0-9]* resched ipis' '$serial'"
expect serial "threads run"       sh -c "[ \$(grep -c '^kthread [A-F]: round' '$serial') -ge $min_rounds ]"
expect serial "adaptive lock blocks and wakes" sh -c "grep -q '^kthread [A-F]: round [0-9]*, tick [0-9]*, lock [0-9]*/[1-9]' '$serial'"
expect serial "memory map read"   grep -q "^mem: [0-9]* MB usable in [0-9]* regions" "$serial"
expect serial "frames freed to the allocator" grep -q "^mem: [1-9][0-9]* frames freed to the allocator" "$serial"
# The cap on threads the boot fixed from those frames (PLAN.md, t2;
# threads/thread.h has the rule): on this machine, 128 MB, the rule's
# number passes the compile-time maximum and the cap is that.
expect serial "the cap on threads fixed from memory" grep -q "^threads: cap 1024, from [1-9][0-9]* frames free (30 a place and 128 for the kernel's own, at most 1024)\$" "$serial"
expect serial "allocators pass selftest" grep -q "^mem: selftest ok" "$serial"
expect serial "frames under contention" sh -c "grep -q '^kthread [A-F]: round [0-9]*, .* frames [1-9][0-9]*, xcalls' '$serial'"
expect serial "kernel page tables loaded" grep -q "^vm: kernel tables loaded, root [0-9a-f]*, cpu set 1" "$serial"
expect serial "stacks mapped with a guard page" grep -q "^vm: stack selftest ok, stack at ffff8080[0-9a-f]* with its guard page at ffff8080[0-9a-f]*, " "$serial"
expect serial "kva region allocates and coalesces" grep -q "^vm: region selftest ok, [1-9][0-9]* pages free in one extent" "$serial"
expect serial "cross-calls reach every cpu" grep -q "^xcall: selftest ok, 4 cpus each ran the handler once" "$serial"
# A FUSE connection against an in-kernel daemon thread (files/fuse*;
# PLAN.md, u1c): a request and its reply, replies out of order, a
# request with no reply, a sender interrupted after and before its
# request is read, an abort with senders asleep.
expect serial "fuse: a request and its reply" grep -q "^fuse selftest: a request and its reply ok$" "$serial"
expect serial "fuse: replies out of order" grep -q "^fuse selftest: replies out of order ok$" "$serial"
expect serial "fuse: a late reply is dropped" grep -q "^fuse selftest: a late reply after an interrupted sender is dropped ok$" "$serial"
expect serial "fuse: an abort with senders asleep" grep -q "^fuse selftest: an abort with senders asleep ok$" "$serial"
expect serial "fuse: the selftest whole" grep -q "^fuse selftest: PASS$" "$serial"
expect serial "mounts and unmounts beside walks" grep -q "^mount selftest: ok, [1-9][0-9]* mounts and unmounts of /etc beside [1-9][0-9]* walks on 3 threads ([1-9][0-9]* saw the directory, [1-9][0-9]* the mount, [0-9]* unmounts retried past a walker); a second mount and an unmount with a vnode held refused; the table as it was$" "$serial"
expect serial "shootdown: every cpu sees the new mapping" grep -q "^vm: shootdown selftest ok, 4 cpus saw the new mapping after the flush" "$serial"
expect serial "batch: one shootdown for a run" grep -q "^vm: batch selftest ok, 3 pages unmapped as one shootdown, 4 cpus saw the new frames" "$serial"
expect serial "a space is made, loaded and destroyed" grep -q "^vm: space selftest ok, root [0-9a-f]* loaded on cpu [0-3] and destroyed" "$serial"
expect serial "a user half is mapped, shot down and destroyed populated" grep -q "^vm: user-half selftest ok, 3 pages mapped, unmapped as one shootdown and remapped in space [0-9a-f]*, destroyed populated with 7 frames back$" "$serial"
expect serial "a narrowed page refuses the next write, a widened one takes it" grep -q "^vm: protect selftest ok, a written page narrowed to read-only refused the next write, widened to writable took one, and made executable refused one and still read$" "$serial"
expect serial "no stale translation" sh -c "! grep -q 'stale' '$serial'"
expect serial "smep and smap on" grep -q "^cpu: smep on, smap on$" "$serial"
# PCI bus 0 (devices/pci; PLAN.md, n1h): the functions of QEMU's pc
# machine that every boot has (the host bridge; the PIIX3 ISA bridge
# with its IDE and ACPI functions; the standard VGA), then the
# virtio-net device this harness adds at slot 4, its BARs and its
# MSI-X and vendor-specific (virtio) capabilities. Addresses are the
# firmware's and only shaped; sizes and offsets are the device's.
# The default e1000 at slot 3 is listed and not checked: a QEMU
# built without its user network has none.
expect serial "pci: the host bridge" grep -q "^pci: 00:00.0 8086:1237 class 06.00 header 00 irq 0 pin 0$" "$serial"
expect serial "pci: the ISA bridge, multi-function" grep -q "^pci: 00:01.0 8086:7000 class 06.01 header 80 " "$serial"
expect serial "pci: its IDE function" grep -q "^pci: 00:01.1 8086:7010 class 01.01 header 00 irq [0-9]* pin [0-9]* bar4 io [0-9a-f]*/10$" "$serial"
expect serial "pci: its ACPI function" grep -q "^pci: 00:01.3 8086:7113 class 06.80 header 00 " "$serial"
expect serial "pci: the VGA" grep -q "^pci: 00:02.0 1234:1111 class 03.00 header 00 irq [0-9]* pin [0-9]* bar0 mem32 [0-9a-f]*000000/1000000 bar2 mem32 [0-9a-f]*000/1000$" "$serial"
expect serial "pci: virtio-net, its BARs and capabilities" grep -q "^pci: 00:04.0 1af4:1000 class 02.00 header 00 irq [0-9]* pin 1 bar0 io [0-9a-f]*/20 bar1 mem32 [0-9a-f]*000/1000 bar4 mem64 [0-9a-f]*000/4000 msix 98 vendor 84 70 60 50 40$" "$serial"
expect serial "pci: bus 0 scanned" grep -q "^pci: bus 0 scanned, [6-9] functions$" "$serial"
# The virtio network device (devices/virtio; PLAN.md, n1i): the proved
# queue against a loopback device, the transport's line and the MAC,
# then the judge: an ARP reply from the user network's gateway
# checked byte for byte, a hundred exchanges with none lost, and the
# overflow of the receive queue counted when nobody reads.
expect serial "virtq: the loopback selftest, the indexes wrapped" grep -q "^virtq: selftest ok, [0-9]* buffers offered and reaped through a loopback device, the indexes wrapped, [0-9]* misuses refused$" "$serial"
expect serial "virtio-net: the modern transport, VERSION_1 and MAC accepted" grep -q "^virtio-net: 00:04.0 modern, bar4 at [0-9a-f]*, features [0-9a-f]*\.[0-9a-f]* accepted 00000001\.00000020, [0-9]* queues, sizes [0-9]* [0-9]*, notify multiplier [0-9]*$" "$serial"
expect serial "virtio-net: the MAC" grep -q "^virtio-net: mac 52:54:00:12:34:56$" "$serial"
expect serial "virtio-net: up, the interrupt routed" grep -q "^virtio-net: up, 64 receive buffers offered, 64 transmit buffers, irq [0-9]* level, vector 36, cpu [0-3], thread [0-9]*$" "$serial"
expect serial "virtio-net: the gateway's ARP reply" grep -q "^virtio-net: ARP reply, [0-9]* bytes: 10.0.2.2 is at 52:55:0a:00:02:02$" "$serial"
expect serial "virtio-net: a hundred exchanges, none lost" grep -q "^virtio-net: 100 ARP exchanges with the gateway, none lost (100 sent, 100 received, 0 other frames, 0 dropped)$" "$serial"
expect serial "virtio-net: the overflow counted" grep -q "^virtio-net: 24 requests with no reader: 16 replies kept (NET_RXQ_MAX 16), 8 dropped and counted$" "$serial"
expect serial "virtio-net: no bad length, no bad used entry" grep -q "^virtio-net: [0-9]* interrupts, 124 frames sent, [0-9]* transmit buffers returned, 116 received, 8 dropped, 0 bad lengths, 0 bad used entries, [0-9]* sends refused full$" "$serial"
expect serial "the i/o apic is mapped" grep -q "^ioapic: id [0-9]*, version [0-9a-f]*, [0-9]* lines, at ffff8080" "$serial"
# The vmtest thread routes both lines to the CPU it is on and prints
# that CPU; it is not pinned and is on cpu 1 or 2 in some boots.
expect serial "the serial interrupt thread" grep -q "^serial: receive on irq 4, vector 34, cpu [0-3], thread [0-9]*$" "$serial"
expect serial "the keyboard interrupt thread" grep -q "^keyboard: receive on irq 1, vector 35, cpu [0-3], thread [0-9]*$" "$serial"
expect serial "ring 3 runs and writes" sh -c "[ \$(grep -c '^user: hello from ring 3\$' '$serial') -eq 2 ]"
expect serial "a kernel pointer is refused" grep -q "^user: the kernel refused a kernel pointer$" "$serial"
expect serial "an unmapped pointer is refused by the fix-up" grep -q "^user: the kernel refused an unmapped pointer$" "$serial"
expect serial "exit ends a user thread" grep -q "^user: thread [0-9]* exited with status 0$" "$serial"
expect serial "a user fault kills its thread" grep -q "^user: thread [0-9]* killed by a page fault at 10000000, rip 4000[0-9a-f][0-9a-f]$" "$serial"
expect serial "the user space is evicted and destroyed" grep -q "^user: selftest ok, 2 threads ran in ring 3 in space [0-9a-f]*; one exited with status 0, one was killed by its page fault; the space was evicted and destroyed$" "$serial"
expect serial "init is pid 1 with its argv" grep -q "^init: pid 1, argc 1$" "$serial"
expect serial "fork then exec passes argv and envp" grep -q "^hello: pid 2, argc 2, argv\[1\] world, envc 1, envp\[0\] HOME=/$" "$serial"
expect serial "wait4 returns the exec'd child's status" grep -q "^init: forked child 2 exited with status 7$" "$serial"
# A thread's id comes from the pids' counter, as on Linux: 3 here.
expect serial "a thread by clone runs in the group" grep -q "^init: thread 3 says hi$" "$serial"
expect serial "vfork then exec" grep -q "^hello: pid 4, argc 1, envc 0$" "$serial"
expect serial "the vfork parent resumes and waits" grep -q "^init: vforked child 4 exited with status 7$" "$serial"
expect serial "kill ends a spinning child" grep -q "^init: spinning child 5 killed by signal 9$" "$serial"
expect serial "exit_group ends a group with a spinning thread" grep -q "^init: exit_group child 6 exited with status 5$" "$serial"
expect serial "fpu state survives switches" grep -q "^init: fpu state kept across switches in 4 processes$" "$serial"
expect serial "fpu state survives syscalls" grep -q "^init: fpu state kept across syscalls in 8 processes$" "$serial"
# writev's two pieces reach the console as two writes, and a kernel
# thread's line can land between them (one boot in twelve, 2026-11-11;
# a kthread's line, and in another boot the spawner's): the kernel
# does not make a writev to the terminal one write (HACKING.md,
# traps). Either the line whole, or its halves with any kernel line
# between; init's own check counts the bytes.
expect serial "writev gathers" sh -c "grep -q '^init: writev works\$' '$serial' || { grep -q '^init: writev .' '$serial' && grep -q '^works\$' '$serial'; }"
expect serial "item 12 calls" grep -q "^init: item 12 checks: 27 of 27 ok$" "$serial"
expect serial "no failed check" sh -c "! grep -q '^init: check failed' '$serial'"
expect serial "execve refuses a kernel pointer" grep -q "^init: exec of a kernel pointer returned -14$" "$serial"
expect serial "wait4 with no children is ECHILD" grep -q "^init: no more children: wait4 returned -10$" "$serial"
expect serial "init finishes" grep -q "^proc: pid 1 exited with status 0 and no parent$" "$serial"
expect serial "mutual cross-calls complete" sh -c "grep '^kthread.*cpu [0-9]*\$' '$serial' | tail -1 | grep -q 'xcalls [1-9][0-9]*, cpu'"
expect serial "threads exit and are reaped" sh -c "grep -q '^spawner: round [0-9]*, spawned [0-9]*, ran [1-9][0-9]*, reaped [1-9][0-9]*, cache' '$serial'"
# Complete spawner lines only: the snapshot may cut the last line short.
expect serial "the cache turns over"  sh -c "grep '^spawner: round.*cache [0-9]* free, stacks [0-9]* free\$' '$serial' | tail -1 | grep -q 'ran [1-9][0-9]*'"
# Units keep their stacks, so the free stack count falls while the unit
# cache grows and then holds: the last two rounds agree, no stack leaks.
expect serial "stacks are not leaked" sh -c "[ \$(grep '^spawner: round.*stacks [0-9]* free\$' '$serial' | tail -2 | sed 's/.*stacks \([0-9]*\) free/\1/' | uniq | wc -l) -eq 1 ]"
expect serial "on several cpus"   sh -c "[ \$(grep -o 'cpu [0-3]\$' '$serial' | sort -u | wc -l) -ge 2 ]"
expect serial "preemption happens" sh -c "grep '^kthread' '$serial' | awk '{print \$2}' | uniq | wc -l | awk '{exit !(\$1 >= 4)}'"
expect serial "no panic, exception or halt" no_fault
expect vga    "threads visible"   vga_has "kthread "
end_case

case_blkdev

# The frame descriptor (files/netdev*; PLAN.md, n1j): user/t_net.c as
# init over /dev/net0, the user network behind the device. Not in
# test/diff: the reference kernel has no such device.
begin_case "init=/bin/t_net, the frame descriptor"
fail=0
boot "init=/bin/t_net" "^t: net done" || boot_failed
expect serial "net0 opens"        grep -q "^t: net open: ok$" "$serial"
expect serial "net0 is a character device" grep -q "^t: net fstat: chr 1, rdev 10:0$" "$serial"
expect serial "a second open is refused" grep -q "^t: net second open: -1, Resource busy$" "$serial"
expect serial "the MAC and the MTU by ioctl" grep -q "^t: net mac 0 52:54:00:12:34:56, mtu 0 1500$" "$serial"
expect serial "nothing received: EAGAIN" grep -q "^t: net read with nothing received: -1, Resource temporarily unavailable$" "$serial"
expect serial "nothing received: not readable, writable" grep -q "^t: net poll with nothing received: 1, in 0, out 1$" "$serial"
expect serial "lengths refused" grep -q "^t: net write of 13 bytes: -1 Invalid argument; of 1515: -1 Message too large$" "$serial"
expect serial "fifty by poll"     grep -q "^t: net poll: 50 exchanges, 50 sent, 50 replies, 0 other$" "$serial"
expect serial "fifty by edge-triggered epoll" grep -q "^t: net epoll ET: add 0, 50 edges, 0 reported again after EAGAIN, 0 waits without one$" "$serial"
expect serial "a hundred, none lost" grep -q "^t: net 100 ARP exchanges with the gateway, none lost (100 sent, 100 replies, 0 other)$" "$serial"
expect serial "a blocking read"   grep -q "^t: net blocking read: [0-9]* bytes, reply 1$" "$serial"
expect serial "a short buffer cuts the frame" grep -q "^t: net short read: 20 bytes, the head ours; then -1, Resource temporarily unavailable$" "$serial"
expect serial "writev and readv"  grep -q "^t: net writev 42; readv [0-9]* bytes, reply 1$" "$serial"
expect serial "writev of three iovecs is one frame, readv scatters" grep -q "^t: net writev of three iovecs: 42, frames +1; readv of three small: 64 bytes, reply 1$" "$serial"
expect serial "the largest frame in two iovecs; one byte more refused" grep -q "^t: net writev of 1514 bytes in two iovecs: 1514, frames +1; of 1515: -1 Message too large, frames +0$" "$serial"
expect serial "a bad pointer after a good iovec sends nothing" grep -q "^t: net writev with a bad pointer after a good iovec: -1 Bad address; a kernel one: -1 Bad address; frames +0, replies 0$" "$serial"
expect serial "close releases it" grep -q "^t: net open after close: ok$" "$serial"
expect serial "no panic, exception or halt" no_fault
end_case

# The socket layer with no network daemon (files/sock*; PLAN.md, n2b;
# doc/netsock.md): user/t_netsock.c as init, as the stand-in daemon
# over /dev/netsock and, forked, as the client. Not in test/diff: the
# reference kernel has no /dev/netsock. The judge with netd and a
# real peer is test/netd/run.sh's.
begin_case "init=/bin/t_netsock, sockets over /dev/netsock"
fail=0
boot "init=/bin/t_netsock" "^t: netsock done" || boot_failed
expect serial "/dev/netsock is 10:230; a short read EINVAL; no socket for the daemon itself" grep -q "^d: netsock open: ok, chr 1, rdev 10:230; a small read: -1 Invalid argument; the daemon's own socket: -1 Address family not supported by protocol$" "$serial"
expect serial "INIT is the first request" grep -q "^d: netsock INIT: len 72, version 1[.]4, max_send 2040, max_recv 4080, sock 0, unique set$" "$serial"
expect serial "a socket is S_IFSOCK, writable and hung up before a connect" grep -q "^t: netsock socket: ok, S_IFSOCK 1, mode 777, events 0x14$" "$serial"
expect serial "the families not served" grep -q "^t: netsock families: AF_INET6 -1 Address family not supported by protocol; AF_NETLINK -1 Address family not supported by protocol$" "$serial"
expect serial "the types and protocols not served" grep -q "^t: netsock types: SOCK_DGRAM -1 Socket type not supported; SOCK_RAW -1 Socket type not supported; IPPROTO_MPTCP -1 Protocol not supported; a flag unknown -1 Invalid argument$" "$serial"
expect serial "SOCK_CLOEXEC and SOCK_NONBLOCK" grep -q "^t: netsock SOCK_CLOEXEC|SOCK_NONBLOCK: ok, FD_CLOEXEC 1, O_NONBLOCK 1$" "$serial"
expect serial "a read before connect is the daemon's ENOTCONN" grep -q "^t: netsock read before connect: -1 Socket not connected; a write of nothing: 0$" "$serial"
expect serial "connect's refusals" grep -q "^t: netsock connect refusals: short -1 Invalid argument; a bad pointer -1 Bad address; not a socket -1 Not a socket$" "$serial"
expect serial "a blocking connect sleeps for the notification" grep -q "^t: netsock blocking connect: 0 ok, events 0x4$" "$serial"
expect serial "a stale notification and a repeated one change nothing" grep -q "^t: netsock after a stale and a repeated notification: events 0x4$" "$serial"
expect serial "writev" grep -q "^t: netsock writev: 43 of 43$" "$serial"
expect serial "a blocking read to the peer's close, across a stale IN" grep -q "^t: netsock read to the end: 63 bytes in more than one read, sum right, then 0 ok; events 0x2005$" "$serial"
expect serial "fcntl O_NONBLOCK" grep -q "^t: netsock O_NONBLOCK by fcntl: flags 0x2 to 0x802, read at the end 0$" "$serial"
expect serial "a write cut into SENDs, a short count and an EAGAIN" grep -q "^t: netsock write of 5000 across a short count and an EAGAIN: 5000, sum sent 639163$" "$serial"
expect serial "dup, epoll, ioctl ENOTTY, lseek ESPIPE" grep -q "^t: netsock dup ok; epoll add 0, wait 1, events 0x5, data 7; ioctl -1 Not a tty; lseek -1 Invalid seek$" "$serial"
expect serial "a refused connect, by SO_ERROR" grep -q "^t: netsock a refused connect: -1 Connection refused, events 0x1d$" "$serial"
expect serial "a non-blocking connect: EINPROGRESS, then POLLOUT" grep -q "^t: netsock non-blocking connect: -1 Operation in progress; poll 1, revents 0x4$" "$serial"
expect serial "one open at a time" grep -q "^t: netsock a second open: -1 Resource busy$" "$serial"
expect serial "close" grep -q "^t: netsock close: 0 0 0 0, then read -1 Bad file descriptor$" "$serial"
expect serial "the daemon saw each call, and a CLOSE a socket" grep -q "^d: netsock good: INIT 1, SOCKET 4, CONNECT 3, GETSOCKOPT 2, SEND 6, RECV [0-9]*, CLOSE 4, other 0; client exit 0$" "$serial"
expect serial "the peer got the bytes; the stale notifications were taken and ignored" grep -q "^d: netsock good: the peer got 5043 bytes, sum 639163; stale taken; the same again taken;$" "$serial"
expect serial "a short SO_ERROR is EIO" grep -q "^t: netsock bad: connect with a short SO_ERROR: -1 I/O error$" "$serial"
expect serial "bad notifications changed nothing but the one taken" grep -q "^t: netsock bad: connect answered at once: 0, events 0x5$" "$serial"
expect serial "a reply too long is EIO, the next is delivered" grep -q "^t: netsock bad: read of a reply too long: -1 I/O error; the next: 3 abc$" "$serial"
expect serial "counts out of range and short replies are EIO" grep -q "^t: netsock bad: write with count 0: -1 I/O error; count over: -1 I/O error; a short reply: -1 I/O error; an error with a body: -1 I/O error$" "$serial"
expect serial "the bad writes' answers" grep -q "^d: netsock bad writes: init major 2 Protocol error; init taken; init again Invalid argument; notify code 9 Invalid argument; unique + 1000448 No such file or directory; unique + 64 No such file or directory; error -5000 Invalid argument; len 99 Invalid argument; eight bytes Invalid argument; the reply twice No such file or directory;$" "$serial"
expect serial "the bad notifications' answers" grep -q "^d: netsock bad notifications: for id 12345 No such file or directory; for id 5 No such file or directory; for a closed socket No such file or directory; mask 2 Invalid argument; seq 0 Invalid argument; seq 2^47 Invalid argument; 20 bytes Invalid argument; seq 40 taken; seq 39 after it taken; a reply longer than asked Invalid argument; an error with a body Invalid argument;$" "$serial"
expect serial "a fatal signal ends a wait on the word" grep -q "^t: netsock silent: connect 0; a reader killed in its sleep: signal 9$" "$serial"
expect serial "the daemon's exit ends a held connect" grep -q "^t: netsock silent: the connect the daemon held: -1 Connection reset by peer; close 0$" "$serial"
expect serial "and wakes a reader; the socket is dead for good" grep -q "^t: netsock silent: read when the daemon exits: -1 Connection reset by peer; write -1 Connection reset by peer; events 0x1d; socket -1 Address family not supported by protocol; close 0$" "$serial"
expect serial "frames and descriptors back after the rounds again" grep -q "^t: netsock the rounds again: frames free as before (0), the lowest descriptor as before$" "$serial"
expect serial "no panic, exception or halt" no_fault
end_case

# /dev/fuse and a FUSE connection (files/fuse*; PLAN.md, u1c, u1d):
# user/t_fusedev.c as init and as the daemon, its descriptor mounted
# on /mnt by mount(2), the kernel's requests sent by the boot test's
# ioctl ("fusetest") after INIT. Linux lacks this test ioctl.
# user/t_fusedir.c compares the clone cases on both kernels.
begin_case "init=/bin/t_fusedev fusetest, /dev/fuse"
fail=0
boot "init=/bin/t_fusedev fusetest" "^t: fuse done" || boot_failed
expect serial "/dev/fuse opens"   grep -q "^t: fuse open: ok$" "$serial"
expect serial "it is 10:229"      grep -q "^t: fuse fstat: chr 1, rdev 10:229$" "$serial"
expect serial "EPERM before the mount" grep -q "^t: fuse before the mount: read -1, Operation not permitted; write -1, Operation not permitted$" "$serial"
expect serial "POLLERR before the mount" grep -q "^t: fuse poll before the mount: 1, in 0, out 0, err 1$" "$serial"
expect serial "invalid clone fd"  grep -q "^t: fuse clone ioctl: -1, Invalid argument$" "$serial"
expect serial "the mount"         grep -q "^t: fuse mount: 0$" "$serial"
expect serial "the mount's INIT, answered" grep -q "^t: fuse INIT: 56 bytes, opcode 26, node 0, version 7.31, readahead 4096, flags 0; its reply: 80$" "$serial"
expect serial "a buffer under 8192: EINVAL" grep -q "^t: fuse read into 8191 bytes: -1, Invalid argument$" "$serial"
expect serial "nothing queued: EAGAIN" grep -q "^t: fuse non-blocking read with nothing queued: -1, Resource temporarily unavailable$" "$serial"
expect serial "nothing queued: writable only" grep -q "^t: fuse poll with nothing queued: 1, in 0, out 1, err 0$" "$serial"
expect serial "an unknown id: ENOENT" grep -q "^t: fuse reply with an unknown id: -1, No such file or directory$" "$serial"
expect serial "malformed replies: EINVAL" grep -q "^t: fuse reply of 15 bytes: -1, Invalid argument; with a wrong length: -1, Invalid argument; error 1: -1, Invalid argument; error -512: -1, Invalid argument; id 0: -1, Invalid argument$" "$serial"
expect serial "a request queued: readable" grep -q "^t: fuse a request sent: 0; poll 1, in 1, out 1$" "$serial"
expect serial "a request read whole" grep -q "^t: fuse read: 50 bytes, len 50, opcode 0x7001, node 7, unique not 0, uid 0, the bytes ours$" "$serial"
expect serial "answered once"     grep -q "^t: fuse reply: 26; again: -1, No such file or directory$" "$serial"
expect serial "readv and writev"  grep -q "^t: fuse readv: 50 bytes, len 50, a new unique 1; writev: 26$" "$serial"
expect serial "readv's room is its iovecs' sum" grep -q "^t: fuse readv into 8191 bytes: -1, Invalid argument$" "$serial"
expect serial "an error; an error with a body" grep -q "^t: fuse reply of an error: 16; of an error with a body: -1, Invalid argument$" "$serial"
expect serial "a reply too long"  grep -q "^t: fuse reply longer than the sender's buffer: -1, Invalid argument$" "$serial"
expect serial "the largest reply by writev; one byte more; a bad iovec" grep -q "^t: fuse writev of 4113 bytes: -1, Invalid argument; with a bad second iovec: -1, Bad address; of 4112 in three: 4112$" "$serial"
expect serial "the largest reply delivered exact" grep -q "^fuse selftest: user answered: error 0, 4096 bytes, the page exact$" "$serial"
expect serial "the close"         grep -q "^t: fuse a request read and left: 50 bytes; close: 0$" "$serial"
expect serial "the unmount after" grep -q "^t: fuse umount2 after the close: 0$" "$serial"
expect serial "two echoes"        sh -c "[ \$(grep -c '^fuse selftest: user answered: error 0, 10 bytes, echo ok\$' '$serial') -eq 2 ]"
expect serial "the daemon's error" grep -q "^fuse selftest: user answered: error 2$" "$serial"
expect serial "a malformed reply is EIO to its sender" sh -c "[ \$(grep -c '^fuse selftest: user answered: error 5\$' '$serial') -eq 2 ]"
expect serial "ENOTCONN at the close" grep -q "^fuse selftest: user answered: error 107$" "$serial"
expect serial "the kernel's selftest" grep -q "^fuse selftest: PASS$" "$serial"
expect serial "no panic, exception or halt" no_fault
end_case

# Every frame held by user programs while the boot exercise runs
# (PLAN.md, m4): user/t_hold.c as init, the exercise's reports kept on
# ("reports"). Its holders take every frame and keep taking what comes
# back for two seconds; the busy threads' rounds must find nothing at
# least once and be skipped, new processes asked for meanwhile are
# made or refused, and after the holders exit the exercise's lines
# keep coming and a later program runs. Not in test/diff: Linux meets
# it with its OOM killer.
begin_case "init=/bin/t_hold reports, every frame held"
fail=0
settle_max=40; deadline=50
boot "init=/bin/t_hold reports" "^t: hold done\|panic:" || boot_failed
settle_max=12; deadline=20
expect serial "every frame taken" grep -q "^t: hold exhausted: [1-9][0-9]* holders, [0-9]* pages mapped, [0-9]* epolls, out 1, after [0-9]* ms$" "$serial"
expect serial "an exercise round found nothing and was skipped" grep -q "^kthread [A-F]: round [0-9]* found no \(frame\|object\); a short round is skipped, reported this once$" "$serial"
expect serial "new processes made or refused at the top" grep -q "^t: hold at the top: [0-9]* new processes made, [0-9]* refused (EAGAIN [0-9]*, ENOMEM [0-9]*, other 0)$" "$serial"
expect serial "every holder exited" sh -c "grep '^t: hold released: ' '$serial' | awk '{ok = \$4 == \$6 && \$4 > 0} END {exit !ok}'"
expect serial "the exercise's rounds after" sh -c "sed -n '/^t: hold released: /,\$p' '$serial' | grep -c '^kthread [A-F]: round [0-9]*, tick' | awk '{exit !(\$1 >= 3)}'"
expect serial "the spawner's rounds after" sh -c "sed -n '/^t: hold released: /,\$p' '$serial' | grep -q '^spawner: round [0-9]*, spawned'"
expect serial "a later program runs" grep -q "^t: hold later program: ran, exit 7$" "$serial"
expect serial "done"              grep -q "^t: hold done after [0-9]* ms$" "$serial"
expect serial "no panic, exception or halt" no_fault
end_case

begin_case "storm (a storm of wakes onto one CPU's wake list)"
# PLAN.md, X12b: with "storm" on the command line each round 48
# parked threads are pushed onto cpu 0's wake list while it is masked,
# and its drain takes them a batch a pass (DRAIN_BATCH, scheduler/
# wakelist.h), the drain's own reschedule interrupt between passes.
# A storm formed when all 48 were pushed before the unmask, and only
# those rounds are judged: a busy host can keep the waker from
# pushing in time, and that is not the kernel's. Of every storm that
# formed: all 48 ran (the round waits for them, so no wake was lost,
# however long they stood behind other work), and cpu 0 took at least
# two reschedule interrupts, the storm's and one the drain sent
# itself. No time is judged: the microseconds in the line are of the
# machine. A drain that never asks for another pass takes one
# interrupt a storm and fails the line; a drain that drops its
# remainder fails "48 ran". The case waits for three storms. It is a
# case of its own because the storm's threads slow init's exercise,
# which it does not wait for.
fail=0
settle_max=40; deadline=50
boot "storm" "^storm: round .* [3-9] storms formed\|panic:" || boot_failed
settle_max=12; deadline=20
expect serial "banner"           grep -q "$banner" "$serial"
expect serial "three storms formed" sh -c "[ \$(grep -c '^storm: round [0-9]*, 48 of 48 wakes pushed' '$serial') -ge 3 ]"
expect serial "every storm that formed ran whole and its drain re-armed" sh -c "[ \$(grep -c '^storm: round [0-9]*, 48 of 48 wakes pushed onto cpu [0-3] masked [0-9]* us, 48 ran, the last [0-9]* us after the unmask, \([2-9]\|[1-9][0-9][0-9]*\) resched ipis' '$serial') -eq \$(grep -c '^storm: round [0-9]*, 48 of 48 wakes pushed' '$serial') ]"
expect serial "no panic, exception or halt" no_fault
end_case

case_requeue

begin_case "selftest=inversion (a waiter's level lent to the holder of its lock)"
# The judge of priority lending (arch/x86_64/boot/start.c,
# "selftest=inversion"; Linear PEB-1099, the fault of PEB-1157). A
# thread of level 2 holds an adaptive lock with work to do under it;
# three threads of level 1 yield for ever on each CPU, so that no
# pick gives the holder a CPU; a thread of level 1 then asks for the
# lock. Only lending the waiter's level to the holder lets it finish
# and release: with lending off the line said the waiter did NOT
# have the lock, in 22 boots of 22 (PEB-1157). The case's own line
# is VOID, and fails here, if the holder had released before the
# waiter asked or a CPU was seen with fewer than two yielders: where
# the yielders are placed is measured, no theorem. What a pass
# shows: this lock, these threads, this boot. It is no bound on the
# wait and says nothing of a chain of two locks.
fail=0
settle_max=40; deadline=50
boot "selftest=inversion" "^inversion: " || boot_failed
settle_max=12; deadline=20
expect serial "banner"           grep -q "$banner" "$serial"
expect serial "the judge's line is a verdict, not VOID" sh -c "grep -q '^inversion: ' '$serial' && ! grep -q '^inversion: .*VOID' '$serial'"
expect serial "the waiter has the lock within the bound" grep -q "^inversion: a level-2 holder with work under an adaptive lock, 12 level-1 yielders on 4 cpus (fewest seen on cpus 0 to 3: [23] [23] [23] [23]), a level-1 waiter: the waiter has the lock in [0-9]* ticks of 600 ([1-9][0-9]* yields)$" "$serial"
expect serial "no panic, exception or halt" no_fault
end_case

begin_case "selftest=stale (a borrower whose loan was taken back is queued again at its own level)"
# The judge of Linear PEB-1169 (arch/x86_64/boot/start.c,
# "selftest=stale"). A level-2 thread pinned to another CPU, lent
# level 0 by hand and running at it, a level-1 yielder pinned there
# behind it; the loan is taken back from another CPU, which reaches
# no queue, the borrower being on none. The tick must judge the
# runner by its level now: the borrower is queued again at its own
# level within the case's bound, and no tick on that CPU counts in
# kept_ticks meanwhile. Before the mend the tick judged by the level
# the thread was last queued at and the borrower ran on: 22 boots
# of 24.
# WHAT A PASS SHOWS, AND DOES NOT. The state is made by hand, as the
# requeue case makes its loans: the case shows the tick's judgement,
# not the lock's own path to the state (a barger and a blocker in a
# releaser's window, scheduler/INVARIANTS.md). And it can pass on a
# kernel with the fault: any wake landing on that CPU inside the
# borrower's slice asks for a pass, which queues it again by luck
# (2 boots of 24 so). It cannot fail on a kernel without it. VOID
# (the borrower was not running at the lent level when the loan was
# taken back, or no maker ran on another CPU than the judge's) fails
# here.
# TWO FORMS, since sched_relevel looks at the CPU of a thread it
# finds on no queue (sched_mark_runner; PEB-1169's (b)). This one,
# the kernel as it boots: the taking back is followed by that look,
# and the judge is of THE LOOK: it sent exactly one reschedule
# interrupt, and the borrower was queued again before its CPU's
# second tick (0 or 1 ticks: the interrupt and a tick can cross),
# no tick kept. It does not judge the tick's rule: the next case
# does, with the look turned off. What this one does not show: that
# the look finds a runner the lock's own path leaves (the state is
# made by hand), or anything of its reads when they are stale.
fail=0
settle_max=40; deadline=50
boot "selftest=stale" "^stale: \|panic:" || boot_failed
settle_max=12; deadline=20
expect serial "banner"           grep -q "$banner" "$serial"
expect serial "the judge's line is a verdict, not VOID" sh -c "grep -q '^stale: ' '$serial' && ! grep -q '^stale: .*VOID' '$serial'"
expect serial "the look sent one interrupt and the borrower was queued again before a second tick" grep -q "^stale: a level-2 borrower pinned on cpu [0-3], lent level 0 and running at it, a level-1 yielder pinned there; the loan taken back by another thread: the borrower was queued again at its own level ([01] ticks of 20 at the lent level after it; the cpu's kept ticks 0 more; the borrower's qlv 2, its level by its counts 2; .*; the look on, 1 sent)" "$serial"
expect serial "no panic, exception or halt" no_fault
end_case

begin_case "selftest=stale nolook (the tick alone judges the runner by its level now)"
# The same state with the look turned off ("nolook" sets
# sched_look_off, which sched_mark_runner reads first; no other
# boot sets it): the judge of THE TICK'S RULE, PEB-1169's (a), as
# the case was before the look existed. The look sends nothing; the
# borrower is queued again within the bound by the tick that finds
# a better level than its level now queued, and no tick counts in
# kept_ticks. As above it can pass on a kernel with the tick's
# fault (a wake's pass by luck) and cannot fail on one without it.
fail=0
settle_max=40; deadline=50
boot "selftest=stale nolook" "^stale: \|panic:" || boot_failed
settle_max=12; deadline=20
expect serial "banner"           grep -q "$banner" "$serial"
expect serial "the judge's line is a verdict, not VOID" sh -c "grep -q '^stale: ' '$serial' && ! grep -q '^stale: .*VOID' '$serial'"
expect serial "with no look, the tick queued the borrower again at its own level and kept none" grep -q "^stale: a level-2 borrower pinned on cpu [0-3], lent level 0 and running at it, a level-1 yielder pinned there; the loan taken back by another thread: the borrower was queued again at its own level ([0-9]* ticks of 20 at the lent level after it; the cpu's kept ticks 0 more; the borrower's qlv 2, its level by its counts 2; .*; the look off, 0 sent)" "$serial"
expect serial "no panic, exception or halt" no_fault
end_case

begin_case "selftest=wakepass (a pass a wake enters takes no worse level than the thread running)"
# The judge of the pick limited by level (Linear PEB-726;
# arch/x86_64/boot/start.c, "selftest=wakepass"). On another CPU
# than the judge's, all pinned: a level-1 thread that computes and
# never yields, a level-2 thread computing behind it, and twelve
# level-2 threads parked. The judge wakes the parked ones from its
# own CPU, three ticks apart: each wake is a push and a reschedule
# interrupt, so each enters a pass on the runner's CPU by its drain,
# the runner the thread the pass would take the CPU from. No level-2
# thread may run. Before the limited pick the pass picked before the
# runner was queued again and took the level-2 head: the case FAILED
# on the kernel of 2026-12-11 (ae12022), every boot. VOID (the wakes
# did not all enter passes beside a running runner) fails here.
fail=0
settle_max=40; deadline=50
boot "selftest=wakepass" "^wakepass: \|panic:" || boot_failed
settle_max=12; deadline=20
expect serial "banner"           grep -q "$banner" "$serial"
expect serial "the judge's line is a verdict, not VOID" sh -c "grep -q '^wakepass: ' '$serial' && ! grep -q '^wakepass: .*VOID' '$serial'"
expect serial "twelve wakes entered passes and no worse-level thread ran" grep -q "^wakepass: a level-1 runner pinned on cpu [0-3], .*: no worse-level thread ran (12 parked, 12 pushed, [0-9]* reschedule interrupts taken there, 12 drained; the level-2 thread's turns 0 more, 0 woken threads ran; 0 of 36 looks found a thread of a worse level or the idle thread current, [0-9]* another thread of the runner's level or a better one; the cpu's passes to a worse level 0 more; " "$serial"
expect serial "no panic, exception or halt" no_fault
end_case
[ -n "${WAKEPASS_ONLY:-}" ] && finish

begin_case "lendback (the requeue's count of loans taken back, on the locks' own loans)"
# Linear PEB-1099, S6. The requeue counts, under the queue's lock,
# each move of a queued thread to a worse level, a loan taken back,
# per stay on a run queue (threads/thread.h, qback), and panics past
# LEND_BACK_MAX (scheduler/runqueue.h; 1 since 2026-12-09, the
# owner's figure). "lendback" starts the reporter: a line when
# the largest count of any ENDED stay rises (a thread still queued
# when the line is printed is not in it). Two boots whose loans are
# the adaptive locks' own: user/t_storm.c, which contends them from
# many processes, and the default init. THE CHECK: no panic, which a
# second loan taken back in one stay now is, and the last figure of
# each at most 1. FOR THE LOCK THE KERNEL RUNS, 1 IS A MEASUREMENT
# WITH A MARGIN OF ONE AND NO BOUND: 0 was the figure in 22 boots of
# 22 when the case was written; the theorem is the hand-off lock's
# (concurrency/gatelock2_waive.lean, backs_once). The requeue case's
# loans are made by hand, not by any lock, and reach thousands in a
# stay (PEB-1143's shape): its boot is set apart from the limit and
# its figure is not checked.
fail=0
settle_max=100; deadline=110
boot "lendback init=/bin/t_storm" "^t: done\|panic:" || boot_failed
settle_max=12; deadline=20
expect serial "banner"           grep -q "$banner" "$serial"
expect serial "the storm ended"  grep -q "^t: done" "$serial"
expect serial "the reporter's line" grep -q "^lendback: the most loans taken back from one thread in one stay on a run queue, of the stays ended so far: [0-9]*" "$serial"
expect serial "under the storm, at most 1 in one ended stay (the kernel's limit): $(lendback_last)" lendback_le1
expect serial "no panic, exception or halt" no_fault
end_case

begin_case "lendback, the default init (the same count, the same margin)"
fail=0
boot "lendback" "^hello\|panic:" || boot_failed
expect serial "banner"           grep -q "$banner" "$serial"
expect serial "the reporter's line, default init" grep -q "^lendback: the most loans taken back from one thread in one stay on a run queue, of the stays ended so far: [0-9]*" "$serial"
expect serial "default init, at most 1 in one ended stay (the kernel's limit): $(lendback_last)" lendback_le1
expect serial "no panic, exception or halt" no_fault
end_case

begin_case "selftest=div0"
fail=0
boot "selftest=div0" || boot_failed
expect serial "banner"           grep -q "$banner" "$serial"
expect serial "divide attempted" grep -q "selftest: dividing by zero" "$serial"
expect serial "#DE reported"     grep -q "panic: exception 0 (#DE divide error)" "$serial"
expect serial "frame printed"    grep -q "^rip=ffffffff80[0-9a-f]* cs=0008 rflags=" "$serial"
expect serial "all registers"    grep -q "^r13=.* r14=.* r15=" "$serial"
expect serial "halted in panic"  grep -q "panic: unhandled exception" "$serial"
expect serial "did not return"   sh -c "! grep -q 'selftest: FAILED' '$serial'"
expect vga    "banner"           vga_has "$banner"
expect vga    "panic visible"    vga_has "panic: exception 0"
end_case

begin_case "selftest=stop (panic stops the other cpus)"
fail=0
boot "selftest=stop" || boot_failed
expect serial "4 cpus online"    grep -q "^smp: 4 cpus online" "$serial"
expect serial "threads ran first" sh -c "grep -q '^kthread [A-F]: round' '$serial'"
# The panic's text may land mid-line, after the start of a line another
# CPU was printing when the stop IPI halted it.
expect serial "panic from a thread" grep -q "panic: selftest: stopping every cpu from cpu [0-3]" "$serial"
# After the panic line at most one more line may appear: a line another
# CPU had begun when the stop IPI halted it. Nothing starts after that.
expect serial "other cpus stopped" sh -c "[ \$(sed -n '/panic: selftest: stopping/,\$p' '$serial' | wc -l) -le 2 ]"
end_case

begin_case "selftest=overrun (a stack overrun hits the guard page)"
fail=0
boot "selftest=overrun" || boot_failed
expect serial "overrun attempted"  grep -q "^selftest: overrunning the stack of vmtest on cpu" "$serial"
expect serial "#DF on the reserved stack" grep -q "panic: exception 8 (#DF double fault)" "$serial"
expect serial "rsp in the guard page" grep -q "^rsp=ffff8080[0-9a-f]* ss=" "$serial"
expect serial "halted in panic"    grep -q "panic: unhandled exception" "$serial"
expect serial "did not return"     sh -c "! grep -q 'selftest: FAILED' '$serial'"
end_case

# The emitted space_protect and space_unmap_run on an entry that names
# no frame (PLAN.md, x-space-entry-kinds, piece (a)): kernel code makes
# an untouched page in a scratch space and calls the function, which
# must panic by its name and the entry's kind. A kernel that goes on
# prints what the call left ("selftest: FAILED": a frame that is
# nobody's mapped for the user, or handed back to be dropped).
begin_case "selftest=untouched-protect (the emitted space_protect panics on an untouched entry)"
fail=0
boot "selftest=untouched-protect" "panic:\|selftest: FAILED" || boot_failed
expect serial "an untouched entry made" grep -q "^selftest: page 400000 of a scratch space is untouched, its entry 1800 names no frame$" "$serial"
expect serial "space_protect called on it" grep -q "^selftest: calling space_protect on it$" "$serial"
expect serial "the emitted function's panic, by kind" grep -q "panic: space_protect: page is untouched, its entry names no frame" "$serial"
expect serial "did not return"    sh -c "! grep -q 'selftest: FAILED' '$serial'"
end_case

begin_case "selftest=untouched-unmap (the emitted space_unmap_run panics on an untouched entry)"
fail=0
boot "selftest=untouched-unmap" "panic:\|selftest: FAILED" || boot_failed
expect serial "an untouched entry made" grep -q "^selftest: page 400000 of a scratch space is untouched, its entry 1800 names no frame$" "$serial"
expect serial "space_unmap_run called on it" grep -q "^selftest: calling space_unmap_run on it$" "$serial"
expect serial "the emitted function's panic, by kind" grep -q "panic: space_unmap_run: page is untouched, its entry names no frame" "$serial"
expect serial "did not return"    sh -c "! grep -q 'selftest: FAILED' '$serial'"
end_case

# PEB-1172: an unregistered external vector delivered through the local
# APIC (self-IPI on vector 40, class 2, after all eight registered
# handlers are installed and all four CPUs are online with interrupts
# unmasked) must stop the other CPUs, dump the vector, CPU and frame,
# and panic without returning.
# Does show: a real APIC-delivered external interrupt on an unregistered
# class-2 vector takes intr_dispatch's stray-vector panic arm, stops the
# other CPUs, prints vector, CPU and frame, halts in panic and never
# returns (on the unmended kernel it prints "unexpected interrupt:
# vector 40", returns without EOI and prints "selftest: FAILED").
# Does not show: hardware ISR-silencing on the mended kernel (which
# halts instead of returning), the other 215 unregistered vectors,
# I/O APIC / MSI stray sources, hardware-raised spurious 0xFF, or
# real-silicon APIC behaviour when run under TCG.
begin_case "selftest=stray (an unregistered external vector panics)"
fail=0
boot "selftest=stray" "panic: unexpected interrupt\|selftest: FAILED" || boot_failed
expect serial "banner"           grep -q "$banner" "$serial"
expect serial "4 cpus online"    grep -q "^smp: 4 cpus online" "$serial"
expect serial "stray vector sent" grep -q "^selftest: sending unregistered vector 40 via self-IPI$" "$serial"
expect serial "vector and cpu reported" grep -q "panic: unexpected interrupt: vector 40 on cpu [0-3]" "$serial"
expect serial "frame printed"    grep -q "^rip=ffffffff80[0-9a-f]* cs=0008 rflags=" "$serial"
expect serial "all registers"    grep -q "^r13=.* r14=.* r15=" "$serial"
expect serial "halted in panic"  grep -q "panic: unexpected interrupt$" "$serial"
expect serial "other cpus stopped" sh -c "[ \$(sed -n '/panic: unexpected interrupt\$/,\$p' '$serial' | wc -l) -le 2 ]"
expect serial "did not return"   sh -c "! grep -q 'selftest: FAILED' '$serial'"
expect vga    "panic visible"    vga_has "panic: unexpected interrupt"
end_case

begin_case "selftest=kbd (the scan-code decoder)"
fail=0
boot "selftest=kbd" || boot_failed
expect serial "decoder translates" grep -q '^kbd: decoded "HI!1 A" caps 1$' "$serial"
# the extended keys and the keypad, ESC shown as ^[ and newline as ^J
expect serial "extended keys send the console's sequences" grep -qxF \
    'kbd: extended "^[[A^[[B^[[C^[[D^[[1~^[[2~^[[3~^[[4~^[[5~^[[6~^J/Aa^[[1~^[[A^[[5~^[[D^[[C^[[4~^[[B^[[6~^[[2~^[[3~*-+"' "$serial"
expect serial "no panic, exception or halt" no_fault
end_case

begin_case "keyboard (keys typed at the shell reach it over IRQ 1)"
fail=0
# type "echo kbd ok" and Enter; the shell runs it, the output lands on
# the serial console and the text-mode display.
boot_keys "init=/bin/sh" e c h o spc k b d spc o k ret || boot_failed
deadline=30
expect serial "the shell ran the typed command" grep -q "^kbd ok$" "$serial"
expect serial "the keys were echoed" grep -q "echo kbd ok" "$serial"
expect vga    "the display shows the output" vga_has "kbd ok"
expect serial "no panic, exception or halt" no_fault
deadline=20
end_case

# rt_sigreturn with reserved MXCSR bits (PEB-1135): on real hardware
# (KVM) Linux 6.12 relies on XRSTOR/FXRSTOR64 raising #GP (caught by
# EX_TYPE_FAULT_MCE_SAFE in restore_fpregs_from_user) to kill the child
# with SIGSEGV, which test/diff/run.sh compares directly on
# "t: fp_mxcsr signal 11". Under TCG, QEMU's cpu_set_mxcsr never faults
# on reserved MXCSR bits, so Linux lets the child exit 42 and t_sigret
# emits a "note: " line instead of "t: "; Punix checks MXCSR_MASK in
# copy_in_fpu and kills it with SIGSEGV on both. This case holds Punix
# to SIGSEGV in the TCG gate as well as under KVM.
begin_case "init=/bin/t_sigret, hostile rt_sigreturn and reserved MXCSR"
fail=0
boot "init=/bin/t_sigret" "^t: done\|panic:" || boot_failed
expect serial "reserved MXCSR killed with SIGSEGV" grep -Eq "^(t|note): fp_mxcsr signal 11( |$)" "$serial"
expect serial "done" grep -q "^t: done$" "$serial"
expect serial "no panic, exception or halt" no_fault
end_case

finish
