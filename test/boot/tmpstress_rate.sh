#!/bin/sh
# Copyright 2026 Pebblebed Management Company, LLC.
# Measure user/t_tmpstress frame accounting across N boots (PEB-1119),
# in the manner of test/boot/requeue_rate.sh and test/boot/cut_rate.sh.
#
# Usage:
#   [PUNIX_ACCEL=tcg|kvm] test/boot/tmpstress_rate.sh \
#       [--rounds R] [--load L] [--settle S] KERNEL COUNT OUTDIR
#   test/boot/tmpstress_rate.sh --summarize OUTDIR
#
# Options:
#   --rounds R   Rounds of the stress body per boot (default: 1).
#                When R > 1, builds OUTDIR/initramfs.cpio with a link
#                bin/t_tmpstress_R -> bin/t_tmpstress and boots
#                init=/bin/t_tmpstress_R.
#   --load L     Host load: L unpinned sh busy-loop processes
#                (`while :; do :; done`) running beside QEMU (default: 0).
#   --settle S   Seconds to wait for `t: stress done` (default: 60*R;
#                hard QEMU timeout is settle + 20s with -k 5s).
#   PUNIX_ACCEL  tcg (default) or kvm, via tools/accel.sh.
#
# Cleanup on exit (normal, INT, TERM):
#   Kills any active QEMU (`timeout -k 5` child), monitor feeder subshell,
#   and all L host load worker processes started by this script, and prints
#   on stderr what it killed.
#
# Not part of the gate.
set -u

script_dir=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$script_dir/../.." && pwd)

rounds=1
load=0
settle_override=
summarize_dir=

while [ $# -gt 0 ]; do
    case "$1" in
    --rounds)
        rounds=$2; shift 2 ;;
    --load)
        load=$2; shift 2 ;;
    --settle)
        settle_override=$2; shift 2 ;;
    --summarize)
        summarize_dir=$2; shift 2 ;;
    -h|--help)
        sed -n '2,26p' "$0" | sed 's/^# \{0,1\}//'
        exit 0 ;;
    --)
        shift; break ;;
    -*)
        echo "tmpstress_rate.sh: unknown option: $1" >&2
        exit 2 ;;
    *)
        break ;;
    esac
done

summarize() {
    python3 -I - "$1" "${2:-}" "${3:-}" "${4:-}" <<'PY'
import os
import re
import sys
from collections import Counter

outdir = sys.argv[1]
meta_accel = sys.argv[2]
meta_load = sys.argv[3]
meta_rounds = sys.argv[4]

KSTACK_PAGES = 4
THREAD_UNIT_FRAMES = KSTACK_PAGES + 2
SLAB_CLASSES = 8
BUSY_SLAB_FRAMES = 1
SLAB_SLACK = SLAB_CLASSES + BUSY_SLAB_FRAMES
THREADS_PER_FRAME = 4
TURNSTILES_PER_FRAME = 32
SENDERS_PER_FRAME = 8

KFAULT_RE = re.compile(r"panic:|unhandled|halt")
CENSUS_RE = re.compile(
    r"^m: stress (r\d+) (before|after|quiet) tries=(-?\d+) (ok|NOT QUIET|NOT_QUIET) w ([\d ]+)$"
)
FRAMES_LOST_RE = re.compile(r"^t: stress frames lost (-?\d+)$")
TMPFS_FRAMES_RE = re.compile(r"^t: stress tmpfs frames (-?\d+)$")
NODES_LOST_RE = re.compile(r"^t: stress nodes lost (-?\d+)$")

def accounted(w):
    return w[0] + w[3] + THREAD_UNIT_FRAMES * w[8] + KSTACK_PAGES * w[16]

def compute_delta(a, b):
    qfree_a = a[0] + a[3]
    qfree_b = b[0] + b[3]
    dfree = qfree_b - qfree_a
    quiet_lost = -dfree
    dkstack = b[5] - a[5]
    dexec = b[7] - a[7]
    dfpu = b[8] - a[8]
    dunit = dkstack + dexec + dfpu
    dslab = b[2] - a[2]
    dtmpfs = (b[14] - a[14]) + (b[15] - a[15])
    duser = b[6] - a[6]
    dpt = b[4] - a[4]
    dother = sum(b[t] - a[t] for t in (1, 9, 10, 11, 12, 13))
    dw16 = b[16] - a[16]
    dw17 = b[17] - a[17]
    acct_lost = accounted(a) - accounted(b)
    k = max(0, dfpu)
    unit_slab = (k + THREADS_PER_FRAME - 1) // THREADS_PER_FRAME + (
        (k + TURNSTILES_PER_FRAME - 1) // TURNSTILES_PER_FRAME if k > 0 else 0
    )
    unit_slab += (k + SENDERS_PER_FRAME - 1) // SENDERS_PER_FRAME
    if k == 0:
        unit_slab = 0
    bad_tag = -1
    for t in range(1, 16):
        if t in (2, 3, 5, 7, 8):
            continue
        if b[t] != a[t]:
            bad_tag = t
            break
    if bad_tag < 0 and b[8] < a[8]:
        bad_tag = 8
    if bad_tag < 0 and (a[7] != a[8] or b[7] != b[8]):
        bad_tag = 7
    if bad_tag < 0 and (
        a[5] != KSTACK_PAGES * (a[8] + a[16]) or b[5] != KSTACK_PAGES * (b[8] + b[16])
    ):
        bad_tag = 5
    verdict_ok = (bad_tag < 0) and (-SLAB_SLACK <= acct_lost <= SLAB_SLACK + unit_slab)
    res_total = max(0, quiet_lost - dunit - unit_slab - SLAB_SLACK)
    res_nonslab = quiet_lost - dunit - dslab
    slab_excess = max(0, dslab - unit_slab - SLAB_SLACK)
    return {
        "quiet_lost": quiet_lost,
        "dfree": dfree,
        "acct_lost": acct_lost,
        "acct_over_unit": acct_lost - unit_slab,
        "dunit": dunit,
        "dkstack": dkstack,
        "dexec": dexec,
        "dfpu": dfpu,
        "dslab": dslab,
        "dtmpfs": dtmpfs,
        "duser": duser,
        "dpt": dpt,
        "dother": dother,
        "dw16": dw16,
        "dw17": dw17,
        "res_total": res_total,
        "res_nonslab": res_nonslab,
        "slab_excess": slab_excess,
        "verdict_ok": verdict_ok,
        "bad_tag": bad_tag,
    }

boot_dirs = []
for name in os.listdir(outdir):
    if name.isdigit() and os.path.isdir(os.path.join(outdir, name)):
        boot_dirs.append((int(name), os.path.join(outdir, name)))
boot_dirs.sort()

if not boot_dirs:
    print(f"No boot logs found in {outdir}")
    sys.exit(1)

boots = []
all_tags = []

for bnum, bdir in boot_dirs:
    txt = os.path.join(bdir, "serial.txt")
    raw_log = os.path.join(bdir, "serial.log")
    if os.path.exists(txt):
        text = open(txt, "r", errors="replace").read()
    elif os.path.exists(raw_log):
        text = open(raw_log, "r", errors="replace").read().replace("\r", "")
    else:
        continue

    info = {
        "boot": bnum,
        "done": False,
        "kfault": bool(KFAULT_RE.search(text)),
        "stress_fail": False,
        "frames_back": False,
        "frames_not_quiet": False,
        "frames_lost": None,
        "tmpfs_frames": None,
        "nodes_lost": 0,
        "before": {},
        "after": {},
        "after_tries": {},
        "quiet_ok": {},
        "deltas": {},
    }
    for line in text.splitlines():
        if line == "t: stress done":
            info["done"] = True
        elif line.startswith("t: stress FAIL"):
            info["stress_fail"] = True
        elif line == "t: stress frames back":
            info["frames_back"] = True
        elif line == "t: stress frames not quiet":
            info["frames_not_quiet"] = True
        else:
            m = FRAMES_LOST_RE.match(line)
            if m:
                info["frames_lost"] = int(m.group(1))
                continue
            m = TMPFS_FRAMES_RE.match(line)
            if m:
                info["tmpfs_frames"] = int(m.group(1))
                continue
            m = NODES_LOST_RE.match(line)
            if m:
                info["nodes_lost"] = int(m.group(1))
                continue
            m = CENSUS_RE.match(line)
            if m:
                tag, kind, tries, status, w_str = m.groups()
                ws = [int(x) for x in w_str.split()]
                if len(ws) != 19:
                    continue
                ok = (status == "ok")
                if kind == "before":
                    info["before"][tag] = ws
                    info["quiet_ok"][tag + "_before"] = ok
                else:
                    info["after"][tag] = ws
                    info["after_tries"][tag] = int(tries)
                    info["quiet_ok"][tag] = ok

    rtags = sorted(
        set(info["before"].keys()) & set(info["after"].keys()),
        key=lambda t: int(t[1:]) if t.startswith("r") and t[1:].isdigit() else 9999,
    )
    for t in rtags:
        if t not in all_tags:
            all_tags.append(t)
        info["deltas"][t] = compute_delta(info["before"][t], info["after"][t])
    if len(rtags) > 1:
        if "total" not in all_tags:
            all_tags.append("total")
        info["deltas"]["total"] = compute_delta(info["before"][rtags[0]], info["after"][rtags[-1]])
    boots.append(info)

def pct(xs, p):
    if not xs:
        return 0
    s = sorted(xs)
    idx = min(len(s) - 1, max(0, int((len(s) - 1) * p)))
    return s[idx]

def fmt_hist(xs):
    c = Counter(xs)
    if len(c) <= 10:
        return " ".join(f"{k}:{v}" for k, v in sorted(c.items()))
    top = c.most_common(6)
    return " ".join(f"{k}:{v}" for k, v in top) + f" ... ({len(c)} vals)"

n = len(boots)
n_done = sum(b["done"] for b in boots)
n_oot = n - n_done
n_kfault = sum(b["kfault"] for b in boots)
n_fail = sum(b["stress_fail"] for b in boots)
n_back = sum(b["frames_back"] for b in boots)
n_fnq = sum(b["frames_not_quiet"] for b in boots)
lost_boots = [b["boot"] for b in boots if b["frames_lost"] is not None]
tmpfs_nz = [b["boot"] for b in boots if b["tmpfs_frames"] not in (None, 0)]
nodes_nz = [b["boot"] for b in boots if b["nodes_lost"] != 0]
not_quiet_boots = [b["boot"] for b in boots if any(not ok for ok in b["quiet_ok"].values())]

hdr_parts = [f"boots={n}"]
if meta_rounds:
    hdr_parts.append(f"rounds={meta_rounds}")
if meta_accel:
    hdr_parts.append(f"accel={meta_accel}")
if meta_load:
    hdr_parts.append(f"load={meta_load}")
print("=== tmpstress_rate summary (" + ", ".join(hdr_parts) + ") ===")
print(
    f"done={n_done}/{n}  out_of_time={n_oot}  kfault={n_kfault}  stress_FAIL={n_fail}  "
    f"frames_back={n_back}  frames_lost={len(lost_boots)}  frames_not_quiet={n_fnq}"
)
print(
    f"tmpfs_frames!=0={len(tmpfs_nz)}  nodes_lost!=0={len(nodes_nz)}  "
    f"not_quiet_boots={len(not_quiet_boots)}"
)
if lost_boots:
    vals = [(b["boot"], b["frames_lost"]) for b in boots if b["frames_lost"] is not None]
    shown = ", ".join(f"#{bn}:{v}" for bn, v in vals[:20])
    print(f"frames lost boots ({len(vals)}): {shown}" + (" ..." if len(vals) > 20 else ""))

round_tags = [t for t in all_tags if t != "total"]
round_tags.sort(key=lambda t: int(t[1:]) if t.startswith("r") and t[1:].isdigit() else 9999)
ordered_tags = round_tags + (["total"] if "total" in all_tags else [])

fields = [
    "quiet_lost", "dfree", "acct_lost", "acct_over_unit",
    "dunit", "dkstack", "dexec", "dfpu",
    "dslab", "dtmpfs", "duser", "dpt", "dother",
    "dw16", "dw17", "res_total", "res_nonslab", "slab_excess",
]

for tag in ordered_tags:
    rows = [b["deltas"][tag] for b in boots if tag in b["deltas"]]
    if not rows:
        continue
    qtries = [b["after_tries"][tag] for b in boots if tag in b["after_tries"]]
    nq = sum(1 for b in boots if tag in b["quiet_ok"] and not b["quiet_ok"][tag])
    vf = sum(1 for r in rows if not r["verdict_ok"])
    print(
        f"\n--- {tag} (n={len(rows)}, quiet_not_agreed={nq}, verdict_fail={vf}"
        + (f", quiet_tries min/p50/max={min(qtries)}/{pct(qtries,0.5)}/{max(qtries)}" if qtries else "")
        + ") ---"
    )
    print(f"{'metric':<14} {'min':>6} {'p50':>6} {'p90':>6} {'p95':>6} {'max':>6} {'nz':>5}  hist")
    for f in fields:
        xs = [r[f] for r in rows]
        nz = sum(1 for x in xs if x != 0)
        print(
            f"{f:<14} {min(xs):>6} {pct(xs, 0.5):>6} {pct(xs, 0.9):>6} "
            f"{pct(xs, 0.95):>6} {max(xs):>6} {nz:>5}  {fmt_hist(xs)}"
        )

verdict_fail_boots = [
    b["boot"] for b in boots
    if any(not b["deltas"][t]["verdict_ok"] for t in ordered_tags if t in b["deltas"])
]
res_total_boots = [
    b["boot"] for b in boots
    if any(b["deltas"][t]["res_total"] != 0 for t in round_tags if t in b["deltas"])
]
res_nonslab_boots = [
    b["boot"] for b in boots
    if any(b["deltas"][t]["res_nonslab"] != 0 for t in round_tags if t in b["deltas"])
]
slab_excess_boots = [
    b["boot"] for b in boots
    if any(b["deltas"][t]["slab_excess"] != 0 for t in round_tags if t in b["deltas"])
]
unit_growth_boots = [
    b["boot"] for b in boots
    if any(b["deltas"][t]["dfpu"] > 0 for t in round_tags if t in b["deltas"])
]

def fmt_list(bs):
    if not bs:
        return "none"
    s = ",".join(str(x) for x in bs[:20])
    return s + ("..." if len(bs) > 20 else "")

print("\n--- boot-level counts ---")
print(f"boots failing quiet accounted verdict (any round or total):   {len(verdict_fail_boots)}/{n} ({fmt_list(verdict_fail_boots)})")
print(f"boots with thread-unit growth (dfpu > 0, any round):          {len(unit_growth_boots)}/{n} ({fmt_list(unit_growth_boots)})")
print(f"boots with residue > 0 after units + slab slack ({SLAB_SLACK}):          {len(res_total_boots)}/{n} ({fmt_list(res_total_boots)})")
print(f"boots with slab excess > 0 after units + slab slack ({SLAB_SLACK}):      {len(slab_excess_boots)}/{n} ({fmt_list(slab_excess_boots)})")
print(f"boots with nonzero non-slab, non-unit residue (any round):    {len(res_nonslab_boots)}/{n} ({fmt_list(res_nonslab_boots)})")
PY
}

if [ -n "$summarize_dir" ]; then
    summarize "$summarize_dir"
    exit 0
fi

if [ $# -ne 3 ]; then
    echo "usage: test/boot/tmpstress_rate.sh [--rounds R] [--load L] [--settle S] KERNEL COUNT OUTDIR" >&2
    exit 2
fi

. "$root/tools/accel.sh"
accel_name=${PUNIX_ACCEL:-tcg}

kernel=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
count=$2
outdir=$3
initrd=${INITRD:-$(dirname "$kernel")/initramfs.cpio}
net_dev="-netdev user,id=n0,ipv6=off -device virtio-net-pci,addr=4,netdev=n0"

if [ -n "$settle_override" ]; then
    settle_max=$settle_override
else
    settle_max=$((60 * rounds))
fi
deadline=$((settle_max + 20))

mkdir -p "$outdir"
outdir=$(cd "$outdir" && pwd)

if [ "$rounds" -gt 1 ]; then
    manifest="$outdir/initramfs.manifest"
    boot_initrd="$outdir/initramfs.cpio"
    cp "$root/user/initramfs.manifest" "$manifest"
    printf 'link bin/t_tmpstress_%d bin/t_tmpstress\n' "$rounds" >> "$manifest"
    (cd "$root" && python3 -I tools/mkinitrd.py "$manifest" "$boot_initrd") || exit 1
    init_path="/bin/t_tmpstress_${rounds}"
else
    boot_initrd=$initrd
    init_path="/bin/t_tmpstress"
fi

cur_qemu=
cur_mon=
cur_fifo=
load_pids=
cleaned=0

cleanup() {
    [ "$cleaned" -ne 0 ] && return
    cleaned=1
    killed_any=0
    if [ -n "$cur_qemu" ] && kill -0 "$cur_qemu" 2>/dev/null; then
        echo "tmpstress_rate.sh: killing active qemu/timeout pid $cur_qemu" >&2
        kill -TERM "$cur_qemu" 2>/dev/null
        sleep 0.2
        if kill -0 "$cur_qemu" 2>/dev/null; then
            kill -KILL "$cur_qemu" 2>/dev/null
        fi
        wait "$cur_qemu" 2>/dev/null
        killed_any=1
    fi
    if [ -n "$cur_mon" ] && kill -0 "$cur_mon" 2>/dev/null; then
        echo "tmpstress_rate.sh: killing monitor feeder pid $cur_mon" >&2
        kill -TERM "$cur_mon" 2>/dev/null
        sleep 0.1
        kill -KILL "$cur_mon" 2>/dev/null
        wait "$cur_mon" 2>/dev/null
        killed_any=1
    fi
    if [ -n "$cur_fifo" ]; then
        rm -f "$cur_fifo"
    fi
    if [ -n "$load_pids" ]; then
        echo "tmpstress_rate.sh: killing $load host load workers (pids:$load_pids)" >&2
        for p in $load_pids; do
            kill -TERM "$p" 2>/dev/null
        done
        for p in $load_pids; do
            wait "$p" 2>/dev/null
        done
        killed_any=1
    fi
    if [ "$killed_any" -eq 0 ]; then
        echo "tmpstress_rate.sh: exit cleanup: no stray qemu or load processes running" >&2
    fi
}

trap cleanup EXIT INT TERM

if [ "$load" -gt 0 ]; then
    i=1
    while [ "$i" -le "$load" ]; do
        sh -c 'while :; do :; done' &
        load_pids="$load_pids $!"
        i=$((i + 1))
    done
    echo "tmpstress_rate.sh: started $load unpinned busy-loop host load workers (pids:$load_pids)" >&2
fi

n=1
while [ "$n" -le "$count" ]; do
    out=$outdir/$n
    mkdir -p "$out"
    serial=$out/serial.log
    : > "$serial"
    cur_fifo=$out/mon.fifo
    rm -f "$cur_fifo"
    mkfifo "$cur_fifo"

    (
        cd "$out" || exit 1
        exec timeout -k 5 "$deadline" qemu-system-x86_64 \
            $qemu_accel -cpu max -smp 4 -m 128M $net_dev \
            -kernel "$kernel" -initrd "$boot_initrd" -append "init=$init_path" \
            -serial "file:$serial" -monitor stdio -display none \
            -no-reboot < "$cur_fifo" > "$out/monitor.log" 2>&1
    ) &
    cur_qemu=$!

    (
        polls=0
        max_polls=$((settle_max * 5))
        while [ "$polls" -lt "$max_polls" ] &&
              ! grep -q '^t: stress done\|panic:' "$serial" 2>/dev/null; do
            sleep 0.2
            polls=$((polls + 1))
        done
        sleep 1
        printf 'quit\n'
    ) > "$cur_fifo" &
    cur_mon=$!

    wait "$cur_qemu" 2>/dev/null
    cur_qemu=
    if kill -0 "$cur_mon" 2>/dev/null; then
        kill -TERM "$cur_mon" 2>/dev/null
        sleep 0.1
        kill -KILL "$cur_mon" 2>/dev/null
    fi
    wait "$cur_mon" 2>/dev/null
    cur_mon=
    rm -f "$cur_fifo"
    cur_fifo=

    tr -d '\r' < "$serial" > "$out/serial.txt"
    awk -v n="$n" -v R="$rounds" '
        /panic:|unhandled|halt/ { kfault = 1 }
        /^t: stress done$/ { done = 1 }
        /^t: stress FAIL/ { sfail = 1 }
        /^t: stress frames back$/ { verdict = "back" }
        /^t: stress frames not quiet$/ { verdict = "not_quiet" }
        /^t: stress frames lost / { verdict = "lost=" $5 }
        /^m: stress r[0-9]+ (before|after|quiet) / {
            r = $3; kind = $4
            if ($0 ~ /NOT QUIET/) nq++
            idx = 0
            for (i = 1; i <= NF; i++) if ($i == "w") { idx = i + 1; break }
            if (idx > 0 && idx + 18 <= NF) {
                for (k = 0; k < 19; k++) val[r, kind, k] = $(idx + k) + 0
                if (kind == "after" || kind == "quiet") {
                    rc++
                    a_qf = val[r, "before", 0] + val[r, "before", 3]
                    b_qf = val[r, kind, 0] + val[r, kind, 3]
                    a_ac = a_qf + 6 * val[r, "before", 8] + 4 * val[r, "before", 16]
                    b_ac = b_qf + 6 * val[r, kind, 8] + 4 * val[r, kind, 16]
                    al = a_ac - b_ac
                    du = (val[r, kind, 5] - val[r, "before", 5]) + (val[r, kind, 7] - val[r, "before", 7]) + (val[r, kind, 8] - val[r, "before", 8])
                    ds = val[r, kind, 2] - val[r, "before", 2]
                    dt = (val[r, kind, 14] - val[r, "before", 14]) + (val[r, kind, 15] - val[r, "before", 15])
                    al_s = (al_s == "" ? al : al_s "," al)
                    du_s = (du_s == "" ? du : du_s "," du)
                    ds_s = (ds_s == "" ? ds : ds_s "," ds)
                    dt_s = (dt_s == "" ? dt : dt_s "," dt)
                }
            }
        }
        END {
            if (kfault) v = "KFAULT"
            else if (!done) v = "OOT"
            else if (sfail) v = "FAIL"
            else if (verdict != "") v = verdict
            else v = "UNKNOWN"
            printf "boot %d: %s rounds=%d/%d acct_lost=[%s] dunit=[%s] dslab=[%s] dtmpfs=[%s] not_quiet=%d\n",
                n, v, rc + 0, R, al_s, du_s, ds_s, dt_s, nq + 0
        }' "$out/serial.txt"
    n=$((n + 1))
done

echo ""
summarize "$outdir" "$accel_name" "$load" "$rounds" | tee "$outdir/summary.txt"
