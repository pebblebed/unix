# Copyright 2026 Pebblebed Management Company, LLC.
# The table of doc/sched-survey.md from test/sched/run.sh's .r files
# (PLAN.md, sp1). For each file: the reference rate is the highest
# count a spinner made per tick in any window of 90 ticks or more in
# that boot (a spinner alone on a CPU), so the solo phase's noise
# does not enter (a Go window's length is the one its main slept,
# its "w:" line); CPUs occupied in a window is the window's counts
# over the reference times its length, and "starved" the spinners
# with no count in it. An argument of files joined by commas is one
# column, each cell the median of those boots' (starved: the most).
# Usage: python3 -I table.py FILE.r[,FILE.r...]...
import re, sys
from collections import defaultdict

LEN = {10: 10, 100: 90, 1000: 900}


def table(path):
    rows = defaultdict(dict)
    span = {}
    for line in open(path, errors="replace"):
        m = re.match(r"w: (\S+) (\d+) (\d+) (\d+)", line)
        if m:                                # a window's length as slept, in ms (Go)
            span[(m.group(1), int(m.group(2)), int(m.group(3)))] = int(m.group(4)) / 10
        m = re.match(r"d: (\S+) (\d+) (\d+) (\d+) (\d+)", line)
        if m:
            name, n, w, i, c = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))
            rows[(name, n, w)][i] = c
    ref = {}
    for (name, n, w), d in rows.items():
        kind = "go" if name.startswith("go") else "c"
        if LEN[w] >= 90:
            ref[kind] = max(ref.get(kind, 0), max(d.values()) / span.get((name, n, w), LEN[w]))
    out = {}
    for (name, n, w), d in sorted(rows.items()):
        kind = "go" if name.startswith("go") else "c"
        ln = span.get((name, n, w), LEN[w])
        occ = sum(d.values()) / (ref[kind] * ln)
        out[(name, n, w)] = (occ, sum(1 for v in d.values() if v == 0),
                             min(d.values()) / (ref[kind] * ln))
    return out


def median(group):
    tabs = [table(p) for p in group.split(",")]
    out = {}
    for k in set().union(*tabs):
        cells = [t[k] for t in tabs if k in t]
        mid = lambda xs: sorted(xs)[len(xs) // 2]
        out[k] = (mid([c[0] for c in cells]), max(c[1] for c in cells), mid([c[2] for c in cells]))
    return out


def main():
    res = [median(p) for p in sys.argv[1:]]
    keys = sorted(set().union(*res), key=lambda k: (k[0], k[1], k[2]))
    print("%-10s %3s %5s  %s" % ("case", "N", "ticks", "  ".join("occ/starved/min  " for _ in res)))
    for k in keys:
        cells = []
        for r in res:
            if k in r:
                occ, st, lo = r[k]
                cells.append("%4.2f %2d %4.2f    " % (occ, st, lo))
            else:
                cells.append("  -              ")
        print("%-10s %3d %5d  %s" % (k[0], k[1], k[2], "  ".join(cells)))


main()
