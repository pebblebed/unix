# Copyright 2026 Pebblebed Management Company, LLC.
"""scheduler/whole4_renum.py: from the third family's liveness modules
to the fourth's, the scheduler loop whose enqueue reads the thread's
level under the queue's lock (scheduler/whole4.lean; PLAN.md, G8p,
Part 2, L3), and the map from scheduler/whole3.lean's pcs to
whole4.lean's.

whole4.lean's program is whole3.lean's with 41 instructions more and
two fewer at each of the three enqueues (scheduler/whole4_r.lean's
`phi` is the map the other way, and the refinement's account of
them). The map here (`psi`) is `phi`'s inverse where it has one:

  0..29 stay; 30 is 32 (the base's choice and store are new at 30
  and 31); 31, 32 move by 2; 33 has no twin (the level's choice
  before the lock: whole4 reads it under the lock); 34..45 move by 1;
  46 is 60 (the scan, 47 to 59, is new before it); 47..57 move by 14;
  58 has no twin (the store of the thread's queue, whole4's exchange
  at 47); 59..81 move by 13; 82 none; 83..94 by 12; 95 is 120;
  96..106 by 25; 107 none; 108..207 by 24; 208 none; 209..220 by 23;
  221 is 257; 222..232 by 36; 233 none; 234..249 by 35 (249, the
  program's end, is 284).

Run from the repository root:

    python3 scheduler/whole4_renum.py map           # the map
    python3 scheduler/whole4_renum.py port SRC DST  # a first draft

`port` reads SRC, a module of the third family, and writes DST: every
integer in 30..249, an identifier's digits included, mapped by `psi`,
outside the lines that match an entry of `KEEP` and the matches of
`SPANS`; `Whole3` and the modules' names renamed. A pc with no twin
is written `<<p>>`, which does not parse: those places are the
enqueue's, and are written by hand. It is a first draft only. What
the third family read off its own invariants (`Good`, `JQ`, `JW`) the
fourth reads across the refinement or off scheduler/whole4_tickets,
and those lines are rewritten by hand too; whole4's own modules say
what was. Do not run `port` again onto a twin edited since.
"""

import re
import sys


def psi(p):
    if p <= 29:
        return p
    if p == 30:
        return 32
    if p <= 32:
        return p + 2
    if p == 33:
        return None
    if p <= 45:
        return p + 1
    if p == 46:
        return 60
    if p <= 57:
        return p + 14
    if p == 58:
        return None
    if p <= 81:
        return p + 13
    if p == 82:
        return None
    if p <= 94:
        return p + 12
    if p == 95:
        return 120
    if p <= 106:
        return p + 25
    if p == 107:
        return None
    if p <= 207:
        return p + 24
    if p == 208:
        return None
    if p <= 220:
        return p + 23
    if p == 221:
        return 257
    if p <= 232:
        return p + 36
    if p == 233:
        return None
    return p + 35


# A line that matches one is left as it is.
KEEP = [r'maxRecDepth', r'maxHeartbeats', r'Copyright', r'PENDING : Nat', r'\bX12', r'G8']
# Matches are left as they are inside a line.
SPANS = [r'\b2000\b', r'\b100000\b', r'\b4096\b', r'2026-\d\d-\d\d']
RENAME = [('Scheduler.Whole3', 'Scheduler.Whole4'), ('whole3_live_tso', 'whole4_live_tso'),
          ('whole3_live', 'whole4_live'), ('whole3_thm', 'whole4_thm'),
          ('whole3_pass', 'whole4_passes'), ('whole3.lean', 'whole4.lean'),
          ('loop_irq3', 'loop_irq4'), ('loop_ipi3', 'loop_ipi4'), ('loop_mark3', 'loop_mark4'),
          ('loop_tso3', 'loop_tso4'), ('root_live3', 'root_live4'), ('root_fair3', 'root_fair4')]


def port_line(line):
    if any(re.search(k, line) for k in KEEP):
        return line
    held = []

    def hold(m):
        held.append(m.group(0))
        return '\x00%d\x00' % (len(held) - 1)

    for sp in SPANS:
        line = re.sub(sp, hold, line)

    def num(m):
        v = int(m.group(0))
        if v < 30 or v > 249:
            return m.group(0)
        q = psi(v)
        return '<<%d>>' % v if q is None else str(q)

    line = re.sub(r'(?<![\x00\d.])\d+(?![\x00\d.])', num, line)
    return re.sub(r'\x00(\d+)\x00', lambda m: held[int(m.group(1))], line)


def main():
    if len(sys.argv) >= 2 and sys.argv[1] == 'map':
        for p in range(250):
            print(p, psi(p))
        return
    if len(sys.argv) == 4 and sys.argv[1] == 'port':
        text = open(sys.argv[2]).read()
        for a, b in RENAME:
            text = text.replace(a, b)
        out = [port_line(l) for l in text.split('\n')]
        open(sys.argv[3], 'w').write('\n'.join(out))
        bad = sum(l.count('<<') for l in out)
        print('%s: %d lines, %d pcs with no twin' % (sys.argv[3], len(out), bad))
        return
    sys.exit(__doc__)


if __name__ == '__main__':
    main()
