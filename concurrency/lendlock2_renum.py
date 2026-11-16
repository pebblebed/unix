# Copyright 2026 Pebblebed Management Company, LLC.
"""concurrency/lendlock2_renum.py: from the lending listing's modules
to its twin's, the listing among locks that die and records recycled
(concurrency/lendlock2.lean; PLAN.md, "G8t"), and the map from
lendlock.lean's pcs (351) to lendlock2.lean's (412).

What moved (old pc: new):

* 10, the test's `top < l`: the reference taken and the class read
  come before it (10..13), the test of the chains is 14;
* 22 and 240, `b = l`: P2, six instructions (26..31, 261..266), the
  assignment of `b` the last;
* after 81, the walk's `x = l`: `ch = 0`, no hop's chain yet (91);
* 88 and 160, the drop's test `x != l`: `ch != 0` (98, 169); 89 and
  161, `ch = x`: gone, the release (old 90, 162) follows the test
  directly (99, 170);
* 168, `ch = l2`: P3 and the walk's return on no chain (176..185);
* 215, `ch = l`: P1 on the walker's own lock (232, 233);
* after 227: the test's chain of the new top and the reference given
  back when the lock is not taken (246..248);
* after 344: the reference given back (371); after 345: the chain
  of the lock uncovered (373..377), the arm's last jump (old 346)
  is 378;
* 351, the end: the recycle and the retire come before it (384..411),
  the end is 412.

A pc that became several has two images: where it is a range's lower
bound (`22 ≤ c.pc`, `22 <= pc`, `range(22`) the first instruction of
its group, anywhere else the last, so that a range keeps what it
covered and covers the new instructions between. Read the diff after
it: which side a new instruction belongs on is the clause's meaning,
and the script cannot know it.

Run from the repository root:

    python3 concurrency/lendlock2_renum.py map           # the map
    python3 concurrency/lendlock2_renum.py check         # the map
                    # against the two listings, while both exist
    python3 concurrency/lendlock2_renum.py port SRC DST  # a twin
    python3 concurrency/lendlock2_renum.py show SRC      # the diff

`port` reads SRC, a module or simulator of lendlock.lean's family,
and writes DST: every integer in 10..351, an identifier's digits
included (`step_22`, `ck_30_31`), mapped, outside the lines the
source's entry in `KEEP` protects and the matches of its entry in
`SPANS` (constants that are not pcs), and the family renamed
(`lendlock` to `lendlock2`, `LendLock` to `LendLock2`). What the new
world needs (a chain that is not the lock, the new instructions'
clauses and cases) is written by hand afterwards. Do not run `port`
again onto a twin edited since: it starts from SRC.
"""

import difflib
import os
import re
import sys

OLD_LEN = 351
NEW_LEN = 412

# (old lo, old hi, shift): old pcs lo..hi move by shift.
MOVES = [(0, 9, 0), (11, 21, 4), (23, 81, 9), (82, 88, 10), (90, 160, 9), (162, 167, 8),
         (169, 214, 17), (216, 227, 18), (228, 239, 21), (241, 344, 26), (345, 345, 27),
         (346, 346, 32), (347, 350, 33)]
# old pc: (first, last) of what stands in its place.
GROUPS = {10: (10, 14), 22: (26, 31), 89: (99, 99), 161: (170, 170), 168: (176, 185),
          215: (232, 233), 240: (261, 266), 351: (412, 412)}


def old_to_new(p, lower=False):
    if p in GROUPS:
        return GROUPS[p][0 if lower else 1]
    for lo, hi, d in MOVES:
        if lo <= p <= hi:
            return p + d
    raise ValueError(p)


KEEP = {
    'concurrency/lendlock_sim.py': [r'randrange\(', r'^SEED0', r'^W_SCAN', r'stall=', r'^# '],
}

SPANS = {}

# A lower bound: `N ≤ `, `N <= `, `N < `, `range(N`.
LOWER = re.compile(r'(?<![0-9.A-Za-z_])(\d+)(?= (≤|<=|<) )|(?<=range\()(\d+)')
INT = re.compile(r'(?<![0-9.])(?<!x)(\d+)(?![0-9]*\.[0-9])')


def map_line(ln, spans=()):
    held = []

    def hold(text):
        held.append(text)
        return '\x00%d\x00' % (len(held) - 1)

    def lo(m):
        v = int(m.group(0))
        return hold(str(old_to_new(v, True))) if 10 <= v <= OLD_LEN else hold(m.group(0))

    def any_(m):
        v = int(m.group(1))
        return str(old_to_new(v)) if 10 <= v <= OLD_LEN else m.group(1)
    for sp in spans:
        ln = sp.sub(lambda m: hold(m.group(0)), ln)
    ln = LOWER.sub(lo, ln)
    ln = INT.sub(any_, ln)
    while '\x00' in ln:
        ln = re.sub('\x00(\\d+)\x00', lambda m: held[int(m.group(1))], ln)
    return ln


RENAME = [('lendlock', 'lendlock2'), ('LendLock', 'LendLock2')]


def port(src, dst=None):
    keep = [re.compile(k) for k in KEEP.get(src, [])]
    spans = [re.compile(k) for k in SPANS.get(src, [])]
    out = []
    changed = []
    for i, ln in enumerate(open(src).read().split('\n')):
        new = ln if any(k.search(ln) for k in keep) else map_line(ln, spans)
        if new != ln:
            changed.append((i + 1, ln, new))
        for a, b in RENAME:
            new = new.replace(a, b)
        out.append(new)
    if dst:
        open(dst, 'w').write('\n'.join(out))
    return changed


def listing(path):
    t = open(path).read()
    t = t[t.index('theorem prog_eq'):t.index('theorem prog_storeKinds')]
    out = []
    for line in t.splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if m:
            out.append(m.group(1))
    return out


def check():
    here = os.path.dirname(os.path.abspath(__file__))
    a = listing(os.path.join(here, 'lendlock.lean'))
    b = listing(os.path.join(here, 'lendlock2.lean'))
    assert len(a) == OLD_LEN and len(b) == NEW_LEN, (len(a), len(b))

    def norm(x):
        return re.sub(r'\b\d+$', 'N', x) if x.startswith(('.br', '.jmp')) else x
    sm = difflib.SequenceMatcher(None, [norm(x) for x in a], [norm(x) for x in b], autojunk=False)
    same = {}
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag == 'equal':
            for k in range(i2 - i1):
                same[i1 + k] = j1 + k
    bad = 0
    for p in range(OLD_LEN):
        if p in GROUPS or p == 6:
            continue
        if p in (88, 160, 346):   # a test whose condition changed; a jump the aligner mispairs
            continue
        if same.get(p) != old_to_new(p):
            print('pc %d: the map says %d, the listings %s' % (p, old_to_new(p), same.get(p)))
            bad += 1
    # A jump's target moves with the map, lower bound or last, but
    # where the test gained instructions between: read each note.
    for p in range(OLD_LEN):
        if p in GROUPS or p == 6 or not a[p].startswith(('.br', '.jmp')):
            continue
        t0 = int(re.search(r'(\d+)$', a[p]).group(1))
        t1 = int(re.search(r'(\d+)$', b[old_to_new(p)]).group(1))
        if t1 not in (old_to_new(t0), old_to_new(t0, True)):
            # Not the map's fault: the test's own flow is new here.
            print('note: old %d (new %d) jumped to %d; the twin jumps to %d, not %d'
                  % (p, old_to_new(p), t0, t1, old_to_new(t0)))
    print('lendlock2_renum: %s' % ('the map is the listings\'' if not bad else 'FAIL'))
    sys.exit(1 if bad else 0)


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'map':
        for p in range(10, OLD_LEN + 1):
            lo, hi = old_to_new(p, True), old_to_new(p)
            print(p, hi if lo == hi else '%d..%d' % (lo, hi))
    elif cmd == 'check':
        check()
    elif cmd == 'port':
        ch = port(sys.argv[2], sys.argv[3])
        print('%s -> %s: %d lines' % (sys.argv[2], sys.argv[3], len(ch)))
    elif cmd == 'show':
        for i, a, b in port(sys.argv[2]):
            print('%s:%d\n  - %s\n  + %s' % (sys.argv[2], i, a.strip(), b.strip()))
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main()
