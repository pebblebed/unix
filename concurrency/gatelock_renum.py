# Copyright 2026 Pebblebed Management Company, LLC.
"""concurrency/gatelock_renum.py: from the lending listing's modules
to the gate-word lock's (concurrency/gatelock.lean; Linear PEB-1144),
and the map from lendlock2.lean's pcs (412) to gatelock.lean's (443).

What moved (old pc: new):

* 17, the acquire's loop: `lo` and `sp` are cleared before it
  (17, 18), the loop's test is 19;
* 18, 19, the first compare-and-swap of the owner word and its test:
  the inner loop's `go = 0` and test (20, 21), the compare-and-swap
  of the GATE (22) and its test, won or handed (23);
* 20, the return: `go = 1` and the inner loop's jump (24, 25);
* 22..25, the spin: the same on `gt`, counted (26..30); 31..33, the
  spin's limit and `lo = 1`, are new and before the block path;
* 40, 41, the second compare-and-swap and its test: the gate's
  (48, 49); 44, the return: `go = 1` and the jump (52, 53);
* 45, a jump never reached: the store of `lost` (54), which IS
  reached;
* 243, the loop's jump: `lo = 1` and the inner loop's jump
  (252, 253), then the one compare-and-swap of the OWNER word, its
  test and its two jumps (254..257), then the outer jump (258);
* 257, 258, the release's read of the flag and its test: `hg = 1`
  first (272..274); 259, the fast path's return: the gate freed,
  `hg = 0`, the second look and the return (275..279);
* 288, the wake's jump on no turnstile: the gate freed if held
  (309..312);
* 361, the wake's compare-and-swap of the state: the hand-off or the
  gate freed before it (385..392).

A pc that became several has two images: where it is a range's lower
bound (`22 ≤ c.pc`, `22 <= pc`, `range(22`) the first instruction of
its group, anywhere else the last, so that a range keeps what it
covered and covers the new instructions between. Read the diff after
it: which side a new instruction belongs on is the clause's meaning,
and the script cannot know it. The acquire's head is rewritten by
hand in every module: the owner word is won at ONE pc there, 254.

Run from the repository root:

    python3 concurrency/gatelock_renum.py map           # the map
    python3 concurrency/gatelock_renum.py check         # the map
                    # against the two listings
    python3 concurrency/gatelock_renum.py port SRC DST  # a twin
    python3 concurrency/gatelock_renum.py show SRC      # the diff

`port` reads SRC, a module or simulator of lendlock2.lean's family,
and writes DST: every integer in 17..412, an identifier's digits
included (`step_22`, `ck_30_31`), mapped, outside the lines the
source's entry in `KEEP` protects and the matches of its entry in
`SPANS` (constants that are not pcs), and the family renamed
(`lendlock2` to `gatelock`, `LendLock2` to `GateLock`). What the
gate needs is written by hand afterwards. Do not run `port` again
onto a twin edited since: it starts from SRC.
"""

import difflib
import os
import re
import sys

OLD_LEN = 412
NEW_LEN = 443

# (old lo, old hi, shift): old pcs lo..hi move by shift.
MOVES = [(0, 16, 0), (26, 39, 8), (42, 43, 8), (46, 242, 9), (244, 256, 15),
         (261, 287, 21), (289, 360, 24), (362, 412, 31)]
# old pc: (first, last) of what stands in its place.
GROUPS = {17: (17, 19), 18: (20, 22), 19: (23, 23), 20: (24, 25), 21: (26, 26),
          22: (26, 26), 23: (27, 27), 24: (28, 29), 25: (30, 30),
          40: (48, 48), 41: (49, 49), 44: (52, 53), 45: (54, 54),
          243: (252, 258), 257: (272, 273), 258: (274, 274), 259: (275, 279),
          260: (280, 281), 288: (309, 312), 361: (385, 392)}


def old_to_new(p, lower=False):
    if p in GROUPS:
        return GROUPS[p][0 if lower else 1]
    for lo, hi, d in MOVES:
        if lo <= p <= hi:
            return p + d
    raise ValueError(p)


# Lines that speak of turnstile2's program only.
T2L = [r"^(?!.*\(s\.cpu).*(phi[AM] [pq]|s2'?\.cpu|\(t'?\.cpu|stepsK)"]
KEEP = {'concurrency/lendlock2_lists.lean': T2L, 'concurrency/lendlock2_flag.lean': T2L}

# What is not a pc of the lending listing: turnstile2's pcs, where a
# module speaks of both programs.
T2 = [r'more91', r'then \d+$', r'rg 14 40 p \|\| rg 48 123 p', r'p - \d+',
      r'`turnstile2` `\d+\.\.\d+`', r'< 17\b',
      r'\d+ ≤ phi[AM] (?:\w+|\([^()]*\)\.pc)',
      r'phi[AM] (?:\w+|\([^()]*\)\.pc) (?:≤|=|<) \d+',
      r"\(t'?\.cpu \w+\)\.pc (?:=|≤|<) \d+", r'\.cpu j\)\.pc = \d+',
      r"\(s2'?\.cpu (?:\w+|\([^()]*\))\)\.pc (?:=|≤|<) \d+",
      r"\d+ ≤ \(s2'?\.cpu (?:\w+|\([^()]*\))\)\.pc"]
SPANS = {'concurrency/lendlock2_view.lean': T2, 'concurrency/lendlock2_view_step.lean': T2,
         'concurrency/lendlock2_lists.lean': T2, 'concurrency/lendlock2_flag.lean': T2,
         'concurrency/lendlock2_sleep.lean': T2,
         'concurrency/lendlock2_fifo.lean': T2 + [r'\b[fg]\d+\b', r'phi[AM] \w+ ≠ \d+'],
         'concurrency/lendlock2_wake.lean': T2,
         'concurrency/lendlock2_none.lean': T2,
         'concurrency/lendlock2_level.lean': T2 + [r'\b[kq]\d+\b'],
         # hypothesis names that only look like pcs
         'concurrency/lendlock2_cover.lean': [r'\b[kq]\d+\b']}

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
        return hold(str(old_to_new(v, True))) if 17 <= v <= OLD_LEN else hold(m.group(0))

    def any_(m):
        v = int(m.group(1))
        return str(old_to_new(v)) if 17 <= v <= OLD_LEN else m.group(1)
    for sp in spans:
        ln = sp.sub(lambda m: hold(m.group(0)), ln)
    def both(m):
        a, b = int(m.group(1)), int(m.group(2))
        if not (17 <= a <= OLD_LEN and 17 <= b <= OLD_LEN):
            return hold(m.group(0))
        return hold('%d..%d' % (old_to_new(a, True), old_to_new(b)))
    ln = re.sub(r'(?<![0-9.])(\d+)\.\.(\d+)', both, ln)
    ln = LOWER.sub(lo, ln)
    ln = INT.sub(any_, ln)
    while '\x00' in ln:
        ln = re.sub('\x00(\\d+)\x00', lambda m: held[int(m.group(1))], ln)
    return ln


RENAME = [('lendlock2', 'gatelock'), ('LendLock2', 'GateLock')]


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
    a = listing(os.path.join(here, 'lendlock2.lean'))
    b = listing(os.path.join(here, 'gatelock.lean'))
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
        if p in GROUPS:
            continue
        if p == 93:   # the walk's read of the holder: the gate, not the owner word
            continue
        if same.get(p) != old_to_new(p):
            print('pc %d: the map says %d, the listings %s' % (p, old_to_new(p), same.get(p)))
            bad += 1
    # A jump's target moves with the map, lower bound or last, but
    # where the test gained instructions between: read each note.
    for p in range(OLD_LEN):
        if p in GROUPS or not a[p].startswith(('.br', '.jmp')):
            continue
        t0 = int(re.search(r'(\d+)$', a[p]).group(1))
        t1 = int(re.search(r'(\d+)$', b[old_to_new(p)]).group(1))
        if t1 not in (old_to_new(t0), old_to_new(t0, True)):
            # Not the map's fault: the test's own flow is new here.
            print('note: old %d (new %d) jumped to %d; the twin jumps to %d, not %d'
                  % (p, old_to_new(p), t0, t1, old_to_new(t0)))
    # A port maps the first end of a prose range `a..b` and used to
    # leave the second: no ported file may hold a range that runs down.
    here = os.path.dirname(os.path.abspath(__file__))
    for f in sorted(os.listdir(here)):
        if not (f.startswith('gatelock_') and f.endswith('.lean')):
            continue
        for i, ln in enumerate(open(os.path.join(here, f)), 1):
            for a, b in re.findall(r'(?<![0-9.])(\d+)\.\.(\d+)', ln):
                if int(b) < int(a):
                    bad += 1
                    print('%s:%d: range %s..%s runs down' % (f, i, a, b))
    print('gatelock_renum: %s' % ('the map is the listings\'' if not bad else 'FAIL'))
    sys.exit(1 if bad else 0)


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'map':
        for p in range(17, OLD_LEN + 1):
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
