# Copyright 2026 Pebblebed Management Company, LLC.
"""concurrency/gatelock2_renum.py: from the gate-word listing's
modules (concurrency/gatelock*.lean, 443 instructions) to those of
the listing whose every pop is made with the gate in hand
(concurrency/gatelock2.lean, 598; Linear PEB-1144), and the map of
pcs between the two.

The map, which `check` reads off the two listings and does not
trust:

* 0..305: where they were. The release's own instructions and the
  wake's first eleven (its read of `self`, the loan given back) are
  not moved.
* 306..442: 155 later (461..597). The wake from its read of the
  turnstile on: the pop, the loan to the popped thread, the free or
  the hand of the gate, the wake, the release's end, and the test's
  other operations.
* New, with no pc before: 306..317, the retake of the gate (306 to
  311), the test that parts the losing release from the pop (312)
  and the losing release's read of the turnstile (313 to 317);
  318..459, the walk a second time, which is the walk at 99..240
  moved by 219, instruction for instruction but for where its jumps
  out of the walk land; 460, the losing release's jump to the wake's
  last look.

So a number below 306 is not touched, and a range that began below
306 and ended at or past it now covers the new instructions: read
the diff after a port. Whether a clause about the walk at 99..240
should also speak of 318..459, and what it should say of a walker
that is a release, the script cannot know: `twin` prints the second
range for a first.

Run from the repository root:

    python3 concurrency/gatelock2_renum.py map          # the map
    python3 concurrency/gatelock2_renum.py check        # the map
                    # against the two listings
    python3 concurrency/gatelock2_renum.py port SRC DST # a twin
    python3 concurrency/gatelock2_renum.py show SRC     # the diff
    python3 concurrency/gatelock2_renum.py twin A B     # A..B of
                    # the first walk, in the second

`port` reads SRC, a module or simulator of gatelock.lean's family,
and writes DST: every integer in 306..443, an identifier's digits
included (`step_322`), moved by 155, and the family renamed
(`gatelock` to `gatelock2`, `GateLock` to `GateLock2`; a name that
already ends in 2 is left). What the change needs is written by
hand afterwards. Do not run `port` again onto a twin edited since:
it starts from SRC.
"""

import os
import re
import sys

OLD_LEN = 443
NEW_LEN = 598
CUT = 306            # the first old pc that moved
SHIFT = 155
NEW = (306, 460)     # new pcs with no old one
WALK = (99, 240)     # the walk, in both listings
WALK2 = 219          # its second copy is this much later


def old_to_new(p):
    return p if p < CUT else p + SHIFT


INT = re.compile(r'(?<![0-9.])(?<!x)(\d+)(?![0-9]*\.[0-9])')
RENAME = [(re.compile(r'gatelock(?!2)'), 'gatelock2'), (re.compile(r'GateLock(?!2)'), 'GateLock2')]


def map_line(ln):
    def mv(v):
        return str(old_to_new(v)) if CUT <= v <= OLD_LEN else str(v)

    def any_(m):
        return mv(int(m.group(1)))

    def both(m):
        return '\x00%s\x00\x00%s\x00' % (mv(int(m.group(1))), mv(int(m.group(2))))
    # A prose range `a..b`: both ends, the second standing after a dot.
    ln = re.sub(r'(?<![0-9.])(\d+)\.\.(\d+)', both, ln)
    ln = INT.sub(any_, ln)
    return ln.replace('\x00\x00', '..').replace('\x00', '')


def port(src, dst=None):
    out = []
    changed = []
    for i, ln in enumerate(open(src).read().split('\n')):
        new = map_line(ln)
        if new != ln:
            changed.append((i + 1, ln, new))
        for a, b in RENAME:
            new = a.sub(b, new)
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


def target(ins):
    return int(re.search(r'(\d+)$', ins).group(1))


def check():
    here = os.path.dirname(os.path.abspath(__file__))
    a = listing(os.path.join(here, 'gatelock.lean'))
    b = listing(os.path.join(here, 'gatelock2.lean'))
    assert len(a) == OLD_LEN and len(b) == NEW_LEN, (len(a), len(b))

    def jump(x):
        return x.startswith(('.br', '.jmp'))

    def norm(x):
        return re.sub(r'\b\d+$', 'N', x) if jump(x) else x
    def land(p, t):
        # A jump from before the cut to the cut (the loan's return
        # skipped, 300) lands on what now follows the return: the
        # test of the gate, 306, and not the read of the turnstile.
        return t if p < CUT and t == CUT else old_to_new(t)
    bad = 0
    # Every old instruction stands at its image, a jump's target at
    # its target's image.
    for p in range(OLD_LEN):
        q = old_to_new(p)
        if norm(a[p]) != norm(b[q]):
            print('pc %d: not the instruction at %d' % (p, q))
            bad += 1
        elif jump(a[p]) and target(b[q]) != land(p, target(a[p])):
            print('pc %d (now %d): jumped to %d, now to %d, not %d'
                  % (p, q, target(a[p]), target(b[q]), land(p, target(a[p]))))
            bad += 1
    # The second walk is the first, moved; a jump out of the walk
    # (to 241, the block's next instruction) lands at 460.
    for p in range(WALK[0], WALK[1] + 1):
        q = p + WALK2
        if norm(a[p]) != norm(b[q]):
            print('walk %d: not the instruction at %d' % (p, q))
            bad += 1
        elif jump(a[p]):
            t0, t1 = target(a[p]), target(b[q])
            want = t0 + WALK2 if WALK[0] <= t0 <= WALK[1] else NEW[1]
            if t1 != want:
                print('walk %d (second %d): jumped to %d, the second to %d, not %d'
                      % (p, q, t0, t1, want))
                bad += 1
    # No ported file may hold a range that runs down.
    for f in sorted(os.listdir(here)):
        if not (f.startswith('gatelock2_') and f.endswith('.lean')):
            continue
        for i, ln in enumerate(open(os.path.join(here, f)), 1):
            for x, y in re.findall(r'(?<![0-9.])(\d+)\.\.(\d+)', ln):
                if int(y) < int(x):
                    bad += 1
                    print('%s:%d: range %s..%s runs down' % (f, i, x, y))
    print('gatelock2_renum: %s' % ('the map is the listings\'' if not bad else 'FAIL'))
    sys.exit(1 if bad else 0)


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'map':
        print('0..%d: unmoved' % (CUT - 1))
        print('%d..%d: new' % NEW)
        print('%d..%d: %d..%d' % (CUT, OLD_LEN - 1, CUT + SHIFT, NEW_LEN - 1))
        print('the walk %d..%d a second time: %d..%d'
              % (WALK[0], WALK[1], WALK[0] + WALK2, WALK[1] + WALK2))
    elif cmd == 'check':
        check()
    elif cmd == 'port':
        ch = port(sys.argv[2], sys.argv[3])
        print('%s -> %s: %d lines' % (sys.argv[2], sys.argv[3], len(ch)))
    elif cmd == 'show':
        for i, x, y in port(sys.argv[2]):
            print('%s:%d\n  - %s\n  + %s' % (sys.argv[2], i, x.strip(), y.strip()))
    elif cmd == 'twin':
        x, y = int(sys.argv[2]), int(sys.argv[3])
        assert WALK[0] <= x <= y <= WALK[1], 'not in the walk'
        print('%d..%d' % (x + WALK2, y + WALK2))
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main()
