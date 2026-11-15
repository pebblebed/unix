# Copyright 2026 Pebblebed Management Company, LLC.
"""time/callout_renum.py: the maps from time/callout.lean's pcs before
the function left the lock to its pcs after (PLAN.md, X12a (i)).

2026-11-15, first: callout_run_due called a callout's function under
its list's lock (136 instructions). The function is called after the
release and the unmask now, the callout named in `crun[me]` from the
pop to past the call, and callout_cancel looks at that word and goes
round while it names its callout (150 instructions):

* the pass gains the exchange into `crun` and the loads of the
  function and its argument (42..44) after the disarm, and after the
  unmask a test, the call and the clearing exchange (50..53);
* the cancel gains its loop (108..110, 146) and, where it finds the
  callout disarmed, the question (139..142).

The map (`MAPS[0]`): old 0..41 stay; 42, the function, is 51; 43 and
44 move by 2, 45..47 by 2, 48 and 49 by 6 (the loop's jump and the
exit); 50..101 by 6; 102..129 by 9; 130..132 by 13; 133..135 by 14;
136, the length, is 150.

2026-11-15, second, the same day's mend: preemption is off from the
pop to past the clearing, two prims (152 instructions): one before
the release in the arm that popped (45), one after the clearing
(54). The map (`MAPS[1]`): 0..44 stay; 45..52 move by 1; 53..149 by
2; 150, the length, is 152.

2026-11-15, third (PLAN.md, X12c): no masked section walks a list.
The lists are doubly linked and in no order, callout_set links at the
head, callout_cancel unlinks through the back link, and the pass
walks in batches from a cursor (172 instructions). The program
changed shape where the lists were walked, so the map (`MAPS[2]`) is
partial: a pc with no counterpart goes to 9000 + pc, which no listing
has, and every line that names one was rewritten by hand. What maps:
the test's choice and the tick (0..6), the stub's question (7, 8,
11..14, 16), the pass's entry and its lock (17..28), the pop from its
load of the link to the release, the function and the clearing
(39..57), the owner's claim and callout_set to its store of the cpu
word (58..82), its arming store (83), its load of the head (85), its
link (95, 97), its release (100..105), callout_cancel to its test of
the armed word (106..122), its unlink (128..134, 136) and its round
(141..151). About half the family's lines came through it; the
invariant, the frame (callout_mem.lean), the stores and the bound
were written again.

    python3 time/callout_renum.py map N        # the table of map N
    python3 time/callout_renum.py apply N F..  # renumber files in place

`apply` reads each file as it was at the map's revision and maps
every integer in the moved range, an identifier's digits included
(`st_42`), names in `KEEP` apart (`armed01`, `x86`). The map is
mechanical: read the diff after it, and make by hand what it cannot
(the ranges that end at the function, the roles, the new pcs' cases,
a ranking's constants, which are distances). Do not run it again on
a file edited since.
"""

import re
import subprocess
import sys

def map0(p):
    if p <= 41:
        return p
    if p == 42:
        return 51
    if p <= 47:
        return p + 2
    if p <= 101:
        return p + 6
    if p <= 129:
        return p + 9
    if p <= 132:
        return p + 13
    if p <= 135:
        return p + 14
    if p == 136:
        return 150
    return p


def map1(p):
    if p <= 44:
        return p
    if p <= 52:
        return p + 1
    if p <= 149:
        return p + 2
    if p == 150:
        return 152
    return p


ONE2 = {7: 7, 8: 8, 11: 9, 12: 10, 13: 11, 14: 12, 16: 13, 17: 14, 18: 15,
        19: 17, 20: 18, 30: 33, 39: 51, 40: 54, 41: 60, 42: 61, 43: 62,
        44: 63, 45: 64, 46: 65, 47: 71, 83: 117, 85: 114, 95: 115, 97: 121,
        128: 146, 129: 151, 130: 152, 131: 153, 132: 154, 133: 158,
        134: 159, 136: 160, 152: 172}


def map2(p):
    if p <= 6:
        return p
    if p in ONE2:
        return ONE2[p]
    if 21 <= p <= 28:
        return p - 2
    if 48 <= p <= 82:
        return p + 27
    if 100 <= p <= 122:
        return p + 22
    if 141 <= p <= 151:
        return p + 20
    if p <= 152:
        return 9000 + p
    return p


# (the revision a file is read at, the map, the last old integer mapped)
MAPS = [('ff75381', map0, 136), ('1a4ebf5', map1, 150), ('280cfc2', map2, 152)]

# Names whose digits are not a pc.
KEEP = re.compile(r'armed01|due01|cAg01|x86|2026-\d\d-\d\d|X12\w*')

NUM = re.compile(r'(?<![0-9.])(\d+)(?![0-9]*\.[0-9])')


def renum(text, f):
    kept = []

    def hide(m):
        kept.append(m.group(0))
        return '\0%d\1' % (len(kept) - 1)
    text = KEEP.sub(hide, text)
    text = NUM.sub(lambda m: str(f(int(m.group(1)))), text)
    return re.sub('\0(\\d+)\1', lambda m: kept[int(m.group(1))], text)


def apply(n, path):
    rev, f, _ = MAPS[n]
    old = subprocess.run(['git', 'show', f'{rev}:{path}'], check=True,
                         capture_output=True, text=True).stdout
    open(path, 'w').write(renum(old, f))


def main():
    if len(sys.argv) >= 3 and sys.argv[1] == 'map':
        _, f, top = MAPS[int(sys.argv[2])]
        for p in range(top + 1):
            if f(p) != p:
                print(p, f(p))
    elif len(sys.argv) >= 4 and sys.argv[1] == 'apply':
        for path in sys.argv[3:]:
            apply(int(sys.argv[2]), path)
    else:
        print(__doc__)


if __name__ == '__main__':
    main()
