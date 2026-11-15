# Copyright 2026 Pebblebed Management Company, LLC.
"""time/callout_renum.py: the map from time/callout.lean's pcs before
the function left the lock to its pcs after (PLAN.md, X12a (i)).

2026-11-15: callout_run_due called a callout's function under its
list's lock (136 instructions). The function is called after the
release and the unmask now, the callout named in `crun[me]` from the
pop to past the call, and callout_cancel looks at that word and goes
round while it names its callout (150 instructions):

* the pass gains the exchange into `crun` and the loads of the
  function and its argument (42..44) after the disarm, and after the
  unmask a test, the call and the clearing exchange (50..53);
* the cancel gains its loop (108..110, 146) and, where it finds the
  callout disarmed, the question (139..142).

The map (`old_to_new`): old 0..41 stay; 42, the function, is 51; 43
and 44 move by 2, 45..47 by 2, 48 and 49 by 6 (the loop's jump and
the exit); 50..101 by 6; 102..129 by 9; 130..132 by 13; 133..135 by
14; 136, the length, is 150.

    python3 time/callout_renum.py map        # the table
    python3 time/callout_renum.py apply F..  # renumber files in place

`apply` reads each file as it was at OLD_REV and maps every integer
in 42..136, an identifier's digits included (`st_42`), outside the
lines a file's entry in `KEEP` names (constants that are not pcs).
The map is mechanical: read the diff after it, and make by hand what
it cannot (the ranges that end at the old function, the roles, the
new pcs' cases). Do not run it again on a file edited since.
"""

import re
import subprocess
import sys

OLD_REV = 'ff75381'


def old_to_new(p):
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


# Per file: regular expressions of lines left as they are.
KEEP = {}

NUM = re.compile(r'(?<![0-9.])(\d+)(?![0-9]*\.[0-9])')


def renum_line(line):
    def f(m):
        return str(old_to_new(int(m.group(1))))
    return NUM.sub(f, line)


def apply(path):
    old = subprocess.run(['git', 'show', f'{OLD_REV}:{path}'], check=True,
                         capture_output=True, text=True).stdout
    keep = [re.compile(k) for k in KEEP.get(path, [])]
    out = []
    for line in old.splitlines(keepends=True):
        if any(k.search(line) for k in keep):
            out.append(line)
        else:
            out.append(renum_line(line))
    open(path, 'w').write(''.join(out))


def main():
    if len(sys.argv) >= 2 and sys.argv[1] == 'map':
        for p in range(137):
            if old_to_new(p) != p:
                print(p, old_to_new(p))
    elif len(sys.argv) >= 3 and sys.argv[1] == 'apply':
        for path in sys.argv[2:]:
            apply(path)
    else:
        print(__doc__)


if __name__ == '__main__':
    main()
