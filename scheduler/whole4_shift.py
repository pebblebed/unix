# Copyright 2026 Pebblebed Management Company, LLC.
"""scheduler/whole4_shift.py: the map from the pcs of
scheduler/whole4.lean's program before the pick limited by level
(Linear PEB-726; 284 instructions, the listing of 2026-12-10) to its
pcs since (299), and the port of a module by it.

The limit's 15 instructions (scheduler/runqueue3.lean, `limit`)
stand between the drain and the selection, at 142 to 156. So:

    0 .. 141      stay
    142 .. 284    move by 15  (142, `choose nc`, is 157; 217, ENTRY,
                  is 232; 284, the program's end, is 299)

One number has two meanings in the old listing: 142 is `choose nc`
and also where the drain's last jumps land. The first moves (157);
the second stays (142 is now the limit's first instruction, the
first after the drain). The port moves every 142; where a module
means "the first pc after the drain" it is restored by hand.

Run from the repository root:

    python3 -I scheduler/whole4_shift.py map
    python3 -I scheduler/whole4_shift.py show FILE...   # the diff
    python3 -I scheduler/whole4_shift.py port FILE...   # in place

`port` rewrites FILE: every integer in 142..284, the digits that end
an identifier included (`at_216`, `h173`), moved by 15, outside the
lines that match an entry of `KEEP` for the file and the matches of
its entry in `SPANS`. Protected: pcs of other programs (Whole3's,
which did not move; runqueue3's, of which only the last moved by
one; loop.lean's) and constants that are not pcs. It is mechanical;
the protected lines are found by reading, and what the limit's
instructions need of a module is written by hand. Do not run `port`
twice on a file: it does not know it has been there.
"""

import difflib
import re
import sys

LO, HI, BY = 142, 284, 15

# Lines left alone, by file (regular expressions, searched in the line).
KEEP_ALL = [
    r'maxRecDepth', r'maxHeartbeats', r'Copyright',
]
KEEP = {
}
# Spans left alone inside a line that is otherwise ported, by file.
SPANS_ALL = [
    r'Whole3\.prog\[[^\]]*\]', r'PEB-\d+', r'whole3[_a-z]*', r'Whole3', r'RunQueue[23]', r'runqueue[23][_a-z]*',
    r'20\d\d-\d\d-\d\d',
    r'\d+ ≤ phi p', r'phi p (?:=|≤|<) \d+', r"whole3's [0-9, and]+",
    # a state of Whole3's program, by the names the family gives it
    r'\d+ ≤ \(a3?\.cpu \w+\)\.pc', r'\(a3?\.cpu \w+\)\.pc (?:=|≤|<) \d+',
]
SPANS = {
    'whole4_prio.lean': [r'hpc149'],
}

TOKEN = re.compile(r'(?<![\w.])\d+(?![\w.]|\s*\*\s*n\b)|(?<=[A-Za-z_])\d+\b')


def shift(p):
    return p + BY if LO <= p <= HI else p


def port_line(line, spans):
    keep = []
    for sp in spans:
        for m in re.finditer(sp, line):
            keep.append((m.start(), m.end()))

    def repl(m):
        if any(a <= m.start() < b for a, b in keep):
            return m.group(0)
        return str(shift(int(m.group(0))))
    return TOKEN.sub(repl, line)


def port_text(name, text):
    keeps = [re.compile(k) for k in KEEP_ALL + KEEP.get(name, [])]
    spans = SPANS_ALL + SPANS.get(name, [])
    out = []
    for line in text.splitlines(keepends=True):
        if any(k.search(line) for k in keeps):
            out.append(line)
        else:
            out.append(port_line(line, spans))
    return ''.join(out)


def main():
    if len(sys.argv) < 2 or sys.argv[1] not in ('map', 'show', 'port'):
        sys.exit(__doc__)
    if sys.argv[1] == 'map':
        print(f'0..{LO - 1} stay; {LO}..{HI} move by {BY} ({LO} is {LO + BY}, {HI} is {HI + BY})')
        return
    for path in sys.argv[2:]:
        name = path.rsplit('/', 1)[-1]
        old = open(path).read()
        new = port_text(name, old)
        if sys.argv[1] == 'show':
            sys.stdout.writelines(difflib.unified_diff(old.splitlines(keepends=True),
                                                       new.splitlines(keepends=True), path, path, n=0))
        else:
            open(path, 'w').write(new)
            print(f'{path}: {sum(a != b for a, b in zip(old.splitlines(), new.splitlines()))} lines')


if __name__ == '__main__':
    main()
