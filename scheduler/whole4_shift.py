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
    # the pick's distance from runqueue3's (19 is 168)
    r'\+ 149\b',
    # a seat: a CPU of runqueue3's program in the related state `S`,
    # or `O`, a loop CPU's other seat
    r'\d+ ≤ \(S\.cpu (?:[^()]|\([^()]*\))*\)\.pc',
    r'\(S\.cpu (?:[^()]|\([^()]*\))*\)\.pc (?:=|≤|<|≠) \d+',
    r'\d+ ≤ O\.pc', r'(?<!\w)O\.pc (?:=|≤|<) \d+',
    r'RunQueue3\.prog \d+',
    # a lender, which runs runqueue3's listing
    r"\d+ ≤ \([\w']+\.ag [\w']+\)\.pc", r"\([\w']+\.ag [\w']+\)\.pc (?:=|≤|<|≠) \d+",
]
# Lines left alone by number, as the file stood before its port (the
# with-lenders family: lines of runqueue3's pcs, a lender's or its
# enqueue's, which did not move).
KEEP_AT = {
    'whole4_sim.py': [34, 35, 45, 202, 204, 206, 325, 326, 328, 329, 337],
    'whole4_jn.lean': [31],
    'whole4_jp.lean': [341, 348, 349],
    'whole4_jw.lean': [452, 453, 454, 455, 456, 534, 539, 542, 581],
    'whole4_jl.lean': [248, 282, 327, 590],
    'whole4_jy.lean': [402],
    'whole4_ju.lean': [25, 286],
    'whole4_lj.lean': [82],
    'whole4_lh.lean': [54, 179, 380, 506],
    'whole4_le.lean': [33, 34, 39, 44, 104] + list(range(136, 229)) + [454, 522, 588, 631],
    'whole4_lk.lean': [98] + list(range(130, 230)),
    'whole4_lc.lean': [54, 57, 337, 338] + list(range(382, 428)) + [553, 554, 557, 798, 901],
    'whole4_ly.lean': [138, 191, 192, 221, 226],
    'whole4_lz.lean': [17],
    'whole4_lv.lean': [29, 40, 100, 107, 124],
    'whole4_lr.lean': [88, 137, 207, 238, 240, 273],
    'whole4_li.lean': [60, 61, 69, 182, 186, 196, 359, 386, 402],
    'whole4_lw.lean': [122],
    'whole4_lq.lean': [87],
    'whole4_ls.lean': [22, 23, 24, 25, 62, 65, 66, 67, 321, 322, 323, 336],
}
SPANS = {
    'whole4_prio.lean': [r'hpc149'],
    'whole4_lc.lean': [r'walk187'],
}

TOKEN = re.compile(r'(?:(?<![\w.])|(?<=\.\.))\d+(?!\w|\.\d|\s*\*\s*n\b)|(?<=[A-Za-z_])\d+\b')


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
    at = set(KEEP_AT.get(name, []))
    out = []
    for i, line in enumerate(text.splitlines(keepends=True), 1):
        if i in at or any(k.search(line) for k in keeps):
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
