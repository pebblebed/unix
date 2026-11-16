# Copyright 2026 Pebblebed Management Company, LLC.
"""scheduler/whole3_renum.py: from the second family's modules to the
third's, the scheduler loop with the wake list's drain in batches
(scheduler/whole3.lean; PLAN.md, X12b), and the map from
scheduler/whole2.lean's pcs to whole3.lean's.

whole2.lean's drain takes its CPU's whole list and walks it (239
instructions). whole3.lean's takes the remainder a pass before it
left, or the list when there is none, walks at most DRAIN_BATCH
threads of it, leaves the rest and asks for another pass (249):

* 70, 71, 73 and 74 are new around the old exchange (72): the
  exchange of the remainder's word into `wr`, its test, and the
  test's two arms' ends (the jump after the list's exchange; the
  remainder taken as the chain);
* 75 is new: the count's zero; the loop's test (old 71, now 76) also
  tests the count;
* 112 is new: the count's increment, after the advance (111);
* 114 to 117 are new after the loop: the remainder stored, its test,
  the call that asks for the next pass, the arm's jump.

The map (`old_to_new`): 0..69 stay; 70 is 72; 71 is 76; 72..106 move
by 5; 107 is 113; 108..239 move by 10 (239, the program's end, is
249). The pass's entry, which was the exchange at 70, is 70 still:
where a module means the entry by its 70, that is kept (`ENTRY70`) or
restored by hand.

The second family's modules and simulators were deleted in X12g,
once the kernel's drain was the third's; `port` reads a source, so
take one from git before X12g (git show ec2d762:scheduler/whole2_w.lean
> /tmp/whole2_w.lean). `map` reads nothing and still runs.

Run from the repository root:

    python3 scheduler/whole3_renum.py map           # the map
    python3 scheduler/whole3_renum.py port SRC DST  # a twin
    python3 scheduler/whole3_renum.py show SRC      # the diff

`port` reads SRC, a module of the second family, and writes DST: every
integer in 70..239, an identifier's digits included (`B108`, `t182`),
mapped by `old_to_new`, outside the lines the source's entry in `KEEP`
protects and the matches of its entry in `SPANS` (pcs of
scheduler/loop.lean's program, which does not change, and constants
that are not pcs), and the families' names
renamed (`RENAME`: whole2 to whole3, loop_irq2 to loop_irq3, ...).
With `OFF=n` in the environment the pcs of a program that has
whole2's at an offset are mapped instead: an integer v with v - n in
70..239. Read the diff after it: the map is mechanical, the protected
lines are found by reading, and what the drain's ten new instructions
need is written by hand. Do not run `port` again onto a twin edited
since: it starts from SRC.
"""

import os
import re
import sys

OLD_LEN = 239
NEW_LEN = 249
OFF = int(os.environ.get('OFF', '0'))
# A second, larger offset of the same program's tail (fpu_defer.lean's
# hook before the switch): for the pcs past the first offset's range.
OFF2 = int(os.environ.get('OFF2', '0'))


def old_to_new(p):
    if p <= 69:
        return p
    if p == 70:
        return 72
    if p == 71:
        return 76
    if p <= 106:
        return p + 5
    if p == 107:
        return 113
    return p + 10


# Per file: regular expressions; a line that matches one is left as it
# was. Found by reading each file's `show`.
KEEP = {
    # whole.lean's pcs (the first family's program) and loop.lean's.
    'scheduler/whole2_sim.py': [r'range\(223', r'old2new\(', r'len\(prog\) == 119',
                                r'^    if .*<= p <= .*: return', r'^    if p == 211',
                                r'^    return p - 104'],
    # runqueue2.lean's program, a stall's length, the slice.
    'scheduler/whole2_rq_sim.py': [r'len\(prog\) == 143', r'randrange\('],
    'scheduler/whole2_d_sim.py': [r'randrange\('],
    'scheduler/loop_irq2_sim.py': [r'^TS = 150'],
}

# Per file: regular expressions whose matches are left as they were
# inside a line that is otherwise mapped (an abstract pc of loop.lean's
# program beside a pc of this one, a name that holds a pc of the first
# family's program).
SPANS = {
    'scheduler/whole2_r.lean': [r'phi \w+ = \d+', r'\(a\.cpu \w+\)\.pc = \d+', r'phi_eq_\d+',
                                r'ans_\d+', r'h131', r'\.ctxinit \(\.var "t"\) 91', r'= p - \d+',
                                r'then p - \d+', r'then \d+$', r'^  else p - \d+'],
    'scheduler/loop_tso2.lean': [r'\.pc = 91\b'],
    'scheduler/whole2_rf.lean': [r'h131', r'\.ctxinit \(\.var "t"\) 91'],
}

# The modules whose every 70 is the pass's entry (the goal of "a CPU
# reaches its drain", the first pc of `schedule` past the arrivals):
# there 70 stays 70, the remainder's exchange, and is not the list's
# exchange at 72.
ENTRY70 = ['scheduler/loop_irq2.lean', 'scheduler/root_live2.lean', 'scheduler/root_fair2.lean',
           'scheduler/whole2_live_tso.lean', 'scheduler/whole2_qt.lean',
           'scheduler/whole2_qv.lean', 'scheduler/whole2_qf.lean']

# The same in every file: an abstract pc of scheduler/loop.lean's
# program (what `phi` maps to, the abstract CPU's pc) and the names
# that hold one.
EVERY = [r'phi (\w+|\([^)]*\)\.pc) (=|≤|≠|<) \d+', r'\d+ (≤|<) phi\b',
         r'\(a\.cpu \w+\)\.pc (=|≤|≠|<) \d+', r'\d+ (≤|<) \(a\.cpu \w+\)\.pc', r'phi_eq_\d+',
         r'phi_tbl\d+', r'ans_\d+']

PHI_VAL = re.compile(r'phi (\w+|\([^)]*\)\.pc) (=|≤|≠|<) \d+|\d+ (≤|<) phi (\w+|\([^)]*\)\.pc)'
                     r"|p0' := \d+|rm\.φ \d+ = \d+"
                     r'|\(a\.cpu \w+\)\.pc (=|≤|≠|<) \d+|\d+ (≤|<) \(a\.cpu \w+\)\.pc'
                     r'|\(a\.ctx \(\(c\.cpu \w+\)\.l "\w+"\)\)\.pc (=|≤|≠|<) \d+'
                     r'|phi \(\w+\.ctx \(\(\w+\.cpu \w+\)\.l "\w+"\)\)\.pc (=|≤|≠|<) \d+'
                     r'|W2\(\d+\)')
INT = re.compile(r'(?<![0-9.])(?<!x)(\d+)(?![0-9]*\.[0-9])')


def map_line(ln, spans=(), entry=False, off=None):
    off = OFF if off is None else off

    def f(m):
        v = int(m.group(1))
        if entry and v - off == 70:
            return m.group(1)
        if 70 <= v - off <= OLD_LEN:
            return str(old_to_new(v - off) + off)
        if off and OFF2 and OLD_LEN < v - off and v - OFF2 <= OLD_LEN:
            return str(old_to_new(v - OFF2) + OFF2)
        return m.group(1)
    held = []

    def hold(m):
        held.append(m.group(0))
        return '\x00%d\x00' % (len(held) - 1)
    for sp in spans:
        ln = sp.sub(hold, ln)
    if OUTER and off:
        # the value of an outer program's `phi` is a pc of whole2's
        def inner(m):
            held.append(map_line(m.group(0), (), entry, 0))
            return '\x00%d\x00' % (len(held) - 1)
        ln = PHI_VAL.sub(inner, ln)
    ln = INT.sub(f, ln)
    while '\x00' in ln:
        ln = re.sub('\x00(\\d+)\x00', lambda m: held[int(m.group(1))], ln)
    return ln


RENAME = [('whole2', 'whole3'), ('Whole2', 'Whole3'), ('loop_irq2', 'loop_irq3'),
          ('loop_tso2', 'loop_tso3'), ('loop_ipi2', 'loop_ipi3'), ('root_live2', 'root_live3'),
          ('root_fair2', 'root_fair3'), ('loop_tso_sim', 'loop_tso3_sim')]


# With `OUTER=1`: a program built over whole2's (arch/x86_64/hal/
# fpu_loop.lean, fpu_defer.lean, threads/life2.lean and what is proved
# of them). There `a` is the state of whole2's program and `b` of
# scheduler/loop.lean's: a line that names `a` or whole2's program and
# not the outer state `c` has whole2's own pcs (no offset), and only
# `b`'s are abstract.
OUTER = os.environ.get('OUTER', '') == '1'
OUTER_EVERY = [r'\(b\.cpu \w+\)\.pc (=|≤|≠|<) \d+', r'\d+ (≤|<) \(b\.cpu \w+\)\.pc',
               r'\(b\.ctx [^)]*\)\.pc (=|≤|≠|<) \d+',
               r'lpc (\w+|\([^)]*\)\.pc) (=|≤|≠|<) \d+', r'\d+ (≤|<) lpc\b',
               r'Whole2\.phi (\w+|\([^)]*\)\.pc) (=|≤|≠|<) \d+']


def outer_off(ln):
    inner = 'a.cpu' in ln or 'a.ctx' in ln or 'Whole2' in ln
    return 0 if inner and 'c.cpu' not in ln and 'c.ctx' not in ln else OFF


def port(src, dst=None):
    keep = [re.compile(k) for k in KEEP.get(src, [])]
    spans = [re.compile(k) for k in (OUTER_EVERY if OUTER else EVERY) + SPANS.get(src, [])]
    out = []
    changed = []
    for i, ln in enumerate(open(src).read().split('\n')):
        new = ln if any(k.search(ln) for k in keep) else map_line(
            ln, spans, src in ENTRY70, outer_off(ln) if OUTER else None)
        if new != ln:
            changed.append((i + 1, ln, new))
        for a, b in RENAME:
            new = new.replace(a, b)
        out.append(new)
    if dst:
        open(dst, 'w').write('\n'.join(out))
    return changed


def main():
    cmd = sys.argv[1]
    if cmd == 'map':
        for p in range(70, OLD_LEN + 1):
            print(p, old_to_new(p))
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
