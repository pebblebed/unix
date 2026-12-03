# Copyright 2026 Pebblebed Management Company, LLC.
"""scheduler/sleepq_renum.py: the sleep queues' family renumbered from
the program whose requeue was the move alone (350 instructions) to
the program whose requeue is the body the kernel runs, the move share
by the channel key (363; PEB-1145).

What moved. The requeue's move share became

    if (c == d) count the waiters left;  else move them;

and the test, the count and the jump over the move stand before the
move: 13 instructions at 224..236 (the branch 224, `countSame`
225..235, the jump 236). So every old pc from 224 up is 13 more and
every pc below is as it was; no pc has two images. A range that
straddles 223 and 224 (the locks held, the requeue's channels and
indices) covers the new instructions when its ends are mapped, and
that is its meaning there. A range inside the move does not.

Run from the repository root, once:

    python3 scheduler/sleepq_renum.py map     # the map's one rule
    python3 scheduler/sleepq_renum.py show    # the diff it would make
    python3 scheduler/sleepq_renum.py apply   # rewrite the family

`apply` maps every integer in 224..350 that stands alone (not part
of a name, a larger number or a decimal) in the family's hand-written
modules, its two generators' sources and its simulators, outside the
program's listing (`progL`, printed anew by Lean) and the lines
`KEEP` protects. It refuses to run twice: it reads the old length in
sleepq_regen.py first. The generated modules (sleepq_data.lean,
sleepq_step.lean, sleepq_w1..3.lean) are not touched: run
sleepq_mkstep.py and sleepq_regen.py afterwards. Read the diff: the
script cannot know a constant that is not a pc.
"""

import difflib
import re
import sys

OLD_LEN = 350
NEW_LEN = 363
AT = 224
BY = 13

FILES = ['scheduler/sleepq.lean', 'scheduler/sleepq_frame.lean', 'scheduler/sleepq_list.lean',
         'scheduler/sleepq_inv.lean', 'scheduler/sleepq_tso.lean', 'scheduler/sleepq_wakers.lean',
         'scheduler/sleepq_cap.lean', 'scheduler/sleepq_kick.lean', 'scheduler/sleepq_mkstep.py',
         'scheduler/sleepq_regen.py', 'scheduler/sleepq_sim.py', 'scheduler/sleepq_kick_sim.py']

# Lines that hold numbers in the range that are not pcs.
KEEP = {
    'scheduler/sleepq_sim.py': [r'randrange\(', r'^SEED', r'seed'],
    'scheduler/sleepq_kick_sim.py': [r'randrange\(', r'^SEED', r'seed'],
}

NUM = re.compile(r'(?<![\w.])(\d+)(?![\w.]|\s*(?:CPUs|rounds|requeues|instructions\b(?! at)))')


def new_of(p):
    return p + BY if p >= AT else p


def port_line(line):
    def sub(m):
        p = int(m.group(1))
        return str(new_of(p)) if AT <= p <= OLD_LEN else m.group(0)
    return NUM.sub(sub, line)


def port(path):
    src = open(path).read()
    keep = [re.compile(k) for k in KEEP.get(path, [])]
    out, listing = [], False
    for line in src.split('\n'):
        if line.startswith('def progL'):
            listing = True
        elif listing and line.strip() == ']':
            listing = False
        if listing or any(k.search(line) for k in keep):
            out.append(line)
        else:
            out.append(port_line(line))
    return src, '\n'.join(out)


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'map'
    if cmd == 'map':
        print(f'old pc p < {AT}: p;  old pc p >= {AT}: p + {BY};  length {OLD_LEN} -> {NEW_LEN}')
        return
    if f'N = {OLD_LEN}' not in open('scheduler/sleepq_regen.py').read():
        sys.exit('sleepq_renum.py: the family is not at the old length; already applied?')
    for path in FILES:
        src, dst = port(path)
        if cmd == 'show':
            sys.stdout.writelines(difflib.unified_diff(src.splitlines(True), dst.splitlines(True), path, path))
        elif cmd == 'apply':
            open(path, 'w').write(dst)
        else:
            sys.exit(__doc__)


if __name__ == '__main__':
    main()
