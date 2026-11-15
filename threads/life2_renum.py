# Copyright 2026 Pebblebed Management Company, LLC.
"""threads/life2_renum.py: threads/life2.lean's program over the
capped allocation, and the map from its old pcs to its new.

2026-11-15 (PLAN.md, S4's lifetime list, item (9)): life2.lean's
program took threads/thread_alloc.lean's `alloc` and `free`, the
allocation before the cap on threads (400 instructions). It takes
`allocCap` and `freeCap` now (439):

* thread_free gains the count's drop after its push: 11
  instructions at 57..67, inserted before the old 57;
* thread_alloc gains the count's take and its test (80..93) before
  the pop, and, where the old bad path was (the prim
  `thread_cache_empty`, old 99), the drop of the place no unit was
  found for (124..134), the else arm's THREAD_NONE (137) and the
  name's test (138, 139).

The map (`old_to_new`): old 0..56 stay; 57..68 move by 11; 69..98
by 25; 99 has no image (the prim is gone; its place is the drop's);
100 is 135; 101..400 move by 39 (400, the program's end, is 439).

Run from the repository root:

    python3 threads/life2_renum.py listing   # the new progL, printed
    python3 threads/life2_renum.py at        # threads/life2_at.lean
    python3 threads/life2_renum.py map       # the map, as a table
    python3 threads/life2_renum.py apply F.. # renumber files in place

`apply` reads each file as it was at OLD_REV and maps every integer
in 57..400, an identifier's digits included (`t58`, `at_154`,
`hc.c84`), by `old_to_new`, outside the protected spans in `KEEP`
(pcs of scheduler/whole2.lean's and loop.lean's programs, constants
that are not pcs), then makes the file's fix-ups in `POST` (an
offset over unmoved pcs, the windows, which are recomputed). Read the
diff after it: the map is mechanical and the protected spans are
found by reading.

Run once, 2026-11-15, on: threads/life2_inv, _frame, _sched, _cache,
_tok, _tok_tac, _tok_w1, _tok_w2, _tok_step, _step_tac, _step_w1,
_step_w2, _step, _thm, _tso_prog, _tso_thm, _tso_stab, _tso (.lean),
arch/x86_64/hal/fpu_life.lean, fpu_life_tso.lean, threads/
life2_sim.py and arch/x86_64/hal/fpu_life_sim.py; life2_queue.lean
names no pc of this program and was left. threads/life2.lean's
listing and life2_at.lean are `listing` and `at`; the rest of
life2.lean (LEN, `phi`, the classes, the locals) by hand. Then by
hand, the cases the map cannot make: life2_cache.lean's three new
lock sections (fifteen instructions by name); the token's hand `ct`
(life2_tok.lean's `fct`, `ctW`; life2_thm.lean's `firm`;
life2_sim.py's `firm`, `ctW`) not held at 137, where the local is
stale until the capped answer clears it, with its step theorem `t137`
(life2_tok_w1.lean) and its place in `tX`; the counts in the
docstrings; the simulator's THREADS_MAX for a run. Do not run
`apply` again on a file edited since: it starts from OLD_REV.
"""

import re
import subprocess
import sys

OLD_LEN = 400
NEW_LEN = 439


def old_to_new(p):
    """The new pc of old pc p, or None (old 99, the bad path's prim)."""
    if p <= 56:
        return p
    if p <= 68:
        return p + 11
    if p <= 98:
        return p + 25
    if p == 99:
        return None
    if p == 100:
        return 135
    return p + 39


LINE = re.compile(r'^ +(\..*?),?   -- (\d+)$')


# The tree the old program is read from: the last commit before this
# change (a shallow clone has it).
OLD_REV = 'e7b5d7a'


def listing(path, start_marker, rev=None):
    """The instructions of a `-- N` listing after start_marker, in the
    working tree or at a revision."""
    if rev is None:
        text = open(path).read()
    else:
        text = subprocess.run(['git', 'show', '%s:%s' % (rev, path)], check=True,
                              capture_output=True, text=True).stdout
    out = {}
    on = False
    for ln in text.split('\n'):
        if start_marker in ln:
            on = True
            continue
        if on:
            m = LINE.match(ln.rstrip('\n'))
            if m:
                out[int(m.group(2))] = m.group(1)
            elif ln.strip().startswith(']'):
                break
    return out


def retarget(txt, f):
    """An instruction's text with its target moved by f."""
    m = re.match(r'^(\.br .*\) |\.br \.tt |\.jmp |\.ctxinit \(\.var "t"\) )(\d+)$', txt)
    if m:
        return m.group(1) + str(f(int(m.group(2))))
    return txt


def from_alloc(txt):
    """thread_alloc.lean's instruction in life2.lean's names
    (life2.lean's `renC`, `renCW`)."""
    txt = txt.replace('(.var "t")', '(.var "ct")')
    txt = txt.replace('.assign "t" ', '.assign "ct" ')
    txt = txt.replace('"lk_next"', '"tc_next"').replace('"lk_owner"', '"tc_owner"')
    txt = txt.replace('"cnext"', '"reap_next"')
    return txt.replace('(.sym "THREADS_MAX" THREADS_MAX)', '(.sym "THREADS_MAX" THREADS_MAX)')


def new_listing():
    old = listing('threads/life2.lean', 'def progL : List Instr :=', OLD_REV)
    ta = listing('threads/thread_alloc.lean', 'theorem prog_eq : prog =')
    assert len(old) == OLD_LEN, len(old)
    new = {}
    for p, txt in old.items():
        q = old_to_new(p)
        if q is None or p == 98:
            continue
        new[q] = retarget(txt, old_to_new)
    # freeCap's drop: thread_alloc.lean's 105..115 at 57..67
    for p in range(105, 116):
        new[p - 48] = retarget(from_alloc(ta[p]), lambda t: t - 48)
    # allocCap's take and test: thread_alloc.lean's 27..40 at 80..93;
    # its drop, else arm and name test: 70..86 at 123..139
    for p in list(range(27, 41)) + list(range(70, 87)):
        new[p + 53] = retarget(from_alloc(ta[p]), lambda t: t + 53)
    assert sorted(new) == list(range(NEW_LEN)), sorted(set(range(NEW_LEN)) - set(new))
    return [new[p] for p in range(NEW_LEN)]


def cmd_listing():
    ins = new_listing()
    for p, t in enumerate(ins):
        sep = ',' if p + 1 < len(ins) else ''
        print('    %s%s   -- %d' % (t, sep, p))


def cmd_at():
    ins = new_listing()
    print('''-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2

/-!
# threads/life2_at.lean

threads/life2.lean's program by pc: one lemma per instruction, so a
step looks its instruction up without walking the %d-instruction
listing (generated from `progL` by threads/life2_renum.py;
threads/thread_alloc_inv.lean has the same for its program), and the
step of a CPU at a known pc as a tactic (`sstep hp N`).
-/

set_option warningAsError true

namespace Threads.Life2
open Model

set_option maxRecDepth 100000
''' % NEW_LEN)
    for p, t in enumerate(ins):
        print('theorem at_%d : prog[%d]? = some (%s) := by rw [prog_eq]; rfl' % (p, p, t))
    # the rest of the file (the `sstep` tactic) as it is
    old = open('threads/life2_at.lean').read().split('\n')
    last = max(i for i, ln in enumerate(old) if ln.startswith('theorem at_'))
    print('\n'.join(old[last + 1:]), end='')


def cmd_map():
    runs = []
    for p in range(OLD_LEN + 1):
        q = old_to_new(p)
        d = None if q is None else q - p
        if runs and runs[-1][2] == d and runs[-1][1] == p - 1:
            runs[-1][1] = p
        else:
            runs.append([p, p, d])
    for a, b, d in runs:
        print('old %3d..%3d  %s' % (a, b, 'gone' if d is None else '+%d' % d))


# Fix-ups after the map, per file: (text, replacement), each text
# occurring once in the renumbered file. For what the map cannot know:
# an offset over unmoved pcs, a range that now holds new instructions.
POST = {
    'threads/life2_sim.py': [
        ("(105 <= pc <= 147 and l('ct') == t)",
         "((105 <= pc <= 136 or 138 <= pc <= 147) and l('ct') == t)"),
        ("if 105 <= pc <= 147: need('ctW'", "if 105 <= pc <= 136 or 138 <= pc <= 147: need('ctW'"),
    ],
    # the windows are recomputed, not mapped: the reaper's window
    # (old 66..70) ends at the take's fetch-add (81), and the count's
    # three stores open windows of their own
    'threads/life2_tso_stab.lean': [
        ('instructions that do not drain: 272 of the 439 pcs',
         'instructions that do not drain: 240 of the 439 pcs'),
        ('    (77 ≤ pc ∧ pc ≤ 95) ∨ (104 ≤ pc ∧ pc ≤ 109) ∨ (142 ≤ pc ∧ pc ≤ 153) ∨\n',
         '    (65 ≤ pc ∧ pc ≤ 66) ∨ (77 ≤ pc ∧ pc ≤ 81) ∨ (89 ≤ pc ∧ pc ≤ 91) ∨\n'
         '    (104 ≤ pc ∧ pc ≤ 109) ∨ (132 ≤ pc ∧ pc ≤ 133) ∨ (142 ≤ pc ∧ pc ≤ 153) ∨\n'),
    ],
    'threads/life2_inv.lean': [
        ("26 at 43..69 (the cache's push; 69 is `rz =\nrn`); p - 32 at 70..78; p - 146 at the exit's "
         "190..200; 55 at\n201..203 (the exit's choices of the loop's arms); 0 elsewhere. There\nis one copy of `schedule`, so an exiting thread is known in it by its\nrole:",
         "26 at 43..69 (the cache's push and the\nlive count's drop; 69 is `rz = rn`); p - 43 at "
         "70..78; p - 146 at\nthe exit's 190..200; 55 at 201..203 (the exit's choices of the\n"
         "loop's arms); 0 elsewhere. There is one copy of `schedule`, so an\nexiting thread is known in it by its\nrole:"),
        ('then p - 32', 'then p - 43'),
    ],
}

# Protected spans, per file: regular expressions whose matches are
# left as they are (pcs of other programs, constants that are not
# pcs). Filled in by reading each file.
# Pcs of scheduler/whole2.lean's and loop.lean's programs, as the
# family writes them (`lpc p`, the states `a` and `b` beneath).
KEEP_LOOP = [r'lpc p (?:≤|=|≠|<) \d+', r'\d+ (?:≤|<) lpc p',
             r'\((?:a|b)\.cpu \w\)\.pc (?:=|<|≤) \d+', r'\d+ ≤ \((?:a|b)\.cpu \w\)\.pc',
             r'show phi \(\w\.cpu \w\)\.pc = \d+',
             r'Whole2\.prog\[[^\]]*\]\? = some \(Instr\.ctxinit \(\.var "t"\) \d+', r'phi \(c\.ctx \(\(c\.cpu k\)\.l "next"\)\)\.pc = \d+',
             r'hl\d+', r'\(a\.cpu k\)\.pc (?:<|≤) \d+', r'\d+ ≤ \(a\.cpu k\)\.pc', r'hb\d+',
             r'Scheduler\.Whole2\.phi p = \d+', r'p < 239']

KEEP = {
    'threads/life2_sched.lean': KEEP_LOOP,
    'arch/x86_64/hal/fpu_life_sim.py': [r'else 200'],
    'threads/life2_sim.py': [r'W2\(\d+\)', r'in 200 runs', r'randrange\(200', r'else 200',
                               r'runs >= 100'],
    'threads/life2_tso_prog.lean': KEEP_LOOP,
    'threads/life2_tso_thm.lean': KEEP_LOOP,
    'threads/life2_tso_stab.lean': KEEP_LOOP,
    'threads/life2_tso.lean': KEEP_LOOP,
    'threads/life2_inv.lean': [r'lpc p ≤ \d+', r'lpc p = \d+', r'\d+ ≤ lpc',
                               r'98 exits, 92 frees, 85 records', r'68 pcs', r'= 68 :'],
}
KEEP_ALL = [
    r'x86_64',
    r'x86',
    r'18446744073709551616',
    r'WAKE_LINK_PENDING" 65',
    r'MAX_CPUS" 8',
    r'Copyright 2026',
    r'20\d\d-\d\d-\d\d',
]

NUM = re.compile(r'(?<![0-9])([0-9]+)(?![0-9])')


def renum_text(txt, keep):
    spans = []
    for pat in KEEP_ALL + keep:
        for m in re.finditer(pat, txt):
            spans.append((m.start(), m.end()))

    def kept(i):
        return any(a <= i < b for a, b in spans)

    out = []
    last = 0
    for m in NUM.finditer(txt):
        v = int(m.group(1))
        if 57 <= v <= OLD_LEN and not kept(m.start()):
            q = old_to_new(v)
            if q is None:
                raise SystemExit('old pc 99 at offset %d: map it by hand' % m.start())
            out.append(txt[last:m.start()])
            out.append(str(q))
            last = m.end()
    out.append(txt[last:])
    return ''.join(out)


def old_text(path):
    return subprocess.run(['git', 'show', '%s:%s' % (OLD_REV, path)], check=True,
                          capture_output=True, text=True).stdout


def cmd_apply(files):
    """Each file as it was at OLD_REV, renumbered, then its fix-ups."""
    for f in files:
        new = renum_text(old_text(f), KEEP.get(f, []))
        for a, b in POST.get(f, []):
            if new.count(a) != 1:
                raise SystemExit('%s: %r occurs %d times' % (f, a, new.count(a)))
            new = new.replace(a, b)
        open(f, 'w').write(new)


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'map'
    if cmd == 'listing':
        cmd_listing()
    elif cmd == 'at':
        cmd_at()
    elif cmd == 'map':
        cmd_map()
    elif cmd == 'apply':
        cmd_apply(sys.argv[2:])
    else:
        raise SystemExit(__doc__)
