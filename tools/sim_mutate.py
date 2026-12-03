# Copyright 2026 Pebblebed Management Company, LLC.
"""Do the simulators' checks bite? Mutation testing of the eight.

Each simulator reads its module's program from the Lean text and
checks the invariant's clauses after every step. Seven are Python;
devices/tty/tty_rw_sim.lean is Lean, compiled, and is run once per
mutant (LeanSim below): it prints its program, and takes the
mutant as edits on standard input. This harness loads
that program as the simulator does, makes mutants of it, one change
each, and runs every mutant under the simulator's own plain random
runs with a fixed seed and a fixed budget of steps. A mutant is
KILLED when a clause or assertion of the simulator fails (the first
one, and the step), SURVIVED when the budget runs out with every
check holding, and CRASHED when the simulator throws something that
is not a check (a key error, an undefined rank).

The changes, enumerated in pc order so that mutant k of a simulator
is the same every run:
  delete   the instruction becomes a step that only advances the pc
           (not made of an instruction that is one already);
  swap     with the next one, when neither is the target of a branch,
           a jump, a context or a switch's return, and neither is a
           step that only advances the pc;
  value    a store's or an exchange's value becomes 0, or one of the
           two locals last written above it in the text;
  negate   a branch's condition is negated (its two targets swap);
  retarget a jump's target moves by one, down and up.

What a survivor means is in tools/sim_mutate_report.md. From the
repository root:
  python3 tools/sim_mutate.py --all              every simulator
  python3 tools/sim_mutate.py sleepq xcall       some of them
  python3 tools/sim_mutate.py sleepq --list      the mutants only
  python3 tools/sim_mutate.py sleepq --mutant 17 one, with its outcome
  python3 tools/sim_mutate.py --all --write      and rewrite the report
  python3 tools/sim_mutate.py vnode --write      rewrite its parts only
  python3 tools/sim_mutate.py vnode --only 3,17 --deep --json P   some
A run of some of them checks their rows of the report's counts; with
--write (or --report-from PREFIX NAME, from a run's --json PREFIX) it
rewrites their budget lines, rows and sections and leaves the rest.
"""
import ast
import contextlib
import hashlib
import importlib.util
import io
import multiprocessing
import os
import re
import signal
import subprocess
import sys
import time
import traceback

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPORT = os.path.join(ROOT, 'tools', 'sim_mutate_report.md')
NOPS = ('.prim', '.label', '.fence')
TIMEOUT = 600          # seconds; a mutant over it is CRASHED (timeout)


class Kill(Exception):
    """A check of the simulator failed (raised by the harness where
    the simulator records a failure instead of raising one)."""
    def __init__(self, clause, msg=''):
        super().__init__(clause)
        self.clause, self.msg = clause, msg


class Timeout(Exception):
    pass


# --- The step hook: counts steps and remembers the state -------------

class Hook:
    """Wraps a simulator's step function. Counts the steps of the
    current run, keeps the objects a fingerprint of the end state is
    taken from, and, in the coverage run of the unmutated program,
    what each pc did."""
    def __init__(self):
        self.run, self.steps, self.cover = 0, 0, None
        self.prints = []
        self.main_g, self.state, self.cpus = None, None, {}

    def begin(self, r):
        self.run, self.steps = r, 0
        self.main_g, self.state, self.cpus = None, None, {}

    def end(self):
        self.prints.append(fingerprint(self))


H = Hook()


def canon(x):
    if isinstance(x, dict):
        return '{' + ','.join(f'{canon(k)}:{canon(v)}' for k, v in
                              sorted(x.items(), key=lambda kv: repr(kv[0]))) + '}'
    if isinstance(x, (list, tuple)):
        return '[' + ','.join(canon(v) for v in x) + ']'
    if hasattr(x, '__dict__'):
        return canon(vars(x))
    return repr(x)


def fingerprint(h):
    text = canon(h.state) + canon(h.cpus)
    return hashlib.sha1(text.encode()).hexdigest()[:12]


# --- The eight, and how each is driven -------------------------------
#
# Each entry: the file; the name of its step function; how to read
# (memory, cpu, state) from that function's arguments; how to
# evaluate an expression and read a CPU's pc and locals; the driver,
# which runs the budget; the budget in words.

def mem_gc(args):              # step(g, c, v)
    return args[0], args[1], args[0]

def mem_sk(args):              # step(s, k, v), s a dict
    s, k = args[0], args[1]
    return s['g'], s['cpu'][k], s

def mem_obj(args):             # step(s, k, v), s an object
    s, k = args[0], args[1]
    return s.g, s.cpu[k], s

def mem_vnode(args):           # step(prog, g, c, v)
    return args[1], args[2], args[1]


def drive_sleepq(m, prog, deep=False):
    def chk(name, ok, info=None):
        if not ok:
            raise Kill(name, repr(info) if info is not None else '')
    m.chk = chk
    for r in range(160 if deep else 40):
        H.begin(r)
        m.run([2, 3, 4, 4][r % 4], 2000, (2000 if deep else 1000) + r)
        H.end()


def drive_whole(m, prog, deep=False):
    for r in range(8 if deep else 4):
        H.begin(r)
        m.one_run((2000 if deep else 1000) + r, 1 + r % m.NCPU, 40000 if deep else 20000)
        H.end()


def drive_xcall(m, prog, deep=False):
    import random
    rng = random.Random(1 if deep else 20261110)
    for r in range(160 if deep else 40):
        H.begin(r)
        m.run_plain(rng, rng.randrange(2, 6), 6000)
        H.end()


def drive_adaptive(m, prog, deep=False):
    stats = {'wakes': 0, 'bad': 0, 'blocks': 0, 'away': 0, 'resumed': 0}
    for r in range(32 if deep else 8):
        H.begin(r)
        m.one_run((2000 if deep else 1000) + r, (1, 2, 3, 4, 4, 3, 4, 4)[r % 8], 20000, stats)
        H.end()
    if 0 in (stats['wakes'], stats['blocks'], stats['away'], stats['resumed']):
        raise Kill('main: an event never happened', repr(stats))


KVA_SEEDS = (1, 2, 3, 4, 5, 6, 7, 34)
KVA_DEEP = tuple(range(8, 34)) + tuple(range(35, 40)) + (34,)

def drive_kva(m, prog, deep=False):
    total = {}
    for r, seed in enumerate(KVA_DEEP if deep else KVA_SEEDS):
        H.begin(r)
        ev_count, _ = m.run(seed, 1 + seed % 8, 40000)
        H.end()
        for a, b in ev_count.items():
            total[a] = total.get(a, 0) + b
    zero = [a for a, b in total.items() if b == 0]
    if zero:
        raise Kill('main: an event never happened', ', '.join(zero))


def drive_thread(m, prog, deep=False):
    tot = dict(exits=0, frees=0, waits=0)
    for seed in (range(5, 25) if deep else range(5)):
        H.begin(seed)
        st, _ = m.one_run(seed, 50000, False)
        H.end()
        for x in tot:
            tot[x] += st[x]
    if min(tot.values()) == 0:
        raise Kill('main: an event never happened', repr(tot))


VNODE_SEEDS = tuple(range(2, 14))
VNODE_DEEP = (6, 7, 8, 9)

def drive_vnode(m, prog, deep=False):
    # seed 2 first: at 120000 steps seed 1 no longer reaches a get from
    # a mount's covered word or a path up through a mount (vnode.lean's
    # 598 instructions, with the lookups and vfs_path_of). A run's
    # clauses kill at once; its check that every event happened is
    # over the seeds together, the next seed run only while a kind is
    # missing: the rarest kinds happen once or twice a run, and a
    # mutant that only moves the run (an added step) missed one by
    # chance, which killed gaps (X15). A path up through a mount comes
    # 0 to 5 times a seed, none in 6 of seeds 2 to 13: over seeds 2 to
    # 5 a mutant that changed nothing of it missed it once in 16, so
    # the check spans seeds 2 to 13. F4d's walk over links (698
    # instructions) keeps this workload: its new events (a link mid-path
    # and at the end, absolute and relative, forty frames open, the
    # forty-first refused, a dangling target) all come by seed 6 (X16).
    missing = None
    for r, seed in enumerate(VNODE_DEEP if deep else VNODE_SEEDS):
        H.begin(r)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = m.run(480000 if deep else 120000, 3, seed, prog=prog)
        H.end()
        if rc == 0:
            return
        kinds = None
        for line in out.getvalue().splitlines():
            mm = re.match(r'(?:step \d+: CPU \d+ from pc \d+ \(.*\)|initial state): (.*)$', line)
            if mm:
                err = mm.group(1)
                name = re.match(r'((?:LocOK|GlobOK|PathOK)\.\w+)', err)
                raise Kill(name.group(1) if name else err.split(':')[0], err)
            if line.startswith('no event of kind'):
                kinds = set(line.split(': ', 1)[1].split(', '))
        if kinds is None:
            raise Kill('run returned 1', out.getvalue()[-200:])
        missing = kinds if missing is None else missing & kinds
        if not missing:
            return
    raise Kill('no event of kind', ', '.join(sorted(missing)))


class LeanSim:
    """A simulator written in Lean, compiled: the executable prints
    the program (`--prog`, one `Instr.toLean` a line, read by the
    parser of sleepq_sim.py's literal), and runs a mutant given as
    edits of it (`--harness`), echoing each instruction it made."""
    def __init__(self, exe, target):
        self.exe, self.target = os.path.join(ROOT, exe), target
        global LEAN_BUILT
        if not LEAN_BUILT:
            env = dict(os.environ, LEAN_NUM_THREADS='2',
                       PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ.get('PATH', ''))
            subprocess.run(['lake', 'build', target], cwd=ROOT, env=env, check=True,
                           stdout=subprocess.DEVNULL)
            LEAN_BUILT = True
        out = subprocess.run([self.exe, '--prog'], capture_output=True, text=True,
                             check=True).stdout
        self.PROG = [parse_ins(line) for line in out.splitlines() if line.strip()]
        self.ORIG = list(self.PROG)

    def step(self, *args):
        raise RuntimeError('a Lean simulator is stepped by its executable')

    def edits(self, prog):
        """The edit lines that make prog of the original."""
        o, out, i = self.ORIG, [], 0
        while i < len(o):
            if prog[i] == o[i]:
                i += 1
                continue
            x = prog[i]
            if i + 1 < len(o) and x == o[i + 1] and prog[i + 1] == o[i]:
                out.append(f'swap {i}'); i += 2; continue
            if x == ('.prim', 'nop'):
                out.append(f'del {i}')
            elif x[0] in ('.store', '.xchg'):
                out.append(f'val {i} {lean_val(x[2] if x[0] == ".store" else x[3])}')
            elif x[0] == '.br':
                out.append(f'neg {i}')
            elif x[0] == '.jmp':
                out.append(f'jmp {i} {x[1]}')
            else:
                raise ValueError(f'no edit makes pc {i}: {x}')
            i += 1
        return out


LEAN_BUILT = False


def lean_val(e):
    return f'lit {e[1]}' if e[0] == '.lit' else f'var {e[1]}'


def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9«»]*|\d+', s)


def parse_term(toks, i):
    t = toks[i]
    if t == '(':
        hd = toks[i + 1]; i += 2; args = []
        while toks[i] != ')':
            a, i = parse_term(toks, i); args.append(a)
        return (hd,) + tuple(args), i + 1
    if t.startswith('"'):
        return t[1:-1], i + 1
    if t.isdigit():
        return int(t), i + 1
    return (t,), i + 1


def parse_ins(line):
    """An instruction as Instr.toLean writes it, as sleepq_sim.py
    reads one of its literal."""
    toks = tokenize(line)
    args, i = [], 1
    while i < len(toks):
        x, i = parse_term(toks, i); args.append(x)
    return (toks[0],) + tuple(args)


def drive_lean(m, prog, deep=False):
    lines = m.edits(prog)
    want = {int(e.split()[1]) for e in lines}
    want |= {p + 1 for e in lines if e.startswith('swap') for p in [int(e.split()[1])]}
    if H.cover is not None:
        lines.append('cover')
        for pc, alts in VALUE_ALTS.items():
            for k, alt in alts:
                lines.append(f'alt {k} {pc} {lean_val(alt)}')
    try:
        p = subprocess.run([m.exe, '--harness'] + (['--deep'] if deep else []),
                           input='\n'.join(lines) + '\n', capture_output=True, text=True,
                           timeout=TIMEOUT - 10)
    except subprocess.TimeoutExpired:
        raise Timeout()
    if p.returncode != 0:
        raise RuntimeError(f'{os.path.basename(m.exe)} exit {p.returncode}: {p.stderr.strip()}')
    seen = set()
    for line in p.stdout.splitlines():
        w = line.split(' ', 3)
        if w[0] == 'ins':
            pc = int(w[1])
            if parse_ins(line.split(' ', 2)[2]) != prog[pc]:
                raise RuntimeError(f'the edit at pc {pc} made {line.split(" ", 2)[2]}')
            seen.add(pc)
        elif w[0] == 'print':
            H.run = int(w[1]); H.prints.append(w[2])
        elif w[0] == 'kill':
            H.run, H.steps = int(w[1]), int(w[2])
            raise Kill(w[3].split(':')[0], w[3])
        elif w[0] == 'cover' and H.cover is not None:
            pc, n, ch, jm = map(int, line.split()[1:])
            H.cover[pc] = {'n': n, 'changed': ch, 'jumped': jm, 'differs': {}}
        elif w[0] == 'differs' and H.cover is not None:
            pc, k, n = map(int, line.split()[1:])
            H.cover.setdefault(pc, {'n': 0, 'changed': 0, 'jumped': 0, 'differs': {}})
            H.cover[pc]['differs'][k] = n
    if seen != want:
        raise RuntimeError(f'edits at {sorted(want)} echoed at {sorted(seen)}')


SIMS = {
    'sleepq': dict(path='scheduler/sleepq_sim.py', step='exec1', mem=mem_gc,
                   ev=lambda m, c, e: m.ev(c, e), drive=drive_sleepq,
                   budget='40 runs of 2000 steps: seeds 1000 to 1039 on 2, 3, 4 and 4 CPUs in turn '
                          '(4 runs of 4000 never reach the move, pcs 186 to 267)'),
    'whole': dict(path='scheduler/whole_sim.py', step='exec1', mem=mem_sk,
                  ev=lambda m, c, e: m.ev(c, e), drive=drive_whole,
                  budget='4 runs of 20000 steps: seeds 1000 to 1003 on 1 to 4 CPUs '
                         '(at 15000 steps pcs 43 to 45 and 83 to 85 are never reached)'),
    'xcall': dict(path='concurrency/xcall_sim.py', step='step', mem=mem_gc,
                  ev=lambda m, c, e: m.ev(c, e), drive=drive_xcall,
                  budget="the simulator's plain phase as it stands: 40 runs of 6000 steps, "
                         'seed 20261110, 2 to 5 CPUs'),
    'adaptive': dict(path='concurrency/adaptive_sim.py', step='exec1', mem=mem_sk,
                     ev=lambda m, c, e: m.ev(c, e), drive=drive_adaptive,
                     budget="8 runs of 20000 steps: seeds 1000 to 1007, the simulator's CPU counts; "
                            "its check that wakes, blocks, holders away and resumptions happened"),
    'kva_region': dict(path='vm/kva_region_sim.py', step='step', mem=mem_gc,
                       ev=lambda m, c, e: m.ev(c, e), drive=drive_kva,
                       budget='8 runs of 40000 steps: seeds 1 to 7 and 34 (the one seed of the '
                              "default 40 that frees with the pool empty), 1 + seed % 8 CPUs; "
                              "its check that every event happened"),
    'thread_life': dict(path='threads/thread_life_sim.py', step='step', mem=mem_obj,
                        ev=lambda m, c, e: m.ev(c, e), drive=drive_thread,
                        budget='5 plain runs of 50000 steps: seeds 0 to 4 on 4 CPUs; '
                               'its check that exits, recycles and waits happened'),
    'vnode': dict(path='files/vnode_sim.py', step='step', mem=mem_vnode,
                  ev=lambda m, c, e: m.ev(e, c), drive=drive_vnode,
                  budget='1 run of 120000 steps (30 episodes of 4000), seed 2, 3 CPUs '
                         '(seed 1 misses two events since the lookups and vfs_path_of); '
                         'on the walk over links (698 instructions) the same: its events '
                         '(a link mid-path and at the end, absolute and relative, forty '
                         'frames, the forty-first refused, a dangling target) all come by '
                         'seed 6; its check that every event happened, over seeds 2 to 13 '
                         'together, the next run only while a kind is missing (deeper: '
                         '480000 steps, seeds 6 to 9)'),
    'tty_rw': dict(path='devices/tty/tty_rw_sim.lean', step='step', mem=None, ev=None,
                   drive=drive_lean, lean=('.lake/build/bin/tty_rw_sim', 'tty_rw_sim'),
                   has_or=True,
                   budget="the simulator's two runs of 200000 steps, 3 CPUs from seed 1 and 4 "
                          'from seed 7, each ended at its first violation; its check that '
                          'sleeps, both kinds of wake, a check of a read that could be '
                          'answered, a byte, a read and new settings happened; each byte checked '
                          'against Spec.input, each read against Spec.take and each new '
                          'settings against SetPost; tty_ioctl\'s dispatch and result, '
                          'poll\'s, write\'s and read\'s results and the signal after a byte '
                          'against tty_rw_res.lean (deeper: 8 runs, seeds 101 to 108)'),
}


def load_module(name):
    spec = SIMS[name]
    if 'lean' in spec:
        os.chdir(ROOT)
        return LeanSim(*spec['lean'])
    path = os.path.join(ROOT, spec['path'])
    mod_spec = importlib.util.spec_from_file_location(f'sim_{name}', path)
    m = importlib.util.module_from_spec(mod_spec)
    # vnode_sim.py reads its Lean file relative to the root
    os.chdir(ROOT)
    with contextlib.redirect_stdout(io.StringIO()):
        mod_spec.loader.exec_module(m)
    return m


def program(name, m):
    return m.read_prog() if name == 'vnode' else m.PROG


def install(name, m):
    """Wrap the simulator's step function in the hook."""
    spec = SIMS[name]
    if 'lean' in spec:
        return None
    orig = getattr(m, spec['step'])
    split, evf = spec['mem'], spec['ev']

    def wrapped(*args):
        g, c, state = split(args)
        if name == 'kva_region':
            # the section's run to its release steps a copy: no step
            if H.main_g is None:
                H.main_g = g
            if g is not H.main_g:
                return orig(*args)
        H.steps += 1
        H.state = state
        H.cpus[cpu_id(c)] = c
        if H.cover is None:
            return orig(*args)
        return covered(m, name, orig, args, g, c, evf)
    setattr(m, spec['step'], wrapped)
    return orig


def cpu_id(c):
    return c['id'] if isinstance(c, dict) else c.id

def cpu_pc(c):
    return c['pc'] if isinstance(c, dict) else c.pc

def cpu_l(c):
    return c['l'] if isinstance(c, dict) else c.l


def covered(m, name, orig, args, g, c, evf):
    """The step, recording what it did at its pc: executions, a change
    to memory or a local, a jump taken, and for each value mutant of a
    store or exchange whether its value differed from the real one."""
    prog = CUR_PROG
    pc = cpu_pc(c)
    if pc >= len(prog):
        return orig(*args)
    ins = prog[pc]
    rec = H.cover.setdefault(pc, {'n': 0, 'changed': 0, 'jumped': 0, 'differs': {}})
    rec['n'] += 1
    for k, val in VALUE_ALTS.get(pc, ()):
        try:
            if evf(m, c, val) != evf(m, c, ins[2] if ins[0] == '.store' else ins[3]):
                rec['differs'][k] = rec['differs'].get(k, 0) + 1
        except Exception:
            rec['differs'][k] = rec['differs'].get(k, 0) + 1
    g0, l0 = dict(g), dict(cpu_l(c))
    ctx0 = canon(args[0].get('ctx')) if isinstance(args[0], dict) and 'ctx' in args[0] else None
    out = orig(*args)
    pc2 = cpu_pc(c)
    if g0 != dict(g) or l0 != dict(cpu_l(c)) or ins[0] in ('.switch', '.ctxinit') or \
            (ctx0 is not None and ctx0 != canon(args[0].get('ctx'))):
        rec['changed'] += 1
    if pc2 != pc + 1:
        rec['jumped'] += 1
    return out


CUR_PROG = None
VALUE_ALTS = {}


# --- Mutants ---------------------------------------------------------

def mk(proto, *items):
    """A node of the same kind as proto: the simulators read the
    program as tuples, vnode_sim.py as lists."""
    return list(items) if isinstance(proto, list) else tuple(items)


def head(x):
    if isinstance(x, (tuple, list)):
        return x[0]
    return x


def show(x):
    if isinstance(x, (tuple, list)):
        if len(x) == 1:
            return str(x[0])
        return '(' + ' '.join(show(a) for a in x) + ')'
    if isinstance(x, str) and not x.startswith('.') and not x.startswith('Ref.'):
        return f'"{x}"'
    return str(x)


def show_ins(ins):
    return ' '.join(show(a) for a in ins)


def reads(e):
    out = []
    if isinstance(e, (tuple, list)):
        if head(e) == '.var':
            return [e[1]]
        for a in e[1:]:
            out += reads(a)
    return out


WRITES = ('.assign', '.load', '.fetchAdd', '.cas', '.xchg', '.choose')
SHARED = ('.load', '.store', '.fetchAdd', '.cas', '.xchg')
CONTROL = ('.br', '.jmp', '.switch', '.ctxinit')


def written(ins):
    return [ins[1]] if ins[0] in WRITES and isinstance(ins[1], str) and ins[1] != '_' else []


def commute(a, b):
    """The two instructions commute: no control, at most one touches
    shared memory, and neither writes a local the other reads or
    writes."""
    if a[0] in CONTROL or b[0] in CONTROL or (a[0] in SHARED and b[0] in SHARED):
        return False
    ra, rb = set(reads(a[1:])), set(reads(b[1:]))
    wa, wb = set(written(a)), set(written(b))
    return not (wa & (rb | wb) or wb & ra)


def targets(prog):
    t = set()
    for i, ins in enumerate(prog):
        if ins[0] == '.br':
            t.add(ins[2])
        elif ins[0] == '.jmp':
            t.add(ins[1])
        elif ins[0] == '.ctxinit':
            t.add(ins[2])
        elif ins[0] == '.switch':
            t.add(i + 1)
    return t


def negate(c, has_or):
    """The negation in the simulator's own conditions, or None."""
    h = head(c)
    lit = lambda n: mk(c, '.lit', n)
    if h == '.tt':
        z = mk(c if isinstance(c, (tuple, list)) else (), '.lit', 0)
        return mk(c if isinstance(c, (tuple, list)) else (), '.ne', z, z)
    if h == '.eq':
        return mk(c, '.ne', c[1], c[2])
    if h == '.ne':
        return mk(c, '.eq', c[1], c[2])
    if h == '.lt':                         # a >= b, over Nat: b < a + 1
        return mk(c, '.lt', c[2], mk(c, '.add', c[1], lit(1)))
    if h in ('.and', '.or') and has_or:
        x, y = negate(c[1], has_or), negate(c[2], has_or)
        if x is None or y is None:
            return None
        return mk(c, '.or' if h == '.and' else '.and', x, y)
    return None


def value_alts(prog, i):
    ins = prog[i]
    val = ins[2] if ins[0] == '.store' else ins[3]
    out = []
    if not (head(val) == '.lit' and val[1] == 0):
        out.append(mk(val, '.lit', 0))
    used, seen = set(reads(val)), []
    for j in range(i - 1, -1, -1):
        for x in written(prog[j]):
            if x not in used and x not in seen:
                seen.append(x)
        if len(seen) >= 2:
            break
    out += [mk(val, '.var', x) for x in seen[:2]]
    return out


def mutants(prog, has_or):
    """Every mutant, in a fixed order: by pc, then by kind."""
    T = targets(prog)
    out = []

    def put(pcs, kind, change, new, extra=None):
        p = list(prog)
        for j, x in new:
            p[j] = x
        out.append(dict(pcs=pcs, kind=kind, change=change, prog=p, **(extra or {})))

    for i, ins in enumerate(prog):
        op = ins[0]
        if op not in NOPS:
            put([i], 'delete', 'deleted', [(i, mk(ins, '.prim', 'nop'))])
        if i + 1 < len(prog):
            a, b = ins, prog[i + 1]
            if i not in T and i + 1 not in T and a[0] not in NOPS and b[0] not in NOPS and a != b:
                put([i, i + 1], 'swap', f'swapped with pc {i + 1}', [(i, b), (i + 1, a)],
                    dict(commute=commute(a, b)))
        if op in ('.store', '.xchg'):
            for val in value_alts(prog, i):
                new = list(ins)
                new[2 if op == '.store' else 3] = val
                put([i], 'value', f'value becomes {show(val)}', [(i, mk(ins, *new))],
                    dict(alt=val))
        if op == '.br':
            n = negate(ins[1], has_or)
            if n is not None:
                put([i], 'negate', 'condition negated', [(i, mk(ins, '.br', n, ins[2]))])
        if op == '.jmp':
            for d in (-1, 1):
                t = ins[1] + d
                if 0 <= t < len(prog):
                    put([i], 'retarget', f'target {ins[1]} becomes {t}',
                        [(i, mk(ins, '.jmp', t))])
    for k, mu in enumerate(out):
        mu['k'] = k
    return out


# --- The clauses each simulator checks -------------------------------

HELPERS = ('need', 'chk')
SKIP_FUNCS = ('load_prog', 'read_prog', 'load_abs', 'ref', 'main', 'run_irq', 'need',
              'chk')


def literal_head(node):
    """The leading literal text of a message expression."""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    if isinstance(node, ast.JoinedStr):
        out = ''
        for v in node.values:
            if isinstance(v, ast.Constant):
                out += v.value
            else:
                out += '{}'
        return out
    if isinstance(node, ast.Tuple) and node.elts:
        return literal_head(node.elts[0])
    if isinstance(node, ast.BinOp):
        return literal_head(node.left)
    return None


def short(text, n=60):
    text = ' '.join(text.split())
    return text if len(text) <= n else text[:n - 3] + '...'


def clause_sites(name, m):
    """{key: label}: the checks the simulator makes on a run."""
    path = os.path.join(ROOT, SIMS[name]['path'])
    src = open(path).read()
    if name == 'sleepq':
        return {x: x for x in dict.fromkeys(re.findall(r"chk\('([^']+)'", src))}
    if name == 'tty_rw':
        return {x: x for x in ('no lost wakeup violated', "a byte's call is not Spec.input",
                               "a read's call is not Spec.take",
                               'new settings are not those asked for',
                               'an event the statement is about never happened')}
    if name == 'vnode':
        m.read_defs()
        out = {f'LocOK.{f}': f'LocOK.{f}' for f, _ in m.read_struct('LocOK')}
        out.update({f'GlobOK.{f}': f'GlobOK.{f}' for f, _ in m.read_struct('GlobOK')})
        for x in ('fexcl', 'mexcl', 'vcount', 'fcount', 'fdead', 'mdead', 'no event of kind'):
            out[x] = x
        return out
    tree = ast.parse(src)
    out = {}
    for fn in ast.walk(tree):
        if not isinstance(fn, ast.FunctionDef) or fn.name in SKIP_FUNCS:
            continue
        for node in ast.walk(fn):
            label = None
            if isinstance(node, ast.Assert):
                label = literal_head(node.msg) if node.msg is not None else None
                label = label or ast.unparse(node.test)
            elif isinstance(node, ast.Raise) and isinstance(node.exc, ast.Call) and \
                    getattr(node.exc.func, 'id', '') == 'Bad':
                if node.exc.args and literal_head(node.exc.args[0]) is not None:
                    if literal_head(node.exc.args[0]).startswith('seed {}'):
                        continue    # the run's re-raise, with its seed
                label = literal_head(node.exc.args[0]) if node.exc.args else 'Bad'
            elif isinstance(node, ast.Call) and getattr(node.func, 'id', '') == 'need':
                label = literal_head(node.args[1]) if len(node.args) > 1 else 'need'
            if label is not None:
                out[f'line {node.lineno}'] = short(f'line {node.lineno}: {label}')
    for x in {'adaptive': ['main: an event never happened'],
              'kva_region': ['main: an event never happened'],
              'thread_life': ['main: an event never happened']}.get(name, []):
        out[x] = x
    return out


def site_of(name, e, sites):
    """The clause an exception came from: the deepest frame in the
    simulator's file, the caller of need or chk, mapped to the check
    that starts at or above that line."""
    while e.__context__ is not None and (isinstance(e.__context__, AssertionError) or
                                         type(e.__context__).__name__ == 'Bad'):
        e = e.__context__
    path = os.path.realpath(os.path.join(ROOT, SIMS[name]['path']))
    frames = [f for f in traceback.extract_tb(e.__traceback__)
              if os.path.realpath(f.filename) == path]
    while frames and frames[-1].name in HELPERS:
        frames.pop()
    if not frames:
        return None, str(e)
    line = frames[-1].lineno
    lines = sorted(int(k.split()[1]) for k in sites if k.startswith('line '))
    best = max((x for x in lines if x <= line), default=None)
    if best is not None and line - best <= 3:
        return f'line {best}', str(e)
    return f'line {line}', str(e)


# --- Running ---------------------------------------------------------

WORKER = {}


def on_alarm(sig, frame):
    raise Timeout()


def init_worker(name):
    m = load_module(name)
    install(name, m)
    WORKER.update(name=name, m=m, orig=program(name, m),
                  sites=clause_sites(name, m))
    WORKER['muts'] = mutants(WORKER['orig'], SIMS[name].get(
        'has_or', "'.or'" in open(os.path.join(ROOT, SIMS[name]['path'])).read()))
    signal.signal(signal.SIGALRM, on_alarm)


def run_one(k, cover=False, deep=False):
    """Mutant k (-1: the unmutated program). Returns the outcome."""
    global CUR_PROG
    name, m = WORKER['name'], WORKER['m']
    prog = WORKER['orig'] if k < 0 else WORKER['muts'][k]['prog']
    CUR_PROG = prog
    if name != 'vnode':
        m.PROG = prog
    if name == 'sleepq':
        m.F.clear(); m.FIRST.clear()
    H.prints, H.cover = [], ({} if cover else None)
    res = dict(k=k)
    t0 = time.time()
    signal.alarm(TIMEOUT)
    try:
        SIMS[name]['drive'](m, prog, deep)
        res.update(outcome='SURVIVED')
    except Kill as e:
        key = e.clause if e.clause in WORKER['sites'] else e.clause
        res.update(outcome='KILLED', clause=key, msg=short(e.msg, 120))
    except Timeout:
        res.update(outcome='CRASHED', msg=f'timeout after {TIMEOUT} s')
    except Exception as e:
        if isinstance(e, AssertionError) or type(e).__name__ == 'Bad':
            key, msg = site_of(name, e, WORKER['sites'])
            res.update(outcome='KILLED', clause=key, msg=short(msg, 120))
        else:
            tb = traceback.extract_tb(e.__traceback__)[-1]
            res.update(outcome='CRASHED',
                       msg=short(f'{type(e).__name__}: {e} ({os.path.basename(tb.filename)}:'
                                 f'{tb.lineno})', 160))
    finally:
        signal.alarm(0)
    if res['outcome'] == 'KILLED':
        res['where'] = f'run {H.run}, step {H.steps}'
    res['secs'] = round(time.time() - t0, 2)
    res['prints'] = list(H.prints)
    if cover:
        res['cover'] = H.cover
    return res


def run_deep(k):
    return run_one(k, deep=True)


def pmap(name, jobs, fn, ks, log, what):
    out, t0 = [], time.time()
    if jobs > 1 and len(ks) > 1:
        ctx = multiprocessing.get_context('fork')
        with ctx.Pool(jobs, initializer=init_worker, initargs=(name,)) as pool:
            for i, r in enumerate(pool.imap(fn, ks, chunksize=1)):
                out.append(r)
                if log and (i + 1) % 100 == 0:
                    print(f'  {what} {i + 1}/{len(ks)} in {time.time() - t0:.0f} s', flush=True)
    else:
        out = [fn(k) for k in ks]
    return out


def run_sim(name, jobs, only=None, log=True, deep=False):
    init_worker(name)
    muts = WORKER['muts']
    sites = WORKER['sites']
    VALUE_ALTS.clear()
    for mu in muts:
        if mu['kind'] == 'value':
            VALUE_ALTS.setdefault(mu['pcs'][0], []).append((mu['k'], mu['alt']))
    base = run_one(-1, cover=True)
    if log:
        print(f'{name}: {len(WORKER["orig"])} instructions, {len(muts)} mutants; '
              f'unmutated: {base["outcome"]} in {base["secs"]} s', flush=True)
    ks = list(range(len(muts))) if only is None else only
    t0 = time.time()
    results = pmap(name, jobs, run_one, ks, log, 'mutants')
    if deep:
        surv = [r['k'] for r in results if r['outcome'] == 'SURVIVED']
        for r, d in zip(surv, pmap(name, jobs, run_deep, surv, log, 'deeper')):
            d.pop('prints', None)
            results[ks.index(r)]['deep'] = d
    for r in results:
        mu = muts[r['k']]
        r.update(pcs=mu['pcs'], kind=mu['kind'], change=mu['change'],
                 ins=[show_ins(WORKER['orig'][p]) for p in mu['pcs']],
                 commute=mu.get('commute'), same=(r['prints'] == base['prints']))
    return dict(name=name, n=len(WORKER['orig']), prog=WORKER['orig'], base=base,
                results=results, sites=sites,
                secs=round(time.time() - t0))


def counts(sim):
    c = {'KILLED': 0, 'SURVIVED': 0, 'CRASHED': 0}
    for r in sim['results']:
        c[r['outcome']] += 1
    return c


def table(sims):
    rows = ['| simulator | instructions | mutants | killed | survived | crashed |',
            '|---|---:|---:|---:|---:|---:|']
    for s in sims:
        c = counts(s)
        rows.append(f"| {s['name']} | {s['n']} | {len(s['results'])} | {c['KILLED']} | "
                    f"{c['SURVIVED']} | {c['CRASHED']} |")
    return '\n'.join(rows)


# --- Readings and the report -----------------------------------------

def auto_reading(sim, r):
    """A reading the coverage of the unmutated program settles, or
    None. Each is one of the three kinds the report names."""
    cov = sim['base'].get('cover', {})
    d = r.get('deep', {})
    if d.get('outcome') == 'KILLED':
        lab = sim['sites'].get(d['clause'], d['clause'])
        return ('not reached', 'four times the budget, on other seeds, kills it '
                               f"({lab}; {d['where']}): the budget's runs are too few")
    if d.get('outcome') == 'CRASHED':
        return ('not settled', 'four times the budget, on other seeds, makes the simulator '
                               f"throw ({d['msg']}): the change has an effect the budget's runs "
                               'do not reach, and whether a clause states it is open')
    ex = [cov.get(p, {}).get('n', 0) for p in r['pcs']]
    if all(n == 0 for n in ex):
        return ('not reached', f"pc {'/'.join(map(str, r['pcs']))} never executes in the budget's "
                               'runs, so the mutant runs as the original does; a run that '
                               'reaches it would test it')
    rec = cov.get(r['pcs'][0], {})
    prog = sim['prog']
    ins = prog[r['pcs'][0]]
    if r['kind'] == 'delete' and ins[0] == '.choose' and \
            all(x[0] == '.choose' and x[2] == ins[2] for x in prog if written(x) == [ins[1]]):
        return ('behaviour-preserving', f'only chooses of the same bound write `{ins[1]}`, so it '
                                        'keeps 0 or an earlier choice, a value this choose could '
                                        "make: the mutant's runs are runs of the original")
    if r['kind'] == 'retarget':
        pc, old = r['pcs'][0], ins[1]
        new = int(r['change'].split()[-1])
        if new == old + 1 and (prog[old][0] in NOPS or
                               (prog[old][0] == '.jmp' and prog[old][1] == new) or
                               (prog[old][0] == '.br' and head(prog[old][1]) == '.tt')):
            return ('behaviour-preserving', f'it skips pc {old}, which only goes on to pc {new}')
        if new == old - 1 and (prog[new][0] in NOPS or
                               (prog[new][0] == '.jmp' and prog[new][1] == old)):
            return ('behaviour-preserving', f'it lands on pc {new}, which only goes on to pc {old}')
        if new == old - 1 and prog[new][0] == '.load' and prog[new] == prog[pc - 1]:
            return ('behaviour-preserving', f'pc {new} is the load just made at pc {pc - 1}, '
                                            'so the word is only read once more')
    if r['kind'] == 'retarget' and int(r['change'].split()[-1]) == r['pcs'][0]:
        return ('behaviour-preserving', 'the jump now jumps to itself: the CPU stops there '
                                        'for good, as a CPU the original never schedules again '
                                        'does; only progress is lost, which no check states')
    if r['kind'] == 'delete' and ins[0] in ('.br', '.jmp') and rec.get('jumped', 0) == 0:
        return ('behaviour-preserving', f"in all {rec['n']} executions in the runs it fell "
                                        'through, so deleting it changes nothing the runs reach')
    if r['kind'] == 'delete' and rec.get('changed', 0) == 0 and ins[0] not in ('.br', '.jmp'):
        return ('behaviour-preserving', f"in all {rec['n']} executions in the runs the "
                                        'instruction changed no word and no local, so deleting '
                                        'it changes nothing the runs reach')
    if r['kind'] == 'value' and rec.get('differs', {}).get(r['k'], 0) == 0:
        return ('behaviour-preserving', f"in all {rec['n']} executions in the runs the new "
                                        'value equals the old')
    if r['kind'] == 'swap' and r['commute']:
        return ('behaviour-preserving', 'the two commute: no control, at most one touches '
                                        'shared memory, neither writes a local the other reads; '
                                        'only the pc at which a local changes moves')
    if min(ex) < 10 and r['kind'] != 'retarget' or (r['kind'] == 'retarget' and ex[0] < 10):
        return ('not reached', f"pc {'/'.join(map(str, r['pcs']))} executes only "
                               f"{'/'.join(map(str, ex))} times in the budget's runs, and "
                               'four times the budget does not kill it either; whether more '
                               'of it would is not settled')
    return None


def wrap(line):
    """A report line folded at 72 columns; a list item's lines
    indented under it. Tables are left whole."""
    import textwrap
    if line.startswith('|') or len(line) <= 72:
        return line
    lead = '  ' if line.startswith('- ') else ''
    return '\n'.join(textwrap.wrap(line, 72, subsequent_indent=lead,
                                    break_long_words=False, break_on_hyphens=False))


def write_report(sims, path):
    out = []
    w = out.append
    w('# Do the simulators\' checks bite?')
    w('')
    w('Generated by `python3 tools/sim_mutate.py --all --write`, then')
    w('read. The harness and what each change is are described at the top')
    w('of tools/sim_mutate.py. A mutant is one change to the program the')
    w('simulator reads from the Lean text; it is run under the simulator\'s')
    w('own plain random runs with the budget below, and is KILLED when a')
    w('check fails, SURVIVED when none does within the budget, and CRASHED')
    w('when the simulator itself throws something that is not a check.')
    w('Steps are counted as instructions executed in the run named.')
    w('Hash seed 0 (the harness sets it), so the order in which a')
    w('simulator iterates a set, and with it the first clause to fail, is')
    w('the same every run.')
    w('')
    w('A survivor is a question, not a finding, until it is read. Each is')
    w('read as one of: behaviour-preserving for what the invariant states')
    w('(and why); not reached by the random runs within the budget (and')
    w('what would reach it); or a gap, no clause stating the property the')
    w('change breaks (and the property). Where the reading is not settled')
    w('it says so. Readings marked (by rule) are settled mechanically: by')
    w('the program text (a choose whose local only chooses write, two')
    w('instructions that commute, a jump onto a step that only goes on),')
    w('by what the unmutated program did in the same runs (a pc it never')
    w('executes or executes fewer than ten times, an instruction that')
    w('never changed anything, a value always equal to the old one), or')
    w('by four times the budget on other seeds killing it. "Same end')
    w('states" says whether every run of the mutant ended in exactly the')
    w('state the unmutated program\'s did.')
    w('')
    w('## Budgets')
    w('')
    w('On four cores `--all` takes about an hour; `--all --write`, which')
    w('also runs every survivor at four times the budget, about three and')
    w('a half.')
    w('')
    for s in sims:
        w(f"- {s['name']}: {SIMS[s['name']]['budget']}. Unmutated: "
          f"{s['base']['outcome']}, {s['base']['secs']} s.")
    w('')
    w('## Counts')
    w('')
    w(table(sims))
    w('')
    out.extend(SUMMARY.split('\n'))
    w('')
    for s in sims:
        name = s['name']
        w(f'## {name}')
        w('')
        surv = [r for r in s['results'] if r['outcome'] == 'SURVIVED']
        crash = [r for r in s['results'] if r['outcome'] == 'CRASHED']
        w(f"{len(s['results'])} mutants of {s['n']} instructions; {len(surv)} survived, "
          f"{len(crash)} crashed.")
        w('')
        if surv:
            w('### Survivors')
            w('')
            for r in surv:
                key = f"{name} {r['k']}"
                auto = auto_reading(s, r)
                reading = READINGS.get(key) if READ_OF.get(name, s['n']) == s['n'] else None
                if reading is None and auto is None and name in FALLBACK:
                    reading = FALLBACK[name](r)
                if reading is None and auto is not None:
                    reading = f'{auto[0]} (by rule): {auto[1]}.'
                if reading is None:
                    reading = 'not read.'
                if not reading.endswith('.'):
                    reading += '.'
                ins = ' / '.join(f'`{x}`' for x in r['ins'])
                w(f"- {r['k']}. pc {'/'.join(map(str, r['pcs']))}, {ins}: {r['change']}. "
                  f"Same end states: {'yes' if r['same'] else 'no'}. {reading}")
            w('')
        if crash:
            w('### Crashed')
            w('')
            for r in crash:
                ins = ' / '.join(f'`{x}`' for x in r['ins'])
                w(f"- {r['k']}. pc {'/'.join(map(str, r['pcs']))}, {ins}: {r['change']}: "
                  f"{r['msg']}")
            w('')
        killers = {}
        for r in s['results']:
            if r['outcome'] == 'KILLED':
                killers[r['clause']] = killers.get(r['clause'], 0) + 1
        idle = [lab for key, lab in s['sites'].items() if key not in killers]
        w('### Checks that killed no mutant')
        w('')
        if idle:
            for lab in idle:
                w(f'- {lab}')
        else:
            w('None.')
        w('')
        other = sorted(k for k in killers if k not in s['sites'])
        if other:
            w('Killed by an assertion that is not a clause: ' +
              ', '.join(f'{k} ({killers[k]})' for k in other) + '.')
            w('')
    out.extend(NOTES.split('\n'))
    with open(path, 'w') as f:
        f.write('\n'.join(wrap(x) for x in out).rstrip() + '\n')


# Readings of the survivors the coverage does not settle, by hand:
# one sentence each, keyed by simulator and mutant number. Mutant
# numbers are stable while the Lean program and this file's
# enumeration are; a change to either renumbers them, and the report
# then says "not read" until these are read again.
READINGS = {}
FALLBACK = {}
# The length of the program a simulator's readings below were made of,
# where its program has changed since and they were not read again:
# they are then of other mutants, and the report says "not read".
READ_OF = {'sleepq': 326}


def read(name, ks, text):
    for k in ks:
        READINGS[f'{name} {k}'] = text


SUBSET = ("behaviour-preserving: every run of the mutant is a run of the original, "
          "since {}; no safety clause can fail of it")
X_LIVE = ("a gap, of progress: {}, and no check of the plain runs fails when a "
          "cross-call never completes (an initiator that never returns, a request "
          "never run)")
X_LOST = ("a gap: {}, so owed requests are on no list and no chain and their "
          "initiators wait for good; no clause says that a request owed "
          "(owe = 1) is on its mailbox's list, a drainer's chain, or in its "
          "initiator's push")
read('xcall', [3], SUBSET.format('the branch reads the previous choice of `do`, a value the '
                                 'choose made'))
read('xcall', [4], SUBSET.format('every pass now initiates, as if `do` were always 0; the '
                                 "stub's drain at 52 is never taken"))
read('xcall', [5], 'behaviour-preserving: `r` is the constant cpu + 2 and is now set on the '
                   'path to 52 too, which reads no `r`.')
read('xcall', [6], SUBSET.format('the branch on the free choice `do` only swaps which value '
                                 'leads where'))
read('xcall', [37], SUBSET.format('`t` starts where the previous request left it, and the '
                                  'targets skipped are those `inset` = 0 would skip'))
read('xcall', [41], SUBSET.format('the branch reads the previous choice of `inset`'))
read('xcall', [68], SUBSET.format('the loop ends after target 0, as `inset` = 0 for the '
                                  'rest would'))
read('xcall', [74, 113], SUBSET.format('the drain takes the mailbox `m` last held, and the '
                                       'plain model already lets a drain (pc 52) take any '
                                       'mailbox'))
read('xcall', [76, 114], 'behaviour-preserving for the invariant: `cur` keeps 0, so the drain '
                         'always finds its mailbox empty, a state the original reaches when '
                         'a push follows the exchange; what is lost is progress.')
read('xcall', [109], 'behaviour-preserving: pc 30 is the same load of `done` as pc 48.')
read('xcall', [111], 'behaviour-preserving: after the call the thread drains a chosen '
                     'mailbox at once, which the original does on its next pass with '
                     '`do` = 1.')
read('xcall', [112], 'behaviour-preserving: `cur` is 0 when the wait ends (its drain loop '
                     'leaves only on 0), so the jump to 66 goes on to 67.')
read('xcall', [145], 'behaviour-preserving: it skips pc 0, `.br .tt`, which only falls '
                     'through.')
read('xcall', [42], 'a gap: with the test gone an initiator posts to its own mailbox too, '
                    'and so runs the handler for itself twice (at `run_self` and from its '
                    'mailbox); no clause says that no request is ever on its initiator\'s '
                    'own mailbox.')
read('xcall', [55], X_LOST.format('without the exchange the request is never linked'))
read('xcall', [57], X_LOST.format('exchanging 0 into the head drops the list already there'))
read('xcall', [61], X_LOST.format('linking 0 instead of the old head drops the list behind '
                                  'the request'))
read('xcall', [103, 104], X_LOST.format("the thread-level drain runs the chain's first "
                                        'request and drops the rest'))
read('xcall', [141, 142], X_LOST.format("the stub's drain runs the chain's first request and "
                                        'drops the rest'))
read('xcall', [72, 110], X_LIVE.format('the initiator never leaves its wait'))
read('xcall', [106, 107], X_LIVE.format('the wait never reads `done` again, so it never '
                                        'ends'))
read('xcall', [122], 'not reached within the budget: the negated test sends a stub that '
                    'finds its link written into the spin for good, so a stub that finds it '
                    'PENDING and runs the request with `nxt` PENDING (failing the clause at '
                    'line 165) comes rarely; plain runs from seed 5 kill it in run 220.')
read('xcall', [83, 85, 86, 89, 121],
     X_LIVE.format('a drainer spins for good on a link (it no longer rereads it, or no '
                   'longer tests it)'))

# The sleep queue. The plain runs check no progress, and kw and uw
# are never written, so the wait's value check is a free choice.
Q_LIVE = ("a gap, of progress: {}, and no check of the sleep queue's runs fails when "
          "a lock is never released, a spinner never enters, or a wait never ends")
Q_CHAN = ("a gap: {}, so a wake or a move takes a thread waiting on another channel, "
          "or passes over one waiting on its own; no clause says that a queued thread's "
          "`wca`/`wcb` are the channel it waits on and that a wake or move takes only "
          "threads whose channel is the one it was asked for")
Q_COUNT = ("a gap: {}, so a wake takes more threads than it was asked for; no clause "
           "bounds the threads a wake takes by `n` or a move's by `nwake` and `nmove`")
Q_RESULT = ("a gap: {}; no clause ties what a wait returns to what happened in that "
            "call (WOKEN only after a wake or kick took it, the reason a kick wrote)")
Q_INTR = ("a gap: {}; no clause says that a wait with `flags` = 0 is never interrupted "
          "(never returns SLEEPQ_INTR)")
Q_FREE = SUBSET.format("`kw` and `uw` are never written, so whether the wait sleeps, "
                       "returns AGAIN or FAULT is a free choice of the chosen `word`, "
                       "`uaddr`, `expected` and `fault`, and the mutant chooses among the "
                       "same outcomes")
Q_LINKS = ("behaviour-preserving: it leaves a stale link on a thread just taken off "
           "its queue; nothing follows the links of a thread off the queues, and the "
           "enqueue writes both (pcs 71 and 73, 258 and 260) before linking it again.")
read('sleepq', [12, 14], SUBSET.format('the choose moves past the branch on `op`, so the '
                                       'wait path uses the previous choice'))
read('sleepq', [13, 224, 354], SUBSET.format('one operation is always taken, as if `op` '
                                             'always chose it'))
read('sleepq', [15, 225, 355], SUBSET.format('the branch on the free choice `op` only '
                                             'changes which value leads where'))
read('sleepq', [50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 66, 67, 69, 70, 71, 72, 73,
                74, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 91], Q_FREE)
read('sleepq', [119, 120], SUBSET.format('`sig` stays 0, as if the choose chose 0'))
read('sleepq', [155, 222, 352, 674], SUBSET.format('the operation falls into the dispatch '
                                                   'with its old `op` and goes on to a '
                                                   'kick, which chooses its own operands, '
                                                   'as the next pass with `op` = 3 would'))
read('sleepq', [226, 362], SUBSET.format('the count keeps an earlier value below the same '
                                         'bound'))
read('sleepq', [240, 408], SUBSET.format('`woken` starts at a stale count, so the wake takes '
                                         'fewer, as a smaller `n` would'))
read('sleepq', [242, 410, 519], SUBSET.format('`more` keeps 0 from the last loop, so the '
                                              'loop takes none, as `n` = 0 would'))
read('sleepq', [244, 412, 521], SUBSET.format('the loop ends at once, as `n` = 0 would'))
read('sleepq', [252, 420, 529], SUBSET.format('`nc` stays 0, so the scan finds none, as '
                                              'an empty queue would'))
read('sleepq', [268, 436, 545], 'behaviour-preserving: the jump goes straight to the exit '
                                'the scan would take next, since `m` is 1.')
read('sleepq', [343, 344, 345, 347, 515, 511, 512, 513, 664, 660, 661, 662],
     SUBSET.format('the loop ends after one thread, as a count of 1 would'))
read('sleepq', [683], SUBSET.format('without the mark the kick finds `mk` = 0 and takes '
                                    'nothing, as a kick racing a new wait does'))
read('sleepq', [34, 35, 148, 149, 216, 217], 'behaviour-preserving: both ways of the branch '
                                             'reach the same pc through a primitive the '
                                             'model does not execute.')
read('sleepq', [98], 'behaviour-preserving: the waiter holds the queue lock at both stores, '
                     'and scanners read them only under it.')
read('sleepq', [258, 426, 535, 563], 'behaviour-preserving: both words are written only '
                                     'under the queue lock, which this CPU holds.')
read('sleepq', [248, 416, 525], 'behaviour-preserving: `nq` := `i` writes the same value '
                                'on every pass, and the branch does not read it.')
read('sleepq', [162, 163], 'behaviour-preserving: every dequeue (pcs 137, 214, 254, 312) '
                           'clears the thread\'s `nxt`, so it is 0 here already.')
read('sleepq', [193, 195, 196, 197], 'behaviour-preserving for what the invariant states: '
                                     'no instruction and no clause reads `blk`; whether a '
                                     'clause should state it is the owner\'s question.')
read('sleepq', [203], SUBSET.format('the sleeper reads its state before releasing the lock, '
                                    'when no wake can yet have run, and then spins on it'))
read('sleepq', [210], 'behaviour-preserving: pc 82 is the same load of the state as pc 85.')
read('sleepq', [316, 321, 323, 324, 325, 328, 329, 489, 491, 492, 493, 494, 496, 497, 590,
                739, 744, 746, 747, 748, 749, 751, 752], Q_LINKS)
read('sleepq', [705], 'behaviour-preserving: `uq` := `i` is read only on the path that '
                      'unlinks, where the original sets it too.')
read('sleepq', [765], SUBSET.format('the kick goes round its queue step again with `i` '
                                    'unchanged and re-checks `sqi` under the lock, as a '
                                    'second kick of the same thread does'))
read('sleepq', [776], "behaviour-preserving: the thread's state is already RUNNING there "
                      '(clause running), so the exchange rewrites it.')
read('sleepq', [42, 232, 383, 395, 691], Q_LIVE.format('without the test the spinner never enters'))
read('sleepq', [44, 45, 207, 208, 234, 235, 385, 386, 397, 398, 693, 694],
     Q_LIVE.format('the spin no longer rereads the word it waits on'))
read('sleepq', [48, 211, 238, 389, 401, 697], Q_LIVE.format('the jump skips the spin\'s '
                                                            'test, so it spins for good'))
read('sleepq', [205], Q_LIVE.format('without the test the sleeper spins for good'))
read('sleepq', [147, 202, 351, 669, 672, 673, 761, 762, 769],
     Q_LIVE.format('a queue lock is never released'))
read('sleepq', [243, 411, 520, 346, 514, 663, 348, 516, 665, 349, 517, 666],
     Q_LIVE.format('the loop never ends, holding the lock'))
read('sleepq', [264, 265, 269, 271, 432, 433, 437, 439, 541, 542, 546, 548],
     Q_LIVE.format('the scan never moves past a thread, holding the lock'))
read('sleepq', [770, 771], Q_LIVE.format('the kick retries with a stale queue for good'))
read('sleepq', [97, 99, 100, 101, 102, 104, 105, 106],
     Q_CHAN.format('the waiter records a wrong channel'))
read('sleepq', [646, 647, 648, 649, 650, 651, 653, 654, 655],
     Q_CHAN.format('the move records a wrong channel for the thread it moves'))
read('sleepq', [254, 422, 531, 257, 259, 260, 425, 427, 428, 534, 536, 537],
     Q_CHAN.format('the scan tests a stale match or stale channel words'))
read('sleepq', [261, 262, 263, 429, 430, 431, 538, 539, 540, 266, 267, 434, 435, 543, 544,
                270, 438, 547],
     Q_CHAN.format('the scan takes a thread whose channel it has not matched'))
read('sleepq', [247, 249, 415, 417, 524, 526], Q_COUNT.format('the loop no longer tests '
                                                              'the count'))
read('sleepq', [341, 342, 509, 510, 656], Q_COUNT.format('the count is not advanced'))
read('sleepq', [404, 405], Q_COUNT.format('`n` keeps a stale value up to 2 where `nwake` is '
                                     'below 2'))
read('sleepq', [30, 31, 32, 33], Q_RESULT.format('`mark` is not cleared when the wait '
                                                 'starts, so a stale mark ends it at once '
                                                 'as if woken'))
read('sleepq', [49], Q_RESULT.format('`r` keeps the last call\'s result, so a wait returns '
                                     'it without sleeping'))
read('sleepq', [135, 136], Q_RESULT.format('a woken wait returns SLEEPQ_INTR'))
read('sleepq', [679], Q_RESULT.format('`kr` grows on every kick, so a kick marks a thread '
                                      'with a value that is no kick reason'))
read('sleepq', [518, 658, 659], 'a gap, small: the move returns a wrong count; no clause '
                                'states what `done` (woken plus moved) is.')
read('sleepq', [114, 115, 116, 117, 118], Q_INTR.format('a stale or fresh `sig` reaches a '
                                                        'wait with `flags` = 0'))
read('sleepq', [123, 124], Q_INTR.format('the test of `mark` and `sig` is skipped, so a '
                                         'wait returns SLEEPQ_INTR without sleeping'))
read('sleepq', [394, 698], 'not settled: the stale local is usually harmless (a spin that '
                           'reloads, a kick that re-checks), but equals the fresh value '
                           'only in states these runs may not reach; which is the case is '
                           'open.')

# The combined scheduler.
W_IDLE = ("a gap, of progress: {}, so a CPU whose queues hold a RUNNABLE thread "
          "picks none; whole_sim.py bounds each trip through schedule but checks no "
          "starvation, and no clause says that a pick under the lock takes a thread "
          "when its FIFOs hold one")
read('whole', [4], 'behaviour-preserving: it is the first write of `fresh`, and a local '
                   'never written reads 0.')
read('whole', [21, 531], SUBSET.format('the CPU halts at the end of the program, as a CPU '
                                       'never scheduled again does; only progress is lost'))
read('whole', [76, 77, 78, 79], SUBSET.format('whether a wake is local or remote is the free '
                                              'choice `kind`, and the mutant takes one of '
                                              'the same two ways'))
read('whole', [85, 86, 87, 88, 89, 90, 91, 92, 94, 182, 183, 184, 185, 186, 187, 188, 189,
               191, 444, 445, 446, 447, 448, 449, 450, 451, 453],
     SUBSET.format("which of its two queues an enqueue uses is the free choice `pin`, `eq` "
                   'is written only with one of the two, and the mutant picks one of them'))
read('whole', [96], 'behaviour-preserving: the owner word only grows, and it equals the '
                    'ticket read before the ticket is taken only when the lock is free and '
                    'stays so, so the spin enters exactly when the original does.')
read('whole', [107, 204, 466], 'behaviour-preserving: both are under the queue lock, and the '
                               'thread whose link is stored is on no FIFO yet.')
read('whole', [140], "behaviour-preserving: it stores a stale link of a thread on no wake "
                     'list, which the next push rewrites (pc 60) before linking it.')
read('whole', [164], 'a gap, of progress: the wake list is never taken, so a thread pushed '
                     'to another CPU stays WAKING for good; no check says that a woken '
                     'thread reaches a run queue.')
read('whole', [272, 275], W_IDLE.format('the scan of the levels is skipped'))
read('whole', [278, 279, 282], W_IDLE.format('the scan never sees a queue\'s head'))
read('whole', [280, 291], W_IDLE.format('only level 0 is looked at'))
read('whole', [283, 284], 'behaviour-preserving for what the invariant states: no '
                          'instruction and no clause reads `lvl`.')
read('whole', [289], 'behaviour-preserving: pc 128 jumps back to the test at 120, which '
                     'exits to 129 since `pp` is 4.')
read('whole', [294], 'behaviour-preserving: with no thread found it stores `qnext` of '
                     'THREAD_NONE into an empty FIFO\'s head, and no instruction writes '
                     'that word, so the head stays 0.')
read('whole', [305], 'behaviour-preserving: with no thread found the claim is a compare-'
                     'and-swap on the state of THREAD_NONE, which is 0 and fails.')
read('whole', [352, 393], 'behaviour-preserving: nothing in the model sets `need_resched`, '
                          'so it is 0 already.')
read('whole', [97, 276], 'not settled: the stale local is usually the fresh value (the '
                         'spin reloads; the scan reads the same FIFO), but in states these '
                         'runs may not reach it names another lock or another FIFO, which '
                         'would be a race the clauses ought to catch.')

# The adaptive lock (its simulator checks the bound's invariants).
A_FREE = ("behaviour-preserving for what the invariant states: it places nothing on "
          "a thread's state word but through the spin's read of it, and it admits "
          "either way the spin then goes (it leaves the local `st` free, and the "
          "bound is proved of every state it admits)")
A_EXCL = ("a gap: {}, so a CPU enters the section without the lock, and its release "
          "clears the real holder's owner word; no check of adaptive_sim.py says that "
          "at most one CPU is in a lock's section (`Held` says only that a set owner "
          "word names a holder)")
A_COUNT = ("a gap: {}; no check says that `nwait` counts the threads enrolled on the "
           "lock (`onts` = l), so a thread that leaves its wait still enrolled, or a "
           "count not lowered, goes unseen")
read('adaptive', [1], 'behaviour-preserving: at start-up no other CPU reads either word '
                      'of this CPU\'s thread before both are written.')
read('adaptive', [3, 4, 87, 88, 89, 90, 97, 100, 101, 103, 104, 105, 106, 108], A_FREE + '.')
read('adaptive', [96, 98], SUBSET.format('whether the holder goes off its CPU is the free '
                                         'choice `off`, and the mutant takes one of its '
                                         'ways'))
read('adaptive', [153, 154], 'a gap, of progress: after a bad first pick the releaser '
                             'chooses for good, since it no longer rereads `onts`, holding '
                             'the chain lock; the bound leaves out a wake whose pick is bad '
                             '(`good`), so nothing sees it.')
read('adaptive', [28, 30, 31], A_FREE + '; the mutant only spins or blocks where the '
                                        'other choice of `st` would.')
read('adaptive', [32, 180], 'behaviour-preserving: it stores RUNNING into the running '
                            'thread\'s state word, which holds RUNNING already.')
read('adaptive', [7, 8, 9], 'not reached by the checks: the lock number leaves 1 to 3 '
                            '(it grows, or is 0), and adaptive_sim.py checks only locks 1 '
                            'to NLOCKS = 3; a limit of the simulator, not a missing clause.')
read('adaptive', [33], A_EXCL.format('a spinner that gives up jumps into the section'))
read('adaptive', [91], A_EXCL.format('a thread back from its spin or its wake falls into '
                                     'the section'))
read('adaptive', [67, 69], 'behaviour-preserving: different words under the chain lock, '
                           'and nothing reads `blk`.')
read('adaptive', [68, 70, 71, 72], 'behaviour-preserving for what the invariant states: '
                                   'no instruction and no check reads `blk`.')
read('adaptive', [73, 75, 76], A_COUNT.format('the enrolling thread never sets itself '
                                              'BLOCKED, so it leaves the wait at once, '
                                              'enrolled, and may enrol again'))
read('adaptive', [79, 81, 84], A_COUNT.format('the sleeper leaves its wait without being '
                                              'woken, still enrolled'))
read('adaptive', [158], A_COUNT.format('the wake leaves `nwait` wrong'))
read('adaptive', [121, 142, 143, 171, 172], 'behaviour-preserving: the release takes its '
                                            'slow path, or keeps `waiters` set, with no '
                                            'thread to wake, which only takes and drops '
                                            'the chain lock.')
read('adaptive', [144], 'a gap, of progress: with no thread enrolled the releaser chooses '
                        'for good, holding the chain lock; the bound is checked only while a '
                        'wake is owed, so a releaser stuck with none owed is not seen.')
read('adaptive', [146], 'behaviour-preserving: `more` is 0 there, so the test it skips '
                        'would go on to pc 72 as well.')
read('adaptive', [163], 'behaviour-preserving: only the woken thread can see the order, and '
                        'it cannot enrol again until the waker drops the chain lock.')

# The region allocator. Stable is checked outside the sections and at
# each section's end, so an order inside a section is invisible.
K_LEAK = ("a gap: {}; Stable says each listed record was donated, and the count "
          "that each free page is counted, but no clause says that every donated "
          "record is on the extent list or the pool, so a lost record goes unseen")
K_SECT = ("behaviour-preserving: both are inside the section, under the one lock, and "
          "Stable is checked only outside a section and at its end.")
read('kva_region', [3, 6], SUBSET.format('the branch on the free choice `op` only changes '
                                         'which value leads where'))
read('kva_region', [12, 60, 169], 'behaviour-preserving: the owner word only grows, and it '
                                  'equals the ticket read before the ticket is taken only '
                                  'when the lock is free and stays so.')
read('kva_region', [13, 61, 170], 'behaviour-preserving: there is one lock, so the stale '
                                  '`sv` is this CPU\'s previous ticket, below the new one, '
                                  'and the spin reloads before it enters.')
read('kva_region', [23, 120, 206, 239, 241, 243, 248, 255, 277, 279, 299, 304, 309], K_SECT)
read('kva_region', [99, 203, 236], 'behaviour-preserving: a load inside the section moves '
                                   'above a branch that does not read what it loads, and '
                                   'the other way of the branch does not use it.')
read('kva_region', [37, 38], SUBSET.format('the pass goes on to the alloc and free path, as '
                                           'the next pass with `op` = 0 would'))
read('kva_region', [51], SUBSET.format('the size grows past every free extent, so the alloc '
                                       'fails, as a size of KVA_PAGES + 1 does'))
read('kva_region', [111, 112, 326, 327], 'behaviour-preserving: it writes `next` of '
                                         'EXTENT_NONE, which no walk reads.')
read('kva_region', [129, 130], 'behaviour-preserving: it writes the base and size of a '
                               'record already on the pool, which the next insert rewrites '
                               '(pcs 139, 140) before the record is used.')
read('kva_region', [201, 218, 219], 'behaviour-preserving: the local is read only where '
                                    'it has been recomputed (pc 104, 111).')
read('kva_region', [202], 'behaviour-preserving: with `prev` = 0 it computes `pe` from '
                          'record 0, whose words are 0, and the merge test at 116 is false '
                          'either way.')
read('kva_region', [221], 'behaviour-preserving: the extra load is of record 0, and `nb` is '
                          'read only where `nx` is not 0.')
read('kva_region', [22, 24, 121, 124, 125, 126, 127, 256, 259, 260, 261, 262, 300],
     K_LEAK.format('the pool loses a record or its tail'))
read('kva_region', [104, 108, 110, 249, 240, 272, 289, 319],
     K_LEAK.format('the extent list loses extents (a head or a link overwritten)'))
read('kva_region', [242, 264, 265, 267, 283, 284],
     K_LEAK.format('a merge loses the pages it merges'))
read('kva_region', [329], K_LEAK.format('a new extent is linked into no list'))

# The thread lifetime. Pcs 59 to 164 are the exit's own call into the
# scheduler and pcs 165 on the ordinary one, both loop.lean's program.
T_SCOPE = ("outside this simulator's checks: it changes the scheduler's own state "
           "(the wake's, the pick's, the switch's words), whose clauses are "
           "scheduler/loop.lean's (context_running, owner_unique, runnable_iff, "
           "preempt_one_at_switch) and are checked by whole_sim.py of its program, "
           "while thread_life_sim.py checks only the lifetime clauses; a gap of this "
           "simulator, not of an invariant.")
T_REAP = ("behaviour-preserving for the invariant: the reaper stops at the head of its "
          "list, as it does when it sees that zombie not yet BLOCKED; only progress is "
          "lost.")
T_OWN = ("behaviour-preserving: both touch only this CPU's own words (indexed by "
         "`me`), which no other CPU reads, and the CPU reads them only after both.")


def thread_fallback(r):
    if min(r['pcs']) < 59:
        return None
    if r['kind'] == 'swap' and all(('(.var "me")' in x or ' .cpu)' in x) and
                                   x.startswith(('.store', '.load')) for x in r['ins']):
        return T_OWN
    return T_SCOPE


FALLBACK = {'thread_life': thread_fallback}
read('thread_life', [4], 'behaviour-preserving: it is the first write of `fresh`, and a '
                         'local never written reads 0.')
read('thread_life', [2, 6, 8, 9, 10, 105, 106], T_SCOPE)
read('thread_life', [7, 12], 'behaviour-preserving: no other CPU reads these words of an '
                             'idle thread (a wake names threads above NCPU) before both '
                             'are written.')
read('thread_life', [24, 26], SUBSET.format('the branch on the free choice `role` only '
                                            'changes which value leads where'))
read('thread_life', [32, 33, 89, 90, 91, 92, 93, 94], 'behaviour-preserving for what the '
                                                     'invariant states: no instruction and '
                                                     'no clause reads `rmore`.')
read('thread_life', [60, 82, 83, 84, 86], T_REAP)
read('thread_life', [85, 87], 'behaviour-preserving for the invariant: the reaper waits at '
                              'the head until that zombie is BLOCKED instead of leaving, a '
                              'wait its publishing CPU ends.')
read('thread_life', [76], 'a gap, small: the recycle leaves `dead` = 1, so the thread is '
                          'never woken again; no clause says that a thread past its recycle '
                          'is live (`dead` = 0).')
read('thread_life', [103, 107, 108, 109, 119, 120], SUBSET.format(
    'whether a thread exits is the free choice of `op` and `ex`, and the idle thread never '
    'reaches the exit test (pc 41 jumps past it)'))
read('thread_life', [110, 111], 'behaviour-preserving: an idle thread stays on its CPU, so a '
                                'stale `idl` decides as the fresh one would.')
read('thread_life', [115, 116], 'behaviour-preserving: the idle thread then reaches the exit '
                                'test at pc 43, which keeps it from exiting, or the `blk` '
                                'store, which only decides a primitive.')
read('thread_life', [128], 'behaviour-preserving: the push\'s compare-and-swap fails on a '
                           'stale head and the retry (pcs 50 to 54) takes the head it '
                           'returns.')
read('thread_life', [151, 152, 153, 155, 156], 'behaviour-preserving: `blk` is read only to '
                                               'decide whether to run the sleep queue\'s '
                                               'serve, a primitive the model does not '
                                               'execute.')

# The vnode counts. A release is a primitive the model does not run.
# The report is of the program of 698 instructions (F4d's walk over
# links, 94b9d44; X16, 2026-11-16, at c14b00c). X15 read the program
# of 598; its readings were carried to 698's numbers where the
# mutated instructions, their neighbours and the clauses at their pcs
# are the same but for the renumbering (pcs 0 to 260 the same, 413 to
# 597 now 513 to 697), and only where the mutant still survives; the
# walk's (pcs 261 to 512) and the rest are read again below. u1b
# (da87ad1) made the loads at pcs 367, 408, 576 and 617 choices: the
# numbers stay, but the runs differ, so these are of the loads.
V_REL = ("a gap: {}, so `vnode_release` runs on a put that does not take the count "
         "from one to zero, or does not run on one that does; the release is a "
         "primitive the model does not execute, and no clause says that it runs on "
         "exactly the put that takes the count to zero")
V_LEAK = ("a gap: {}, so the record stays live with no reference; `fdead` and `mdead` "
          "say what a dead record holds, and no clause says that a file whose count "
          "reached zero, or a refused mount, is freed")
V_CHAIN = SUBSET.format("the CPU goes on down the operation chain, whose tests all fail "
                        "for its `op`, into the last operation (14, vfs_path_of of the "
                        "hand's vnode), as the next pass with `op` = 14 would")
V_CAS = ('behaviour-preserving: the compare-and-swap checks the stale value against the '
         'word, and fails, or the retry takes the value it returns, unless it is the '
         'current one.')
V_LOAD = ('behaviour-preserving: the load moves above a branch that does not read it, '
          'and the other way does not use it before it is loaded again.')
V_AGAIN = ('behaviour-preserving: it lands on the choose of `m` at the loop\'s head, '
           'which only chooses again; the loop then goes on from a value the first '
           'choose could have made, and the load between reads a word written once.')
V_PATHR = ("a gap, small: `r` is vfs_path_of's answer, and {}; no clause states what "
           "vfs_path_of answers (EPERM with no context, zero where its loop reached "
           "the root, the step's or the name's error otherwise): vnode_inv.lean's "
           "`path_result` is of what the CPU holds, and the test reads no answer")
read('vnode', [26, 43, 225, 257, 258, 273, 305, 395, 505, 550, 551, 1190],
     V_CHAIN)
read('vnode', [98, 99, 358, 359, 477, 478, 1378],
     V_REL.format('the test of the old count is gone or negated'))
read('vnode', [365, 366, 367, 368], V_LEAK.format('the file is never freed'))
read('vnode', [485], V_LEAK.format('the refused mount is never freed'))
read('vnode', [54, 53], V_CAS)
read('vnode', [283, 232, 512, 535],
     SUBSET.format('the local keeps a value in the range its choose draws from'))
read('vnode', [1262, 1263], SUBSET.format('the branch is on the free choice `sk` '
                                               '(STEP_UP or a name), and the mutant only '
                                               'changes which value leads where'))
read('vnode', [1222, 1350], V_LOAD)
read('vnode', [1306], V_AGAIN)
read('vnode', [142], 'behaviour-preserving: with `nf` = 0 the jump skips a test that would '
                     'store 0 into `hf`, which holds 0 already (op 4 needs it).')
read('vnode', [1344], 'behaviour-preserving: the jump skips a test of `r` whose answer '
                      'there is fixed, and goes where it would go.')
read('vnode', [436], 'behaviour-preserving: with `root` = 0 the compare-and-swap is on the '
                     'count of NULL, which no clause reads, and the mount is refused as '
                     'before.')
read('vnode', [11], 'behaviour-preserving: `mv` is chosen after its increment, so the '
                    'vnode made is one of 1 and 2, or NULL, whose count no clause reads '
                    'and whose hand stays empty.')
read('vnode', [488], 'behaviour-preserving: `nm` is not read after the return.')
read('vnode', [1349], 'behaviour-preserving: with `m` = NULL the body loads the root of '
                      'mount 0, which is 0, and changes nothing.')
read('vnode', [560], 'behaviour-preserving: `root` is chosen before the branch; on the '
                     'vfs_lookup way that is the choose the original makes next, and on '
                     'the vfs_lookup_root way `root` is written (pc 255) before it is read.')
read('vnode', [584], 'behaviour-preserving for what the invariant states: `start` keeps an '
                     'earlier value and is incremented, a vnode the context hands out with '
                     'its count incremented and held as the original\'s is; where the '
                     'earlier value was NV it is vnode NV + 1, which `Inv.vcount` states '
                     '(every vnode from 1) and vnode_sim.py checks no count of (1 to NV '
                     'only).')
read('vnode', [455], 'a gap: `r` keeps an old 0, so a mount the filesystem refused is made '
                     'with no root; no clause ties a mount being made to its filesystem '
                     'having given a root.')
read('vnode', [1212], V_PATHR.format('with its first store gone it keeps an earlier value '
                                     'where the vnode asked about is the root'))
read('vnode', [1506], V_PATHR.format('the jump lands on the store of EPERM, so a path that '
                                     'reached the root answers EPERM'))
read('vnode', [1510], V_PATHR.format('with the store of EPERM gone it keeps an earlier '
                                     'value where there is no context'))
read('vnode', [1213], 'a gap: with the loop\'s test gone vfs_path_of steps up from the '
                      'root too, past the caller\'s root, and leaves the loop only by a '
                      'refused name or step; every reference is still put, and no clause '
                      'says that the loop stops at `root` (that `cur` is never above the '
                      'root, which the model does not have: its tree is not modelled).')
# Survivors of the event check over seeds 2 to 13 (X15): the rarest
# events no longer kill these by chance.
read('vnode', [27, 42, 74, 75, 105, 106, 224, 274, 306, 372, 394, 424, 493, 527, 528,
               1189], V_CHAIN)
read('vnode', [1149, 1176, 1236, 1237, 1334, 1335, 1502, 1503],
     V_REL.format('the test of the old count is gone or negated'))
read('vnode', [86, 285, 317, 465, 1163, 1323, 1395, 1403, 1422, 1455, 1491], V_CAS)
read('vnode', [1401], V_LOAD)
read('vnode', [484, 486, 487], V_LEAK.format('the refused mount is left live (its word '
                                             'keeps 1, or takes a count\'s old value)'))
read('vnode', [435, 594, 1196, 1264, 1310, 1311, 1348],
     SUBSET.format('the local keeps a value in the range its choose draws from'))
read('vnode', [558, 1197, 1220],
     SUBSET.format('the branch reads the previous choice of its local, a value the '
                   'choose could make, and takes one of its ways; on the way that '
                   'skips the choose the local keeps that value'))
V_FREE = SUBSET.format('the branch is on the free choice {}, and the mutant only '
                       'changes which value leads where')
read('vnode', [1429], V_FREE.format('`nd`'))
read('vnode', [152], SUBSET.format('the branch tests the local only against 0, so '
                                        'an earlier value takes the way a choice of 1 '
                                        'takes'))
read('vnode', [1305], SUBSET.format('with the jump back gone the walk up leaves its '
                                         'loop, as it does where the choose of `m` before '
                                         'the jump gives NULL'))
read('vnode', [458, 571, 1205, 1245],
     'behaviour-preserving: the jump skips a test whose answer there is fixed, and goes '
     'where it would go.')
read('vnode', [489], 'behaviour-preserving: `nm` is not read after the return.')
read('vnode', [1254, 1473], 'behaviour-preserving: `r` is 0 already at the loop\'s head '
                            '(pc 550 stores it, and the only way back is a choice of 0 '
                            'at pc 638).')
read('vnode', [1351], 'behaviour-preserving: with the test negated a mount chosen is '
                      'passed over, as where the choose gives NULL, and with `m` = NULL '
                      'the body loads the root of mount 0, which is 0, and changes '
                      'nothing.')
read('vnode', [51], 'behaviour-preserving: `mv` is chosen after its increment, so the '
                    'word taken back is of vnode 1 or 2, or of NULL, which is 0, and '
                    'nothing is taken.')
read('vnode', [10, 50], 'behaviour-preserving for what the invariant states: `mv` keeps '
                        'an earlier value and is incremented, a vnode the choose could '
                        'make, or where the earlier value was NV vnode NV + 1, which '
                        '`Inv.vcount` states (every vnode from 1) and vnode_sim.py checks '
                        'no count of (1 to NV only).')
read('vnode', [454], 'a gap: `r` keeps an old 0, so a mount the filesystem refused is made '
                     'with no root; no clause ties a mount being made to its filesystem '
                     'having given a root.')
V_STUCK = ("a gap, of progress: {}, and the CPU never leaves the operation; every "
           "clause holds of a CPU that loops, and no check says that a lookup or "
           "vfs_path_of ends")
V_NULL0 = ("the walk up through the mounts loops for good at `m` = NULL (mount 0's "
           "covered word is never written)")
read('vnode', [1265], V_STUCK.format('with the test of `m` gone ' + V_NULL0))
read('vnode', [1307], V_STUCK.format('the jump back lands past the test of `m`, so '
                                          + V_NULL0))
read('vnode', [1304], V_STUCK.format('with the store of NULL gone `m` keeps a mount '
                                          'whose covered word is 0, and the loop loads '
                                          'it again while it stays 0'))
read('vnode', [1214], 'a gap: with the loop\'s test negated vfs_path_of answers 0 at once '
                      'where the vnode is not the root, and steps up from it where it '
                      'is; every reference is still put, and no clause says what the '
                      'path answers or that the loop stops at `root`.')
read('vnode', [1474], 'a gap: the jump back lands past the loop\'s test, so vfs_path_of '
                      'steps up from the root too, past the caller\'s root; every '
                      'reference is still put, and no clause says that the loop stops '
                      'at `root`.')
read('vnode', [1394, 1421], V_PATHR.format('the jump goes back to the loop\'s test, so a '
                                           'refused step or name is tried again and its '
                                           'error is not the answer'))
read('vnode', [1402], V_PATHR.format('with the test negated a refused name answers 0, '
                                     'and a name found goes on with 1 kept'))
read('vnode', [1507, 1508], V_PATHR.format('the store of EPERM is not jumped over, so a '
                                           'path that reached the root answers EPERM'))
read('vnode', [284], V_CAS)
read('vnode', [115, 434], SUBSET.format('the local keeps a value in the range its choose '
                                        'draws from'))
read('vnode', [12], 'behaviour-preserving: `mv` is not incremented, so the vnode made is '
                    'one of 1 and 2, or NULL, whose count no clause reads and whose hand '
                    'stays empty.')
read('vnode', [52], 'behaviour-preserving: `mv` is not incremented, so the word taken back '
                    'is of vnode 1 or 2, or of NULL, which is 0, and nothing is taken.')
# The second half of the event check's kills, run again on 598.
read('vnode', [1148, 1175, 1415, 1416, 1487],
     V_REL.format('the test of the old count is gone or negated'))
read('vnode', [1224, 1321, 1475], V_CAS)
read('vnode', [564, 1198], 'behaviour-preserving: with `root` = 0 the increment is of the '
                           'count of NULL, which no clause reads, and the operation '
                           'answers EPERM as before.')
read('vnode', [1318], 'behaviour-preserving: `r` is 0 already there (pc 550 stores it, '
                      'and no way from the loop\'s head to pc 600 writes it).')
read('vnode', [1472], V_PATHR.format('with the jump back gone the loop ends after one '
                                     'step up, and answers 0 where it has not reached '
                                     'the root'))
# Read on the program of 698 (X16): survivors no rule settles and no
# reading of X15 carries to.
read('vnode', [198, 199, 641, 642, 692, 693, 725, 726, 747, 748, 774, 775, 1379, 1442,
               1443, 1486], V_REL.format('the test of the old count is gone or negated'))
read('vnode', [157, 186, 346, 629, 680, 714, 735, 762, 795, 1366, 1430, 1451], V_CAS)
read('vnode', [184, 627, 1428], V_LOAD)
read('vnode', [678, 793], V_LOAD + ' The deeper run kills it only by the event '
     'check (a path up through a mount missed in its run 3), which a step moved '
     'can do; no clause fails.')
read('vnode', [206], V_LEAK.format('the file is never freed'))
read('vnode', [207, 208], V_LEAK.format('the file is left live (its word takes a '
                                        'count\'s old value)'))
read('vnode', [676, 791],
     SUBSET.format('the branch reads the previous choice of its local, a value the '
                   'choose could make, and takes one of its ways; on the way that '
                   'skips the choose the local keeps that value'))
read('vnode', [624], SUBSET.format('`wk` keeps an earlier value, and the branch tests it '
                                   'only against 0, so it takes the way a choice of 0 or '
                                   'of 1 takes; `wk` is chosen again (pc 279) before it '
                                   'is read'))
read('vnode', [625], SUBSET.format('the branch reads an earlier `wk` and tests it only '
                                   'against 0, so it takes the way a choice of 0 or of 1 '
                                   'takes; where it skips the choose `wk` is chosen again '
                                   '(pc 279) before it is read'))
read('vnode', [626], SUBSET.format('with the branch gone the walk always starts again '
                                   'from the root, the way a choice of 1 takes'))
read('vnode', [628], V_FREE.format('`wk` (0 or 1)'))
read('vnode', [615], 'behaviour-preserving: the jump skips a test whose answer there is '
                     'fixed, and goes where it would go.')
read('vnode', [618], 'behaviour-preserving: every walk leaves its loop with `stk` = 0 '
                     '(pcs 492 to 501 take frames off until the one taken is NULL, '
                     'which is chosen only at `stk` = 0), and a CPU starts with 0, so '
                     'the store only writes the value already there.')
read('vnode', [657], SUBSET.format('the choose of `lnk` moves above a branch that does '
                                   'not read it, and the way the branch jumps (pc 317) '
                                   'chooses `lnk` again before reading it'))
read('vnode', [729, 730], SUBSET.format('the walk goes on from the link it took off into '
                                        'the tests of `wk` at pcs 317 and 330, which fail '
                                        'for PATH_END, and into a name (pc 343), as the '
                                        'next pass with `wk` a name would; `wk` is chosen '
                                        'again before it is read'))
read('vnode', [669], SUBSET.format('the jump back lands on the choose of `sq` at pc '
                                   '282, so `sq` is chosen twice and the test reads the '
                                   'second, a value the choose at pc 285 could make'))
read('vnode', [1447], 'behaviour-preserving: `r` holds 1 there (the choice at pc 638 '
                      'that leads to pc 651), which is the model\'s value of ERR(ERANGE).')
read('vnode', [1450], V_PATHR.format('the jump lands on the jump back to the loop\'s head '
                                     '(pc 675), so a name too long for the buffer is '
                                     'passed over, the loop goes on up and its error is '
                                     'not the answer'))
V_SPIN = ("a gap, of progress: with `ov` := `sn` gone the retry compares the same "
          "stale `ov` again, so a put whose first compare-and-swap failed spins for "
          "good unless the count comes back to `ov`; every clause holds of a CPU that "
          "spins, and no check says that an operation ends")
read('vnode', [91, 634], V_SPIN)
read('vnode', [95], 'not reached: with the jump back gone a retried compare-and-swap '
                         'is not tested, so where it fails too the put is lost and '
                         '`vcount` fails; every retry in the runs succeeded at once.')
read('vnode', [188], 'not reached: with the compare-and-swap gone `sn` keeps the file\'s '
                     'old count, 1, so where the vnode\'s count is not 1 the retry (pcs '
                     '80 to 82) does the put, and where it is 1 the put is skipped and '
                     '`vcount` fails; no run puts a file\'s vnode while the file holds '
                     'its only reference.')
read('vnode', [667], V_STUCK.format('the jump back now comes before the choose of `sq`, '
                                    'so where the first `sq` fits no link the retry '
                                    'chooses `lnk` again for good'))
read('vnode', [670], V_STUCK.format('the jump back lands past the test at pc 283, so '
                                    'once a choice of link is refused the CPU chooses '
                                    '`lnk` and `sq` again for good'))
V_NL = ("a gap: {}, so a walk answers ELOOP after fewer than SYMLINK_MAX links of "
        "its own; no clause says that ELOOP is answered only where the one walk "
        "followed more than SYMLINK_MAX links (no clause reads `nl`)")
read('vnode', [622], V_NL.format('with the store of 0 gone `nl` counts the links of '
                                 'every walk the CPU has made'))
read('vnode', [988], V_NL.format('with the increment above the branch `nl` counts '
                                 'every component found, not only the links followed'))
read('vnode', [807, 808, 905, 906, 949, 950, 975, 976],
     V_REL.format('the test of the old count is gone or negated'))
read('vnode', [892, 894, 937, 963, 995], V_CAS)
read('vnode', [898, 968], V_SPIN)
read('vnode', [921, 993], V_LOAD)
read('vnode', [833, 834], V_FREE.format('`sk` (STEP_UP or a name)'))
read('vnode', [835, 881, 882, 919],
     SUBSET.format('the local keeps a value in the range its choose draws from'))
read('vnode', [836], V_STUCK.format('with the test of `m` gone ' + V_NULL0))
read('vnode', [875], V_STUCK.format('with the store of NULL gone `m` keeps a mount '
                                    'whose covered word is 0, and the loop loads it '
                                    'again while it stays 0'))
read('vnode', [878], V_STUCK.format('the jump back lands past the test of `m`, so '
                                    + V_NULL0))
read('vnode', [876], SUBSET.format('with the jump back gone the walk up leaves its '
                                   'loop, as it does where the choose of `m` before '
                                   'the jump gives NULL'))
read('vnode', [877], V_AGAIN)
read('vnode', [920], 'behaviour-preserving: with `m` = NULL the body loads the root of '
                     'mount 0, which is 0, and changes nothing.')
read('vnode', [915], 'behaviour-preserving: the jump skips a test whose answer there is '
                     'fixed, and goes where it would go.')
read('vnode', [987], SUBSET.format('with the branch gone the walk follows what it found '
                                   'as a link, the way a choice of 1 takes'))
read('vnode', [679], V_FREE.format('`nd`'))
read('vnode', [1007, 1008, 1023, 1024, 1059, 1060, 1084, 1085],
     V_REL.format('the test of the old count is gone or negated'))
read('vnode', [1012, 1047, 1073], V_CAS)
read('vnode', [1045], V_LOAD)
read('vnode', [1052], V_SPIN)
read('vnode', [1043], SUBSET.format('the branch reads an earlier `wk` and tests it only '
                                    'against 0, so it takes the way a choice of 0 or of 1 '
                                    'takes; where it skips the choose `wk` is chosen again '
                                    '(pc 279) before it is read'))
read('vnode', [1044], SUBSET.format('with the branch gone a link\'s text is always read '
                                    'from the root, the way a choice of 1 takes'))
read('vnode', [1046], V_FREE.format('`wk` (0 or 1)'))
read('vnode', [1103], V_STUCK.format('the jump back now comes before the choose of `sq`, '
                                     'so where the first `sq` fits no link the retry '
                                     'chooses `lnk` again for good'))
read('vnode', [1106], V_STUCK.format('the jump back lands past the test at pc 495, so '
                                     'once a choice of link is refused the CPU chooses '
                                     '`lnk` and `sq` again for good'))
read('vnode', [1105], SUBSET.format('the jump back lands on the choose of `sq` at pc '
                                    '494, so `sq` is chosen twice and the test reads the '
                                    'second, a value the choose at pc 497 could make'))
read('vnode', [1114, 1118, 1137], V_CAS)
read('vnode', [1122, 1141], V_SPIN)
read('vnode', [1129, 1130], V_REL.format('the test of the old count is gone or negated'))

# tty_rw: the simulator checks the wake (no lost wakeup) and the two
# calls the proofs specify (a byte's, `InPost`; a read's take,
# `TakePostL`); the rest of the discipline's data is checked by no
# clause, so its survivors are read by where they are.
read('tty_rw', [18, 19, 674, 675, 970, 1116],
     'behaviour-preserving: `self` is read only by the lock\'s cas, which this program '
     'jumps over (`.br .tt`), so `me` and `self` change nothing')
read('tty_rw', [631, 632], 'behaviour-preserving for the statement: the sequence word is '
                           'bumped after a byte that asked for no wake; a reader woken by it '
                           'rereads, finds its read unanswerable and waits again, and no lost '
                           'wakeup asks only that a wake is not missing')
read('tty_rw', [645, 964, 1382], 'behaviour-preserving: the jump lands on `r := n`, and `r` is '
                            'not read before the next call sets it')
read('tty_rw', [149, 151, 152, 1145, 1148, 1332, 1334, 1335],
     'behaviour-preserving for the specification: the flush sets `len` to 0 beside it, and '
     'the queue is the `len` bytes from `head`, so a queue of none is the same whatever its '
     'head')
read('tty_rw', [161, 163, 164, 1157, 1160, 1283, 1286, 1344, 1346, 1347],
     'behaviour-preserving for the specification: `nl` is set to 0 beside it, and the lines '
     'are the `nl` entries from `lh`, so no lines are the same whatever `lh`')
# Since G9 the flushes, the write's and the read's results and the
# signal after a byte are checked (tty_rw_res.lean): mutants 1149, 1336,
# 1401, 902, 903, 907, 951, 952, 956, 623, 639 and 640, read as gaps
# before, are killed.

# Since G8 the simulator checks new settings too, ldisc_set.lean's
# `SetPost` at 490 of what they were entered with at 457.
read('tty_rw', [1254, 1256, 1258],
     'not reached: the store of VTIME; the workload chooses VTIME 0 always (pc 422), so a '
     'deleted store or a 0 leaves the word as asked. The check states it (`setPostB` compares '
     '`cc[5]` with `s17`): with VTIME 1 to 3 one time in sixteen all three are killed at '
     'step 131783 of the first run, but then the unmutated program\'s eighth deeper run '
     'checks no read that could be answered, so the workload keeps 0')
read('tty_rw', [1281], 'behaviour-preserving: on this branch `now` is 0, the value stored')
read('tty_rw', [1283, 1285, 1286],
     'behaviour-preserving for the specification: `nl` is set to 0 beside it, and the lines '
     'are the `nl` entries from `lh`, so no lines are the same whatever `lh`')
read('tty_rw', [1294, 1295, 1306],
     'behaviour-preserving: the fix-up\'s jumps to its end; falling into the next test, '
     'which this branch fails, or onto the other branch\'s jump, reaches 490 the same')
# 1308, read as a gap (tty_ioctl's result) before G9, is killed by
# `dispPostB` since.
read('tty_rw', [963],
     'behaviour-preserving: the read\'s end falls into the client\'s choice of call with '
     '`f` still 1, which goes on to tty_write with the read\'s `n` (pc 519), a call the '
     'client could have chosen next; the read\'s result is checked at its end (372)')
read('tty_rw', [1370, 1371],
     'behaviour-preserving for what is checked: the wake after the release runs for every '
     'request, not only new settings; a reader woken by it rereads, finds its read '
     'unanswerable and waits again, and no clause forbids a wake that is not owed')
read('tty_rw', [1383],
     'not reached: with the load of TOSTOP gone `stop` keeps the last write\'s, which '
     'differs only when the environment changed the word between two writes of one CPU '
     '(every 5000 steps), and then the write\'s result is checked (`writeRet`)')
read('tty_rw', [1387],
     'behaviour-preserving: every run of the mutant is a run of the original, since with '
     'the choose gone `r` keeps a value the choose could have chosen (proc\'s answer is any '
     'value); `writeRet` is checked of the value the call goes on with')


def tty_rw_fallback(r):
    pc = r['pcs'][0]
    if 457 <= pc <= 490 and r['kind'] == 'swap':
        return ('behaviour-preserving: two accesses of different words inside the copy of '
                'new settings, under the lock, where no other CPU reads them; the runs '
                'execute as the original does, and an end state differs only where a run '
                'ends between the two')
    if 374 <= pc <= 401:
        return ('behaviour-preserving: poll\'s result is checked (`pollRet`, since G9); what '
                'survives is the abstract acquire\'s own lines, a release whose value is '
                'THREAD_NONE\'s 0 already, a load moved past a branch that does not read it, '
                'and a jump onto a pc that goes on to the same place')
    if 402 <= pc <= 518:
        return ('behaviour-preserving or not reached: tty_ioctl\'s dispatch and result are '
                'checked (`DispPost`, `ioctlRet`, since G9); what survives is a deleted '
                'choose of the request\'s locals (the local keeps a value the call could '
                'have been given), a store of a value equal to the one it replaces (`old` is '
                '0 after the cas; the head beside a length of 0), two stores under the lock '
                'swapped, a release whose value is 0 already, and a jump onto a pc that goes '
                'on to the same place, or a path the runs take too rarely')
    if 519 <= pc <= 528:
        return ('behaviour-preserving: tty_write\'s result is checked (`writeRet`, since '
                'G9); a jump onto a pc that goes on to the same place')
    if r['kind'] == 'swap':
        return ('not settled: two accesses of different words, or a local and a word, '
                'exchanged; another CPU would see the order only between them, inside a '
                'call, and no clause the runs check orders them')
    if 16 <= pc <= 238:
        return ('a gap, or not reached: inside a byte\'s call, which `InPost` checks of '
                'memory, the echo, the wake and the signal; the change leaves all of those as '
                'the specification has them in the runs, so it is of a local the end does '
                'not read or of a path the workload does not take')
    if 239 <= pc <= 247:
        return ('behaviour-preserving: the signal after a byte is checked (since G9: '
                'proc_send_pgrp runs exactly when `Spec.input`\'s signal and the group are '
                'nonzero); what survives is the group\'s load moved past the release (no CPU '
                'writes the group\'s word), a release whose value is 0 already, and a jump '
                'onto a pc that goes on to the same place')
    if 248 <= pc <= 372:
        return ('a gap: the read\'s path outside its take (VMIN and VTIME as first read, '
                'the timeout\'s choices, the loop back after a wake); `TakePostL` checks '
                'the take from what the call enters it with, and the read\'s result what '
                'it returns (since G9), and no clause that the take is entered with the '
                'settings\' VMIN and VTIME')
    return ('not settled: the client\'s choice of call and the lock\'s abstracted acquire; '
            'every run of it is a choice the client could make')


FALLBACK['tty_rw'] = tty_rw_fallback

SUMMARY = """## Gaps, most serious first

The sleepq entries below (3, 5, 9, part of 11 and 12, and the two
unsettled ones) name mutants and pcs of the earlier sleepq program;
see its section. The properties are stated as they were found there.

Each is a property no check of the simulator states, named by the
survivors that break it; the owner decides which become clauses.

1. adaptive: mutual exclusion. A CPU that gives up its spin (mutant
   33) or comes back from its wait (91) and falls into the section
   without the lock survives; in the budget's runs two CPUs stand in
   one lock's section in over ten thousand states, and the
   intruder's release clears the holder's owner word. `Held` says
   only that a set owner word names a holder; adaptive.lean proves
   mutual exclusion, but adaptive_sim.py does not check it.
2. xcall: a request is never lost. An owed request (`owe` = 1) is on
   its mailbox's list, on a drainer's chain, or in its initiator's
   push. Without it a push that never links (55), an exchange or a
   link that drops the list (57, 61), and a drain that runs a chain's
   first request and drops the rest (103, 104, 141, 142) all survive,
   and their initiators would wait for good.
3. sleepq: the channel. A queued thread's `wca`/`wcb` are the channel
   it waits on, and a wake or a move takes only threads whose channel
   is the one asked for. Forty-seven survivors record a wrong channel or
   take a thread whose channel the scan never matched.
4. kva_region: conservation of records. Every donated record is on
   the extent list or the pool. Thirteen survivors lose a record or
   the pool's tail (22, 24, 121, 124 to 127, 256, 259 to 262, 300).
   Lost pages are caught now: the count that nfree is the sum of the
   free list, added to kva_region_sim.py while this ran, kills the
   fifteen survivors of the earlier run that lost extents or a
   merge's pages, and the fifteen that left nfree wrong.
5. sleepq: a wait's result. WOKEN only after a wake or kick took it,
   SLEEPQ_INTR only for an interruptible wait (`flags` not 0) that was
   signalled, and a kick's mark one of its reasons. Survivors: a mark
   not cleared at the wait's start, a stale `r`, a woken wait
   returning INTR, an uninterruptible wait interrupted (mutants 30 to
   33, 49, 114 to 118, 123, 124, 135, 136, 679).
6. vnode: the release. `vnode_release` runs on exactly the put that
   takes a count from one to zero; fifty-four survivors of the
   program of 698 move it (the tests of the old count at pcs 42, 83,
   150, 201, 272, 297, 313, 324, 337, 353, 400, 420, 433, 448, 457,
   474, 487, 509, 519, 533, 562, 609, 629, 646, 659, 682 and 691,
   gone or negated: the walk over links puts at eleven more places),
   since the release is a primitive the model does not run. And a
   file whose count reached zero, or a refused mount, is freed (206
   to 208, 365 to 368, 484 to 487; pcs 87, 153, 154, 204, 205).
7. vnode: vfs_path_of stops at the caller's root. With the loop's
   test at pc 551 gone or negated (1213, 1214), or the jump back at
   pc 675 landing past it (1474), the walk up steps past `root`;
   every reference is still put, and no clause of vnode.lean's `Inv`
   says that `cur` is never above the root (the model has no tree).
   Stated since X17 (889deab, files/vnode_path.lean's path_stops);
   vnode_sim.py's PathOK check kills these on main, not at c14b00c,
   the tree this report's vnode section is of.
8. xcall: an initiator never posts to its own mailbox (42), so a
   request runs once on each CPU.
9. sleepq: a wake takes at most `n` threads, a move at most `nwake`
   and `nmove` (247, 249, 341, 342, 404, 405, 415, 417, 509, 510,
   524, 526, 656).
10. adaptive: `nwait` counts the threads enrolled on the lock (`onts`
    = l): a sleeper that leaves its wait still enrolled, or a count
    not lowered, survives (73, 75, 76, 79, 81, 84, 158).
11. Progress, which the plain runs of sleepq_sim.py, xcall_sim.py and
    vnode_sim.py do not check at all, and whole_sim.py and
    adaptive_sim.py check only inside the trip or the wake they bound:
    a lock never released, a spin that never rereads, a request never
    completed, a wake list never drained, a pick that finds nothing in
    full queues, a walk up through the mounts that never leaves its
    loop (vnode 836, 875, 878, 1265, 1304, 1307; pcs 366, 385, 386,
    575, 594, 595; X17's up_step check kills these on main, where
    u1b made the crossing a choice), a put whose retry compares a
    stale `ov` for good (91, 634, 898, 968, 1052, 1122, 1141; pcs 39,
    269, 397, 430, 471, 506, 516), the walk's choice of a frame's link
    retried for good (667, 670, 1103, 1106; pcs 285, 286, 497, 498).
12. Smaller: thread_life's recycle leaving `dead` = 1 (76); vnode's
    mount made with no root (454, 455; pcs 190, 191) and vfs_path_of's
    answer, which no clause of `Inv` states (1212, 1394, 1402, 1421,
    1450, 1472, 1506 to 1508, 1510; pcs 550, 636, 639, 649, 663, 675,
    693 to 695; both stated since X17, whose checks kill on main the
    ones X15 listed; 1450 is new and was not run there), and the
    walk's count of links: ELOOP after fewer than SYMLINK_MAX links
    of the one walk (622, 988; pcs 263, 439, 440), since no clause
    reads `nl`; sleepq's move returning a wrong count (518, 658,
    659).
13. tty_rw: the read's path outside its take, VMIN and VTIME as the
    first turn loads them and the timer's choices (pcs 253 to 282).
    The calls' results are checked since G9 (tty_rw_res.lean: the
    dispatch, the flushes, poll, write, read and the signal after a
    byte, killing 1149, 1336, 1308, 902, 951 and 1401 among 153), and
    new settings since G8 but VTIME's store, whose workload is 0.

Not gaps of an invariant, but of a simulator: thread_life_sim.py
checks only the lifetime clauses, so the scheduler code inside its
program (the wake, the pick, the switch) is checked by nothing there
(whole_sim.py checks it of its own program); adaptive_sim.py checks
only locks 1 to 3, so a mutant whose lock number leaves that range
(7, 8, 9) is checked by nothing.

Not settled, and worth a longer run: a deleted first load of a spin
(sleepq 394, whole 97) and a stale index (sleepq 698, whole 276)
are usually the fresh value, and would be a race the clauses ought
to catch where they are not."""

NOTES = """## The crashes

- xcall 1 and 144, adaptive 6 and 179, kva_region 1 and 342: the
  change sends a CPU past the program's last instruction, and the
  simulator indexes the program there (an IndexError). In the model
  such a CPU halts.
- adaptive, the other 25: the bound's check after a step takes the
  least rank over the candidates while a wake is still pending, and
  finds none (`min()` of nothing, adaptive_sim.py's live_after). The
  check before the next step would report it as `bound: lock l
  pending, no candidate`, so these are kills in all but name: a
  wake owed with no CPU on its way to it.
"""


# --- Command line ----------------------------------------------------

def report_counts(path):
    """The counts table of the report, if there is one."""
    try:
        text = open(path).read()
    except OSError:
        return None
    m = re.search(r'\| simulator .*?\n(?:\|.*\n)+', text)
    return m.group(0).strip() if m else None


def report_row(path, name):
    """The report's counts row for one simulator, if there is one."""
    try:
        text = open(path).read()
    except OSError:
        return None
    m = re.search(rf'^\| {re.escape(name)} \|.*$', text, flags=re.M)
    return m.group(0) if m else None


def write_sections(sims, path):
    """Rewrite in the report only these simulators' budget lines,
    counts rows and sections, the rest as it is: what a run of some
    of them can say, so the next `--all` matches every row."""
    import tempfile
    with tempfile.NamedTemporaryFile('r', suffix='.md') as tmp:
        write_report(sims, tmp.name)
        new = open(tmp.name).read()
    text = open(path).read()
    for s in sims:
        name = s['name']
        item = rf'^- {re.escape(name)}: .*?\n(?=- |\n)'
        sect = rf'^## {re.escape(name)}\n.*?(?=^## )'
        row = rf'^\| {re.escape(name)} \|.*\n'
        for pat, flags in ((item, re.M | re.S), (sect, re.M | re.S), (row, re.M)):
            got = re.search(pat, new, flags=flags)
            old = re.search(pat, text, flags=flags)
            if got is None or old is None:
                raise SystemExit(f'{name}: no {pat!r} in the report')
            text = text[:old.start()] + got.group(0) + text[old.end():]
    with open(path, 'w') as f:
        f.write(text)


def main(argv):
    sys.dont_write_bytecode = True    # no __pycache__ by the simulators
    if os.environ.get('PYTHONHASHSEED') != '0':
        os.environ['PYTHONHASHSEED'] = '0'
        os.execv(sys.executable, [sys.executable] + argv)
    args = argv[1:]
    jobs = os.cpu_count() or 1
    if '-j' in args:
        i = args.index('-j'); jobs = int(args[i + 1]); del args[i:i + 2]
    if '--report-from' in args:
        import json
        pre = args[args.index('--report-from') + 1]
        sims = []
        only = [a for a in args if a in SIMS]
        for name in only or SIMS:
            s = json.load(open(f'{pre}.{name}'))
            s['base']['cover'] = {int(p): {**v, 'differs': {int(k): n for k, n in
                                                            v['differs'].items()}}
                                  for p, v in s['base']['cover'].items()}
            s['sites'] = clause_sites(name, load_module(name))
            sims.append(s)
        (write_sections if only else write_report)(sims, REPORT)
        print(table(sims))
        print(f'wrote {os.path.relpath(REPORT, ROOT)}')
        return 0
    names = list(SIMS) if '--all' in args else [a for a in args if a in SIMS]
    if not names:
        print(__doc__); return 2
    if '--list' in args:
        for name in names:
            init_worker(name)
            for mu in WORKER['muts']:
                ins = ' / '.join(show_ins(WORKER['orig'][p]) for p in mu['pcs'])
                print(f"{name} {mu['k']}: pc {'/'.join(map(str, mu['pcs']))} {ins}: {mu['change']}")
        return 0
    if '--mutant' in args:
        k = int(args[args.index('--mutant') + 1])
        s = run_sim(names[0], 1, only=[k], log=False, deep='--deep' in args)
        r = s['results'][0]
        print(f"{names[0]} {k}: pc {'/'.join(map(str, r['pcs']))} {' / '.join(r['ins'])}: "
              f"{r['change']}")
        print(f"  {r['outcome']} {r.get('clause', '')} {r.get('where', '')} {r.get('msg', '')}")
        print(f"  same end states as the unmutated program: {r['same']}")
        if 'deep' in r:
            d = r['deep']
            print(f"  deeper: {d['outcome']} {d.get('clause', '')} {d.get('where', '')} "
                  f"{d.get('msg', '')}")
        return 0
    sims = []
    t0 = time.time()
    only = None
    if '--only' in args:
        only = [int(x) for x in args[args.index('--only') + 1].split(',')]
    for name in names:
        s = run_sim(name, jobs, only=only, deep='--deep' in args or '--write' in args)
        c = counts(s)
        print(f"  {name}: {c['KILLED']} killed, {c['SURVIVED']} survived, {c['CRASHED']} crashed "
              f"in {s['secs']} s", flush=True)
        sims.append(s)
        if '--json' in args:
            import json
            with open(args[args.index('--json') + 1] + f'.{name}', 'w') as f:
                json.dump({**s, 'results': [{x: y for x, y in r.items() if x != 'prints'}
                                            for r in s['results']],
                           'base': {x: y for x, y in s['base'].items() if x != 'prints'}},
                          f, default=str)
    print()
    print(table(sims))
    print(f'\n{time.time() - t0:.0f} s in all, {jobs} workers')
    if '--all' in args:
        if '--write' in args:
            write_report(sims, REPORT)
            print(f'wrote {os.path.relpath(REPORT, ROOT)}')
        else:
            old = report_counts(REPORT)
            if old is None:
                print('no report to compare with')
            elif old == table(sims):
                print(f'counts match {os.path.relpath(REPORT, ROOT)}')
            else:
                print(f'counts DIFFER from {os.path.relpath(REPORT, ROOT)}:\n{old}')
                return 1
    elif '--write' in args:
        write_sections(sims, REPORT)
        print(f'wrote {", ".join(names)} in {os.path.relpath(REPORT, ROOT)}')
    else:
        rows = table(sims).split('\n')[2:]
        old = [report_row(REPORT, name) for name in names]
        if old == rows:
            print(f'counts match {os.path.relpath(REPORT, ROOT)}')
        else:
            print(f'counts DIFFER from {os.path.relpath(REPORT, ROOT)}:')
            for x in old:
                print(x)
            return 1
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
