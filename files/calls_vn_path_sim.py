# Copyright 2026 Pebblebed Management Company, LLC.
# Check on executions, before it is proved, that files/vnode_path.lean's
# `PathOK` holds of files/calls_vn.lean's joined program as its pc map
# sees each CPU (PLAN.md, x-getcwd-vnode-path): after every step, of
# every CPU, the clauses of `PathOK` read at the CPU's place through
# `phiT` with its locals through `keptL` (the map `m` of
# files/calls_vn_tab.lean: `m.abs`). That is sys_getcwd's use of
# vfs_path_of, the joined program's own copy of it (pcs 5422 to 5569),
# as well as the test round's copy. Check up_step in every copy of
# the climb, including ordinary walks. Nothing is transliterated by hand:
# the program, the map and the kept locals are the literals of
# files/calls_vn_tab.lean, and the clauses and the interpreter are
# files/vnode_sim.py's, which reads them from the Lean text.
# Random interleavings, steered toward sys_getcwd and chdir; the events
# the clauses are about in getcwd's copy (the loop's body entered, a
# step up through a mount, a pass refused, the return with zero and
# with an error, with no context) are counted, and a run with none of
# some kind fails. With --mutant, the loop's test in getcwd's copy is
# made to let a CPU in whatever it stands on, and the run must fail.
# From the root:
#   python3 files/calls_vn_path_sim.py [steps] [cpus] [seed] [--mutant]
import os
import random
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vnode_sim as vs  # noqa: E402

TAB = open('files/calls_vn_tab.lean', encoding='utf-8').read()
GETCWD = (5422, 5569)     # sys_getcwd's copy of vfs_path_of
LOOP_TEST = 5424          # its loop's test: .br (.ne cur root) 5549


def read_listing():
    body = TAB[TAB.index('-- BEGIN prog'):TAB.index('-- END prog')]
    body = body[body.index('[\n') + 2:body.index('\n    ]')]
    prog = []
    for line in body.split('\n'):
        line = re.sub(r',?\s*--.*$', '', line)
        toks = vs.tokens(line)
        ins, i = [], 0
        while i < len(toks):
            item, i = vs.sexpr(toks, i)
            ins.append(item)
        prog.append(ins)
    return prog


def read_phi():
    body = TAB[TAB.index('def phiT'):TAB.index('-- END phi')]
    return [int(x) for x in re.findall(r'\d+', body[body.index('['):])]


def read_kept():
    body = TAB[TAB.index('def keptL'):]
    body = body[:body.index('\n\n')]
    return set(re.findall(r'x == "([^"]*)"', body))


class Abs:
    """`m.abs c`: the place through the map, the kept locals."""
    def __init__(self, c, phi, kept):
        self.pc = phi[c.pc] if c.pc < len(phi) else 698
        self.id = c.id
        self.l = {x: v for x, v in c.l.items() if x in kept}


# In getcwd's copy, by the place it maps to: the events.
EVENTS = [
    (lambda a: a.pc == 552, 'getcwd: the loop body entered'),
    (lambda a: a.pc == 576, 'getcwd: a step up through a mount'),
    (lambda a: a.pc == 616 and a.l.get("m", 0) == 0, 'getcwd: parent retained'),
    (lambda a: a.pc == 636, 'getcwd: a step refused'),
    (lambda a: a.pc == 675, 'getcwd: a pass done'),
    (lambda a: a.pc == 696 and a.l.get('root', 0) != 0 and a.l.get('r', 0) == 0,
     'getcwd: answered zero'),
    (lambda a: a.pc == 696 and a.l.get('root', 0) != 0 and a.l.get('r', 0) != 0,
     'getcwd: answered an error'),
    (lambda a: a.pc == 696 and a.l.get('root', 0) == 0, 'getcwd: no context'),
]

EPISODE = 4000


def run(steps, ncpu, seed, mutant=False):
    rng = random.Random(seed)
    prog, phi, kept = read_listing(), read_phi(), read_kept()
    assert len(prog) == len(phi), (len(prog), len(phi))
    assert prog[LOOP_TEST] == ['.br', ['.ne', ['.var', 'cur'], ['.var', 'root']], 5549]
    if mutant:
        prog = list(prog)
        prog[LOOP_TEST] = ['.br', '.tt', 5549]
    vs.read_defs()
    path = vs.read_struct('PathOK', vs.SRC2)
    seen = [0] * len(EVENTS)
    for first in range(0, steps, EPISODE):
        g, cpus = vs.G(), [vs.Cpu(i) for i in range(ncpu)]
        for n in range(first, min(first + EPISODE, steps)):
            k = rng.randrange(ncpu)
            c = cpus[k]
            pc = c.pc
            ins = prog[pc]
            v = rng.randrange(16) if rng.random() < 0.9 else rng.randrange(40)
            if ins[0] == '.choose':
                bound = vs.ev(ins[2], c)
                if ins[1] == 'kind':
                    v = rng.choice((5, 5, 5, 5, 3, 3, 0, 4))      # getcwd, chdir
                elif ins[1] == 'again':
                    # calls, mostly; a round between them now and then
                    v = 1 if rng.random() < 0.7 else 0
                elif ins[1] == 'op':
                    # rounds that make vnodes, keep them elsewhere and
                    # mount on them: what a call's context is made of
                    v = rng.choice((0, 0, 1, 1, 2, 3, 3, 10, 10, 11, 12, 13, 14))
                elif rng.random() < 0.9 and bound < (1 << 32):
                    v = rng.randrange(bound)
            a = Abs(c, phi, kept)
            # vnode_path.lean, parent_step: the emitted reverse
            # step takes the NULL choice in both copies of pathOf.
            if a.pc == 615:
                v = 0
            rank = vs.ENV['upRank'](a)
            if GETCWD[0] <= pc <= GETCWD[1]:
                for i, (when, _) in enumerate(EVENTS):
                    if when(a):
                        seen[i] += 1
            if ins[0] == '.store':
                # sys_getcwd's two to `len`, which vnode.lean's
                # program has none of: sequentially consistent here
                g[vs.ref(ins[1], c)] = vs.ev(ins[2], c)
                c.pc += 1
            else:
                vs.step(prog, g, c, v)
            if rank:
                error = vs.check_up(Abs(c, phi, kept), rank)
                if error:
                    print(f'step {n} from pc {pc}: {error}')
                    return 1
            for cc in cpus:
                a = Abs(cc, phi, kept)
                for name, clause in path:
                    if not clause(g, a):
                        print(f'step {n}: CPU {k} from pc {pc} ({ins}):'
                              f' PathOK.{name} of CPU {cc.id} at pc {cc.pc}'
                              f' (mapped {a.pc})')
                        print('  locals:', dict(sorted(cc.l.items())))
                        return 1
    for i, (_, name) in enumerate(EVENTS):
        print(f'  {seen[i]:8d}  {name}')
    bad = [name for i, (_, name) in enumerate(EVENTS) if seen[i] == 0]
    if bad:
        print('no event of kind: ' + ', '.join(bad))
        return 2
    print(f'{steps} steps on {ncpu} CPUs, seed {seed}: PathOK held through the map')
    return 0


if __name__ == '__main__':
    a = [x for x in sys.argv[1:] if not x.startswith('--')]
    mutant = '--mutant' in sys.argv
    steps = int(a[0]) if a else 400000
    ncpu = int(a[1]) if len(a) > 1 else 3
    seed = int(a[2]) if len(a) > 2 else 1
    r = run(steps, ncpu, seed, mutant)
    if mutant:
        if r == 1:
            print('the mutant was caught')
            sys.exit(0)
        print('the mutant was not caught')
        sys.exit(1)
    sys.exit(r)
