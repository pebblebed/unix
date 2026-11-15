# Copyright 2026 Pebblebed Management Company, LLC.
# hal/fpu_life.lean's invariant on executions, before its proof
# (HACKING.md, traps: check an invariant on executions first). The
# program and its machine are threads/life2_sim.py's (life2.lean's
# progL, read from the file, and model/Sem.lean's step); this script
# checks, after every step, every clause of fpu_life.lean's `CpuF`
# and `FInv`: hal/fpu_loop.lean's clauses at their pcs in this
# program (fpu_loop.lean's pc p is p + 152 here) and the windows this
# program adds, a new thread's first act (12..18), thread_free's
# reset of `ct` (39..41) and the fork's start block (141..145).
# `area` is windowed by the CPUs whose `self` or `ct` is the thread,
# the start block by the creator between its two stores. Also
# checked, and not a clause: the start block unwindowed (as
# life2_sim.py has it), which the proof does not state.
# A mutation must fail: `nocopy` (the first act sets the ghost and
# not the area), `noreset` (the reset zeroes the area and not the
# mark), `nosblk` (the creator writes no start
# block, so a new thread copies a stale one). The first act's
# clear of the mark alone dropped breaks no clause: thread_free's reset
# has cleared it (threads/life2.lean's docstring; life2_sim.py,
# `nomark1`).
# With `tso` first, the same clauses of the drained view of
# executions under x86-TSO, on life2_sim.py's store-buffer machine
# (model/Switch.lean's; that script's header says what else it
# checks there).
# From the repository root:
#   python3 arch/x86_64/hal/fpu_life_sim.py [tso] [runs] [mut]
import importlib.util, os, sys
sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
TSO = len(sys.argv) > 1 and sys.argv[1] == 'tso'
if TSO: del sys.argv[1]
MUT = sys.argv[2] if len(sys.argv) > 2 else ''
RUNS = int(sys.argv[1]) if len(sys.argv) > 1 else 200
sys.argv = [sys.argv[0]] + (['tso'] if TSO else [])
spec = importlib.util.spec_from_file_location(
    'life2_sim', os.path.join(HERE, '..', '..', '..', 'threads', 'life2_sim.py'))
L = importlib.util.module_from_spec(spec)
spec.loader.exec_module(L)
P = L.PROG

FD = 152                                     # fpu_loop.lean's pc p is p + FD
assert P[18 + FD] == ('.label', 'cli')
assert P[14] == ('.store', ('Ref.at', 'fcpu', ('.var', 'self')), ('.lit', 0))
assert P[39] == ('.store', ('Ref.at', 'fcpu', ('.var', 'ct')), ('.lit', 0))
assert P[142][1][1] == 'sblk' and P[144][1][1] == 'want' and P[145][1][1] == 'start'

if MUT == 'nocopy':
    P[16] = ('.label', 'mut')
elif MUT == 'noreset':
    P[39] = ('.label', 'mut')
elif MUT == 'nosblk':
    P[142] = ('.label', 'mut')
elif MUT:
    raise SystemExit('unknown mutation ' + MUT)

def F(p): return p + FD
BDIRTY = {17, F(15), F(33), F(34), F(35)}
VDIRTY = {F(26), F(27), F(32), F(33), F(34), F(35)}
Bad = L.Bad
COUNT = {'unwindowed_start_fail': 0, 'first': 0, 'reset': 0, 'fork': 0}

def check_f(s, n):
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: g.get((w, i), 0)
    for k in range(n):
        c = cpus[k]; pc = c['pc']
        l = lambda x: L.L_(c, x)
        sf, ct = l('self'), l('ct')
        def need(name, ok):
            if not ok: raise Bad(f'CpuF.{name}: cpu {k} at {pc} self {sf} ct {ct}')
        if pc == 13: need('sb13', l('sb') == G('start', sf))
        if pc in (14, 15): need('fs', G('sblk', sf) == G('want', sf))
        if pc in (16, 17): need('fim', l('im') == G('want', sf))
        if pc == 18: need('fv', G('val', sf) == G('want', sf))
        if pc in (15, 16): need('fclr', G('fcpu', sf) == 0)
        if pc == 17: need('fa17', G('area', sf) == l('im'))
        if pc == 40: need('rclr', G('fcpu', ct) == 0)
        if pc == 41: need('r41', G('area', ct) == 0)
        if pc == 142: need('c142', l('im') == G('val', sf))
        if pc in (143, 144): need('c143', G('sblk', ct) == G('val', sf))
        if pc == 144: need('c144', l('gv') == G('val', sf))
        if pc == 145: need('c145', G('sblk', ct) == G('want', ct))
        if F(29) <= pc <= F(31) or F(33) <= pc <= F(35):
            need('r3', G('reg', k) == G('val', sf))
        if pc == F(32): need('r32', G('reg', k) == l('v'))
        if pc == F(35): need('r35', l('r') == G('reg', k))
        if F(22) <= pc <= F(24) or F(29) <= pc <= F(35):
            need('marked', G('owner', k) == sf and G('fcpu', sf) == k + 1)
        if pc in (F(14), F(15)): need('clr', G('fcpu', sf) == 0)
        if pc == F(15): need('a15', G('area', sf) == l('v'))
        if pc in (F(20), F(21)): need('oLoc', l('o') == G('owner', k))
        if pc == F(21): need('fLoc', l('f') == G('fcpu', sf))
        if F(26) <= pc <= F(28): need('own', G('owner', k) == sf)
        if pc == F(27): need('a27', l('a') == G('area', sf))
        if pc == F(28): need('r28', G('reg', k) == G('area', sf))
    def at(pcs, loc, t): return any(cpus[k]['pc'] in pcs and L.L_(cpus[k], loc) == t for k in range(n))
    for t in range(0, 14):
        if G('area', t) != G('val', t) and not (at(BDIRTY, 'self', t) or at({41}, 'ct', t)):
            raise Bad(f'FInv.area: thread {t}')
        if G('start', t) == 1 and G('sblk', t) != G('want', t):
            if not at({143, 144}, 'ct', t): raise Bad(f'FInv.fork: thread {t}')
            COUNT['unwindowed_start_fail'] += 1
    for k in range(n):
        t = G('owner', k)
        if G('fcpu', t) == k + 1 and G('reg', k) != G('area', t):
            if not (cpus[k]['pc'] in VDIRTY and L.L_(cpus[k], 'self') == t):
                raise Bad(f'FInv.V: cpu {k} thread {t}')
    for t, x in s['ctx'].items():
        if x['pc'] not in (L.ENTRY, 0): raise Bad(f'FInv.ctx: {t} at {x["pc"]}')
    for k in range(n):
        pc = cpus[k]['pc']
        if pc == 18: COUNT['first'] += 1
        if pc == 41: COUNT['reset'] += 1
        if pc == 145: COUNT['fork'] += 1

orig = L.check
def check(s, n):
    if not MUT: orig(s, n)
    check_f(s, n)
L.check = check

def main():
    bad = 0
    L.NOREL = bool(MUT)
    for seed in range(RUNS):
        n = 1 + seed % 4
        L.CAP[0] = L.run_cap(seed)
        try:
            (L.one_run_tso if TSO else L.one_run)(seed, n, 40000)
        except Bad as e:
            bad += 1
            print('FAIL', e)
            if bad >= 3: break
    print(f'{"tso, " if TSO else ""}{RUNS} runs{" of mutation " + MUT if MUT else ""}: {bad} failed; '
          f'counts {L.COUNT} {COUNT}')
    if MUT: sys.exit(0 if bad else 1)
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
