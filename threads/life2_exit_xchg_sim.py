# Copyright 2026 Pebblebed Management Company, LLC.
# thread_exit's push as an exchange, in threads/life2.lean's program,
# on executions under sequential consistency and under x86-TSO
# (PLAN.md, X12d). threads/thread_exit_xchg_sim.py is the same for
# threads/thread_life.lean's program. Not the tree's program until
# X12d lands: life2.lean's eight instructions at 193 to 200 are
# replaced in memory by
#     xold = xchg(thread_zombies, xt);       193  cannot lose
#     xt->reap_next = xold;                  194  the link, after
# and six assignments of a ghost (195 to 200), so that no pc moves.
# The program and both machines are threads/life2_sim.py's, with
# every check it makes.
#
# Checked beside them after every step (under x86-TSO, of the drained
# view), the zombie lists read through `link`: a thread's word
# `reap_next`, or for a thread whose pusher stands at 194 the head
# that pusher exchanged out:
#   - `zombies`, `reaping` and the list in the reaper's hand at its
#     take (30) are chains without a repeat, of exited threads;
#   - a thread at 194 is on one of them, is in no other pusher's hand
#     and is not published BLOCKED;
#   - the reaper reads a link (36) and stores it (37) only of a thread
#     that is not at 194: it has seen the thread BLOCKED;
#   - no zombie is lost: an exited thread not yet recycled is before
#     its exchange (193), listed, or in the reaper's hand (38 to 42);
#   - the record thread_free resets is on no list (life2_sim.py's
#     `recycle_unlisted`, which follows the word alone).
# Under x86-TSO, of the machine itself:
#   - `link_drained`: when the reaper loads a zombie's link no CPU has
#     a store of that link pending. The exchange drains nothing after
#     itself, so the link's store waits in its CPU's buffer; the
#     thread is published BLOCKED by a later store of the same CPU,
#     and the buffer is first in, first out;
#   - the windows and the stable set are life2_sim.py's, computed
#     again for this program: 193 is no longer a load, so the one
#     load left outside the stable set is 34, and the comparison
#     program differs from this one at 30 and 37 alone.
# The run fails if no exchange or take ever met a link still pending.
#
# Wrong programs, each of which must fail:
#   noblocked  the reaper unlinks a zombie without reading its state
#   nolink     the exchange alone, the link never stored
#   linkfirst  the head read, the link stored, then the exchange: a
#              push or a take between them loses threads
# and, under x86-TSO, life2_sim.py's wrong machines `nofifo` and
# `early`. From the repository root:
#   python3 threads/life2_exit_xchg_sim.py [runs] [mut]
#   python3 threads/life2_exit_xchg_sim.py tso [runs] [mut]
#   python3 threads/life2_exit_xchg_sim.py tso nofifo [runs]
import importlib.util, os, sys
sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
TSO = len(sys.argv) > 1 and sys.argv[1] == 'tso'
if TSO: del sys.argv[1]
MACH = ''
if TSO and len(sys.argv) > 1 and sys.argv[1] in ('nofifo', 'early'):
    MACH = sys.argv[1]; del sys.argv[1]
RUNS = int(sys.argv[1]) if len(sys.argv) > 1 else 200
MUT = sys.argv[2] if len(sys.argv) > 2 else ''
sys.argv = [sys.argv[0]] + (['tso'] if TSO else []) + ([MACH] if MACH else [])
spec = importlib.util.spec_from_file_location('life2_sim', os.path.join(HERE, 'life2_sim.py'))
L = importlib.util.module_from_spec(spec)
spec.loader.exec_module(L)
P = L.PROG
Bad = L.Bad

X = 193                                      # the exchange; X + 1 the link's store
OLD = [('.load', 'xold', ('Ref.scalar', 'zombies')),
       ('.store', ('Ref.at', 'reap_next', ('.var', 'xt')), ('.var', 'xold')),
       ('.cas', 'xseen', ('Ref.scalar', 'zombies'), ('.var', 'xold'), ('.var', 'xt'))]
XCHG = ('.xchg', 'xold', ('Ref.scalar', 'zombies'), ('.var', 'xt'))
if P[X] == OLD[0]:
    assert [P[X + i] for i in range(3)] == OLD and P[X + 7] == ('.jmp', X + 3), 'life2.lean\'s push is not where this file expects it'
    P[X] = XCHG
    P[X + 1] = OLD[1]
    for p in range(X + 2, X + 8):
        P[p] = ('.assign', 'xseen', ('.var', 'xold'))
assert P[X] == XCHG and P[X + 1] == OLD[1] and P[X - 1][1][1] == 'dead', P[X - 1:X + 2]
TAKE = L.one(lambda x: x[0] == '.xchg' and x[2] == ('Ref.scalar', 'zombies') and x[3] == ('.sym', 'THREAD_NONE', 0))
RLINK = L.one(lambda x: x[0] == '.load' and x[2] == ('Ref.at', 'reap_next', ('.var', 'rz')))
assert (TAKE, RLINK, L.RST) == (29, 36, 39), (TAKE, RLINK, L.RST)
assert P[TAKE + 1] == ('.store', ('Ref.scalar', 'reaping'), ('.var', 'rz'))
assert P[RLINK + 1] == ('.store', ('Ref.scalar', 'reaping'), ('.var', 'rn'))

if MUT == 'noblocked':
    P[L.RSEEN] = ('.label', 'mut')
elif MUT == 'nolink':
    P[X + 1] = ('.label', 'mut')
elif MUT == 'linkfirst':
    P[X], P[X + 1] = OLD[0], OLD[1]
    P[X + 2] = ('.xchg', 'xseen', ('Ref.scalar', 'zombies'), ('.var', 'xt'))
elif MUT:
    raise SystemExit('unknown mutation ' + MUT)

if TSO:
    # life2_sim.py's windows, comparison program and stable set, of this program
    L.PROG2[:] = P
    L.PROG2[30] = ('.xchg', 'hv', ('Ref.scalar', 'reaping'), ('.var', 'rz'))
    L.PROG2[37] = ('.xchg', 'rz', ('Ref.scalar', 'reaping'), ('.var', 'rn'))
    L.WIN = L._least_windows(P)
    L.WIN2 = L._least_windows(L.PROG2)
    L.STAB = {p: L.stab_class(P, p) for p in sorted(L.WIN) if p < L.N and P[p][0] == '.load'}
    L.STAB2 = {p: L.stab_class(L.PROG2, p) for p in sorted(L.WIN2) if p < L.N and L.PROG2[p][0] == '.load'}
    if not MUT:
        assert [p for p in L.STAB if L.STAB[p] is None] == [34], L.STAB
        assert all(L.STAB2.values()) and 34 not in L.STAB2 and 36 not in L.STAB2, L.STAB2
        assert all(p in L.WIN for p in range(X + 1, X + 12)) and X + 1 in L.WIN2
    L.NOREL = bool(MUT)

# A pusher is held now and then around its exchange and its link's
# store, as life2_sim.py holds a waker around its take: exits are
# rare in this program, and two must meet.
L.STALL = L.STALL + (X, X + 1, X + 2)
lv = L.L_
def linking(c):                              # published, its link not yet stored
    return c['pc'] == X + 1 and MUT != 'linkfirst'
def prepush(c):                              # exited, its exchange not yet made
    return c['pc'] == X or (MUT == 'linkfirst' and c['pc'] in (X + 1, X + 2))

def link(s, n, h):
    for k in range(n):
        c = s['cpu'][k]
        if linking(c) and lv(c, 'xt') == h:
            return lv(c, 'xold')
    return s['g'].get(('reap_next', h), 0)

def chain(s, n, h, what):
    out = []
    while h != 0:
        if h in out or len(out) > 20: raise Bad(f'{what}: a cycle at {h}: {out}')
        out.append(h); h = link(s, n, h)
    return out

def lists(s, n):
    G = lambda w, i: s['g'].get((w, i), 0)
    lz = chain(s, n, G('zombies', 0), 'zombies'); lp = chain(s, n, G('reaping', 0), 'reaping')
    lq = []
    for k in range(n):
        c = s['cpu'][k]
        if c['pc'] == TAKE + 1:
            lq = chain(s, n, lv(c, 'rz'), 'the taken list')
            if lp: raise Bad(f'reaping is not empty at the take: {lp}')
    return lz + lp + lq

MET = dict(pushes=0, takes=0, pending=0, links=0)

def check_x(s, n):
    G = lambda w, i: s['g'].get((w, i), 0)
    cpus = s['cpu']
    allm = lists(s, n)
    if len(set(allm)) != len(allm): raise Bad(f'a zombie is listed twice: {allm}')
    for t in allm:
        if G('dead', t) != 1: raise Bad(f'listed thread {t} has not exited: {allm}')
    for k in range(n):
        c = cpus[k]; pc = c['pc']
        if linking(c):
            t = lv(c, 'xt')
            if t not in allm: raise Bad(f'thread {t} past its exchange is not listed: {allm}')
            if G('state', t) == L.BLOCKED: raise Bad(f'thread {t} storing its link is published BLOCKED')
            if sum(1 for j in range(n) if linking(cpus[j]) and lv(cpus[j], 'xt') == t) != 1:
                raise Bad(f'two pushers of thread {t}')
        if prepush(c) and lv(c, 'xt') in allm:
            raise Bad(f'pushing thread {lv(c, "xt")}, already listed: {allm}')
        if X + 2 <= pc <= X + 7 and MUT not in ('linkfirst', 'nolink') and G('reap_next', lv(c, 'xt')) != lv(c, 'xold'):
            raise Bad(f'cpu {k} at {pc}: the link is not the head exchanged out')
        if pc in (RLINK, RLINK + 1) and any(linking(cpus[j]) and lv(cpus[j], 'xt') == lv(c, 'rz') for j in range(n)):
            raise Bad(f'the reaper reads the link of thread {lv(c, "rz")}, still storing it')
        if RLINK + 2 <= pc <= L.RST + 3 and lv(c, 'rz') in allm:
            raise Bad(f'recycle_unlisted: {lv(c, "rz")} at thread_free is listed: {allm}')
    for t in L.WORKERS:
        if G('dead', t) == 1 and t not in allm:
            if not any((prepush(c) and lv(c, 'xt') == t) or (RLINK + 2 <= c['pc'] <= L.RST + 3 and lv(c, 'rz') == t)
                       for c in cpus[:n]):
                raise Bad(f'zombie {t} is lost: on no list, in no hand')

orig_check = L.check
def check(s, n):
    orig_check(s, n)
    check_x(s, n)
L.check = check

orig_pre = L.pre_check
def pre_check(s, n, k):
    c = s['cpu'][k]; pc = c['pc']
    if 'buf' not in s:
        if any(linking(s['cpu'][j]) for j in range(n) if j != k):
            if pc == X: MET['pushes'] += 1
            if pc == TAKE: MET['takes'] += 1
    orig_pre(s, n, k)
L.pre_check = pre_check

if TSO:
    orig_step = L.Mach.step
    def step(self, k, v, given=None):
        c = self.cpu[k]; pc = c['pc']
        if self.prog is P:
            if pc == RLINK:
                key = ('reap_next', lv(c, 'rz'))
                MET['links'] += 1
                for j in range(self.n):
                    if j != k and any(e[0] == 'st' and e[1] == key for e in self.buf[j]):
                        raise Bad(f'link_drained: cpu {k} loads the link of {key[1]}, its store pending in cpu {j}')
            if pc in (X, TAKE):
                for j in range(self.n):
                    if j != k and any(e[0] == 'st' and e[1][0] == 'reap_next' for e in self.buf[j]) \
                            and X + 1 < self.cpu[j]['pc']:
                        MET['pending'] += 1; break
        return orig_step(self, k, v, given)
    L.Mach.step = step

def main():
    bad = 0
    for seed in range(RUNS):
        n = 1 + seed % 4
        L.CAP[0] = L.run_cap(seed)
        try:
            (L.one_run_tso if TSO else L.one_run)(seed, n, L.STEPS)
        except Bad as e:
            bad += 1
            print('FAIL', e)
            if bad >= 3: break
    what = (' of mutation ' + MUT if MUT else '') + (' on the wrong machine ' + MACH if MACH else '')
    print(f'exchange push, {"tso, " if TSO else ""}{RUNS} runs{what}: {bad} failed; counts {L.COUNT}')
    if MUT or MACH: sys.exit(0 if bad else 1)
    if TSO:
        print(f'  a zombie\'s link loaded {MET["links"]} times; an exchange or a take made with a link\'s store '
              f'pending in another CPU\'s buffer past its window: {MET["pending"]}')
        print(f'  unstable, by pc: {dict(sorted(L.UNSTABLE.items()))}; of the comparison program: '
              f'{dict(sorted(L.UNSTABLE2.items()))}')
        if not (set(L.UNSTABLE) <= {34} and not L.UNSTABLE2): print('FAIL the stable set'); bad += 1
        if RUNS >= 100 and min(MET['links'], MET['pending']) == 0:
            print('FAIL: an event the checks are about never happened'); bad += 1
    else:
        print(f'  with a link still pending: {MET["pushes"]} other pushes, {MET["takes"]} takes by the reaper')
        if RUNS >= 100 and min(MET['pushes'], MET['takes']) == 0:
            print('FAIL: an event the checks are about never happened'); bad += 1
    for key in ('made', 'exit', 'free', 'recycled'):
        if RUNS >= 20 and L.COUNT[key] == 0: print(f'FAIL no {key}'); bad += 1
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
