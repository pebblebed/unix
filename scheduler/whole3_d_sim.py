# Copyright 2026 Pebblebed Management Company, LLC.
# (The third family's twin of scheduler/whole2_d_sim.py, deleted
# in X12g: the loop with the wake list's drain in batches,
# scheduler/whole3.lean; PLAN.md,
# X12b. The pcs are that program's.)
# What the loop's program says of the run queue's new words, on
# executions (scheduler/whole3_d.lean's invariant `JD`, to be proved;
# HACKING.md, recipe 11: check on executions before proving). The
# program and its machine are scheduler/whole3_sim.py's, which checks
# these words only of queues no CPU is inside. Here they are checked
# after every step, of every list, up to the excuses the proof will
# pass to scheduler/dlist.lean's `DL`, each a CPU's pc and locals:
#   prev b   a pick popped the thread before b and has not yet
#            cleared b's qprev (pcs 150, 151, nx = b)
#   link t   an enqueue linked t and has not yet written its qof
#            (after the link store, to the store of qof: et = t)
#   unl t    a pick popped t and has not yet cleared its qof (pcs
#            150 to 153, next = t); or t is `link`
# and the clauses:
#   mirror   qprev[b] is the thread before b on its list, 0 at the
#            head, unless prev b
#   memOf    a thread on list q * NPRIO + p has qof = q + 1 and
#            qlv = p, unless link
#   ofMem    a thread whose qof is not 0 has qlv < NPRIO and is on
#            the list the two name, unless unl
#   pv       an enqueue about to link has written its thread's qprev:
#            0 before a head store, the tail it read before a link at
#            the tail
#   lv       an enqueue about to write qof has written qlv
#   nxh      a pick that popped holds in nx the new head of its list
# From the repository root:
#   python3 scheduler/whole3_d_sim.py [runs]
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import whole3_sim as W
from whole3_sim import Bad, L_, gget, chain

NPRIO, NQUEUES = W.NPRIO, W.NQUEUES
SITES = [a for a, _ in W.ENQ]                # the takes: 40, 89, 215
assert SITES == [40, 89, 215] and W.PICK[0] == (130, 158)
HEAD = [a + 11 for a in SITES]               # the store of qhead: 51, 100, 226
LINKT = [a + 15 for a in SITES]              # the store of qnext[el]: 55, 104, 230
LINKED = [a + d for a in SITES for d in (12, 16, 17, 18)]   # 52, 56, 57, 58, ...
SETOF = [a + 18 for a in SITES]              # the store of qof: 58, 107, 233

def check_d(s, n):
    g = s['g']; cpus = s['cpu']
    prevX = {L_(c, 'nx') for c in cpus if c['pc'] in (150, 151) and L_(c, 'nx') != 0}
    linkX = {L_(c, 'et') for c in cpus if c['pc'] in LINKED}
    unlX = {L_(c, 'next') for c in cpus if 150 <= c['pc'] <= 153 and L_(c, 'next') != 0} | linkX
    Q = {}; where = {}
    for i in range(NQUEUES * NPRIO):
        Q[i], _ = chain(g, 'qnext', gget(g, ('qhead', i)))
        prev = 0
        for t in Q[i]:
            if t in where:
                raise Bad(f'thread {t} on lists {where[t]} and {i}')
            where[t] = i
            if t not in prevX and gget(g, ('qprev', t)) != prev:
                raise Bad(f'mirror: list {i}: qprev[{t}] = {gget(g, ("qprev", t))}, not {prev}')
            if t not in linkX and (gget(g, ('qof', t)), gget(g, ('qlv', t))) != (i // NPRIO + 1, i % NPRIO):
                raise Bad(f'memOf: list {i}: thread {t} says queue {gget(g, ("qof", t))} '
                          f'level {gget(g, ("qlv", t))}')
            prev = t
    for t in range(1, W.NCPU + W.NWORK + 1):
        o = gget(g, ('qof', t))
        if o != 0 and t not in unlX:
            lv = gget(g, ('qlv', t))
            if lv >= NPRIO or where.get(t) != (o - 1) * NPRIO + lv:
                raise Bad(f'ofMem: thread {t} says queue {o - 1} level {lv} and is on list {where.get(t)}')
    for k, c in enumerate(cpus):
        pc = c['pc']; et = L_(c, 'et')
        if pc in HEAD and gget(g, ('qprev', et)) != 0:
            raise Bad(f'pv: cpu {k} at {pc}: qprev[{et}] = {gget(g, ("qprev", et))}, not 0')
        if pc in LINKT:
            el = L_(c, 'el'); L = Q[L_(c, 'ei')]
            if gget(g, ('qprev', et)) != el or not L or L[-1] != el:
                raise Bad(f'pv: cpu {k} at {pc}: qprev[{et}] = {gget(g, ("qprev", et))}, el {el}, list {L}')
        if pc in SETOF and gget(g, ('qlv', et)) != L_(c, 'ep'):
            raise Bad(f'lv: cpu {k} at {pc}: qlv[{et}] = {gget(g, ("qlv", et))}, ep {L_(c, "ep")}')
        if pc in (150, 151) and L_(c, 'nx') != 0:
            L = Q[L_(c, 'pi')]
            if not L or L[0] != L_(c, 'nx'):
                raise Bad(f'nxh: cpu {k} at {pc}: nx {L_(c, "nx")}, list {L}')

def one_run(seed, n, steps, seen):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {}}
    stall = [0] * n
    for step in range(steps):
        live = [k for k in range(n) if stall[k] == 0] or list(range(n))
        for k in range(n):
            if stall[k] > 0: stall[k] -= 1
        k = rnd.choice(live)
        pc = s['cpu'][k]['pc']
        if (W.inside(pc, W.ENQ) or W.inside(pc, W.PICK)) and rnd.random() < 0.05:
            stall[k] = rnd.randrange(5, 80)       # inside a lock section
        elif rnd.random() < 0.002:
            stall[k] = rnd.randrange(50, 400)
        if stall[k]:
            continue
        try:
            v = rnd.randrange(0, 1 << 20)
            ins = W.PROG[pc] if pc < W.N else None
            if ins is not None and ins[0] == '.choose':
                v = v % W.ev(s['cpu'][k], ins[2])
            W.exec1(s, k, v)
            check_d(s, n)
            seen.add(pc)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {step} cpu {k} pc {pc}: {e}')

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    seen = set()
    for r in range(runs):
        one_run(5000 + r, 1 + r % W.NCPU, 60000, seen)
    need = set(HEAD + LINKT + SETOF + [149, 151, 153])
    if runs >= 20 and not need <= seen:
        raise Bad(f'never stepped from pcs {sorted(need - seen)}')
    print(f'{runs} runs: mirror, memOf, ofMem, pv, lv and nxh held after every step')

if __name__ == '__main__':
    main()
