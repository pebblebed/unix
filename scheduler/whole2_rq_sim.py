# Copyright 2026 Pebblebed Management Company, LLC.
# A requeue beside the loop, on executions (PLAN.md, "Lending", (d);
# HACKING.md, recipe 11: check on executions before proving). The
# loop's program and its machine are scheduler/whole2_sim.py's; beside
# its CPUs run agents, each forever calling sched_requeue(t, p) on some
# thread and some level: the body is scheduler/runqueue2.lean's, pcs 3
# to 62 of its listing, on the same store and the same queue locks. An
# agent stands for a thread in its own code calling the requeue (the
# lending walk will): no loop CPU is in schedule on its behalf, and it
# holds nothing of the loop's but the queue lock it takes.
# Checked after every step:
#   - the list facts of scheduler/whole2_d.lean's `JD` and of `JQ`'s
#     chains and tails, with the agents' excuses beside the loop's
#     (runqueue2_inv.lean's stale, prevStale, linking, unlinked at the
#     requeue's pcs);
#   - at most one CPU or agent inside a queue's lock section;
#   - a requeue about to return 1 (at its serve) has its thread
#     RUNNABLE on the list asked, qof and qlv saying so;
#   - a requeue that returned 0 wrote no list word (the store's list
#     words are compared across its own steps);
# and, whenever no agent is inside a lock section, everything
# whole2_sim.py checks of the loop alone: its structure, its owners,
# and its simulation relation to loop.lean's program, an agent's steps
# being no step of that program. The loop's ranking (whole2_live) is
# not checked: an agent's tenure is a wait it does not count.
# From the repository root:
#   python3 scheduler/whole2_rq_sim.py [runs] [agents]
import os, random, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import whole2_sim as W
from whole2_sim import Bad, L_, gget, chain

NPRIO, NQUEUES = W.NPRIO, W.NQUEUES
NTHR = W.NCPU + W.NWORK
LISTW = ('qhead', 'qtail', 'qnext', 'qprev', 'qof', 'qlv', 'state')

def load_rq():
    text = open(os.path.join(os.path.dirname(W.SRC), 'runqueue2.lean')).read()
    a = text.index('theorem prog_eq : prog ='); b = text.index(':= by', a)
    prog = []
    for line in text[a:b].splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m: continue
        toks = W.tokenize(m.group(1)); i = 1; args = []
        while i < len(toks):
            x, i = W.parse_term(toks, i); args.append(x)
        prog.append((toks[0],) + tuple(args))
    assert len(prog) == 143 and prog[6][0] == '.load' and prog[59][0] == '.fetchAdd'
    return prog

RQ = load_rq()
A_FIRST, A_RET = 3, 62

# the loop's roles (whole2_dw.lean, whole2_j.lean)
SITES = [a for a, _ in W.ENQ]
assert SITES == [40, 84, 205] and W.PICK[0] == (120, 148)
LINKED = [a + d for a in SITES for d in (12, 16, 17, 18)]
STALE = [a + d for a in SITES for d in (12, 16)]

def a_in_section(c):
    "from the spin's exit to a serve: the serves are at 21, 28 and 59"
    return 19 <= c['pc'] <= 21 or 26 <= c['pc'] <= 28 or 33 <= c['pc'] <= 59

def exec_rq(sa, j, v):
    "one instruction of the requeue: whole2_sim's generic step, and the lock's fetch-and-add"
    c = sa['cpu'][j]; ins = RQ[c['pc']]
    if ins[0] == '.fetchAdd':
        r = W.ref(c, ins[2]); old = gget(sa['g'], r)
        sa['g'][r] = old + W.ev(c, ins[3]); c['l'][ins[1]] = old; c['pc'] += 1
    else:
        W.exec_generic(RQ, sa, j, v)

def check_all(s, n):
    g = s['g']; cpus = s['cpu']; ags = s['ag']
    prevX = {L_(c, 'nx') for c in cpus if c['pc'] in (140, 141) and L_(c, 'nx') != 0}
    prevX |= {L_(c, 'nx') for c in ags if c['pc'] in (39, 41, 44)}
    linkX = {L_(c, 'et') for c in cpus if c['pc'] in LINKED}
    linkX |= {L_(c, 't') for c in ags if c['pc'] in (52, 56, 57, 58)}
    unlX = {L_(c, 'next') for c in cpus if 140 <= c['pc'] <= 143 and L_(c, 'next') != 0} | linkX
    unlX |= {L_(c, 't') for c in ags if c['pc'] in (39, 41, 42, 43, 44, 45)}
    staleX = {L_(c, 'ei') for c in cpus if c['pc'] in STALE}
    staleX |= {L_(c, 'i') for c in ags if c['pc'] in (52, 56, 42)
               or (c['pc'] in (39, 41) and L_(c, 'nx') == 0)}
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
        if Q[i] and i not in staleX and gget(g, ('qtail', i)) != Q[i][-1]:
            raise Bad(f'tail: list {i}: {gget(g, ("qtail", i))}, last {Q[i][-1]}')
    for t in range(1, NTHR + 1):
        o = gget(g, ('qof', t))
        if o != 0 and t not in unlX:
            lv = gget(g, ('qlv', t))
            if lv >= NPRIO or where.get(t) != (o - 1) * NPRIO + lv:
                raise Bad(f'ofMem: thread {t} says queue {o - 1} level {lv} and is on list {where.get(t)}')
    inside = {}
    for k, c in enumerate(cpus):
        q = W.section_q(c)
        if q is not None:
            if q in inside: raise Bad(f'queue {q}: {inside[q]} and cpu {k} both inside')
            inside[q] = f'cpu {k}'
    for j, c in enumerate(ags):
        if a_in_section(c):
            q = L_(c, 'q')
            if q in inside: raise Bad(f'queue {q}: {inside[q]} and agent {j} both inside')
            inside[q] = f'agent {j}'
        if c['pc'] in (28, 59):
            t, q, p = L_(c, 't'), L_(c, 'q'), L_(c, 'p')
            if where.get(t) != q * NPRIO + p or gget(g, ('state', t)) != 2 \
                    or (gget(g, ('qof', t)), gget(g, ('qlv', t))) != (q + 1, p):
                raise Bad(f'agent {j} at {c["pc"]}: thread {t} not RUNNABLE on list {q * NPRIO + p}: '
                          f'list {where.get(t)}, state {gget(g, ("state", t))}')
    return where

def one_run(seed, n, m, steps, stats):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {},
         'ag': [{'pc': A_FIRST, 'id': n + j, 'l': {}} for j in range(m)]}
    a = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {}}
    sa = {'g': s['g'], 'cpu': s['ag'], 'ctx': {}}
    stall = [0] * (n + m)
    wrote = [False] * m
    for step in range(steps):
        live = [k for k in range(n + m) if stall[k] == 0] or list(range(n + m))
        for k in range(n + m):
            if stall[k] > 0: stall[k] -= 1
        k = rnd.choice(live)
        try:
            v = rnd.randrange(0, 1 << 20)
            if k < n:
                pc = s['cpu'][k]['pc']
                if (W.inside(pc, W.ENQ) or W.inside(pc, W.PICK)) and rnd.random() < 0.04:
                    stall[k] = rnd.randrange(5, 60); continue
                if rnd.random() < 0.002:
                    stall[k] = rnd.randrange(50, 400); continue
                ins = W.PROG[pc] if pc < W.N else None
                if ins is not None and ins[0] == '.choose':
                    v = v % W.ev(s['cpu'][k], ins[2])
                W.v_last[0] = v
                W.exec1(s, k, v)
                for av in W.answer(s, a, k, pc, v):
                    W.exec_generic(W.APROG, a, k, av)
            else:
                j = k - n; c = s['ag'][j]; pc = c['pc']
                if rnd.random() < (0.05 if a_in_section(c) or pc in (7, 11, 12) else 0.01):
                    stall[k] = rnd.randrange(5, 80); continue
                if pc == A_FIRST:
                    v = v % NTHR; wrote[j] = False
                    queued = [t for t in range(1, NTHR + 1) if gget(s['g'], ('qof', t)) != 0]
                    if queued and rnd.random() < 0.7:
                        v = rnd.choice(queued) - 1    # more often a thread that is on a list
                elif RQ[pc][0] == '.choose':
                    v = v % W.ev(c, RQ[pc][2])
                before = {key: val for key, val in s['g'].items() if key[0] in LISTW}
                exec_rq(sa, j, v)
                after = {key: val for key, val in s['g'].items() if key[0] in LISTW}
                if before != after: wrote[j] = True
                if c['pc'] == A_RET:
                    r = L_(c, 'rq'); stats[r] += 1
                    if r == 0 and wrote[j]:
                        raise Bad(f'agent {j} returned 0 and wrote a list word')
                    if r == 1 and wrote[j]: stats['moved'] += 1
                    c['pc'] = A_FIRST
            check_all(s, n)
            if not any(a_in_section(c) for c in s['ag']):
                W.check_links(s, n)
                W.check(s, n)
                W.check_owners(s, n)
                W.check_rel(s, a, n)
                stats['quiet'] += 1
        except Bad as e:
            raise Bad(f'seed {seed} n {n} m {m} step {step} actor {k}: {e}')

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    m = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    stats = {0: 0, 1: 0, 'moved': 0, 'quiet': 0}
    for r in range(runs):
        one_run(8000 + r, 1 + r % W.NCPU, m, 60000, stats)
    if runs >= 8 and stats['moved'] == 0:
        raise Bad('no requeue ever moved a thread')
    print(f'{runs} runs, {m} agents: {stats[1]} requeues returned 1 ({stats["moved"]} moved a thread), '
          f'{stats[0]} returned 0; every check held ({stats["quiet"]} instants with no agent in a section '
          f'had the loop\'s own checks and its simulation relation)')

if __name__ == '__main__':
    main()
