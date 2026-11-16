# Copyright 2026 Pebblebed Management Company, LLC.
# (The third family's twin of scheduler/whole2_rq_sim.py, deleted
# in X12g: the loop with the wake list's drain in batches,
# scheduler/whole3.lean; PLAN.md,
# X12b. The pcs are that program's, the pass's ranking
# whole3_sim.py's, a pass's entry the remainder's exchange at 70.)
# A requeue beside the loop, on executions (PLAN.md, "Lending", (d);
# HACKING.md, recipe 11: check on executions before proving). The
# loop's program and its machine are scheduler/whole3_sim.py's; beside
# its CPUs run agents, each forever calling sched_requeue(t, p) on some
# thread and some level: the body is scheduler/runqueue2.lean's, pcs 3
# to 62 of its listing, on the same store and the same queue locks. An
# agent stands for a thread in its own code calling the requeue (the
# lending walk will): no loop CPU is in schedule on its behalf, and it
# holds nothing of the loop's but the queue lock it takes.
# Checked after every step:
#   - the list facts of scheduler/whole3_d.lean's `JD` and of `JQ`'s
#     chains and tails, with the agents' excuses beside the loop's
#     (runqueue2_inv.lean's stale, prevStale, linking, unlinked at the
#     requeue's pcs);
#   - at most one CPU or agent inside a queue's lock section;
#   - a requeue about to return 1 (at its serve) has its thread
#     RUNNABLE on the list asked, qof and qlv saying so;
#   - a requeue that returned 0 wrote no list word (the store's list
#     words are compared across its own steps);
#   - the source read off the agents against the locks
#     (scheduler/whole3_jf.lean's `FLock`) and against the queues
#     (whole3_rf.lean's `MV`: a thread in mid-move is on no FIFO,
#     popped by no CPU, on no wake list);
#   - what an agent knows at each pc of the requeue, its ticket
#     against the lock's words, and two facts of the loop's CPUs the
#     requeue rests on (whole3_qa.lean's `QI`: runqueue2_inv.lean's
#     `CpuOK` at an agent's pc, `AgLock`, `JP`);
#   - whole3_rf.lean's `RelF`, at every instant: whole3_sim.py's
#     simulation relation to loop.lean's program with a thread in
#     mid-move counted in the membership clause, an agent's steps being
#     no step of that program;
# and, whenever no agent is inside a lock section, everything
# whole3_sim.py checks of the loop alone: its structure, its owners,
# and its simulation relation to loop.lean's program, an agent's steps
# being no step of that program.
# The bounds (row B1b, G7; scheduler/whole3_ql.lean and the modules
# over it). The runs are paced: scheduler/loop_irq3_sim.py's tick, a
# clock per CPU in the steps of whoever that CPU waits on, the choice
# of `more` forced to 0 once it has reached TS, an online count of at
# least 1. Whoever a CPU waits on is a CPU or an agent: while it spins
# behind a requeue's ticket it waits on that agent, whose tenure is in
# the ranking (a spin's exit and a section of at most 41 steps, within
# the 53 a CPU's tenure costs: so the loop's constants stand with
# n + m for n). Checked after every step, of every CPU:
#   - it waits on exactly one CPU or agent;
#   - the loop's rankings with the agents' tenures in the lock waits
#     (whole3_live's `mu`, loop_irq3's of "at the drain's exchange",
#     root_live3's of the claim): no step of a CPU or an agent raises
#     one, a step of whoever is waited on lowers it, and each is within
#     its bound at n + m;
#   - the root guarantee and starvation freedom among peers, as
#     loop_irq3_sim.py counts them, a requeue's steps among the awaited:
#     a thread with p threads ahead on its FIFO, nothing outranking its
#     level, is there for at most (p + 2) * (LIVE_MAX + 1) awaited
#     steps, counted from when it was last put there, by an enqueue or
#     by a requeue; and the ranking of that bound (root_fair3's `FMeas`)
#     falls likewise, a requeue of a thread ahead lowering the position
#     and a requeue into the level landing behind.
# With --lax (no tick) or --cpus (a CPU waits on CPUs only, as
# root_fair3's `Aw` has it: behind a requeue's ticket it waits on
# nobody) the same checks, which must fail.
# From the repository root:
#   python3 scheduler/whole3_rq_sim.py [runs] [agents] [--lax] [--cpus]
import os, random, re, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import whole3_sim as W
import loop_irq3_sim as I
from whole3_sim import Bad, L_, gget, chain, CORE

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

# the loop's roles (whole3_dw.lean, whole3_j.lean)
SITES = [a for a, _ in W.ENQ]
assert SITES == [40, 89, 215] and W.PICK[0] == (130, 158)
LINKED = [a + d for a in SITES for d in (12, 16, 17, 18)]
STALE = [a + d for a in SITES for d in (12, 16)]

def a_in_section(c):
    "from the spin's exit to a serve: the serves are at 21, 28 and 59"
    return 19 <= c['pc'] <= 21 or 26 <= c['pc'] <= 28 or 33 <= c['pc'] <= 59

def exec_rq(sa, j, v):
    "one instruction of the requeue: whole3_sim's generic step, and the lock's fetch-and-add"
    c = sa['cpu'][j]; ins = RQ[c['pc']]
    if ins[0] == '.fetchAdd':
        r = W.ref(c, ins[2]); old = gget(sa['g'], r)
        sa['g'][r] = old + W.ev(c, ins[3]); c['l'][ins[1]] = old; c['pc'] += 1
    else:
        W.exec_generic(RQ, sa, j, v)

def check_all(s, n):
    g = s['g']; cpus = s['cpu']; ags = s['ag']
    prevX = {L_(c, 'nx') for c in cpus if c['pc'] in (150, 151) and L_(c, 'nx') != 0}
    prevX |= {L_(c, 'nx') for c in ags if c['pc'] in (39, 41, 44)}
    linkX = {L_(c, 'et') for c in cpus if c['pc'] in LINKED}
    linkX |= {L_(c, 't') for c in ags if c['pc'] in (52, 56, 57, 58)}
    unlX = {L_(c, 'next') for c in cpus if 150 <= c['pc'] <= 153 and L_(c, 'next') != 0} | linkX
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
    return where, Q

def a_moving(c):
    "runqueue2_inv.lean's `moving`: the thread is off its level and not yet linked into the one asked"
    return c['pc'] == 39 or 41 <= c['pc'] <= 51 or 53 <= c['pc'] <= 55

def a_held(c):
    "runqueue2_inv.lean's `holding`: from the ticket's fetch-add to a serve"
    return 14 <= c['pc'] <= 21 or 26 <= c['pc'] <= 28 or 33 <= c['pc'] <= 59

def check_src(s, n, where):
    """whole3_jf.lean's `FLock` and whole3_rf.lean's `MV`, the source read off the agents:
    its tickets are no CPU's (nor another agent's) and have been issued, it has a tail behind
    only in a queue whose served ticket it holds, and a thread it has in mid-move is on no
    FIFO, popped by no CPU and on no wake list or chain."""
    g = s['g']; cpus = s['cpu']; ags = s['ag']
    held = {}
    for k, c in enumerate(cpus):
        for (lo, hi), q, tk in [(r, 'eq', 'ek') for r in W.ENQ] + [(W.PICK[0], 'q', 'pk')]:
            if lo + 1 <= c['pc'] <= hi:
                held[(L_(c, q), L_(c, tk))] = f'cpu {k}'
    for j, c in enumerate(ags):
        if a_held(c):
            key = (L_(c, 'q'), L_(c, 'tk'))
            if key in held: raise Bad(f'ticket {key}: {held[key]} and agent {j}')
            held[key] = f'agent {j}'
            if key[1] >= gget(g, ('lk_next', key[0])): raise Bad(f'agent {j}: ticket {key} not issued')
        i = L_(c, 'i')
        if c['pc'] in (52, 56, 42) or (c['pc'] in (39, 41) and L_(c, 'nx') == 0):
            q = i // NPRIO
            if not (a_held(c) and L_(c, 'q') == q and L_(c, 'tk') == gget(g, ('lk_owner', q))):
                raise Bad(f'agent {j} at {c["pc"]}: tail of list {i} behind, and not the one served')
    moving = {L_(c, 't') for c in ags if a_moving(c)}
    flight = set()
    for d in W.WHEADS:
        flight |= set(W.wchain(s, n, gget(g, ('whead', d))))
    for k in range(n):
        flight |= set(W.wchain(s, n, W.droot(cpus[k])))
    for t in moving:
        if t in where: raise Bad(f'moving {t} is on list {where[t]}')
        if any(W.popped(c, t) for c in cpus): raise Bad(f'moving {t} is popped')
        if t in flight: raise Bad(f'moving {t} is on a wake list or chain')
    return moving

def gap(Lst, pv, nx):
    "runqueue2_inv.lean's `Gap`: the list is l1 ++ l2 with pv the last of l1 and nx the first of l2"
    return any((Lst[k - 1] if k > 0 else 0) == pv and (Lst[k] if k < len(Lst) else 0) == nx
               for k in range(len(Lst) + 1))

def check_ag(s, n, Q):
    """What an agent knows at each pc of the requeue (runqueue2_inv.lean's `CpuOK`, the clauses at
    pcs 3 to 62, and its `LockCpu`), against the joined store and the FIFOs; and the two facts of
    the loop's CPUs the requeue's second read of `qof` rests on: a popped thread's `qof` names
    the pick's queue until the pick clears it, and a linked thread's is 0 until its enqueue
    writes it. scheduler/whole3_qa.lean's `QI`: its `ag`, `alk` and `jp`."""
    g = s['g']
    G = lambda w, i: gget(g, (w, i))
    for j, c in enumerate(s['ag']):
        pc = c['pc']; l = lambda x: L_(c, x)
        t, q, p, i = l('t'), l('q'), l('p'), l('i')
        def need(cond, what):
            if not cond: raise Bad(f'agent {j} at {pc}: {what}')
        need(3 <= pc <= 62 and pc not in (10, 25, 32), 'pc out of the requeue')
        if 5 <= pc <= 61: need(t >= 1, 't')
        if 6 <= pc <= 61: need(p < NPRIO, 'p')
        if pc == 20 and l('on') == q + 1: need(G('qof', t) == q + 1, 'on20')
        if 26 <= pc <= 28 or 33 <= pc <= 45: need(G('qof', t) == q + 1, 'ofRq')
        if pc in (27, 34): need(l('lv') == G('qlv', t), 'lv27')
        if pc == 28: need(G('qlv', t) == p, 'same')
        if 35 <= pc <= 45: need(i == q * NPRIO + l('lv') and l('lv') < NPRIO, 'iRm')
        if 35 <= pc <= 38 or pc == 40: need(t in Q[i], 'inRm')
        if 36 <= pc <= 38 or pc == 40: need(l('pv') == G('qprev', t), 'pvRm')
        if pc in (37, 38, 40): need(l('nx') == G('qnext', t), 'nxRm')
        if pc == 38: need(l('pv') == 0, 'pv38')
        if pc == 40: need(l('pv') != 0, 'pv40')
        if pc in (39, 41, 42, 44): need(gap(Q[i], l('pv'), l('nx')), 'gap')
        if pc == 42: need(l('nx') == 0, 'nx42')
        if pc == 44: need(l('nx') != 0, 'nx44')
        if 46 <= pc <= 58: need(G('qof', t) == 0, 'of0')
        if 47 <= pc <= 59: need(i == q * NPRIO + p, 'iIns')
        if 48 <= pc <= 58: need(G('qnext', t) == 0, 'next0')
        if pc == 49: need(l('hh') == G('qhead', i), 'hh')
        if pc in (50, 51): need(G('qhead', i) == 0, 'head0')
        if pc == 51: need(G('qprev', t) == 0, 'prev0')
        if 53 <= pc <= 55: need(G('qhead', i) != 0, 'headNe')
        if pc in (54, 55): need(l('tl') == G('qtail', i), 'tl')
        if pc == 55: need(G('qprev', t) == l('tl'), 'prevTl')
        if pc == 52 or 56 <= pc <= 59: need(Q[i] and Q[i][-1] == t, 'last')
        if pc == 58: need(G('qlv', t) == p, 'lvIns')
        own, nxt = G('lk_owner', q), G('lk_next', q)
        if a_held(c): need(own <= l('tk') < nxt, 'ticket out of range')
        if pc in (15, 18): need(l('sv') <= own, 'sv')
        if a_in_section(c): need(l('tk') == own, 'inside and not served')
    mv = [L_(c, 't') for c in s['ag'] if a_moving(c)]
    if len(mv) != len(set(mv)): raise Bad(f'two agents moving one thread: {mv}')
    for k, c in enumerate(s['cpu']):
        nx = L_(c, 'next')
        if 150 <= c['pc'] <= 153 and nx != 0 and G('qof', nx) != L_(c, 'q') + 1:
            raise Bad(f'cpu {k} at {c["pc"]}: popped {nx}, qof {G("qof", nx)}, queue {L_(c, "q")}')
        if c['pc'] in LINKED and G('qof', L_(c, 'et')) != 0:
            raise Bad(f'cpu {k} at {c["pc"]}: linked {L_(c, "et")}, qof {G("qof", L_(c, "et"))}')

def check_relF(s, a, n, moving):
    """whole3_rf.lean's `RelF`: whole3_sim.py's relation with a thread in mid-move standing
    with the popped ones in the membership clause (it is on no FIFO and its abstract
    membership word is set). check_rel reads `popped` from its module at the call."""
    real = W.popped; first = s['cpu'][0]
    W.popped = lambda c, t: real(c, t) or (c is first and t in moving)
    try:
        W.check_rel(s, a, n)
    finally:
        W.popped = real

# ---------------------------------------------------------------------
# The bounds, the agents' tenures counted (row B1b, G7).
TS = I.TS

def a_notice(c):
    "steps for a spinning agent whose ticket is being served to leave the spin (pcs 14 to 18)"
    ok = L_(c, 'sv') == L_(c, 'tk')
    return {14: 2, 15: 1 if ok else 5, 16: 4, 17: 3, 18: 2 if ok else 6}[c['pc']]

def a_rk(c):
    "an agent's tenure once its ticket is served: the section goes forward only"
    return 60 - c['pc'] if a_in_section(c) else a_notice(c) + 41

def jwait(s, n, q, tk):
    "the tenures ahead of ticket tk at lock q: the CPUs' and the agents'"
    o = gget(s['g'], ('lk_owner', q)); w = 0
    for cj in s['cpu']:
        if W.site_of(cj['pc']) is not None:
            qj, tj, _ = W.lk(cj)
            if qj == q and tj < tk: w += W.rk_owner(cj) if tj == o else CORE
    for cj in s['ag']:
        if a_held(cj) and L_(cj, 'q') == q and L_(cj, 'tk') < tk:
            w += a_rk(cj) if L_(cj, 'tk') == o else CORE
    return w

def jmu(s, n, N, d):
    "whole3_sim.py's `mu`, the constants at N = n + m and the agents in the wait"
    g = s['g']; c = s['cpu'][d]; pc = c['pc']
    LK = W.LOCKB(N); nC = N * CORE
    sp = W.spinning(c); tn = sp and W.turn(s, c)
    nt = (W.notice(c) if tn else 6) if sp else 0
    wait = 0
    if sp and not tn:
        q, tk, _ = W.lk(c); wait = jwait(s, n, q, tk)
    F = 56 + LK; b168 = 25 + F; RB = 64 + nC; b118 = b168 + 5 * RB + 10; TB = 41 + nC; T0 = 4 + b118
    if 193 <= pc <= 248:
        if pc <= 215: base = 249 - pc + LK
        elif pc <= 220: base = 28 + nt
        else: base = 249 - pc
    elif 168 <= pc <= 192:
        base = 193 - pc + F
    elif 127 <= pc <= 167:
        lim = L_(c, 'lim'); rnd = L_(c, 'rnd')
        if pc == 127: base = b168 + max(0, lim - rnd) * RB + 1
        elif pc >= 162:
            base = b168 + max(0, lim - rnd) * RB + {162: 5, 163: 4, 164: 3, 165: 4, 166: 3, 167: 2}[pc]
        else:
            if pc <= 130: r = 192 + nC - pc
            elif pc <= 135: r = 55 + nt
            elif pc <= 158: r = 8 + W.rk_sec(c)
            else: r = 167 - pc
            base = b168 + max(0, lim - rnd - 1) * RB + r
    elif 118 <= pc <= 126:
        base = b168 + 5 * RB + 1 + 127 - pc
    elif W.LOOP <= pc <= W.LOOP + 37:
        K = max(0, W.BATCH - L_(c, 'wi'))
        if pc in (76, 113): base = K * TB + (1 if pc == 76 else 2) + T0
        else:
            if pc <= 80:
                if gget(g, ('wnext', L_(c, 'wc'))) == W.PENDING: r = 6
                elif pc == 77: r = 2
                elif pc == 79: r = 3
                elif pc == 78: r = 4 if L_(c, 'wn') == W.PENDING else 1
                else: r = 5 if L_(c, 'wn') == W.PENDING else 2
                r += 34 + nC
            elif pc <= 89: r = 26 + nC + 89 - pc
            elif pc <= 94: r = 19 + nt
            else: r = 114 - pc
            base = max(0, K - 1) * TB + r + 1 + T0
    elif 114 <= pc <= 117:
        base = 118 - pc + b118
    else:
        assert 70 <= pc <= 75
        base = W.DRAIN_BATCH * TB + 77 - pc + T0
    return base + wait

def jlock_part(s, n, c):
    if W.site_of(c['pc']) is None: return 0
    if W.turn(s, c): return W.rk_owner(c)
    q, tk, _ = W.lk(c)
    return (47 if 129 <= c['pc'] <= 160 else 15) + 6 + jwait(s, n, q, tk)

def jwrk(s, n, N, c):
    "loop_irq3_sim.py's `wrk` at N"
    pc = c['pc']; nC = N * CORE
    again = 45 + nC if L_(c, 'more') == 1 else 0
    if pc <= 21: return 23 - pc
    if pc == 22: return 1 + again
    if pc <= 40: return 68 - pc + nC
    if pc <= 60: return 6 + jlock_part(s, n, c)
    if pc == 69: return 2 + again
    return {61: 6, 62: 5, 63: 8, 64: 7, 65: 6, 66: 5, 67: 4, 68: 3}[pc]

def jrank(s, n, N, d, age):
    "at the drain's exchange"
    c = s['cpu'][d]; pc = c['pc']
    if 71 <= pc <= 248: return jmu(s, n, N, d) + TS + I.WORK(N) + 1
    if age[d] < TS: return TS - age[d] + I.WORK(N) + 1
    return jwrk(s, n, N, c)

def jrank2(s, n, N, d, q, age):
    "the claim: root_live3's `LMeas`"
    c = s['cpu'][d]; pc = c['pc']
    if I.will_claim(c, q): return jmu(s, n, N, d)
    if 70 <= pc <= 248: return jmu(s, n, N, d) + TS + I.WORK(N) + 1 + W.SCHED_MAX(N)
    return (TS - age[d] + I.WORK(N) + 1 if age[d] < TS else jwrk(s, n, N, c)) + W.SCHED_MAX(N)

def jawaited(s, n, d, cpus_only):
    "whom CPU d waits on: actors 0 to n - 1 are the CPUs, n and up the agents"
    c = s['cpu'][d]; pc = c['pc']
    if W.spinning(c) and not W.turn(s, c):
        q, tk, _ = W.lk(c); o = gget(s['g'], ('lk_owner', q))
        out = [j for j in range(n) if W.site_of(s['cpu'][j]['pc']) is not None and
               W.lk(s['cpu'][j])[0] == q and W.lk(s['cpu'][j])[1] == o]
        if not cpus_only:
            out += [n + j for j, a in enumerate(s['ag'])
                    if a_held(a) and L_(a, 'q') == q and L_(a, 'tk') == o]
        return out
    if 77 <= pc <= 80 and gget(s['g'], ('wnext', L_(c, 'wc'))) == W.PENDING:
        return [j for j in range(n) if W.linking(s['cpu'][j], L_(c, 'wc'))]
    return [d]

def pop_flag(c, q):
    "root_fair3's `popFlag`: popped in the queue's round, the claim to come"
    return 1 if 150 <= c['pc'] <= 156 and L_(c, 'next') != 0 and I.will_claim(c, q) else 0

class Bounds:
    "the clock, and what is pending, across the steps of one run"
    def __init__(self, n, m, cpus_only, stats):
        self.n, self.N, self.cpus_only, self.stats = n, n + m, cpus_only, stats
        self.age = [0] * n; self.starve = {}; self.queued = {}

    def before(self, s, k):
        "k is the actor about to step"
        n, N, age = self.n, self.N, self.age
        self.aw = {d: jawaited(s, n, d, self.cpus_only) for d in range(n)}
        for d in range(n):
            if len(self.aw[d]) != 1:
                raise Bad(f'cpu {d} pc {s["cpu"][d]["pc"]} awaits {self.aw[d]}')
            if self.aw[d][0] >= n: self.stats['behind'] += 1
        self.enter = {d: (jrank(s, n, N, d, age), s['cpu'][d]['pc']) for d in range(n)
                      if s['cpu'][d]['pc'] != 70}
        self.mus = {d: (jmu(s, n, N, d), s['cpu'][d]['pc']) for d in range(n)
                    if W.in_sched(s['cpu'][d])}
        self.claim = False
        if k < n:
            c = s['cpu'][k]
            self.claim = c['pc'] == I.CLAIMPC and gget(s['g'], ('state', L_(c, 'next'))) == W.RUNNABLE
        self.kpc = s['cpu'][k]['pc'] if k < n else None
        self.fm = {key: (p + pop_flag(s['cpu'][key[0]], key[1])) * (I.LIVE_MAX(N) + 1)
                        + jrank2(s, n, N, key[0], key[1], age)
                   for key, p in I.peers(s, n).items()}

    def after(self, s, k):
        n, N, age, aw, stats = self.n, self.N, self.age, self.aw, self.stats
        for d in range(n):
            if k == aw[d][0]: age[d] += 1
        if self.kpc in I.RESET: age[k] = 0
        for d, (mu0, p) in self.mus.items():
            c = s['cpu'][d]
            if not W.in_sched(c): continue
            mu1 = jmu(s, n, N, d)
            if p == 70 and mu0 > W.SCHED_MAX(N): raise Bad(f'pass: cpu {d} enters with {mu0}')
            if mu1 > mu0 or (k == aw[d][0] and mu1 >= mu0):
                raise Bad(f'pass: cpu {d} at {p} awaiting {aw[d][0]}: step of {k} took {mu0} to '
                          f'{mu1} (pc {c["pc"]})')
        for d, (r0, p) in self.enter.items():
            if s['cpu'][d]['pc'] == 70:
                stats['entries'] += 1
                continue
            r1 = jrank(s, n, N, d, age)
            if r0 > I.ENTER_MAX(N): raise Bad(f'enter: cpu {d} at {p}: {r0} > {I.ENTER_MAX(N)}')
            if r1 > r0 or (k == aw[d][0] and r1 >= r0):
                raise Bad(f'enter: cpu {d} at {p} awaiting {aw[d][0]}: step of {k} took {r0} to '
                          f'{r1} (pc {s["cpu"][d]["pc"]}, age {age[d]})')
        # the root guarantee
        claim = self.claim
        if claim: stats['claims'] += 1
        now = I.nonempty(s, n)
        for key in list(self.starve):
            d, q = key
            cnt, r0, p = self.starve[key]
            if key not in now or (claim and k == d):
                del self.starve[key]
                continue
            r1 = jrank2(s, n, N, d, q, age)
            if r1 > r0 or (k == aw[d][0] and r1 >= r0):
                raise Bad(f'live: cpu {d} queue {q} at {p} awaiting {aw[d][0]}: step of {k} took '
                          f'{r0} to {r1} (pc {s["cpu"][d]["pc"]}, age {age[d]})')
            if k == aw[d][0]: cnt += 1
            stats['worst'] = max(stats['worst'], cnt)
            if cnt > I.LIVE_MAX(N):
                raise Bad(f'live: queue {q} of cpu {d} non-empty for {cnt} > {I.LIVE_MAX(N)} '
                          f'awaited steps, cpu at {s["cpu"][d]["pc"]}')
            self.starve[key] = (cnt, r1, s['cpu'][d]['pc'])
        for key in now:
            if key not in self.starve and not (claim and k == key[0]):
                r0 = jrank2(s, n, N, key[0], key[1], age)
                if r0 > I.LIVE_MAX(N): raise Bad(f'live: ranking {r0} > {I.LIVE_MAX(N)}')
                self.starve[key] = (0, r0, s['cpu'][key[0]]['pc']); stats['waits'] += 1
        # starvation freedom among peers, a requeue's steps among those counted
        nowp = I.peers(s, n)
        for key in list(self.queued):
            if key not in nowp:
                del self.queued[key]
                continue
            cnt, bound = self.queued[key]
            if k == aw[key[0]][0]: cnt += 1
            if cnt > bound:
                raise Bad(f'peers: thread {key[3]} on FIFO ({key[1]}, {key[2]}) of cpu {key[0]} '
                          f'for {cnt} > {bound} awaited steps')
            stats['peer_worst'] = max(stats['peer_worst'], cnt)
            self.queued[key] = (cnt, bound)
        for key, p in nowp.items():
            if key not in self.queued:
                self.queued[key] = (0, (p + 2) * (I.LIVE_MAX(N) + 1)); stats['peers'] += 1
            if key in self.fm:
                d, q = key[0], key[1]
                f0 = self.fm[key]
                f1 = (p + pop_flag(s['cpu'][d], q)) * (I.LIVE_MAX(N) + 1) + jrank2(s, n, N, d, q, age)
                if f1 > f0 or (k == aw[d][0] and f1 >= f0):
                    raise Bad(f'peers: thread {key[3]} on FIFO ({q}, {key[2]}) of cpu {d} awaiting '
                              f'{aw[d][0]}: step of {k} took the ranking {f0} to {f1} '
                              f'(position {p}, pc {s["cpu"][d]["pc"]})')

def one_run(seed, n, m, steps, stats, lax=False, cpus_only=False):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {},
         'ag': [{'pc': A_FIRST, 'id': n + j, 'l': {}} for j in range(m)]}
    a = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {}}
    sa = {'g': s['g'], 'cpu': s['ag'], 'ctx': {}}
    stall = [0] * (n + m)
    wrote = [False] * m
    B = Bounds(n, m, cpus_only, stats)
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
                    if pc in I.MORE:
                        if rnd.random() < 0.9: v = 1      # a thread that would run for ever
                        if B.age[k] >= TS and not lax:    # the tick
                            if v == 1: stats['forced'] += 1
                            v = 0
                    if pc == I.NC and v == 0: v = 1       # smp_online() is at least 1
                W.v_last[0] = v
                B.before(s, k)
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
                B.before(s, k)
                exec_rq(sa, j, v)
                after = {key: val for key, val in s['g'].items() if key[0] in LISTW}
                if before != after: wrote[j] = True
                if c['pc'] == A_RET:
                    r = L_(c, 'rq'); stats[r] += 1
                    if r == 0 and wrote[j]:
                        raise Bad(f'agent {j} returned 0 and wrote a list word')
                    if r == 1 and wrote[j]: stats['moved'] += 1
                    c['pc'] = A_FIRST
            where, Q = check_all(s, n)
            check_ag(s, n, Q)
            moving = check_src(s, n, where)
            check_relF(s, a, n, moving)
            if moving: stats['mid'] += 1
            B.after(s, k)
            if not any(a_in_section(c) for c in s['ag']):
                W.check_links(s, n)
                W.check(s, n)
                W.check_owners(s, n)
                W.check_rel(s, a, n)
                stats['quiet'] += 1
        except Bad as e:
            raise Bad(f'seed {seed} n {n} m {m} step {step} actor {k}: {e}')

def main():
    args = [x for x in sys.argv[1:] if not x.startswith('--')]
    lax = '--lax' in sys.argv; cpus_only = '--cpus' in sys.argv
    runs = int(args[0]) if len(args) > 0 else 24
    m = int(args[1]) if len(args) > 1 else 2
    stats = {0: 0, 1: 0, 'moved': 0, 'quiet': 0, 'mid': 0, 'forced': 0, 'entries': 0, 'claims': 0,
             'waits': 0, 'worst': 0, 'peers': 0, 'peer_worst': 0, 'behind': 0}
    try:
        for r in range(runs):
            one_run(8000 + r, 1 + r % W.NCPU, m, 60000, stats, lax, cpus_only)
    except Bad as e:
        if lax or cpus_only:
            print(f'as it must, without the discipline: {e}')
            return
        raise
    if lax or cpus_only:
        raise SystemExit('the checks held without the discipline: it is not what they rest on')
    if runs >= 8 and stats['moved'] == 0:
        raise Bad('no requeue ever moved a thread')
    if runs >= 8 and stats['mid'] == 0:
        raise Bad('no instant had a thread in mid-move')
    for key in ('forced', 'entries', 'claims', 'waits', 'peers', 'behind'):
        if runs >= 8 and stats[key] == 0: raise Bad(f'no {key}: the bounds were checked of nothing')
    print(f'{runs} runs, {m} agents: {stats[1]} requeues returned 1 ({stats["moved"]} moved a thread), '
          f'{stats[0]} returned 0; every check held ({stats["quiet"]} instants with no agent in a section '
          f'had the loop\'s own checks; the relation with the source held at every instant, '
          f'{stats["mid"]} of them with a thread in mid-move); the bounds at n + m, TS = {TS}: '
          f'{stats["forced"]} choices forced, {stats["entries"]} drain entries, {stats["claims"]} '
          f'claims, {stats["waits"]} waits, the longest {stats["worst"]} of {I.LIVE_MAX(4 + m)} '
          f'awaited steps; {stats["peers"]} threads queued among peers, the longest '
          f'{stats["peer_worst"]}; {stats["behind"]} instants with a CPU waiting on a requeue')

if __name__ == '__main__':
    main()
