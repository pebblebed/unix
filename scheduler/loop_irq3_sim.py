# Copyright 2026 Pebblebed Management Company, LLC.
# (The third family's twin of scheduler/loop_irq2_sim.py, deleted
# in X12g: the loop with the wake list's drain in batches,
# scheduler/whole3.lean; PLAN.md,
# X12b. A pass's entry is the remainder's exchange at 70. The
# reschedule interrupt's clock is started by a push and by the drain's
# own call for another pass (`wakelist_rearm`, 116), and stopped by the
# next pass's entry: a CPU with a thread on its list or left over has
# a pass coming, or is inside its drain and about to ask for one.)
# What brings a CPU to schedule, on executions of the second family's
# program (scheduler/loop_irq3.lean, scheduler/root_live3.lean;
# HACKING.md, recipe 11: check a ranking on executions before proving
# it). The first family's loop_irq_sim.py at scheduler/whole3.lean's
# pcs, the program run by scheduler/whole3_sim.py; an arrival's enqueue is four
# steps longer, so WORK is 47 + n * CORE where it was 43 + n * CORE.
#
# The tick is a discipline on the schedules: each CPU has a clock, the
# steps of the CPU it waits on since its slice was last reset (the
# stores of SLICE_TICKS in schedule), and once the clock has reached TS
# the choice that keeps a CPU in its thread's own work (`more`, pcs 21
# and 68) must be 0. Checked after every step, for every CPU:
#   - the ranking `R` of "this CPU is at its drain's exchange": no step
#     raises it, a step of the CPU waited on lowers it, and it is at
#     most ENTER_MAX;
#   - the root guarantee: while one of a CPU's two run queues is not
#     empty and that CPU has claimed nothing, the ranking `rank2` falls
#     likewise, and the CPUs it waits on take at most LIVE_MAX steps;
#   - starvation freedom among peers (scheduler/root_fair3.lean): a
#     thread with p threads ahead on its FIFO, nothing outranking its
#     level on that CPU, is there for at most (p + 2) * (LIVE_MAX + 1)
#     awaited steps;
#   - the reschedule interrupt (scheduler/loop_ipi3.lean): a second
#     clock per CPU, started by a push onto its wake list and stopped
#     by its drain's exchange, forces the same choice at IPI; a CPU
#     with a thread on its list has its clock running and is at its
#     drain within SCHED_MAX + IPI + WORK + 1 awaited steps;
#   - with --lax (no discipline) the same checks, which must fail: the
#     discipline is what the bounds rest on; with --nc0 (an online
#     count of 0, every time) the root guarantee's, likewise.
# The events the theorems are about are counted and must not be zero:
# choices the discipline forced, claims, threads seen waiting.
# From the repository root:
#   python3 scheduler/loop_irq3_sim.py [runs] [--lax] [--nc0]
import os, random, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import whole3_sim as W
from whole3_sim import L_, gget, Bad, CORE, RUNNABLE

TS = 150                      # the timeslice, in steps of the CPU waited on
IPI = 40                      # the reschedule interrupt's delivery, likewise
PUSH, DRAIN = W.PUSH, W.TAKE_REST  # the push's exchange (65), a pass's first (70)
REARM = W.REARM                    # the drain's call for another pass (116)
MORE = (21, 68)              # the two choices of `more`
RESET = (178, 191)           # the stores of SLICE_TICKS
NC = 118                     # the choice of the online count
CLAIMPC = W.CLAIM[0]         # 156
assert all(W.PROG[p] == ('.choose', 'more', ('.lit', 2)) for p in MORE)
assert all(W.PROG[p][0] == '.store' and W.PROG[p][1][1] == 'slice' for p in RESET)
assert W.PROG[NC] == ('.choose', 'nc', ('.lit', 5))

def WORK(n): return 47 + n * CORE
def ENTER_MAX(n): return W.SCHED_MAX(n) + TS + WORK(n) + 1
def LIVE_MAX(n): return 2 * W.SCHED_MAX(n) + TS + WORK(n) + 1

def lock_part(s, n, c):
    "whole_live.lean's lockPart"
    if W.site_of(c['pc']) is None: return 0
    if W.turn(s, c): return W.rk_owner(c)
    q, tk, _ = W.lk(c); o = gget(s['g'], ('lk_owner', q)); wait = 0
    for j in range(n):
        cj = s['cpu'][j]
        if W.site_of(cj['pc']) is not None:
            qj, tj, _ = W.lk(cj)
            if qj == q and tj < tk:
                wait += W.rk_owner(cj) if tj == o else CORE
    return (47 if 129 <= c['pc'] <= 160 else 15) + 6 + wait

def wrk(s, n, c):
    "what is left to the drain once the clock has run out: no new arrival starts"
    pc = c['pc']; nC = n * CORE
    again = 45 + nC if L_(c, 'more') == 1 else 0
    if pc <= 21: return 23 - pc
    if pc == 22: return 1 + again
    if pc <= 31: return 68 - pc + nC
    if pc <= 40: return 68 - pc + nC
    if pc <= 60: return 6 + lock_part(s, n, c)
    if pc == 69: return 2 + again
    return {61: 6, 62: 5, 63: 8, 64: 7, 65: 6, 66: 5, 67: 4, 68: 3}[pc]

def rank(s, n, d, age):
    c = s['cpu'][d]; pc = c['pc']
    if 71 <= pc <= 248: return W.mu(s, n, d) + TS + WORK(n) + 1
    if age[d] < TS: return TS - age[d] + WORK(n) + 1
    return wrk(s, n, c)

def fifo_of(g, i):
    out, _ = W.chain(g, 'qnext', gget(g, ('qhead', i)))
    return out

def nonempty(s, n):
    "(c, q): q is one of c's two queues and has a thread on it"
    g = s['g']; out = set()
    for c in range(n):
        for q in (c, 8 + c):
            if any(gget(g, ('qhead', q * 4 + lv)) != 0 for lv in range(4)): out.add((c, q))
    return out

def peers(s, n):
    "(c, q, lv, t): t is on FIFO (q, lv) of CPU c and nothing outranks its level there"
    g = s['g']; out = {}
    for c in range(n):
        pinned_empty = all(gget(g, ('qhead', (8 + c) * 4 + j)) == 0 for j in range(4))
        for q in (c, 8 + c):
            if q == c and not pinned_empty: continue
            for lv in range(4):
                if any(gget(g, ('qhead', q * 4 + j)) != 0 for j in range(lv)): break
                f = fifo_of(g, q * 4 + lv)
                for p, t in enumerate(f): out[(c, q, lv, t)] = p
    return out

def will_claim(c, q):
    "in a pass, the scan of queue q still to come or under way: this pass claims"
    pc = c['pc']; rnd = L_(c, 'rnd'); nx = L_(c, 'next')
    if 70 <= pc <= 126: return True
    if not 127 <= pc <= 167: return False
    in_pick = 129 <= pc <= 156
    if q == c['id'] + 8:
        return rnd == 0 and pc <= 156 and (in_pick or nx == 0)
    if rnd == 0: return in_pick or nx == 0
    if rnd == 1: return (pc >= 162 or pc <= 128) and nx == 0 or in_pick
    return False

def rank2(s, n, d, q, age):
    "the root guarantee's ranking: CPU d claims, queue q being non-empty"
    c = s['cpu'][d]; pc = c['pc']
    if will_claim(c, q): return W.mu(s, n, d)
    if 70 <= pc <= 248: return W.mu(s, n, d) + TS + WORK(n) + 1 + W.SCHED_MAX(n)
    return (TS - age[d] + WORK(n) + 1 if age[d] < TS else wrk(s, n, c)) + W.SCHED_MAX(n)

def one_run(seed, n, steps, lax, nc0, stats):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)], 'ctx': {}}
    age = [0] * n
    stall = [0] * n
    starve = {}
    queued = {}
    sent = [None] * n          # the reschedule interrupt's clock, per CPU
    for step in range(steps):
        live = [k for k in range(n) if stall[k] == 0] or list(range(n))
        for k in range(n):
            if stall[k] > 0: stall[k] -= 1
        k = rnd.choice(live)
        c = s['cpu'][k]; pc = c['pc']
        if rnd.random() < 0.002: stall[k] = rnd.randrange(50, 600)
        elif (W.inside(pc, W.ENQ) or W.inside(pc, W.PICK)) and rnd.random() < 0.03:
            stall[k] = rnd.randrange(5, 60)
        elif pc == W.LINK and rnd.random() < 0.3: stall[k] = rnd.randrange(20, 300)
        if stall[k]: continue
        v = rnd.randrange(0, 1 << 20)
        ins = W.PROG[pc] if pc < W.N else None
        if ins is not None and ins[0] == '.choose':
            v = v % W.ev(c, ins[2])
            if pc in MORE:
                if rnd.random() < 0.9: v = 1          # a thread that would run for ever
                if (age[k] >= TS or (sent[k] is not None and sent[k] >= IPI)) and not lax:
                    if v == 1: stats['forced'] += 1
                    v = 0
            if pc == NC:
                if nc0: v = 0                          # an online count of 0, every time
                elif v == 0: v = 1                     # smp_online() is at least 1
        try:
            aw = {d: W.awaited(s, n, d) for d in range(n)}
            for d in range(n):
                if len(aw[d]) != 1: raise Bad(f'cpu {d} pc {s["cpu"][d]["pc"]} awaits {aw[d]}')
            before = {d: (rank(s, n, d, age), s['cpu'][d]['pc']) for d in range(n)
                      if s['cpu'][d]['pc'] != 70}
            claim = pc == CLAIMPC and gget(s['g'], ('state', L_(c, 'next'))) == RUNNABLE
            W.exec1(s, k, v)
            for d in range(n):
                if k == aw[d][0]: age[d] += 1
            if pc in RESET: age[k] = 0
            # the reschedule interrupt (scheduler/loop_ipi3.lean): a push starts the
            # target's clock, and so does the drain's own call when it leaves
            # threads listed (a remainder, or a list it did not look at); the
            # target's next pass stops it
            for d in range(n):
                if sent[d] is not None and k == aw[d][0]: sent[d] += 1
            if pc == DRAIN: sent[k] = None
            if pc == REARM and sent[k] is None:
                sent[k] = 0; stats['rearms'] += 1
            if pc == PUSH and L_(c, 'd') < n and sent[L_(c, 'd')] is None:
                sent[L_(c, 'd')] = 0; stats['pushes'] += 1
            for d in range(n):
                # a CPU inside its drain, up to the call, is about to say so itself
                listed = gget(s['g'], ('whead', d)) != 0 or gget(s['g'], ('whead', W.MAX_CPUS + d)) != 0
                if listed and sent[d] is None and not DRAIN < s['cpu'][d]['pc'] <= REARM:
                    raise Bad(f'ipi: cpu {d} has a thread on its wake list or left over and no clock')
                if sent[d] is not None:
                    stats['ipi_worst'] = max(stats['ipi_worst'], sent[d])
                    if sent[d] > W.SCHED_MAX(n) + IPI + WORK(n) + 1:
                        raise Bad(f'ipi: cpu {d} not at its drain {sent[d]} awaited steps '
                                  f'after a push, at {s["cpu"][d]["pc"]}')
            for d, (m, p) in before.items():
                if s['cpu'][d]['pc'] == 70:
                    stats['entries'] += 1
                    continue
                m2 = rank(s, n, d, age)
                if m > ENTER_MAX(n): raise Bad(f'enter: cpu {d} at {p}: {m} > {ENTER_MAX(n)}')
                if m2 > m or (k == aw[d][0] and m2 >= m):
                    raise Bad(f'enter: cpu {d} at {p} awaiting {aw[d][0]}: step of {k} '
                              f'took {m} to {m2} (pc {s["cpu"][d]["pc"]}, age {age[d]})')
            # the root guarantee
            if claim: stats['claims'] += 1
            now = nonempty(s, n)
            for key in list(starve):
                d, q = key
                cnt, m, p = starve[key]
                if key not in now or (claim and k == d):
                    del starve[key]
                    continue
                m2 = rank2(s, n, d, q, age)
                if m2 > m or (k == aw[d][0] and m2 >= m):
                    raise Bad(f'live: cpu {d} queue {q} at {p} awaiting {aw[d][0]}: step of {k} '
                              f'took {m} to {m2} (pc {s["cpu"][d]["pc"]}, age {age[d]})')
                if k == aw[d][0]: cnt += 1
                stats['worst'] = max(stats['worst'], cnt)
                if cnt > LIVE_MAX(n):
                    raise Bad(f'live: queue {q} of cpu {d} non-empty for {cnt} '
                              f'> {LIVE_MAX(n)} awaited steps, cpu at {s["cpu"][d]["pc"]}')
                starve[key] = (cnt, m2, s['cpu'][d]['pc'])
            for key in now:
                if key not in starve and not (claim and k == key[0]):
                    m = rank2(s, n, key[0], key[1], age)
                    if m > LIVE_MAX(n): raise Bad(f'live: ranking {m} > {LIVE_MAX(n)}')
                    starve[key] = (0, m, s['cpu'][key[0]]['pc']); stats['waits'] += 1
            # starvation freedom among peers
            nowp = peers(s, n)
            for key in list(queued):
                if key not in nowp:
                    del queued[key]
                    continue
                cnt, bound = queued[key]
                if k == aw[key[0]][0]: cnt += 1
                if cnt > bound:
                    raise Bad(f'peers: thread {key[3]} on FIFO ({key[1]}, {key[2]}) of cpu {key[0]} '
                              f'for {cnt} > {bound} awaited steps')
                stats['peer_worst'] = max(stats['peer_worst'], cnt)
                queued[key] = (cnt, bound)
            for key, p in nowp.items():
                if key not in queued:
                    queued[key] = (0, (p + 2) * (LIVE_MAX(n) + 1)); stats['peers'] += 1
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {step}: {e}')

def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    lax = '--lax' in sys.argv; nc0 = '--nc0' in sys.argv
    runs = int(args[0]) if args else 40
    stats = {'forced': 0, 'entries': 0, 'claims': 0, 'waits': 0, 'worst': 0, 'peers': 0,
             'peer_worst': 0, 'pushes': 0, 'ipi_worst': 0, 'rearms': 0}
    try:
        for r in range(runs):
            one_run(3000 + r, 1 + r % W.NCPU, 60000, lax, nc0, stats)
    except Bad as e:
        if lax or nc0:
            print(f'as it must, without the assumption: {e}')
            return
        raise
    if lax or nc0:
        raise SystemExit('the checks held without the assumption: it is not what they rest on')
    for key in ('forced', 'entries', 'claims', 'waits', 'peers', 'pushes'):
        if stats[key] == 0: raise SystemExit(f'no {key}: the checks were of nothing')
    print(f'{runs} runs, TS = {TS}: {stats["forced"]} choices forced, {stats["entries"]} drain '
          f'entries, {stats["claims"]} claims, {stats["waits"]} waits, the longest '
          f'{stats["worst"]} of {LIVE_MAX(4)} awaited steps; {stats["peers"]} threads queued '
          f'among peers, the longest {stats["peer_worst"]}; {stats["pushes"]} pushes answered, '
          f'the slowest in {stats["ipi_worst"]}, {stats["rearms"]} of them the drain\'s own: '
          f'every check held')

if __name__ == '__main__':
    main()
