# Copyright 2026 Pebblebed Management Company, LLC.
# The release that wakes one and lends for the sleepers it leaves, on
# executions (PLAN.md, "Lending": CONFIRMED by the owner, 2026-11-12;
# HACKING.md: check on executions before proving). One adaptive lock,
# its turnstile and five threads of four priorities.
# concurrency/lend_return_sim.py is the release with lend_return
# alone, and counts what it leaves unlent; this is the course that
# closes that. The lending record's operations are lend.lean's bodies,
# each run whole under the chain lock its callers hold:
#   acquire   compare-and-swap the owner word. On failure, under the
#             chain lock: if the lock is free, try again; else enrol,
#             and lend the owner the turnstile's best waiting level,
#             the blocker's included (lend_inherit; if it refuses,
#             lend_waive and lend_inherit again), then sleep.
#   release   clear the owner word; then, under the chain lock:
#             lend_return(ts, self); pop the best sleeper, the oldest
#             of its level; if sleepers remain, lend the popped thread
#             the best level left (lend_inherit), and if that is
#             refused do nothing: the turnstile lends to a thread
#             that took the lock meanwhile; wake the popped thread.
# A thread popped is in transit until it owns the lock or is enrolled
# on it again. Checked after every step (a chain-lock section is one
# step here, so no section is open):
#   - cover: while the lock has sleepers its turnstile lends, at a
#     level at least as good as every sleeper's, to the owner, or to
#     a thread in transit, or to a releaser between its two steps;
#   - a blocker's lend_inherit is refused at most once, and the
#     second is accepted;
#   - a release takes no loan from the lock's owner: if the turnstile
#     lent to the owner (a thread that took the lock after the
#     releaser cleared the word) before the releaser's section, it
#     does after;
#   - each thread's counts say what the turnstile's words say.
# Counted, not failures: the releaser's lend_inherit refused; states
# where the owner is not the inheritor though there are sleepers (the
# transit window: a barger owns the lock and is lent nothing until
# the thread in transit, or another, blocks and walks); and states
# where the turnstile lends with no sleeper left (the popped thread
# keeps the level it was lent for sleepers woken since, until it
# releases or blocks).
# From the repository root:
#   python3 concurrency/lend_release_sim.py [runs]
#   python3 concurrency/lend_release_sim.py --own [runs]     must fail:
#       a blocker lends its own level, not the turnstile's best
#   python3 concurrency/lend_release_sim.py --waive [runs]   must fail:
#       the releaser waives when its lend_inherit is refused
import random, sys

NT, NPRIO = 5, 4
NONE = 0

class Bad(Exception):
    pass

class S:
    def __init__(self):
        self.owner = NONE
        self.inh = NONE; self.tepri = 0
        self.lent = [[0] * NPRIO for _ in range(NT + 1)]
        self.back = [[0] * NPRIO for _ in range(NT + 1)]
        self.sleepers = []                  # oldest first
        self.transit = set()                # popped, not yet owner nor enrolled again
        self.ph = ['idle'] * (NT + 1)

def prio(t): return (t - 1) % NPRIO         # threads 1 and 5 share the highest

def best(s): return min(prio(w) for w in s.sleepers)

def inherit(s, t, p):
    """lend.lean, `inherit`: lend_inherit(ts, t, p)."""
    i = s.inh
    if i != NONE and i != t:
        return 0
    if i == NONE:
        s.lent[t][p] += 1; s.tepri = p; s.inh = t
    else:
        e = s.tepri
        if p < e:
            s.lent[t][p] += 1; s.tepri = p; s.back[t][e] += 1
    return 1

def waive(s):
    """lend.lean, `waive`: lend_waive(ts)."""
    i = s.inh
    if i == NONE:
        return
    e = s.tepri
    s.inh = NONE; s.back[i][e] += 1

def give_back(s, t):
    """lend.lean, `giveBack`: lend_return(ts, t)."""
    if s.inh != t:
        return
    waive(s)

def step(s, t, mode, stats):
    ph = s.ph[t]
    if ph == 'idle':
        s.ph[t] = 'cas'
    elif ph == 'cas':
        if s.owner == NONE:
            s.owner = t; s.transit.discard(t); s.ph[t] = 'held'
        else:
            s.ph[t] = 'block'
    elif ph == 'block':                      # one chain-lock section
        if s.owner == NONE:
            s.ph[t] = 'cas'
        else:
            o = s.owner
            s.sleepers.append(t); s.transit.discard(t)
            p = prio(t) if mode == 'own' else best(s)
            if not inherit(s, o, p):
                stats['refused'] += 1
                waive(s)
                if not inherit(s, o, p):
                    raise Bad('lend_inherit refused after lend_waive')
            s.ph[t] = 'asleep'
    elif ph == 'held':
        s.owner = NONE; s.ph[t] = 'rel'      # the owner word is cleared first
    elif ph == 'rel':                        # one chain-lock section
        rightly = s.owner != NONE and s.inh == s.owner
        give_back(s, t)
        if s.sleepers:
            b = best(s)
            w = next(x for x in s.sleepers if prio(x) == b)
            s.sleepers.remove(w); s.transit.add(w)
            if s.sleepers:
                if not inherit(s, w, best(s)):
                    stats['rel_refused'] += 1
                    if mode == 'waive':
                        waive(s); inherit(s, w, best(s))
            s.ph[w] = 'cas'
        if rightly and s.inh != s.owner:
            raise Bad(f'the turnstile lent to the owner, {s.owner}, and the release by {t} '
                      f'left it lending to {s.inh}')
        s.ph[t] = 'idle'

def check(s, stats):
    for t in range(1, NT + 1):
        for p in range(NPRIO):
            want = 1 if (s.inh == t and s.tepri == p) else 0
            if s.lent[t][p] - s.back[t][p] != want:
                raise Bad(f'thread {t} level {p}: counts say {s.lent[t][p] - s.back[t][p]}, words say {want}')
    if s.sleepers:
        i = s.inh
        ok = i != NONE and (i == s.owner or i in s.transit or s.ph[i] == 'rel')
        if not ok:
            raise Bad(f'sleepers {s.sleepers}, owner {s.owner}, and the turnstile lends to {i} '
                      f'(in transit: {sorted(s.transit)})')
        if s.tepri > best(s):
            raise Bad(f'sleepers {s.sleepers}: the turnstile lends {i} level {s.tepri}, '
                      f'worse than the best waiting, {best(s)}')
        if s.owner != NONE and i != s.owner: stats['window'] += 1
    elif s.inh != NONE:
        stats['over'] += 1
        if not (s.inh == s.owner or s.inh in s.transit or s.ph[s.inh] == 'rel'):
            raise Bad(f'no sleeper, and the turnstile lends to {s.inh}, which neither owns '
                      f'the lock nor is on its way to or from it')

def one_run(seed, steps, mode, stats):
    rnd = random.Random(seed)
    s = S()
    for n in range(steps):
        live = [t for t in range(1, NT + 1) if s.ph[t] != 'asleep']
        t = rnd.choice(live)
        if s.ph[t] == 'idle' and rnd.random() < 0.5:
            continue
        try:
            step(s, t, mode, stats)
            check(s, stats)
        except Bad as e:
            raise Bad(f'seed {seed} step {n} thread {t}: {e}')

def main():
    flags = [a for a in sys.argv[1:] if a.startswith('--')]
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    mode = 'own' if '--own' in flags else 'waive' if '--waive' in flags else 'best'
    runs = int(args[0]) if args else 200
    stats = {'refused': 0, 'rel_refused': 0, 'window': 0, 'over': 0}
    for r in range(runs):
        one_run(9000 + r, 4000, mode, stats)
    if mode == 'best' and runs >= 50 and (stats['refused'] == 0 or stats['rel_refused'] == 0):
        raise Bad('a refusal never happened: the schedules the checks are about were not run')
    print(f'{runs} runs: cover held at every step; a blocker\'s lend_inherit refused '
          f'{stats["refused"]} times and the releaser\'s {stats["rel_refused"]}; '
          f'{stats["window"]} states in the transit window, {stats["over"]} with a loan and no sleeper')

if __name__ == '__main__':
    main()
