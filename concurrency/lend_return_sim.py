# Copyright 2026 Pebblebed Management Company, LLC.
# Who may stop a turnstile's lending, on executions (concurrency/
# lend.lean; concurrency/INVARIANTS.md, "Priority is lent"; HACKING.md:
# check on executions before proving). One adaptive lock, its
# turnstile and four threads of four priorities. The lending record's
# operations are lend.lean's bodies, each run whole under the chain
# lock its callers hold; the lock around them is the shape the lending
# calls will have in adaptive.lean:
#   acquire   compare-and-swap the owner word. On failure, under the
#             chain lock: if the lock is free, try again; else enrol,
#             and lend to the owner (lend_inherit; if it refuses,
#             because the turnstile still lends to an owner that has
#             cleared the owner word and not yet given the loan back,
#             lend_waive and lend_inherit again), then sleep.
#   release   clear the owner word; then, under the chain lock, give
#             the loan back and wake the oldest sleeper.
# Between a releaser's two steps another thread can take the lock and
# a fourth can block on it and lend to the new owner. If the releaser
# then gives the loan back with lend_waive(ts), which stops the
# turnstile lending to whoever it lends to, it strips the NEW owner,
# and with wake-one the sleeper that lent stays asleep unlent: the
# guarantee is broken until some thread walks again, which nothing
# bounds. lend_return(ts, t) stops the lending only if it is to `t`.
# Checked after every step, when no chain-lock section is open:
#   - a sleeper that lent to the tenure that holds the lock now is
#     still lent for: the turnstile's inheritor is the owner, at a
#     level no lower than the sleeper's;
#   - each thread's counts say what the turnstile's words say:
#     lent[t][p] - back[t][p] is 1 if it lends p to t, else 0.
# What neither form gives, and this file only counts: a sleeper a
# wake-one release leaves asleep lent to the tenure that ended, and
# the next tenure, the woken thread's or a barger's, is lent nothing
# for it until some thread blocks and walks. Who lends for the
# sleepers that stay (the turnstile knows its best waiting level) is
# the lock's protocol to settle, with the lending calls.
# From the repository root:
#   python3 concurrency/lend_return_sim.py [runs]            passes
#   python3 concurrency/lend_return_sim.py --waive [runs]    must fail
import random, sys

NT, NPRIO = 4, 4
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
        self.lent_to = {}                   # sleeper -> the tenure it lent to
        self.tenure = 0                     # counts the lock's acquisitions
        self.ph = ['idle'] * (NT + 1)

def prio(t): return t - 1                   # thread 1 the highest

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
    """lend_return(ts, t): as lend_waive, if the inheritor is t."""
    if s.inh != t:
        return
    waive(s)

def step(s, t, use_waive, stats):
    ph = s.ph[t]
    if ph == 'idle':
        s.ph[t] = 'cas'
    elif ph == 'cas':
        if s.owner == NONE:
            s.owner = t; s.tenure += 1; s.ph[t] = 'held'
            if s.sleepers: stats['left'] += 1
        else:
            s.ph[t] = 'block'
    elif ph == 'block':                      # one chain-lock section
        if s.owner == NONE:
            s.ph[t] = 'cas'
        else:
            o = s.owner
            s.sleepers.append(t)
            if not inherit(s, o, prio(t)):
                stats['refused'] += 1
                waive(s)
                if not inherit(s, o, prio(t)):
                    raise Bad('lend_inherit refused after lend_waive')
            s.lent_to[t] = s.tenure
            s.ph[t] = 'asleep'
    elif ph == 'held':
        s.owner = NONE; s.ph[t] = 'rel'      # the owner word is cleared first
    elif ph == 'rel':                        # one chain-lock section
        if use_waive:
            if s.inh != NONE and s.inh != t: stats['stripped'] += 1
            waive(s)
        else:
            give_back(s, t)
        if s.sleepers:
            w = s.sleepers.pop(0)
            del s.lent_to[w]
            s.ph[w] = 'cas'
        s.ph[t] = 'idle'

def check(s):
    for t in range(1, NT + 1):
        for p in range(NPRIO):
            want = 1 if (s.inh == t and s.tepri == p) else 0
            if s.lent[t][p] - s.back[t][p] != want:
                raise Bad(f'thread {t} level {p}: counts say {s.lent[t][p] - s.back[t][p]}, words say {want}')
    for w in s.sleepers:
        if s.owner != NONE and s.lent_to[w] == s.tenure:
            if s.inh != s.owner or s.tepri > prio(w):
                raise Bad(f'thread {w} sleeps on the lock thread {s.owner} holds, lent to it, '
                          f'and the turnstile lends to {s.inh} at {s.tepri}')

def one_run(seed, steps, use_waive, stats):
    rnd = random.Random(seed)
    s = S()
    for n in range(steps):
        live = [t for t in range(1, NT + 1) if s.ph[t] != 'asleep']
        t = rnd.choice(live)
        if s.ph[t] == 'idle' and rnd.random() < 0.5:
            continue
        try:
            step(s, t, use_waive, stats)
            check(s)
        except Bad as e:
            raise Bad(f'seed {seed} step {n} thread {t}: {e}')

def main():
    args = [a for a in sys.argv[1:] if a != '--waive']
    use_waive = '--waive' in sys.argv[1:]
    runs = int(args[0]) if args else 200
    stats = {'refused': 0, 'stripped': 0, 'left': 0}
    for r in range(runs):
        one_run(7000 + r, 4000, use_waive, stats)
    if not use_waive and runs >= 50 and stats['refused'] == 0:
        raise Bad('lend_inherit never refused: the schedule the check is about never happened')
    print(f'{runs} runs: lend_inherit refused and the walk waived {stats["refused"]} times; '
          f'every sleeper that lent to the tenure in being stayed lent for '
          f'({stats["left"]} tenures began with sleepers that had lent to an earlier one)')

if __name__ == '__main__':
    main()
