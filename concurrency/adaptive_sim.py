# Copyright 2026 Pebblebed Management Company, LLC.
# The adaptive lock's bound on executions (PLAN.md, proof backlog, "the
# adaptive lock's progress"; HACKING.md, recipe 11: check a ranking on
# executions before proving it). The program is read from
# concurrency/adaptive.lean's prog_eq and run by model/Sem.lean's
# semantics, transliterated. What is checked after every step is what
# concurrency/adaptive_bound.lean proves:
#   - an owner word that is not 0 names a thread whose CPU holds the
#     lock (`Held`), and every ticket of a chain lock from the one
#     being served to the last issued has a holder (`Tickets`);
#   - while a wake of lock l is pending (`Pend`: a thread is enrolled
#     on l or about to be, or popped and not yet woken; no pick in
#     flight is bad; no wake of l has just been made), some CPU is a
#     candidate (the holder, a releaser, a thread on its way), every
#     candidate's rank is at most WAKE_MAX and it waits on one CPU,
#     and after any step some candidate's rank is at or below each
#     candidate's before, strictly below for a step of the CPU that
#     candidate waits on (`cand_step`);
#   - `Pend` ends only by the wake's compare-and-swap (pc 69) of a
#     releaser of l, or by a bad pick (`pend_exit`).
# Random interleavings of 1 to 4 CPUs, a CPU now and then stalled for
# hundreds of steps. Two things are steered. In adaptive.lean's test a
# holder never sleeps, so the read of its state always says RUNNING,
# the spin never gives up and no thread ever blocks: from the initial
# state the slow path is not reached at all. The invariants admit it
# (they place nothing on the local `st`), and the bound is proved of
# every state they admit, so here the spin gives up three times in ten:
# `st` is overwritten at the test, as if the owner had been seen
# asleep. And a pick names an enrolled thread except one time in
# thirty, so the exit by a bad pick is exercised too. From the
# repository root:
#   python3 concurrency/adaptive_sim.py [runs]
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'adaptive.lean')

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9«»]*|\d+', s)

def parse_term(toks, i):
    t = toks[i]
    if t == '(':
        head = toks[i + 1]; i += 2; args = []
        while toks[i] != ')':
            a, i = parse_term(toks, i); args.append(a)
        return (head,) + tuple(args), i + 1
    if t.startswith('"'):
        return t[1:-1], i + 1
    if t.isdigit():
        return int(t), i + 1
    return (t,), i + 1

def load_prog():
    text = open(SRC).read()
    a = text.index('theorem prog_eq')
    b = text.index('theorem prog_storeFree')
    prog = []
    for line in text[a:b].splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m:
            continue
        toks = tokenize(m.group(1))
        head = toks[0]; i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog), (m.group(2), len(prog))
        prog.append((head,) + tuple(args))
    return prog

PROG = load_prog()
N = len(PROG)
assert N == 77, N

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.cpu': return c['id']
    if h == '.sym': return e[2]
    if h == '.mod':
        b = ev(c, e[2]); return ev(c, e[1]) % b if b else ev(c, e[1])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    raise ValueError(e)

def evc(c, k):
    h = k[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, k[1]) == ev(c, k[2])
    if h == '.ne': return ev(c, k[1]) != ev(c, k[2])
    raise ValueError(k)

def ref(c, r):
    assert r[0] == 'Ref.at'
    return (r[1], ev(c, r[2]))

def gget(g, k): return g.get(k, 0)

class Bad(Exception):
    pass

def exec1(s, k, v):
    """One step of CPU k; model/Sem.lean's step."""
    g, c = s['g'], s['cpu'][k]
    if c['pc'] >= N:
        return
    ins = PROG[c['pc']]
    h = ins[0]; l = c['l']
    nxt = c['pc'] + 1
    if h == '.assign': l[ins[1]] = ev(c, ins[2])
    elif h == '.load': l[ins[1]] = gget(g, ref(c, ins[2]))
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); old = gget(g, r); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
    elif h == '.cas':
        r = ref(c, ins[2]); old = gget(g, r)
        if old == ev(c, ins[3]): g[r] = ev(c, ins[4])
        l[ins[1]] = old
    elif h == '.xchg':
        r = ref(c, ins[2]); old = gget(g, r); g[r] = ev(c, ins[3]); l[ins[1]] = old
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def L_(c, x): return c['l'].get(x, 0)

BLOCKED, RUNNING, WAKING = 0, 1, 3
NLOCKS = 3

# adaptive.lean's roles
def holding(c): return 19 <= c['pc'] <= 27 or 31 <= c['pc'] <= 35 or 52 <= c['pc'] <= 74
def in_crit(c): return 24 <= c['pc'] <= 27 or 31 <= c['pc'] <= 35 or 57 <= c['pc'] <= 74
def holds(c):
    pc = c['pc']
    return (pc == 9 and L_(c, 'old') == 0) or pc == 10 or (pc == 26 and L_(c, 'old') == 0) or \
        27 <= pc <= 29 or pc == 43 or pc == 44
# adaptive_live.lean's pipeline
def ent(c): return (c['pc'] == 26 and L_(c, 'old') != 0) or c['pc'] == 31
def rel(c):
    pc = c['pc']
    return pc == 45 or (pc == 46 and L_(c, 'w') != 0) or 49 <= pc <= 58 or 61 <= pc <= 69
def com(g, c):
    pc = c['pc']
    return pc in (7, 8, 41, 42) or (36 <= pc <= 40 and gget(g, ('state', c['id'] + 1)) == WAKING)
def owes(s, n, l):
    return any(gget(s['g'], ('onts', t)) == l for t in range(1, n + 1)) or \
        any(ent(c) and L_(c, 'l') == l for c in s['cpu'])

# adaptive_bound.lean
def good(s):
    """No pick in flight is bad: the thread chosen is enrolled on the
    chooser's lock."""
    for c in s['cpu']:
        pc = c['pc']
        if pc in (62, 65) and gget(s['g'], ('onts', L_(c, 't'))) != L_(c, 'l'): return False
        if pc in (63, 66) and L_(c, 'm') != L_(c, 'l'): return False
    return True
def popped(s, l): return any(c['pc'] == 69 and L_(c, 'l') == l for c in s['cpu'])
def woke(s, l): return any(c['pc'] == 70 and L_(c, 'l') == l for c in s['cpu'])
def pend(s, n, l):
    return good(s) and (owes(s, n, l) or popped(s, l)) and not woke(s, l)

SECT = 1          # the client's section, in its holder's steps: the test's is one label
CH = 19           # a chain lock's tenure, at most: the spin's exit and the longer section

def notice(c):
    """Steps for a spinner whose ticket is being served to leave the spin."""
    pc = c['pc']; hit = L_(c, 'sv') == L_(c, 'tk')
    if pc in (19, 52): return 2
    if pc in (20, 53): return 1 if hit else 5
    if pc in (21, 54): return 4
    if pc in (22, 55): return 3
    return 2 if hit else 6      # 23, 56
def rk_sec(c):
    """Steps left in the chain lock's section, the serve included."""
    pc = c['pc']
    if pc == 24: return 8
    if pc == 25: return 7
    if pc == 26: return 2 if L_(c, 'old') == 0 else 6
    if pc == 27: return 1
    if 31 <= pc <= 35: return 36 - pc
    return {57: 13, 58: 12, 59: 6, 60: 5, 61: 11, 62: 10, 63: 9, 64: 12, 65: 11, 66: 10,
            67: 8, 68: 7, 69: 6, 70: 5, 71: 4, 72: 3, 73: 2, 74: 1}[pc]
def sec(c): return 8 if c['pc'] <= 35 else 13
def rk_owner(c): return rk_sec(c) if in_crit(c) else notice(c) + sec(c)
def cost_ahead(o, b, tk, c):
    if holding(c) and L_(c, 'b') == b and L_(c, 'tk') < tk:
        return rk_owner(c) if L_(c, 'tk') == o else CH
    return 0
def wait(s, c):
    o = gget(s['g'], ('lk_owner', L_(c, 'b')))
    return sum(cost_ahead(o, L_(c, 'b'), L_(c, 'tk'), j) for j in s['cpu'])
def served(s, c): return gget(s['g'], ('lk_owner', L_(c, 'b'))) == L_(c, 'tk')

def R_REL(n): return 19 + n * CH
def H_MAX(n): return 5 + SECT + R_REL(n)
def WAKE_MAX(n): return 10 + H_MAX(n)

def cand(s, c, l):
    return L_(c, 'l') == l and (holds(c) or rel(c) or com(s['g'], c))
def rk(s, n, c):
    """A candidate's rank: its own steps to the wake, each wait ahead
    of it at its worst, and the wait it is in."""
    pc = c['pc']
    if 61 <= pc <= 69: return {61: 6, 62: 5, 63: 4, 64: 7, 65: 6, 66: 5, 67: 3, 68: 2, 69: 1}[pc]
    if pc == 58: return 7
    if pc == 57: return 8
    if 52 <= pc <= 56: return 8 + (notice(c) if served(s, c) else 6 + wait(s, c))
    if 49 <= pc <= 51: return (52 - pc) + 14 + n * CH
    if pc == 46: return 4 + 14 + n * CH
    if pc == 45: return R_REL(n)
    if pc == 44: return 1 + R_REL(n)
    if pc == 43: return SECT + 1 + R_REL(n)
    if pc == 10: return 1 + SECT + 1 + R_REL(n)
    if pc == 9: return 2 + SECT + 1 + R_REL(n)
    if pc in (26, 27, 28, 29): return (30 - pc) + SECT + 1 + R_REL(n)
    h = H_MAX(n)
    if pc == 8: return 1 + h
    if pc == 7: return 2 + h
    if pc == 42: return 3 + h
    if pc == 41: return 4 + h
    nz = L_(c, 'st2') != 0
    if pc == 37: return 5 + h if nz else 9 + h
    if pc == 40: return 6 + h if nz else 10 + h
    if pc == 39: return 7 + h
    if pc == 38: return 8 + h
    if pc == 36: return 6 + h
    raise ValueError(pc)
def awaited(s, n, d):
    """Whom candidate d waits on: the holder of the ticket being served
    while d spins behind it, otherwise d itself."""
    c = s['cpu'][d]
    if holding(c) and not served(s, c):
        o = gget(s['g'], ('lk_owner', L_(c, 'b')))
        return [j for j in range(n) if holding(s['cpu'][j]) and
                L_(s['cpu'][j], 'b') == L_(c, 'b') and L_(s['cpu'][j], 'tk') == o]
    return [d]

def check_inv(s, n):
    g = s['g']
    for l in range(1, NLOCKS + 1):
        o = gget(g, ('owner', l))
        if o != 0:
            if not (1 <= o <= n and holds(s['cpu'][o - 1]) and L_(s['cpu'][o - 1], 'l') == l):
                raise Bad(f'ownerHeld: owner[{l}] = {o}')
    for b in (1, 2):
        for t in range(gget(g, ('lk_owner', b)), gget(g, ('lk_next', b))):
            hs = [j for j in range(n) if holding(s['cpu'][j]) and
                  L_(s['cpu'][j], 'b') == b and L_(s['cpu'][j], 'tk') == t]
            if len(hs) != 1:
                raise Bad(f'Tickets: chain {b} ticket {t} held by {hs}')

def live_before(s, n):
    out = {}
    for l in range(1, NLOCKS + 1):
        if not pend(s, n, l):
            continue
        cs = [d for d in range(n) if cand(s, s['cpu'][d], l)]
        if not cs:
            raise Bad(f'bound: lock {l} pending, no candidate')
        info = []
        for d in cs:
            r = rk(s, n, s['cpu'][d])
            if not 0 < r <= WAKE_MAX(n):
                raise Bad(f'bound: lock {l} cpu {d} pc {s["cpu"][d]["pc"]} rank {r}')
            aw = awaited(s, n, d)
            if len(aw) != 1:
                raise Bad(f'bound: lock {l} cpu {d} pc {s["cpu"][d]["pc"]} awaits {aw}')
            info.append((d, r, aw[0], s['cpu'][d]['pc']))
        out[l] = info
    return out

def live_after(s, n, k, pck, lk_, before, stats):
    for l, info in before.items():
        if not pend(s, n, l):
            if good(s):
                if not (pck == 69 and lk_ == l):
                    raise Bad(f'exit: lock {l} left pend by a step of {k} at {pck}')
                stats['wakes'] += 1
            else:
                stats['bad'] += 1
            continue
        least = min(rk(s, n, s['cpu'][d]) for d in range(n) if cand(s, s['cpu'][d], l))
        for d, r, aw, pc in info:
            if least > r or (k == aw and least >= r):
                raise Bad(f'bound: lock {l} cand {d} at {pc} rank {r} awaiting {aw}: '
                          f'step of {k} at {pck} leaves least {least}')

def pick(s, n, k, rnd):
    """A value for a `choose` at pcs 61 and 64: a thread enrolled on
    the chooser's lock, except now and then."""
    c = s['cpu'][k]
    enr = [t for t in range(1, n + 1) if gget(s['g'], ('onts', t)) == L_(c, 'l')]
    if enr and rnd.random() >= 1 / 30:
        return rnd.choice(enr)
    return rnd.randrange(0, 5)

def one_run(seed, n, steps, stats):
    rnd = random.Random(seed)
    s = {'g': {}, 'cpu': [{'pc': 0, 'id': k, 'l': {}} for k in range(n)]}
    stall = [0] * n
    for step in range(steps):
        live = [k for k in range(n) if stall[k] == 0] or list(range(n))
        for k in range(n):
            if stall[k] > 0: stall[k] -= 1
        k = rnd.choice(live)
        c = s['cpu'][k]; pc = c['pc']
        if rnd.random() < 0.002:
            stall[k] = rnd.randrange(50, 600)
        elif (holding(c) or holds(c) or rel(c)) and rnd.random() < 0.03:
            stall[k] = rnd.randrange(5, 80)       # in a section, or between the clear and the wake
        if stall[k]:
            continue
        try:
            ins = PROG[pc]
            v = rnd.randrange(0, 1 << 20)
            if ins[0] == '.choose':
                v = pick(s, n, k, rnd) if pc in (61, 64) else v % ev(c, ins[2])
            if pc == 13 and rnd.random() < 0.3:
                c['l']['st'] = BLOCKED            # the spin gives up (see above)
            before = live_before(s, n)
            lk_ = L_(c, 'l')
            exec1(s, k, v)
            check_inv(s, n)
            live_after(s, n, k, pc, lk_, before, stats)
        except Bad as e:
            raise Bad(f'seed {seed} n {n} step {step}: {e}')

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    stats = {'wakes': 0, 'bad': 0}
    for r in range(runs):
        one_run(1000 + r, (1, 2, 3, 4, 4, 3, 4, 4)[r % 8], 60000, stats)
    if runs >= 8 and stats['wakes'] == 0:
        raise Bad('no wake in any run: the checks above held of nothing')
    print(f'{runs} runs, {N} instructions, {stats["wakes"]} bounded wakes, '
          f'{stats["bad"]} ended by a bad pick: every check held')

if __name__ == '__main__':
    main()
