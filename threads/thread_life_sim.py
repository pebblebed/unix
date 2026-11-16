# Copyright 2026 Pebblebed Management Company, LLC.
# The thread lifetime invariant on executions (HACKING.md, traps:
# check an invariant on executions before proving it). The program is
# read from threads/thread_life.lean's progL literal and run by
# model/Sem.lean's semantics, transliterated, contexts included.
#
#   plain   the discipline of thread_life.lean: the thread a wake
#           names (the choose at loop.lean's pc 23) has not exited
#           unrecycled (dead[t] = 0), and a thread does not begin its
#           exit (pc 46) while a wake is aimed at it. The
#           clauses of the module's invariant are checked after every
#           step, and the theorem at the recycle (pc 25): the zombie
#           is BLOCKED, on no queue, owned by no CPU, in no wake, and
#           off both lists.
#   lax     the same without the discipline; the run stops at the
#           first recycle of a thread that is not BLOCKED, which is
#           what a wake aimed at a zombie buys.
#
# The push (PLAN.md, X12d) is one exchange of the zombie list's head
# (47) and the store of the link, the head exchanged out (48); six
# ghost assignments follow (49 to 54). A thread is on the list from
# its exchange, and for one instruction its link is not the word: the
# lists are chains through `link`, the word, or for a thread whose
# pusher stands at 48 the head that pusher holds (thread_life_inv
# .lean's `nxK`). Several pushers can stand there at once and the
# reaper can take the list while they do. Checked beside the
# invariant's clauses: a thread at 48 is listed, in no other pusher's
# hand and not published BLOCKED; the reaper reads a link (23, 24)
# only of a thread not at 48; and no zombie is lost: an exited thread
# not yet recycled is before its exchange, listed, or at thread_free.
# The plain run fails if no exchange or take ever met a link pending.
#
# Wrong programs, each of which must fail:
#   mut noblocked  the reaper unlinks without testing the state read
#   mut nolink     the exchange alone, the link never stored
#   mut linkfirst  the head read, the link stored, then the exchange:
#                  a push or a take between loses threads
#
# One CPU in four now and then stalls for hundreds of steps. The run
# fails if it saw no exit, no recycle, or no reaper that found its
# zombie unpublished: a theorem about a wait that never happens is
# about nothing.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 threads/thread_life_sim.py [runs] [lax]
#   python3 threads/thread_life_sim.py [runs] mut NAME
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'thread_life.lean')
NCPU, NWORK = 4, 8
BLOCKED, RUNNING, RUNNABLE, WAKING = 0, 1, 2, 3

def tokenize(s):
    return re.findall(r'"[^"]*"|\(|\)|[A-Za-z_.][A-Za-z_.0-9]*|\d+', s)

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
    a = text.index('def progL : List Instr :=')
    b = text.index('set_option maxRecDepth', a)
    prog = []
    for line in text[a:b].splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m:
            continue
        toks = tokenize(m.group(1)); i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog)
        prog.append((toks[0],) + tuple(args))
    return prog

PROG = load_prog()
assert len(PROG) == 271
XCHG = ('.xchg', 'xold', ('Ref.scalar', 'zombies'), ('.var', 'xt'))
LINK = ('.store', ('Ref.at', 'reap_next', ('.var', 'xt')), ('.var', 'xold'))
assert PROG[47] == XCHG and PROG[48] == LINK and PROG[55][:2] == ('.assign', 'st'), PROG[47:56]
assert PROG[16][0] == '.xchg' and PROG[16][2] == ('Ref.scalar', 'zombies'), PROG[16]

MUT = sys.argv[sys.argv.index('mut') + 1] if 'mut' in sys.argv else ''
if MUT == 'noblocked':
    assert PROG[22][0] == '.br' and PROG[22][1][1] == ('.var', 'rseen')
    PROG[22] = ('.label', 'mut')
elif MUT == 'nolink':
    PROG[48] = ('.label', 'mut')
elif MUT == 'linkfirst':
    PROG[47] = ('.load', 'xold', ('Ref.scalar', 'zombies'))
    PROG[49] = ('.xchg', 'xseen', ('Ref.scalar', 'zombies'), ('.var', 'xt'))
elif MUT:
    raise SystemExit('unknown mutation ' + MUT)

def phi(p):
    """The pc map onto scheduler/loop.lean's program."""
    if p <= 6: return p
    if p <= 36: return 7
    if p <= 41: return p - 29
    if p <= 55: return 13
    if p <= 58: return p - 42
    if p <= 159: return p - 42
    if p <= 163: return 118
    if p == 164: return 16
    if p <= 269: return p - 152
    if p == 270: return 118
    return 119

class Cpu:
    def __init__(self, i):
        self.pc, self.id, self.l = 0, i, {}
    def get(self, x):
        return self.l.get(x, 0)

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c.get(e[1])
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.cpu': return c.id
    if h == '.sym': return e[2]
    if h == '.mod':
        b = ev(c, e[2]); return ev(c, e[1]) % b if b else ev(c, e[1])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    raise ValueError(e)

def cond(c, e):
    h = e[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, e[1]) == ev(c, e[2])
    if h == '.ne': return ev(c, e[1]) != ev(c, e[2])
    if h == '.lt': return ev(c, e[1]) < ev(c, e[2])
    if h == '.and': return cond(c, e[1]) and cond(c, e[2])
    if h == '.or': return cond(c, e[1]) or cond(c, e[2])
    raise ValueError(e)

def ref(c, r):
    return (r[1], 0) if r[0] == 'Ref.scalar' else (r[1], ev(c, r[2]))

class Sys:
    def __init__(self, n):
        self.g = {}
        self.cpu = [Cpu(i) for i in range(n)]
        self.ctx = {}
    def w(self, name, i=0):
        return self.g.get((name, i), 0)

def step(s, k, v):
    c = s.cpu[k]
    if c.pc >= len(PROG):
        return
    ins = PROG[c.pc]; op = ins[0]
    if op == '.switch':
        a, b = ev(c, ins[1]), ev(c, ins[2])
        s.ctx[a] = (c.pc + 1, dict(c.l))
        pc, l = s.ctx.get(b, (0, {}))
        c.pc, c.l = pc, dict(l)
        return
    if op == '.ctxinit':
        s.ctx[ev(c, ins[1])] = (ins[2], dict(c.l)); c.pc += 1; return
    if op == '.assign':
        c.l[ins[1]] = ev(c, ins[2])
    elif op == '.load':
        c.l[ins[1]] = s.g.get(ref(c, ins[2]), 0)
    elif op == '.store':
        s.g[ref(c, ins[1])] = ev(c, ins[2])
    elif op == '.cas':
        r = ref(c, ins[2]); old = s.g.get(r, 0)
        if old == ev(c, ins[3]):
            s.g[r] = ev(c, ins[4])
        c.l[ins[1]] = old
    elif op == '.xchg':
        r = ref(c, ins[2]); old = s.g.get(r, 0)
        s.g[r] = ev(c, ins[3]); c.l[ins[1]] = old
    elif op == '.choose':
        c.l[ins[1]] = v if v < ev(c, ins[2]) else 0
    elif op == '.br':
        c.pc = c.pc + 1 if cond(c, ins[1]) else ins[2]; return
    elif op == '.jmp':
        c.pc = ins[1]; return
    elif op in ('.label', '.prim', '.fence'):
        pass
    else:
        raise ValueError(ins)
    c.pc += 1

# ---- scheduler/loop.lean's roles, over the mapped pc ----

def run(c):
    a = phi(c.pc)
    return c.get('t') if a in (91, 92) and c.get('fresh') == 1 else c.get('self')

def picked(c, t):
    a = phi(c.pc)
    return (c.get('pt') == t and ((a == 53 and c.get('old') == RUNNABLE) or a in (54, 55))) or \
           (c.get('next') == t and 41 <= a <= 90)

def switched(s, c, t):
    a = phi(c.pc)
    return s.w('prev', c.id) == t and 91 <= a <= 109 and a != 107

def owns(s, c, t):
    return run(c) == t or picked(c, t) or switched(s, c, t)

def creating(c, t):
    a = phi(c.pc)
    return c.get('t') == t and ((a == 26 and c.get('old') == BLOCKED) or 27 <= a <= 31)

# ---- thread_life.lean's roles ----

def exiting(c):                     # stage A: from the dead store to the final switch
    return 47 <= c.pc <= 132 or 160 <= c.pc <= 162

def prepush(c):                     # exited, its exchange not yet made
    return c.pc == 47 or (MUT == 'linkfirst' and c.pc in (48, 49))

def linking(c):                     # on the list, its link not yet stored
    return c.pc == 48 and MUT != 'linkfirst'

def publishing(s, c, t):            # stage B: switched away from, blocking, not yet published
    a = phi(c.pc)
    return s.w('prev', c.id) == t and s.w('prevst', c.id) == 2 and \
           (91 <= a <= 100 or a in (103, 108, 109))

def aimed(c, t):                    # a wake of t chosen, its compare-and-swap not yet made
    a = phi(c.pc)
    return (a == 24 and c.get('t') + NCPU + 1 == t) or (a == 25 and c.get('t') == t)

def holder(c):
    return (c.pc in (10, 11) and c.get('rb') == 0) or 14 <= c.pc <= 34

def link(s, h):
    for c in s.cpu:
        if linking(c) and c.get('xt') == h:
            return c.get('xold')
    return s.w('reap_next', h)

def chain(s, h):
    out = []
    while h != 0:
        if h in out:
            return None
        out.append(h); h = link(s, h)
    return out

class Bad(Exception):
    pass

def need(ok, what, s, k):
    if not ok:
        raise Bad('%s (after a step of CPU %d, now at pc %d)' % (what, k, s.cpu[k].pc))

def check(s, k):
    cpus = s.cpu
    lz = chain(s, s.w('zombies')); lp = chain(s, s.w('reaping'))
    need(lz is not None and lp is not None, 'a list has a cycle', s, k)
    takers = [c for c in cpus if c.pc == 17]
    lq = []
    for c in takers:
        lq = chain(s, c.get('rz'))
        need(lq is not None, 'the taken list has a cycle', s, k)
        need(lp == [], 'reaping is not empty at the take', s, k)
    allm = lz + lp + lq
    need(len(set(allm)) == len(allm), 'a zombie is on a list twice', s, k)
    for t in allm:
        need(s.w('dead', t) == 1, 'a listed thread is not dead', s, k)
    # the lock
    hs = [c for c in cpus if holder(c)]
    need(len(hs) <= 1, 'two reapers', s, k)
    need(s.w('reap_busy') == (1 if hs else 0), 'reap_busy does not say a reaper is in', s, k)
    for c in cpus:
        p = c.pc
        if (15 <= p <= 24 and p != 17) or 27 <= p <= 29:
            need(c.get('rz') == s.w('reaping'), 'rz is not the head of reaping', s, k)
        if p == 16:
            need(c.get('rz') == 0, 'take with a list in hand', s, k)
        if 21 <= p <= 25:
            need(c.get('rz') != 0, 'rz is none in the loop', s, k)
        if (p == 22 and c.get('rseen') == BLOCKED) or p in (23, 24, 25):
            need(s.w('state', c.get('rz')) == BLOCKED, 'a zombie seen BLOCKED is not', s, k)
        if p == 24:
            need(c.get('rn') == s.w('reap_next', c.get('rz')), 'rn is not the link', s, k)
        if p in (25, 26):
            need(c.get('rn') == s.w('reaping'), 'rn is not the head of reaping', s, k)
        if p == 25:
            z = c.get('rz')
            need(z not in allm, 'the zombie being recycled is still listed', s, k)
            need(s.w('dead', z) == 1, 'recycling a thread that is not dead', s, k)
            need(z > NCPU, 'recycling an idle thread', s, k)
            need(s.w('inq', z) == 0, 'recycling a thread on a run queue', s, k)
            need(not any(owns(s, d, z) for d in cpus), 'recycling a thread a CPU owns', s, k)
            need(not any(creating(d, z) for d in cpus), 'recycling a thread being woken', s, k)
        # the exit path
        if 44 <= p <= 46:
            need(c.get('self') != c.id + 1, 'idle is exiting', s, k)
        if 46 <= p <= 54:
            need(c.get('xt') == c.get('self'), 'xt is not the running thread', s, k)
        if 47 <= p <= 54:
            need(s.w('dead', c.get('xt')) == 1, 'an exiting thread is not dead', s, k)
        if 49 <= p <= 54 and MUT != 'linkfirst':
            need(s.w('reap_next', c.get('xt')) == c.get('xold'), 'the link is not the head exchanged out', s, k)
        if prepush(c):
            need(c.get('xt') not in allm, 'pushing a thread already listed', s, k)
        if linking(c):
            t = c.get('xt')
            need(t in allm, 'a thread past its exchange is not listed', s, k)
            need(s.w('state', t) != BLOCKED, 'a thread storing its link is published BLOCKED', s, k)
            need(sum(1 for d in cpus if linking(d) and d.get('xt') == t) == 1, 'two pushers of one thread', s, k)
        if p in (23, 24):
            need(not any(linking(d) and d.get('xt') == c.get('rz') for d in cpus),
                 'the reaper reads the link of a thread still storing it', s, k)
        if 56 <= p <= 128:
            need(c.get('st') == 2, 'an exiting thread is not blocking', s, k)
        if 129 <= p <= 132:
            need(s.w('prevst', c.id) == 2, 'an exiting thread recorded a yield', s, k)
        need(not 160 <= p <= 164, 'thread_exit returned', s, k)
        for t in range(NCPU + 1, NCPU + NWORK + 1):
            if aimed(c, t):
                need(s.w('dead', t) == 0, 'a wake is aimed at a zombie', s, k)
    # the life of a dead thread
    for t in range(1, NCPU + NWORK + 2):
        if s.w('dead', t) == 1:
            need(t > NCPU, 'an idle thread is dead', s, k)
            a = any(exiting(c) and c.get('self') == t for c in cpus)
            b = any(publishing(s, c, t) for c in cpus)
            need(a or b or s.w('state', t) == BLOCKED,
                 'dead thread %d is neither exiting, nor being published, nor BLOCKED' % t, s, k)
            if t not in allm:
                need(any((prepush(c) and c.get('xt') == t) or (c.pc == 25 and c.get('rz') == t) for c in cpus),
                     'zombie %d is lost: on no list, in no hand' % t, s, k)
        else:
            need(s.w('dead', t) == 0, 'dead is not a flag', s, k)

def one_run(seed, steps, lax):
    rng = random.Random(seed)
    s = Sys(NCPU)
    stats = dict(exits=0, frees=0, waits=0, switches=0, pushes=0, takes=0)
    stalled, until = -1, 0
    for i in range(steps):
        if i >= until:
            stalled = rng.randrange(NCPU) if rng.random() < 0.5 else -1
            until = i + rng.randrange(50, 600)
        k = rng.randrange(NCPU)
        if k == stalled:
            continue
        c = s.cpu[k]
        p = c.pc
        ins = PROG[p] if p < len(PROG) else None
        # a choose draws below its bound, so every branch is taken often
        v = rng.randrange(ev(c, ins[2])) if ins and ins[0] == '.choose' else 0
        if not lax:
            # the discipline: a wake names no zombie, and a thread a
            # wake is aimed at does not begin its exit
            if phi(p) == 23:
                live = [x for x in range(NWORK) if s.w('dead', x + NCPU + 1) == 0]
                if not live:
                    continue
                v = rng.choice(live)
            if p == 46 and any(aimed(d, c.get('xt')) for d in s.cpu):
                continue
        if p == 22 and c.get('rseen') != BLOCKED:
            stats['waits'] += 1
        if p == 46: stats['exits'] += 1
        if p == 25:
            stats['frees'] += 1
            if lax and s.w('state', c.get('rz')) != BLOCKED:
                return stats, 'recycled thread %d in state %d' % (c.get('rz'), s.w('state', c.get('rz')))
        if p in (132, 242): stats['switches'] += 1
        if p in (47, 16) and any(linking(d) for d in s.cpu if d is not c):
            stats['pushes' if p == 47 else 'takes'] += 1    # met a link still pending
        step(s, k, v)
        if not lax:
            check(s, k)
    return stats, None

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 20
    lax = 'lax' in sys.argv
    tot = dict(exits=0, frees=0, waits=0, switches=0, pushes=0, takes=0)
    hit = None
    for seed in range(runs):
        try:
            st, bad = one_run(seed, 200000, lax)
        except Bad as e:
            if MUT:
                print('mutation %s refused, seed %d: %s' % (MUT, seed, e)); sys.exit(0)
            print('FAIL seed %d: %s' % (seed, e)); sys.exit(1)
        for x in tot: tot[x] += st[x]
        if bad and hit is None:
            hit = (seed, bad)
    if MUT:
        print('FAIL: mutation %s passed %d runs' % (MUT, runs)); sys.exit(1)
    print('%s: %d runs, %s' % ('lax' if lax else 'plain', runs, tot))
    if lax:
        if hit is None:
            print('FAIL: the lax runs never recycled a thread that was not BLOCKED'); sys.exit(1)
        print('lax, seed %d: %s' % hit)
    else:
        if min(tot['exits'], tot['frees'], tot['waits'], tot['pushes'], tot['takes']) == 0:
            print('FAIL: an event the theorem is about never happened'); sys.exit(1)
    print('ok')

if __name__ == '__main__':
    main()
