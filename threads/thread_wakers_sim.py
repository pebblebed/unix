# Copyright 2026 Pebblebed Management Company, LLC.
# The wakers' discipline on executions (HACKING.md, traps: check an
# invariant on executions before proving it). The program, the
# semantics and the lifetime invariant's check are
# threads/thread_life_sim.py's; this file adds the wake token of
# threads/thread_wakers.lean, a ghost word per thread kept beside the
# run:
#
#   0     enrolled: on a queue, or a record in the cache
#   1     the thread's own: it is awake, or it has exited
#   2+c   in CPU c's hand: taken off its queue, the wake not yet made
#
# It moves at four instructions: the switch that takes a blocking
# thread off its CPU enrols it (pc 242: the queue's lock is held
# across the switch, so no waker finds it sooner; thread_exit's
# switch, pc 132, enrols nothing), an arrival's choice takes the
# thread it names (loop.lean's pc 23), its compare-and-swap gives the
# token to the thread woken or puts it back (pc 25 there), and
# thread_free returns the record to the cache (pc 25 here).
#
# Two threads, `IMMORTAL`, stand for the interrupt threads a stub
# wakes: an arrival may name one whatever it is doing, no token is
# kept for it, and it never calls thread_exit.
#
#   plain   the wakers' discipline: an arrival names an enrolled
#           thread or an immortal one. Checked before every step: thread_life.lean's
#           discipline `Allowed`, which is the theorem
#           (`wakers_allowed`); after every step: the lifetime
#           invariant and the token's (`W`: a thread whose token is
#           not its own has not exited and is BLOCKED, or switched
#           from and being published BLOCKED;
#           a token is in a CPU's hand exactly while that CPU's
#           arrival is aimed at the thread).
#   twice   an arrival may also name a thread in another CPU's hand
#           (a reference left on its queue by the waker that took
#           it); the run stops at the first step `Allowed` forbids.
#   stale   an arrival may also name a thread that is awake (a
#           reference kept past the wake); likewise.
#   mortal  the immortal threads may exit; likewise.
#
# One CPU in four now and then stalls for hundreds of steps. A plain
# run fails if an event the theorem is about never happened.
#
# Keep it in step with the Lean when a clause changes. From the root:
#   python3 threads/thread_wakers_sim.py [runs] [twice|stale|mortal]
import os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
LIFE = {'__file__': os.path.join(HERE, 'thread_life_sim.py'), '__name__': 'thread_life_sim'}
_text = open(LIFE['__file__']).read()
assert _text.rstrip().endswith('main()')
exec(compile(_text.rstrip()[:-len('main()')], LIFE['__file__'], 'exec'), LIFE)

PROG, phi, ev, step, Sys, Bad, need = (LIFE[x] for x in
                                       ('PROG', 'phi', 'ev', 'step', 'Sys', 'Bad', 'need'))
life_check, aimed, publishing = LIFE['check'], LIFE['aimed'], LIFE['publishing']
NCPU, NWORK, BLOCKED = LIFE['NCPU'], LIFE['NWORK'], LIFE['BLOCKED']
WORKERS = range(NCPU + 1, NCPU + NWORK + 1)
IMMORTAL = (NCPU + 1, NCPU + 2)

def allowed(s, k, v):
    """thread_life_step.lean's `Allowed`."""
    c = s.cpu[k]
    if phi(c.pc) == 23 and s.w('dead', (v if v < 8 else 0) + NCPU + 1) != 0:
        return 'a wake names zombie %d' % ((v if v < 8 else 0) + NCPU + 1)
    if c.pc == 46 and any(aimed(d, c.get('xt')) for d in s.cpu):
        return 'thread %d begins its exit with a wake aimed at it' % c.get('xt')
    return None

def ghost(s, tok, k, v):
    """The token's move at the step CPU k is about to take."""
    c = s.cpu[k]; p = c.pc
    if p == 242 and s.w('prevst', c.id) == 2 and s.w('prev', c.id) > NCPU:
        if s.w('prev', c.id) not in IMMORTAL:
            tok[s.w('prev', c.id)] = 0
    elif phi(p) == 23:
        if (v if v < 8 else 0) + NCPU + 1 not in IMMORTAL:
            tok[(v if v < 8 else 0) + NCPU + 1] = 2 + k
    elif phi(p) == 25:
        if c.get('t') not in IMMORTAL:
            tok[c.get('t')] = 1 if s.w('state', c.get('t')) == BLOCKED else 0
    elif p == 25:
        tok[c.get('rz')] = 0

def check(s, tok, k):
    for t in WORKERS:
        need(s.w('dead', t) <= 1, 'dead is not a flag', s, k)
        if t in IMMORTAL:
            need(s.w('dead', t) == 0, 'immortal thread %d has exited' % t, s, k)
            continue
        hands = [c.id for c in s.cpu if aimed(c, t)]
        if tok[t] >= 2:
            need(hands == [tok[t] - 2], 'token %d is in a hand that holds nothing' % t, s, k)
        else:
            need(hands == [], 'thread %d is in a hand without its token' % t, s, k)
        if tok[t] != 1:
            need(s.w('dead', t) == 0, 'thread %d has exited and its token is not its own' % t, s, k)
            need(s.w('state', t) == BLOCKED or any(publishing(s, c, t) for c in s.cpu),
                 'thread %d gave its token away and is neither being published nor BLOCKED' % t, s, k)

def one_run(seed, steps, mode):
    rng = random.Random(seed)
    s = Sys(NCPU)
    tok = {t: 0 for t in range(0, NCPU + NWORK + 2)}
    stats = dict(enrols=0, takes=0, wakes=0, early=0, exits=0, frees=0)
    stalled, until = -1, 0
    for i in range(steps):
        if i >= until:
            stalled = rng.randrange(NCPU) if rng.random() < 0.5 else -1
            until = i + rng.randrange(50, 600)
        k = rng.randrange(NCPU)
        if k == stalled:
            continue
        c = s.cpu[k]; p = c.pc
        ins = PROG[p] if p < len(PROG) else None
        v = rng.randrange(ev(c, ins[2])) if ins and ins[0] == '.choose' else 0
        if ins and ins[0] == '.choose' and ins[1] == 'ex' and mode != 'mortal' and \
                c.get('self') in IMMORTAL:
            v = 0                       # an immortal thread does not choose to exit
        if p == 46 and mode != 'mortal':
            assert c.get('xt') not in IMMORTAL
        if phi(p) == 23:
            # the wakers' discipline: the arrival names an enrolled thread
            ok = [x for x in range(NWORK) if tok[x + NCPU + 1] == 0 or x + NCPU + 1 in IMMORTAL]
            if mode == 'twice':
                ok += [x for x in range(NWORK) if tok[x + NCPU + 1] >= 2]
            if mode == 'stale':
                ok += [x for x in range(NWORK) if tok[x + NCPU + 1] == 1]
            if not ok:
                continue
            v = rng.choice(ok)
            stats['takes'] += 1
        bad = allowed(s, k, v)
        if bad:
            if mode == 'plain':
                raise Bad('%s (CPU %d at pc %d)' % (bad, k, p))
            return stats, bad
        if p == 242 and s.w('prevst', c.id) == 2 and s.w('prev', c.id) > NCPU: stats['enrols'] += 1
        if phi(p) == 25:
            if s.w('state', c.get('t')) == BLOCKED: stats['wakes'] += 1
            else: stats['early'] += 1
        if p == 46: stats['exits'] += 1
        if p == 25: stats['frees'] += 1
        ghost(s, tok, k, v)
        step(s, k, v)
        if mode == 'plain':
            life_check(s, k)
            check(s, tok, k)
    return stats, None

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 20
    mode = next((m for m in ('twice', 'stale', 'mortal') if m in sys.argv), 'plain')
    tot = dict(enrols=0, takes=0, wakes=0, early=0, exits=0, frees=0)
    hit = None
    for seed in range(runs):
        try:
            st, bad = one_run(seed, 200000, mode)
        except Bad as e:
            print('FAIL seed %d: %s' % (seed, e)); sys.exit(1)
        for x in tot: tot[x] += st[x]
        if bad and hit is None:
            hit = (seed, bad)
    print('%s: %d runs, %s' % (mode, runs, tot))
    if mode == 'plain':
        if min(tot.values()) == 0:
            print('FAIL: an event the theorem is about never happened'); sys.exit(1)
    else:
        if hit is None:
            print('FAIL: no run broke the lifetime discipline'); sys.exit(1)
        print('%s, seed %d: %s' % ((mode,) + hit))
    print('ok')

main()
