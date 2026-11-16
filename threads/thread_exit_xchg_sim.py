# Copyright 2026 Pebblebed Management Company, LLC.
# thread_exit's push as the wake list's exchange push, on executions
# (PLAN.md, X12a (iii); X11c's (4); threads/INVARIANTS.md, "The exit's
# push"). Not the tree's program: threads/thread_life.lean still has
# the compare-and-swap push, whose tries no constant bounds, and the
# lifetime family is proved over that text. This file runs the
# program thread_life.lean would have, its eight instructions at pcs
# 47 to 54 replaced in memory, under threads/thread_life_sim.py's
# semantics and checks, to say before any Lean is written that the
# remedy is sound and what its invariant must be.
#
# The push:
#     xold = xchg(thread_zombies, xt);       47  cannot lose
#     xt->reap_next = xold;                  48  the link, stored after
# and six assignments of a ghost (49 to 54) so that no later pc moves:
# the lifetime family names pcs, and thread_life.c would gain the two
# lines and lose the loop.
#
# What changes in the invariant. A thread is on the list from its
# exchange, and for one instruction its link is not yet stored: the
# list is a chain through `link`, the word, or for a thread whose
# pusher stands at 48 the head that pusher exchanged out (the wake
# list's `linkTo`, scheduler/wakelist.lean). Several pushers can stand
# there at once, and the reaper can take the whole list while they do.
# Checked after every step, beside thread_life_sim.py's clauses read
# over that chain:
#   - a thread at 48 is listed, is in no other pusher's hand, and is
#     not published BLOCKED (it is still running: its switch is ahead);
#   - the reaper reads a link (pcs 23, 24) only of a thread that is not
#     at 48: it reads a zombie's link only having seen it BLOCKED, so
#     it never follows a link that is not yet stored, and needs no
#     wait for one (the wake list's drain does; this reader has the
#     state to go by);
#   - the theorem at the recycle, as before.
# The run fails if no exchange or take ever met a link still pending:
# the window must have been open when something looked.
#
#   - no zombie is lost: a thread that has exited and is not yet
#     recycled is before its exchange (47), on a list, or in the
#     reaper's hand at thread_free (25).
# The run fails if no exchange or take ever met a link still pending:
# the window must have been open when something looked.
#
# Three wrong programs, each of which must fail (X12d):
#   noblocked  the reaper unlinks a zombie without testing the state
#              it read: it follows a link not yet stored
#   nolink     the exchange alone, the link never stored
#   linkfirst  the old order with the exchange for the compare-and-
#              swap: the head read, the link stored, then the
#              exchange, so a push or a take between loses threads
#
# An exit's push is then two instructions with no loop:
# EXIT_LOSSES_MAX = 0 by the program's text. From the root:
#   python3 threads/thread_exit_xchg_sim.py [runs] [mut]
import os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import thread_life_sim as T

OLD = [('.load', 'xold', ('Ref.scalar', 'zombies')),
       ('.store', ('Ref.at', 'reap_next', ('.var', 'xt')), ('.var', 'xold')),
       ('.cas', 'xseen', ('Ref.scalar', 'zombies'), ('.var', 'xold'), ('.var', 'xt'))]
assert [T.PROG[p] for p in (47, 48, 49)] == OLD, 'thread_life.lean\'s push is not where this file expects it'
assert T.PROG[55][:2] == ('.assign', 'st'), T.PROG[55]
GHOST = ('.assign', 'xseen', ('.var', 'xold'))
T.PROG[47] = ('.xchg', 'xold', ('Ref.scalar', 'zombies'), ('.var', 'xt'))
T.PROG[48] = ('.store', ('Ref.at', 'reap_next', ('.var', 'xt')), ('.var', 'xold'))
for p in range(49, 55):
    T.PROG[p] = GHOST

MUT = sys.argv[2] if len(sys.argv) > 2 else ''
if MUT == 'noblocked':
    assert T.PROG[22][0] == '.br' and T.PROG[22][1][1] == ('.var', 'rseen')
    T.PROG[22] = ('.label', 'mut')
elif MUT == 'nolink':
    T.PROG[48] = ('.label', 'mut')
elif MUT == 'linkfirst':
    T.PROG[47], T.PROG[48] = OLD[0], OLD[1]
    T.PROG[49] = ('.xchg', 'xseen', ('Ref.scalar', 'zombies'), ('.var', 'xt'))
elif MUT:
    raise SystemExit('unknown mutation ' + MUT)

def linking(c):                     # published, its link not yet stored
    return c.pc == 48 and MUT != 'linkfirst'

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

# before the exchange that publishes the thread
T.prepush = lambda c: c.pc == 47 or (MUT == 'linkfirst' and c.pc in (48, 49))
T.chain = chain
base_check = T.check

def check(s, k):
    base_check(s, k)
    cpus = s.cpu
    lz = chain(s, s.w('zombies')); lp = chain(s, s.w('reaping'))
    lq = []
    for c in cpus:
        if c.pc == 17: lq = chain(s, c.get('rz'))
    allm = lz + lp + lq
    for c in cpus:
        if linking(c):
            t = c.get('xt')
            T.need(t in allm, 'a thread past its exchange is not listed', s, k)
            T.need(s.w('state', t) != T.BLOCKED, 'a thread storing its link is published BLOCKED', s, k)
            T.need(sum(1 for d in cpus if linking(d) and d.get('xt') == t) == 1, 'two pushers of one thread', s, k)
        if 49 <= c.pc <= 54 and MUT != 'linkfirst':
            T.need(s.w('reap_next', c.get('xt')) == c.get('xold'), 'the link is not the head exchanged out', s, k)
        if c.pc in (23, 24):
            T.need(not any(linking(d) and d.get('xt') == c.get('rz') for d in cpus),
                   'the reaper reads the link of a thread still storing it', s, k)
    for t in range(T.NCPU + 1, T.NCPU + T.NWORK + 1):
        if s.w('dead', t) == 1 and t not in allm:
            T.need(any((T.prepush(c) and c.get('xt') == t) or (c.pc == 25 and c.get('rz') == t) for c in cpus),
                   'zombie %d is lost: on no list, in no hand' % t, s, k)
T.check = check

base_step = T.step
MET = dict(pushes=0, takes=0)
def step(s, k, v):
    p = s.cpu[k].pc
    if any(linking(d) for i, d in enumerate(s.cpu) if i != k):
        if p == 47: MET['pushes'] += 1
        if p == 16: MET['takes'] += 1
    base_step(s, k, v)
T.step = step

assert T.PROG[16][0] == '.xchg' and T.PROG[16][2] == ('Ref.scalar', 'zombies'), T.PROG[16]

def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    tot = dict(exits=0, frees=0, waits=0, switches=0)
    for seed in range(runs):
        try:
            st, bad = T.one_run(seed, 200000, False)
        except T.Bad as e:
            if MUT:
                print('mutation %s refused, seed %d: %s' % (MUT, seed, e)); sys.exit(0)
            print('FAIL seed %d: %s' % (seed, e)); sys.exit(1)
        for x in tot: tot[x] += st[x]
    if MUT:
        print('FAIL: mutation %s passed %d runs' % (MUT, runs)); sys.exit(1)
    print('exchange push: %d runs, %s' % (runs, tot))
    print('with a link still pending: %d other pushes, %d takes by the reaper' % (MET['pushes'], MET['takes']))
    if min(tot['exits'], tot['frees'], tot['waits'], MET['pushes'], MET['takes']) == 0:
        print('FAIL: an event the checks are about never happened'); sys.exit(1)
    print('ok')

if __name__ == '__main__':
    main()
