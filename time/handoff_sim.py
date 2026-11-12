#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
# The stub-to-thread handoff on every execution (time/handoff.lean;
# HACKING.md: check a statement on a simulator before proving it).
#
# The machine is handoff.lean's with one thing its first form left
# out: the handler may block (an interrupt thread's handler takes an
# adaptive lock, devices/tty/tty.c), and is woken by the lock's
# release, not by the stub. The state space is finite (counters
# aside), so this explores all of it.
#
#   handoff_sim.py old   the protocol before 2026-11-12: the stub wakes
#                        whatever is BLOCKED. Expected: FOUND, a post
#                        wakes a thread blocked inside its handler.
#   handoff_sim.py       the protocol as it is: the loop sets `waiting`
#                        under its mask before it blocks and clears it
#                        after; the stub wakes only a waiter. Expected:
#                        every check holds.
import sys
from collections import deque

OLD = len(sys.argv) > 1 and sys.argv[1] == 'old'
if OLD:
    PROG = ['xchg', ('brNotX', 5), 'handle', 'xchg', ('jmp', 1), 'mask', 'load', ('brY', 9),
            'block', 'unmask', ('jmp', 0)]
else:
    PROG = ['xchg', ('brNotX', 5), 'handle', 'xchg', ('jmp', 1), 'mask', 'load', ('brY', 11),
            'setWait', 'block', 'clearWait', 'unmask', ('jmp', 0)]

# state: (pc, x, y, flag, waiting, masked, st, inH); st in R(unning) N(runnable) B(locked)
INIT = (0, 0, 0, 0, 0, 0, 'R', 0)

class Bad(Exception): pass

def steps(m):
    pc, x, y, flag, waiting, masked, st, inH = m
    out = []
    if st == 'R':
        i = PROG[pc]
        if i == 'xchg': out.append(('thread', (pc + 1, flag, y, 0, waiting, masked, st, inH)))
        elif i == 'handle':
            out.append(('thread', (pc + 1, x, y, flag, waiting, masked, st, inH)))
            out.append(('hblock', (pc, x, y, flag, waiting, masked, 'B', 1)))   # blocks inside
        elif i == 'mask': out.append(('thread', (pc + 1, x, y, flag, waiting, 1, st, inH)))
        elif i == 'load': out.append(('thread', (pc + 1, x, flag, flag, waiting, masked, st, inH)))
        elif i == 'setWait': out.append(('thread', (pc + 1, x, y, flag, 1, masked, st, inH)))
        elif i == 'clearWait': out.append(('thread', (pc + 1, x, y, flag, 0, masked, st, inH)))
        elif i == 'block': out.append(('thread', (pc + 1, x, y, flag, waiting, masked, 'B', inH)))
        elif i == 'unmask': out.append(('thread', (pc + 1, x, y, flag, waiting, 0, st, inH)))
        elif i[0] == 'brNotX': out.append(('thread', (pc + 1 if x else i[1], x, y, flag, waiting, masked, st, inH)))
        elif i[0] == 'brY': out.append(('thread', (i[1] if y else pc + 1, x, y, flag, waiting, masked, st, inH)))
        elif i[0] == 'jmp': out.append(('thread', (i[1], x, y, flag, waiting, masked, st, inH)))
        if not masked: out.append(('preempt', (pc, x, y, flag, waiting, masked, 'N', inH)))
    if st == 'N': out.append(('resume', (pc, x, y, flag, waiting, masked, 'R', inH)))
    if st == 'B' and inH: out.append(('hwake', (pc, x, y, flag, waiting, masked, 'N', 0)))
    if st != 'R' or not masked:
        wake = st == 'B' and (OLD or waiting)
        if wake and inH:
            raise Bad(f'a post wakes the thread blocked inside its handler: {m}')
        out.append(('stub', (pc, x, y, 1, waiting, masked, 'N' if wake else st, inH)))
    return out

def check(m):
    pc, x, y, flag, waiting, masked, st, inH = m
    if st == 'B' and not inH and flag:
        raise Bad(f'blocked in the loop with a post pending: {m}')
    if PROG[pc] == 'block' and st == 'R' and (flag or not masked):
        raise Bad(f'about to block with the flag set or unmasked: {m}')
    if st == 'B' and not inH and not OLD and not waiting:
        raise Bad(f'blocked in the loop and not marked waiting: a post would not wake it: {m}')
    if waiting and inH:
        raise Bad(f'marked waiting inside the handler: {m}')

def main():
    seen = {INIT}; q = deque([INIT]); kinds = set()
    try:
        while q:
            m = q.popleft(); check(m)
            for kind, m2 in steps(m):
                kinds.add(kind)
                if m2 not in seen: seen.add(m2); q.append(m2)
    except Bad as e:
        print(f'FOUND ({"old" if OLD else "new"} protocol, {len(seen)} states seen): {e}')
        sys.exit(1 if not OLD else 0)
    for k in ('thread', 'stub', 'resume', 'preempt', 'hblock', 'hwake'):
        if k not in kinds: raise SystemExit(f'no step of kind {k}: the checks are about nothing')
    if OLD: raise SystemExit('the old protocol passed: the simulator does not see the fault')
    print(f'{len(seen)} states, every one checked: a post wakes only a thread waiting in the loop; '
          'no block with a post pending')

if __name__ == '__main__':
    main()
