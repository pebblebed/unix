#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""vm/space_token_sim.py

The switch, token, eviction and leave rounds of vm/space.lean's test
program on executions, an instruction a step, before the proof
(PLAN.md, v7c2; HACKING.md, "Try the statement on executions"). The
map, the batch and the protection are not here: they write no word
these rounds read. What is here: the lend of a space's thread by its
owner (`own[S]` from 0 to a CPU, plus one), the attach and detach of
the CPU it was lent to, the switch's three exchanges, the eviction
(the owner takes the thread for ever, pushes `owe` to every CPU whose
`cr3` names the space, waits), the leave round, the destroy.

Checked at every state: the clauses vm/space.lean's invariant gains
(`hold`, `tHold`, `ev`, `wt`, `oweVal`, `cr3Lt`), that a join's target
exists, and at the destroy that no CPU has the space loaded or is
joining it, which is vm/tlb.lean's `destroy`'s precondition.

    python3 -B vm/space_token_sim.py [runs] [steps] [seed]

MAX is the model's MAX_CPUS made small, and the CPUs run past it. (The
attach's guard, a CPU below MAX_CPUS, is not needed on executions: a
thread is lent only to a CPU below it. The proof keeps the guard, which
makes that a fact of one CPU.) `mutant` turns one piece off, with the
clause checks off too, and expects the destroy itself to fail: no
token taken, no push, no wait, a handler that does not leave.

    python3 -B vm/space_token_sim.py mutant
"""
import random
import sys

MAX = 3


class Fail(Exception):
    pass


class Sim:
    def __init__(self, n, rng, mutant=None):
        self.n, self.rng, self.mut = n, rng, mutant
        self.cr3 = [0] * (n + MAX)
        self.joined = [0] * (n + MAX)
        self.own = {}
        self.owe = {}
        # a CPU: pc is a label, l its locals
        self.c = [dict(pc='top', T=0, att=0, dead=0, born=0, S=i + 1, t=0,
                       y=0, d=0, o=0, X=0, h=0, q=0, arg=0, cur=0, to=0,
                       ret='') for i in range(n)]

    def ow(self, x):
        return self.own.get(x, 0)

    def ov(self, q, t):
        return self.owe.get((q, t), 0)

    def live(self, X):
        return 1 <= X <= self.n and self.c[X - 1]['born'] and not self.c[X - 1]['dead']

    def step(self, i):
        c, r = self.c[i], self.rng
        pc = c['pc']
        if pc == 'halt':
            return
        if pc == 'top':
            if not c['born']:
                c['born'] = 1
                return
            op = r.randrange(2, 9)
            if op == 2:
                c['T'] = c['att']; c['pc'] = 'sw0'; c['ret'] = 'top'
            elif op == 3:
                c['T'] = 0; c['pc'] = 'sw0'; c['ret'] = 'top'
            elif op == 4:
                if c['T'] == 0 and c['att'] == 0:
                    c['pc'] = 'take'
            elif op == 5:
                c['to'] = r.randrange(MAX); c['pc'] = 'lend'
            elif op == 6:
                if c['att'] == 0 and i < MAX:
                    c['X'] = r.randrange(MAX + self.n) + 1; c['pc'] = 'att0'
            elif op == 7:
                if c['att'] != 0:
                    c['h'] = c['att']; c['pc'] = 'det1'
            elif op == 8:
                if i < MAX:
                    c['q'] = r.randrange(self.n); c['pc'] = 'lv0'
        elif pc == 'sw0':      # the join
            if c['T'] != self.cr3[i] and not (c['T'] == 0 or self.live(c['T'])):
                raise Fail(f"cpu {i} joins {c['T']}, which does not exist")
            self.joined[i] = c['T'] + 1; c['pc'] = 'sw1'
        elif pc == 'sw1':      # the load
            self.cr3[i] = c['T']; c['pc'] = 'sw2'
        elif pc == 'sw2':
            self.joined[i] = 0; c['pc'] = c['ret']
        elif pc == 'take':
            c['o'] = self.ow(c['S'])
            if c['o'] == 0:
                self.own[c['S']] = i + 1
                c['t'] = 0; c['pc'] = 'rd'
            else:
                c['pc'] = 'top'
            if self.mut == 'notoken':
                c['t'] = 0; c['pc'] = 'rd'
        elif pc == 'rd':
            if c['t'] < MAX:
                c['y'] = self.cr3[c['t']]; c['pc'] = 'push'
            else:
                c['t'] = 0; c['pc'] = 'wt'
        elif pc == 'push':
            if c['y'] == c['S'] and self.mut != 'nopush':
                self.owe[(i, c['t'])] = c['S']
            c['t'] += 1; c['pc'] = 'rd'
        elif pc == 'wt':
            if c['t'] < MAX:
                c['d'] = self.ov(i, c['t'])
                if c['d'] == 0 or self.mut == 'nowait':
                    c['t'] += 1
            else:
                c['pc'] = 'des'
        elif pc == 'des':      # the half's free: tlb.lean's destroy
            S = c['S']
            for d in range(self.n):
                if self.cr3[d] == S or self.joined[d] == S + 1:
                    raise Fail(f"destroy of {S}: cpu {d} cr3 {self.cr3[d]} joined {self.joined[d]}")
            c['dead'] = 1; c['pc'] = 'halt'
        elif pc == 'lend':
            if self.ow(c['S']) == 0:
                self.own[c['S']] = c['to'] + 1
            c['pc'] = 'top'
        elif pc == 'att0':
            c['o'] = self.ow(c['X']); c['pc'] = 'att1'
        elif pc == 'att1':
            if c['o'] == i + 1:
                c['att'] = c['X']
            c['pc'] = 'top'
        elif pc == 'det1':
            c['att'] = 0; c['pc'] = 'det2'
        elif pc == 'det2':
            self.own[c['h']] = 0; c['pc'] = 'top'
        elif pc == 'lv0':
            c['arg'] = self.ov(c['q'], i)
            c['pc'] = 'lv1' if c['arg'] != 0 else 'top'
        elif pc == 'lv1':
            c['cur'] = self.cr3[i]; c['pc'] = 'lv2'
        elif pc == 'lv2':
            if c['cur'] == c['arg'] and self.mut != 'noleave':
                c['T'] = 0; c['pc'] = 'sw0'; c['ret'] = 'lv3'
            else:
                c['pc'] = 'lv3'
        elif pc == 'lv3':
            self.owe[(c['q'], i)] = 0; c['pc'] = 'top'

    def rdF(self, c):
        return {'take': 0, 'rd': c['t'],
                'push': c['t'] if c['y'] == c['S'] else c['t'] + 1}.get(c['pc'], MAX)

    def check(self):
        n = self.n
        for i, c in enumerate(self.c):
            pc = c['pc']
            if c['att'] != 0 and not (self.ow(c['att']) == i + 1 and i < MAX):
                raise Fail(f"hold: cpu {i} att {c['att']} own {self.ow(c['att'])}")
            if pc in ('sw0', 'sw1', 'sw2') and c['T'] != 0 and self.ow(c['T']) != i + 1:
                raise Fail(f"tHold: cpu {i} T {c['T']}")
            if self.cr3[i] != 0 and i >= MAX:
                raise Fail(f"cr3Lt: cpu {i}")
            if pc not in ('sw0', 'sw1') and c['T'] != self.cr3[i]:
                raise Fail(f"tCr3: cpu {i}")
            if pc == 'lv3' and self.cr3[i] == c['arg']:
                raise Fail(f"postL: cpu {i}")
            ev = pc in ('rd', 'push', 'wt', 'des')
            if (ev or c['dead']) and self.ow(c['S']) != i + 1:
                raise Fail(f"ownD: cpu {i}")
            if ev:
                for d in range(n):
                    if self.cr3[d] == c['S'] and not (self.rdF(c) <= d or self.ov(i, d) == c['S']):
                        raise Fail(f"ev: evictor {i} at {pc} t {c['t']}, cpu {d}")
            if pc in ('wt', 'des'):
                wf = c['t'] if pc == 'wt' else MAX
                for d in range(min(wf, MAX)):
                    if self.ov(i, d) != 0:
                        raise Fail(f"wt: evictor {i}, cpu {d}")
        for (q, t), val in self.owe.items():
            if val not in (0, q + 1):
                raise Fail(f"oweVal: {q} {t} {val}")


def run(n, steps, rng, mutant=None):
    s = Sim(n, rng, mutant)
    for _ in range(steps):
        s.step(rng.randrange(n))
        if mutant is None:  # a mutant must reach the destroy's failure
            s.check()
    return sum(c['dead'] for c in s.c)


def main():
    a = sys.argv[1:]
    if a and a[0] == 'mutant':
        bad = 0
        for m in ('notoken', 'nopush', 'nowait', 'noleave'):
            hit = None
            for seed in range(4000):
                try:
                    run(3, 400, random.Random(seed), m)
                except Fail as e:
                    hit = (seed, str(e))
                    break
            print(f"mutant {m}: {'fails, seed %d: %s' % hit if hit else 'NOT CAUGHT'}")
            bad += hit is None
        sys.exit(1 if bad else 0)
    runs = int(a[0]) if a else 20000
    steps = int(a[1]) if len(a) > 1 else 400
    seed = int(a[2]) if len(a) > 2 else 1
    dead = 0
    for k in range(runs):
        rng = random.Random(seed * 1000003 + k)
        dead += run(rng.choice((2, 3, 4, 5)), steps, rng)
    print(f"PASS: {runs} runs of {steps} steps, {dead} spaces destroyed")


if __name__ == '__main__':
    try:
        main()
    except Fail as e:
        print("FAIL:", e)
        sys.exit(1)
