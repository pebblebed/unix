#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""proc/mm_ref_sim.py

The mm's reference count on executions (PLAN.md, m6 and p7;
proc/INVARIANTS.md, "One mm a space"). proc/mm.c is trusted C and
its count is argued by reading; this is the argument run.

Who takes a reference, who puts one, what frees (proc/mm.c):
  mm_new    exec, and init's making: a fresh mm with one reference,
            its space's one reference the mm's;
  mm_fork   clone without CLONE_VM: a copy with one reference;
  mm_get    clone with CLONE_VM and without CLONE_THREAD: one more
            on the caller's group's mm. A thread of the caller's own
            group (CLONE_THREAD) takes none: the group holds one;
  mm_put    the last thread out of a group, of the reference its
            section of proc_lock took off the group (p->mm cleared);
            exec's one remaining thread, of the group's old mm after
            the new one is the group's; a clone that failed after
            its mm_get or mm_fork. The put that takes the count to
            zero puts the space and frees the record.

The invariant, checked after every step:
  count   for every mm not freed, refs is the number of groups whose
          mm it is plus the references in a hand: taken by a clone
          and not yet a group's, or taken off a group by its exit or
          its exec and not yet put;
  once    an mm is freed once, at refs 0, and its space put once,
          then; a freed mm is no group's and in no hand;
  held    a thread inside a memory call holds or waits for the lock
          of an mm that is not freed, and that mm is its group's;
  space   a live mm's space is live and has exactly one reference.
At the end, every thread out: every mm and every space is freed.

The program: threads on CPUs; a thread at random makes a memory call
(read the group's mm under no lock, take its lock, a few steps,
release), clones a thread of its group, clones a group that shares
its mm, forks, execs, or exits. A clone may fail after it has its
reference. exec first has the group's other threads leave
(proc_exec_sole_thread), each at the end of the call it is in.

    python3 -B proc/mm_ref_sim.py [runs] [steps] [seed]

`mutant` turns one piece off and expects a failure from each:
  noget     CLONE_VM shares the mm and takes no reference
  threadget a thread of the group takes a reference nobody puts
  noput     exec does not put the group's old mm
  failput   a failed clone keeps the reference it took
  early     any thread's exit puts the mm, not the last's
  nosole    exec does not wait for the group's other threads

    python3 -B proc/mm_ref_sim.py mutant
"""
import random
import sys

NTHREADS = 12


class Fail(Exception):
    pass


class Mm:
    def __init__(self, sim):
        self.refs = 1
        self.freed = False
        self.lock = None
        self.space = sim.new_space()


class Group:
    def __init__(self, mm):
        self.mm = mm
        self.nthreads = 0
        self.leaving = False            # exec has told its other threads to go


class Sim:
    def __init__(self, rng, mutant=None):
        self.rng, self.mut = rng, mutant
        self.spaces = []                # refs, or None once destroyed
        self.mms = []
        self.groups = []
        self.hand = []                  # references held by no group
        self.threads = []               # [group, generator or None]
        m = Mm(self)
        self.mms.append(m)
        g = Group(m)
        self.groups.append(g)
        self.spawn(g)

    def new_space(self):
        self.spaces.append(1)
        return len(self.spaces) - 1

    def spawn(self, g):
        g.nthreads += 1
        self.threads.append([g, None])

    # --- proc/mm.c ---
    def mm_get(self, m):
        if m.freed:
            raise Fail('mm_get of a freed mm')
        m.refs += 1
        self.hand.append(m)

    def mm_put(self, m):
        if m.freed:
            raise Fail('mm_put of a freed mm')
        self.hand.remove(m)
        m.refs -= 1
        if m.refs == 0:
            if self.spaces[m.space] != 1:
                raise Fail("the space's count is not one at its mm's last put")
            self.spaces[m.space] = None
            m.freed = True

    def mm_fresh(self):
        m = Mm(self)
        self.mms.append(m)
        self.hand.append(m)
        return m

    def give(self, m, g):
        """A reference in hand becomes g's."""
        self.hand.remove(m)
        g.mm = m

    # --- a thread's operations ---
    def op_call(self, t):
        g = t[0]
        m = g.mm                        # read under no lock
        yield
        while m.lock is not None:
            if m.freed:
                raise Fail('a thread waits for the lock of a freed mm')
            yield
        if m.freed:
            raise Fail('a thread takes the lock of a freed mm')
        m.lock = t
        for _ in range(self.rng.randrange(1, 4)):
            yield
            if m.freed:
                raise Fail('an mm is freed under its lock')
            if g.mm is not m:
                raise Fail("a call's mm is no longer its group's")
        m.lock = None

    def op_clone(self, t, kind):
        g = t[0]
        if len(self.threads) >= NTHREADS:
            return
        if kind == 'thread':
            if self.mut == 'threadget':
                self.mm_get(g.mm)
                self.hand.remove(g.mm)
            yield
            if not g.leaving:
                self.spawn(g)           # listed under proc_lock, by a live thread of g
            return
        if kind == 'vm':
            m = g.mm
            if self.mut == 'noget':
                self.hand.append(m)
            else:
                self.mm_get(m)
        else:
            yield                       # mm_fork: a section of the source's lock
            m = self.mm_fresh()
        yield
        if self.rng.random() < 0.15:    # a later ENOMEM: all-or-nothing
            if self.mut == 'failput':
                self.hand.remove(m)
            else:
                self.mm_put(m)
            return
        child = Group(None)
        self.give(m, child)
        self.groups.append(child)
        self.spawn(child)

    def op_exec(self, t):
        g = t[0]
        m = self.mm_fresh()             # before the point of no return
        yield
        if g.leaving:                   # another thread's exec got there first
            self.mm_put(m)
            return
        g.leaving = True
        if self.mut != 'nosole':
            while g.nthreads > 1:       # proc_exec_sole_thread
                yield
        old = g.mm
        self.hand.append(old)
        self.give(m, g)
        g.leaving = False
        yield
        if self.mut != 'noput':
            self.mm_put(old)

    def exit_thread(self, t):
        g = t[0]
        g.nthreads -= 1                 # under proc_lock
        last = g.nthreads == 0
        m = None
        if last or self.mut == 'early':
            m = g.mm
            if last:
                g.mm = None
            self.hand.append(m)
        self.threads.remove(t)
        if m is not None:
            self.mm_put(m)              # after the section

    def step(self):
        if not self.threads:
            return
        t = self.rng.choice(self.threads)
        g = t[0]
        if t[1] is None:
            if g.leaving and not self.execing(t):
                self.exit_thread(t)     # at its next return to ring 3
                self.check()
                return
            r = self.rng.random()
            if r < 0.45:
                t[1] = self.op_call(t)
            elif r < 0.6:
                t[1] = self.op_clone(t, 'thread')
            elif r < 0.72:
                t[1] = self.op_clone(t, 'vm')
            elif r < 0.82:
                t[1] = self.op_clone(t, 'fork')
            elif r < 0.9:
                t[1] = self.op_exec(t)
            else:
                self.exit_thread(t)
                self.check()
                return
        try:
            next(t[1])
        except StopIteration:
            t[1] = None
        self.check()

    def execing(self, t):
        return t[1] is not None and t[1].gi_code is Sim.op_exec.__code__

    def check(self):
        for m in self.mms:
            holders = sum(1 for g in self.groups if g.mm is m) + self.hand.count(m)
            if m.freed:
                if holders:
                    raise Fail('a freed mm is a group\'s or in a hand')
                continue
            if m.refs != holders:
                raise Fail('an mm\'s count is %d with %d holders' % (m.refs, holders))
            if self.spaces[m.space] != 1:
                raise Fail("a live mm's space is not live with one reference")

    def finish(self):
        for _ in range(100000):
            if not self.threads:
                break
            t = self.rng.choice(self.threads)
            if t[1] is None:
                self.exit_thread(t)
            else:
                try:
                    next(t[1])
                except StopIteration:
                    t[1] = None
            self.check()
        else:
            raise Fail('the threads do not end')
        if any(not m.freed for m in self.mms):
            raise Fail('an mm is left with every thread out')
        if any(s is not None for s in self.spaces):
            raise Fail('a space is left with every thread out')


def run(runs, steps, seed, mutant=None):
    """The first failure's text, or None."""
    for r in range(runs):
        s = Sim(random.Random(seed * 1000003 + r), mutant)
        try:
            for _ in range(steps):
                s.step()
            s.finish()
        except Fail as e:
            return 'run %d: %s' % (r, e)
    return None


def main():
    if len(sys.argv) > 1 and sys.argv[1] == 'mutant':
        bad = 0
        for m in ['noget', 'threadget', 'noput', 'failput', 'early', 'nosole']:
            got = run(4000, 300, 1, m)
            print('mutant %-9s %s' % (m, got if got else 'NOT CAUGHT'))
            bad += got is None
        sys.exit(1 if bad else 0)
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    got = run(runs, steps, seed)
    if got:
        print('FAIL', got)
        sys.exit(1)
    print('PASS %d runs of %d steps' % (runs, steps))


if __name__ == '__main__':
    main()
