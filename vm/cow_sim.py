#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""Copy-on-write on executions (vm/INVARIANTS.md, "Copy-on-write").

vm/space.c's three trusted steps, fork's page, the write fault and the
unmap, over memory_management/page_alloc/share.lean's count, run by
threads of several spaces under random interleavings with stalls. A
step is one instruction of a lock section or of the count's protocol
(frame_sole is two loads, frame_drop an add, a load and the last
holder's add and free), so other spaces' drops fall between a fault's
two reads. Each thread has a TLB: a translation it filled stays until
a shootdown of its space takes it, and a write goes through a cached
writable pair without looking at the entry.

Checked after every step, the statements the emitted program is to
prove (PLAN.md, item 9):

  writable_single   a frame mapped writable is mapped by one space
  count_mappings    1 + shared - dropped of a live frame is its
                    mappings and the references in flight (a fork's
                    between share and map, a fault's or an unmap's
                    between its shootdown and its drop)
  mapped_live       no frame is free while mapped or cached
  private           what a space reads at a page is what it, or the
                    space it was forked from before the fork, last
                    wrote there: no write crosses spaces, a stale
                    writable pair included
  fault_private     a write fault on a shared frame ends with the
                    space holding another frame with the same bytes

The run fails if it counts no copy, no sole-holder widening, no free
or no fork. `--mutate NAME` breaks the protocol one way, and the run
must then fail a check: noflush (fork's narrowing without its
shootdown), sharefirst (the reference taken and the child mapped
before the narrowing), solestale (frame_sole reading shared before
dropped), nodrop-order (the fault dropping the old frame before its
shootdown), nocow (fork leaves the parent's page writable).
"""
import random
import sys

R, W, COW = 0, 1, 8
NFRAMES = 24
NVA = 4
MAXSPACES = 4
THREADS_PER_SPACE = 2


class Fail(Exception):
    pass


class Sim:
    def __init__(self, seed, mutate=None):
        self.r = random.Random(seed)
        self.mut = mutate
        self.shared = [0] * NFRAMES
        self.dropped = [0] * NFRAMES
        self.live = [False] * NFRAMES
        self.data = [0] * NFRAMES
        self.spaces = {}          # id -> {'pt': {va: [frame, code]}, 'lock': tid or None, 'expect': {va: v}}
        self.threads = {}         # tid -> {'S': id, 'pc': generator, 'tlb': {va: (frame, writable)}, 'hold': [frames]}
        self.nspace = 0
        self.ntid = 0
        self.nval = 100
        self.dying = 0
        self.stats = dict(copy=0, sole=0, free=0, fork=0, stalewrite=0, spurious=0)
        s = self.new_space()
        for _ in range(THREADS_PER_SPACE):
            self.new_thread(s)

    # --- frames and the count (share.lean) ---
    def alloc(self):
        free = [f for f in range(1, NFRAMES) if not self.live[f]]
        if not free:
            return 0
        f = self.r.choice(free)
        if self.shared[f] != self.dropped[f]:
            raise Fail("free_equal")
        self.live[f] = True
        return f

    def drop(self, t, f):
        """frame_drop, a step at a time; `f` is in t's hold until the count moves."""
        d = self.dropped[f]
        self.dropped[f] += 1
        t['hold'].remove(f)
        yield
        s = self.shared[f]
        yield
        if s == d:
            self.shared[f] += 1
            t['hold'].append(f)          # the last holder, about to free
            yield
            t['hold'].remove(f)
            self.live[f] = False
            self.stats['free'] += 1
            yield

    def sole(self, f):
        """frame_sole: two loads; yields between them."""
        if self.mut == 'solestale':
            s = self.shared[f]
            yield None
            d = self.dropped[f]
        else:
            d = self.dropped[f]
            yield None
            s = self.shared[f]
        yield s == d

    # --- spaces ---
    def new_space(self):
        self.nspace += 1
        self.spaces[self.nspace] = {'pt': {}, 'lock': None, 'expect': {}}
        return self.nspace

    def new_thread(self, S):
        self.ntid += 1
        t = {'S': S, 'tlb': {}, 'hold': [], 'tid': self.ntid, 'stall': 0}
        t['pc'] = self.body(t)
        self.threads[self.ntid] = t
        return t

    def lock(self, t):
        sp = self.spaces[t['S']]
        while sp['lock'] is not None:
            yield
        sp['lock'] = t['tid']

    def unlock(self, t):
        self.spaces[t['S']]['lock'] = None

    def shoot(self, S, va):
        for u in self.threads.values():
            if u['S'] == S:
                u['tlb'].pop(va, None)

    def fill(self, t, va):
        ent = self.spaces[t['S']]['pt'].get(va)
        if ent is None:
            return None
        t['tlb'][va] = (ent[0], ent[1] == W)
        return t['tlb'][va]

    # --- what a thread does ---
    def body(self, t):
        r = self.r
        while True:
            S = t['S']
            sp = self.spaces[S]
            op = r.randrange(10)
            va = r.randrange(NVA)
            if op <= 1:                                  # map a fresh page
                yield from self.lock(t)
                if va not in sp['pt']:
                    f = self.alloc()
                    if f:
                        self.nval += 1
                        self.data[f] = self.nval
                        sp['pt'][va] = [f, r.choice([W, W, R])]
                        sp['expect'][va] = self.nval
                self.unlock(t)
                yield
            elif op <= 4:                                # write
                pair = t['tlb'].get(va)
                if pair is None:
                    self.fill(t, va)
                    yield
                    pair = t['tlb'].get(va)              # a shootdown may have taken it: the walk and
                                                         # the access are one instruction, so look again
                if pair is not None and pair[1]:
                    ent = sp['pt'].get(va)
                    if ent is None or ent[0] != pair[0] or ent[1] != W:
                        self.stats['stalewrite'] += 1
                    self.nval += 1
                    self.data[pair[0]] = self.nval       # through the pair, whatever the entry says now
                    if va in sp['expect'] and ent is not None and ent[0] == pair[0]:
                        sp['expect'][va] = self.nval
                    elif ent is None or ent[0] != pair[0]:
                        pass                             # the page was unmapped or replaced under the pair
                    yield
                elif pair is not None or va in sp['pt']:
                    t['tlb'].pop(va, None)               # the fault drops the faulting pair
                    yield from self.fault(t, va)
            elif op <= 6:                                # read
                pair = t['tlb'].get(va) or self.fill(t, va)
                yield
            elif op == 7:                                # unmap
                yield from self.lock(t)
                ent = sp['pt'].pop(va, None)
                sp['expect'].pop(va, None)
                if ent is not None:
                    t['hold'].append(ent[0])
                    yield
                    self.shoot(S, va)
                self.unlock(t)
                yield
                if ent is not None:
                    yield from self.drop(t, ent[0])
            elif op == 8:                                # fork
                if len(self.spaces) < MAXSPACES:
                    yield from self.fork(t)
            else:                                        # the space's threads exit; the last destroys it
                if len(self.spaces) - self.dying > 1 and r.random() < 0.3:
                    mine = [u for u in self.threads.values() if u['S'] == S]
                    if len(mine) == 1 and sp['lock'] is None:
                        self.dying += 1
                        for v, ent in sorted(sp['pt'].items()):
                            t['hold'].append(ent[0])
                        frames = [ent[0] for _, ent in sorted(sp['pt'].items())]
                        sp['pt'].clear()
                        sp['expect'].clear()
                        t['tlb'].clear()
                        yield
                        for f in frames:
                            yield from self.drop(t, f)
                        del self.spaces[S]
                        del self.threads[t['tid']]
                        self.dying -= 1
                        return
                    elif len(mine) > 1 and not t['hold']:
                        del self.threads[t['tid']]
                        return
                yield

    def fork(self, t):
        S = t['S']
        sp = self.spaces[S]
        C = self.new_space()
        csp = self.spaces[C]
        self.stats['fork'] += 1
        for va in range(NVA):
            yield from self.lock(t)
            ent = sp['pt'].get(va)
            if ent is None:
                self.unlock(t)
                yield
                continue
            f, code = ent
            if self.mut == 'sharefirst':
                self.shared[f] += 1
                csp['pt'][va] = [f, COW if code == W else code]
                csp['expect'][va] = self.data[f]
                yield
            if code == W and self.mut != 'nocow':
                ent[1] = COW
                yield                                    # the store; the fence and the cross-call next
                if self.mut != 'noflush':
                    self.shoot(S, va)
                yield
            if self.mut != 'sharefirst':
                self.shared[f] += 1                      # frame_share
                t['hold'].append(f)
                self.unlock(t)
                yield
                t['hold'].remove(f)
                csp['pt'][va] = [f, ent[1] if self.mut != 'nocow' else code]
                csp['expect'][va] = self.data[f]
            else:
                self.unlock(t)
            yield
        for _ in range(THREADS_PER_SPACE):
            self.new_thread(C)

    def fault(self, t, va):
        S = t['S']
        sp = self.spaces[S]
        yield from self.lock(t)
        ent = sp['pt'].get(va)
        if ent is None or ent[1] != COW:
            if ent is not None and ent[1] == W:
                self.stats['spurious'] += 1
            self.unlock(t)
            yield
            return
        f = ent[0]
        g = self.sole(f)
        next(g)
        yield
        if next(g):
            ent[1] = W                                   # the widening: no flush
            self.stats['sole'] += 1
            self.unlock(t)
            yield
            return
        n = self.alloc()
        if not n:
            self.unlock(t)
            yield
            return
        t['hold'].append(n)                          # the fresh frame, until it is mapped
        self.data[n] = self.data[f]
        yield
        del sp['pt'][va]
        t['hold'].append(f)
        if self.mut == 'nodrop-order':
            self.unlock(t)
            yield from self.drop(t, f)
            yield from self.lock(t)
        yield
        self.shoot(S, va)
        yield
        if self.data[n] != self.data[f] and self.mut != 'nodrop-order':
            raise Fail("fault_private: the old frame changed under the copy")
        sp['pt'][va] = [n, W]
        t['hold'].remove(n)
        self.stats['copy'] += 1
        self.unlock(t)
        yield
        if self.mut != 'nodrop-order':
            yield from self.drop(t, f)

    # --- the checks ---
    def check(self):
        maps = {}
        for S, sp in self.spaces.items():
            for va, (f, code) in sp['pt'].items():
                maps.setdefault(f, []).append((S, va, code))
                if not self.live[f]:
                    raise Fail("mapped_live: space %d maps free frame %d" % (S, f))
                if self.data[f] != sp['expect'][va]:
                    raise Fail("private: space %d reads %d at page %d, wrote %d" %
                               (S, self.data[f], va, sp['expect'][va]))
        holds = {}
        for t in self.threads.values():
            for f in t['hold']:
                holds[f] = holds.get(f, 0) + 1
            for va, (f, wr) in t['tlb'].items():
                if not self.live[f]:
                    raise Fail("mapped_live: a pair for free frame %d" % f)
        for f in range(1, NFRAMES):
            m = maps.get(f, [])
            if any(code == W for _, _, code in m) and len({S for S, _, _ in m}) > 1:
                raise Fail("writable_single: frame %d %r" % (f, m))
            if any(code == W for _, _, code in m) and len(m) > 1:
                raise Fail("writable_single: frame %d %r" % (f, m))
            if self.live[f]:
                if 1 + self.shared[f] - self.dropped[f] != len(m) + holds.get(f, 0):
                    raise Fail("count_mappings: frame %d count %d mappings %d holds %d" %
                               (f, 1 + self.shared[f] - self.dropped[f], len(m), holds.get(f, 0)))
            elif self.shared[f] != self.dropped[f] or m or holds.get(f, 0):
                raise Fail("free_equal: frame %d" % f)

    def run(self, steps):
        r = self.r
        for i in range(steps):
            tids = list(self.threads)
            if not tids:
                raise Fail("no thread left")
            t = self.threads[r.choice(tids)]
            if t['stall'] > 0:
                t['stall'] -= 1
                continue
            if r.random() < 0.003:
                t['stall'] = r.randrange(200)
            try:
                next(t['pc'])
            except StopIteration:
                pass
            self.check()
        return self.stats


def main():
    mutate = None
    if '--mutate' in sys.argv:
        mutate = sys.argv[sys.argv.index('--mutate') + 1]
    steps = 120000
    total = dict(copy=0, sole=0, free=0, fork=0, stalewrite=0, spurious=0)
    try:
        for seed in range(8):
            st = Sim(seed, mutate).run(steps)
            for k in total:
                total[k] += st[k]
    except Fail as e:
        print("FAIL (%s): %s" % (mutate or "the protocol", e))
        sys.exit(0 if mutate else 1)
    if mutate:
        print("mutation %s was not caught" % mutate)
        sys.exit(1)
    print("ok:", total)
    for k in ('copy', 'sole', 'free', 'fork'):
        if total[k] == 0:
            print("no %s in the run: the checks are of nothing" % k)
            sys.exit(1)


if __name__ == '__main__':
    main()
