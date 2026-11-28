#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""vm/space_trim_sim.py

Freeing a page table when it is empty, on executions, before the
proof and the C (PLAN.md, m3b; HACKING.md, "Try the statement on
executions"). One space with three levels of tables below its root
(a root, directories, page tables; FAN entries each), a frame
allocator that hands a freed frame out again at once, and CPUs with
two caches each: translations (a page to a frame) and
paging-structure entries (a path to a table).

Who walks a space's tables, and what each holds:
  the hardware, on a CPU that has the space loaded: from the root or
    from any structure entry it has cached, an entry a step, at any
    time; nothing held. A cross-call's handler runs between walks,
    never inside one, and not inside a switch (the HAL masks it);
  the kernel under the space's lock: every lookup, the fault, the
    reserve's count and its link, the stores of a mapping call, the
    unmap's clears, the trim. A pointer to an entry is not kept
    across a release (the first write's second section looks again);
  the kernel under no lock of the space: the fork's walk over the
    parent's tables, under its group's mm lock;
  the destroy, when nothing else can.
The mm lock is the space's (PLAN.md, m6): two groups on one space
(clone with CLONE_VM and without CLONE_THREAD) share one mm, its lock
and its bookkeeping of what is mapped where. Until m6 each group had
a lock and a copy of the bookkeeping of its own, so the trim freed
only where the space had one group (m3b), and, what m3b found beside
it, a group's call relied on a lookup the other group could undo:
the mutant `twomm` is that arrangement, main's program before m6,
and reaches each of the kernel's panics. With one mm the fork's walk
and every stretch from a lookup or a reserve to the call that relies
on it are excluded by the one lock, whichever group's thread runs
them, and the trim frees in a space of two groups as in any other.

The protocol tried: munmap clears its entries, flushes its pages and
frees their frames (as the kernel does today); then, in one section
of the space's lock, the trim takes each page table under the range
whose every word is zero, clears the entry above it (and the entry
above a directory so emptied), reads the space's set, has every
member flush everything, and only then gives the tables back.

Checked at every step:
  no cache of any CPU names a frame that is free or was handed out
    again (vm/tlb.lean's free_uncached);
  no walk, the hardware's or the kernel's, reads an entry of a frame
    that is not a table now, and no store goes into one;
  a mapper finds the table it reserved, and its page unmapped; an
    unmap's batch and a protect find mapped the page their caller
    looked up (the kernel's panics: space_map_zero, space_unmap_run,
    space_protect), and each finds it still mapped on a frame, not
    untouched again: the emitted two panic on an entry that names no
    frame, by its kind (vm/space_prims.h, space_bad_unmap and
    space_bad_protect; PLAN.md, x-space-entry-kinds, piece (a).
    Until then they took the word to name a frame, and this check
    stood for the mapping of one that is nobody's);
  a fault on a page that stayed mapped through it is not refused.
At the end, with everything unmapped: no table is left but the
root, and every frame is free, in a space of two groups too.

    python3 -B vm/space_trim_sim.py [runs] [steps] [seed]

`mutant` turns one piece off and expects a failure from each:
  early    the tables freed before the cross-call
  noflush  no cross-call at all
  leaf     a flush that drops translations and no structure entry
  lazy     a scan that takes an untouched page's word for empty
  shared   two mms on a space (each group its own lock, its own
           pages) and the trim not asking whether there is one
  twomm    two mms on a space, the pages both groups', the trim
           asking: the kernel before m6
  twolock  one bookkeeping and a lock a group: the kernel before m6
           with its accounts made one and its locks left two

Under `twomm`, of 60 000 runs of 400 steps (seed 8): 53 510 end in
space_map_zero's panic (the two bookkeepings hand out one page),
331 in space_unmap_run's, 98 in space_protect's, 4657 with a fault
refused on a page its group holds mapped (the other group unmapped
it), and 1404 reach none. Under `twolock`, of as many: 40 078,
1673, 497, 16 and 17 736. Neither reached the protect of a page
made untouched again, which main's kernel did reach (3 boots of 16,
traced); `directed` is that schedule by hand, for the protect and
for the unmap's batch, and `mutant` runs each under both, where it
ends in the emitted function's panic for the kind, and under one
mm, where it cannot be made. (The counts above are of the simulator
before the batch's panic for an untouched entry was in it.)
  keep     the first write keeping its entry pointer across the lock

    python3 -B vm/space_trim_sim.py mutant
"""
import random
import sys

FAN = 2
LEVELS = 3                      # entries of the root, a directory, a page table
PAGES = FAN ** LEVELS
NFRAMES = 40


class Fail(Exception):
    pass


def path(va):
    """Indices of page va, the root's first."""
    return [(va // FAN ** (LEVELS - 1 - k)) % FAN for k in range(LEVELS)]


class Sim:
    def __init__(self, ncpu, rng, mutant=None, groups=1):
        self.rng, self.mut, self.ncpu = rng, mutant, ncpu
        self.kind = ['free'] * NFRAMES          # free, table, data
        self.gen = [0] * NFRAMES
        self.mem = [[0] * FAN for _ in range(NFRAMES)]
        self.freelist = list(range(NFRAMES - 1, 0, -1))
        self.root = self.alloc('table')
        self.lock = None                        # the space's lock: its holder
        # One mm a space, whatever its groups; two under the mutants
        # that are the kernel before m6. refs counts the mms.
        self.onemm = mutant not in ('shared', 'twomm', 'twolock')
        self.mm = [None, None]                  # an mm's lock
        self.refs = 1 if self.onemm else groups
        self.groups = groups
        self.cpus = set()                       # the space's set
        self.cr3 = [0] * ncpu                   # 1: the space loaded
        self.masked = [False] * ncpu
        self.tlb = [dict() for _ in range(ncpu)]    # va -> (frame, gen)
        self.pwc = [dict() for _ in range(ncpu)]    # prefix -> (frame, gen)
        self.hw = [None] * ncpu                 # a walk in progress
        self.pend = [None] * ncpu               # a flush owed: ('pages', [...]) or ('all',)
        self.shadow = [set(), set()]            # an mm's mapped pages: its bookkeeping
        self.sgen = [0] * PAGES                 # counted up when a page is mapped or unmapped
        self.thr = [None] * ncpu
        self.group = [0] * ncpu
        if groups == 2:
            self.group[ncpu - 1] = 1

    # --- frames ---
    def alloc(self, kind):
        if not self.freelist:
            return None
        f = self.freelist.pop()
        self.kind[f] = kind
        self.gen[f] += 1
        self.mem[f] = [0] * FAN if kind == 'table' else ['junk'] * FAN
        return f

    def free(self, f):
        if self.kind[f] == 'free':
            raise Fail('a frame freed twice')
        self.kind[f] = 'free'
        self.gen[f] += 1
        self.mem[f] = ['junk'] * FAN
        self.freelist.append(f)                 # handed out again first

    def rd(self, who, f, g, i):
        if self.kind[f] != 'table' or self.gen[f] != g:
            raise Fail(who + ' reads a frame that is not the table it was')
        return self.mem[f][i]

    def wr(self, who, f, g, i, w):
        if self.kind[f] != 'table' or self.gen[f] != g:
            raise Fail(who + ' stores into a frame that is not the table it was')
        self.mem[f][i] = w

    # --- the kernel's walks, under the space's lock ---
    def look(self, va, level=0):
        """The entry of va at a level (0: a page table's), as (frame,
        gen, index), or None where a table above it is missing."""
        f = self.root
        p = path(va)
        for k in range(LEVELS - 1 - level):
            w = self.rd('a lookup', f, self.gen[f], p[k])
            if w == 0:
                return None
            f = w[1]
        return (f, self.gen[f], p[LEVELS - 1 - level])

    def acquire(self, me):
        while self.lock is not None:
            yield
        self.lock = me

    def release(self, me):
        assert self.lock == me
        self.lock = None

    def mmof(self, me):
        """The mm of the thread on CPU me."""
        return 0 if self.onemm or self.mut == 'twolock' else self.group[me]

    def mm_acquire(self, me):
        g = self.lockof(me)
        while self.mm[g] is not None:
            yield
        self.mm[g] = me

    def lockof(self, me):
        """The mm lock of the thread on CPU me."""
        return 0 if self.onemm else self.group[me]

    def flush(self, me, what):
        """The cross-call: the set read now, every member flushes."""
        targets = set(self.cpus)
        for c in targets:
            if c == me:
                self.hw[c] = None               # this CPU is in the kernel: no walk of its own stands
                self.do_flush(c, what)
            else:
                self.pend[c] = what
        while any(self.pend[c] is not None for c in targets if c != me):
            yield

    def do_flush(self, c, what):
        if what[0] == 'all':
            self.tlb[c].clear()
            if self.mut != 'leaf':
                self.pwc[c].clear()
        else:
            for va in what[1]:
                self.tlb[c].pop(va, None)
            self.pwc[c].clear()                 # INVLPG drops every structure entry

    # --- the operations of a thread ---
    def op_mmap(self, me, pages):
        g = self.mmof(me)
        yield from self.mm_acquire(me)
        pages = [va for va in pages if va not in self.shadow[g]]
        # reserve: count, take, link
        yield from self.acquire(me)
        need = 0
        seen = set()
        for va in pages:
            p = path(va)
            for lev in range(LEVELS - 1, 0, -1):            # the entries above a page table's
                key = tuple(p[:LEVELS - lev])
                if key in seen:
                    continue
                e = self.look(va, lev)
                if e is None or self.rd('the count', *e) == 0:
                    seen.add(key)
                    need += 1
        self.release(me)
        yield
        spare = []
        ok = True
        for _ in range(need):
            f = self.alloc('table')
            if f is None:
                ok = False
                break
            spare.append(f)
        for va in pages:
            if not ok:
                break
            yield from self.acquire(me)
            for lev in range(LEVELS - 1, 0, -1):
                e = self.look(va, lev)
                if self.rd('the link', *e) == 0:
                    f = spare.pop() if spare else self.alloc('table')
                    if f is None:
                        ok = False
                        break
                    self.wr('the link', *e, ('P', f))
            self.release(me)
            yield
        for f in spare:
            self.free(f)
        if ok:
            for va in pages:
                yield from self.acquire(me)
                e = self.look(va)
                if e is None:
                    raise Fail('panic: no page table for a page its mapper reserved')
                if self.rd('the map', *e) != 0:
                    raise Fail('panic: space_map_zero: page is mapped already')
                self.wr('the map', *e, ('L',))              # untouched
                self.shadow[g].add(va)
                self.sgen[va] += 1
                self.release(me)
                yield
        self.mm[self.lockof(me)] = None

    def op_fault(self, me, va):
        g = self.mmof(me)
        was = va in self.shadow[g]
        seq = self.sgen[va]
        while True:
            yield from self.acquire(me)
            e = self.look(va)
            x = self.rd('the fault', *e) if e is not None else 0
            if x == 0:
                self.release(me)
                if was and va in self.shadow[g] and self.sgen[va] == seq:
                    raise Fail('a fault on a mapped page is refused')
                return
            if x[0] == 'P':
                self.release(me)
                return
            self.release(me)                                # untouched: the frame under no lock
            yield
            n = self.alloc('data')
            if n is None:
                return
            yield
            yield from self.acquire(me)
            if self.mut != 'keep':
                e = self.look(va)
            if e is None or self.rd('the fault', *e) != x:
                self.release(me)
                self.free(n)
                yield
                continue
            self.wr('the fault', *e, ('P', n))
            self.release(me)
            return

    def op_munmap(self, me, pages):
        """As proc/sys.c and vm/space.c have it: each page looked up
        in a section of its own (unmap_kind), then the run's call in
        another, which takes the lookup's word for it that a page
        with a frame is mapped (the emitted space_unmap_run) and
        reads an untouched page's entry again (unmap_shared_run)."""
        g = self.mmof(me)
        yield from self.mm_acquire(me)
        kinds = []
        for va in pages:
            if va in self.shadow[g]:
                self.shadow[g].discard(va)
                self.sgen[va] += 1
            elif self.mut == 'shared':
                continue                                    # the other group's page
            yield from self.acquire(me)
            e = self.look(va)
            x = self.rd('the unmap', *e) if e is not None else 0
            self.release(me)
            yield
            if x != 0:
                kinds.append((va, x[0]))
        yield from self.acquire(me)
        gone, hit = [], []
        for va, kind in kinds:
            e = self.look(va)
            x = self.rd('the unmap', *e) if e is not None else 0
            if x == 0:
                if kind == 'P':
                    raise Fail('panic: space_unmap_run: page is not mapped')
                continue
            if x[0] == 'P':
                gone.append(x[1])
                hit.append(va)
            elif kind == 'P':
                # Looked up on a frame, untouched now: the emitted
                # batch, which is what unmaps a page that has a
                # frame of its own, stops the kernel.
                raise Fail('panic: space_unmap_run: page is untouched, its entry names no frame')
            self.wr('the unmap', *e, 0)
            yield
        if hit:
            yield from self.flush(me, ('pages', hit))
        self.release(me)
        for f in gone:
            self.free(f)
        yield
        yield from self.trim(me, pages)
        self.mm[self.lockof(me)] = None

    def op_mprotect(self, me, pages):
        """A page looked up in one section and, where it has a frame,
        its permission changed in another (space_protect_user, then
        the emitted space_protect, which takes the lookup's word for
        it that the page is mapped). The word is stored as it was:
        the permission is nothing to this simulator."""
        g = self.mmof(me)
        yield from self.mm_acquire(me)
        for va in pages:
            yield from self.acquire(me)
            e = self.look(va)
            x = self.rd('the protect', *e) if e is not None else 0
            self.release(me)
            yield
            if x == 0 or x[0] != 'P':
                continue
            yield from self.acquire(me)
            e = self.look(va)
            x = self.rd('the protect', *e) if e is not None else 0
            if x == 0:
                raise Fail('panic: space_protect: page is not mapped')
            if x[0] != 'P':
                # The emitted call's panic for the kind. Until
                # x-space-entry-kinds (a) it took any nonzero word
                # to name a frame and of an untouched word made a
                # mapping of a frame that is nobody's (on main,
                # physical page 0x1000, freed by the next unmap:
                # "frame_free: frame is not owned"; PLAN.md, m6).
                raise Fail('panic: space_protect: page is untouched, its entry names no frame')
            self.wr('the protect', *e, x)
            self.release(me)
            yield
        self.mm[self.lockof(me)] = None

    def trim(self, me, pages):
        yield from self.acquire(me)
        if self.refs != 1 and self.mut != 'shared':
            self.release(me)
            return
        rec = []
        for va in pages:
            e = self.look(va, 1)                            # the entry above va's page table
            w = self.rd('the trim', *e) if e is not None else 0
            if w == 0:
                continue
            t = w[1]
            words = [self.rd('the trim', t, self.gen[t], i) for i in range(FAN)]
            empty = all(x == 0 or (self.mut == 'lazy' and x[0] == 'L') for x in words)
            if not empty:
                continue
            self.wr('the trim', *e, 0)                      # detached
            rec.append(t)
            yield
            for lev in range(2, LEVELS):                    # a directory so emptied, and above
                d = e[0]
                if any(self.rd('the trim', d, self.gen[d], i) != 0 for i in range(FAN)):
                    break
                e = self.look(va, lev)
                self.wr('the trim', *e, 0)
                rec.append(d)
                yield
        if rec:
            if self.mut == 'early':
                for f in rec:
                    self.free(f)
                rec = []
            if self.mut != 'noflush':
                yield from self.flush(me, ('all',))
            for f in rec:
                self.free(f)                                # after every member's flush
        self.release(me)

    def op_forkwalk(self, me):
        """The fork's walk: under the mm lock, no lock of the space."""
        g = self.mmof(me)
        yield from self.mm_acquire(me)
        stack = [(self.root, self.gen[self.root], LEVELS - 1)]
        while stack:
            f, gn, lev = stack.pop()
            for i in range(FAN):
                w = self.rd("the fork's walk", f, gn, i)
                yield
                if w != 0 and lev > 0:
                    stack.append((w[1], self.gen[w[1]], lev - 1))
        self.mm[self.lockof(me)] = None

    def op_switch(self, me):
        if self.cr3[me] == 0:
            self.masked[me] = True
            self.cpus.add(me)                               # join, visible before the load
            yield
            self.cr3[me] = 1
            self.tlb[me].clear()
            self.pwc[me].clear()
            self.masked[me] = False
        else:
            self.masked[me] = True
            self.hw[me] = None
            self.cr3[me] = 0                                # the kernel space: every pair dropped
            self.tlb[me].clear()
            self.pwc[me].clear()
            self.cpus.discard(me)
            self.masked[me] = False
        yield

    # --- the hardware ---
    def hw_step(self, c):
        if self.cr3[c] != 1:
            return
        if self.hw[c] is None:
            va = self.rng.randrange(PAGES)
            if va in self.tlb[c] and self.rng.random() < 0.5:
                f, g = self.tlb[c][va]
                if self.kind[f] != 'data' or self.gen[f] != g:
                    raise Fail('a translation is used for a frame that is not the page it was')
                return
            p = path(va)
            starts = [(self.root, self.gen[self.root], 0)]
            for k in range(1, LEVELS):
                hit = self.pwc[c].get(tuple(p[:k]))
                if hit is not None:
                    starts.append((hit[0], hit[1], k))
            self.hw[c] = (va,) + self.rng.choice(starts)
            return
        va, f, g, k = self.hw[c]
        p = path(va)
        w = self.rd("the hardware's walk", f, g, p[k])
        if w == 0 or w[0] != 'P':
            self.hw[c] = None                               # not present: nothing cached
        elif k == LEVELS - 1:
            self.tlb[c][va] = (w[1], self.gen[w[1]])
            self.hw[c] = None
        else:
            self.pwc[c][tuple(p[:k + 1])] = (w[1], self.gen[w[1]])
            self.hw[c] = (va, w[1], self.gen[w[1]], k + 1)

    def check(self):
        for c in range(self.ncpu):
            for f, g in list(self.tlb[c].values()) + list(self.pwc[c].values()):
                if self.kind[f] == 'free' or self.gen[f] != g:
                    raise Fail('a CPU has cached a frame that is free or was handed out again')
            if self.hw[c] is not None:
                _, f, g, _ = self.hw[c]
                if self.kind[f] != 'table' or self.gen[f] != g:
                    raise Fail('a walk in progress is in a frame that was freed')

    def new_op(self, me):
        r = self.rng.random()
        g = self.group[me]
        # Any page, whichever group the thread is of; under `shared`
        # each group its own, as m3b tried that mutant.
        mine = [va for va in range(PAGES) if self.mut != 'shared' or va % 2 == g]
        lo = self.rng.choice(mine)
        run = [va for va in mine if lo <= va < lo + self.rng.choice([1, 2, 4, 8])]
        if r < 0.25:
            return self.op_mmap(me, run)
        if r < 0.45:
            return self.op_munmap(me, run)
        if r < 0.55:
            return self.op_mprotect(me, run)
        if r < 0.8:
            return self.op_fault(me, self.rng.choice(mine))
        if r < 0.9:
            return self.op_forkwalk(me)
        return self.op_switch(me)

    def thread_step(self, c):
        if self.thr[c] is None:
            self.thr[c] = self.new_op(c)
        try:
            next(self.thr[c])
        except StopIteration:
            self.thr[c] = None

    def step(self):
        c = self.rng.randrange(self.ncpu)
        r = self.rng.random()
        if self.pend[c] is not None and self.hw[c] is None and not self.masked[c] and r < 0.5:
            self.do_flush(c, self.pend[c])                  # the handler, between walks
            self.pend[c] = None
        elif r < 0.7:
            self.thread_step(c)
        else:
            self.hw_step(c)
        self.check()

    def finish(self):
        """Every operation to its end, then everything unmapped by a
        thread of each mm; with one mm no table is left."""
        for _ in range(100000):
            if all(t is None for t in self.thr) and all(p is None for p in self.pend):
                break
            c = self.rng.randrange(self.ncpu)
            if self.pend[c] is not None and not self.masked[c]:
                self.hw[c] = None
                self.do_flush(c, self.pend[c])
                self.pend[c] = None
            elif self.thr[c] is not None:
                self.thread_step(c)
            self.check()
        else:
            raise Fail('the operations do not end')
        for c in ([0] if self.refs == 1 else [0, self.ncpu - 1]):
            self.thr[c] = self.op_munmap(c, list(range(PAGES)))
            for _ in range(100000):
                if self.thr[c] is None:
                    break
                d = self.rng.randrange(self.ncpu)
                if self.pend[d] is not None and not self.masked[d]:
                    self.hw[d] = None
                    self.do_flush(d, self.pend[d])
                    self.pend[d] = None
                else:
                    self.thread_step(c)
                self.check()
        if self.refs == 1:
            if any(w != 0 for w in self.mem[self.root]):
                raise Fail('a table is left behind with nothing mapped')
            if len(self.freelist) != NFRAMES - 2:
                raise Fail('a frame is lost: %d free of %d' % (len(self.freelist), NFRAMES - 2))


def run(runs, steps, seed, mutant=None):
    """The first failure's text, or None."""
    for r in range(runs):
        rng = random.Random(seed * 1000003 + r)
        groups = 2 if (mutant in ('shared', 'twomm', 'twolock') or (mutant is None and r % 3 == 0)) else 1
        s = Sim(rng.choice([2, 3, 4]), rng, mutant, groups)
        try:
            for _ in range(steps):
                s.step()
            s.finish()
        except Fail as e:
            return 'run %d: %s' % (r, e)
    return None


def directed(mutant, call='protect'):
    """One schedule by hand, which the random ones did not find in
    60 000 runs of either two-lock mutant: a thread of one group
    looks a page up for a protect (or, with call 'unmap', for an
    unmap); a thread of the other unmaps the page and maps it again,
    untouched; the first thread's call finds a word that is not zero
    and names no frame. The failure's text, or None: with one mm the
    second thread waits for the lock."""
    s = Sim(2, random.Random(1), mutant, 2)

    def whole(c, op, limit=10000):
        for _ in op:
            limit -= 1
            if limit == 0:
                return False            # it waits: the other CPU holds what it wants
            if s.pend[1 - c] is not None:
                s.do_flush(1 - c, s.pend[1 - c])
                s.pend[1 - c] = None
        return True
    try:
        whole(0, s.op_mmap(0, [0]))
        whole(0, s.op_fault(0, 0))                          # page 0 mapped on a frame
        a = s.op_mprotect(0, [0]) if call == 'protect' else s.op_munmap(0, [0])
        next(a)                                             # the lookup's section, to its release
        if whole(1, s.op_munmap(1, [0])):
            whole(1, s.op_mmap(1, [0]))
        whole(0, a)
    except Fail as e:
        return str(e)
    return None


def main():
    if len(sys.argv) > 1 and sys.argv[1] == 'mutant':
        bad = 0
        for call, text in [('protect', 'panic: space_protect: page is untouched, its entry names no frame'),
                           ('unmap', 'panic: space_unmap_run: page is untouched, its entry names no frame')]:
            for m in ['twomm', 'twolock']:
                got = directed(m, call)
                print('directed %-7s %-8s %s' % (call, m, got if got else 'NOT CAUGHT'))
                bad += got != text
            got = directed(None, call)
            print('directed %-7s %-8s %s' % (call, 'one mm', 'passes' if got is None else got))
            bad += got is not None
        for m in ['early', 'noflush', 'leaf', 'lazy', 'shared', 'twomm', 'twolock', 'keep']:
            got = run(4000, 400, 1, m)
            print('mutant %-8s %s' % (m, got if got else 'NOT CAUGHT'))
            bad += got is None
        sys.exit(1 if bad else 0)
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    got = run(runs, steps, seed)
    if got:
        print('FAIL', got)
        sys.exit(1)
    print('PASS %d runs of %d steps' % (runs, steps))


if __name__ == '__main__':
    main()
