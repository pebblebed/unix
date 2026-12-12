#!/usr/bin/env python3
# Copyright 2026 Pebblebed Management Company, LLC.
"""files/tmpfs_remount_sim.py

The protocol of the writer open's count and the remount that reads it
(Linear PEB-1109; files/INVARIANTS.md, "A tmpfs's remount"), on
executions under x86-TSO. The two sides are the trusted C of
files/tmpfs.c:

  tmpfs_open, a writing open   the count is raised with a locked add
                               (a full barrier: the store buffer
                               drains with it), then the mount's
                               rdonly word is read; on the word the
                               unit is given back with a locked add of
                               -1 and the open is refused EROFS
  tmpfs_remount, read-only     under the mount lock the word is stored
                               with an exchange (a full barrier), then
                               the count is read; on a count not zero
                               the word is stored back and EBUSY
  tmpfs_file_release           the count is given back with a locked
                               add of -1, at the file's last reference

Each side writes its own word and then reads the other's, so at least
one of them sees the other, and a remount that answers 0 finds the
count at zero and no writer open, and none can be opened after it
until a remount back. The guarantee is checked here on every
execution, and the mutants below must break it:

  openreadsfirst    the open reads the word before it raises the count
  remountreadsfirst the remount reads the count before it stores the
                    word
  norelease         the file's release does not give the unit back
  readbeforelock    the remount reads the word before it takes the
                    mount lock — the bug found 2026-12-10 (files/
                    tmpfs.c's tmpfs_remount read the word before the
                    lock): a remount that read the word as read-write,
                    waited for a remount that sealed the mount, and on
                    an EBUSY put the word back, unsealing the mount

PEB-1196 runs the page and name quotas separately (Limits below).
Check used + room + all private units = limit after every instruction,
the bound on charged where nlimit is finite, all-or-nothing remount
failure and the range of both free counts in every reader. The directed
schedules exercise stale samples, both sides of the last unit, lost
CAS, a return during the exchange fallback and changes of both limits.
Each quota mutant must break the matching schedule.

The spurious EROFS of the protocol — a changing call or a writing open
refused EROFS by a remount that then answers EBUSY and puts the word
back — is allowed, and not hidden: no check counts an EROFS answer;
what is checked is that the seal holds (no writer, none opened after
the remount's 0) and that no count a remount reads is a phantom.

The machine: one memory (the count `wopen` and the word `rdonly`), a
store buffer per CPU. A plain store goes to the CPU's buffer; a plain
load reads its own buffer last over the memory, and nothing of another
CPU's buffer; a locked add or an exchange drains its own buffer first
and then acts on the memory atomically (x86's locked instructions: a
full barrier, the store buffer drains with them). Buffers drain at
random points of the run, as TSO lets them. Three CPUs, each running
one operation at a time, the operations' memory events interleaved
one by one; a remount holds the mount lock (files/mtabd.c's,
concurrency/LOCKORDER's class mount), so one remount runs at a time
while opens and releases run beside it:

  open        a writing open (tmpfs_open's protocol)
  close       the file's release (tmpfs_file_release)
  remount_ro  a remount read-only (tmpfs_remount's protocol)
  remount_rw  a remount back read-write

What is checked at every operation's answer:

  sealed0   at a remount's answer 0 no writer is open: the opens
            answered 0 and not yet released are none. A remount that
            reads the count after storing the word cannot answer 0
            while a writer's add is in memory: the add it missed would
            have to be one the open's own read of the word then
            misses too, which the store-then-read forbids.
  sealed    no open is answered 0 after a remount's 0 and before a
            remount back's: once sealed, only EROFS.
  busy      at a remount's read of the count, a count not zero has a
            writer behind it: a writer is open or an open is in
            flight (the norelease mutant's stale count fails this;
            the check is at the read, for the opens behind an EBUSY
            may end in EROFS before the remount answers).

    python3 -B files/tmpfs_remount_sim.py [runs] [steps] [seed]
    python3 -B files/tmpfs_remount_sim.py mutant

`mutant` runs each mutant until it breaks the guarantee and names the
seed; a mutant no schedule breaks fails the build. The correct
protocol breaks nothing over `runs` random schedules.
"""
from collections import Counter
import random
import sys

WOPEN, RDONLY = 0, 1
NCPU = 3


class Violation(Exception):
    pass


class Machine:
    """x86-TSO: memory, a store buffer per CPU, locked ops drain."""

    def __init__(self):
        self.w = {WOPEN: 0, RDONLY: 0}
        self.buf = [[] for _ in range(NCPU)]

    def flush(self, ci):
        for a, v in self.buf[ci]:
            self.w[a] = v
        self.buf[ci] = []

    def step(self, ci, ev):
        """One memory event of an operation; returns what a load read."""
        kind, a, arg = ev
        if kind == "load":
            for i in range(len(self.buf[ci]) - 1, -1, -1):     # own buffer, last over memory
                if self.buf[ci][i][0] == a:
                    return self.buf[ci][i][1]
            return self.w[a]
        self.flush(ci)                                          # locked: drain, then memory
        if kind == "add":
            self.w[a] += arg
        else:                                                   # exchange
            self.w[a] = arg
        return None


def op_steps(kind, mutant, was=0):
    """The operation's course: `first` the memory events run first, then
    `next`, decided by what a load read (the open's the word, the
    remount's the count), runs; `ok` says what the answer is. The
    mutants reorder the two sides of the protocol. `was` the read-only
    word as the remount finds it under the mount lock: a remount of a
    mount read-only already has no protocol and no EBUSY (files/
    tmpfs.c's tmpfs_remount)."""
    if kind == "open":
        if mutant == "openreadsfirst":
            # the word read first, the count raised after: the order
            # the protocol forbids
            return {"first": [("load", RDONLY, None)],
                    "next": lambda rd: [("add", WOPEN, 1)] if rd == 0 else [],
                    "ok": lambda rd: rd == 0}
        return {"first": [("add", WOPEN, 1), ("load", RDONLY, None)],
                "next": lambda rd: [("add", WOPEN, -1)] if rd != 0 else [],
                "ok": lambda rd: rd == 0}
    if kind == "close":
        if mutant == "norelease":
            return {"first": [], "next": lambda _: [], "ok": lambda _: True}
        return {"first": [("add", WOPEN, -1)], "next": lambda _: [], "ok": lambda _: True}
    if kind == "ro":
        if was:
            # read-only already: the word stored as it is, no protocol
            return {"first": [("exch", RDONLY, 1)], "next": lambda _: [], "ok": lambda _: True}
        if mutant == "remountreadsfirst":
            # the count read first, the word stored after: the order
            # the protocol forbids
            return {"first": [("load", WOPEN, None)],
                    "next": lambda w: [] if w != 0 else [("exch", RDONLY, 1)],
                    "ok": lambda w: w == 0}
        return {"first": [("exch", RDONLY, 1), ("load", WOPEN, None)],
                "next": lambda w: [("exch", RDONLY, 0)] if w != 0 else [],
                "ok": lambda w: w == 0}
    if kind == "rw":
        return {"first": [("exch", RDONLY, 0)], "next": lambda _: [], "ok": lambda _: True}
    raise AssertionError(kind)


def run(seed, steps, mutant=None):
    rng = random.Random(seed)
    m = Machine()
    writers = 0            # opens that read rw and have not been released
    inflight = 0           # opens running now
    closable = 0           # successful answers no close has claimed
    remounting = False     # the mount lock: one remount at a time, as in tmpfs_remount
    sealed = False         # a remount answered 0 since the last remount back
    tot = {"open": 0, "close": 0, "ro": 0, "rw": 0, "ebusy": 0}
    active = [None] * NCPU     # each: [ci, kind, course, events, k, loads, phase]

    def start(ci):
        nonlocal inflight, closable, remounting
        what = rng.choice(["open", "open", "close", "ro", "rw"])
        # A reader of rw already counts against a seal, but a close
        # cannot claim its file before the open answers (seed 10621).
        if what == "close" and not closable:
            what = "open"
        if what == "open" or what == "close":
            course = op_steps(what, mutant, 0)
            active[ci] = [ci, what, course, list(course["first"]), 0, {}, 0]
            tot[what] += 1
            if what == "open":
                inflight += 1
            else:
                closable -= 1
            return
        # a remount: the mount lock's section, and the word as it is
        # under the lock — except the mutant, which reads it before
        # the lock and waits for it with the word as it was
        was = 1 if what == "ro" and m.w[RDONLY] != 0 else 0
        if mutant == "readbeforelock" and remounting:
            course = op_steps(what, mutant, was)
            active[ci] = [ci, what, course, [], 0, {}, -1]     # queued: phase -1
            tot[what] += 1
            return
        if remounting:                                          # the lock is held
            what = "open"                                       # so do something else
            course = op_steps(what, mutant, 0)
            active[ci] = [ci, what, course, list(course["first"]), 0, {}, 0]
            tot[what] += 1
            inflight += 1
            return
        course = op_steps(what, mutant, was)
        active[ci] = [ci, what, course, list(course["first"]), 0, {}, 0]
        tot[what] += 1
        remounting = True

    def finish(ci):
        nonlocal writers, inflight, closable, remounting, sealed
        ci_, kind, course, _ev, _k, loads, _ph = active[ci]
        active[ci] = None
        if kind == "ro" or kind == "rw":
            remounting = False
        rd = loads.get(RDONLY)
        w = loads.get(WOPEN)
        if kind == "open":
            inflight -= 1
            if course["ok"](rd):
                if sealed:
                    raise Violation("an open answered 0 while sealed")
                closable += 1
        elif kind == "close":
            if not course["first"]:                # norelease: no event ever ran
                writers -= 1
        elif kind == "ro":
            if course["ok"](w):                   # answered 0: sealed
                if writers != 0:
                    raise Violation("a remount answered 0 with %d writers open" % writers)
                sealed = True
            else:                                 # EBUSY; the read it
                tot["ebusy"] += 1                 # answers on is checked above
        elif kind == "rw":
            sealed = False

    for tick in range(steps):
        for ci in range(NCPU):
            if active[ci] is None and rng.random() < 0.4:
                start(ci)
        # a queued remount takes the lock when it is free
        for ci in range(NCPU):
            op = active[ci]
            if op is not None and op[6] == -1 and not remounting:
                remounting = True
                op[3] = list(op[2]["first"])
                op[6] = 0
                break
        order = [ci for ci in range(NCPU) if active[ci] is not None and active[ci][6] != -1]
        if not order:
            continue
        ci = rng.choice(order)
        op = active[ci]
        if op[4] < len(op[3]):
            ev = op[3][op[4]]
            op[4] += 1
            v = m.step(ci, ev)
            if ev[0] == "load":
                op[5][ev[1]] = v
                if op[1] == "open" and ev[1] == RDONLY and v == 0:
                    writers += 1                   # the open's success, settled where it is read
                if op[1] == "ro" and ev[1] == WOPEN and v != 0 and writers == 0 and inflight == 0:
                    raise Violation("a remount read a count not zero with no writer and no open in flight")
            elif op[1] == "close" and ev[2] == -1:
                writers -= 1                       # the release's unit, given back where it is given
            elif op[1] == "rw" and ev[2] == 0:
                sealed = False                     # unsealed where the word is stored, not at the answer
            if rng.random() < 0.3:
                m.flush(rng.randrange(NCPU))
        elif op[6] == 0:
            # the first leg is done: the course's next leg, decided by
            # what was read, runs once
            op[6] = 1
            rd = op[5].get(RDONLY)
            w = op[5].get(WOPEN)
            probe = rd if op[1] == "open" else w
            nxt = op[2]["next"](probe)
            if nxt:
                op[3] = list(nxt)
                op[4] = 0
            else:
                finish(ci)
        else:
            finish(ci)
    return tot


# The quota program writes shared words only by locked RMWs. Its TSO
# buffers stay empty (model/TSO.lean, ReachT_storeFree). A yield follows
# each individual load or RMW, including failed CAS. Locks stand for
# acquire and release under their contract. The earlier writer-open
# judge tests EBUSY separately. Here the wopen check always succeeds
# and we allow arbitrary charges, even while read-only.
FRAME_COUNT = 32
TMPFS_RESIZE_TRIES = 8
LMAX = 24


class Limits:
    def __init__(self, mutant=None):
        self.mutant = mutant
        self.used, self.room, self.limit = 5, 5, 10
        self.charged, self.nlimit = 5, 10
        self.bnone = self.ro = self.flags = False
        self.mount_lock = self.name_lock = False
        self.held = [0] * NCPU      # private capacity, including a pending return
        self.live = self.used       # pages nobody has begun to free
        self.events = Counter()

    def check(self):
        if not 0 <= self.live <= self.used <= self.limit:
            raise Violation(f"used {self.used} passed limit {self.limit}")
        if self.nlimit and self.charged > self.nlimit:
            raise Violation(f"charged {self.charged} passed nlimit {self.nlimit}")
        # The old program had no room word. Judge that mutant on its own bound.
        if self.mutant != "lowering":
            if min(self.held) < 0 or self.room < 0 or self.used + self.room + sum(self.held) != self.limit:
                raise Violation(f"capacity: {self.used} + {self.room} + {self.held} != {self.limit}")

    def charge(self, k):
        if self.mutant == "lowering":
            u = self.used
            yield "used"
            lim = self.limit
            yield "sample"
            while u < lim:
                if self.used == u:
                    self.used += 1
                    self.live += 1
                    yield "charged"
                    return True
                u = self.used
                yield "retry"
            return False
        r = self.room
        yield "sample"
        while r:
            if self.room == r:
                self.room -= 1
                self.held[k] = 1
                yield "reserved"
                self.used += 1
                self.held[k] = 0
                self.live += 1
                yield "charged"
                return True
            r = self.room
            yield "retry"
        return False

    def free(self, k):
        if not self.live:
            return
        self.live -= 1
        u = self.used
        yield "used"
        while self.used != u:
            u = self.used
            yield "retry"
        self.used -= 1
        self.held[k] = 1
        yield "decrement"
        self.room += 1
        self.held[k] = 0
        yield "returned"

    def resize(self, k, new):
        old = self.limit
        yield "old"
        if self.mutant == "lowering":
            u = self.used
            yield "check"
            if new < u:
                return False
            self.limit = new
            yield "publish"
            return True
        if old > new:
            need = old - new
            r = self.room
            yield "available"
            for _ in range(TMPFS_RESIZE_TRIES):
                if r < need:
                    return False
                if self.room == r:
                    self.room -= need
                    self.held[k] = need
                    yield "withheld"
                    break
                r = self.room
                yield "lost"
            else:
                if r < need:           # even the last failed CAS can tell us
                    return False
                self.held[k], self.room = self.room, 0
                yield "fallback"
                if self.held[k] < need:
                    self.room += self.held[k]
                    self.held[k] = 0
                    yield "restore"
                    return False
        # CAS even in the harness without mount_lock. On failure the
        # entire reservation is still ours. On growth the new room is
        # owed from this instruction to the following locked add.
        ok = self.limit == old
        if ok:
            self.limit = new
            self.held[k] = self.held[k] + new - old
        yield "publish" if ok else "conflict"
        if self.held[k]:
            if self.mutant == "overwrite":
                self.room = self.held[k]
            else:
                self.room += self.held[k]
            self.held[k] = 0
            yield "balance"
        return ok

    def take_names(self):
        while self.name_lock:
            yield "wait"
        self.name_lock = True
        yield "locked"

    def name(self):
        guard = self.mutant != "nameunlocked"
        if guard:
            yield from self.take_names()
        count = self.charged
        yield "names"
        limit = self.nlimit
        yield "checked-name"
        ok = not limit or count < limit
        if ok:
            self.charged += 1
            yield "added"
        if guard:
            self.name_lock = False
            yield "unlocked"
        return ok

    def unlink(self):
        if self.charged > 1:       # the root stays
            self.charged -= 1
            yield "removed"

    def settings(self):
        return self.limit, self.bnone, self.nlimit, self.ro, self.flags

    def remount(self, k, pages=None, names=None, ro=False):
        while self.mount_lock:
            yield "wait"
        self.mount_lock = True
        before = self.settings()
        yield "mount"
        if ro and not self.ro:
            self.ro = True
            yield "provisional"
        guard = names is not None and self.mutant != "namecheck"
        if guard:
            yield from self.take_names()
        ok = not (self.bnone and pages)
        if self.mutant == "partial" and pages is not None:
            ok = yield from self.resize(k, pages or FRAME_COUNT)
        if names is not None:
            count = self.charged
            yield "checked-count"
            if names and (not self.nlimit or names < count):
                ok = False
        if ok and pages is not None and self.mutant != "partial":
            ok = yield from self.resize(k, pages or FRAME_COUNT)
        if ok:
            if pages is not None:
                self.bnone = pages == 0
                yield "bnone"
            if names is not None:
                self.nlimit = names
                yield "nlimit"
            self.flags = ro
            yield "flags"
            self.ro = ro
            yield "readonly"
            if self.settings() != (before[0] if pages is None else pages or FRAME_COUNT,
                                   before[1] if pages is None else pages == 0,
                                   before[2] if names is None else names, ro, ro):
                raise Violation("wrong settings after successful remount")
        else:
            self.ro = before[3]
            yield "undo"
            if self.settings() != before:
                raise Violation("refusal changed limits or flags")
        if guard:
            self.name_lock = False
            yield "unlocked"
        self.mount_lock = False
        yield "release"
        return ok

    def statfs(self):
        room = self.room
        yield "space"
        charged = self.charged
        yield "names"
        none = self.bnone
        yield "none"
        blocks = 0 if none else self.limit
        yield "blocks"
        files = self.nlimit
        yield "files"
        free = 0 if none else min(room, blocks)
        ffree = files - charged if files >= charged else 0
        if self.mutant == "statfs3read" and files:
            files = self.nlimit
            yield "again"
            ffree = self.nlimit - charged
            yield "third"
        if self.mutant == "rawroom" and not none:
            free = room
        if self.mutant == "rawnames" and files:
            ffree = files - charged
        if not 0 <= free <= blocks or not 0 <= ffree <= files:
            raise Violation(f"statfs free {free}/{blocks} pages, {ffree}/{files} names")
        return blocks, free, files, ffree

    def step(self, op):
        try:
            event = next(op)
        except StopIteration as end:
            self.check()
            return None, end.value
        self.events[event] += 1
        self.check()
        return event, None

    def drive(self, op, until=None):
        """Run one operation up to a named event or its answer."""
        while True:
            event, answer = self.step(op)
            if event == until:
                return answer
            if event is None or event == "wait":
                raise AssertionError(f"could not reach {until}, got {event}")

    def expect(self, op, wanted=True):
        answer = self.drive(op)
        if answer != wanted:
            raise AssertionError(f"expected {wanted}, got {answer}")


def stale(m):
    # U=5, L=10. Pause after reading L (the old program) or room (new).
    writer = m.charge(0)
    m.drive(writer, "sample")
    m.expect(m.remount(1, pages=5))
    m.expect(writer, False)
    m.expect(m.statfs(), (5, 0, 10, 5))


def name_first(m):
    writer = m.name()
    shrink = m.remount(1, names=5)
    m.drive(writer, "checked-name")
    m.drive(shrink, "mount")
    if m.step(shrink)[0] != "wait":    # can the shrink pass a checked addition?
        m.expect(shrink)
    m.expect(writer)
    m.expect(shrink, False)


def shrink_first(m):
    writer = m.name()
    shrink = m.remount(1, names=5)
    m.drive(shrink, "checked-count")
    if m.step(writer)[0] != "wait":    # can an addition pass a checked shrink?
        m.expect(writer)
    m.expect(shrink)
    m.expect(writer, False)


def mixed(m):
    for pages, names in [(8, 4), (4, 8), (12, 4), (4, 12)]:
        m.expect(m.remount(0, pages, names, ro=True), False)
        m.expect(m.statfs(), (10, 5, 10, 5))


def snapshot(m):
    reader = m.statfs()
    m.drive(reader, "names")
    m.drive(m.unlink())
    m.drive(m.free(2))
    m.expect(m.remount(1, 4, 4))
    m.expect(reader, (4, 4, 4, 0))


def removal(m):
    reader = m.statfs()
    m.drive(reader, "files")
    m.expect(m.remount(1, 0, 0))
    m.expect(reader, (10, 5, 10, 5))


def fallback(m, refuse=False):
    # Alternate charges and returns to lose every CAS. For a refusal,
    # arrange for the last charger to take a unit the shrink needs.
    shrink = m.remount(0, pages=5 if refuse else 8)
    m.drive(shrink, "available")
    for i in range(TMPFS_RESIZE_TRIES):
        if i % 2:
            m.expect(m.charge(1))
        else:
            m.drive(m.free(1))
        m.drive(shrink, "lost")
    if refuse:
        while m.room >= 5:
            m.expect(m.charge(1))
    m.drive(shrink, "fallback")
    m.expect(m.charge(1), False)         # the transient ENOSPC
    m.drive(m.free(2))                   # must survive restoration
    m.expect(shrink, not refuse)
    m.expect(m.statfs(), (m.limit, m.limit - m.used, 10, 5))


def directed():
    for schedule in (stale, name_first, shrink_first, mixed, snapshot, removal, fallback):
        schedule(Limits())
    fallback(Limits(), refuse=True)
    m = Limits()
    writer = m.charge(0)
    m.drive(writer, "reserved")
    m.expect(m.remount(1, 5), False)
    m.expect(m.statfs(), (10, 4, 10, 5))
    m.expect(writer)
    m.expect(m.remount(1, 6, 5))
    m.expect(m.name(), False)
    m.expect(m.charge(0), False)
    m.drive(m.free(0))
    m.expect(m.charge(1))
    # Test a removal from a finite limit above memory, then both
    # attempts to reintroduce a limit (including one above memory).
    m.expect(m.remount(1, FRAME_COUNT + 1, 8))
    m.expect(m.remount(1, 0, 0))
    if m.room != FRAME_COUNT - m.used:
        raise Violation("wrong balance on size=0")
    m.expect(m.charge(0))
    m.expect(m.name())
    m.expect(m.statfs(), (0, 0, 0, 0))
    m.expect(m.remount(1, FRAME_COUNT + 1), False)
    m.expect(m.remount(1, names=10), False)
    # Two page resizers without the caller's serialization. A lost
    # publication must give back exactly what the loser withheld.
    m = Limits()
    first = m.resize(0, 8)
    m.drive(first, "withheld")
    m.expect(m.resize(1, 12))
    m.expect(first, False)
    m.expect(m.statfs(), (12, 7, 10, 5))
    print("limits: directed schedules passed (10/5/5, mixed, snapshots, fallback, concurrent resize)")


def run_limits(seed, steps):
    rng = random.Random(seed)
    m = Limits()
    active = [None] * NCPU
    for _ in range(steps):
        k = rng.randrange(NCPU)
        if active[k] is None:
            kind = rng.choice(("page", "page", "free", "name", "unlink", "mount", "statfs"))
            if kind == "mount":
                pages = rng.randrange(LMAX + 1) if rng.randrange(3) else None
                names = rng.randrange(LMAX + 1) if pages is None or rng.randrange(2) else None
                active[k] = m.remount(k, pages, names, bool(rng.randrange(2)))
            elif kind == "page":
                active[k] = m.charge(k)
            elif kind == "free":
                active[k] = m.free(k)
            else:
                active[k] = getattr(m, kind)()
        if m.step(active[k])[0] is None:
            active[k] = None
    # Finish outstanding operations. No one may keep capacity after returning.
    while any(active):
        progress = False
        for k, op in enumerate(active):
            if op is not None:
                event, _ = m.step(op)
                progress |= event != "wait"
                if event is None:
                    active[k] = None
        if not progress:
            raise Violation("all remaining operations blocked")
    if any(m.held) or m.used != m.live or m.mount_lock or m.name_lock:
        raise Violation("reservation, return or lock left outstanding")
    return m.events


def main():
    args = sys.argv[1:]
    if args and args[0] == "mutant":
        bad = 0
        for mutant in ("openreadsfirst", "remountreadsfirst", "norelease", "readbeforelock"):
            caught = None
            for seed in range(1, 5000):
                try:
                    run(seed, 800, mutant=mutant)
                except Violation as v:
                    caught = (seed, v)
                    break
            if caught:
                print("mutant %s: caught, seed %d: %s" % (mutant, caught[0], caught[1]))
            else:
                print("mutant %s: NOT caught in 5000 runs" % mutant)
                bad = 1
        for mutant, schedule in (("lowering", stale), ("namecheck", shrink_first),
                                 ("nameunlocked", name_first), ("partial", mixed),
                                 ("overwrite", fallback), ("rawroom", snapshot),
                                 ("rawnames", snapshot), ("statfs3read", removal)):
            try:
                schedule(Limits(mutant))
            except Violation as v:
                print(f"mutant {mutant}: caught, {schedule.__name__}: {v}")
            else:
                print(f"mutant {mutant}: NOT caught")
                bad = 1
        sys.exit(bad)
    runs = int(args[0]) if args else 300
    steps = int(args[1]) if len(args) > 1 else 800
    seed0 = int(args[2]) if len(args) > 2 else 1
    tot = {"open": 0, "close": 0, "ro": 0, "rw": 0, "ebusy": 0}
    for s in range(seed0, seed0 + runs):
        r = run(s, steps)
        for k in tot:
            tot[k] += r[k]
    print("correct protocol: %d runs, %d steps each: no violation" % (runs, steps))
    print("  opens %d, closes %d, remounts ro %d (of them EBUSY %d), rw %d"
          % (tot["open"], tot["close"], tot["ro"], tot["ebusy"], tot["rw"]))
    run(10621, 203)       # a close must wait for its open's answer
    directed()
    events = Counter()
    for s in range(seed0, seed0 + runs):
        events.update(run_limits(s, steps))
    print("limits: %d runs, %d steps each: no violation" % (runs, steps))
    print("  %d charges, %d returns, %d name charges, %d remounts, %d statfs, %d lost resize CAS"
          % (events["charged"], events["returned"], events["added"], events["release"],
             events["files"], events["lost"]))


if __name__ == "__main__":
    main()
