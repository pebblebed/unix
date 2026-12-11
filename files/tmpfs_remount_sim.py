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
  lowering          the limits scenario's remount that lowers a limit
                    to what is used or above — the shape of 989c20d8,
                    before the raise-only rule: a charger holding the
                    stale limit charges past the new one (run_limits)
  statfs3read       the limits scenario's statfs that reads nlimit
                    three times — the test, the files, the ffree — the
                    shape of 989c20d8: a removal between the test and
                    the ffree reports 0 - nodes (run_limits)

Beside the protocol, the chargers, the limits and a statfs reader are
run (run_limits): a page charge and a node charge, each reading the
limit once and charging against that reading (files/tmpfs_pages.lean's
charge and its charge_le; files/tmpfs.c's name_charge), a remount
changing the limits, and a statfs reading the counts first and then
the limit words. The check at every instant: used never passes limit,
charged never passes nlimit while nlimit is not 0, and no statfs
subtraction goes below zero. The raise-only remount and the
single-reading statfs (the fixes: a limit is raised or left, never
lowered, PEB-1196; each limit word read once) break nothing; the
lowering remount and the three-reading statfs are the mutants above,
caught.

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
    writers = 0            # opens answered 0 and not released
    inflight = 0           # opens running now
    closes_out = 0         # closes issued and not finished
    remounting = False     # the mount lock: one remount at a time, as in tmpfs_remount
    sealed = False         # a remount answered 0 since the last remount back
    tot = {"open": 0, "close": 0, "ro": 0, "rw": 0, "ebusy": 0}
    active = [None] * NCPU     # each: [ci, kind, course, events, k, loads, phase]

    def start(ci):
        nonlocal inflight, closes_out, remounting
        what = rng.choice(["open", "open", "close", "ro", "rw"])
        if what == "close" and writers - closes_out <= 0:      # no writer left to release
            what = "open"
        if what == "open" or what == "close":
            course = op_steps(what, mutant, 0)
            active[ci] = [ci, what, course, list(course["first"]), 0, {}, 0]
            tot[what] += 1
            if what == "open":
                inflight += 1
            else:
                closes_out += 1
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
        nonlocal writers, inflight, closes_out, remounting, sealed
        ci_, kind, course, _ev, _k, loads, _ph = active[ci]
        active[ci] = None
        if kind == "ro" or kind == "rw":
            remounting = False
        rd = loads.get(RDONLY)
        w = loads.get(WOPEN)
        if kind == "open":
            inflight -= 1
            if course["ok"](rd) and sealed:
                raise Violation("an open answered 0 while sealed")
        elif kind == "close":
            closes_out -= 1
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


USED, LIMIT, CHARGED, NLIMIT, BNONE = 0, 1, 2, 3, 4
LMAX = 24


def run_limits(seed, steps, mode="raiseonly", statfs3=False):
    """The chargers, a remount that changes the limits, and a statfs
    reader, at every instant of the run: used never passes limit, and
    charged never passes nlimit while nlimit is not 0 (files/
    INVARIANTS.md, "The tmpfs"; the emitted charge of
    files/tmpfs_pages.lean and its charge_le; name_charge of
    files/tmpfs.c); and no subtraction of a statfs goes below zero
    (files/tmpfs.c's tmpfs_statfs). The charger reads the limit once
    and its compare-and-swap runs against that reading (charge's
    local `lim`; name_charge's loop), and the remount's store does not
    wait for it — sequential here, the fault being the stale reading,
    not the store buffer.

    mode "raiseonly": the remount raises a limit or leaves it (the
    fix of PEB-1109's third shape: a raise keeps every stale reading
    below the new limit, so a charge against it cannot pass it; a
    size of 0 raises to no limit, an nr_inodes of 0 removes a limit,
    and a limit added over none is refused as a lowering is). No
    violation over any run.
    mode "lowering": the shape of 989c20d8 — a remount may lower a
    limit to what is used or above (the below-used check and no
    more). A charger holding the stale limit charges past the new
    one and the check breaks; this is the fault the raise-only rule
    closes, kept as the named mutant.

    statfs3: the statfs reader reads nlimit once (the fix: the counts
    first, then each limit word once, so a count is at or below every
    later reading of the limit and no subtraction wraps) or three
    times — the test, the files, the ffree (the shape of 989c20d8):
    a removal of the nlimit limit between the test and the ffree
    reports 0 - nodes, and the "no subtraction below zero" check
    breaks. That is the sixth named mutant, statfs3read."""
    rng = random.Random(seed)
    mem = {USED: 0, LIMIT: 10, CHARGED: 0, NLIMIT: 10, BNONE: 0}
    active = [None] * NCPU
    ncharge = nname = nrm = nstat = 0

    def start(ci):
        nonlocal ncharge, nname, nrm, nstat
        what = rng.choice(["charge", "charge", "name", "rm_size", "rm_nodes", "statfs"])
        if what == "charge":
            active[ci] = [ci, what, [("load", USED), ("load", LIMIT), ("cas_used",)], 0, {}]
            ncharge += 1
        elif what == "name":
            active[ci] = [ci, what, [("load", CHARGED), ("load", NLIMIT), ("cas_charged",)], 0, {}]
            nname += 1
        elif what == "rm_size":
            active[ci] = [ci, what, [("load", USED), ("store_limit",)], 0, {}]
            nrm += 1
        elif what == "rm_nodes":
            active[ci] = [ci, what, [("load", CHARGED), ("store_nlimit",)], 0, {}]
            nrm += 1
        else:                                            # statfs: the counts first, then the
            ev = [("load", USED), ("load", CHARGED), ("load", BNONE), ("load", LIMIT)]
            if statfs3:                                  # limit words, nlimit read three times
                ev += [("load_nl", 0), ("load_nl", 1), ("load_nl", 2)]
            else:                                        # or once (the fix)
                ev += [("load", NLIMIT)]
            ev += [("statfs_check",)]
            active[ci] = [ci, what, ev, 0, {}]
            nstat += 1

    def check():
        if mem[USED] > mem[LIMIT]:
            raise Violation("used %d passed limit %d" % (mem[USED], mem[LIMIT]))
        if mem[NLIMIT] != 0 and mem[CHARGED] > mem[NLIMIT]:
            raise Violation("charged %d passed nlimit %d" % (mem[CHARGED], mem[NLIMIT]))

    for tick in range(steps):
        for ci in range(NCPU):
            if active[ci] is None and rng.random() < 0.4:
                start(ci)
        order = [ci for ci in range(NCPU) if active[ci] is not None]
        if not order:
            continue
        ci = rng.choice(order)
        op = active[ci]
        ev = op[2][op[3]]
        op[3] += 1
        if ev[0] == "load":
            op[4][ev[1]] = mem[ev[1]]
        elif ev[0] == "load_nl":
            op[4][("nl", ev[1])] = mem[NLIMIT]            # one reading of nlimit
        elif ev[0] == "statfs_check":
            used, nodes = op[4][USED], op[4][CHARGED]
            if op[4][BNONE] == 0 and op[4][LIMIT] < used:      # bfree = limit - used
                raise Violation("statfs bfree below zero: limit %d - used %d"
                                % (op[4][LIMIT], used))
            test, ffree = ((op[4][("nl", 0)], op[4][("nl", 2)]) if statfs3
                           else (op[4][NLIMIT], op[4][NLIMIT]))
            if test != 0 and ffree < nodes:                    # ffree = nlimit - nodes
                raise Violation("statfs ffree below zero: nlimit %d - nodes %d" % (ffree, nodes))
        elif ev[0] == "cas_used":
            u, lim = op[4][USED], op[4][LIMIT]
            if u < lim and mem[USED] == u:                 # the charge's compare-and-swap,
                mem[USED] = u + 1                          # against the limit it read
        elif ev[0] == "cas_charged":
            c, nl = op[4][CHARGED], op[4][NLIMIT]
            if (nl == 0 or c < nl) and mem[CHARGED] == c:
                mem[CHARGED] = c + 1
        elif ev[0] == "store_limit":
            s = rng.randint(1, LMAX)
            if mode == "raiseonly":
                ok = s >= mem[LIMIT]                       # raises or leaves; never lowers
            else:
                ok = s >= op[4][USED]                      # 989c20d8: not below what is used
            if ok:
                mem[LIMIT] = s
        elif ev[0] == "store_nlimit":
            s = rng.randint(0, LMAX)
            if mode == "raiseonly":
                ok = s == 0 or (mem[NLIMIT] != 0 and s >= mem[NLIMIT])
            else:
                ok = s == 0 or s >= op[4][CHARGED]
            if ok:
                mem[NLIMIT] = s
        if op[3] >= len(op[2]):
            active[ci] = None
        check()
    return {"charge": ncharge, "name": nname, "remount": nrm, "statfs": nstat}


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
        caught = None
        for seed in range(1, 5000):
            try:
                run_limits(seed, 800, mode="lowering")
            except Violation as v:
                caught = (seed, v)
                break
        if caught:
            print("mutant lowering: caught, seed %d: %s" % (caught[0], caught[1]))
        else:
            print("mutant lowering: NOT caught in 5000 runs")
            bad = 1
        caught = None
        for seed in range(1, 5000):
            try:
                run_limits(seed, 800, mode="raiseonly", statfs3=True)
            except Violation as v:
                caught = (seed, v)
                break
        if caught:
            print("mutant statfs3read: caught, seed %d: %s" % (caught[0], caught[1]))
        else:
            print("mutant statfs3read: NOT caught in 5000 runs")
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
    lt = {"charge": 0, "name": 0, "remount": 0, "statfs": 0}
    for s in range(seed0, seed0 + runs):
        r = run_limits(s, steps, mode="raiseonly")
        for k in lt:
            lt[k] += r[k]
    print("limits, raise-only: %d runs, %d steps each: no violation" % (runs, steps))
    print("  charges %d, node charges %d, remounts %d, statfs %d"
          % (lt["charge"], lt["name"], lt["remount"], lt["statfs"]))


if __name__ == "__main__":
    main()