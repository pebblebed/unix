# Copyright 2026 Pebblebed Management Company, LLC.
# The adaptive lock with priority lending, on executions
# (concurrency/lendlock.lean; PLAN.md, "G8"). The program is read from
# `prog_eq` there and run by model/Sem.lean's semantics on random
# schedules. Evidence beside the proofs: the checks began as what
# the four families prove of their own programs, restated of this
# one, and are theorems of this listing since (lendlock_*.lean,
# PLAN.md, G8a to G8n). The listing emits nothing yet (G8r, G8s).
#
# The checks know no pc. A CPU's role is kept beside the run from
# the instructions it executes (a ticket drawn and served, the owner
# word taken and cleared, a walk begun and ended, a thread popped),
# so the checks stand when the listing is renumbered.
#
# At every step:
#   M   mutual exclusion: the owner word is taken only when no thread
#       holds the lock (adaptive.lean, mutual_exclusion).
#   O   lock order: a ticket for a chain is drawn only above every
#       chain held, and at most two are held (lend_walk2_epoch.lean,
#       lock_order, two_chains).
#   H   a walk makes at most NLOCKS hops (hop_bound), and its
#       lend_inherit is refused at most once a hop.
#   W   a wake finds its thread BLOCKED (wake_finds_blocked).
#   G   while a thread is enrolled on a lock the lock's flag is set
#       (adaptive.lean, waiters_flagged).
#   F   while a lock's record lends, its flag is set (lendlock.lean's
#       header, (2): new, what keeps the fast path of the release
#       from leaving a loan standing).
#   C   lend.lean's counts: back <= lent, and the records that lend
#       a thread a level are counted (lent_covers).
#   N   no lending to a level that is not below NPRIO.
# Of a lock no CPU holds or waits for the chain of:
#   S   the queue: the lock has a turnstile exactly when a thread is
#       enrolled on it, marked with the lock; its count is their
#       number; each level's list, by tnext from its head, is the
#       enrolled threads queued at that level, tprev and the tail
#       agreeing; every one of them BLOCKED (turnstile2_named.lean).
# Of such a lock with no releaser of it between its clear of the
# owner word and the end of its release:
#   L   the record lends to nobody, to the owner, or to a thread in
#       transit for the lock (popped from it and neither its owner
#       nor enrolled on it again). This is the check `countmore`
#       fails: a thread that released by the fast path, still lent.
#   T   sleepers and no owner: a thread is in transit for it.
#   Q   sleepers: the record lends (lend_walk2_lends.lean,
#       quiet_lends), at a level at least as good as every sleeper's
#       (level_covers), and the effective priority of the thread
#       lent to, by its counts and base, is at least that
#       (cover_whole).
#   J   the thread lent to, if it is asleep on a lock, is queued
#       there at least as well as what it is lent, unless a walker
#       that lent to it at this lock is on its way to raise it
#       (lent_queued; the walker's count as it read it).
# With no chain held or waited for, no walk standing and no releaser
# in its release anywhere:
#   E   E1 of unwaived threads: a thread asleep on a lock is queued
#       no better than its base and the levels the records lend it
#       now, unless a waive has taken a loan from it since it
#       enrolled (lend_walk2_exact.lean, e1_unwaived).
#   U   the turnstiles are one to a thread: the threads' `ts` words
#       are a permutation.
#   C=  the counts are exact: lent - back is the number of records
#       lending the thread that level.
# With `inv`, at every step, by pc: every clause of the first
# invariant (concurrency/lendlock_inv.lean's `CpuOK` and `Chains`,
# read by concurrency/lendlock_regen.py), under its name there
# (`I:`). The clauses were run here before lendlock_step.lean proved
# them: `60 n=4 inv` and `60 n=4 deep inv` pass (2026-11-15).
# Also with `inv`, by pc, the sleeper's side (`Z:`; concurrency/
# lendlock_sleep.lean): `woke`, `asleepAbove`, `sleepSt`, `stOn`, the
# layer `PopL` (a popper's lock is its popped thread's CPU's, 273 to
# 335) and `Popped`. Run before they were proved: `20 n=4 inv` and
# `20 n=4 deep inv` pass (2026-11-16).
# Also with `inv`, by pc, the candidates and the order (`K:`;
# concurrency/lendlock_cand.lean, lendlock_order.lean): `Cand` with
# its two windows, `ownerPinned`, `LendsCand`, the clauses `tSelf`,
# `tO`, `iG`, `gNot`, `ownerRange` and `onDead`, then `xAbove`,
# `l2Above`, the lock order and the two chains by pc. Run before
# they were proved: `20 n=4 inv` and `20 n=4 deep inv` pass
# (2026-11-16). Made to fail, each on `6 n=4 deep inv`: `relWin`
# without 237, `tranWin` without the spin (18 to 21) or without the
# sleep loop, `tO` to 137, `tSelf` from 41, `gNot` at 43, `iG` at 42,
# `xAbove` from 81, `l2Above` from 159. Not made to fail there:
# `ownerPinned` to 163 (the owner would have to leave between the
# walker's drop of the chain and its next instruction).
# Also with `inv`, by pc, the levels (`Y:`; concurrency/
# lendlock_level.lean): every clause of `LevCpu` (the scans' loop
# invariants in the `on` and `tpri` words, what a lend leaves in the
# record, the pop's thread), `Lev` with its two windows, and that 105
# and 312 are not reached. Run before they were proved: `20 n=4 inv`
# and `20 n=4 deep inv` pass (2026-11-16). Made to fail with
# `mut=NAME`, each on `12 n=4 deep inv stall=0.02`: `win78` (the
# blocker's window from 79), `win134` (the walker's to 133), `raised`
# (the raised window from 214), `queued` (a thread counted from 77),
# `okT` (128 whatever `ok` says), `popB` (to 280); and `inhNone` (at
# 133, the record read as lending) on `12 n=4 inv`. Not made to
# fail: `win90` (the window of a walker at a lock not its own, to 89:
# at 88 to 90 the record lends to nobody, so the clause is empty
# there and the window is kept as the family has it) and `scanned`
# (to 153: nothing is written between 152 and 153).
# Also with `inv`, by pc, the record and the counts (`R:`;
# concurrency/lendlock_cover.lean, lendlock_count.lean): `CovOK`, what
# a CPU knows of the record it is at inside lend_return, lend_inherit
# and lend_waive, and what a caller has of them (`good`, `ok`, `own`:
# hop_lends, own_lent; `never`: the second lend_inherit of a hop is
# not refused); the levels in hand; and the counts' equation, lent =
# back + the records that lend the thread that level + the CPUs
# between a count and its words (`J`, `jcount`). And a lock with
# sleepers lends (`B:`; concurrency/lendlock_busy.lean,
# lendlock_none.lean): `lends` (a lock with a thread enrolled lends,
# or a releaser of it is clearing, or a holder of its chain is in a
# window), the clauses of `UcOK` (`busy` to `relDone`), the release's
# second scan (`e4` to `ed`: the levels below `q` are empty) and
# `enrolledQueued`. Run before they were proved: `20 n=4 inv`, `20
# n=4 deep inv` and `8 deep inv stall=0.02` pass (2026-11-16). Made to
# fail, each on `6 n=4 deep inv`: `iRd` at 42, `none` to 119, `good`
# from 118, `own` from 82, `J` without 124 and without 118, `pLe` from
# 62, `oPos` from 87, `mine` from 115, `goodR` at 334, `relLent` from
# 317, `relDone` from 300, `hop1` at 177 whatever was read, the
# windows of `unWin` each narrowed by a pc (the release's to 316, the
# walk's to 146, the block's from 40), `clearing` without 237, `ez`
# at 310, `e4` at 311, `ed` at 303, `eb` of the level just read,
# `enrolledQueued` from 273, `dropped` at 93. Not
# made to fail there: `clearing` with the fast path in it (an excuse
# widened, which no check can refuse) and `clrx` to 91 (the releaser
# would have to be served between the walker's drop of the chain and
# its next instruction). `busy` at 32 was first stated of a lost
# compare-and-swap only; without the test it held too (a winner owns
# the lock), and is so stated.
# Also with `inv`, by pc, the walk's hop (`P:`; concurrency/
# lendlock_lends.lean): `Hop` (of a record lending to an enrolled
# thread: the thread is `Direct`, its scan of its counts at or before
# the level lent, or its level at least as good; or a walker that
# lent to it there is on its way to raise it, `HopWit`, the thread's
# count as the walker read it), and the clauses `tScan`, `mlRd`,
# `e1Rd`, `qRd` and `upL`. Stronger than `J:`, which asks it only of a quiet lock and
# a thread asleep. Run before they were proved: `20 n=4 inv`, `20
# n=4 deep inv` and `8 deep inv stall=0.02` pass (2026-11-16). Made
# to fail with `mut=NAME`, each on `6 n=4 deep inv stall=0.02`:
# `hopA` (the window from 120), `hopB` (to 211), `hopW` (without the
# wait for the hop's chain, 168 to 175), `dq78` (`queued` from 77),
# `e1Rd` (at 177), `upL` (from 184). `hopStale` (a witness whatever its count) is the
# excuse widened and passes: not evidence.
# Also with `inv`, by pc, E1 of unwaived threads and its invariant
# (`X:`; concurrency/lendlock_epoch.lean, lendlock_hopn.lean,
# lendlock_warr.lean, lendlock_exact.lean): the marks `W` of a run
# (`mark_waived`: a waive, 134, marks the thread its record lends to;
# a thread's own enrolment, 38, clears its mark unless a walker stands
# at 135 with the thread in `i`); the count a walker read (`e0le`,
# `e1rd`, `passed`, `tS`); the hop's invariant with the narrow witness
# (`hopn`: a record lending to an enrolled thread has that thread not
# past the record's level in its scan, or a walker that lent on its
# way to raise it, the thread's count as that walker read it); and,
# of the threads not in `W`: `owed`, `stands`, `bs`, `bk`, `warr`
# (each level in hand warranted) and `E1` itself with its two windows,
# at every step. A thread in `W` is checked for none of these six.
# Run before they were proved: `6 n=4 inv`, `12 n=4 deep inv` and
# `8 deep inv stall=0.02` pass (2026-11-16; 3.9 million steps, 2212
# blocks, 60 hops, 18 waives). Made to fail with `mut=NAME`, each on
# `6 n=4 deep inv`: `dq` (the queued level from 77), `pe` (from 121),
# `wit120` (a fresh lender no witness at 119), `hop125` (E1's hopping
# window from 125). NOT made to fail there, and why: `hopw119` (a
# window widened); `passed` (at 178 too: the thread would have to
# enrol again between the walker's two reads of its count); `owed`,
# `counted` and `nomark` (a waive that marks nobody): in these runs no
# enrolled thread is ever marked (`marked` 0, `e1_waived` 0), as in
# the family's (lend_walk2_sim.py reaches a marked sleeper only by its
# hand schedule, `waive`), so of a waived thread the runs here check
# nothing and the clauses that speak of marks are proved, not run.
# Nor `late213` (the witness's range one pc longer), `ts63` (`tS` one
# pc longer) and `nomarks` (the six checked of marked threads too):
# three more that only a marked sleeper or an unreached pc would
# show. The run prints `marked`, the instants at which a marked
# thread sleeps enrolled, and `excess`, those at which it has no
# warrant: both 0 in every run above.
# With `view`, at every step: the queue's words and each CPU's
# tracked locals are those of a state of concurrency/turnstile2.lean's
# program run beside the listing, two agents to a CPU (`V:`;
# concurrency/lendlock_view_sim.py has the plan and the relation,
# concurrency/lendlock_view_step.lean the proof). `40 n=4 view` and
# `40 n=4 deep view` pass (2026-11-16).
# With `order`, across every step (`X:`; concurrency/lendlock_fifo.lean
# and lendlock_wake.lean): the queue's order. A lock's waiters are its
# levels' lists, best level first. Of a thread at place p of level q of
# a lock with r threads on better levels: a pop of the lock (272)
# takes it when p + r = 0, and else takes one from a better level (r
# less one, the popper's level better than q) or, r being 0, the head
# of its own (p less one); a link into a better level of the lock (the
# block's, 73 and 75, or a move's, 208 and 210) makes r one more;
# nothing else raises r, nothing raises p, and it leaves level q
# otherwise only by its own move's unlink (197, 199). The pop takes
# the first waiter. A move is to a strictly better level (of every
# CPU: at 184 `q` is the thread's `tpri`; at 185 and from 189 to 212
# `p` is below it; from 191 to 203 `p` is below `q`). And the releases: while a lock has a
# waiter, a CPU that has cleared the lock's owner word is in flight
# (236; 237 with the flag read as set; 240 to 259; 260 with a
# turnstile read; 263 to 272) until its pop, and 274 is not reached.
# Run before they were proved: `40 n=4 order`, `40 n=4 deep order`
# and `20 n=4 deep order stall=0.02` pass (2026-11-16).
# More than four CPUs (PLAN.md, G8k): the default n is 2, 3, 4, 4, 6
# or 8, eight the kernel's MAX_CPUS; `20 n=8 view`, `20 n=8 deep
# view`, `20 n=8 order`, `20 n=8 deep order` and `10 n=8 inv` pass
# (2026-11-16), on the listing before G8k too: the move's thread is
# a lending thread, its id at most n.
# With `rank`, across every step (`R:`; concurrency/lendlock_rank.lean
# and lendlock_bound.lean; PLAN.md, "G8m"): the liveness ranking. Of
# every CPU busy before the step (from the block path's first
# instruction to its release of its lock's chain; from a release's
# clear of the owner word to its release of the chain): its rank is
# positive and within LEND_OWN * (n + 1) ^ NLOCKS; if it holds a chain
# or has the ticket being served there, within that chain's tenure,
# LEND_OWN * (n + 1) ^ (NLOCKS - chain); the step does not raise it;
# and a step of the CPU it waits on (itself, or, while it waits for a
# chain unserved, whom the CPU with the ticket being served there
# waits on, which must exist) lowers it. The rank's table is computed
# here (`rank ranktable` prints it) and must be the one
# lendlock_rank.lean states. Run before they were proved: `30 n=4
# rank`, `30 n=4 deep rank`, `16 n=4 deep rank stall=0.02` and `10
# deep rank` pass (2026-11-16; 12.9 million steps, 7393 blocks, 173
# hops; of 1.39 million steps of an awaited CPU, 230 thousand were of
# a CPU other than the one waiting). Made to fail with
# `mut=NAME`, each on `6 n=4 deep rank stall=0.02`: `flat` (a tenure
# the same at every chain), `nofut` (a walk's rank without the waits
# above it), `nowaiter` (a CPU waiting ahead costs nothing until it
# is served), `selfaw` (a waiter awaits itself).
# With `waive` or `waive=owed`: no random run, the hand schedule
# above waive_schedule, which leaves a marked thread asleep with no
# warrant (PLAN.md, "G8h", LEFT; "G8m"). `inv` is on in it, and
# `rank` may be.
# From the repository root:
#   python3 concurrency/lendlock_sim.py [runs] [n=4] [steps=N]
#       [seed=N] [stall=P] [deep] [inv] [view] [order] [rank]
#       [mut=NAME] [waive | waive=owed]
#       [countmore | noreturn | nocount | nowaive | fifo]
#       [recycle=keep | recycle=zero]
# `recycle` (PLAN.md, "G8s"): the kernel recycles a thread's record
# and the listing has no exit. A thread at rest (at one of the test's
# choices, holding and awaiting no lock, enrolled nowhere, not in
# transit, lent to by no record, its counts equal) is what an exited
# thread's record is when the reaper hands it on, and a new thread
# in the record differs from the old one going on only in the words
# the recycling resets. `recycle=keep` is threads/thread_alloc_unit.c
# as it is, the enrolment count kept: every such instant is counted
# (`recycled`) and nothing is written, so the run is the plain run.
# `recycle=zero` zeroes the count there, which is what zeroing the
# whole record would do: a mutant. Random runs do not catch it (a
# walker past its first hop whose thread comes to rest is rare: `16
# n=4 deep inv recycle=zero` is to be read with its `recycled` count
# and no failure is no evidence); the hand schedule does:
#   python3 concurrency/lendlock_sim.py recycled recycle=keep
#   python3 concurrency/lendlock_sim.py recycled recycle=zero
# (see recycle_schedule below; 2026-11-16: kept, the walker is
# refused and every check holds; zeroed, `e0le` fails at the zeroing
# and, the run going on, a thread of base 3 is raised to level 0
# with no warrant but its base).
# The variants edit the program after it is read; each line is with
# `60 n=4` (2026-11-15):
#   countmore  the wake's last instruction (more = 1 while the record
#              lends) becomes a no-op: adaptive.lean's abstract
#              `more`, the count of sleepers alone. Must fail, and
#              does: `L:`, seed 3000, step 10726, lock 1 lends to a
#              thread that released it by the fast path. (`F:` is
#              off in this variant: it is the clause the instruction
#              keeps, and fails first.)
#   noreturn   the block path's lend_return is skipped. Must fail,
#              and does: `O:`, seed 3000, step 23670, the walk reads
#              its own thread as the inheritor and asks for the
#              chain lock it holds.
#   nowaive    after a refusal the walk does not waive. Must fail,
#              and does: `H:`, seed 3000, step 14073, the second
#              lend_inherit refused.
#   fifo       the block queues at level 0 whatever it read. Must
#              fail, and does: `E:`, seed 3000, step 6017.
#   nocount    the walker's comparison of the count is dropped (the
#              walk of lend_walk2.lean's `prog0`). Not must-fail:
#              the excess it allows needs lend_walk2_sim.py's `hold`
#              to be reached and no check here failed in `100 n=4
#              deep nocount`. Listed so that the figure is on record.
# `deep` biases the simulator's choices (not the program) towards a
# chain of blocked owners: a thread asks for the lock above its top,
# and starts at lock id mod NLOCKS + 1 with base level (id + 1) mod
# NPRIO. A holder taken off its CPU (RUNNABLE) is stalled 20 to 400
# steps, so that spinners see it and block; `stall=P` stalls any CPU
# 50 to 1500 steps with probability P a step.
# The plain run passes with every check (2026-11-15): `150 n=4`,
# 22.5 million steps, 13417 blocks, 147 hops, 266 waives, the cover
# held at 6.1 million quiet locks with sleepers and E1 of 5.4 million
# sleepers; `150 n=4 deep`, 14703 blocks, 561 hops, the cover at
# 19.2 million, lent_queued excused by its walker 16872 times, E1 of
# 13.6 million. No thread asleep was waived in either (`e1_waived`
# 0): w13's schedule is not reached by random runs here either.
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lendlock.lean')
NPRIO, NLOCKS = 4, 3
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
    if t.startswith('"'): return t[1:-1], i + 1
    if t.isdigit(): return int(t), i + 1
    return (t,), i + 1

def load_prog():
    text = open(SRC).read()
    text = text[text.index('theorem prog_eq'):text.index('theorem prog_storeKinds')]
    prog = []
    for line in text.splitlines():
        m = re.match(r'\s*(\.\w+.*?),?\s*-- (\d+)\s*$', line)
        if not m: continue
        toks = tokenize(m.group(1)); head = toks[0]; i = 1; args = []
        while i < len(toks):
            x, i = parse_term(toks, i); args.append(x)
        assert int(m.group(2)) == len(prog)
        prog.append((head,) + tuple(args))
    return prog

ARGS = sys.argv[1:]
RUNS = int(ARGS[0]) if ARGS and ARGS[0].isdigit() else 16
OPTS = set(a for a in ARGS if not a.isdigit())
PROG = load_prog(); N = len(PROG)
SEED0, STEPS, STALL, NFIX = 3000, 150000, 0.004, 0
for o in OPTS:
    if o.startswith('seed='): SEED0 = int(o[5:])
    if o.startswith('steps='): STEPS = int(o[6:])
    if o.startswith('stall='): STALL = float(o[6:])
    if o.startswith('n='): NFIX = int(o[2:])
DEEP = 'deep' in OPTS
RECYCLE = ([o[8:] for o in OPTS if o.startswith('recycle=')] or [None])[0]
WAIVE = bool(OPTS & {'waive', 'waive=owed'})
RSCHED = 'recycled' in OPTS
if WAIVE or RSCHED: OPTS.add('inv')
INVCL = None
if 'inv' in OPTS:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    sys.dont_write_bytecode = True
    import lendlock_regen
    lendlock_regen.roles_text()
    INVCL = lendlock_regen.load_clauses()
    assert [d['name'] for d in INVCL] == list(lendlock_regen.PY)

VIEW = None
if 'view' in OPTS:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    sys.dont_write_bytecode = True
    import lendlock_view_sim as VIEW

ORDER = 'order' in OPTS
RANK = 'rank' in OPTS

V = lambda x: ('.var', x)
def find(pred, what):
    out = [pc for pc, ins in enumerate(PROG) if pred(ins)]
    assert out, what
    return out

# The variants.
if 'countmore' in OPTS:
    pcs = find(lambda i: i == ('.load', 'i', ('Ref.at', 'inh', V('ts'))), 'the wake\'s read of the record')
    pc = pcs[-1]
    assert PROG[pc + 1][0] == '.br' and PROG[pc + 2] == ('.assign', 'more', ('.lit', 1))
    PROG[pc + 2] = ('.prim', 'nothing')
if 'noreturn' in OPTS:
    pc = find(lambda i: i == ('.fetchAdd', '_', ('Ref.at', 'ep', V('self')), ('.lit', 1)), 'the count')[0]
    assert PROG[pc + 3] == ('.load', 'i', ('Ref.at', 'inh', V('ts')))
    end = pc + 3
    while PROG[end] != ('.load', 'b', ('Ref.at', 'base', V('self'))): end += 1
    for q in range(pc + 3, end): PROG[q] = ('.jmp', end)
if 'nocount' in OPTS:
    pc = find(lambda i: i[0] == '.br' and i[1][0] == '.or', 'the comparison')[0]
    PROG[pc] = ('.br', PROG[pc][1][2], PROG[pc][2])
if 'nowaive' in OPTS:
    pcs = find(lambda i: i == ('.fetchAdd', '_', ('Ref.at', 'back', ('.add', ('.mul', V('i'), ('.lit', 4)), V('e'))), ('.lit', 1)), 'the waive')
    for pc in pcs:
        assert PROG[pc - 1] == ('.xchg', '_', ('Ref.at', 'inh', V('ts')), ('.sym', 'THREAD_NONE', 0))
        PROG[pc - 1] = ('.prim', 'nothing'); PROG[pc] = ('.prim', 'nothing')
if 'fifo' in OPTS:
    pc = find(lambda i: i == ('.assign', 'p', V('r')), 'the level read')[0]
    PROG[pc] = ('.assign', 'p', ('.lit', 0))

class Bad(Exception): pass

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.cpu': return c['id']
    if h == '.sym': return e[2]
    raise ValueError(e)

def evc(c, k):
    h = k[0]
    if h == '.tt': return True
    if h == '.eq': return ev(c, k[1]) == ev(c, k[2])
    if h == '.ne': return ev(c, k[1]) != ev(c, k[2])
    if h == '.lt': return ev(c, k[1]) < ev(c, k[2])
    if h == '.and': return evc(c, k[1]) and evc(c, k[2])
    if h == '.or': return evc(c, k[1]) or evc(c, k[2])
    raise ValueError(k)

def ref(c, r): return (r[1], ev(c, r[2]))

def exec1(s, k, v, stats):
    g, c = s['g'], s['cpu'][k]
    ins = PROG[c['pc']]; h = ins[0]; l = c['l']; nxt = c['pc'] + 1
    me = c['id'] + 1
    if h == '.assign':
        if ins[1] == 'ok' and ev(c, ins[2]) == 0 and c['walk']:
            c['refused'] += 1; stats['refused'] += 1
            if c['refused'] > 1: raise Bad('H: lend_inherit refused after a waive')
        if ins[1] == 'x':
            if ins[2] == V('l'): c['walk'] = 1; c['hops'] = 0; c['hopw'] = None; stats['walks'] += 1
            else: stats['hops'] += 1; c['hopw'] = None
        if ins == ('.assign', 'ch', V('l')): c['walk'] = 0; c['hopw'] = None    # the walk is over
        if ins == ('.assign', 'top', V('nb')): c['clearing'] = 0                # the release is over
        if ins == ('.assign', 'top', V('l')) and c['clearing']: raise Bad('a take inside a release')
        l[ins[1]] = ev(c, ins[2])
    elif h == '.load':
        if ins[1] == 'o' and ins[2][1] == 'owner':
            c['hops'] += 1; c['refused'] = 0
            if c['hops'] > NLOCKS: raise Bad('H: a walk of more than NLOCKS hops')
        l[ins[1]] = g.get(ref(c, ins[2]), 0)
        if ins[1] == 'e0' and c['hopw']: c['hopw'] = c['hopw'][:2] + (l['e0'], None)
        if ins[1] == 'l2' and c['hopw']: c['hopw'] = c['hopw'][:3] + (l['l2'],)
        if ins[1] == 'w' and ins[2][1] == 'waiters' and l['w'] == 0: stats['fast'] += 1
    elif h == '.store':
        g[ref(c, ins[1])] = ev(c, ins[2])
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
        if r[0] == 'lk_next':
            if any(b >= r[1] for b in c['held']): raise Bad(f'O: chain {r[1]} wanted under {c["held"]}')
            c['held'].append(r[1])
            if len(c['held']) > 2: raise Bad('O: three chain locks')
        if r[0] == 'lk_owner': c['held'].remove(r[1])
        if r[0] == 'lent':
            if r[1] % NPRIO != ev(c, V('p')) or ev(c, V('p')) >= NPRIO: raise Bad('N: a level not below NPRIO')
            if c['walk']: c['hopw'] = (l.get('t', 0), l.get('x', 0), None, None)
        if r[0] == 'back' and ins[2][2][1][1] == V('i'):
            s['waived'].add(r[1] // NPRIO); stats['waives'] += 1
    elif h == '.cas':
        r = ref(c, ins[2]); old = g.get(r, 0)
        if r[0] == 'state':
            if old != BLOCKED: raise Bad(f'W: wake of a thread in state {old}')
            stats['wakes'] += 1
        if old == ev(c, ins[3]):
            g[r] = ev(c, ins[4])
            if r[0] == 'owner':
                for d in s['cpu']:
                    if r[1] in d['own']: raise Bad(f'M: lock {r[1]} taken while held')
                c['own'].append(r[1]); s['transit'].pop(me, None); stats['takes'] += 1
        l[ins[1]] = old
    elif h == '.xchg':
        r = ref(c, ins[2]); old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
        if r[0] == 'owner':
            if old != me: raise Bad('M: a release by a thread that is not the owner')
            c['own'].remove(r[1]); c['clearing'] = r[1]
        if r[0] == 'on':
            if g[r] == 0: s['transit'][r[1]] = old; stats['pops'] += 1
            else: s['transit'].pop(me, None); s['waived'].discard(me); stats['blocks'] += 1
        if r[0] == 'state':
            if g[r] == BLOCKED: c['asleep'] = 1
            if g[r] == RUNNING: c['asleep'] = 0
            if g[r] == RUNNABLE: c['stall'] = random.randrange(20, 400)
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def lent(g, t, p): return g.get(('lent', t * NPRIO + p), 0)
def back(g, t, p): return g.get(('back', t * NPRIO + p), 0)

def epri(g, t):
    b = g.get(('base', t), 0)
    for q in range(b):
        if back(g, t, q) != lent(g, t, q): return q
    return b

def check_sleep(s, n):
    """The sleeper's side (concurrency/lendlock_sleep.lean), by pc."""
    g = s['g']; cpus = s['cpu']
    for k, c in enumerate(cpus):
        pc, l, me = c['pc'], c['l'], k + 1
        on, st = g.get(('on', me), 0), g.get(('state', me), 0)
        if (pc <= 38 or pc >= 224) and on: return f'woke: cpu {k} pc {pc}'
        if on and not (39 <= pc <= 223 and on == l.get('l', 0)): return f'asleepAbove: cpu {k} pc {pc}'
        if 218 <= pc <= 223 and on and st != BLOCKED: return f'sleepSt: cpu {k} pc {pc}'
        if pc in (220, 223) and l.get('st2', 0) != BLOCKED and (on or st == BLOCKED):
            return f'stOn: cpu {k} pc {pc}'
        if 273 <= pc <= 335:
            t = l.get('wk', 0) if 290 <= pc <= 298 else l.get('t', 0)
            if not 1 <= t <= n: return f'popL: cpu {k} pc {pc} pops {t}'
            d = cpus[t - 1]
            if d['l'].get('l', 0) != l.get('l', 0): return f'popL: cpu {k} pc {pc}'
            if not 219 <= d['pc'] <= 223 or g.get(('state', t), 0) != BLOCKED:
                return f'popped: cpu {k} pc {pc}, thread {t} at {d["pc"]}'
            if pc >= 280 and g.get(('on', t), 0): return f'popped: cpu {k} pc {pc}, on'
    return None

def levels(g, l):
    """The levels of lock `l`'s turnstile, each a list by tnext from
    its head (turnstile2_fifo.lean's `level`)."""
    tq = g.get(('lts', l), 0); out = []
    for p in range(NPRIO):
        L = []; t = g.get(('head', tq * NPRIO + p), 0)
        while t:
            if t in L: raise Bad(f'X: lock {l} level {p} is not a list')
            L.append(t); t = g.get(('tnext', t), 0)
        out.append(L)
    return out

def places(g):
    """(lock, thread) -> (level q, place p in it, r on better levels)."""
    out = {}
    for l in range(1, NLOCKS + 1):
        lv = levels(g, l); r = 0
        for q in range(NPRIO):
            for p, t in enumerate(lv[q]): out[(l, t)] = (q, p, r)
            r += len(lv[q])
    return out

def inflight(c, l):
    pc, L = c['pc'], c['l']
    return L.get('l', 0) == l and (pc == 236 or (pc == 237 and L.get('w', 0) != 0) or 240 <= pc <= 259
                                   or (pc == 260 and L.get('tq', 0) != 0) or 263 <= pc <= 272)

def order_pre(s, n):
    return (places(s['g']), [(c['pc'], dict(c['l'])) for c in s['cpu']])

def order_post(pre, s, n, k, stats):
    """The queue's order across the step CPU `k` just took."""
    pl, cpus0 = pre; pc, L = cpus0[k]; g = s['g']; c = s['cpu'][k]
    pl2 = places(g)
    lv = lambda x: L.get(x, 0)
    if c['pc'] == 274: raise Bad('X: 274 reached')
    if pc == 272:
        first = [t for (l, t), (q, p, r) in pl.items() if l == lv('l') and p + r == 0]
        if first != [lv('t')]: raise Bad(f'X: the pop takes {lv("t")}, the first waiter is {first}')
        stats['opops'] += 1
    for j, d in enumerate(s['cpu']):
        dl = lambda x: d['l'].get(x, 0)
        tp = g.get(('tpri', dl('o')), 0)
        if d['pc'] == 184 and dl('q') != tp: return_bad = f'X: cpu {j} at 184: q {dl("q")}, tpri {tp}'; raise Bad(return_bad)
        if (d['pc'] == 185 or 189 <= d['pc'] <= 212) and not dl('p') < tp:
            raise Bad(f'X: cpu {j} at {d["pc"]}: a move to level {dl("p")} from {tp}')
        if 191 <= d['pc'] <= 203 and not dl('p') < dl('q'):
            raise Bad(f'X: cpu {j} at {d["pc"]}: a move to level {dl("p")} from {dl("q")}')
    for (l, t), (q, p, r) in pl.items():
        pop = pc == 272 and lv('l') == l
        arr = ((pc in (73, 75) and lv('l') == l) or (pc in (208, 210) and lv('l2') == l)) and lv('p') < q
        mov = pc in (197, 199) and lv('l2') == l and lv('q') == q and lv('o') == t
        now = pl2.get((l, t))
        if now is None or now[0] != q:
            if pop and p + r == 0 and lv('t') == t: continue
            if mov: stats['omoves'] += 1; continue
            raise Bad(f'X: thread {t} left level {q} of lock {l} at pc {pc}')
        q2, p2, r2 = now
        if pop:
            if p + r == 0: raise Bad(f'X: the pop of lock {l} left its first waiter {t}')
            if r > 0 and not (lv('q') < q and r2 + 1 == r and p2 == p): raise Bad(f'X: pop, better level: {t} {(q, p, r)} -> {now}')
            if r == 0 and not (lv('q') == q and p2 + 1 == p and r2 == 0): raise Bad(f'X: pop, own level: {t} {(q, p, r)} -> {now}')
        elif arr:
            if not (r2 == r + 1 and p2 == p): raise Bad(f'X: arrival: {t} {(q, p, r)} -> {now}')
            stats['overtaken'] += 1
        else:
            if not (p2 <= p and r2 <= r): raise Bad(f'X: thread {t} of lock {l} at pc {pc}: {(q, p, r)} -> {now}')
    for l in range(1, NLOCKS + 1):
        if not any(x == l for (x, _) in pl): continue
        c0 = {'pc': pc, 'l': L}
        if pc == 235 and lv('l') == l and not inflight(c, l): raise Bad(f'X: a release of {l} not in flight')
        if inflight(c0, l) and not (pc == 272 or inflight(c, l)):
            raise Bad(f'X: a release of {l} in flight at {pc} leaves without a pop, to {c["pc"]}')

# The ranking (concurrency/lendlock_rank.lean; PLAN.md, "G8m"). A CPU
# is busy from the block path's first instruction (22) to its release
# of the lock's chain (33, 218) and from a release's clear of the
# owner word (236) to its release of the chain (343). Its own rank is
# a table by pc (`stat`, computed here as the longest way out and
# compared with the table lendlock_rank.lean states) and what its
# loops and its hops have left; a CPU that waits unserved for a chain
# adds the rank of every CPU ahead of it there.
W_SCAN, HOPW = 16, 256
def busy_pc(pc): return 22 <= pc <= 33 or 37 <= pc <= 218 or 236 <= pc <= 343
def wait_pc(pc): return 25 <= pc <= 29 or 171 <= pc <= 175 or 243 <= pc <= 247
SPIN_ENTER = {25: 30, 171: 176, 243: 248}
def spin_base(pc): return 25 if pc <= 29 else (171 if pc <= 175 else 243)
RK_PRE = {(24, 25): 6, (242, 243): 6, (170, 171): 6, (51, 52): W_SCAN * NPRIO, (81, 82): W_SCAN * NPRIO,
          (214, 82): W_SCAN * NPRIO, (263, 264): W_SCAN * NPRIO, (301, 302): W_SCAN * NPRIO}
RK_CREDIT = {(52, 53): W_SCAN, (100, 101): W_SCAN, (266, 267): W_SCAN, (292, 293): W_SCAN,
             (307, 308): W_SCAN, (170, 171): HOPW}

def succs(pc):
    ins = PROG[pc]
    if ins[0] == '.br': return [pc + 1, ins[2]]
    if ins[0] == '.jmp': return [ins[1]]
    return [pc + 1]

def rank_stat():
    st = [0] * (N + 1)
    for rnd in range(4 * N):
        ch = False
        for p in range(N):
            if not busy_pc(p): continue
            if wait_pc(p): v = st[SPIN_ENTER[spin_base(p)]]
            else:
                v = 1
                for q in succs(p):
                    if q >= N or not busy_pc(q): continue
                    v = max(v, st[q] + 1 + RK_PRE.get((p, q), 0) - RK_CREDIT.get((p, q), 0))
            if v != st[p]: st[p] = v; ch = True
        if not ch: return st[:N]
    raise SystemExit('rank: the table does not settle (a loop without its credit)')

def rank_table_lean():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lendlock_rank.lean')
    if not os.path.exists(path): return None
    m = re.search(r'def stat : List Nat :=\s*\[(.*?)\]', open(path).read(), re.S)
    return [int(x) for x in re.findall(r'\d+', m.group(1))]

if RANK:
    STAT = rank_stat()
    LEAN_STAT = rank_table_lean()
    if LEAN_STAT is not None and LEAN_STAT != STAT: raise SystemExit('rank: lendlock_rank.lean states another table')
    LEND_OWN = max(STAT) + 4 * W_SCAN * NPRIO + 6 + HOPW * NLOCKS
    if 'ranktable' in OPTS:
        print('LEND_OWN', LEND_OWN, 'max stat', max(STAT))
        for i in range(0, N, 16): print('  ' + ', '.join(str(x) for x in STAT[i:i + 16]) + ',')
        sys.exit(0)

RKMUT = [o[4:] for o in OPTS if o.startswith('mut=')]
def ten(n, b): return LEND_OWN * (1 if 'flat' in RKMUT else (n + 1) ** max(0, NLOCKS - b))
def fut(n, b): return 0 if 'nofut' in RKMUT else ten(n, b) - LEND_OWN
def hopG(n, lo): return HOPW * max(0, NLOCKS - lo) + fut(n, lo)

def rk_holds(c, b):
    pc, L = c['pc'], c['l']; lv = lambda x: L.get(x, 0)
    outer = 30 <= pc <= 33 or 37 <= pc <= 218
    rel = 248 <= pc <= 343
    hopnew = 176 <= pc <= 179 or 183 <= pc <= 186 or 189 <= pc <= 213
    hopold = pc == 214 or 82 <= pc <= 90 or 95 <= pc <= 162
    return ((outer or rel) and b == lv('l')) or (hopnew and b == lv('l2')) or (hopold and lv('x') != lv('l') and b == lv('x'))

def rk_wch(c): return c['l'].get('ch', 0) if 168 <= c['pc'] <= 188 else c['l'].get('b', 0)

def rk_notice(c):
    off = c['pc'] - spin_base(c['pc']); eq = c['l'].get('sv', 0) == c['l'].get('tk', 0)
    return [2, 1 if eq else 5, 4, 3, 2 if eq else 6][off]

def rk_served(g, c): return g.get(('lk_owner', rk_wch(c)), 0) == c['l'].get('tk', 0)

def rk_own(g, c, n):
    pc, L = c['pc'], c['l']; lv = lambda x: L.get(x, 0); sub = lambda a, b: max(0, a - b)
    if not busy_pc(pc): return 0
    r = STAT[pc]
    if pc in (52, 60): r += W_SCAN * sub(lv('b'), lv('q'))
    elif 53 <= pc <= 59: r += W_SCAN * sub(lv('b'), lv('q') + 1)
    if 82 <= pc <= 99: r += W_SCAN * lv('p')
    elif pc in (100, 107): r += W_SCAN * sub(lv('p'), lv('q'))
    elif 101 <= pc <= 106: r += W_SCAN * sub(lv('p'), lv('q') + 1)
    if 264 <= pc <= 294: r += W_SCAN * sub(NPRIO, lv('q'))
    if 302 <= pc <= 306: r += W_SCAN * lv('p')
    elif pc in (307, 314): r += W_SCAN * sub(lv('p'), lv('q'))
    elif 308 <= pc <= 310 or pc in (312, 313): r += W_SCAN * sub(lv('p'), lv('q') + 1)
    if 22 <= pc <= 81: r += hopG(n, lv('l'))
    elif 82 <= pc <= 170 or pc == 214: r += hopG(n, lv('x'))
    elif 171 <= pc <= 213: r += hopG(n, lv('l2'))
    if wait_pc(pc): r += rk_notice(c) if rk_served(g, c) else 6
    if 22 <= pc <= 24 or 236 <= pc <= 242: r += n * ten(n, lv('l'))
    return r

def rk_unserved(g, c): return wait_pc(c['pc']) and not rk_served(g, c)

def rk_R(s, n, j, depth=0):
    g = s['g']; c = s['cpu'][j]
    r = rk_own(g, c, n)
    if rk_unserved(g, c):
        if depth > NLOCKS: raise Bad('R: a chain of waits longer than NLOCKS')
        b = rk_wch(c); tk = c['l'].get('tk', 0)
        for k, d in enumerate(s['cpu']):
            if k == j: continue
            if rk_holds(d, b): r += rk_R(s, n, k, depth + 1)
            elif wait_pc(d['pc']) and rk_wch(d) == b and d['l'].get('tk', 0) < tk:
                r += rk_R(s, n, k, depth + 1) if rk_served(g, d) else (0 if 'nowaiter' in RKMUT else ten(n, b))
    return r

def rk_awaited(s, n, j, depth=0):
    g = s['g']; c = s['cpu'][j]
    if not rk_unserved(g, c) or 'selfaw' in RKMUT: return j
    if depth > NLOCKS: raise Bad('R: a chain of waits longer than NLOCKS')
    b = rk_wch(c)
    for k, d in enumerate(s['cpu']):
        if k != j and (rk_holds(d, b) or (wait_pc(d['pc']) and rk_wch(d) == b and rk_served(g, d))):
            return rk_awaited(s, n, k, depth + 1)
    raise Bad(f'R: cpu {j} waits for chain {b} and nobody has its ticket')

def rank_pre(s, n):
    out = []
    for j, c in enumerate(s['cpu']):
        if not busy_pc(c['pc']): out.append(None); continue
        r = rk_R(s, n, j)
        if r <= 0: raise Bad(f'R: cpu {j} busy at {c["pc"]} with rank 0')
        if r > LEND_OWN * (n + 1) ** NLOCKS: raise Bad(f'R: cpu {j} at {c["pc"]}: rank {r} above the bound')
        for b in range(1, NLOCKS + 1):
            if (rk_holds(c, b) or (wait_pc(c['pc']) and rk_wch(c) == b and rk_served(s['g'], c))) and r > ten(n, b):
                raise Bad(f'R: cpu {j} at {c["pc"]} has chain {b} with rank {r} above its tenure {ten(n, b)}')
        out.append((r, rk_awaited(s, n, j), c['pc']))
    return out

def rank_post(pre, s, n, k, stats):
    for j, x in enumerate(pre):
        if x is None: continue
        r0, aw, pc0 = x
        r1 = rk_R(s, n, j) if busy_pc(s['cpu'][j]['pc']) else 0
        if r1 > r0: raise Bad(f'R: a step of cpu {k} raises the rank of cpu {j} (at {pc0}) from {r0} to {r1}')
        if aw == k:
            if not r1 < r0: raise Bad(f'R: the awaited cpu {k} steps and the rank of cpu {j} (at {pc0}) stays {r0}')
            stats['awaited'] += 1
            if aw != j: stats['awaited_other'] += 1
        stats['ranked'] += 1

def rel_win(c):
    pc = c['pc']
    return pc == 236 or (pc == 237 and c['l'].get('w', 0) != 0) or 240 <= pc <= 256

def tran_win(g, c, me):
    pc = c['pc']
    return ((219 <= pc <= 223 and g.get(('on', me), 0) == 0) or 224 <= pc <= 225 or 13 <= pc <= 15
            or 18 <= pc <= 32 or 37 <= pc <= 47)

def cand(s, n, t, b):
    """lendlock_cand.lean's `Cand`: thread t is one lock b's record may lend to."""
    if s['g'].get(('owner', b), 0) == t: return True
    if not 1 <= t <= n: return False
    c = s['cpu'][t - 1]
    return c['l'].get('l', 0) == b and (rel_win(c) or tran_win(s['g'], c, t))

def check_cand(s, n):
    """The candidates and the order (concurrency/lendlock_cand.lean,
    lendlock_order.lean), by pc."""
    g = s['g']; cpus = s['cpu']
    for b in range(0, NLOCKS + 2):
        i = g.get(('inh', b), 0)
        if i and not cand(s, n, i, b): return f'lendsCand: lock {b} lends to {i}'
        if g.get(('owner', b), 0) > n: return f'ownerRange: lock {b}'
    for (nm, t), x in g.items():
        if nm == 'on' and x and not 1 <= t <= n: return f'onDead: {t}'
    for k, c in enumerate(cpus):
        pc, l, me = c['pc'], c['l'], k + 1
        L = lambda x: l.get(x, 0)
        if (84 <= pc <= 87 or 95 <= pc <= 159) and L('o') and not cand(s, n, L('o'), L('x')):
            return f'ownerPinned: cpu {k} pc {pc} o {L("o")} x {L("x")}'
        if (42 <= pc <= 49 or 251 <= pc <= 258) and L('t') != me: return f'tSelf: cpu {k} pc {pc}'
        if pc in (43, 252) and L('i') != g.get(('inh', L('l')), 0): return f'iG: cpu {k} pc {pc}'
        if pc in (44, 253) and g.get(('inh', L('l')), 0) == me: return f'gNot: cpu {k} pc {pc}'
        if (110 <= pc <= 135 or 139 <= pc <= 157) and L('t') != L('o'): return f'tO: cpu {k} pc {pc}'
        if 82 <= pc <= 214 and not L('l') <= L('x'): return f'xAbove: cpu {k} pc {pc}'
        if 160 <= pc <= 213 and not (L('l2') == 0 or L('x') < L('l2')): return f'l2Above: cpu {k} pc {pc}'
        # The order by pc: the chains held (lendlock_inv.lean's Holds)
        # are below the chain waited for; of two held the lower is `l`.
        held = set()
        if 30 <= pc <= 33 or 37 <= pc <= 218 or 248 <= pc <= 343: held.add(L('l'))
        if 176 <= pc <= 179 or 183 <= pc <= 186 or 189 <= pc <= 213: held.add(L('l2'))
        if (pc == 214 or 82 <= pc <= 90 or 95 <= pc <= 162) and L('x') != L('l'): held.add(L('x'))
        if 25 <= pc <= 29 or 171 <= pc <= 175 or 243 <= pc <= 247:
            w = L('ch') if 168 <= pc <= 188 else L('b')
            if any(b >= w for b in held): return f'lockOrder: cpu {k} pc {pc} holds {held} waits {w}'
        if len(held) == 2 and not (min(held) == L('l') and (30 <= pc <= 33 or 37 <= pc <= 218)):
            return f'twoChains: cpu {k} pc {pc} holds {held}'
        if len(held) > 2: return f'twoChains: cpu {k} pc {pc} holds {held}'
    return None

LVMUT = [o[4:] for o in OPTS if o.startswith('mut=')]

def lending_win(c, b):
    pc, L = c['pc'], c['l']
    lo = 79 if 'win78' in LVMUT else 78
    hi = 133 if 'win134' in LVMUT else 134
    if lo <= pc <= 81 and L.get('l', 0) == b: return True
    return (82 <= pc <= hi and L.get('x', 0) == b and
            (L.get('x', 0) == L.get('l', 0) or pc <= (89 if 'win90' in LVMUT else 90) or 95 <= pc))

def raised_win(c, b):
    lo = 214 if 'raised' in LVMUT else 213
    return lo <= c['pc'] <= 214 and c['l'].get('l2', 0) == b

def check_level(s, n):
    """The levels (concurrency/lendlock_level.lean), by pc: the scans'
    loop invariants in the `on` and `tpri` words, what a lend leaves
    in the record, the clause `Lev` with its two windows, and the pop."""
    g = s['g']; cpus = s['cpu']
    G = lambda nm, i: g.get((nm, i), 0)
    def sc(b, p):
        return all(p <= G('tpri', w) for (nm, w), x in g.items() if nm == 'on' and x == b)
    for k, c in enumerate(cpus):
        pc, l = c['pc'], c['l']
        L = lambda x: l.get(x, 0)
        x, ll, p, q = L('x'), L('l'), L('p'), L('q')
        bad = lambda nm: f'{nm}: cpu {k} pc {pc}'
        if 96 <= pc <= 107 and L('tq') != G('lts', x): return bad('tqW')
        if (100 <= pc <= 103 or pc == 107) and not sc(x, q): return bad('scanQ')
        if pc == 106 and not sc(x, q + 1): return bad('scanQ1')
        if pc == 102 and L('h') == 0 and not sc(x, q + 1): return bad('hZ')
        if (pc == 97 or pc == 104 or 108 <= pc <= (153 if 'scanned' in LVMUT else 152)) and not sc(x, p): return bad('scanned')
        if ((pc in (86, 87) and L('o') == 0) or 88 <= pc <= 90 or (91 <= pc <= 93 and x == ll) or pc == 131
                or ('inhNone' in LVMUT and (91 <= pc <= 93 or pc == 133))) and G('inh', x) != 0:
            return bad('inhNone')
        if pc == 121 and L('e') != G('tepri', x): return bad('eRd')
        if pc == 113 and L('ok') != 0: return bad('okZ')
        if (118 <= pc <= 119 or 124 <= pc <= 127 or (pc == 128 and L('ok') != 0)
                or ('okT' in LVMUT and pc == 128)) and not G('tepri', x) <= p:
            return bad('okT')
        if pc == 130 and L('i') != G('inh', x): return bad('iW')
        if pc == 147 and not G('tepri', x) <= p: return bad('tepP')
        if pc == 214 and (x != L('l2') or x == ll): return bad('xL2')
        if pc in (105, 312): return bad('dead')
        if 303 <= pc <= 314 and L('tq') != G('lts', ll): return bad('tqR')
        if (307 <= pc <= 310 or pc == 314) and not sc(ll, q): return bad('scanRq')
        if pc == 313 and not sc(ll, q + 1): return bad('scanR1')
        if pc == 309 and L('h') == 0 and not sc(ll, q + 1): return bad('hZR')
        if (pc == 304 or pc == 311 or 315 <= pc <= 329) and not sc(ll, p): return bad('scannedR')
        if pc == 324 and not G('tepri', ll) <= p: return bad('tepR')
        if (pc == 265 and L('t') != 0) or 269 <= pc <= (280 if 'popB' in LVMUT else 279):
            t = L('t')
            if G('on', t) != ll or not sc(ll, G('tpri', t)): return bad('popB')
    for b in range(1, NLOCKS + 1):
        if G('inh', b) == 0: continue
        if any(lending_win(c, b) or raised_win(c, b) for c in cpus): continue
        lo = 77 if 'queued' in LVMUT else 78
        for k, c in enumerate(cpus):
            if G('on', k + 1) == b and lo <= c['pc'] <= 223 and not G('tepri', b) <= G('tpri', k + 1):
                return f'Lev: lock {b} lends {G("tepri", b)}, thread {k + 1} at {G("tpri", k + 1)}, pc {c["pc"]}'
def jcount(c, t, p):
    """lendlock_count.lean's `J`: what a CPU holds of the count of
    thread t at level p that its record's words do not show."""
    pc = c['pc']; L = lambda x: c['l'].get(x, 0)
    if pc in (117, 118, 123, 146, 147, 152, 323, 324, 329) and t == L('t') and p == L('p'): return 1
    if pc in (48, 124, 153, 257, 330) and t == L('t') and p == L('e'): return 1
    if pc == 135 and t == L('i') and p == L('e'): return 1
    return 0

def check_cover(s, n):
    """The record and the counts (concurrency/lendlock_cover.lean,
    lendlock_count.lean), by pc."""
    g = s['g']; cpus = s['cpu']
    inh = lambda b: g.get(('inh', b), 0)
    tep = lambda b: g.get(('tepri', b), 0)
    for k, c in enumerate(cpus):
        pc, l, me = c['pc'], c['l'], k + 1
        L = lambda x: l.get(x, 0)
        ts = L('ts')
        if pc in (43, 45, 46, 47, 111, 114, 115, 130, 132, 133, 134, 140, 144, 252, 254, 255, 256, 317, 320,
                  321) and L('i') != inh(ts):
            return f'iRd: cpu {k} pc {pc}'
        if pc in (114, 115, 144, 320, 321) and not (L('i') == 0 or L('i') == L('t')): return f'iOk: cpu {k} pc {pc}'
        if (45 <= pc <= 47 or 254 <= pc <= 256) and L('i') != L('t'): return f'iMine: cpu {k} pc {pc}'
        if 132 <= pc <= 135 and L('i') == 0: return f'iPos: cpu {k} pc {pc}'
        if (116 <= pc <= 118 or pc == 131 or 135 <= pc <= 140 or 144 <= pc <= 147 or 322 <= pc <= 324) and inh(ts):
            return f'none: cpu {k} pc {pc}'
        if 141 <= pc <= 143 or 149 <= pc <= 154: return f'never: cpu {k} pc {pc}'
        if pc in (118, 124, 147, 324, 330) and tep(ts) != L('p'): return f'tepEq: cpu {k} pc {pc}'
        if (120 <= pc <= 124 or 326 <= pc <= 330) and inh(ts) != L('t'): return f'mine: cpu {k} pc {pc}'
        if (121 <= pc <= 123 or 327 <= pc <= 329 or pc in (47, 256, 134)) and L('e') != tep(ts):
            return f'eRd: cpu {k} pc {pc}'
        if 95 <= pc <= 214 and L('o') == 0: return f'oPos: cpu {k} pc {pc}'
        if 88 <= pc <= 93 and L('o') != 0: return f'oNone: cpu {k} pc {pc}'
        if 63 <= pc <= 218 and not L('p') <= L('r'): return f'pLe: cpu {k} pc {pc}'
        if pc == 214 and L('x') == L('l'): return f'moved: cpu {k} pc {pc}'
        x = L('x')
        if (pc == 119 or 125 <= pc <= 127 or pc == 148 or 155 <= pc <= 159 or
                (160 <= pc <= 162 and x != L('l')) or (pc in (113, 128) and L('ok') != 0)):
            if not (inh(x) == L('o') and tep(x) <= L('p')): return f'good: cpu {k} pc {pc}'
        if pc == 325 or 331 <= pc <= 333:
            if not (inh(ts) == L('t') and tep(ts) <= L('p')): return f'goodR: cpu {k} pc {pc}'
        if (160 <= pc <= 214 or (82 <= pc <= 159 and x != L('l')) or
                (215 <= pc <= 218 and (x != L('l') or L('o') != 0))):
            if not (inh(L('l')) != 0 and tep(L('l')) <= L('r')): return f'own: cpu {k} pc {pc}'
        # the counts' levels
        if 316 <= pc <= 333 and not L('p') < NPRIO: return f'pBR: cpu {k} pc {pc}'
        if (47 <= pc <= 48 or 121 <= pc <= 124 or 134 <= pc <= 135 or 256 <= pc <= 257 or
                327 <= pc <= 330) and not L('e') < NPRIO: return f'eB: cpu {k} pc {pc}'
    for b in range(0, NLOCKS + 3):
        if tep(b) >= NPRIO: return f'tepB: {b}'
        if inh(b) and not 1 <= b <= NLOCKS: return f'inhR: {b}'
    for t in range(1, n + 2):
        for p in range(NPRIO):
            ls = sum(1 for b in range(1, NLOCKS + 1) if inh(b) == t and tep(b) == p)
            js = sum(jcount(c, t, p) for c in cpus)
            if lent(g, t, p) != back(g, t, p) + ls + js:
                return f'cnt: thread {t} level {p}: lent {lent(g, t, p)} back {back(g, t, p)} locks {ls} cpus {js}'
    return None

def clearing(c):
    """lendlock_busy.lean's `clearing`: cleared the owner word, bound
    for the chain and not yet served."""
    pc = c['pc']
    return pc == 236 or (pc == 237 and c['l'].get('w', 0) != 0) or 240 <= pc <= 247

def un_win(c, b):
    """lendlock_busy.lean's `unWin`: holds b's chain and has not done
    what leaves b's record lending."""
    pc = c['pc']; L = lambda x: c['l'].get(x, 0)
    return ((37 <= pc <= 81 and L('l') == b) or
            (82 <= pc <= 147 and L('x') == b and (L('x') == L('l') or pc <= 90 or 95 <= pc)) or
            ((248 <= pc <= 317 or 320 <= pc <= 324) and L('l') == b))

def check_lends(s, n):
    """A lock with sleepers lends (concurrency/lendlock_busy.lean), by pc."""
    g = s['g']; cpus = s['cpu']
    inh = lambda b: g.get(('inh', b), 0)
    own = lambda b: g.get(('owner', b), 0)
    clr = lambda b: any(clearing(c) and c['l'].get('l', 0) == b for c in cpus)
    enr = lambda b: any(g.get(('on', t), 0) == b for t in range(1, n + 1))
    for b in range(1, NLOCKS + 1):
        if enr(b) and not (inh(b) or clr(b) or any(un_win(c, b) for c in cpus)):
            return f'lends: lock {b} has a sleeper, lends to nobody, and nobody is at work'
    for k, c in enumerate(cpus):
        pc, l = c['pc'], c['l']
        L = lambda x: l.get(x, 0)
        x, ll, o, l2 = L('x'), L('l'), L('o'), L('l2')
        if (pc == 32 or 37 <= pc <= 218) and not (own(ll) or clr(ll)):
            return f'busy: cpu {k} pc {pc}'
        if pc == 85 and o != 0: return f'o85: cpu {k}'
        if ((84 <= pc <= 85 and o == 0 and x == ll) or (86 <= pc <= 87 and o == 0) or 88 <= pc <= 90 or
                (pc == 93 and x == ll) or (215 <= pc <= 218 and x == ll and o == 0)) and not clr(x):
            return f'clrx: cpu {k} pc {pc}'
        if (177 <= pc <= 178 and L('ml') == l2) or 183 <= pc <= 186 or 189 <= pc <= 213:
            if not (inh(l2) or clr(l2)): return f'hop1: cpu {k} pc {pc}'
            if g.get(('waiters', l2), 0) != 1: return f'hop1: cpu {k} pc {pc}: the flag'
        if (pc == 214 or 82 <= pc <= 85) and x != ll and not (inh(x) or clr(x)): return f'hop2: cpu {k} pc {pc}'
        if (318 <= pc <= 319 or 325 <= pc <= 334) and not inh(ll): return f'relLent: cpu {k} pc {pc}'
        if 335 <= pc <= 343 and not (inh(ll) or not enr(ll)): return f'relDone: cpu {k} pc {pc}'
        if pc == 315 and L('p') >= NPRIO: return f'scan: cpu {k}: sleepers remain and no head found'
        if (pc in (261, 262) or 284 <= pc <= 286) and enr(ll): return f'noEnr: cpu {k} pc {pc}'
        if 91 <= pc <= 92 and x == ll: return f'dropped: cpu {k} pc {pc}'
        # the release's second scan (concurrency/lendlock_none.lean)
        hd = lambda u, j: g.get(('head', u * NPRIO + j), 0)
        tq, q, lt = L('tq'), L('q'), g.get(('lts', ll), 0)
        if (302 <= pc <= 309 or 312 <= pc <= 314) and L('p') != NPRIO: return f'e4: cpu {k} pc {pc}'
        if 307 <= pc <= 309 or 312 <= pc <= 314:
            if q > NPRIO: return f'eq: cpu {k} pc {pc}'
            if any(hd(tq, j) for j in range(q)): return f'eb: cpu {k} pc {pc}'
        if pc == 309 and L('h') != hd(tq, q): return f'eh: cpu {k} pc {pc}'
        if 312 <= pc <= 313 and not (q < NPRIO and hd(tq, q) == 0): return f'ez: cpu {k} pc {pc}'
        if pc in (304, 311, 315) and not (L('p') < NPRIO or lt == 0 or not any(hd(lt, j) for j in range(NPRIO))):
            return f'ed: cpu {k} pc {pc}'
        if (pc in (261, 262) or 280 <= pc <= 343) and enr(ll) and not (lt and any(hd(lt, j) for j in range(NPRIO))):
            return f'enrolledQueued: cpu {k} pc {pc}'
    return None

def hop_direct(g, c, o, e):
    """lendlock_lends.lean's `Direct`: thread o, on CPU c, has not read
    past level e in its scan of its own counts, or has its level and
    it is at least as good as e. None, or the clause that fails."""
    pc = c['pc']; L = lambda x: c['l'].get(x, 0); q = L('q')
    ln = lambda i: g.get(('lent', i), 0)
    if pc in (52, 53, 56, 60) and not q <= e: return 'scan'
    if pc == 54 and not (q <= e and (e != q or L('bk') < ln(o * NPRIO + q))): return 'bkRd'
    if pc == 55 and not (q <= e and (e != q or L('bk') != L('ln'))): return 'lnRd'
    if pc in (58, 59) and not q < e: return 'nxt'
    if pc == 61 and not L('b') <= e: return 'base'
    if pc in (57, 62) and not L('r') <= e: return 'res'
    if 63 <= pc <= 77 and not L('p') <= e: return 'lvl'
    if (77 if 'dq78' in LVMUT else 78) <= pc <= 223 and not g.get(('tpri', o), 0) <= e: return 'queued'
    return None

def hop_wit(g, c, b, o):
    """lendlock_lends.lean's `HopWit` with `Fresh`: walker c lent to o
    at b, at the level b lends, and is on its way to raise o: past its
    lend (119 to 159), or past its read of the lock o sleeps on with o
    still enrolled there (160 to 212, the walk's ways out apart); and,
    once it has read the count of o, o has not enrolled since."""
    pc = c['pc']; L = lambda x: c['l'].get(x, 0)
    if not (L('x') == b and L('o') == o and L('p') <= g.get(('tepri', b), 0)): return False
    a_lo = 120 if 'hopA' in LVMUT else 119
    b_hi = 211 if 'hopB' in LVMUT else 212
    in_a = a_lo <= pc <= 159
    in_b = ((160 <= pc <= 165 or 168 <= pc <= 178 or 183 <= pc <= 185 or 189 <= pc <= 191 or 194 <= pc <= b_hi)
            and L('l2') == g.get(('on', o), 0))
    if 'hopW' in LVMUT and 168 <= pc <= 175: in_b = False
    if not (in_a or in_b): return False
    if 'hopStale' in LVMUT: return True
    return not (159 <= pc <= 212) or L('e0') == g.get(('ep', o), 0)

def check_hop(s, n, stats):
    """The walk's hop (concurrency/lendlock_lends.lean), by pc."""
    g = s['g']; cpus = s['cpu']
    for k, c in enumerate(cpus):
        pc = c['pc']; L = lambda x: c['l'].get(x, 0)
        on_o = g.get(('on', L('o')), 0)
        if pc in (177, 178) and on_o == L('l2') and L('ml') != L('l2'): return f'mlRd: cpu {k} pc {pc}'
        if pc == (177 if 'e1Rd' in LVMUT else 178) and on_o == L('l2') and L('e1') != g.get(('ep', L('o')), 0):
            return f'e1Rd: cpu {k}'
        if (50 <= pc <= 61) and L("t") != k + 1: return f'tScan: cpu {k} pc {pc}'
        tpo = g.get(('tpri', L('o')), 0)
        if pc in (184, 191) and on_o == L('l2') and L('q') != tpo: return f'qRd: cpu {k} pc {pc}'
        if (pc == (184 if 'upL' in LVMUT else 185) or 189 <= pc <= 212) and on_o == L('l2') and not L('p') < tpo:
            return f'upL: cpu {k} pc {pc}'
    for b in range(1, NLOCKS + 1):
        i = g.get(('inh', b), 0)
        if not (1 <= i <= n) or g.get(('on', i), 0) == 0: continue
        d = hop_direct(g, cpus[i - 1], i, g.get(('tepri', b), 0))
        if d is None: continue
        if not any(hop_wit(g, c, b, i) for c in cpus):
            return f'hop ({d}): lock {b} lends {g.get(("tepri", b), 0)} to {i}, at pc {cpus[i - 1]["pc"]}, no witness'
        stats['hopwit'] += 1
    return None

def check_warr(s, n):
    """E1 of unwaived threads and its invariant (concurrency/
    lendlock_epoch.lean, lendlock_hopn.lean, lendlock_warr.lean,
    lendlock_exact.lean), by pc: the count's facts (`EpCpu`), the
    hop's invariant with the narrow witness (`WHop`), the loans that
    stand, the waive's owed count, each level a thread has in hand
    warranted (`Xa`), and E1 itself, of the threads not in `W`."""
    g = s['g']; cpus = s['cpu']; W = s['W']
    G = lambda nm, i: g.get((nm, i), 0)
    mut = lambda m: m in LVMUT
    def read_e0(pc): return 159 <= pc <= 178 or 183 <= pc <= 185 or 189 <= pc <= 212
    def fresh(c, o): return not read_e0(c['pc']) or c['l'].get('e0', 0) == G('ep', o)
    def late(c, o):
        pc, L = c['pc'], c['l']
        if L.get('o', 0) != o: return False
        if L.get('l2', 0) != G('on', o): return False
        if (160 <= pc <= 165 or 167 <= pc <= 176 or 183 <= pc <= 185 or 189 <= pc <= 191 or
                193 <= pc <= (213 if mut('late213') else 212)): return True
        return pc in (177, 178) and L.get('ml', 0) == L.get('l2', 0)
    def wit(c, b, o, lo):
        pc, L = c['pc'], c['l']
        if L.get('x', 0) != b or L.get('o', 0) != o or not L.get('p', 0) <= G('tepri', b): return False
        if (pc == lo or 124 <= pc) and pc <= 159: return True
        return late(c, o)
    def direct(c, o, e):
        pc, L = c['pc'], c['l']; q = L.get('q', 0)
        if pc in (52, 53, 56, 60) and not q <= e: return False
        if pc == 54 and not (q <= e and (e != q or L.get('bk', 0) < G('lent', o * NPRIO + q))): return False
        if pc == 55 and not (q <= e and (e != q or L.get('bk', 0) != L.get('ln', 0))): return False
        if pc in (57, 62) and not L.get('r', 0) <= e: return False
        if pc == 59 and not q < e: return False
        if pc == 61 and not L.get('b', 0) <= e: return False
        if 63 <= pc <= 77 and not L.get('p', 0) <= e: return False
        if (77 if mut('dq') else 78) <= pc <= 223 and not G('tpri', o) <= e: return False
        return True
    def hopw(t, q):
        lo = 119 if mut('hopw119') else 124
        return any(G('inh', b) == t and G('tepri', b) < q and
                   any(wit(c, b, t, 0) and fresh(c, t) and lo <= c['pc'] for c in cpus)
                   for b in range(1, NLOCKS + 1))
    def warranted(t, q):
        return q == G('base', t) or any(G('inh', b) == t and G('tepri', b) == q for b in range(1, NLOCKS + 1))
    JA = (117, 118, 123, 146, 147, 152, 323, 324, 329)
    def cntg(t, q): return any(c['pc'] in JA and c['l'].get('t', 0) == t and c['l'].get('p', 0) == q for c in cpus)
    def warr(t, q): return warranted(t, q) or cntg(t, q) or hopw(t, q)
    for k, c in enumerate(cpus):
        pc, l = c['pc'], c['l']
        L = lambda x: l.get(x, 0)
        o = L('o')
        if read_e0(pc) and not L('e0') <= G('ep', o): return f'e0le: cpu {k} pc {pc}'
        if (183 <= pc <= 185 or 189 <= pc <= 212 or (mut('passed') and pc == 178)) and L('e0') != G('ep', o):
            return f'passed: cpu {k} pc {pc}'
        if pc == 178 and L('ml') == L('l2') and L('e1') != G('ep', o): return f'e1rd: cpu {k}'
        if 50 <= pc <= (63 if mut('ts63') else 62) and L('t') != k + 1: return f'tS: cpu {k} pc {pc}'
        if (121 if mut('pe') else 122) <= pc <= 124 and not L('p') < L('e'): return f'pe: cpu {k} pc {pc}'
        if pc == 135 and 1 <= L('i') <= n and G('on', L('i')) and L('i') not in W and not mut('owed'):
            return f'owed: cpu {k} owes thread {L("i")}'
    for b in range(0, NLOCKS + 2):
        t = G('inh', b)
        if not (1 <= t <= n) or not G('on', t): continue
        if direct(cpus[t - 1], t, G('tepri', b)): continue
        if not any(wit(c, b, t, 120 if mut('wit120') else 119) and fresh(c, t) for c in cpus):
            return f'hopn: lock {b} lends {G("tepri", b)} to {t}, at pc {cpus[t - 1]["pc"]}, and no walker is on its way'
    for j in W:
        # a marked thread is promised nothing of E1: count where it has none
        if 1 <= j <= n and G('on', j) and 78 <= cpus[j - 1]['pc'] <= 223:
            tp = G('tpri', j); XSTAT['marked'] += 1
            cnt = any(c['pc'] in JA and c['l'].get('t', 0) == j for c in cpus)
            hop = any(124 <= c['pc'] <= 212 and c['l'].get('o', 0) == j for c in cpus)
            better = tp < G('base', j) and all(tp < G('tepri', b) for b in range(1, NLOCKS + 1) if G('inh', b) == j)
            if not (warranted(j, tp) or cnt or (hop and not better)): XSTAT['excess'] += 1
    for j in range(1, n + 1):
        if not G('on', j) or (j in W and not mut('nomarks')): continue
        d = cpus[j - 1]
        for k, c in enumerate(cpus):
            if not late(c, j): continue
            if c['l'].get('e0', 0) != G('ep', j): continue
            if d['pc'] == 39 and not mut('counted'): continue
            x = c['l'].get('x', 0)
            if G('inh', x) != j or not G('tepri', x) <= c['l'].get('p', 0):
                return f'stands: cpu {k} pc {c["pc"]}: its loan to {j} at {x} does not stand'
            if any(c2['pc'] == 119 and c2['l'].get('x', 0) == x for c2 in cpus):
                return f'stands: cpu {k} pc {c["pc"]}: a fresh lend at {x}'
        pc, l = d['pc'], d['l']
        L = lambda x: l.get(x, 0)
        if 51 <= pc <= 61 and L('b') != G('base', j): return f'bs: thread {j} pc {pc}'
        if pc == 54 and not (L('bk') == G('back', j * NPRIO + L('q')) or hopw(j, L('q'))): return f'bk: thread {j}'
        want = []
        if pc == 55 and L('bk') != L('ln'): want.append(L('q'))
        if pc == 56: want.append(L('q'))
        if pc in (57, 62): want.append(L('r'))
        if 63 <= pc <= 77: want.append(L('p'))
        if 78 <= pc <= 223: want.append(G('tpri', j))
        for q in want:
            if not warr(j, q): return f'warr: thread {j} pc {pc} level {q}'
        if 78 <= pc <= 223:
            tp = G('tpri', j)
            better = tp < G('base', j) and all(tp < G('tepri', b) for b in range(1, NLOCKS + 1) if G('inh', b) == j)
            cnt = any(c['pc'] in JA and c['l'].get('t', 0) == j for c in cpus)
            hop = any((125 if mut('hop125') else 124) <= c['pc'] <= 212 and c['l'].get('o', 0) == j for c in cpus)
            if not (warranted(j, tp) or cnt or (hop and not better)):
                return f'E1: thread {j} pc {pc} queued at {tp}'
    return None

XSTAT = {'marked': 0, 'excess': 0}

def mark_waived(s, n, k):
    """lendlock_warr.lean's `waived`: the marks after a step of `k`."""
    c = s['cpu'][k]; pc = c['pc']; W = s['W']; me = k + 1
    if pc == 134 and 'nomark' not in LVMUT:
        t = s['g'].get(('inh', c['l'].get('x', 0)), 0)
        if t: W.add(t)
    if pc == 38:
        if any(d['pc'] == 135 and d['l'].get('i', 0) == me for d in s['cpu']): W.add(me)
        else: W.discard(me)

def check(s, n, stats):
    g = s['g']; cpus = s['cpu']
    if INVCL is not None:
        bad = lendlock_regen.check_inv(s, n, INVCL)
        if bad: raise Bad('I: ' + bad)
        bad = check_sleep(s, n)
        if bad: raise Bad('Z: ' + bad)
        bad = check_cand(s, n)
        if bad: raise Bad('K: ' + bad)
        bad = check_level(s, n)
        if bad: raise Bad('Y: ' + bad)
        bad = check_cover(s, n)
        if bad: raise Bad('R: ' + bad)
        bad = check_lends(s, n)
        if bad: raise Bad('B: ' + bad)
        bad = check_hop(s, n, stats)
        if bad: raise Bad('P: ' + bad)
        bad = check_warr(s, n)
        if bad: raise Bad('X: ' + bad)
        stats['marked'], stats['excess'] = XSTAT['marked'], XSTAT['excess']
    busy = set()
    for c in cpus: busy.update(c['held'])
    rel = set(c['clearing'] for c in cpus if c['clearing'])
    enr = {b: [] for b in range(1, NLOCKS + 1)}
    for t in range(1, n + 1):
        b = g.get(('on', t), 0)
        if b: enr[b].append(t)
    lends = {}
    for b in range(1, NLOCKS + 1):
        i = g.get(('inh', b), 0)
        if i:
            lends[(i, g.get(('tepri', b), 0))] = lends.get((i, g.get(('tepri', b), 0)), 0) + 1
            if g.get(('waiters', b), 0) != 1 and 'countmore' not in OPTS:
                raise Bad(f'F: lock {b} lends to {i} with its flag clear')
        if enr[b] and g.get(('waiters', b), 0) != 1: raise Bad(f'G: {enr[b]} enrolled on {b} with its flag clear')
    quiet_all = not busy and not rel and not any(c['walk'] for c in cpus)
    for t in range(1, n + 1):
        for p in range(NPRIO):
            d = lent(g, t, p) - back(g, t, p)
            if d < 0: raise Bad('C: back ahead of lent')
            if lends.get((t, p), 0) > d: raise Bad(f'C: thread {t} lent level {p} and not counted')
            if quiet_all and lends.get((t, p), 0) != d: raise Bad(f'C=: thread {t} level {p}: {d} counted, {lends.get((t, p), 0)} lending')
    for b in range(1, NLOCKS + 1):
        if b in busy: continue
        tq = g.get(('lts', b), 0)
        if bool(tq) != bool(enr[b]): raise Bad(f'S: lock {b}: turnstile {tq}, enrolled {enr[b]}')
        if tq:
            if g.get(('sobj', tq), 0) != b: raise Bad('S: sobj')
            if g.get(('cnt', tq), 0) != len(enr[b]): raise Bad(f'S: count of lock {b}')
            seen = []
            for p in range(NPRIO):
                t = g.get(('head', tq * NPRIO + p), 0); pv = 0
                while t:
                    if t in seen or g.get(('on', t), 0) != b or g.get(('tpri', t), 0) != p:
                        raise Bad(f'S: lock {b} level {p}: thread {t}')
                    if g.get(('tprev', t), 0) != pv: raise Bad('S: tprev')
                    if g.get(('state', t), 0) != BLOCKED: raise Bad(f'S: thread {t} queued and not BLOCKED')
                    seen.append(t); pv = t; t = g.get(('tnext', t), 0)
                if g.get(('tail', tq * NPRIO + p), 0) != pv: raise Bad('S: tail')
            if sorted(seen) != sorted(enr[b]): raise Bad(f'S: lock {b}: queued {seen}, enrolled {enr[b]}')
        if b in rel: continue
        stats['quiet'] += 1
        i = g.get(('inh', b), 0); o = g.get(('owner', b), 0); e = g.get(('tepri', b), 0)
        if i and i != o and s['transit'].get(i) != b:
            raise Bad(f'L: lock {b} lends to {i}: not its owner {o}, not in transit {s["transit"]}')
        if enr[b]:
            if not o and b not in s['transit'].values(): raise Bad(f'T: lock {b} free with sleepers and nobody in transit')
            if not i: raise Bad(f'Q: lock {b} has sleepers {enr[b]} and lends to nobody')
            for w in enr[b]:
                if e > g.get(('tpri', w), 0): raise Bad(f'Q: lock {b} lends {e}, sleeper {w} at {g.get(("tpri", w), 0)}')
            if epri(g, i) > e: raise Bad(f'Q: lock {b} lends {e} to {i}, whose effective priority is {epri(g, i)}')
            stats['covered'] += 1
        if i and cpus[i - 1]['asleep'] and g.get(('on', i), 0):
            b2 = g.get(('on', i), 0)
            if g.get(('tpri', i), 0) > e:
                wit = False
                for c in cpus:
                    hw = c['hopw']
                    if hw and hw[0] == i and hw[1] == b:
                        if hw[3] is None or (hw[3] == b2 and hw[2] == g.get(('ep', i), 0)): wit = True
                if not wit: raise Bad(f'J: {i} is lent {e} by lock {b} and queued at {g.get(("tpri", i), 0)} on {b2}')
                stats['hopping'] += 1
    if quiet_all:
        stats['quiet_all'] += 1
        born = [t for t in range(1, n + 1) if ('ts', t) in g]
        if sorted(g[('ts', t)] for t in born) != born:
            raise Bad('U: the turnstiles are not one to a thread')
        for b in range(1, NLOCKS + 1):
            for w in enr[b]:
                if w in s['waived']: stats['e1_waived'] += 1; continue
                warr = [g.get(('base', w), 0)] + [g.get(('tepri', x), 0) for x in range(1, NLOCKS + 1) if g.get(('inh', x), 0) == w]
                if g.get(('tpri', w), 0) < min(warr): raise Bad(f'E: {w} queued at {g.get(("tpri", w), 0)}, its warrants {warr}')
                stats['e1'] += 1

# A thread at rest, as an exited thread's record is at its recycling.
def recycle(s, n, stats):
    g = s['g']
    j = random.randrange(n); t = j + 1; c = s['cpu'][j]
    if PROG[c['pc']][0] != '.choose' or c['held'] or c['own'] or c['asleep'] or c['walk'] or c['clearing']: return
    if g.get(('on', t), 0) or t in s['transit'] or g.get(('state', t), 0) == BLOCKED: return
    if any(g.get(('inh', b), 0) == t for b in range(1, NLOCKS + 1)): return
    if any(g.get(('lent', t * NPRIO + p), 0) != g.get(('back', t * NPRIO + p), 0) for p in range(NPRIO)): return
    stats['recycled'] = stats.get('recycled', 0) + 1
    if RECYCLE == 'zero': g[('ep', t)] = 0

def run(seed, stats):
    random.seed(seed)
    n = NFIX or random.choice([2, 3, 4, 4, 6, 8])
    s = {'g': {}, 'transit': {}, 'waived': set(), 'W': set(),
         'cpu': [{'id': k, 'pc': 0, 'l': {}, 'held': [], 'own': [], 'clearing': 0, 'walk': 0, 'hops': 0,
                  'refused': 0, 'hopw': None, 'asleep': 0, 'stall': 0} for k in range(n)]}
    s2 = VIEW.new_view(n) if VIEW else None
    for step in range(STEPS):
        live = [k for k in range(n) if s['cpu'][k]['stall'] == 0]
        for c in s['cpu']:
            if c['stall']: c['stall'] -= 1
        awake = [k for k in live if not (s['cpu'][k]['asleep'] and s['g'].get(('state', k + 1), 0) == BLOCKED)]
        pool = awake or live or list(range(n))
        k = random.choice(pool)
        c = s['cpu'][k]
        if random.random() < STALL and not c['asleep']: c['stall'] = random.randrange(50, 1500)
        ins = PROG[c['pc']]
        v = random.randrange(8)
        if ins[0] == '.choose':
            v = random.randrange(ev(c, ins[2]))
            if DEEP and ins[1] == 'l' and random.random() < 0.9:
                top = c['l'].get('top', 0)
                v = top if top < NLOCKS else v              # the next lock up
                if not top: v = k % NLOCKS
            if DEEP and ins[1] == 'p' and c['pc'] < 6: v = (k + 1) % NPRIO
            if ins[1] == 'op':
                x = random.random()
                v = 0 if x < 0.45 else (1 if x < 0.8 else 2)
        p0 = c['pc']
        if RECYCLE and random.random() < 0.05: recycle(s, n, stats)
        try:
            opre = order_pre(s, n) if ORDER else None
            rpre = rank_pre(s, n) if RANK else None
            if INVCL is not None: mark_waived(s, n, k)
            exec1(s, k, v, stats)
            if ORDER: order_post(opre, s, n, k, stats)
            if RANK: rank_post(rpre, s, n, k, stats)
            check(s, n, stats)
            if VIEW:
                try: VIEW.step_view(s, s2, n, k, p0, stats)
                except VIEW.Bad as e: raise Bad(str(e))
        except Bad as e:
            print(f'seed {seed} n={n} step {step} cpu {k} pc {c["pc"]}: {e}')
            return False
    stats['steps'] += STEPS
    return True

# waive, waive=owed: a marked sleeper, on this listing (PLAN.md, "G8h",
# LEFT; "G8m"). No random run here marks a thread asleep, so what a
# waived thread is and is not promised was proved and never run. This
# is lend_walk2_sim.py's hand schedule at the listing's pcs, with what
# the listing adds: a thread blocks only on an owner that is off its
# CPU (the lock spins while the owner runs), so each block is made
# with the owner between its two exchanges (349). Four threads j, s,
# B and R with bases 3, 3, 0, 0; locks x = 1 and y = 2.
#   R takes x; j and s block on it. R releases: j is popped and lent
#   s's level 3. R takes x again; B fails both tries, enrols and stops
#   before the walk's read of the owner (83); R clears the owner word;
#   B reads no owner, lends to the inheritor j and lowers its loan to
#   its own level 0; B sleeps. R's release pops B. R takes and
#   releases x once more (s is popped), s takes x, releases it and
#   takes y. R takes x a last time. B wakes, enrols on x again, reads
#   the owner R and the inheritor j: refused, on its way to waive
#   (134). R clears the owner word. j wakes, takes x, and blocks on y,
#   which s owns: it reads its counts, finds the loan at 0 standing,
#   queues at 0 (its base is 3) and sleeps. B waives (134): x lends to
#   nobody, and j is queued at 0 on y with no warrant, no lender
#   counting for it and no walker hopping for it.
# `waive=owed` is the same with the waive's exchange made before j
# enrols and its count (135) after j has read `back`: j reads the
# loan as standing, and its own enrolment (38) does not clear its
# mark, a walker standing at 135 with it in `i`.
# Every check of `inv` holds at every step of both (a marked thread
# is checked for none of the six that speak of marks); the run prints
# `marked`, the instants at which the marked thread sleeps enrolled,
# and `excess`, those at which it has no warrant: both must be
# positive, and thread j must be in the set at the end.
def waive_schedule(owed):
    n = 4; J, SX, B, R = 0, 1, 2, 3; X, Y = 1, 2
    stats = {k: 0 for k in STAT_KEYS}
    s = {'g': {}, 'transit': {}, 'waived': set(), 'W': set(),
         'cpu': [{'id': k, 'pc': 0, 'l': {}, 'held': [], 'own': [], 'clearing': 0, 'walk': 0, 'hops': 0,
                  'refused': 0, 'hopw': None, 'asleep': 0, 'stall': 0} for k in range(n)]}
    st = [0]
    def step(k, v=0):
        mark_waived(s, n, k)
        rpre = rank_pre(s, n) if RANK else None
        exec1(s, k, v, stats)
        if RANK: rank_post(rpre, s, n, k, stats)
        check(s, n, stats)
        st[0] += 1
    def go(k, pc, ch=()):
        ch = list(ch); lim = 0
        while s['cpu'][k]['pc'] != pc:
            c = s['cpu'][k]
            step(k, ch.pop(0) if PROG[c['pc']][0] == '.choose' else 0)
            lim += 1
            if lim > 2000: raise Bad(f'waive: cpu {k} does not reach {pc} (at {c["pc"]})')
    IDLE = 6
    def take(k, l, to=IDLE): go(k, 7, [0]); go(k, to, [l - 1])
    def release(k, to=IDLE): go(k, 7, [1]); go(k, to)
    def off(k): go(k, 7, [2]); go(k, 349)
    def on(k): go(k, IDLE)
    def block(k, l, holder, to=219, fresh=True):
        off(holder)
        if fresh: go(k, 7, [0]); go(k, to, [l - 1])
        else: go(k, to)
        on(holder)
    try:
        for k, b in ((J, 3), (SX, 3), (B, 0), (R, 0)): go(k, IDLE, [b])
        take(R, X); block(J, X, R); block(SX, X, R)
        release(R)                              # pops j, lends it 3
        take(R, X); block(B, X, R, to=83)
        release(R, 236); go(B, 219)             # B lowers the loan to 0
        go(R, IDLE)                             # pops B; the lend to it refused
        take(R, X); release(R)                  # pops s
        go(SX, IDLE); release(SX); take(SX, Y)
        take(R, X); block(B, X, R, to=134, fresh=False)   # B refused: owner R, inheritor j
        release(R, 236)
        go(J, IDLE)                             # j takes x
        if owed:
            off(SX); go(J, 7, [0]); go(J, 38, [Y - 1]); go(B, 135); go(J, 54); step(B); go(J, 219); on(SX)
        else:
            block(J, Y, SX); go(B, 135)
            for _ in range(8): step(R)          # others run on: the excess stands
    except Bad as e:
        print(f'waive: step {st[0]}, pcs {[c["pc"] for c in s["cpu"]]}: {e}'); print('FAIL'); sys.exit(1)
    g = s['g']; j = J + 1
    warr = [g.get(('base', j), 0)] + [g.get(('tepri', b), 0) for b in range(1, NLOCKS + 1) if g.get(('inh', b), 0) == j]
    print(f'waive{"=owed" if owed else ""}: step {st[0]}, pcs {[c["pc"] for c in s["cpu"]]}: thread {j} asleep on lock '
          f'{g.get(("on", j), 0)} at level {g.get(("tpri", j), 0)}, its warrants {warr}; '
          f'{"marked" if j in s["W"] else "NOT marked"}; marked={XSTAT["marked"]} excess={XSTAT["excess"]}')
    ok = j in s['W'] and XSTAT['marked'] > 0 and XSTAT['excess'] > 0 and g.get(('tpri', j), 0) < min(warr)
    print('every check held at every step' if ok else 'the schedule did not leave a marked sleeper in excess')
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)

# recycled recycle=keep|zero: FAULT 1 of PLAN.md's "G8s" as a hand
# schedule. Four threads: H owns z = 3; O owns y = 2 and sleeps on z;
# A owns x = 1 and sleeps on y; W, at level 0, blocks on x. W's walk
# raises A on y, stands at y, lends to O, reads O's count (1) and
# where it sleeps (z), lets go of y's chain and stops before it
# takes z's. H releases z; O wakes, takes and releases z, releases
# y, and is at rest: the record is recycled. H takes z again and the
# thread in O's record blocks on it, its first enrolment. W goes on.
# With the count kept W's two readings differ (1 and 2) and it lets
# go; with the count zeroed they agree (1 and 1), W raises the
# thread to level 0 on z, where its base is 3 and no record lends
# to it, and a check of `inv` fails. PASS means: kept, every check
# held and W was refused; zeroed, a check failed after the raise.
def recycle_schedule():
    n = 4; H, O, A, W = 0, 1, 2, 3; X, Y, Z = 1, 2, 3
    stats = {k: 0 for k in STAT_KEYS}
    s = {'g': {}, 'transit': {}, 'waived': set(), 'W': set(),
         'cpu': [{'id': k, 'pc': 0, 'l': {}, 'held': [], 'own': [], 'clearing': 0, 'walk': 0, 'hops': 0,
                  'refused': 0, 'hopw': None, 'asleep': 0, 'stall': 0} for k in range(n)]}
    st = [0]; first = []
    def step(k, v=0):
        mark_waived(s, n, k)
        exec1(s, k, v, stats)
        try: check(s, n, stats)
        except Bad as e:
            if RECYCLE != 'zero' or not zeroed[0]: raise
            if not first: first.append(f'step {st[0]}: {e}')    # the first check to fail; the run goes on
        st[0] += 1
    zeroed = [False]
    def until(k, pred, ch=()):
        ch = list(ch); lim = 0
        while not pred(s['cpu'][k]):
            c = s['cpu'][k]
            step(k, ch.pop(0) if PROG[c['pc']][0] == '.choose' else 0)
            lim += 1
            if lim > 4000: raise Bad(f'recycled: cpu {k} does not get there (at {c["pc"]})')
    def go(k, pc, ch=()): until(k, lambda c: c['pc'] == pc, ch)
    IDLE = 6
    def take(k, l): go(k, 7, [0]); go(k, IDLE, [l - 1])
    def release(k): go(k, 7, [1]); go(k, IDLE)
    def off(k): go(k, 7, [2]); go(k, 349)
    def block(k, l, holder=None, to=219):
        if holder is not None: off(holder)
        go(k, 7, [0]); go(k, to, [l - 1])
        if holder is not None: go(holder, IDLE)
    ASLEEP = [i for i, x in enumerate(PROG) if x == ('.assign', 'ch', ('.var', 'l2'))]
    assert len(ASLEEP) == 1, ASLEEP
    g = s['g']; o = O + 1
    raised = False
    try:
        for k, b in ((H, 3), (O, 3), (A, 3), (W, 0)): go(k, IDLE, [b])
        take(H, Z); take(O, Y); block(O, Z, H)
        take(A, X); block(A, Y)                    # O is asleep: A blocks, its walk raises nobody
        go(W, 7, [0])
        until(W, lambda c: c['pc'] == ASLEEP[0] and c['l'].get('x', 0) == Y and c['l'].get('o', 0) == o, [X - 1])
        e0 = s['cpu'][W]['l'].get('e0', 0)
        release(H)                                 # pops O
        go(O, IDLE); release(O); release(O)        # O takes z, releases z and y
        c = s['cpu'][O]
        rest = (not c['held'] and not c['own'] and not g.get(('on', o), 0) and o not in s['transit']
                and not any(g.get(('inh', b), 0) == o for b in range(1, NLOCKS + 1))
                and all(g.get(('lent', o * NPRIO + p), 0) == g.get(('back', o * NPRIO + p), 0) for p in range(NPRIO)))
        if not rest: raise Bad('recycled: the thread is not at rest')
        if RECYCLE == 'zero': g[('ep', o)] = 0; zeroed[0] = True
        take(H, Z); block(O, Z, H)                 # the record's new thread enrols on z, once
        e1 = g.get(('ep', o), 0)
        q0 = g.get(('tpri', o), 0)
        go(W, 219)
        raised = first[0] if first else False
        q1 = g.get(('tpri', o), 0)
        warr = [g.get(('base', o), 0)] + [g.get(('tepri', b), 0) for b in range(1, NLOCKS + 1) if g.get(('inh', b), 0) == o]
    except Bad as e:
        print(f'recycled: step {st[0]}, pcs {[c["pc"] for c in s["cpu"]]}: {e}'); print('FAIL'); sys.exit(1)
    print(f'recycled recycle={RECYCLE}: {st[0]} steps: the walker read the count {e0}, the record\'s is {e1} at its '
          f're-check; the thread, base {g.get(("base", o), 0)}, asleep on lock {g.get(("on", o), 0)}, queued at '
          f'{q0} then {q1}, its warrants {warr}; '
          f'{"the first check to fail, " + raised if raised else "every check held"}')
    ok = ((bool(raised) and e0 == e1 and q1 < q0 and q1 < min(warr)) if RECYCLE == 'zero'
          else (not raised and e0 != e1 and q1 == q0))
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)

STAT_KEYS = ('steps', 'takes', 'fast', 'blocks', 'pops', 'wakes', 'walks', 'hops', 'refused', 'waives',
             'quiet', 'covered', 'hopping', 'quiet_all', 'e1', 'e1_waived', 'agent', 'moves',
             'opops', 'overtaken', 'omoves', 'hopwit', 'marked', 'excess',
             'ranked', 'awaited', 'awaited_other')

def main():
    if WAIVE: waive_schedule('waive=owed' in OPTS)
    if RSCHED: recycle_schedule()
    stats = {k: 0 for k in STAT_KEYS}
    ok = True
    for r in range(RUNS):
        if not run(SEED0 + r, stats): ok = False; break
    print(' '.join(f'{k}={v}' for k, v in stats.items()))
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)

main()
