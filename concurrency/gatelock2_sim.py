# Copyright 2026 Pebblebed Management Company, LLC.
# The gate-word lock whose every pop is made with the gate in hand, on
# executions (concurrency/gatelock2.lean; Linear PEB-1144). The
# program is read from `prog_eq` there and run by model/Sem.lean's
# semantics on random schedules, on a starving one and on the
# directed ones below. Evidence, not proof.
#
# This is concurrency/gatelock_sim.py for gatelock2.lean's listing:
# every check there that knows no pc is here, and its header says
# what each letter is. The walk stands twice in this listing (the
# enroller's and the losing release's), so a landmark of the walk is
# a list of pcs here and a variant of the walk edits both copies.
# With `inv`, at every step: `I:`, every clause of the first
# invariant (concurrency/gatelock2_inv.lean, read by
# concurrency/gatelock2_regen.py), and `G:`, every clause of the gate
# layer (concurrency/gatelock2_gate.lean), `K:`, the joining line by
# pc, and `S:`, the losing release's scan
# (concurrency/gatelock2_view.lean, proved by
# concurrency/gatelock2_scan.lean), and `N:`, whom a gate names
# (concurrency/gatelock2_hold.lean; `holdlit` reads the slow path's
# clause as gatelock_hold.lean has it, mapped by pc, and MUST FAIL:
# a release that wins its retake of the gate has the gate with `hg`
# still 0 for two lines), and `C2:`, whom a record may lend to
# (concurrency/gatelock2_cand.lean; `candlit` leaves the release
# that has freed the gate out of the candidates and MUST FAIL).
#
# New here, at every step:
#   HW  a sleeper whose `lost` word is set is woken only by a
#       release that has just written it into the gate.
#   M   also: a pop is made only by the gate's holder.
# Counted beside the run, not judged: `lw` (wakes of sleepers that
# had lost), `retake` and `retake_lost` (the wake's compare-and-swap
# of the gate, and how often it found the gate taken), `tb_max` (the
# most loans taken back from one thread by others between two of
# that thread's own steps), `tb_acq_max` (the most in one acquire),
# `ln_max` and `lc_max` (the most adds to one thread's `lent` counts
# by others, and the most calls of `lend_changed` on it by others,
# between two of its own steps).
#
# From the repository root:
#   python3 concurrency/gatelock2_sim.py [runs] [n=4] [steps=N]
#       [seed=N] [stall=P] [deep] [flat] [inv] [waive] [w4] [w4lit]
#       [ws] [ws1] [ws2] [ws3] [wslit] [nohw] [wvlog]
#       [fl] [fllit] [fllow] [holdlit] [candlit] [busy] [busylit]
#       [level] [levlit] [poplit] [scanlit] [quietlit] [levtight]
#       [lose] [thin] [cover] [covlit] [owelit] [hplit]
#       [w4pot] [w4potlit] [moveup] [moveuplit] [w5p] [w5plit]
#       [counts] [c1lit] [c2lit] [c3lit] [c1pot] [c1potlit=g|h]
#       [c1inv] [c1invlit=r1|wv] [c2inv] [c2invlit] [c3pot]
#       [c3potlit=pin] [freeze=N]
#       [VARIANT] [sched=NAME]
#   python3 concurrency/gatelock2_sim.py starve [steps=N] [VARIANT]
#   python3 concurrency/gatelock2_sim.py selftest
#
# The variants edit the program after the listing is read.
# gatelock_sim.py's (nosecond, noshadow, and the walk's) are as there;
# `nohand`, which every check passed there, fails HW here on the
# starving schedule. New, and each must fail:
#   popfree   the wake pops whether or not it has the gate, which is
#             gatelock.lean's release: on random runs a lost sleeper
#             is popped by a thread that has not the gate (M), and
#             woken without it (HW).
#   nowalk    a release that loses the retake does not walk: on the
#             schedule `lostretake` the lock is left with a sleeper
#             and lending to nobody (Q).
# Options that judge or steer the random runs:
#   waive     a schedule biased to the walk's waive: a thread popped
#             without the gate is held off its CPU for a long
#             stretch, and (without `deep`) most acquires are of one
#             lock, so another takes the gate past it and the next
#             enroller finds the record lending to it and takes the
#             loan back. About ninety times the waives of a plain
#             run. C1, C2 and C3 of concurrency/gatelock2_ws.lean
#             are read off `tb_max`, `tb_acq_max` and `ln_max`.
#   w4        W4 of gatelock2_ws.lean, judged at every step (W4:):
#             over every wait and every state of it, the takings of
#             the lock by others after the state, less the links
#             ahead of the waiter after it, less the threads ahead
#             of it at the state (`ahead`), is at most 2. Printed:
#             that figure's largest value in each wait, counted.
#             A waiter a walker has unlinked and not yet linked
#             again is on no list; the threads ahead of it are then
#             counted as the whole queue, and its own link is not
#             counted a link ahead of it (`AheadLe`, `arrives`).
#   w4lit     W4 as it first landed (f76fb83): that waiter's threads
#             ahead read as 0, `AheadLe` being vacuous off every
#             list, and its own relink counted. MUST FAIL: `1 w4lit thin n=8 seed=9012
#             steps=300000`, at step 181556, has a
#             waiter moved from level 3 to level 1 behind four
#             threads, which then take the lock: 4 takings after the
#             state, 1 link ahead (its own), R read 0.
#   w4pot     the potential W4's proof is to descend by, judged at
#             every step of every wait (P4:), BEFORE the proof was
#             written: the threads ahead of the waiter, plus 1 if
#             another thread can take the lock with no further pop
#             (the owner word clear and the gate not the waiter's,
#             unless the gate names a release that has yet to pop,
#             or one that has popped the waiter itself). No step
#             raises it but an arrival ahead, by 1; every taking by
#             another lowers it by 1. Ahead of a waiter that a walk
#             has unlinked and not yet linked again: the threads at
#             or better than the level it is being moved to.
#             Printed: `pot_judged`, the steps and waits judged;
#             `pot_takes`, the takings by others among them.
#   w4potlit  the same without the 1. MUST FAIL, at a taking.
#   moveup    a walk moves a sleeper only to a BETTER level
#             (concurrency/gatelock2_passed.lean's `MoveUp`), at
#             every step (MU:), run before its proof: at the test
#             before a move (210; 429 in the losing release's walk)
#             `q` is the sleeper's level word; past the test won, to
#             the reload of `q`, `p` is under that word; from there
#             to the store of the new level `p < q`. Printed:
#             `mu_judged`, the states that stood in a move.
#   moveuplit the same asked also where the test was lost (212,
#             431). MUST FAIL.
#   w5p       W5' of gatelock2_ws.lean on the stretch from a
#             thread's loss to its link (`LostWalking` and not
#             `Handed`), run BEFORE its proof (W5':): the steps
#             taken there by the CPU its chain ranking awaits
#             (`awaited`: the thread itself unless it waits
#             unserved for a chain lock, then that chain's
#             holder) are at most LOSS_OWN + SLOW, SLOW =
#             LEND_WAIT n 1 + LEND_SECTION_MAX n 1. GoodOp and
#             NoNest are not asked. Printed: `w5p_max`, the
#             largest count; `w5p_n`, the stretches judged. OF
#             AWAITED STEPS: how often the lock is taken past the
#             thread on that stretch is not counted and has no
#             bound.
#   w5plit    the same with the awaited set AS W5' WAS FIRST
#             WRITTEN, the thread itself always counted. MUST
#             FAIL on `sched=lossspin`: the thread's spin for its
#             chain lock is a cycle of four of its own steps, the
#             whole state the same after them and each counted;
#             no number bounds that.
#   counts    C1, C2 and C3 of gatelock2_ws.lean JUDGED (C1:, C2:,
#             C3:), where before they were only counted: loans
#             taken back from a thread by others between two of
#             its own steps, at most 1; loans taken back from it
#             in one acquire (pc 15 to 254), by anyone, itself
#             included, at most 1; adds to its `lent` counts by
#             others between two of its own steps, at most
#             NCLASS * NPRIO. Printed: `tb_max`, `c2_max`
#             (`c2_self`: how many of those waives were the
#             thread's own; none seen), `ln_max`.
#   c1lit, c2lit  the same with "none" for "at most 1". MUST FAIL
#             (`sched=backs`, `sched=backsacq`; random `waive`).
#   c3lit     C3 read as one loan a lock and never bettered, at
#             most NCLASS. MUST FAIL on `sched=lends`.
#   c1pot     the potential C1's proof is to descend by, run
#             BEFORE that proof (P1:). Of each thread: the records
#             that name it at a lock whose gate is not its own;
#             the waives of it in flight (153, 372, `i` its
#             name); the walks that have read it as the gate's
#             thread and have yet to write the record, the gate
#             no longer its own; and 1 while a wake-side loan to
#             it can still come (it is enrolled, past its own
#             return of a stale loan at 66; or a release has it in
#             hand, to 529). AT MOST 1 AT EVERY STATE; no step of
#             another thread raises it; a waive of it by another
#             lowers it. Printed: `c1_max`, `c1_judged`,
#             `c1_waives`.
#   c1potlit=g, c1potlit=h  the same without the wake-side term,
#             or without the walk's. MUST FAIL: a release's loan
#             to the thread it popped raises it (random `waive`),
#             or the walk's store of the record after the thread
#             freed its gate (`sched=backs`; about once in
#             3,000,000 random steps).
#   c3pot     the potential C3's proof is to descend by, run
#             BEFORE that proof (P3:). Of a thread and a lock, the
#             ROOM: the level a lend_inherit in flight for the
#             thread is storing there; else the level the lock's
#             record lends it at; else NPRIO while it can still be
#             lent to there (the gate is its own, a pinned walk
#             read it there, it sleeps there past its own return
#             of a stale loan, or a release has it in hand), and 0
#             otherwise. The sum over the locks is at most
#             NLOCKS * NPRIO; NO STEP OF ANOTHER THREAD RAISES IT
#             and every add to the thread's `lent` counts by
#             another lowers it by 1 at least. Printed:
#             `c3_judged`, `c3_adds` (adds by others judged),
#             `c3_room_max` (the largest sum seen before a step).
#   c3potlit=pin  the same without the pinned walk. MUST FAIL on
#             `sched=backs`: the walk that read the thread as the
#             gate's lends to it after it freed the gate.
#   freeze=N  the hunt for C3: thread 1 is frozen for good once it
#             stands idle holding N locks, or sleeps holding N - 1,
#             or has just freed a gate in a release; the others
#             then recycle about five times as often, and C1 to C3
#             are judged (`counts`). Printed: `frz` (runs frozen),
#             `frz_best` (the most adds to it by others).
#   c1inv     the two invariants C1's proof stands on
#             (gatelock2_waive.lean, `WInv`, `XInv`), at every
#             state (I1:): a release bound for the fast free of
#             its gate finds the record empty or its own, and a
#             walk pinned there read it; a walk pinned at a lock
#             whose record names another than the thread it read
#             finds the gate still that thread's; a walk refused
#             finds the record naming another; past its clear of
#             the record the gate is still the thread's it read,
#             no fast free is bound, and the thread waived is not
#             the thread read. Printed: `i1_fast`, `i1_pg`,
#             `i1_n`, the states judged of each kind.
#   c1invlit=r1  the first asked of every release at the test
#             after its first look (274), flag read set or not.
#             MUST FAIL.
#   c1invlit=wv  the refusal's clause asked wherever the walk
#             stands at 131 or 146, refused or not. MUST FAIL.
#   c2inv     what C2's proof stands on (gatelock2_wacq.lean), at
#             every state (A:): a CPU's `lost` word from 55 to 251
#             is its `lo` (`LInv`); a record that names a thread at
#             a lock whose gate is not its own, and a walk refused
#             or waiving that names it, find the thread, where it
#             is in its acquire, past its first pass: `lo` set, or
#             a sleeper popped and not yet at 252 (`AInv`).
#             Printed: `a_judged`, the namings judged.
#   c2invlit  the same without the popped sleeper. MUST FAIL on
#             `sched=backsacq`: the waive C2 allows is of one.
#   ws        W1, W2 and W3 of gatelock2_ws.lean at every state
#             and step, word for word (`LostAsleep`, `Handed`,
#             `inHand`, `WaitsLost` by their pcs; `Handed` asked of
#             every lock). `ws1`, `ws2`, `ws3` judge one alone.
#             Each must fail on `nohand`, the release that frees
#             the gate where it should hand it (`ws2` and `ws3`
#             with `nohw`, which silences HW, the older check that
#             trips first).
#   wslit     W1 with `inHand` as it first landed (f76fb83), the
#             thread popped read from the release's `t` throughout.
#             MUST FAIL: from 496 to 503 `t` is the next sleeper
#             and the thread popped is in `wk`.
#   wvlog     print each waive: who, of whom, where both stand.
#   fl        `flight_keep` and `woken_within` of
#             concurrency/gatelock2_wake.lean, word for word (FL:,
#             WW:): a release in flight (`inFlight`, the gate still
#             in hand) with a thread queued on its lock stays in
#             flight to its pop; and over every stay of a thread on
#             a level and every state of it, the releases begun
#             after the state, less the links into better levels
#             after it, less the threads ahead at it, are at most
#             1 + n. Printed: `ww_max`, that figure's largest.
#   fllit     `inFlight` as gatelock_wake.lean has it, mapped to
#             this listing's pcs: every release short of its pop.
#             MUST FAIL: the release that loses the gate's retake
#             leaves at 460 without a pop.
#   fllow     `woken_within` without `1 + a + n`. MUST FAIL.
#   busy      `lends_or_busy` of concurrency/gatelock2_busy.lean at
#             every step, word for word (B:): a lock with a thread
#             enrolled lends, or a release that has freed the gate
#             is on its way to its chain, or a holder of its chain
#             has not finished. Printed: `busy_clr`, the states and
#             locks that stood on the release on its way alone, and
#             `lw_none`, the losing releases that left their walk
#             having found the gate free and the record lending to
#             nobody.
#   busylit   the same without the release on its way. MUST FAIL.
#   level     the statements of concurrency/gatelock2_level.lean at
#             every step, word for word (L:): `level_covers`,
#             `level_quiet`, `pop_takes_best`, `walk_scanned`,
#             `walk_scanned2`, `release_scanned`. A record that
#             lends, with no window open on its lock (or no chain
#             lock held on its chain), lends at least the level of
#             every thread enrolled there; a release pops the best;
#             the level a walk or a release is about to lend is no
#             worse than any thread's enrolled on the lock.
#   levlit    the same with no window for the losing release's
#             walk. MUST FAIL, and does on `sched=losthop`; no
#             random run has found it (18,000,000 steps on 8 CPUs).
#   poplit    `pop_takes_best` one pc on, past the clear of the
#             popped thread's `on`. MUST FAIL.
#   scanlit   `walk_scanned2` from the scan's start. MUST FAIL.
#   quietlit  `level_quiet` with the chain held. MUST FAIL.
#   levtight  `level_covers` with the losing walk's window only at
#             a lock it has hopped to. Holds in every run made; NOT
#             PROVED, and not what the proof states.
#   lose      random runs in which a release that loses its retake
#             and whose walk HOPS is common (well over a hundred a
#             million steps on 8 CPUs; without it, none in
#             18,000,000). Three CPUs idle with nothing held wait in
#             the wings. When a release has read the flag clear and
#             still holds the gate (275), it is held there: W, the
#             best level of the three, enrols behind it; it frees
#             the gate, looks again and is held on its way to the
#             chain; Y takes a free lock of a higher class and is
#             held; X takes the gate and the lock, then sleeps on
#             Y's lock; the release goes on, loses the retake, lends
#             to X, raises it and hops. Only who is held back and
#             what the three choose is steered; every other step is
#             at random, and so is the order of the plot's own.
#             Implies `deep`. Counted: `lw_walked`, the losing
#             releases that walked; `lw_hopped`, those that hopped;
#             `lw_hops_max`, the most hops of one; `plots`,
#             `plots_done`. With `levlit` it FAILS on a random run.
#   cover     the three invariants of the progress layer
#             (concurrency/gatelock2_progress.lean) at every step,
#             word for word: `Cover` (CV:), no lost wakeups: a lock
#             that owes a wake (`owes`: a thread enrolled on it, or
#             about to enrol under its chain) has its gate naming a
#             thread, or a release of it on its way to a wake
#             (`relActive`), or a thread awake on its way to the
#             gate's compare-and-swap (`com`); `NoOwe` (NO:), a
#             release on its empty-turnstile exit finds the lock
#             owing nothing; `HandPend` (HP:), a sleeper its gate
#             names is woken or the release that handed it the gate
#             has yet to run its wake. `relActive` here is NOT the
#             first family's mapped by pc: a release that has lost
#             its retake of the gate is not on its way to a wake
#             (it makes none), and is left out; the gate then names
#             another thread. Printed: `cov_owes`, the states and
#             locks that owed; `cov_gate`, `cov_rel`, `cov_com`,
#             those that stood on the gate, on a release alone, on
#             an awake thread alone.
#   covlit    `Cover` with a release counted on its way only from
#             its retake won, not from its free of the gate.
#             MUST FAIL.
#   owelit    `NoOwe` from the read of the turnstile (461), one line
#             before its test. MUST FAIL.
#   hplit     `HandPend` without the handing release. MUST FAIL.
# THE SCHEDULER, CORRECTED 2026-12-07. It passes over a thread that
# is asleep (state BLOCKED) while any other can run. Until this date
# it passed over such a thread EVEN WHILE IT STILL HELD A CHAIN LOCK:
# a thread sets its state one instruction before it lets its chain
# go (244, 245), and passed over there it held every waiter for that
# chain until all of them happened to stall. No check was unsound:
# every state judged was a state of the listing. But waiters for a
# chain spun where they would have been served, and EVERY RANDOM
# FIGURE QUOTED BEFORE THIS DATE, here, in the proofs' heads and in
# INVARIANTS.md, is from that scheduler. Now a sleeper that holds a
# chain lock is scheduled like any other. A seed named before this
# date gives its run only with `thin`, which is the scheduler as it
# was; a run under `thin` is a run of the listing all the same.
# `sched=losthop`: the losing release's walk finds the gate's thread
# asleep on a second lock, raises it and hops: between the raise and
# its lend there, the second lock's record lends at a level worse
# than its sleeper's, under that walk's window. Run with `level`.
# `sched=losthop2`: the same with a third lock, on which the second
# lock's holder sleeps: the losing release's walk hops TWICE.
# `sched=w4hop`: W4 and its literal reading under the corrected
# scheduler. A waiter that has lost sleeps at level 3 behind four
# threads at level 1; a walk moves it to level 1 (unlinked, on no
# list, then linked behind the four); the four take the lock before
# it. W4 as mended holds; with `w4lit` it FAILS (4 takings by
# others over R + A + 2 by 1).
# Counted on every random run, beside the bound layer's release
# theorems (gatelock2_bound.lean): `rel_keep_max`, the most steps
# awaited by a release under its chain that stays on the pop's side
# (beside LEND_POP = 333; and R: if such a release ever awaits
# another CPU, which `pop_awaits` says it does not); `rel_lose_max`,
# the same of a release that loses its retake and walks (beside
# LEND_SECTION_MAX n b); `rel_lose_waits`, how many of those waited
# unserved for a hop's chain.
# Counted on every run, beside the progress layer's measure: of a
# release that takes the gate BACK (`retaken`), how it ends before
# the next taking of its lock. `ret_a`: it hands the gate to a
# sleeper that had lost. `ret_b`: it frees the gate and wakes a
# first-time sleeper. `ret_c`: its turnstile is empty and it frees
# the gate; RT: if that happens with a thread enrolled on the lock.
# `ret_max`: the most returns of kind b or c for one lock between
# two takings.
# `sched=retakeempty`: a release held on its way to the chain while
# the lock is taken and released twice; its retake then wins, finds
# the turnstile empty, and frees the gate: kind c, nobody enrolled.
# `sched=loserwait`: a release that has lost its retake is AWAITED,
# as the holder of its lock's chain: the thread it lost to releases
# in its turn, keeps the gate, and waits for that chain while the
# loser walks under it. The progress layer's measure never ranks the
# loser (`loser_not_named`, `loser_not_candidate`); the wait for it
# is in the waiting release's own rank.
# `sched=lostfree`: the losing release reads the gate FREE, because
# the thread it lost the retake to has since freed it on its own fast
# path; the record lends to that thread already, and that thread's
# second look brings it back to pop. Run it with `busy`.
# `sched=lostretake`: thread 1 releases lock 1 and reads the flag
# clear; thread 3 enrols and lends to thread 1, the gate's thread
# still; thread 1 frees the gate; thread 2 takes the gate and the
# lock; thread 1 looks again, gives its loan back, loses the retake
# and walks. The loan must then be thread 2's.
import os, re, random, sys

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gatelock2.lean')
NPRIO, NLOCKS, NCLASS = 4, 3, 3
BLOCKED, RUNNING, RUNNABLE, WAKING = 0, 1, 2, 3
LOCKWORDS = ('owner', 'gate', 'waiters', 'inh', 'tepri', 'lts', 'cls', 'below')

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
SEED0, STEPS, STALL, NFIX, SCHED = 3000, 150000, 0.004, 0, None
for o in OPTS:
    if o.startswith('seed='): SEED0 = int(o[5:])
    if o.startswith('steps='): STEPS = int(o[6:])
    if o.startswith('stall='): STALL = float(o[6:])
    if o.startswith('n='): NFIX = int(o[2:])
    if o.startswith('sched='): SCHED = o[6:]
DEEP = 'deep' in OPTS or 'lose' in OPTS
WAIVE = 'waive' in OPTS
W4LIT = 'w4lit' in OPTS
W4POTLIT = 'w4potlit' in OPTS
W4POT = 'w4pot' in OPTS or W4POTLIT
W4 = 'w4' in OPTS or W4LIT or SCHED == 'w4hop' or W4POT
WSLIT = 'wslit' in OPTS
WSN = [i for i in (1, 2, 3) if f'ws{i}' in OPTS] or [1, 2, 3]
WS = 'ws' in OPTS or WSLIT or len(WSN) < 3
HOLDLIT = 'holdlit' in OPTS
CANDLIT = 'candlit' in OPTS
BUSYLIT = 'busylit' in OPTS
BUSY = 'busy' in OPTS or BUSYLIT
LEVLIT = 'levlit' in OPTS
POPLIT = 'poplit' in OPTS
SCANLIT = 'scanlit' in OPTS
LEVTIGHT = 'levtight' in OPTS
QUIETLIT = 'quietlit' in OPTS
LOSE = 'lose' in OPTS
MOVEUPLIT = 'moveuplit' in OPTS
MOVEUP = 'moveup' in OPTS or MOVEUPLIT
W5PLIT = 'w5plit' in OPTS
C1LIT = 'c1lit' in OPTS
C2LIT = 'c2lit' in OPTS
C3LIT = 'c3lit' in OPTS
FREEZE = int(next((o[7:] for o in OPTS if o.startswith('freeze=')), 0))
COUNTS = 'counts' in OPTS or C1LIT or C2LIT or C3LIT or SCHED in ('backs', 'backsacq', 'lends', 'lends2') or FREEZE > 0
W5P = 'w5p' in OPTS or W5PLIT or SCHED == 'lossspin'
COVLIT = 'covlit' in OPTS
OWELIT = 'owelit' in OPTS
HPLIT = 'hplit' in OPTS
COVER = 'cover' in OPTS or COVLIT or OWELIT or HPLIT
THIN = 'thin' in OPTS
LEVEL = 'level' in OPTS or LEVLIT or POPLIT or SCANLIT or LEVTIGHT or QUIETLIT or SCHED in ('losthop', 'losthop2')
FLLIT = 'fllit' in OPTS
FLLOW = 'fllow' in OPTS
FL = 'fl' in OPTS or FLLIT or FLLOW
W4H = {}
INVCL = None
if 'inv' in OPTS:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    sys.dont_write_bytecode = True
    import gatelock2_regen
    gatelock2_regen.roles_text()
    INVCL = gatelock2_regen.load_clauses()
    assert [d['name'] for d in INVCL] == list(gatelock2_regen.PY)
FLAT = 'flat' in OPTS

V = lambda x: ('.var', x)
R = lambda name, idx: ('Ref.at', name, idx)
CH = ('.add', V('kc'), ('.lit', 1))
def find(pred, what):
    out = [pc for pc, ins in enumerate(PROG) if pred(ins)]
    assert out, what
    return out

# Landmarks, by instruction and never by number.
PC_P2 = find(lambda i: i == ('.load', 'cs', R('current', ('.cpu',))), 'P2')      # the block's, the release's
PC_P3S = find(lambda i: i == ('.load', 'sc', R('tchain', V('o'))), 'P3')
PC_P3 = PC_P3S[0]
PC_E0S = find(lambda i: i == ('.load', 'e0', R('ep', V('o'))), 'W3')
PC_E0 = PC_E0S[0]
PC_L2S = find(lambda i: i == ('.load', 'l2', R('on', V('o'))), 'W4')
PC_L2 = PC_L2S[0]
PC_MLS = find(lambda i: i == ('.load', 'ml', R('on', V('o'))), 'W9')
PC_ML = PC_MLS[0]
PC_CMPS = find(lambda i: i[0] == '.br' and i[1][0] == '.or' and i[1][1] == ('.ne', V('e1'), V('e0')), 'W10')
PC_CMP = PC_CMPS[0]
PC_OWNS = find(lambda i: i == ('.load', 'o', R('gate', V('x'))), 'W1')
PC_OWN = PC_OWNS[0]
PC_ON = find(lambda i: i == ('.xchg', '_', R('on', V('self')), V('l')), 'the enrolment')[0]
PC_EP = PC_ON + 1
PC_SLEEP = find(lambda i: i == ('.load', 'st2', R('state', V('self'))), 'the sleep')[0]
PC_IDLE = find(lambda i: i[:2] == ('.choose', 'op'), 'the loop')[0]
PC_REC = find(lambda i: i == ('.xchg', '_', R('tchain', V('self')), ('.lit', 0)), 'the recycle')[0]
PC_RECEND = find(lambda i: i == ('.xchg', '_', R('base', V('self')), V('p')), 'the recycle')[0]
PC_RCAS = find(lambda i: i[0] == '.cas' and i[2] == R('gets', V('rl')), 'the retire')[0]
PC_RPUB = find(lambda i: i == ('.xchg', '_', R('gets', V('rl')), V('rp')), 'the publication')[0]
PC_REL = find(lambda i: i == ('.xchg', '_', R('owner', V('l')), ('.sym', 'THREAD_NONE', 0)), 'the release')[0]
PC_HAND = find(lambda i: i == ('.xchg', '_', R('gate', V('l')), V('t')), 'the hand-off')[0]
PC_LOOK2 = find(lambda i: i == ('.assign', 'hg', ('.lit', 0)), 'the second look')[0] + 1
PC_GLOOP = find(lambda i: i[0] == '.br' and i[1] == ('.eq', V('go'), ('.lit', 0)), 'the wait for the gate')[0]
assert PROG[PC_LOOK2] == ('.load', 'w', R('waiters', V('l')))
PC_OFF = find(lambda i: i == ('.xchg', '_', R('state', V('self')), ('.lit', RUNNING)), 'back on CPU')[-1]
assert PROG[PC_P2[0] + 1] == ('.fetchAdd', '_', R('ep', V('cs')), ('.lit', 1))
assert PROG[PC_P2[0] + 3] == ('.store', R('tchain', V('cs')), CH)
assert len(PC_P3S) == 2 and len(PC_OWNS) == 2
for _p in PC_P3S: assert PROG[_p + 3][0] == '.br' and PROG[_p + 6] == ('.assign', 'ch', ('.lit', 0))
for _p in PC_P3S: assert PROG[_p + 7] == ('.br', ('.eq', V('ch'), ('.lit', 0)), _p + 10)

# The variants.
VARIANTS = ('clsread', 'zero', 'nobump', 'noclamp', 'hopstore', 'bumplate', 'nosecond', 'noshadow', 'nohand',
            'popfree', 'nowalk')
for _p in PC_P3S:
    if 'clsread' in OPTS:
        PROG[_p] = ('.load', 'kc', R('cls', V('l2')))
        PROG[_p + 1] = ('.assign', 'ch', CH)
        PROG[_p + 2] = ('.jmp', _p + 7)
    if 'shortbound' in OPTS:
        c0 = PROG[_p + 3][1]
        assert c0[2] == ('.lt', V('sc'), ('.sym', 'ADAPTIVE_CHAIN_END', NCLASS + 1))
        PROG[_p + 3] = ('.br', ('.and', c0[1], ('.lt', V('sc'), ('.lit', NCLASS))), PROG[_p + 3][2])
    if 'noclamp' in OPTS:
        PROG[_p + 3] = ('.br', ('.tt',), PROG[_p + 3][2])
if 'nobump' in OPTS:
    for pc in PC_P2: PROG[pc + 1] = ('.prim', 'nothing')
if 'bumplate' in OPTS:
    for pc in PC_P2: PROG[pc + 1], PROG[pc + 2], PROG[pc + 3] = PROG[pc + 2], PROG[pc + 3], PROG[pc + 1]

if 'nosecond' in OPTS: PROG[PC_LOOK2] = ('.assign', 'w', ('.lit', 0))
if 'noshadow' in OPTS: PROG[PC_GLOOP] = ('.jmp', PROG[PC_GLOOP][2])
if 'nohand' in OPTS: PROG[PC_HAND] = ('.xchg', '_', R('gate', V('l')), ('.sym', 'THREAD_NONE', 0))

# The wake's retake and the losing release's path, by instruction.
PC_RETAKE = [pc for pc in find(lambda i: i == ('.cas', 'gt', R('gate', V('l')), ('.sym', 'THREAD_NONE', 0), V('self')), 'the retake')
             if PROG[pc - 1] == ('.br', ('.eq', V('hg'), ('.lit', 0)), pc + 5)]
assert len(PC_RETAKE) == 1
PC_RETAKE = PC_RETAKE[0]
PC_SPLIT = PC_RETAKE + 5                         # the test that parts the losing release from the pop
assert PROG[PC_SPLIT][:2] == ('.br', ('.eq', V('hg'), ('.lit', 0)))
PC_TW = find(lambda i: i == ('.load', 'tw', R('lts', V('l'))), 'the losing release\'s read')[0]
assert PC_TW == PC_SPLIT + 1
PC_WAKEEND = find(lambda i: i == ('.load', 'i', R('inh', V('ts'))), 'the wake\'s last look')[-1]
assert PROG[PC_WAKEEND + 2] == ('.assign', 'more', ('.lit', 1))
if 'popfree' in OPTS: PROG[PC_SPLIT] = ('.jmp', PROG[PC_SPLIT][2])
if 'nowalk' in OPTS: PROG[PC_TW] = ('.assign', 'tw', ('.lit', 0))

class Bad(Exception): pass
HIST = {}

def ev(c, e):
    h = e[0]
    if h == '.lit': return e[1]
    if h == '.var': return c['l'].get(e[1], 0)
    if h == '.add': return ev(c, e[1]) + ev(c, e[2])
    if h == '.sub': return max(0, ev(c, e[1]) - ev(c, e[2]))
    if h == '.mul': return ev(c, e[1]) * ev(c, e[2])
    if h == '.mod': return ev(c, e[1]) % ev(c, e[2])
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

def alive(g, b): return g.get(('gets', b), 0) % 2 == 0
def chain(g, b): return g.get(('cls', b), 0) + 1 if alive(g, b) else None

def touch(s, c, r, ins):
    """D: a word of a lock, read or written."""
    if r[0] not in LOCKWORDS: return
    if r[0] == 'below' and r[1] == 0: return
    if not 1 <= r[1] <= NLOCKS: raise Bad(f'D: {r[0]}[{r[1]}] is no lock\'s')
    if alive(s['g'], r[1]): return
    if c['retiring'] == r[1] and ins[2] == R(r[0], V('rl')): return
    raise Bad(f'D: {r[0]}[{r[1]}] of a dead lock, by {ins}')

def exec1(s, k, v, stats):
    g, c = s['g'], s['cpu'][k]
    pc = c['pc']; ins = PROG[pc]; h = ins[0]; l = c['l']; nxt = pc + 1
    me = c['id'] + 1
    c['tb'] = 0; c['ln'] = 0; c['lc'] = 0
    if ins == ('.prim', 'lend_changed') and 1 <= l.get('t', 0) <= len(s['cpu']) and l['t'] != me:
        vc = s['cpu'][l['t'] - 1]; vc['lc'] += 1; stats['lc_max'] = max(stats['lc_max'], vc['lc'])
    if h == '.assign':
        if ins[1] == 'ok' and ev(c, ins[2]) == 0 and c['walk']:
            c['refused'] += 1; stats['refused'] += 1
            if c['refused'] > 1: raise Bad('H: lend_inherit refused after a waive')
        if ins[1] == 'x':
            if ins[2] == V('l'):
                c['walk'] = 1; c['hops'] = 0; c['hopw'] = None; stats['walks'] += 1
                if pc == 318: stats['lw_walked'] += 1; c['lwh'] = 0
            else:
                stats['hops'] += 1; c['hopw'] = None
                if pc == 458:
                    c['lwh'] = c.get('lwh', 0) + 1
                    if c['lwh'] == 1: stats['lw_hopped'] += 1
                    stats['lw_hops_max'] = max(stats['lw_hops_max'], c['lwh'])
        if ins == ('.assign', 'top', V('l')) and c['clearing']: raise Bad('a take inside a release')
        if pc - 6 in PC_P3S: stats['clamped'] += 1
        if 'hopstore' in OPTS and ins == ('.assign', 'ch', V('sc')):
            g[('ep', me)] = g.get(('ep', me), 0) + 1; g[('tchain', me)] = l.get('sc', 0)
        if ins == ('.assign', 'me', ('.cpu',)):
            c['acq'] = l.get('l', 0); c['woken'] = 0; c['lostf'] = 0; c['lpassed'] = 0; c['wv'] = 0; c['tba'] = 0
            c['c2'] = 0
        l[ins[1]] = ev(c, ins[2])
    elif h == '.load':
        r = ref(c, ins[2]); touch(s, c, r, ins)
        if pc in PC_OWNS:
            c['hops'] += 1; c['refused'] = 0
            if c['hops'] > NCLASS: raise Bad('H: a walk of more than NCLASS hops')
        l[ins[1]] = g.get(r, 0)
        if pc in PC_E0S and c['hopw']: c['hopw'] = c['hopw'][:2] + (l['e0'], None)
        if pc in PC_L2S:
            if c['hopw']: c['hopw'] = c['hopw'][:3] + (l['l2'],)
            c['hopen'] = s['enrol'].get(l.get('o', 0), 0)
        if ins[1] == 'w' and ins[2][1] == 'waiters' and l['w'] == 0: stats['fast'] += 1
        if c['walk'] and ins == ('.load', 'kc', R('cls', V('l'))) and PROG[pc + 1][1] == 'ch':
            c['walk'] = 0; c['hopw'] = None                                     # the walk is over
        if pc == PC_WAKEEND: c['walk'] = 0; c['hopw'] = None                    # and the losing release's
    elif h == '.store':
        r = ref(c, ins[1]); touch(s, c, r, ins)
        g[r] = ev(c, ins[2])
    elif h == '.fetchAdd':
        r = ref(c, ins[2]); touch(s, c, r, ins)
        old = g.get(r, 0); g[r] = old + ev(c, ins[3]); l[ins[1]] = old
        if r[0] == 'puts': c['clearing'] = 0                                    # the release is over
        if r[0] == 'lk_next':
            if not 1 <= r[1] <= NCLASS: raise Bad(f'O: chain {r[1]} is no chain')
            if any(b >= r[1] for b in c['held']): raise Bad(f'O: chain {r[1]} wanted under {c["held"]}')
            c['held'].append(r[1])
            if len(c['held']) > 2: raise Bad('O: three chain locks')
        if r[0] == 'lk_owner':
            if r[1] not in c['held']: raise Bad(f'O: chain {r[1]} released, held {c["held"]}')
            c['held'].remove(r[1])
        if r[0] in ('lent', 'back') and s['cpu'][r[1] // NPRIO - 1]['recyc']:
            raise Bad(f'R: a count of thread {r[1] // NPRIO}, which is being recycled')
        if r[0] == 'lent':
            if r[1] % NPRIO != ev(c, V('p')) or ev(c, V('p')) >= NPRIO: raise Bad('N: a level not below NPRIO')
            if c['walk']: c['hopw'] = (l.get('t', 0), l.get('x', 0), None, None)
            if r[1] // NPRIO != me:
                vc = s['cpu'][r[1] // NPRIO - 1]; vc['ln'] += 1; stats['ln_max'] = max(stats['ln_max'], vc['ln'])
                if COUNTS and vc['ln'] > (NCLASS if C3LIT else NCLASS * NPRIO):
                    raise Bad(f'C3: {vc["ln"]} adds to the lent counts of thread {r[1] // NPRIO} by others '
                              f'while it took no step (at pc {vc["pc"]})')
        if r[0] == 'back' and ins[2][2][1][1] == V('i'):
            s['waived'].add(r[1] // NPRIO); stats['waives'] += 1
            vt = r[1] // NPRIO; x = l.get('ts', 0); vc = s['cpu'][vt - 1]
            if g.get(('gate', x), 0) == vt: stats['wv_holder'] += 1
            elif s['transit'].get(vt) == x:
                stats['wv_transit'] += 1; vc['wv'] += 1; stats['wv_wait_max'] = max(stats['wv_wait_max'], vc['wv'])
            elif vc['clearing'] == x: stats['wv_releaser'] += 1
            else: stats['wv_other'] += 1
            if 'wvlog' in OPTS:
                print(f'waive: pc {pc} by thread {me} of thread {vt} (at pc {vc["pc"]}) on lock {x}, '
                      f'hop {c["hops"]}, o {l.get("o", 0)}, gate {g.get(("gate", x), 0)}, '
                      f'owner {g.get(("owner", x), 0)}, transit {s["transit"].get(vt)}, clearing {vc["clearing"]}')
            if vt != me:
                vc['tb'] += 1; vc['tba'] += 1
                stats['tb_max'] = max(stats['tb_max'], vc['tb']); stats['tb_acq_max'] = max(stats['tb_acq_max'], vc['tba'])
                if COUNTS and vc['tb'] > (0 if C1LIT else 1):
                    raise Bad(f'C1: {vc["tb"]} loans taken back from thread {vt} by others while it took no step '
                              f'(at pc {vc["pc"]}), the last on lock {x} by thread {me}')
            if 15 <= vc['pc'] <= 254:                       # `wants`: inside one acquire, whoever waives
                vc['c2'] = vc.get('c2', 0) + 1; stats['c2_max'] = max(stats['c2_max'], vc['c2'])
                if vt == me: stats['c2_self'] += 1
                if COUNTS and vc['c2'] > (0 if C2LIT else 1):
                    raise Bad(f'C2: {vc["c2"]} loans taken back from thread {vt} in one acquire of lock '
                              f'{vc["l"].get("l", 0)} (at pc {vc["pc"]}), the last on lock {x} by thread {me}')
    elif h == '.cas':
        r = ref(c, ins[2]); touch(s, c, r, ins)
        old = g.get(r, 0)
        if r[0] == 'gate' and old not in (0, me) and c['woken']: c['lostf'] = 1
        if r[0] == 'owner':
            if old != 0: raise Bad(f'GZ: the owner word of lock {r[1]} is {old} at its compare-and-swap')
            if g.get(('gate', r[1]), 0) != me: raise Bad(f'GZ: thread {me} at the owner word of lock {r[1]} without its gate')
        if r[0] == 'state':
            if old != BLOCKED: raise Bad(f'W: wake of a thread in state {old}')
            stats['wakes'] += 1
            if g.get(('lost', r[1]), 0):
                stats['lw'] += 1
                if g.get(('gate', l['l']), 0) != r[1] and 'nohw' not in OPTS:
                    raise Bad(f'HW: thread {r[1]}, which had lost, woken without the gate of lock {l["l"]}')
        if pc == PC_RETAKE:
            stats['retake'] += 1
            if old != 0: stats['retake_lost'] += 1
        if old == ev(c, ins[3]):
            g[r] = ev(c, ins[4])
            if r[0] == 'owner':
                for d in s['cpu']:
                    if r[1] in d['own']: raise Bad(f'M: lock {r[1]} taken while held')
                c['own'].append(r[1]); s['transit'].pop(me, None); stats['takes'] += 1
                for d in s['cpu']:
                    if d is not c and d['acq'] == r[1] and d['lostf']: d['lpassed'] += 1
                if c['lostf']:
                    stats['lost_takes'] += 1; stats['lost_pass_max'] = max(stats['lost_pass_max'], c['lpassed'])
                    HIST[c['lpassed']] = HIST.get(c['lpassed'], 0) + 1
            if r[0] == 'gets':
                b = r[1]; c['retiring'] = b; stats['retires'] += 1
                for d in s['cpu']:
                    if b in d['own'] or d['clearing'] == b: raise Bad(f'X: lock {b} retired while held or released')
                if any(g.get(('on', t), 0) == b for t in range(1, len(s['cpu']) + 1)):
                    raise Bad(f'X: lock {b} retired with a thread enrolled')
                if g.get(('owner', b), 0) or g.get(('gate', b), 0) or g.get(('lts', b), 0) or g.get(('inh', b), 0) or b in s['transit'].values():
                    raise Bad(f'X: lock {b} retired with an owner, a turnstile, a loan or a thread in transit')
        l[ins[1]] = old
    elif h == '.xchg':
        r = ref(c, ins[2]); touch(s, c, r, ins)
        old = g.get(r, 0); g[r] = ev(c, ins[3]); l[ins[1]] = old
        if ins == ('.xchg', '_', R('below', V('l')), V('top')): c['acq'] = 0
        if r[0] == 'gate':
            if old != me: raise Bad(f'M: the gate of lock {r[1]} let go by thread {me}, its holder {old}')
            if g[r]:
                stats['hands'] += 1
                if s['transit'].get(g[r]) != r[1]: raise Bad(f'M: the gate of lock {r[1]} handed to {g[r]}, not the thread popped')
        if r[0] == 'owner':
            if old != me: raise Bad('M: a release by a thread that is not the owner')
            c['own'].remove(r[1]); c['clearing'] = r[1]
        if r[0] == 'on':
            if g[r] == 0:
                s['transit'][r[1]] = old; stats['pops'] += 1
                if g.get(('gate', old), 0) != me: raise Bad(f'M: a pop of lock {old} by thread {me}, which has not its gate')
            else:
                s['transit'].pop(me, None); s['waived'].discard(me); stats['blocks'] += 1
                s['enrol'][me] = s['enrol'].get(me, 0) + 1
        if r[0] == 'state':
            if g[r] == BLOCKED: c['asleep'] = 1
            if g[r] == RUNNING:
                if c['asleep']: c['woken'] += 1
                c['asleep'] = 0
            if g[r] == RUNNABLE: c['stall'] = random.randrange(20, 400)
        if pc == PC_REC:
            stats['recycles'] += 1; c['recyc'] = 1
            s['enrol'][me] = s['enrol'].get(me, 0) + 1; s['waived'].discard(me)
            if g.get(('on', me), 0) or me in s['transit'] or c['own'] or c['held']:
                raise Bad(f'R: thread {me} recycled enrolled, in transit or holding')
            if any(g.get(('inh', b), 0) == me for b in range(1, NLOCKS + 1)):
                raise Bad(f'R: thread {me} recycled with a record lending to it')
            if 'zero' in OPTS: g[('ep', me)] = 0
        if r[0] == 'lent' and c['recyc'] and old != g.get(('back', r[1]), 0):
            raise Bad(f'R: thread {me} recycled with a loan counted')
        if pc == PC_RECEND: c['recyc'] = 0
        if pc == PC_RPUB: c['retiring'] = 0
        if r[0] == 'inh' and ins[2] == R('inh', V('rl')) and old: raise Bad('X: a retire found the record lending')
    elif h == '.choose':
        b = ev(c, ins[2]); l[ins[1]] = v if v < b else 0
        if FLAT and ins[1] == 'p': l['p'] = 0
    elif h == '.br':
        if not evc(c, ins[1]): nxt = ins[2]
        if pc in PC_CMPS and nxt != pc + 1: check_pass(s, c, stats)
    elif h == '.jmp': nxt = ins[1]
    elif h in ('.prim', '.label'): pass
    else: raise ValueError(ins)
    c['pc'] = nxt

def check_pass(s, c, stats):
    """A: the joining line, at a pass of the re-check."""
    g, l = s['g'], c['l']
    o, l2, ch = l.get('o', 0), l.get('l2', 0), l.get('ch', 0)
    stats['passes'] += 1
    if not 1 <= l2 <= NLOCKS or not alive(g, l2): raise Bad(f'A: a pass at lock {l2}, which is dead')
    if g.get(('cls', l2), 0) + 1 != ch:
        raise Bad(f'A: a pass under chain {ch}; lock {l2} has chain {g.get(("cls", l2), 0) + 1}')
    if g.get(('on', o), 0) != l2: raise Bad(f'A: a pass with thread {o} not enrolled on {l2}')
    if s['enrol'].get(o, 0) != c['hopen']: raise Bad(f'A: a pass on another enrolment of record {o}')
    if ch not in c['held']: raise Bad('A: a pass with the chain not held')

def lent(g, t, p): return g.get(('lent', t * NPRIO + p), 0)
def back(g, t, p): return g.get(('back', t * NPRIO + p), 0)

def epri(g, t):
    b = g.get(('base', t), 0)
    for q in range(b):
        if back(g, t, q) != lent(g, t, q): return q
    return b

def check_claim(s, n):
    """The joining line's invariant, by pc (concurrency/gatelock2_view.lean's
    `Claim`, proved by concurrency/gatelock2_scan.lean's `vinv_reach`):
    `asleep`, `same`, `scK`, `pass`, `stand`, as concurrency/gatelock_sim.py
    states them, each with the second range of the losing release's walk;
    `pop`, the thread a release pops is enrolled on its lock; and `gateB`,
    a gate names a thread or none."""
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: g.get((w, i), 0)
    for y in range(0, NLOCKS + 2):
        if G('gate', y) > n: return f'gateB: lock {y} gate {G("gate", y)}'
    for k, c in enumerate(cpus):
        pc, L, me = c['pc'], c['l'], k + 1
        lv = lambda x: L.get(x, 0)
        on = G('on', me)
        if on and not (57 <= pc <= 250 and on == lv('l')): return f'asleep: cpu {k} pc {pc}'
        o = lv('o'); ep, ono = G('ep', o), G('on', o)
        if (178 <= pc <= 204 or 397 <= pc <= 423) and lv('l2') != 0 and ep == lv('e0'):
            opc = cpus[o - 1]['pc'] if 1 <= o <= n else 0
            if not (ono == lv('l2') or (ono == 0 and not 36 <= opc <= 56)):
                return f'same: cpu {k} pc {pc}, thread {o} on {ono} at {opc}'
        if ((186 <= pc <= 204 or 405 <= pc <= 423) and ep == lv('e0') and ono == lv('l2')
                and lv('sc') != G('cls', lv('l2')) + 1):
            return f'scK: cpu {k} pc {pc}'
        if 209 <= pc <= 212 or 215 <= pc <= 239 or 428 <= pc <= 431 or 434 <= pc <= 458:
            if ono != lv('l2') or lv('ch') != G('cls', lv('l2')) + 1 or not alive(g, lv('l2')):
                return f'pass: cpu {k} pc {pc}'
        hop = (pc == 240 or 101 <= pc <= 108 or 113 <= pc <= 179
               or pc == 459 or 320 <= pc <= 327 or 332 <= pc <= 398)
        if hop and lv('ch') != 0:
            x = lv('x')
            if lv('ch') != G('cls', x) + 1 or not alive(g, x) or not any(G('on', t) == x for t in range(1, n + 1)):
                return f'stand: cpu {k} pc {pc}'
        if pc == 484 and G('on', lv('t')) != lv('l'): return f'pop: cpu {k} pops {lv("t")}'
    return None

def check_scan(s, n):
    """The losing release's walk lends at a level, by pc
    (concurrency/gatelock2_view.lean's `Scan`, proved with the joining
    line): `wit`, a thread is enrolled on the lock at a level the first
    scan has not passed; `pInit`, `pW`, the level is none before the scan
    answers and one after; `tqW`, `deadW`, the turnstile read is the
    lock's and is one."""
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: g.get((w, i), 0)
    for k, c in enumerate(cpus):
        pc, L = c['pc'], c['l']
        lv = lambda x: L.get(x, 0)
        ch0 = lv('ch') == 0
        if pc <= 336: lev = 0
        elif (pc == 339 and lv('h') == 0) or pc in (342, 343): lev = lv('q') + 1
        else: lev = lv('q')
        if 314 <= pc <= 344 and (pc > 316 or lv('tw') != 0) and (pc < 320 or ch0):
            if not any(G('on', t) == lv('l') and lev <= G('tpri', t) for t in range(1, n + 1)):
                return f'wit: cpu {k} pc {pc} level {lev}'
        if (318 <= pc <= 319 or ((320 <= pc <= 340 or 342 <= pc <= 344) and ch0)) and lv('p') != NPRIO:
            return f'pInit: cpu {k} pc {pc}'
        if 320 <= pc <= 459 and (not ch0 or pc >= 345 or pc == 341) and not lv('p') < NPRIO:
            return f'pW: cpu {k} pc {pc}'
        if 333 <= pc <= 344 and ch0 and (lv('tq') != G('lts', lv('l')) or lv('tq') == 0):
            return f'tqW: cpu {k} pc {pc}'
        if pc in (334, 335) and ch0: return f'deadW: cpu {k} pc {pc}'
    return None

def check_hold(s, n):
    """Whom a gate names, by pc (concurrency/gatelock2_hold.lean's
    `HInv`): `back`, a gate names its lock's owner or a thread at a
    holder's place on that lock; and the CPU's clauses, where its gate
    is not its thread's (`mineW`, `hg1`, `freed`, `slow0`, `slowP`)
    and that a thread handed the gate asleep is off `on` (`handOn`).
    With `holdlit` the slow path's clause is gatelock_hold.lean's
    mapped by pc, which a retake of the gate won (308, 309) fails."""
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: g.get((w, i), 0)
    if HOLDLIT:
        hold = lambda p: (21 <= p <= 25 or 49 <= p <= 53 or 246 <= p <= 254 or 272 <= p <= 275
                          or 282 <= p <= 465 or 468 <= p <= 543 or p == 545)
    else:
        hold = lambda p: (21 <= p <= 25 or 49 <= p <= 53 or 246 <= p <= 254 or 272 <= p <= 275
                          or 282 <= p <= 312 or 461 <= p <= 465 or 468 <= p <= 543 or p == 545)
    for y in range(0, NLOCKS + 2):
        t = G('gate', y)
        if 1 <= t <= n:
            c = cpus[t - 1]
            if not (G('owner', y) == t or (c['l'].get('l', 0) == y and hold(c['pc']))):
                return f'back: lock {y} gate {t} at pc {c["pc"]}'
    for k, c in enumerate(cpus):
        pc, L, me = c['pc'], c['l'], k + 1
        lv = lambda x: L.get(x, 0)
        mine = G('gate', lv('l')) == me
        if pc in (23, 49) and mine and lv('gt') not in (0, me): return f'mineW: cpu {k} pc {pc}'
        if 273 <= pc <= 275 and lv('hg') == 0: return f'hg1: cpu {k} pc {pc}'
        if 276 <= pc <= 281 and mine: return f'freed: cpu {k} pc {pc}'
        if HOLDLIT:
            if (282 <= pc <= 465 or 468 <= pc <= 543 or pc == 545) and lv('hg') == 0 and mine:
                return f'slow0: cpu {k} pc {pc}'
        else:
            if 282 <= pc <= 312 and lv('hg') == 0 and (pc not in (308, 309) or lv('gt') != 0) and mine:
                return f'slow0: cpu {k} pc {pc}'
            if (461 <= pc <= 465 or 468 <= pc <= 543 or pc == 545) and lv('hg') == 0 and mine:
                return f'slowP: cpu {k} pc {pc}'
        if 246 <= pc <= 250 and mine and G('on', me) != 0: return f'handOn: cpu {k} pc {pc}'
    return None

def check_cand(s, n):
    """Whom a record may lend to, by pc (concurrency/gatelock2_cand.lean's
    `Cand`): `pinned`, the thread a walker read at the lock it stands at,
    in either walk, is a candidate of that lock; `lends`, a record lends
    only to a candidate of its lock. With `candlit` a release that has
    freed the gate and not yet returned its loan is no candidate, which
    MUST FAIL: a walker that read it at the gate is still pinned."""
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: g.get((w, i), 0)
    def cand(t, b):
        if G('gate', b) == t: return True
        if not 1 <= t <= n: return False
        c = cpus[t - 1]; pc = c['pc']; L = c['l']
        if L.get('l', 0) != b: return False
        rel = 276 <= pc <= 277 or (pc == 278 and L.get('w', 0) != 0) or 281 <= pc <= 303
        tran = (246 <= pc <= 250 and G('on', t) == 0) or 251 <= pc <= 254 or 17 <= pc <= 65
        return (rel and not CANDLIT) or tran
    for k, c in enumerate(cpus):
        pc, L = c['pc'], c['l']
        o = L.get('o', 0)
        if ((103 <= pc <= 106 or 113 <= pc <= 177 or 322 <= pc <= 325 or 332 <= pc <= 396)
                and o != 0 and not cand(o, L.get('x', 0))):
            return f'pinned: cpu {k} pc {pc} read {o} at lock {L.get("x", 0)}'
    for b in range(0, NLOCKS + 2):
        t = G('inh', b)
        if t != 0 and not cand(t, b): return f'lends: lock {b} lends to {t}'
    return None

def check_busy(s, n, stats):
    """`lends_or_busy` (concurrency/gatelock2_busy.lean's `Un.lends`),
    word for word: of every lock with a thread enrolled on it, its
    record lends; or a release of it has freed the gate on its fast
    path and is bound for its chain (`Clr`: at 276 or 277, at 278
    with the flag read set, or at 281 to 294); or a CPU holding its
    chain has not finished (`unWin`: a blocker not yet at its walk,
    a walk standing at it that has not lent, a release of it that
    has not lent). With `busylit` the release on its way is left
    out, which MUST FAIL."""
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: g.get((w, i), 0)
    def clearing(c):
        pc = c['pc']
        return pc in (276, 277) or (pc == 278 and c['l'].get('w', 0) != 0) or 281 <= pc <= 294
    def unwin(c, b):
        pc = c['pc']; L = c['l']; l = L.get('l', 0); x = L.get('x', 0)
        return ((55 <= pc <= 100 and l == b)
                or (101 <= pc <= 165 and x == b and (x == l or pc <= 108 or 113 <= pc))
                or (320 <= pc <= 384 and x == b and (x == l or pc <= 327 or 332 <= pc))
                or ((295 <= pc <= 522 or 525 <= pc <= 529) and l == b))
    for t in range(1, n + 1):
        b = G('on', t)
        if b == 0: continue
        if G('inh', b) != 0: continue
        if any(unwin(c, b) for c in cpus): continue
        if any(clearing(c) and c['l'].get('l', 0) == b for c in cpus):
            stats['busy_clr'] += 1
            if not BUSYLIT: continue
        return f'lock {b} has thread {t} enrolled, lends to nobody, and nobody is on the way: pcs {[c["pc"] for c in cpus]}'
    return None

def check_cover(s, n, stats):
    """`Cover`, `NoOwe` and `HandPend` of
    concurrency/gatelock2_progress.lean, word for word. `covlit`,
    `owelit` and `hplit` are readings that MUST FAIL (the header)."""
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: g.get((w, i), 0)
    L = lambda c, x: c['l'].get(x, 0)
    def lostG(c): return L(c, 'gt') != 0 and L(c, 'gt') != L(c, 'self')
    def ent(c): return (c['pc'] == 49 and lostG(c)) or c['pc'] in (54, 55, 56)
    def rel_active(c):
        pc = c['pc']
        if COVLIT:
            return ((pc == 308 and L(c, 'gt') == 0) or 309 <= pc <= 310
                    or (pc in (311, 312) and L(c, 'hg') != 0) or pc == 461
                    or (pc == 462 and L(c, 'tq') != 0) or 468 <= pc <= 547)
        return (276 <= pc <= 277 or (pc == 278 and L(c, 'w') != 0) or 281 <= pc <= 307
                or (pc == 308 and L(c, 'gt') == 0) or 309 <= pc <= 310
                or (pc in (311, 312) and L(c, 'hg') != 0) or pc == 461
                or (pc == 462 and L(c, 'tq') != 0) or 468 <= pc <= 547)
    def com(k, c):
        pc = c['pc']
        return 15 <= pc <= 22 or 251 <= pc <= 253 or (246 <= pc <= 250 and G('state', k + 1) == WAKING)
    on = set(v for (w, i), v in g.items() if w == 'on')
    def owes(l): return l in on or any(ent(c) and L(c, 'l') == l for c in cpus)
    for l in sorted(set(x for x in on if x >= 1) | set(L(c, 'l') for c in cpus if ent(c) and L(c, 'l') >= 1)):
        stats['cov_owes'] = stats.get('cov_owes', 0) + 1
        if G('gate', l) != 0: stats['cov_gate'] = stats.get('cov_gate', 0) + 1; continue
        if any(rel_active(c) and L(c, 'l') == l for c in cpus): stats['cov_rel'] = stats.get('cov_rel', 0) + 1; continue
        if any(com(k, c) and L(c, 'l') == l for k, c in enumerate(cpus)): stats['cov_com'] = stats.get('cov_com', 0) + 1; continue
        return f'CV: lock {l} owes a wake, its gate is free and nobody is on the way: pcs {[c["pc"] for c in cpus]}'
    for k, c in enumerate(cpus):
        l = L(c, 'l'); pc = c['pc']
        if l < 1: continue
        if pc == 462 and owes(l) and L(c, 'tq') == 0:
            return f'NO: CPU {k} at 462 on lock {l}, which owes a wake, read no turnstile'
        if ((461 if OWELIT else 463) <= pc <= 465) and owes(l):
            return f'NO: CPU {k} at {pc} on lock {l}, which owes a wake'
    for j, c in enumerate(cpus):
        if not (246 <= c['pc'] <= 250): continue
        l = L(c, 'l')
        if G('gate', l) != j + 1: continue
        if G('state', j + 1) == WAKING: continue
        if not HPLIT and any(r['pc'] in (544, 546, 547) and L(r, 't') == j + 1 and L(r, 'l') == l for r in cpus): continue
        return f'HP: thread {j + 1} asleep with the gate of lock {l}, not woken and nobody about to: pcs {[c["pc"] for c in cpus]}'
    return None

def check_level(s, n, stats):
    """The level layer's statements (concurrency/gatelock2_level.lean),
    word for word. `level_covers`: a record of `b` that lends, with
    no window open on `b` (`lendingWin`: a blocker that has said its
    level and not started its walk, or a walk of either kind standing
    at `b` that has not finished lending there; `raisedWin`: a walk
    that has raised a sleeper of `b` and does not yet stand at `b`),
    lends at least the level of every thread enrolled on `b` and past
    the store of its level. `pop_takes_best`: the thread a release
    pops is enrolled on its lock and no thread enrolled there is
    better. `walk_scanned`, `release_scanned`: the level a walk or a
    release is about to lend is no worse than any thread's enrolled
    on the lock. `level_quiet`: `level_covers` with no chain lock
    held on b's chain in place of no window. With `levlit` the
    losing release's walk has no window, with `poplit` the pop's
    range runs one pc on, with `scanlit` the walk's range starts one
    scan early, with `quietlit` the chain may be held: each MUST
    FAIL."""
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: g.get((w, i), 0)
    def lending(c, b):
        pc = c['pc']; L = c['l']; l = L.get('l', 0); x = L.get('x', 0)
        return ((96 <= pc <= 100 and l == b)
                or (101 <= pc <= 152 and x == b and (x == l or pc <= 108 or 113 <= pc))
                or (not LEVLIT and 320 <= pc <= 371 and x == b and (x == l or pc <= 327 or 332 <= pc)
                    and not (LEVTIGHT and x == l)))
    def raised(c, b):
        pc = c['pc']
        return (239 <= pc <= 240 or (not LEVLIT and 458 <= pc <= 459)) and c['l'].get('l2', 0) == b
    for b in range(1, NLOCKS + 1):
        if G('inh', b) == 0: continue
        if any(lending(c, b) or raised(c, b) for c in cpus): continue
        for k in range(n):
            if G('on', k + 1) == b and 96 <= cpus[k]['pc'] and not G('tepri', b) <= G('tpri', k + 1):
                return f'level_covers: lock {b} lends at {G("tepri", b)}, thread {k + 1} sleeps at {G("tpri", k + 1)}: pcs {[c["pc"] for c in cpus]}'
        stats['lev_judged'] += 1
    held = set()
    for c in cpus: held.update(c['held'])
    for b in range(1, NLOCKS + 1):
        if G('inh', b) == 0 or (chain(g, b) in held and not QUIETLIT): continue
        for k in range(n):
            if G('on', k + 1) == b and 96 <= cpus[k]['pc'] and not G('tepri', b) <= G('tpri', k + 1):
                return f'level_quiet: lock {b} lends at {G("tepri", b)}, thread {k + 1} sleeps at {G("tpri", k + 1)}: pcs {[c["pc"] for c in cpus]}'
    for i, c in enumerate(cpus):
        pc = c['pc']; L = c['l']; l = L.get('l', 0); t = L.get('t', 0)
        if (pc == 470 and t != 0) or 474 <= pc <= (485 if POPLIT else 484):
            if G('on', t) != l: return f'pop_takes_best: cpu {i} pc {pc}: thread {t} is enrolled on {G("on", t)}, not {l}'
            for w in range(1, n + 1):
                if G('on', w) == l and not G('tpri', t) <= G('tpri', w):
                    return f'pop_takes_best: cpu {i} pc {pc}: popped {t} at {G("tpri", t)}, thread {w} at {G("tpri", w)}'
            stats['pop_judged'] += 1
        x = L.get('x', 0); p = L.get('p', 0)
        if 126 <= pc <= 170 or (332 if SCANLIT else 345) <= pc <= 389:
            for w in range(1, n + 1):
                if G('on', w) == x and not p <= G('tpri', w):
                    return f'walk_scanned: cpu {i} pc {pc}: level {p} at lock {x}, thread {w} at {G("tpri", w)}'
            if pc >= 345: stats['scan2_judged'] += 1
        if 520 <= pc <= 534:
            for w in range(1, n + 1):
                if G('on', w) == l and not p <= G('tpri', w):
                    return f'release_scanned: cpu {i} pc {pc}: level {p} at lock {l}, thread {w} at {G("tpri", w)}'
    return None

def check(s, n, stats):
    g = s['g']; cpus = s['cpu']
    if LEVEL:
        bad = check_level(s, n, stats)
        if bad: raise Bad('L: ' + bad)
    if BUSY:
        bad = check_busy(s, n, stats)
        if bad: raise Bad('B: ' + bad)
    if COVER:
        bad = check_cover(s, n, stats)
        if bad: raise Bad(bad)
    if MOVEUP:
        for k, c in enumerate(cpus):
            pc = c['pc']; L = c['l']; p = L.get('p', 0); q = L.get('q', 0); tp = g.get(('tpri', L.get('o', 0)), 0)
            if pc in (210, 429) and q != tp: raise Bad(f'MU: cpu {k} at {pc}: q {q}, tpri[o] {tp}')
            if (pc in (211, 215, 216, 430, 434, 435) or (MOVEUPLIT and pc in (212, 431))) and not p < tp:
                raise Bad(f'MU: cpu {k} at {pc}: p {p}, tpri[o] {tp}')
            if 217 <= pc <= 238 or 436 <= pc <= 457:
                if not p < q: raise Bad(f'MU: cpu {k} at {pc}: p {p}, q {q}')
                stats['mu_judged'] = stats.get('mu_judged', 0) + 1
    if INVCL is not None:
        bad = gatelock2_regen.check_inv(s, n, INVCL)
        if bad: raise Bad('I: ' + bad)
        bad = gatelock2_regen.check_gate(s, n)
        if bad: raise Bad('G: ' + bad)
        bad = check_claim(s, n)
        if bad: raise Bad('K: ' + bad)
        bad = check_scan(s, n)
        if bad: raise Bad('S: ' + bad)
        bad = check_hold(s, n)
        if bad: raise Bad('N: ' + bad)
        bad = check_cand(s, n)
        if bad: raise Bad('C2: ' + bad)
    for b in range(1, NLOCKS + 1):
        o = g.get(('owner', b), 0)
        if o and g.get(('gate', b), 0) != o: raise Bad(f'GZ: lock {b}: owner word {o}, gate {g.get(("gate", b), 0)}')
    held = set()
    for c in cpus: held.update(c['held'])
    busy = set(b for b in range(1, NLOCKS + 1) if chain(g, b) in held)
    rel = set(c['clearing'] for c in cpus if c['clearing'])
    enr = {b: [] for b in range(1, NLOCKS + 1)}
    for t in range(1, n + 1):
        b = g.get(('on', t), 0)
        if b:
            if not 1 <= b <= NLOCKS or not alive(g, b): raise Bad(f'D: thread {t} enrolled on {b}, no live lock')
            enr[b].append(t)
    lends = {}
    for b in range(1, NLOCKS + 1):
        i = g.get(('inh', b), 0)
        if i:
            lends[(i, g.get(('tepri', b), 0))] = lends.get((i, g.get(('tepri', b), 0)), 0) + 1
            if g.get(('waiters', b), 0) != 1: raise Bad(f'F: lock {b} lends to {i} with its flag clear')
        if enr[b] and g.get(('waiters', b), 0) != 1: raise Bad(f'G: {enr[b]} enrolled on {b} with its flag clear')
    quiet_all = not held and not rel and not any(c['walk'] for c in cpus) and not any(c['recyc'] for c in cpus)
    for t in range(1, n + 1):
        if cpus[t - 1]['recyc']: continue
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
        i = g.get(('inh', b), 0); o = g.get(('gate', b), 0); e = g.get(('tepri', b), 0)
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

def ahead(g, l, tau):
    """`p + better s l q` for the thread's place (q, p) on lock l's
    queue, as concurrency/gatelock2_ws.lean's `AheadLe` counts it.
    A thread on no level's list: 0 once popped; while enrolled (a
    walker has unlinked it and not yet linked it again) the whole
    queue, which `AheadLe` AS STATED does not say: it is vacuous
    there, and with `w4lit`, which reads it so, W4 fails."""
    tq = g.get(('lts', l), 0); before = 0
    for q in range(NPRIO):
        lev = []; t = g.get(('head', tq * NPRIO + q), 0)
        while t and len(lev) < 64: lev.append(t); t = g.get(('tnext', t), 0)
        if tau in lev: return before + lev.index(tau)
        before += len(lev)
    if not W4LIT and g.get(('on', tau), 0) == l: return before   # mid-move: the whole queue
    return 0

def waits_lost(s, w):
    """The lock thread w + 1 waits on having lost, or handed
    (gatelock2_ws.lean's `WaitsLost`), or 0."""
    g = s['g']; c = s['cpu'][w]; l = c['l'].get('l', 0); pc = c['pc']
    if 95 <= pc <= 250 and g.get(('lost', w + 1), 0): return l
    if g.get(('owner', l), 0) == 0 and g.get(('gate', l), 0) == w + 1 and pc <= 254: return l
    return 0

def ws_view(s):
    """For each thread, the lock it is `LostAsleep` on (or 0) and the
    locks it is `Handed`, as gatelock2_ws.lean defines them, word for
    word: `Handed` is asked of every lock, not of the thread's own."""
    g = s['g']; out = []
    for w, c in enumerate(s['cpu']):
        pc = c['pc']; l = c['l'].get('l', 0)
        la = l if 95 <= pc <= 250 and g.get(('lost', w + 1), 0) else None
        hd = set(b for b in range(0, NLOCKS + 2)
                 if g.get(('owner', b), 0) == 0 and g.get(('gate', b), 0) == w + 1 and pc <= 254)
        out.append((la, hd, pc))
    return out

def ws_check(s, k, pre):
    """W1 at the state after the step, W2 and W3 of the step
    (`WaiterHanded`, `WaiterWakes`, `WaiterExit`), literally."""
    g = s['g']; post = ws_view(s)
    for w, ((la, hd, _), (la0, hd0, pc0)) in enumerate(zip(post, pre)):
        if 1 in WSN and la is not None and g.get(('on', w + 1), 0) == 0 and la not in hd:
            if not any(484 < r['pc'] <= 543 and r['l'].get('wk' if 496 <= r['pc'] <= 503 and not WSLIT else 't', 0) == w + 1 and r['l'].get('l', 0) == la
                       and g.get(('gate', la), 0) == j + 1 and g.get(('owner', la), 0) == 0
                       for j, r in enumerate(s['cpu'])):
                raise Bad(f'W1: thread {w + 1} lost, asleep on lock {la} and off the queue, without the gate or a hand to it')
        if 2 in WSN and la0 is not None and la != la0 and la0 not in hd:
            raise Bad(f'W2: thread {w + 1} left its sleep on lock {la0} (pc {pc0}) not handed')
        for b in (set(hd0) | ({la0} if la0 is not None else set())) if 3 in WSN else ():
            if b != la and b not in hd:
                if not (k == w and pc0 == 254 and g.get(('owner', b), 0) == w + 1):
                    raise Bad(f'W3: the wait of thread {w + 1} on lock {b} ended by a step of thread {k + 1} at pc {pre[k][2]}, its own pc {pc0}')

def queue(g, l):
    """The levels of lock l's turnstile, best first."""
    tq = g.get(('lts', l), 0); out = []
    for q in range(NPRIO):
        lev = []; t = g.get(('head', tq * NPRIO + q), 0) if tq else 0
        while t and len(lev) < 64: lev.append(t); t = g.get(('tnext', t), 0)
        out.append(lev)
    return out

def in_flight(c, l):
    """concurrency/gatelock2_wake.lean's `inFlight l c`. With `fllit`
    it is gatelock_wake.lean's at this listing's pcs: every release
    past its clear of the owner word and short of its pop, the one
    that has lost the gate's retake among them."""
    L = c['l']; pc = c['pc']
    if L.get('l', 0) != l: return False
    if FLLIT:
        return (pc in (272, 273) or (pc == 274 and L.get('w', 0) != 0) or 282 <= pc <= 461
                or (pc == 462 and L.get('tq', 0) != 0) or 468 <= pc <= 477)
    hg = L.get('hg', 0) != 0
    return (pc == 272 or (pc == 273 and hg) or (pc == 274 and L.get('w', 0) != 0 and hg)
            or (282 <= pc <= 312 and hg) or pc == 461
            or (pc == 462 and L.get('tq', 0) != 0) or 468 <= pc <= 477)

def fl_pre(s, k):
    g = s['g']; c = s['cpu'][k]; L = c['l']
    qs = {b: queue(g, b) for b in range(1, NLOCKS + 1)}
    return (c['pc'], L.get('l', 0), L.get('l2', 0), L.get('p', 0), qs,
            {b: in_flight(c, b) for b in qs})

def fl_post(s, k, pre, stats):
    """`flight_keep` of the step, and `woken_within` on the run, of
    concurrency/gatelock2_wake.lean, word for word: over every stay
    of a thread on a level of a lock's queue and every state j of
    it, the releases begun after j, less the links into better
    levels after j, less the threads ahead at j, are at most
    1 + n. With `fllow` the bound is read without `1 + a + n`."""
    kpc, kl, kl2, kp, qs, fl = pre
    g = s['g']; c = s['cpu'][k]; n = len(s['cpu'])
    for b, lev in qs.items():
        if any(lev) and fl[b] and not (kpc == 477 and kl == b) and not in_flight(c, b):
            raise Bad(f'FL: a release of lock {b}, in flight with a thread queued, left flight at pc {kpc} without a pop')
    tr = s.setdefault('ww', {})
    now = {b: queue(g, b) for b in range(1, NLOCKS + 1)}
    for b, lev in qs.items():
        for q in range(NPRIO):
            for tau in lev[q]:
                key = (tau, b, q); e = tr.get(key)
                if e is None:
                    ah = sum(len(x) for x in lev[:q]) + lev[q].index(tau)
                    e = tr[key] = [0, 0, ah]
                rel = kpc == 271 and kl == b
                arr = ((kpc in (91, 93) and kl == b) or (kpc in (234, 236, 453, 455) and kl2 == b)) and kp < q
                e[0] += rel; e[1] += arr
                over = e[0] - e[1] - e[2] if not FLLOW else e[0] - e[2] + 1 + n
                stats['ww_max'] = max(stats['ww_max'], e[0] - e[1] - e[2])
                if over > 1 + n:
                    raise Bad(f'WW: thread {tau} on level {q} of lock {b}: {e[0]} releases begun, {e[1]} links ahead, {e[2]} ahead at the start')
                if tau in now[b][q]:
                    ah = sum(len(x) for x in now[b][:q]) + now[b][q].index(tau)
                    e[2] = min(e[2], e[0] - e[1] + ah)
                else:
                    del tr[key]; stats['ww_stays'] += 1

def w4_pot(s, w, l):
    """The potential W4's proof is to descend by, less the budget:
    the threads ahead of waiter w + 1 on lock l, and 1 if another
    thread can take the lock with no further pop (`w4potlit`: without
    that 1, which MUST FAIL). Ahead of a waiter a walk has unlinked
    and not yet linked again: those at or better than the level it
    is being moved to. Returns (ahead, U)."""
    g = s['g']; cpus = s['cpu']; tau = w + 1
    G = lambda x, i: g.get((x, i), 0)
    lev = queue(g, l); ahd = None; before = 0
    for q in range(NPRIO):
        if tau in lev[q]: ahd = before + lev[q].index(tau); break
        before += len(lev[q])
    if ahd is None:
        ahd = 0
        if G('on', tau) == l:
            for m in cpus:
                if ((224 <= m['pc'] <= 236 or 443 <= m['pc'] <= 455) and m['l'].get('l2', 0) == l
                        and m['l'].get('o', 0) == tau):
                    ahd = sum(len(lev[q]) for q in range(min(NPRIO, m['l'].get('p', 0) + 1)))
    U = 0; gt = G('gate', l)
    if G('owner', l) == 0 and gt != tau:
        U = 1
        if gt != 0:
            c = cpus[gt - 1]; pc = c['pc']; L = c['l']
            if pc in (272, 273) or (pc == 274 and L.get('w', 0) != 0) or 282 <= pc <= 312 or 461 <= pc <= 462 or 468 <= pc <= 477:
                U = 0
            elif 478 <= pc <= 547:
                pt = L.get('wk', 0) if 496 <= pc <= 503 else L.get('t', 0)
                if pt == tau: U = 0
    return (ahd, 0 if W4POTLIT else U)

def w4_pre(s, k):
    c = s['cpu'][k]; L = c['l']
    pot = None
    if W4POT:
        pot = {}
        for w in range(len(s['cpu'])):
            l = waits_lost(s, w)
            if l: pot[w] = (l, w4_pot(s, w, l))
    return (c['pc'], L.get('l', 0), L.get('l2', 0), L.get('p', 0), L.get('o', 0),
            {b: s['g'].get(('owner', b), 0) for b in range(0, NLOCKS + 2)},
            {w: s['g'].get(('tpri', w + 1), 0) for w in range(len(s['cpu']))}, pot)

def w4_post(s, k, pre, stats):
    """W4 on the run: over every wait and every state j of it, the
    takings of the lock by others after j, less the links ahead of
    the waiter after j, less the threads ahead of it at j. The
    statement says at most 2."""
    kpc, kl, kl2, kp, ko, own, tpri, pot = pre
    g = s['g']
    if W4POT:
        for w, (wl, (a0, u0)) in pot.items():
            if waits_lost(s, w) != wl: continue
            a1, u1 = w4_pot(s, w, wl)
            take = 1 if (k != w and own.get(wl) != k + 1 and g.get(('owner', wl), 0) == k + 1) else 0
            arr = 1 if (((kpc in (91, 93) and kl == wl) or (kpc in (234, 236, 453, 455) and kl2 == wl and ko != w + 1))
                        and kp < tpri[w]) else 0
            stats['pot_judged'] = stats.get('pot_judged', 0) + 1
            stats['pot_takes'] = stats.get('pot_takes', 0) + take
            if a1 + u1 + take > a0 + u0 + arr:
                raise Bad(f'P4: thread {w + 1} on lock {wl}: step of cpu {k} at {kpc}: ahead {a0} -> {a1}, U {u0} -> {u1}, '
                          f'taking {take}, arrival {arr}: pcs {[c["pc"] for c in s["cpu"]]}')
    for w, c in enumerate(s['cpu']):
        tr = c.get('w4'); l = waits_lost(s, w)
        if tr:
            wl = tr[0]
            if k != w and own.get(wl) != k + 1 and g.get(('owner', wl), 0) == k + 1: tr[1] += 1
            if (((kpc in (91, 93) and kl == wl) or (kpc in (234, 236, 453, 455) and kl2 == wl
                                                    and (W4LIT or ko != w + 1)))
                    and kp < tpri[w]): tr[2] += 1
            if l == wl: tr[3] = min(tr[3], tr[1] - tr[2] + ahead(g, wl, w + 1))
            tr[4] = max(tr[4], tr[1] - tr[2] - tr[3])
            stats['w4_takes_max'] = max(stats['w4_takes_max'], tr[1])
            if tr[4] > 2: raise Bad(f'W4: thread {w + 1} on lock {wl}: {tr[1]} takings by others, {tr[2]} links ahead, over R + A + 2 by {tr[4] - 2}')
            if l != wl:
                W4H[tr[4]] = W4H.get(tr[4], 0) + 1; stats['w4_waits'] += 1; c['w4'] = tr = None
        if l and not tr: c['w4'] = [l, 0, 0, ahead(g, l, w + 1), -ahead(g, l, w + 1)]

C1POTLIT = next((o[9:] for o in OPTS if o.startswith('c1potlit=')), '')
C1POT = 'c1pot' in OPTS or bool(C1POTLIT) or SCHED in ('backs', 'backsacq')
WAIVE_PCS = (153, 372)
def c1_psi(s, t):
    """The potential C1's proof is to descend by, of thread `t`:
    records that name it at a lock whose gate is not its own (E);
    waives of it in flight (P); a walk that has read it as the
    gate's thread, or will lend to it, where the gate is no longer
    its own and the record does not name it (H); and one while a
    wake-side loan to it can still come: it is enrolled past its own
    return of a stale loan, or a release has it in hand (G)."""
    g = s['g']; n = len(s['cpu'])
    E = sum(1 for x in range(1, NLOCKS + 1) if g.get(('inh', x), 0) == t and g.get(('gate', x), 0) != t)
    P = sum(1 for c in s['cpu'] if c['pc'] in WAIVE_PCS and c['l'].get('i', 0) == t)
    def win(c):
        pc = c['pc']
        return 103 <= pc <= 136 or 146 <= pc <= 165 or 322 <= pc <= 355 or 365 <= pc <= 384
    H = 0
    if C1POTLIT != 'h':
        for c in s['cpu']:
            x = c['l'].get('x', 0)
            if c['id'] != t - 1 and win(c) and c['l'].get('o', 0) == t and g.get(('gate', x), 0) != t \
               and g.get(('inh', x), 0) != t: H += 1
    def hand(c):
        if not (484 < c['pc'] <= 529): return 0
        return c['l'].get('wk', 0) if 496 <= c['pc'] <= 503 else c['l'].get('t', 0)
    G = 0
    if C1POTLIT != 'g':
        if g.get(('on', t), 0) != 0 and s['cpu'][t - 1]['pc'] >= 66: G += 1
        G += sum(1 for c in s['cpu'] if c['id'] != t - 1 and hand(c) == t)
    return E + P + H + G, (E, P, H, G)

C1INVLIT = next((o[9:] for o in OPTS if o.startswith('c1invlit=')), '')
C1INV = 'c1inv' in OPTS or bool(C1INVLIT)
def pin_p(pc): return 103 <= pc <= 106 or 113 <= pc <= 177 or 322 <= pc <= 325 or 332 <= pc <= 396
def c1_inv(s, stats):
    """What C1's proof needs of a walk that waives (I1:;
    gatelock2_waive.lean's `WInv` and `XInv`). R1: a release bound for
    the fast free of its gate (275, or 274 having read the flag clear)
    finds its lock's record lending to nobody or to itself. RP: a walk
    pinned at that lock has read that release as the gate's thread.
    PG: where a walk is pinned at a lock whose record names another
    than the thread it read, the gate is still that thread's. RF: a
    walk refused at a lock finds the record naming a thread, not the
    one it read. WV, NF, IO: past its clear of the record the gate is
    still the thread's it read, no release of that lock is bound for
    the fast free, and the thread waived is not the thread read."""
    g = s['g']
    for c in s['cpu']:
        pc = c['pc']; l = c['l']; me = c['id'] + 1
        fast = pc == 275 or (pc == 274 and l.get('w', 0) == 0) or (C1INVLIT == 'r1' and pc == 274)
        if fast:
            y = l.get('l', 0); stats['i1_fast'] += 1
            if g.get(('inh', y), 0) not in (0, me):
                raise Bad(f'I1: R1: thread {me} at {pc}, bound for the fast free of lock {y}, whose record names {g.get(("inh", y), 0)}')
            for d in s['cpu']:
                if d is not c and pin_p(d['pc']) and d['l'].get('x', 0) == y and d['l'].get('o', 0) not in (0, me):
                    raise Bad(f'I1: RP: thread {me} at {pc} bound for the fast free of lock {y}; thread {d["id"] + 1} pinned there at {d["pc"]} read {d["l"].get("o", 0)}')
        if pin_p(pc) and l.get('o', 0) != 0:
            x = l.get('x', 0); o = l['o']; i = g.get(('inh', x), 0)
            if i not in (0, o):
                stats['i1_pg'] += 1
                if g.get(('gate', x), 0) != o:
                    raise Bad(f'I1: PG: thread {me} pinned at lock {x} at {pc} read {o}; the record names {i}, the gate {g.get(("gate", x), 0)}')
        q = pc - 219 if 349 <= pc <= 374 else pc           # the losing release's walk, 219 later
        wv = q == 130 or (q in (131, 146) and l.get('ok', 1) == 0) or 147 <= q <= 155
        if C1INVLIT == 'wv' and q in (131, 146): wv = True
        if wv:
            x = l.get('x', 0); o = l.get('o', 0); stats['i1_n'] += 1
            if g.get(('gate', x), 0) != o:
                raise Bad(f'I1: WV: thread {me} at {pc}, refused at lock {x} or waiving there, read {o}; the gate is {g.get(("gate", x), 0)}')
            if q <= 152 and g.get(('inh', x), 0) in (0, o):
                raise Bad(f'I1: RF: thread {me} at {pc}, refused at lock {x}, read {o}; the record names {g.get(("inh", x), 0)}')
            if q in (148, 150, 151, 152, 153) and l.get('i', 0) in (0, o):
                raise Bad(f'I1: IO: thread {me} at {pc} at lock {x} read {o} and is to waive {l.get("i", 0)}')
            for d in s['cpu']:
                dp = d['pc']
                if d is not c and (dp == 275 or (dp == 274 and d['l'].get('w', 0) == 0)) and d['l'].get('l', 0) == x:
                    raise Bad(f'I1: NF: thread {me} at {pc} waiving at lock {x}; thread {d["id"] + 1} at {dp} is bound for its fast free')

C2INVLIT = 'c2invlit' in OPTS
C2INV = 'c2inv' in OPTS or C2INVLIT
def c2_inv(s, stats):
    """What C2's proof needs (A:; gatelock2_wacq.lean's `LInv` and
    `AInv`, read as their consequence at a naming). L3: from the store
    of `lost[self]` to the wake (55 to 251) the word is the CPU's `lo`.
    L1: a record that names a thread at a lock whose gate is not that
    thread's finds it, if in its acquire (15 to 254), past its first
    pass: `lo` set, or at 246 to 252 (a sleeper popped). L2: the same
    of a walk refused (the record's thread) or waiving (its `i`)."""
    g = s['g']; cpus = s['cpu']
    def past(t):
        c = cpus[t - 1]; pc = c['pc']
        if not 15 <= pc <= 254: return True
        return c['l'].get('lo', 0) != 0 or (not C2INVLIT and 246 <= pc <= 252)
    for c in cpus:
        pc = c['pc']; me = c['id'] + 1
        if 55 <= pc <= 251 and g.get(('lost', me), 0) != c['l'].get('lo', 0):
            raise Bad(f'A: L3: thread {me} at {pc}: lost {g.get(("lost", me), 0)}, lo {c["l"].get("lo", 0)}')
    for y in range(0, NLOCKS + 2):
        t = g.get(('inh', y), 0)
        if 1 <= t <= len(cpus) and g.get(('gate', y), 0) != t:
            stats['a_judged'] = stats.get('a_judged', 0) + 1
            if not past(t):
                raise Bad(f'A: L1: lock {y} names thread {t} at {cpus[t - 1]["pc"]} in its first pass; the gate is {g.get(("gate", y), 0)}')
    for c in cpus:
        pc = c['pc']; l = c['l']
        q = pc - 219 if 349 <= pc <= 374 else pc
        rf = q == 130 or (q in (131, 146) and l.get('ok', 1) == 0) or 147 <= q <= 152
        t = g.get(('inh', l.get('x', 0)), 0) if rf else (l.get('i', 0) if 153 <= q <= 155 else 0)
        if 1 <= t <= len(cpus):
            stats['a_judged'] = stats.get('a_judged', 0) + 1
            if not past(t):
                raise Bad(f'A: L2: thread {c["id"] + 1} at {pc} is to waive thread {t}, at {cpus[t - 1]["pc"]} in its first pass')

C3POTLIT = next((o[9:] for o in OPTS if o.startswith('c3potlit=')), '')
C3POT = 'c3pot' in OPTS or bool(C3POTLIT) or SCHED in ('lends', 'lends2')
FLIGHT = ((135, 136), (141, 142), (164, 165), (354, 355), (360, 361), (383, 384), (528, 529), (534, 535))
def c3_phi(s, t, x):
    """The room left at lock `x` for adds to thread `t`'s `lent`
    counts: the level being stored by a lend_inherit in flight for
    it; else the level its record lends at; else NPRIO while it can
    still be lent to there (the gate is its own, a pinned walk read
    it, it sleeps there past its own return, or a release has it in
    hand: `wk` from 495, as gatelock2_sleep.lean's `pT` reads it and
    gatelock2_lends.lean's `room` with it), and 0 otherwise."""
    g = s['g']
    for c in s['cpu']:
        if c['id'] == t - 1: continue
        if any(a <= c['pc'] <= b for a, b in FLIGHT) and c['l'].get('ts', 0) == x and c['l'].get('t', 0) == t:
            return c['l'].get('p', 0)
    if g.get(('inh', x), 0) == t: return g.get(('tepri', x), 0)
    if g.get(('gate', x), 0) == t: return NPRIO
    if g.get(('on', t), 0) == x and s['cpu'][t - 1]['pc'] >= 66: return NPRIO
    for c in s['cpu']:
        if c['id'] == t - 1: continue
        if C3POTLIT != 'pin' and pin_p(c['pc']) and c['l'].get('x', 0) == x and c['l'].get('o', 0) == t: return NPRIO
        if 484 < c['pc'] <= 543 and c['l'].get('l', 0) == x and \
           (c['l'].get('wk', 0) if 495 <= c['pc'] <= 503 else c['l'].get('t', 0)) == t: return NPRIO
    return 0

def c3_pre(s):
    n = len(s['cpu'])
    return [(sum(c3_phi(s, t, x) for x in range(1, NLOCKS + 1)),
             sum(lent(s['g'], t, p) for p in range(NPRIO))) for t in range(1, n + 1)]

def c3_post(s, k, bpc, pre, stats):
    post = c3_pre(s)
    for t in range(1, len(s['cpu']) + 1):
        if t == k + 1: continue
        (a, la), (b, lb) = pre[t - 1], post[t - 1]
        stats['c3_judged'] += 1; stats['c3_room_max'] = max(stats['c3_room_max'], a)
        if b > a: raise Bad(f'P3: the room of thread {t} (at pc {s["cpu"][t - 1]["pc"]}) rose from {a} to {b} '
                            f'at a step of thread {k + 1} at {bpc}')
        if lb > la:
            stats['c3_adds'] += 1
            if b + (lb - la) > a:
                raise Bad(f'P3: an add to thread {t} at {bpc} by thread {k + 1} left its room at {b}, from {a}')

def c1_pre(s):
    return [c1_psi(s, t) for t in range(1, len(s['cpu']) + 1)]

def c1_post(s, k, bpc, pre, stats):
    for t in range(1, len(s['cpu']) + 1):
        b, parts = c1_psi(s, t); a = pre[t - 1][0]
        stats['c1_max'] = max(stats['c1_max'], b)
        if b > 1: raise Bad(f'P1: the potential of thread {t} (at pc {s["cpu"][t - 1]["pc"]}) is {b}: '
                            f'E, P, H, G = {parts}, after a step of thread {k + 1} at {bpc}')
        if t != k + 1:
            stats['c1_judged'] += 1
            waive = bpc in WAIVE_PCS and pre[t - 1][1][1] > parts[1]
            if b > a: raise Bad(f'P1: the potential of thread {t} (at pc {s["cpu"][t - 1]["pc"]}) rose from {a} to {b} '
                                f'{pre[t - 1][1]} -> {parts} at a step of thread {k + 1} at {bpc}')
            if waive:
                stats['c1_waives'] += 1
                if b + 1 > a: raise Bad(f'P1: a waive of thread {t} did not lower its potential')

def new_state(n):
    return {'g': {}, 'transit': {}, 'waived': set(), 'enrol': {},
            'cpu': [{'id': k, 'pc': 0, 'l': {}, 'held': [], 'own': [], 'clearing': 0, 'walk': 0, 'hops': 0,
                     'refused': 0, 'hopw': None, 'hopen': 0, 'asleep': 0, 'stall': 0, 'recyc': 0,
                     'retiring': 0, 'acq': 0, 'woken': 0, 'lostf': 0, 'lpassed': 0, 'wv': 0,
                     'tb': 0, 'tba': 0, 'ln': 0, 'lc': 0} for k in range(n)]}

def plot_start(s, n, P, k, step, stats):
    """`lose`: a release has read the flag clear and holds the gate
    (275). With the three CPUs in the wings and a free lock of a
    higher class the plot starts: W, the best level of the three,
    enrols behind the release; Y takes the second lock; X takes the
    gate from the release and then sleeps on the second lock."""
    g = s['g']; b = s['cpu'][k]['l'].get('l', 0); wings = P['wings']
    G = lambda w, i: g.get((w, i), 0)
    if len(wings) < 3 or k in wings or not alive(g, b): return
    up = [x for x in range(1, NLOCKS + 1) if alive(g, x) and chain(g, x) > chain(g, b)
          and G('gate', x) == 0 and not any(G('on', t) == x for t in range(1, n + 1))]
    if not up: return
    o = sorted(wings, key=lambda j: G('base', j + 1))    # the walk hops only to raise: W better than X
    P.update(ph=1, R=k, b=b, l2=min(up, key=lambda x: chain(g, x)), W=o[0], Y=o[1], X=o[2], t0=step)
    stats['plots'] += 1

def plot_step(s, n, P, step, stats):
    """The plot's next move: the CPUs held back, and the one steered
    at its `choose` with (op, lock). Everything else runs at random."""
    g = s['g']; cpus = s['cpu']
    G = lambda w, i: g.get((w, i), 0)
    if 'ph' not in P:
        # no plot: up to three CPUs idle with nothing held wait in the wings
        wings = P.setdefault('wings', [])
        for j in range(n):
            c = cpus[j]
            if len(wings) < 3 and j not in wings and c['pc'] == PC_IDLE and not c['stall'] and not c['asleep'] \
                    and not c['held'] and c['l'].get('top', 0) == 0:
                wings.append(j)
        return set(wings), {}
    R, W, X, Y, b, l2 = P['R'], P['W'], P['X'], P['Y'], P['b'], P['l2']; ph = P['ph']; rpc = cpus[R]['pc']
    def end(done):
        stats['plots_done'] += done; P.clear(); return set(), {}
    if step - P['t0'] > 6000 or not (alive(g, b) and alive(g, l2) and chain(g, l2) > chain(g, b)): return end(0)
    if ph == 1:                                   # a thread enrols behind the release
        if G('waiters', b) == 1 and G('on', W + 1) == b and cpus[W]['asleep'] and not cpus[W]['held']:
            P['ph'] = 2; P['t0'] = step
        return {R, X, Y}, {W: (0, b)}
    if ph == 2:                                   # the release frees the gate and looks again
        if rpc == 281: P['ph'] = 3; P['t0'] = step
        elif not 275 <= rpc <= 281: return end(0)
        return {X, Y}, {R: None}
    if ph == 3:                                   # the second lock is held
        if G('owner', l2) == Y + 1 and cpus[Y]['pc'] == PC_IDLE: P['ph'] = 4; P['t0'] = step
        return {R, X}, {Y: (0, l2)}
    if G('owner', l2) != Y + 1: return end(0)
    if ph == 4:                                   # X takes the gate and the lock
        if G('owner', b) == X + 1 and cpus[X]['pc'] == PC_IDLE: P['ph'] = 5; P['t0'] = step
        elif G('gate', b) not in (0, X + 1): return end(0)
        return {R, Y}, {X: (0, b)}
    if ph == 5:                                   # and sleeps on the second lock
        if G('on', X + 1) == l2 and cpus[X]['asleep'] and not cpus[X]['held']: P['ph'] = 6; P['t0'] = step
        elif G('owner', b) != X + 1: return end(0)
        return {R, Y}, {X: (0, l2)}
    if rpc == PC_IDLE: return end(1)              # the release takes the chain, loses the retake and walks
    return {Y}, {R: None}

WAIT_PCS = ((42, 46), (197, 201), (290, 294), (416, 420))
def awaited(s, j, depth=0):
    """The CPU whose step the rank of `j` waits on (gatelock2_bound's
    `aw`): `j` itself unless it waits unserved for a chain lock; then
    whoever is awaited by the CPU that holds the chain or has the
    ticket served."""
    c = s['cpu'][j]; g = s['g']; pc = c['pc']
    if depth > NCLASS + 1 or not any(a <= pc <= b for a, b in WAIT_PCS): return j
    ch = c['l'].get('ch', 0) if 185 <= pc <= 214 or 404 <= pc <= 433 else c['l'].get('b', 0)
    if g.get(('lk_owner', ch), 0) == c['l'].get('tk', 0): return j
    for k, o in enumerate(s['cpu']):                # who has the chain, or the ticket being served
        if k == j or ch not in o['held']: continue
        w = any(a <= o['pc'] <= b for a, b in WAIT_PCS)
        och = o['l'].get('ch', 0) if 185 <= o['pc'] <= 214 or 404 <= o['pc'] <= 433 else o['l'].get('b', 0)
        if not (w and och == ch) or g.get(('lk_owner', ch), 0) == o['l'].get('tk', -1):
            return awaited(s, k, depth + 1)
    return j

LOSS_OWN = 24                                    # gatelock2_ws.lean
def w5p_slow(n):
    """LEND_WAIT n 1 + LEND_SECTION_MAX n 1 (gatelock2_rank.lean:
    LEND_OWN = 1530)."""
    return (n + 1) * 1530 * (2 * n + 1) ** (NCLASS - 1)

def w5p_walking(s, j):
    """`LostWalking` and not `Handed` (gatelock2_ws.lean), of thread
    j + 1 at the lock it wants."""
    c = s['cpu'][j]; g = s['g']; pc = c['pc']; l = c['l'].get('l', 0)
    if not (c['l'].get('lo', 0) != 0 and (21 <= pc <= 94 or pc == 253)): return False
    return not (g.get(('owner', l), 0) == 0 and g.get(('gate', l), 0) == j + 1)

def w5p_count(s, k, stats):
    """Before CPU `k`'s step: of every thread on the stretch from its
    loss to its link, whether the step is by the CPU awaited there,
    and the count against LOSS_OWN + SLOW."""
    n = len(s['cpu'])
    for j, c in enumerate(s['cpu']):
        if w5p_walking(s, j):
            if 'w5p' not in c: c['w5p'] = 0; stats['w5p_n'] += 1
            if awaited(s, j) == k or (W5PLIT and k == j): c['w5p'] += 1
            stats['w5p_max'] = max(stats['w5p_max'], c['w5p'])
            if c['w5p'] > LOSS_OWN + w5p_slow(n):
                raise Bad(f"W5': thread {j + 1} from its loss to its link: {c['w5p']} awaited steps, "
                          f'over {LOSS_OWN + w5p_slow(n)}')
        else:
            c.pop('w5p', None)

def rel_count(s, k, stats):
    """Beside the bound layer's two release theorems, counted and not
    judged but for one thing: of every release under its lock's chain
    (295 to 555), the steps taken by the CPU it awaits. One that
    stays on the pop's side must await ONLY ITSELF (`pop_awaits`;
    R: if not) and its count is `rel_keep_max`, beside LEND_POP = 333;
    one that loses its retake and walks counts into `rel_lose_max`,
    beside LEND_SECTION_MAX n b, and `rel_lose_waits` is how many of
    those waited unserved for a hop's chain."""
    for j, c in enumerate(s['cpu']):
        pc = c['pc']
        if 295 <= pc <= 555:
            r = c.setdefault('relc', {'n': 0, 'lost': 0, 'waited': 0})
            a = awaited(s, j)
            if 313 <= pc <= 460: r['lost'] = 1
            if a != j:
                r['waited'] = 1
                if not r['lost']: raise Bad(f'R: a release at {pc} that has not lost its retake awaits cpu {a}')
            if a == k: r['n'] += 1
        elif c.get('relc'):
            r = c.pop('relc')
            if r['lost']:
                stats['rel_lose_max'] = max(stats['rel_lose_max'], r['n']); stats['rel_lose_waits'] += r['waited']
            else:
                stats['rel_keep_max'] = max(stats['rel_keep_max'], r['n'])

def ret_count(s, k, bpc, stats):
    """Counted beside the progress layer's measure: a release that
    takes the gate BACK (307) and how it ends, between two takings of
    its lock. `ret_a`: it hands the gate to a sleeper that had lost.
    `ret_b`: it frees the gate and wakes a first-time sleeper, so the
    gate went free, to a release, and back to free with no taking.
    `ret_c`: the same with the turnstile empty (465). `ret_max`: the
    most returns of kind b or c for one lock between two takings.
    Judged, RT: a return of kind c with a thread enrolled on the
    lock, which the proof says cannot be."""
    c = s['cpu'][k]; g = s['g']; l = c['l'].get('l', 0)
    rk = s.setdefault('retk', {}); rn = s.setdefault('retn', {})
    if bpc == 254 and g.get(('owner', l), 0) == k + 1: rn[l] = 0
    if bpc == 307 and c['pc'] == 308 and c['l'].get('gt', 1) == 0: rk[l] = k; stats['retaken'] += 1
    if rk.get(l) == k and bpc in (465, 543, 545):
        del rk[l]
        if bpc == 543: stats['ret_a'] += 1; return
        kind = 'ret_c' if bpc == 465 else 'ret_b'
        stats[kind] += 1; rn[l] = rn.get(l, 0) + 1
        stats['ret_max'] = max(stats['ret_max'], rn[l])
        if bpc == 465 and any(g.get(('on', t), 0) == l for t in range(1, len(s['cpu']) + 1)):
            raise Bad(f'RT: a release that took the gate of lock {l} back found its turnstile empty with a thread enrolled')

def run(seed, stats):
    random.seed(seed)
    n = NFIX or random.choice([2, 3, 4, 4, 6, 8])
    s = new_state(n)
    P = {}
    for step in range(STEPS):
        held, steer = plot_step(s, n, P, step, stats) if LOSE else (set(), {})
        live = [k for k in range(n) if s['cpu'][k]['stall'] == 0 and k not in held]
        for c in s['cpu']:
            if c['stall']: c['stall'] -= 1
        awake = [k for k in live if not (s['cpu'][k]['asleep'] and s['g'].get(('state', k + 1), 0) == BLOCKED
                                         and not (s['cpu'][k]['held'] and not THIN))]
        if FREEZE:
            c0 = s['cpu'][0]
            if not P.get('frozen'):
                held0 = len(c0['own'])
                if (held0 >= FREEZE and c0['pc'] == PC_IDLE) or \
                   (held0 >= FREEZE - 1 and c0['asleep'] and random.random() < 0.002) or \
                   (held0 >= 1 and 275 <= c0['pc'] <= 281 and random.random() < 0.3):
                    P['frozen'] = step; stats['frz'] += 1; P['frz_pc'] = c0['pc']; P['frz_own'] = held0
            if P.get('frozen'):
                live = [k for k in live if k != 0]; awake = [k for k in awake if k != 0]
                stats['frz_ln'] = max(stats['frz_ln'], c0['ln'])
                if c0['ln'] > P.get('best', 0):
                    P['best'] = c0['ln']
                    if c0['ln'] >= stats['frz_best']:
                        stats['frz_best'] = c0['ln']; stats['frz_at'] = P['frz_pc'] * 10 + P['frz_own']
        pool = awake or live or [k for k in range(n) if not (FREEZE and P.get('frozen') and k == 0)]
        want = [k for k in steer if k in pool]
        k = random.choice(want) if want and random.random() < 0.9 else random.choice(pool)
        c = s['cpu'][k]; g = s['g']
        if random.random() < STALL and not c['asleep'] and k not in steer: c['stall'] = random.randrange(50, 1500)
        ins = PROG[c['pc']]
        v = random.randrange(8)
        if ins[0] == '.choose':
            v = random.randrange(ev(c, ins[2]))
            if DEEP and ins[1] == 'l' and random.random() < 0.9:
                tc = c['l'].get('tc', 0)
                up = sorted((chain(g, b), b) for b in range(1, NLOCKS + 1) if alive(g, b) and chain(g, b) > tc)
                if up: v = up[0][1] - 1                      # a lock of the next class up
                if not tc and random.random() < 0.5: v = k % NLOCKS
            if DEEP and ins[1] == 'p' and c['pc'] < 6: v = (k + 1) % NPRIO
            if WAIVE and not DEEP and ins[1] == 'l' and random.random() < 0.85: v = 0   # one lock, fought over
            if DEEP and ins[1] == 'hv' and ins[2] == ('.lit', NCLASS) and random.random() < 0.7:
                v = c['l'].get('rl', 1) - 1
            if ins[1] == 'op':
                x = random.random()
                v = 0 if x < 0.42 else (1 if x < 0.75 else (2 if x < 0.9 else (3 if x < 0.94 else 4)))
                if FREEZE and P.get('frozen'):
                    v = 0 if x < 0.5 else (1 if x < 0.75 else (3 if x < 0.97 else 4))
                spread = len(set(g.get(('cls', b), 0) for b in range(1, NLOCKS + 1))) == NLOCKS
                if DEEP and v == 4 and spread and random.random() < 0.9: v = 0   # the classes stand
                if LOSE and 'ph' in P and v >= 3: v = 1                          # no lock dies under a plot
            if steer.get(k):
                if ins[1] == 'op': v = steer[k][0]
                if ins[1] == 'l': v = steer[k][1] - 1
        try:
            pre = w4_pre(s, k) if W4 else None
            wsp = ws_view(s) if WS else None
            flp = fl_pre(s, k) if FL else None
            bpc = c['pc']
            rel_count(s, k, stats)
            if W5P: w5p_count(s, k, stats)
            c1p = c1_pre(s) if C1POT else None
            c3p = c3_pre(s) if C3POT else None
            tr0 = set(s['transit']) if WAIVE else None
            exec1(s, k, v, stats)
            check(s, n, stats)
            if C1INV: c1_inv(s, stats)
            if C2INV: c2_inv(s, stats)
            ret_count(s, k, bpc, stats)
            if LOSE and 'ph' not in P and c['pc'] == 275 and bpc == 274:
                plot_start(s, n, P, k, step, stats)
            if WS: ws_check(s, k, wsp)
            if W4: w4_post(s, k, pre, stats)
            if C1POT: c1_post(s, k, bpc, c1p, stats)
            if C3POT: c3_post(s, k, bpc, c3p, stats)
            if FL: fl_post(s, k, flp, stats)
            if BUSY:
                if c['pc'] == 460 and bpc == 330 and c['l'].get('ch', 0) == 0: stats['lw_none'] += 1
            if WAIVE:
                for t in set(s['transit']) - tr0:           # just popped without the gate
                    if random.random() < 0.8: s['cpu'][t - 1]['stall'] = random.randrange(300, 4000)
        except Bad as e:
            print(f'seed {seed} n={n} step {step} cpu {k} pc {c["pc"]}: {e}')
            return False
    stats['steps'] += STEPS
    return True

# The directed schedules. Each is the run a variant fails on, found
# by reading (PLAN.md, "G8s"): no random run above reaches a walker
# held between its two readings across another thread's whole wake,
# section and exit. With no variant each must pass every check, the
# walker refused at its re-check; with its variant it must fail the
# check named. Threads are CPUs 0 to 3 (thread k + 1); locks 1 to 3.
def sched_run(name):
    n = {'losthop2': 5, 'w4hop': 8, 'backs': 5, 'backsacq': 5, 'lends': 8, 'lends2': 8}.get(name, 4); s = new_state(n); stats = {k: 0 for k in STAT_KEYS}; st = [0]
    g = s['g']
    def step(k, v=0):
        pre = w4_pre(s, k) if W4 else None
        bpc = s['cpu'][k]['pc']
        if W5P: w5p_count(s, k, stats)
        c1p = c1_pre(s) if C1POT else None
        c3p = c3_pre(s) if C3POT else None
        exec1(s, k, v, stats); check(s, n, stats); st[0] += 1
        if C3POT: c3_post(s, k, bpc, c3p, stats)
        if C1INV: c1_inv(s, stats)
        if C2INV: c2_inv(s, stats)
        ret_count(s, k, bpc, stats)
        if W4: w4_post(s, k, pre, stats)
        if C1POT: c1_post(s, k, bpc, c1p, stats)
    def go(k, pc, ch=()):
        ch = list(ch); lim = 0
        while s['cpu'][k]['pc'] != pc:
            c = s['cpu'][k]
            step(k, ch.pop(0) if PROG[c['pc']][0] == '.choose' else 0)
            lim += 1
            if lim > 4000: raise Bad(f'sched: cpu {k} does not reach {pc} (at {c["pc"]})')
        assert not ch, 'sched: choices left over'
    IDLE = PC_IDLE
    def op(k, o, ch=(), to=IDLE): go(k, IDLE + 1, [o]); go(k, to, ch)
    def take(k, l, to=IDLE): op(k, 0, [l - 1], to)
    def release(k, to=IDLE): op(k, 1, (), to)
    def off(k): op(k, 2, (), PC_OFF)
    def on(k): go(k, IDLE)
    def recycle(k, base): op(k, 3, [base])
    def retire(k, l, cls, hv=NCLASS + 2): op(k, 4, [l - 1, hv, cls])
    def block(k, l, holder, to=PC_SLEEP):
        off(holder); take(k, l, to); on(holder)
    passes = lambda: stats['passes']
    try:
        if name == 'zero':
            # FAULT 1. Locks 1, 2, 3 of classes 0, 1, 2. T3 holds 3;
            # T2 holds 2 and sleeps on 3; T1 holds 1 and sleeps on 2;
            # w = T0 blocks on 1 and walks: at 1 it raises T1 on 2, at
            # 2 it lends to T2, reads T2's count (2: its first
            # enrolment) and lock 3, and lets go of chain 2. Held
            # there. T3 releases 3 (T2 popped); T2 takes 3, releases 3
            # and 2 (T1 popped), holds nothing, ends: recycled. T3
            # takes 3 again; the new thread in T2's record blocks on 3
            # for the first time. w goes on.
            W, T1, T2, T3 = 0, 1, 2, 3
            for k, b in ((W, 0), (T1, 3), (T2, 3), (T3, 3)): go(k, IDLE, [b])
            retire(T3, 2, 1); retire(T3, 3, 2)
            take(T3, 3); take(T2, 2); take(T1, 1)
            block(T2, 3, T3); take(T1, 2, PC_SLEEP)
            take(W, 1, PC_E0); go(W, PC_E0 + 1)       # hop 1's count: of T1
            assert s['cpu'][W]['l']['o'] == T1 + 1
            go(W, PC_E0); assert s['cpu'][W]['l']['o'] == T2 + 1 and s['cpu'][W]['l']['x'] == 2
            p0 = passes(); go(W, PC_P3)                        # e0, l2 = 3 read; chain 2 let go
            release(T3); go(T2, IDLE)                          # T2 takes 3
            release(T2); release(T2); recycle(T2, 3)
            take(T3, 3); block(T2, 3, T3)
            go(W, PC_SLEEP)
            what = f'the walker passed {passes() - p0} more times (1: at lock 2 only)'
            ok = passes() - p0 == 0
        elif name == 'clsread':
            # FAULT 2. Locks 1, 2 of classes 0, 1. T2 holds 2; T1 holds
            # 1 and sleeps on 2; w blocks on 1, lends to T1, reads that
            # T1 sleeps on 2. Held there. T2 releases 2 (T1 popped) and
            # gives its reference back; T1 takes 2, releases it, gives
            # its reference back; lock 2 is retired and its class word
            # is garbage. w goes on.
            W, T1, T2 = 0, 1, 2
            for k, b in ((W, 0), (T1, 3), (T2, 3), (3, 3)): go(k, IDLE, [b])
            retire(T2, 2, 1)
            take(T2, 2); take(T1, 1); block(T1, 2, T2)
            take(W, 1, PC_P3)
            release(T2); go(T1, IDLE); release(T1)
            op(T2, 4, [1, NCLASS + 2], PC_RCAS + 4)            # dead, the class word written over
            assert not alive(g, 2) and g[('cls', 2)] == NCLASS + 2
            go(W, PC_SLEEP)
            go(T2, IDLE, [2])
            what = 'the walker was refused under the stale chain'; ok = True
        elif name == 'nobump':
            # The third sketch. Lock 1 of class 0, lock 2 of class 1.
            # T2 holds 2; o = T1 holds 1 and sleeps on 2; w blocks on 1,
            # lends to o, reads o's count and lock 2, and reads o's
            # chain (2). Held before its ticket. T2 releases 2 (o
            # popped); o takes 2, releases it; lock 2 is retired and
            # made a lock of class 2. T2 takes it; o blocks on it
            # again, as far as its exchange of `on` (its chain is now
            # 3, held). w takes chain 2 and reads again.
            W, T1, T2 = 0, 1, 2
            for k, b in ((W, 0), (T1, 3), (T2, 3), (3, 3)): go(k, IDLE, [b])
            retire(T2, 2, 1)
            take(T2, 2); take(T1, 1); block(T1, 2, T2)
            take(W, 1, PC_P3 + 10)                    # the chain read: 2
            assert s['cpu'][W]['l']['ch'] == 2
            release(T2); go(T1, IDLE); release(T1)
            retire(T2, 2, 2); take(T2, 2)
            off(T2); take(T1, 2, PC_EP); on(T2)
            p0 = passes(); go(W, PC_SLEEP)
            what = f'the walker passed {passes() - p0} times'; ok = passes() == p0
        elif name == 'noclamp':
            # The second sketch. Lock 1 of class 1, lock 2 of class 2.
            # T2 holds 2; o = T1 holds 1 and sleeps on 2; w blocks on 1
            # (its chain 2), lends to o, reads o's count and lock 2.
            # Held there. T2 releases 2 (o popped); o takes 2 and
            # releases it, then releases 1: contended, so P2 names
            # chain 2, w's own, in o's record, and o waits for it. w
            # reads no chain above its own and returns.
            W, T1, T2 = 0, 1, 2
            for k, b in ((W, 0), (T1, 3), (T2, 3), (3, 3)): go(k, IDLE, [b])
            retire(T2, 1, 1); retire(T2, 2, 2)
            take(T2, 2); take(T1, 1); block(T1, 2, T2)
            take(W, 1, PC_P3)
            release(T2); go(T1, IDLE); release(T1)
            release(T1, PC_P2[1] + 5)
            c0 = stats['clamped']; go(W, PC_SLEEP)
            what = f'clamped {stats["clamped"] - c0} time'; ok = stats['clamped'] == c0 + 1
        elif name == 'hopstore':
            # The first sketch. Locks 1, 2, 3 of classes 0, 1, 2. T3
            # holds 3; T2 holds 2 and sleeps on 3; w1 = T1 holds 1 and
            # blocks on 2: it reads T2's chain, 3, by P3, raises T2 on
            # 3, and sleeps on 2. w2 = T0 blocks on 1 and reads w1's
            # chain.
            W2, W1, T2, T3 = 0, 1, 2, 3
            for k, b in ((W2, 0), (W1, 0), (T2, 3), (T3, 3)): go(k, IDLE, [b])
            retire(T3, 2, 1); retire(T3, 3, 2)
            take(T3, 3); take(T2, 2); take(W1, 1)
            block(T2, 3, T3)
            h0 = stats['hops']; take(W1, 2, PC_SLEEP)
            assert stats['hops'] == h0 + 1
            p0 = passes()
            take(W2, 1, PC_SLEEP)
            what = f'the second walker passed {passes() - p0} time, under the true chain'
            ok = passes() == p0 + 1
        elif name == 'lastclass':
            # The bound. Locks 1, 2, 3 of classes 0, 1, 2, the last. T3
            # holds 3; T2 (base 3) holds 2 and sleeps on 3; w = T1
            # (base 0) holds 1 and blocks on 2: it must raise T2 on
            # lock 3, whose chain is the last.
            W1, T2, T3 = 1, 2, 3
            for k, b in ((0, 0), (W1, 0), (T2, 3), (T3, 3)): go(k, IDLE, [b])
            retire(T3, 2, 1); retire(T3, 3, 2)
            take(T3, 3); take(T2, 2); take(W1, 1)
            block(T2, 3, T3)
            h0 = stats['hops']; take(W1, 2, PC_SLEEP)
            what = f'the walker made {stats["hops"] - h0} hops to the last chain'
            ok = stats['hops'] == h0 + 1 and g.get(('tpri', T2 + 1), 9) == 0
        elif name == 'lostretake':
            # Lock 1. Rl holds it and releases: owner word cleared,
            # the flag read clear, the gate still its own. Wt (base 0)
            # spins out, enrols and walks: it lends to Rl, the gate's
            # thread. Rl frees the gate. Xt takes the gate and the
            # lock. Rl looks again, sees the flag, takes the chain,
            # gives its loan back, loses the retake and walks: the
            # loan must be Xt's when it lets go of the chain.
            Rl, Xt, Wt = 0, 1, 2
            for k, b in ((Rl, 3), (Xt, 3), (Wt, 0), (3, 3)): go(k, IDLE, [b])
            take(Rl, 1)
            op(Rl, 1, (), PC_REL + 3)                          # the first look made: clear
            assert s['cpu'][Rl]['l']['w'] == 0 and g[('gate', 1)] == Rl + 1
            take(Wt, 1, PC_SLEEP)
            assert g.get(('inh', 1), 0) == Rl + 1
            go(Rl, PC_LOOK2)                                   # the gate freed
            take(Xt, 1)
            assert g[('gate', 1)] == Xt + 1 and g[('owner', 1)] == Xt + 1
            r0 = stats['retake_lost']; go(Rl, IDLE)
            what = (f'the release lost {stats["retake_lost"] - r0} retake, popped nobody, '
                    f'and lock 1 lends to thread {g.get(("inh", 1), 0)}')
            ok = stats['retake_lost'] == r0 + 1 and g.get(('inh', 1), 0) == Xt + 1 and g.get(('on', Wt + 1), 0) == 1
        elif name == 'lostfree':
            # Lock 1. Rl releases it, reads the flag clear and frees
            # the gate. St takes the gate and the lock, and releases:
            # owner word cleared, the flag read clear, the gate still
            # its own. Wt enrols and lends to St, the gate's thread.
            # Rl looks again, sees the flag, takes the chain, loses
            # the retake to St and starts its walk. St frees the gate
            # on its fast path. Rl READS THE GATE FREE, finds the
            # record lending to St and leaves. St's second look finds
            # the flag set: it comes for the chain, retakes the gate
            # and pops Wt.
            Rl, St, Wt = 0, 1, 2
            for k, b in ((Rl, 3), (St, 3), (Wt, 0), (3, 3)): go(k, IDLE, [b])
            take(Rl, 1)
            op(Rl, 1, (), PC_REL + 3)
            go(Rl, PC_LOOK2)                                   # Rl has freed the gate
            take(St, 1)
            op(St, 1, (), PC_REL + 3)                          # St's first look: clear
            assert s['cpu'][St]['l']['w'] == 0 and g[('gate', 1)] == St + 1
            take(Wt, 1, PC_SLEEP)
            assert g.get(('inh', 1), 0) == St + 1
            r0 = stats['retake_lost']; go(Rl, 321)             # the walk's read of the gate to come
            assert stats['retake_lost'] == r0 + 1 and g[('gate', 1)] == St + 1
            go(St, PC_LOOK2)                                   # St frees the gate
            assert g.get(('gate', 1), 0) == 0
            go(Rl, 323); assert s['cpu'][Rl]['l']['o'] == 0    # read free
            go(Rl, IDLE)
            lent = g.get(('inh', 1), 0); enr = g.get(('on', Wt + 1), 0)
            p0 = stats['pops']; go(St, IDLE)
            what = (f'the losing release read the gate free and left lock 1 lending to thread {lent}; '
                    f'the release that freed it came back and popped {stats["pops"] - p0}')
            ok = lent == St + 1 and enr == 1 and stats['pops'] == p0 + 1 and g.get(('on', Wt + 1), 0) == 0
        elif name == 'losthop':
            # Locks 1 and 2 of classes 0 and 1. T3 holds 2. Rl holds
            # 1 and releases: the flag read clear, the gate still its
            # own. Wt (base 0) enrols on 1 and lends to Rl. Rl frees
            # the gate. Xt (base 3) takes the gate and lock 1, blocks
            # on lock 2 and sleeps: lock 2 lends to T3 at Xt's level.
            # Rl looks again, takes the chain, gives its loan back,
            # loses the retake and walks: it lends lock 1 to Xt at
            # Wt's level, finds Xt asleep on lock 2, RAISES Xt and
            # hops; lock 2 must lend at Wt's level when it is done.
            Rl, Xt, Wt, T3 = 0, 1, 2, 3
            for k, b in ((Rl, 3), (Xt, 3), (Wt, 0), (T3, 3)): go(k, IDLE, [b])
            retire(T3, 2, 1)
            take(T3, 2)
            take(Rl, 1)
            op(Rl, 1, (), PC_REL + 3)
            assert s['cpu'][Rl]['l']['w'] == 0 and g[('gate', 1)] == Rl + 1
            take(Wt, 1, PC_SLEEP)
            go(Rl, PC_LOOK2)
            take(Xt, 1)
            block(Xt, 2, T3)
            assert g.get(('inh', 2), 0) == T3 + 1 and g.get(('tepri', 2), 9) == 3
            r0 = stats['retake_lost']; go(Rl, 458)
            assert stats['retake_lost'] == r0 + 1 and s['cpu'][Rl]['l']['l2'] == 2
            raised = g.get(('tpri', Xt + 1), 9)
            go(Rl, IDLE)
            what = (f'the losing release raised thread {Xt + 1} to level {raised} and hopped; '
                    f'lock 2 lends to thread {g.get(("inh", 2), 0)} at level {g.get(("tepri", 2), 9)}')
            ok = raised == 0 and g.get(('inh', 2), 0) == T3 + 1 and g.get(('tepri', 2), 9) == 0
        elif name == 'losthop2':
            # `losthop` with a third lock: locks 1, 2, 3 of classes 0,
            # 1, 2. T4 holds 3; Yt (base 2) holds 2 and sleeps on 3.
            # Rl releases 1 as in `losthop`; Wt (base 0) enrols behind
            # it; Xt (base 3) takes the gate and lock 1 and sleeps on
            # 2. Rl loses the retake and walks: it lends 1 to Xt,
            # raises Xt and hops to 2; lends 2 to Yt, RAISES Yt AND
            # HOPS AGAIN to 3, which must lend to T4 at Wt's level.
            Rl, Xt, Wt, Yt, T4 = 0, 1, 2, 3, 4
            for k, b in ((Rl, 3), (Xt, 3), (Wt, 0), (Yt, 2), (T4, 3)): go(k, IDLE, [b])
            retire(T4, 2, 1); retire(T4, 3, 2)
            take(T4, 3); take(Yt, 2); block(Yt, 3, T4)
            take(Rl, 1)
            op(Rl, 1, (), PC_REL + 3)
            assert s['cpu'][Rl]['l']['w'] == 0 and g[('gate', 1)] == Rl + 1
            take(Wt, 1, PC_SLEEP)
            go(Rl, PC_LOOK2)
            take(Xt, 1)
            take(Xt, 2, PC_SLEEP)
            assert g.get(('on', Xt + 1), 0) == 2 and g.get(('on', Yt + 1), 0) == 3
            r0 = stats['retake_lost']; go(Rl, IDLE)
            what = (f'the losing release walked {stats["lw_hops_max"]} hops; lock 3 lends to thread '
                    f'{g.get(("inh", 3), 0)} at level {g.get(("tepri", 3), 9)}')
            ok = (stats['retake_lost'] == r0 + 1 and stats['lw_hops_max'] == 2
                  and g.get(('inh', 3), 0) == T4 + 1 and g.get(('tepri', 3), 9) == 0)
        elif name == 'w4hop':
            # W4, and W4 read literally (`w4lit`). Lock 1 of class 0,
            # lock 2 of class 1. Th holds 2. Wt (base 3) holds 1 and
            # sleeps on 2, having lost. A, B, C, D (base 1) sleep on 2.
            # V (base 1) blocks on 1: its walk lends 1 to Wt, finds Wt
            # asleep on 2 at a worse level, and MOVES it to level 1:
            # unlinked, on no list, then linked behind the four. Th
            # releases 2; A, B, C, D take it in turn before Wt does:
            # four takings by others from a state where the literal
            # reading had counted nobody ahead of Wt.
            Th, Wt, A, B, C, D, V = 0, 1, 2, 3, 4, 5, 6
            for k, b in ((Th, 3), (Wt, 3), (A, 1), (B, 1), (C, 1), (D, 1), (V, 1), (7, 3)): go(k, IDLE, [b])
            retire(Th, 2, 1)
            take(Th, 2); take(Wt, 1)
            take(Wt, 2, PC_SLEEP)                              # Th runs: Wt spins out, so it has lost
            assert g.get(('lost', Wt + 1), 0) == 1
            for x in (A, B, C, D): block(x, 2, Th)
            assert g.get(('tpri', Wt + 1), 9) == 3
            take(V, 1, PC_SLEEP)
            assert g.get(('tpri', Wt + 1), 9) == 1
            t0 = stats['takes']
            release(Th)
            for x in (A, B, C, D): go(x, IDLE); release(x)
            go(Wt, IDLE)
            what = f'{stats["takes"] - t0} takings of lock 2 after the move, the moved waiter last'
            ok = stats['takes'] - t0 == 5 and g.get(('owner', 2), 0) == Wt + 1
        elif name == 'retakeempty':
            # A release that takes the gate back and finds nobody.
            # Rl releases lock 1: the flag read clear, the gate its
            # own. Wt enrols behind it. Rl frees the gate, looks
            # again, sees the flag, and is held on its way to the
            # chain. Xt takes the gate and the lock and releases:
            # the flag is set, so it keeps the gate, pops Wt and
            # hands it the gate. Wt takes the lock and releases it,
            # nobody enrolled now. Rl goes on: the gate is free, its
            # retake WINS, its turnstile is EMPTY, and it frees the
            # gate again: free, to a release, and back to free.
            Rl, Xt, Wt = 0, 1, 2
            for k, b in ((Rl, 3), (Xt, 3), (Wt, 0), (3, 3)): go(k, IDLE, [b])
            take(Rl, 1)
            op(Rl, 1, (), PC_REL + 3)
            take(Wt, 1, PC_SLEEP)
            go(Rl, 281)
            take(Xt, 1); release(Xt)
            go(Wt, IDLE); release(Wt)
            assert g.get(('gate', 1), 0) == 0 and g.get(('owner', 1), 0) == 0 and g.get(('on', Wt + 1), 0) == 0
            r0 = stats['retake_lost']; go(Rl, IDLE)
            what = (f'the release took the gate back ({stats["retaken"]}), found its turnstile empty '
                    f'({stats["ret_c"]}) and freed the gate')
            ok = (stats['retake_lost'] == r0 and stats['retaken'] == 1 and stats['ret_c'] == 1
                  and g.get(('gate', 1), 0) == 0)
        elif name == 'loserwait':
            # THE RELEASE THAT LOST ITS RETAKE IS AWAITED, as the
            # holder of its lock's chain. As `lostretake` to the
            # loss; then Rl is held at the start of its walk, under
            # lock 1's chain. Xt, which took the gate and the lock,
            # releases: owner word cleared, the first look sees the
            # flag, it keeps the gate and waits for the chain. At
            # that state the owner word is clear, the gate is Xt's,
            # Xt waits unserved, and the CPU its rank awaits
            # (gatelock2_bound.lean's `aw`) is Rl.
            Rl, Xt, Wt = 0, 1, 2
            for k, b in ((Rl, 3), (Xt, 3), (Wt, 0), (3, 3)): go(k, IDLE, [b])
            take(Rl, 1)
            op(Rl, 1, (), PC_REL + 3)
            take(Wt, 1, PC_SLEEP)
            go(Rl, PC_LOOK2)
            take(Xt, 1)
            r0 = stats['retake_lost']; go(Rl, PC_TW + 1)       # lost, and under the chain
            lost = stats['retake_lost'] - r0
            op(Xt, 1, (), 291)                                 # the chain's owner word read
            cx = s['cpu'][Xt]
            unserved = g.get(('lk_owner', cx['l'].get('b', 0)), 0) != cx['l'].get('tk', 0)
            aw = awaited(s, Xt)
            at = (g.get(('owner', 1), 0), g.get(('gate', 1), 0), s['cpu'][Rl]['pc'])
            go(Rl, IDLE); go(Xt, IDLE)
            what = (f'the release that lost {lost} retake stood at {at[2]} under the chain; the next release, '
                    f'keeping the gate, waited unserved for it and awaited CPU {aw}')
            ok = (lost == 1 and at[0] == 0 and at[1] == Xt + 1 and 313 <= at[2] <= 460 and unserved
                  and aw == Rl and g.get(('on', Wt + 1), 0) == 0)
        elif name == 'lossspin':
            # W5' AS FIRST WRITTEN COUNTED A SPIN. Hd holds lock 1.
            # Cn blocks on it and is held in its link, under lock
            # 1's chain. Wt loses (lo set), reaches the chain's
            # wait unserved and spins: test, pause, reload, jump.
            # After those four steps the whole state is as before
            # them. As first written each of the four was awaited
            # (the thread itself, always): a cycle of counted steps,
            # and no bound. As corrected the awaited CPU is Cn and
            # none of the four is counted.
            Hd, Cn, Wt = 0, 1, 2
            for k, b in ((Hd, 3), (Cn, 3), (Wt, 3), (3, 3)): go(k, IDLE, [b])
            take(Hd, 1)
            take(Cn, 1, 60)
            take(Wt, 1, 43)
            cw = s['cpu'][Wt]
            snap = lambda: (dict(g), [(c['pc'], dict(c['l'])) for c in s['cpu']])
            before = snap(); c0 = cw.get('w5p', 0); pcs = []
            walking = w5p_walking(s, Wt); aw = awaited(s, Wt)
            for _ in range(4): pcs.append(cw['pc']); step(Wt)
            same = snap() == before; counted = cw.get('w5p', 0) - c0
            if same and counted == 4:
                raise Bad(f"W5': thread {Wt + 1}, lost and waiting unserved for its chain lock, took 4 steps of "
                          f'its own at {pcs}, each counted, and the whole state is as before them: a cycle, no bound')
            go(Cn, PC_SLEEP); go(Wt, PC_SLEEP)
            what = (f'the thread that had lost spun at {pcs} for its chain lock, the state the same after the four '
                    f'steps; {counted} of them counted, the CPU awaited there being {aw} (the chain\'s holder)')
            ok = same and walking and counted == 0 and aw == Cn and pcs == [43, 44, 45, 46]
        elif name == 'backs':
            # C1, BUILT TO BREAK IT, the releaser's way. Tv holds
            # lock 1 and releases: first look, no flag. En comes,
            # sets the flag, enrols and reads the gate (Tv) in its
            # walk; held there. Tv frees the gate, looks again, sees
            # the flag; HELD THERE, taking no step from here on. En
            # lends to Tv, the gate no longer its own, and sleeps.
            # Gt takes the gate and the lock. Fn enrols: the record
            # names Tv, the gate Gt: one loan taken back. Hn enrols
            # after it: the record names Gt, nothing to take back.
            Tv, En, Gt, Fn, Hn = 0, 1, 2, 3, 4
            for k in range(n): go(k, IDLE, [3])
            take(Tv, 1)
            op(Tv, 1, (), PC_REL + 3)                 # the first look read no flag
            take(En, 1, PC_OWN + 1)                   # the gate read: Tv
            assert s['cpu'][En]['l']['o'] == Tv + 1
            go(Tv, 281)                               # gate freed, second look saw the flag
            go(En, PC_SLEEP)
            exposed = g.get(('inh', 1), 0) == Tv + 1 and g.get(('gate', 1), 0) == 0
            take(Gt, 1)
            take(Fn, 1, PC_SLEEP)
            tb1 = s['cpu'][Tv]['tb']
            take(Hn, 1, PC_SLEEP)
            tb2 = s['cpu'][Tv]['tb']; lnv = s['cpu'][Tv]['ln']
            go(Tv, IDLE)
            what = (f'a release held after its second look, its gate freed: lent to by a walk that had read the gate '
                    f'({lnv} add), then {tb1} loan taken back by the next enroller and {tb2 - tb1} more by the one after')
            ok = exposed and tb1 == 1 and tb2 == 1
        elif name == 'backsacq':
            # C2, BUILT TO BREAK IT: both ways a thread is lent to
            # with the gate not its own, in ONE acquire. Tv sleeps on
            # lock 1 not having lost (the holder off its CPU), Un
            # behind it. Hd releases: Tv popped, lent to (Un is
            # left), the gate freed. Gt takes the lock; Fn enrols and
            # takes Tv's loan back: 1. Tv wakes, has lost, enrols
            # again and sleeps. Gt, Un and Fn release in turn: Tv is
            # popped having lost, lent to under the chain and HANDED
            # the gate, and takes the lock. Still 1.
            Hd, Tv, Un, Gt, Fn = 0, 1, 2, 3, 4
            for k in range(n): go(k, IDLE, [3])
            take(Hd, 1)
            block(Tv, 1, Hd); block(Un, 1, Hd)
            release(Hd)
            exposed = g.get(('inh', 1), 0) == Tv + 1 and g.get(('gate', 1), 0) == 0
            take(Gt, 1)
            take(Fn, 1, PC_SLEEP)
            c21 = s['cpu'][Tv].get('c2', 0)
            go(Tv, 253); go(Tv, PC_SLEEP)             # woken, lost, enrolled again
            lost = g.get(('lost', Tv + 1), 0)
            release(Gt); go(Un, IDLE); release(Un); go(Fn, IDLE); release(Fn)
            handed = g.get(('gate', 1), 0) == Tv + 1
            go(Tv, IDLE)
            c22 = s['cpu'][Tv].get('c2', 0)
            what = (f'a thread popped without the gate lost {c21} loan to the next enroller, slept again having lost '
                    f'({lost}), was lent to and handed the gate, and took the lock: {c22} taken back in the acquire')
            ok = exposed and c21 == 1 and c22 == 1 and lost == 1 and handed and s['cpu'][Tv]['own'] == [1]
        elif name == 'lends':
            # C3, BUILT TO REACH AS MANY ADDS AS 8 CPUS GIVE. Tv
            # holds locks 1, 2, 3 of classes 0, 1, 2 and takes no
            # step. Four threads of levels 3, 2, 1, 0 enrol on lock 1
            # in that order: a loan, then three bettered. Three of
            # levels 3, 2, 1 on lock 2. Each add leaves its thread
            # asleep behind Tv, so 7 is what 7 other CPUs give this
            # way.
            Tv = 0
            go(Tv, IDLE, [3])
            for k, b in zip(range(1, 8), (3, 2, 1, 0, 3, 2, 1)): go(k, IDLE, [b])
            retire(Tv, 2, 1); retire(Tv, 3, 2)
            take(Tv, 1); take(Tv, 2); take(Tv, 3)
            seen = []
            for k in (1, 2, 3, 4): take(k, 1, PC_SLEEP); seen.append(s['cpu'][Tv]['ln'])
            for k in (5, 6, 7): take(k, 2, PC_SLEEP); seen.append(s['cpu'][Tv]['ln'])
            what = (f'a thread holding three locks and taking no step: adds to its lent counts by others after each '
                    f'of seven enrolments {seen}, against NCLASS * NPRIO = {NCLASS * NPRIO}')
            ok = seen == [1, 2, 3, 4, 5, 6, 7]
        elif name == 'lends2':
            # C3 AGAIN, with every way of adding: Tv holds locks 1
            # and 2 (classes 0, 1) and sleeps, having lost, on lock 3
            # (class 2), held by Hd; from here it takes no step.
            # Three enrol on lock 1 at levels 3, 2, 1; two on lock 2
            # at 3, 2: five adds, each walk going on through Tv to
            # lock 3. Bh enrols on lock 3 behind Tv. Hd releases 3:
            # Tv popped, LENT TO BY THE RELEASE (Bh is left) and
            # handed the gate. Hd, free again, recycles to level 2
            # and enrols on lock 3: its walk betters the loan.
            Tv, Hd, Bh = 0, 1, 7
            go(Tv, IDLE, [0]); go(Hd, IDLE, [3]); go(Bh, IDLE, [3])
            for k, b in zip(range(2, 7), (3, 2, 1, 3, 2)): go(k, IDLE, [b])
            retire(Tv, 2, 1); retire(Tv, 3, 2)
            take(Hd, 3); take(Tv, 1); take(Tv, 2)
            take(Tv, 3, PC_SLEEP)
            lost = g.get(('lost', Tv + 1), 0)
            seen = []
            for k in (2, 3, 4): take(k, 1, PC_SLEEP); seen.append(s['cpu'][Tv]['ln'])
            for k in (5, 6): take(k, 2, PC_SLEEP); seen.append(s['cpu'][Tv]['ln'])
            take(Bh, 3, PC_SLEEP); seen.append(s['cpu'][Tv]['ln'])
            release(Hd); seen.append(s['cpu'][Tv]['ln'])
            handed = g.get(('gate', 3), 0) == Tv + 1
            recycle(Hd, 2); take(Hd, 3, PC_SLEEP); seen.append(s['cpu'][Tv]['ln'])
            what = (f'a thread holding two locks, asleep having lost ({lost}) on a third, taking no step: adds after '
                    f'five enrolments, one behind it, the release that popped it and handed it the gate, and that '
                    f'thread enrolling again at a better level {seen}, against {NCLASS * NPRIO}')
            ok = seen == [1, 2, 3, 4, 5, 5, 6, 7] and handed and lost == 1
        else:
            raise SystemExit(f'no schedule {name}')
    except Bad as e:
        print(f'sched={name}: step {st[0]}, pcs {[c["pc"] for c in s["cpu"]]}: {e}'); print('FAIL'); sys.exit(1)
    print(f'sched={name}: {st[0]} steps, every check held; {what}')
    print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)

# `selftest`: each schedule passes as the listing stands and fails
# the check named with its variant.
EXPECT = {'zero': 'A: a pass on another enrolment', 'clsread': 'D: cls[2] of a dead lock',
          'nobump': 'A: a pass under chain 2', 'noclamp': 'O: chain 2 wanted under [2]',
          'hopstore': 'A: a pass under chain 3',
          'lastclass': 'J: 3 is lent 0 by lock 2',
          'lostretake': 'Q: lock 1 has sleepers',
          'losthop': 'L: level_covers: lock 2 lends at 3',
          'losthop2': 'L: level_covers: lock 2 lends at 3',
          'w4hop': 'W4: thread 2 on lock 2',
          'lossspin': "W5': thread 3, lost and waiting unserved",
          'backs': 'C1: 1 loans taken back from thread 1', 'backsacq': 'C2: 1 loans taken back from thread 2',
          'lends': 'C3: 4 adds to the lent counts of thread 1',
          'lends2': 'C3: 4 adds to the lent counts of thread 1'}
SCHED_VAR = {'lastclass': 'shortbound', 'lostretake': 'nowalk', 'losthop': 'levlit', 'losthop2': 'levlit',
             'w4hop': 'w4lit', 'lossspin': 'w5plit',
             'backs': 'c1lit', 'backsacq': 'c2lit', 'lends': 'c3lit', 'lends2': 'c3lit'}
STARVE_GAP = 20000
def starve():
    n = 2; s = new_state(n); stats = {k: 0 for k in STAT_KEYS}; g = s['g']
    takes = [0, 0]; last = 0; worst = 0; wait = 0
    random.seed(SEED0)
    for step in range(STEPS):
        b = s['cpu'][1]
        held = g.get(('gate', 1), 0) == 1
        bi = PROG[b['pc']]
        b_cas = bi[0] == '.cas' and bi[2][1] == 'gate'
        b_asleep = b['asleep'] and g.get(('state', 2), 0) == BLOCKED and not b['held']
        if 1 in b['own']: k = 1                              # thread 2 has the lock: let it finish
        elif b_asleep: k = 0
        elif b_cas and not held and wait < 60: k = 0; wait += 1
        elif b_cas and not held: k = 1                       # thread 1 could not retake it
        else: k = random.choice([0, 1])
        if k == 1 or held: wait = 0
        c = s['cpu'][k]; ins = PROG[c['pc']]; v = 0
        if ins[0] == '.choose':
            if ins[1] == 'op': v = 1 if c['own'] else 0
            elif ins[1] == 'l': v = 0
            else: v = 1
        before = len(c['own'])
        try:
            exec1(s, k, v, stats); check(s, n, stats)
        except Bad as e:
            print(f'starve: step {step} cpu {k} pc {c["pc"]}: {e}'); print('FAIL'); sys.exit(1)
        if len(c['own']) > before:
            takes[k] += 1
            if k == 1: worst = max(worst, step - last); last = step
    worst = max(worst, STEPS - last)
    print(f'starve: thread 1 took the lock {takes[0]} times, thread 2 {takes[1]} times; '
          f'the longest stretch in which thread 2 did not: {worst} steps of {STEPS}')
    ok = worst <= STARVE_GAP
    print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)

GATE_EXPECT = {'nosecond': ('T: lock', 'L: lock'), 'noshadow': ('GZ: ',),
               'popfree': ('M: a pop of lock', 'HW: ')}
def selftest():
    import subprocess
    ok = True
    me = [sys.executable, os.path.abspath(__file__)]
    for var, want in GATE_EXPECT.items():
        r = subprocess.run(me + ['40', var], capture_output=True, text=True)
        good = r.returncode == 1 and any(w in r.stdout for w in want)
        print(('ok   ' if good else 'BAD  ') + f'{var}: ' + r.stdout.strip().splitlines()[0][:150])
        ok = ok and good
    for var, rc in (('', 0), ('nohand', 1)):
        r = subprocess.run(me + ['starve', 'steps=300000'] + ([var] if var else []), capture_output=True, text=True)
        good = r.returncode == rc and ('starve: thread 1' if not var else 'HW: ') in r.stdout
        print(('ok   ' if good else 'BAD  ') + f'starve {var or "(the listing)"}: ' + r.stdout.strip().splitlines()[0][:150])
        ok = ok and good
    r = subprocess.run(me + ['8'], capture_output=True, text=True)
    good = r.returncode == 0
    print(('ok   ' if good else 'BAD  ') + 'random runs (the listing): ' + r.stdout.strip().splitlines()[-1][:150])
    ok = ok and good
    # The two invariant layers by pc: they hold of the listing, and
    # the gate layer catches the listing without the inner loop.
    r = subprocess.run(me + ['2', 'inv'], capture_output=True, text=True)
    good = r.returncode == 0
    print(('ok   ' if good else 'BAD  ') + 'random runs, inv (the listing): ' + r.stdout.strip().splitlines()[-1][:150])
    ok = ok and good
    r = subprocess.run(me + ['10', 'inv', 'noshadow'], capture_output=True, text=True)
    good = r.returncode == 1 and 'G: Gate.' in r.stdout
    print(('ok   ' if good else 'BAD  ') + 'inv noshadow: ' + r.stdout.strip().splitlines()[0][:150])
    ok = ok and good
    # Whom a gate names, read as gatelock_hold.lean's clause mapped
    # by pc, fails on a retake of the gate won.
    r = subprocess.run(me + ['6', 'inv', 'holdlit', 'steps=200000', 'seed=1000'], capture_output=True, text=True)
    good = r.returncode == 1 and 'N: slow0' in r.stdout
    print(('ok   ' if good else 'BAD  ') + 'inv holdlit: ' + r.stdout.strip().splitlines()[0][:150])
    ok = ok and good
    # Whom a record may lend to, without the release that has freed
    # the gate among the candidates, fails.
    r = subprocess.run(me + ['6', 'inv', 'candlit', 'steps=200000', 'seed=1000'], capture_output=True, text=True)
    good = r.returncode == 1 and 'C2: ' in r.stdout
    print(('ok   ' if good else 'BAD  ') + 'inv candlit: ' + r.stdout.strip().splitlines()[0][:150])
    ok = ok and good
    # W4 as the simulator counts it holds on the run that W4 with
    # `AheadLe` read literally fails on.
    w4 = ['1', 'thin', 'n=8', 'seed=9012', 'steps=182000']
    r = subprocess.run(me + w4 + ['w4'], capture_output=True, text=True)
    good = r.returncode == 0
    print(('ok   ' if good else 'BAD  ') + 'w4, seed 9012: ' + r.stdout.strip().splitlines()[-2][:150])
    ok = ok and good
    r = subprocess.run(me + w4 + ['w4lit'], capture_output=True, text=True)
    good = r.returncode == 1 and 'W4: thread 2 on lock 1' in r.stdout
    print(('ok   ' if good else 'BAD  ') + 'w4lit, seed 9012: ' + r.stdout.strip().splitlines()[0][:150])
    ok = ok and good
    # W1 to W3 word for word: they hold of the listing, each fails
    # on the release that does not hand, and W1 with `inHand` as it
    # first landed fails on the listing.
    r = subprocess.run(me + ['4', 'ws'], capture_output=True, text=True)
    good = r.returncode == 0
    print(('ok   ' if good else 'BAD  ') + 'ws (the listing): ' + r.stdout.strip().splitlines()[-1][:150])
    ok = ok and good
    for args, want in ((['ws1', 'nohand'], 'W1: '), (['ws2', 'nohand', 'nohw'], 'W2: '),
                       (['ws3', 'nohand', 'nohw'], 'W3: '), (['wslit'], 'W1: ')):
        r = subprocess.run(me + ['4'] + args, capture_output=True, text=True)
        good = r.returncode == 1 and want in r.stdout
        print(('ok   ' if good else 'BAD  ') + ' '.join(args) + ': ' + r.stdout.strip().splitlines()[0][:150])
        ok = ok and good
    # The wake's flight and bound word for word: they hold of the
    # listing; the flight read as gatelock_wake.lean's and the bound
    # without its slack each fail.
    r = subprocess.run(me + ['4', 'fl'], capture_output=True, text=True)
    good = r.returncode == 0
    print(('ok   ' if good else 'BAD  ') + 'fl (the listing): ' + r.stdout.strip().splitlines()[-1][:150])
    ok = ok and good
    for args, want in ((['fllit'], 'FL: '), (['fllow'], 'WW: ')):
        r = subprocess.run(me + ['4'] + args, capture_output=True, text=True)
        good = r.returncode == 1 and want in r.stdout
        print(('ok   ' if good else 'BAD  ') + ' '.join(args) + ': ' + r.stdout.strip().splitlines()[0][:150])
        ok = ok and good
    # A lock with a thread enrolled lends, or a release is on its way,
    # or a chain holder has not finished: word for word on random
    # runs and on the schedule where a losing release reads the gate
    # free; without the release on its way it fails.
    for args in (['4', 'busy'], ['sched=lostfree', 'busy'], ['sched=retakeempty', 'busy'], ['sched=loserwait', 'cover', 'busy']):
        r = subprocess.run(me + args, capture_output=True, text=True)
        good = r.returncode == 0
        print(('ok   ' if good else 'BAD  ') + ' '.join(args) + ': ' + r.stdout.strip().splitlines()[-2 if args[0].startswith('sched=') else -1][:150])
        ok = ok and good
    r = subprocess.run(me + ['8', 'busylit', 'steps=300000', 'seed=8000'], capture_output=True, text=True)
    good = r.returncode == 1 and 'B: lock' in r.stdout
    print(('ok   ' if good else 'BAD  ') + 'busylit: ' + r.stdout.strip().splitlines()[0][:150])
    ok = ok and good
    # The level layer's statements word for word on random runs; each
    # of three fails with its variant (the fourth, `levlit`, fails on
    # the schedule `losthop` below).
    r = subprocess.run(me + ['4', 'level'], capture_output=True, text=True)
    good = r.returncode == 0
    print(('ok   ' if good else 'BAD  ') + 'level: ' + r.stdout.strip().splitlines()[-1][:150])
    ok = ok and good
    for var, want in (('poplit', 'L: pop_takes_best'), ('scanlit', 'L: walk_scanned'), ('quietlit', 'L: level_quiet')):
        r = subprocess.run(me + ['4', var], capture_output=True, text=True)
        good = r.returncode == 1 and want in r.stdout
        print(('ok   ' if good else 'BAD  ') + f'{var}: ' + r.stdout.strip().splitlines()[0][:150])
        ok = ok and good
    # The potential of W4's proof never rises, and without its term
    # for a taking that needs no pop it fails.
    r = subprocess.run(me + ['4', 'w4pot', 'n=8'], capture_output=True, text=True)
    m = re.search(r'pot_takes=(\d+)', r.stdout)
    good = r.returncode == 0 and m is not None and int(m.group(1)) >= 300
    print(('ok   ' if good else 'BAD  ') + f'w4pot: takings by others judged: {m.group(1) if m else "?"}')
    ok = ok and good
    r = subprocess.run(me + ['6', 'w4potlit', 'n=8'], capture_output=True, text=True)
    good = r.returncode == 1 and 'P4: ' in r.stdout
    print(('ok   ' if good else 'BAD  ') + 'w4potlit: ' + r.stdout.strip().splitlines()[0][:150])
    ok = ok and good
    r = subprocess.run(me + ['sched=w4hop', 'w4pot'], capture_output=True, text=True)
    good = r.returncode == 0
    print(('ok   ' if good else 'BAD  ') + 'sched=w4hop w4pot: ' + r.stdout.strip().splitlines()[-2][:150])
    ok = ok and good
    # A walk moves a sleeper only to a better level; asked also where
    # the test before the move was lost, it fails.
    r = subprocess.run(me + ['4', 'moveup', 'lose', 'n=8'], capture_output=True, text=True)
    m = re.search(r'mu_judged=(\d+)', r.stdout)
    good = r.returncode == 0 and m is not None and int(m.group(1)) >= 1000
    print(('ok   ' if good else 'BAD  ') + f'moveup lose: states in a move judged: {m.group(1) if m else "?"}')
    ok = ok and good
    r = subprocess.run(me + ['8', 'moveuplit', 'lose', 'n=8'], capture_output=True, text=True)
    good = r.returncode == 1 and 'MU: ' in r.stdout
    print(('ok   ' if good else 'BAD  ') + 'moveuplit: ' + r.stdout.strip().splitlines()[0][:150])
    ok = ok and good
    # W5' from the loss to the link: the awaited steps counted on
    # random runs, as corrected.
    r = subprocess.run(me + ['4', 'w5p', 'n=8'], capture_output=True, text=True)
    m = re.search(r'w5p_n=(\d+) w5p_max=(\d+)', r.stdout)
    good = r.returncode == 0 and m is not None and int(m.group(1)) >= 100
    print(('ok   ' if good else 'BAD  ') + f'w5p: stretches from a loss to the link judged: {m.group(1) if m else "?"}, '
          f'most awaited steps in one: {m.group(2) if m else "?"}')
    ok = ok and good
    # The three counts judged, and the potential of C1's proof, on
    # the runs biased to the waive; each reading that drops a term
    # fails.
    r = subprocess.run(me + ['6', 'counts', 'c1pot', 'waive', 'n=8'], capture_output=True, text=True)
    m = re.search(r'c1_waives=(\d+)', r.stdout)
    good = r.returncode == 0 and m is not None and int(m.group(1)) >= 20
    print(('ok   ' if good else 'BAD  ') + f'counts c1pot waive: waives by others judged: {m.group(1) if m else "?"}')
    ok = ok and good
    for var, want in (('c1lit', 'C1: '), ('c2lit', 'C2: '), ('c1potlit=g', 'P1: ')):
        r = subprocess.run(me + ['40', var, 'waive', 'n=8'], capture_output=True, text=True)
        good = r.returncode == 1 and want in r.stdout
        print(('ok   ' if good else 'BAD  ') + f'{var}: ' + r.stdout.strip().splitlines()[0][:150])
        ok = ok and good
    r = subprocess.run(me + ['6', 'c1inv', 'waive', 'n=8'], capture_output=True, text=True)
    m = re.search(r'i1_fast=(\d+) i1_pg=(\d+) i1_n=(\d+)', r.stdout)
    good = r.returncode == 0 and m is not None and int(m.group(2)) >= 1000 and int(m.group(3)) >= 1000
    print(('ok   ' if good else 'BAD  ') + f'c1inv waive: fast frees, pins against another\'s record, refusals judged: '
          f'{m.groups() if m else "?"}')
    ok = ok and good
    for var in ('c1invlit=r1', 'c1invlit=wv'):
        r = subprocess.run(me + ['40', var, 'waive', 'n=8'], capture_output=True, text=True)
        good = r.returncode == 1 and 'I1: ' in r.stdout
        print(('ok   ' if good else 'BAD  ') + f'{var}: ' + r.stdout.strip().splitlines()[0][:150])
        ok = ok and good
    # C2's invariants on the schedule built for C2 and on runs biased
    # to the waive; without the popped sleeper they fail.
    for args, want in ((['sched=backsacq', 'c2inv'], 0), (['sched=backsacq', 'c2invlit'], 1),
                       (['4', 'c2inv', 'waive', 'n=8'], 0)):
        r = subprocess.run(me + args, capture_output=True, text=True)
        good = r.returncode == want and (want == 0 or 'A: ' in r.stdout)
        print(('ok   ' if good else 'BAD  ') + ' '.join(args) + ': ' + (r.stdout.strip().splitlines() or [''])[-1][:100])
        ok = ok and good
    for name in ('backs', 'backsacq'):
        r = subprocess.run(me + [f'sched={name}', 'c1inv'], capture_output=True, text=True)
        good = r.returncode == 0
        print(('ok   ' if good else 'BAD  ') + f'sched={name} c1inv: ' + r.stdout.strip().splitlines()[-1][:60])
        ok = ok and good
    # C3's potential on the runs biased to the waive and on the
    # hunt with a thread frozen; without the pinned walk it fails.
    for args in (['6', 'c3pot', 'waive', 'n=8'], ['40', 'c3pot', 'freeze=2', 'deep', 'n=8', 'steps=20000']):
        r = subprocess.run(me + args, capture_output=True, text=True)
        m = re.search(r'c3_judged=(\d+) c3_adds=(\d+) c3_room_max=(\d+)', r.stdout)
        good = r.returncode == 0 and m is not None and int(m.group(2)) >= 100 and int(m.group(3)) <= NLOCKS * NPRIO
        print(('ok   ' if good else 'BAD  ') + ' '.join(args) + f': adds by others judged, largest room: '
              f'{m.group(2) if m else "?"}, {m.group(3) if m else "?"}')
        ok = ok and good
    for name in ('backs', 'backsacq'):
        r = subprocess.run(me + [f'sched={name}', 'c3pot'], capture_output=True, text=True)
        good = r.returncode == 0
        print(('ok   ' if good else 'BAD  ') + f'sched={name} c3pot: ' + r.stdout.strip().splitlines()[-1][:60])
        ok = ok and good
    r = subprocess.run(me + ['sched=backs', 'c3potlit=pin'], capture_output=True, text=True)
    good = r.returncode == 1 and 'P3: the room of thread 1 (at pc 281) rose' in r.stdout
    print(('ok   ' if good else 'BAD  ') + 'sched=backs c3potlit=pin: ' + r.stdout.strip().splitlines()[0][:150])
    ok = ok and good
    r = subprocess.run(me + ['sched=backs', 'c1potlit=h'], capture_output=True, text=True)
    good = r.returncode == 1 and 'P1: the potential of thread 1 (at pc 281) rose' in r.stdout
    print(('ok   ' if good else 'BAD  ') + 'sched=backs c1potlit=h: ' + r.stdout.strip().splitlines()[0][:150])
    ok = ok and good
    # The progress layer's three invariants hold of the listing, and
    # each of the three readings fails.
    r = subprocess.run(me + ['4', 'cover', 'n=8'], capture_output=True, text=True)
    m = re.search(r'cov_rel=(\d+)', r.stdout)
    good = r.returncode == 0 and m is not None and int(m.group(1)) >= 100
    print(('ok   ' if good else 'BAD  ') + f'cover: states and locks that stood on a release alone: {m.group(1) if m else "?"}')
    ok = ok and good
    for var, want in (('covlit', 'CV: '), ('owelit', 'NO: '), ('hplit', 'HP: ')):
        r = subprocess.run(me + ['6', var, 'n=8'], capture_output=True, text=True)
        good = r.returncode == 1 and want in r.stdout
        print(('ok   ' if good else 'BAD  ') + f'{var}: ' + r.stdout.strip().splitlines()[0][:150])
        ok = ok and good
    # Losing releases that hop, made common: every layer's check
    # holds, the tight window holds, and with no window for the losing
    # walk `level_covers` fails on a random run.
    for args in (['4', 'lose', 'level', 'busy', 'inv', 'cover', 'n=8'], ['4', 'lose', 'levtight', 'n=8']):
        r = subprocess.run(me + args, capture_output=True, text=True)
        m = re.search(r'lw_hopped=(\d+)', r.stdout)
        good = r.returncode == 0 and m is not None and int(m.group(1)) >= 40
        print(('ok   ' if good else 'BAD  ') + ' '.join(args) + f': losing releases that hopped: {m.group(1) if m else "?"}')
        ok = ok and good
    r = subprocess.run(me + ['4', 'lose', 'levlit', 'n=8'], capture_output=True, text=True)
    good = r.returncode == 1 and 'L: level_covers' in r.stdout
    print(('ok   ' if good else 'BAD  ') + 'lose levlit: ' + r.stdout.strip().splitlines()[0][:150])
    ok = ok and good
    for name, want in EXPECT.items():
        for var in ('', SCHED_VAR.get(name, name)):
            r = subprocess.run([sys.executable, os.path.abspath(__file__), f'sched={name}'] + ([var] if var else []),
                               capture_output=True, text=True)
            good = (r.returncode == 0) if not var else (r.returncode == 1 and want in r.stdout)
            print(('ok   ' if good else 'BAD  ') + f'sched={name} {var or "(the listing)"}: ' + r.stdout.strip().splitlines()[0][:150])
            ok = ok and good
    print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)

STAT_KEYS = ('steps', 'takes', 'fast', 'blocks', 'pops', 'wakes', 'walks', 'hops', 'passes', 'clamped',
             'refused', 'waives', 'recycles', 'retires', 'quiet', 'covered', 'hopping', 'quiet_all',
             'e1', 'e1_waived', 'hands', 'lost_takes', 'lost_pass_max', 'wv_releaser', 'wv_transit',
             'wv_holder', 'wv_other', 'wv_wait_max', 'lw', 'retake', 'retake_lost', 'tb_max', 'tb_acq_max', 'ln_max', 'lc_max', 'w4_waits', 'w4_takes_max',
             'ww_stays', 'ww_max', 'busy_clr', 'lw_none', 'lev_judged', 'pop_judged', 'scan2_judged',
             'lw_walked', 'lw_hopped', 'lw_hops_max', 'plots', 'plots_done',
             'rel_keep_max', 'rel_lose_max', 'rel_lose_waits',
             'retaken', 'ret_a', 'ret_b', 'ret_c', 'ret_max',
             'cov_owes', 'cov_gate', 'cov_rel', 'cov_com', 'pot_judged', 'pot_takes', 'mu_judged',
             'w5p_n', 'w5p_max', 'c2_max', 'c2_self', 'c1_max', 'c1_judged', 'c1_waives', 'i1_fast', 'i1_pg', 'i1_n',
             'frz', 'frz_ln', 'frz_best', 'frz_at', 'c3_judged', 'c3_adds', 'c3_room_max')

def main():
    if 'selftest' in OPTS: selftest()
    if 'starve' in OPTS: starve()
    if SCHED: sched_run(SCHED)
    stats = {k: 0 for k in STAT_KEYS}
    ok = True
    for r in range(RUNS):
        if not run(SEED0 + r, stats): ok = False; break
    print(' '.join(f'{k}={v}' for k, v in stats.items()))
    print('takings by others after a woken thread found the gate taken, before its own:', sorted(HIST.items()))
    if W4: print('W4, takings over R + A at the worst state of a wait, by wait:', sorted(W4H.items()))
    print('PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)

if __name__ == '__main__':
    main()
