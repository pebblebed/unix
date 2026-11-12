-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2

/-!
# concurrency/turnstile2_inv.lean

The invariant of concurrency/turnstile2.lean's program, stated: the
roles a CPU plays by pc, the witness of the lists and what may lag
behind it, the chain lock, and the statements the modules built on
the turnstile read. Definitions only. No theorem here says a
reachable state satisfies `Inv`; that is the step theorem, owed
(PLAN.md, "In flight"), and a clause may gain a conjunct when its
proof asks for one. What stands behind the clauses today is
concurrency/turnstile2_sim.py, whose `check_inv` checks each of them
under its name here after every step of its runs, and for each pc of
each role that dropping it makes a run fail.

The names are concurrency/turnstile.lean's wherever the thing named
survives (`chain`, `holding`, `freshSv`, `inCrit`, `appended`,
`popping`, `Nxt`, `tailStale`, `cntLow`, `cntHigh`, `emptyWin`,
`sobjWin`, `swapWin`, `CpuOK`, `LockCpu`, `live`, `ListsOK`, `Inv`),
at this program's pcs; `spinning` there is `sleeping` here.

## The witness and what lags

`W i` is the list at index `i = ts * NPRIO + p`: level `p` of
turnstile `ts`. The forward chain from `head[i]` through `tnext` is
`W i` after every step: an append changes it with one store (the head
or the old tail's link), an unlink with one (the head or the
predecessor's link). The other words catch up inside the same chain
lock section, and until they do the CPU that owes the store plays a
role that excuses the clause:

    tailStale  the tail word, after an append's link or the unlink
               of a level's last thread
    prevStale  `tprev` of the thread now following the gap, after an
               unlink
    priStale   `tpri` of a thread just linked
    enrolling  `on` names the lock of a blocker not yet linked: from
               its exchange, the first thing a block does, to its link
    unlinked   `on` still names the lock of a thread just unlinked:
               a wake's, until its exchange, or a move's, until it is
               linked again
    cntLow     the count, after a block's link and before its store
    cntHigh    the count, after a wake's unlink and before its store,
               and while a move's thread is off the lists
    emptyWin   a lock names a turnstile with no sleeper: a donation
               under way, the last sleeper just unlinked, or a move's
               thread off the lists
    sobjWin    `sobj` of a turnstile just donated or just handed back

## Whose word names the lock's turnstile

In turnstile.lean the head of the FIFO is the thread whose `ts` word
is the lock's turnstile (`donor`). Here the thread woken is the best,
not the oldest, and a move reorders the sleepers, so the clause is
`carry`: of a lock's sleepers and the thread a CPU has in transit for
that lock (a donor not yet linked, a thread unlinked by a wake up to
its swap, a move's thread off the lists), exactly one has `ts` equal
to the lock's turnstile; and none for the one instruction of the swap
(`swapWin`), when the woken thread and its partner both name the
partner's.

## The scans

`best` loads `head[ts * NPRIO + q]` with no test of `q`. That `q` is
below NPRIO at each load is `tHead` and `tNone` with the levels below
`q` empty (`emptyBelow`) and the count: a lock that names a turnstile
has a sleeper outside the windows, so some level at or above `q` has
a head.
-/

set_option warningAsError true

namespace Concurrency.Turnstile2
open Model

variable {n : Nat}

/-! ## Roles -/

/-- A lock's chain (the test's; the kernel's is `adaptive_chain`). -/
def chain (l : Nat) : Nat := l % NCHAIN + 1

/-- Holds a ticket for chain `b`: from the fetch-add to the serve. The
block's serve is pc 40, the wake's and the move's pc 123. -/
def holding (c : Cpu) : Prop := (9 ≤ c.pc ∧ c.pc ≤ 40) ∨ (48 ≤ c.pc ∧ c.pc ≤ 123)
/-- `sv` was just read from `lk_owner[b]`. -/
def freshSv (c : Cpu) : Prop := c.pc = 10 ∨ c.pc = 13
/-- Inside chain `b`'s lock section. -/
def inCrit (c : Cpu) : Prop := (14 ≤ c.pc ∧ c.pc ≤ 40) ∨ (48 ≤ c.pc ∧ c.pc ≤ 123)
/-- Linked into its level, the chain lock still held: from the head or
link store to the serve. -/
def appended (c : Cpu) : Prop := c.pc = 31 ∨ (33 ≤ c.pc ∧ c.pc ≤ 40)
/-- Asleep: off the CPU until a waker moves the state off BLOCKED, up
to the thread's own store of RUNNING. -/
def sleeping (c : Cpu) : Prop := 41 ≤ c.pc ∧ c.pc ≤ 46
/-- A waker between unlinking its thread and the wake's
compare-and-swap. -/
def popping (c : Cpu) : Prop := c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 92)
/-- The thread a waker has unlinked: `t`, but for the second scan,
which finds the partner in `t` and keeps the thread in `w`. -/
def poppedT (c : Cpu) : Nat := if 81 ≤ c.pc ∧ c.pc ≤ 89 then c.l "w" else c.l "t"
/-- A move's thread is off the lists: from its unlink to its link. -/
def moving (c : Cpu) : Prop := c.pc = 107 ∨ (109 ≤ c.pc ∧ c.pc ≤ 117) ∨ c.pc = 119

/-- The index of the level a CPU appends to, and of the level it
scans or unlinks from. -/
def iP (c : Cpu) : Nat := c.l "ts" * NPRIO + c.l "p"
def iQ (c : Cpu) : Nat := c.l "ts" * NPRIO + c.l "q"

/-- The list successor: the link word. -/
def Nxt (g : Store) (a b : Nat) : Prop := g "tnext" a = b

/-- List `i`'s tail word is behind its chain. -/
def tailStale (c : Cpu) (i : Nat) : Prop :=
  (iP c = i ∧ (c.pc = 31 ∨ c.pc = 33 ∨ c.pc = 118 ∨ c.pc = 120)) ∨
  (iQ c = i ∧ c.l "n" = 0 ∧
    (c.pc = 64 ∨ c.pc = 66 ∨ c.pc = 67 ∨ c.pc = 107 ∨ c.pc = 109 ∨ c.pc = 110))
/-- `tprev[b]` is behind the chain: the thread before `b` was just
unlinked. -/
def prevStale (c : Cpu) (b : Nat) : Prop :=
  b ≠ 0 ∧ c.l "n" = b ∧
    (c.pc = 64 ∨ c.pc = 66 ∨ c.pc = 69 ∨ c.pc = 107 ∨ c.pc = 109 ∨ c.pc = 112)
/-- `τ` is linked and its `tpri` is not yet written. -/
def priStale (c : Cpu) (τ : Nat) : Prop :=
  (c.l "self" = τ ∧ (c.pc = 31 ∨ c.pc = 33 ∨ c.pc = 34)) ∨
  (c.l "t" = τ ∧ (c.pc = 118 ∨ c.pc = 120 ∨ c.pc = 121))
/-- `τ` has said where it sleeps and is not yet linked: from the
block's exchange on `on` to its link. -/
def enrolling (c : Cpu) (τ : Nat) : Prop :=
  c.l "self" = τ ∧ ((18 ≤ c.pc ∧ c.pc ≤ 30) ∨ c.pc = 32)
/-- `τ` is off the lists and its `on` still names the lock. -/
def unlinked (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ (c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 70) ∨ moving c)
/-- The count is behind the lists by one, either way. -/
def cntLow (c : Cpu) (l : Nat) : Prop := c.l "l" = l ∧ (c.pc = 31 ∨ (33 ≤ c.pc ∧ c.pc ≤ 36))
def cntHigh (c : Cpu) (l : Nat) : Prop :=
  c.l "l" = l ∧ (c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 72) ∨ moving c)
/-- The lock may name a turnstile with no sleeper. -/
def emptyWin (c : Cpu) (l : Nat) : Prop :=
  c.l "l" = l ∧ ((24 ≤ c.pc ∧ c.pc ≤ 30) ∨ c.pc = 32 ∨ c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 74) ∨
    moving c)
/-- `τ` is in this CPU's hand for lock `l`, on none of its lists: a
blocker before its link, a thread a wake has unlinked up to the swap,
a move's thread. -/
def transit (c : Cpu) (l τ : Nat) : Prop :=
  c.l "l" = l ∧ ((((24 ≤ c.pc ∧ c.pc ≤ 30) ∨ c.pc = 32) ∧ c.l "self" = τ) ∨
    ((c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 87)) ∧ poppedT c = τ) ∨ (moving c ∧ c.l "t" = τ))
/-- The one instruction of the swap: the woken thread and its partner
both name the partner's turnstile, and nobody the lock's. -/
def swapWin (c : Cpu) (l : Nat) : Prop := c.l "l" = l ∧ c.pc = 88
/-- `sobj` lags `lts`: just donated, or just handed back. -/
def sobjWin (c : Cpu) (u : Nat) : Prop := c.l "ts" = u ∧ (c.pc = 24 ∨ c.pc = 75)

/-! ## The invariant -/

/-- Levels below `m` of turnstile `ts` are empty. -/
def emptyBelow (g : Store) (ts m : Nat) : Prop := ∀ j, j < m → g "head" (ts * NPRIO + j) = 0

/-- List `L` with a thread taken out between `pv` and `nx`: `pv` is
the last thread before the gap (0 at the head) and `nx` the first
after it (0 at the end). -/
def Gap (L : List Nat) (pv nx : Nat) : Prop :=
  ∃ l1 l2, L = l1 ++ l2 ∧ pv = l1.getLast?.getD 0 ∧ nx = l2.head?.getD 0

/-- What one CPU's locals satisfy at each pc, against the globals and
the witness. The CPU's thread is `c.id + 1`. -/
structure CpuOK (g : Store) (W : Nat → List Nat) (c : Cpu) : Prop where
  pcMax  : c.pc ≤ 125
  /-- The pcs no branch reaches: after a return's jump, and the wake's
  link store through a predecessor (the thread it takes is a head). -/
  dead   : c.pc ≠ 53 ∧ c.pc ≠ 65 ∧ c.pc ≠ 102
  /-- The chosen lock, before the shift to 1..NLOCKS. -/
  lChosen : c.pc = 5 → c.l "l" < NLOCKS
  lRange : 6 ≤ c.pc → 1 ≤ c.l "l" ∧ c.l "l" ≤ NLOCKS
  bChain : 7 ≤ c.pc → c.l "b" = chain (c.l "l")
  pRange : ((20 ≤ c.pc ∧ c.pc ≤ 47) ∨ (95 ≤ c.pc ∧ c.pc ≤ 122)) → c.l "p" < NPRIO
  self   : (17 ≤ c.pc ∧ c.pc ≤ 47) → c.l "self" = c.id + 1
  /-- A blocker has said where it sleeps. -/
  onSelf : (18 ≤ c.pc ∧ c.pc ≤ 40) → g "on" (c.id + 1) = c.l "l"
  cur    : 1 ≤ c.pc → g "current" c.id = c.id + 1
  /- the thread's state: RUNNING except through the block -/
  running : ((2 ≤ c.pc ∧ c.pc ≤ 39) ∨ 47 ≤ c.pc) → g "state" (c.id + 1) = RUNNING
  blocked39 : c.pc = 40 → g "state" (c.id + 1) = BLOCKED
  spin   : sleeping c → g "state" (c.id + 1) = BLOCKED ∨ g "state" (c.id + 1) = WAKING
  /-- What the sleep's test read: off BLOCKED means woken. -/
  st2    : (c.pc = 42 ∨ c.pc = 45) → c.l "st2" ≠ BLOCKED → g "state" (c.id + 1) = WAKING
  woken  : c.pc = 46 → g "state" (c.id + 1) = WAKING
  /- the lock's turnstile -/
  tsLoaded : (c.pc = 21 ∨ c.pc = 50) → g "lts" (c.l "l") = c.l "ts"
  tsNone : c.pc = 22 → g "lts" (c.l "l") = 0
  tsOwn  : c.pc = 23 → g "ts" (c.id + 1) = c.l "ts" ∧ g "lts" (c.l "l") = 0
  tsActive : ((24 ≤ c.pc ∧ c.pc ≤ 40) ∨ (54 ≤ c.pc ∧ c.pc ≤ 74) ∨ (78 ≤ c.pc ∧ c.pc ≤ 91) ∨
              (99 ≤ c.pc ∧ c.pc ≤ 122)) → g "lts" (c.l "l") = c.l "ts" ∧ c.l "ts" ≠ 0
  /- the block's append -/
  tnextSelf : (27 ≤ c.pc ∧ c.pc ≤ 40) → g "tnext" (c.id + 1) = 0
  tlLoaded : (c.pc = 28 ∨ c.pc = 29) → g "tail" (iP c) = c.l "tl"
  tprevSelf : (29 ≤ c.pc ∧ c.pc ≤ 32) → g "tprev" (c.id + 1) = c.l "tl"
  tl0    : c.pc = 30 → c.l "tl" = 0 ∧ W (iP c) = []
  tlLast : c.pc = 32 → c.l "tl" ≠ 0 ∧ (W (iP c)).getLast? = some (c.l "tl")
  last   : (c.pc = 31 ∨ (33 ≤ c.pc ∧ c.pc ≤ 40)) → (W (iP c)).getLast? = some (c.id + 1)
  cLoaded : c.pc = 36 → g "cnt" (c.l "ts") = c.l "c"
  /- the scans -/
  below  : (55 ≤ c.pc ∧ c.pc ≤ 86) → emptyBelow g (c.l "ts") (c.l "q")
  tHead  : (c.pc = 56 ∨ c.pc = 59 ∨ c.pc = 82 ∨ c.pc = 85) →
             g "head" (iQ c) = c.l "t" ∧ c.l "q" < NPRIO
  tNone  : (c.pc = 57 ∨ c.pc = 83) → c.l "t" = 0 ∧ g "head" (iQ c) = 0 ∧ c.l "q" < NPRIO
  scanLt : (c.pc = 55 ∨ c.pc = 58 ∨ c.pc = 81 ∨ c.pc = 84) → c.l "q" < NPRIO
  /- the wake's unlink -/
  found  : (60 ≤ c.pc ∧ c.pc ≤ 63) → c.l "t" ≠ 0 ∧ c.l "q" < NPRIO ∧ g "head" (iQ c) = c.l "t"
  nNext  : (61 ≤ c.pc ∧ c.pc ≤ 63) → g "tnext" (c.l "t") = c.l "n"
  pv0    : (c.pc = 62 ∨ c.pc = 63) → c.l "pv" = 0 ∧ g "tprev" (c.l "t") = 0
  /-- The level found stays below NPRIO to the second scan. -/
  qLtW   : (60 ≤ c.pc ∧ c.pc ≤ 81) → c.l "q" < NPRIO
  gapW   : (c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 69)) →
             g "head" (iQ c) = c.l "n" ∧ c.l "pv" = 0 ∧ c.l "q" < NPRIO
  /-- The tail store at 67 is reached only with no successor: the
branch at 66 found `n` 0. -/
  n67    : c.pc = 67 → c.l "n" = 0
  /-- The thread a wake has unlinked still names the lock, up to the
  exchange that clears it. -/
  onPop  : (c.pc = 64 ∨ (66 ≤ c.pc ∧ c.pc ≤ 70)) → g "on" (c.l "t") = c.l "l"
  /-- The thread a wake has unlinked names no lock from the exchange
that cleared it to the compare-and-swap: only the thread's own block
writes a nonzero `on`, and it is asleep. -/
  onClr  : (71 ≤ c.pc ∧ c.pc ≤ 92) → g "on" (poppedT c) = 0
  cLoaded71 : c.pc = 72 → g "cnt" (c.l "ts") = c.l "c"
  c72    : c.pc = 73 → g "cnt" (c.l "ts") + 1 = c.l "c"
  /-- The last sleeper is gone: the turnstile goes back empty. -/
  lastOne : (74 ≤ c.pc ∧ c.pc ≤ 77) → g "cnt" (c.l "ts") = 0 ∧
              ∀ j, j < NPRIO → W (c.l "ts" * NPRIO + j) = []
  /-- The last sleeper keeps the turnstile handed back: the count was
  1, so the thread unlinked was the lock's one carrier. -/
  lastKeeps : (74 ≤ c.pc ∧ c.pc ≤ 77) → g "ts" (c.l "t") = c.l "ts"
  /-- The lock names no turnstile once the last sleeper's is taken back. -/
  ltsGone : (75 ≤ c.pc ∧ c.pc ≤ 77) → g "lts" (c.l "l") = 0
  left   : (78 ≤ c.pc ∧ c.pc ≤ 91) → 1 ≤ g "cnt" (c.l "ts")
  /- the swap -/
  mLoaded : c.pc = 79 → g "ts" (c.l "t") = c.l "m"
  carries : (80 ≤ c.pc ∧ c.pc ≤ 87) → g "ts" (poppedT c) = c.l "ts"
  partner : (86 ≤ c.pc ∧ c.pc ≤ 88) → c.l "t" ≠ 0 ∧
              ∃ j, j < NPRIO ∧ c.l "t" ∈ W (c.l "ts" * NPRIO + j)
  m86    : c.pc = 87 → g "ts" (c.l "t") = c.l "m" ∧ c.l "m" ≠ c.l "ts"
  p87    : c.pc = 88 → g "ts" (c.l "w") = c.l "m" ∧ g "ts" (c.l "t") = c.l "m"
  /-- At the swap no thread names the lock's turnstile: the store at
  87 took it from the woken thread, the only one that had it. -/
  swapFree : c.pc = 88 → ∀ τ, g "ts" τ ≠ c.l "ts"
  more76 : c.pc = 77 → c.l "more" = 0
  more91 : c.pc = 92 → (c.l "more" = 0 ↔ g "lts" (c.l "l") = 0)
  /-- The thread a waker has unlinked is BLOCKED until the
  compare-and-swap. -/
  blockedT : popping c → g "state" (poppedT c) = BLOCKED
  /- the move -/
  /-- What the move's caller read: if it was this lock, the thread is
  enrolled on it, and stays so under this chain lock. (Another value
  may be stale: a block under another chain writes the word.) -/
  mOn    : c.pc = 97 → c.l "m" = c.l "l" → g "on" (c.l "t") = c.l "l"
  onT    : (98 ≤ c.pc ∧ c.pc ≤ 122) → g "on" (c.l "t") = c.l "l" ∧ c.l "t" ≠ 0
  qPri   : c.pc = 100 → g "tpri" (c.l "t") = c.l "q"
  qLt    : (101 ≤ c.pc ∧ c.pc ≤ 112) → c.l "q" < NPRIO
  inLevel : ((103 ≤ c.pc ∧ c.pc ≤ 106) ∨ c.pc = 108) → c.l "t" ∈ W (iQ c)
  nNext2 : ((104 ≤ c.pc ∧ c.pc ≤ 106) ∨ c.pc = 108) → g "tnext" (c.l "t") = c.l "n"
  pvPrev : (c.pc = 105 ∨ c.pc = 106 ∨ c.pc = 108) → g "tprev" (c.l "t") = c.l "pv"
  pv104  : c.pc = 106 → c.l "pv" = 0
  pv106  : c.pc = 108 → c.l "pv" ≠ 0
  gap    : (c.pc = 107 ∨ c.pc = 109 ∨ c.pc = 110 ∨ c.pc = 112) →
             Gap (W (iQ c)) (c.l "pv") (c.l "n")
  /-- The tail store at 110 is reached only with no successor: the
branch at 109 found `n` 0. -/
  n110   : c.pc = 110 → c.l "n" = 0
  tnextT : (114 ≤ c.pc ∧ c.pc ≤ 119) → g "tnext" (c.l "t") = 0
  tlLoaded2 : (c.pc = 115 ∨ c.pc = 116) → g "tail" (iP c) = c.l "tl"
  tprevT : (116 ≤ c.pc ∧ c.pc ≤ 119) → g "tprev" (c.l "t") = c.l "tl"
  tl0b   : c.pc = 117 → c.l "tl" = 0 ∧ W (iP c) = []
  tlLastb : c.pc = 119 → c.l "tl" ≠ 0 ∧ (W (iP c)).getLast? = some (c.l "tl")
  last2  : (c.pc = 118 ∨ c.pc = 120 ∨ c.pc = 121) → (W (iP c)).getLast? = some (c.l "t")

/-- One CPU's ticket, against its chain's two words. -/
def LockCpu (owner next : Nat) (c : Cpu) : Prop :=
  (holding c → owner ≤ c.l "tk" ∧ c.l "tk" < next) ∧
  (freshSv c → c.l "sv" ≤ owner) ∧
  (inCrit c → c.l "tk" = owner)

/-- Thread `τ` is some CPU's and that CPU has reached its prologue. -/
def live (s : Sys n) (τ : Nat) : Prop := ∃ c : Fin n, c.val + 1 = τ ∧ 3 ≤ (s.cpu c).pc

/-- `τ` sleeps on lock `l`: it is on a level of the lock's turnstile. -/
def member (s : Sys n) (W : Nat → List Nat) (l τ : Nat) : Prop :=
  ∃ p, p < NPRIO ∧ τ ∈ W (s.g "lts" l * NPRIO + p)

/-- The sleepers on all levels of turnstile `ts`. -/
def total (W : Nat → List Nat) (ts : Nat) : Nat :=
  ((List.range NPRIO).map fun p => (W (ts * NPRIO + p)).length).sum

/-- `τ` is a sleeper of `l` or in a CPU's hand for it, and its word
names the lock's turnstile. -/
def carrier (s : Sys n) (W : Nat → List Nat) (l τ : Nat) : Prop :=
  (member s W l τ ∨ ∃ c, transit (s.cpu c) l τ) ∧ s.g "ts" τ = s.g "lts" l

/-- The witness `W`, indexed by `ts * NPRIO + p`, describes the
state. -/
structure ListsOK (s : Sys n) (W : Nat → List Nat) : Prop where
  chain  : ∀ i, Chain (Nxt s.g) (s.g "head" i) (W i)
  nodup  : ∀ i, (W i).Nodup
  disj   : ∀ i i' τ, τ ∈ W i → τ ∈ W i' → i = i'
  /-- The tail is the last thread, 0 of an empty list: the append
  tests it. -/
  tail   : ∀ i, (∀ c, ¬ tailStale (s.cpu c) i) → s.g "tail" i = (W i).getLast?.getD 0
  /-- `tprev` is the mirror of the chain: 0 at the head, the thread
  before elsewhere. -/
  mirror : ∀ i l1 b l2, W i = l1 ++ b :: l2 → (∀ c, ¬ prevStale (s.cpu c) b) →
             s.g "tprev" b = l1.getLast?.getD 0
  /-- A sleeper says its level and its lock. -/
  memPri : ∀ l p τ, p < NPRIO → s.g "lts" l ≠ 0 → τ ∈ W (s.g "lts" l * NPRIO + p) →
             (∀ c, ¬ priStale (s.cpu c) τ) → s.g "tpri" τ = p
  memOn  : ∀ l τ, s.g "lts" l ≠ 0 → member s W l τ → s.g "on" τ = l
  /-- A thread that names a lock sleeps on it, at the level it says
  once that is written. -/
  onMem  : ∀ τ, s.g "on" τ ≠ 0 → (∀ c, ¬ unlinked (s.cpu c) τ) →
             (∀ c, ¬ enrolling (s.cpu c) τ) →
             s.g "lts" (s.g "on" τ) ≠ 0 ∧ member s W (s.g "on" τ) τ ∧
             ((∀ c, ¬ priStale (s.cpu c) τ) → s.g "tpri" τ < NPRIO ∧
               τ ∈ W (s.g "lts" (s.g "on" τ) * NPRIO + s.g "tpri" τ))
  /-- A sleeper is a thread linked by its own block or asleep, and
  BLOCKED once its block has published it. -/
  mem    : ∀ l τ, s.g "lts" l ≠ 0 → member s W l τ → ∃ c : Fin n, c.val + 1 = τ ∧
             (s.cpu c).l "l" = l ∧ (appended (s.cpu c) ∨ sleeping (s.cpu c)) ∧
             ((s.cpu c).pc = 40 ∨ sleeping (s.cpu c) → s.g "state" τ = BLOCKED)
  /-- A sleeper that is BLOCKED is on a list, or in a waker's or a
  mover's hand. -/
  spinMem : ∀ c : Fin n, sleeping (s.cpu c) → s.g "state" (c.val + 1) = BLOCKED →
              (∃ i, c.val + 1 ∈ W i) ∨
              (∃ c', popping (s.cpu c') ∧ poppedT (s.cpu c') = c.val + 1) ∨
              ∃ c', moving (s.cpu c') ∧ (s.cpu c').l "t" = c.val + 1
  /-- An unlinked thread is asleep, on no list, and unlinked once. -/
  popSpin : ∀ c : Fin n, popping (s.cpu c) →
              ∃ c' : Fin n, c'.val + 1 = poppedT (s.cpu c) ∧ sleeping (s.cpu c')
  popNot : ∀ c : Fin n, popping (s.cpu c) → ∀ i, poppedT (s.cpu c) ∉ W i
  popU   : ∀ c c' : Fin n, popping (s.cpu c) → popping (s.cpu c') →
             poppedT (s.cpu c) = poppedT (s.cpu c') → c = c'
  movNot : ∀ c : Fin n, moving (s.cpu c) → ∀ i, (s.cpu c).l "t" ∉ W i
  /-- A move's thread is asleep and BLOCKED, on the mover's lock: no
  waker can have it. -/
  movSpin : ∀ c : Fin n, moving (s.cpu c) → s.g "state" ((s.cpu c).l "t") = BLOCKED ∧
              ∃ c' : Fin n, c'.val + 1 = (s.cpu c).l "t" ∧ sleeping (s.cpu c') ∧
                (s.cpu c').l "l" = (s.cpu c).l "l"
  /-- The count is the lists' total, but for the windows. -/
  cntOK  : ∀ l, s.g "lts" l ≠ 0 → (∀ c, ¬ cntLow (s.cpu c) l) → (∀ c, ¬ cntHigh (s.cpu c) l) →
             s.g "cnt" (s.g "lts" l) = total W (s.g "lts" l)
  cntLowOK : ∀ c l, cntLow (s.cpu c) l → s.g "cnt" (s.g "lts" l) + 1 = total W (s.g "lts" l)
  cntHighOK : ∀ c l, cntHigh (s.cpu c) l → s.g "cnt" (s.g "lts" l) = total W (s.g "lts" l) + 1
  actNE  : ∀ l, s.g "lts" l ≠ 0 → (∀ c, ¬ emptyWin (s.cpu c) l) → 0 < total W (s.g "lts" l)
  /-- Exactly one of a lock's sleepers and threads in transit names
  the lock's turnstile; none during the swap. -/
  carry  : ∀ l, s.g "lts" l ≠ 0 → (∀ c, ¬ swapWin (s.cpu c) l) →
             ∃ τ, carrier s W l τ ∧ ∀ τ', carrier s W l τ' → τ' = τ
  carry0 : ∀ c l, s.g "lts" l ≠ 0 → swapWin (s.cpu c) l → ∀ τ, ¬ carrier s W l τ
  sobjOK : ∀ l, s.g "lts" l ≠ 0 → (∀ c, ¬ sobjWin (s.cpu c) (s.g "lts" l)) →
             s.g "sobj" (s.g "lts" l) = l
  /-- Turnstiles no lock names are empty and unmarked. -/
  inactive : ∀ u, (∀ l, s.g "lts" l ≠ u) → (∀ c, ¬ sobjWin (s.cpu c) u) →
               (∀ p, p < NPRIO → W (u * NPRIO + p) = [] ∧ s.g "tail" (u * NPRIO + p) = 0) ∧
               s.g "cnt" u = 0 ∧ s.g "sobj" u = 0
  /-- Ownership is one to one among live threads, but for the swap. -/
  ownInj : ∀ τ τ', live s τ → live s τ' → τ ≠ τ' →
             (∀ c, ¬ ((s.cpu c).pc = 88 ∧ (((s.cpu c).l "w" = τ ∧ (s.cpu c).l "t" = τ') ∨
               ((s.cpu c).l "w" = τ' ∧ (s.cpu c).l "t" = τ)))) →
             s.g "ts" τ ≠ s.g "ts" τ'
  /-- A live thread's turnstile is a live thread's by birth; so is an
  active one. -/
  ownLiveT : ∀ τ, live s τ → live s (s.g "ts" τ)
  ltsLive : ∀ l, s.g "lts" l ≠ 0 → live s (s.g "lts" l)
  ltsInj : ∀ l l', s.g "lts" l ≠ 0 → s.g "lts" l = s.g "lts" l' → l = l'
  /-- Dead indices: thread 0, threads of no CPU, locks out of range. -/
  dead   : s.g "tnext" 0 = 0 ∧ s.g "ts" 0 = 0 ∧ s.g "on" 0 = 0
  ownDead : ∀ τ, ¬ live s τ → s.g "ts" τ = 0 ∧ s.g "on" τ = 0
  ltsDead : ∀ l, (l = 0 ∨ NLOCKS < l) → s.g "lts" l = 0
  /-- Turnstile 0 is no thread's and holds nobody: every idle lock
  names it, so `inactive` does not speak of it. -/
  zero   : ∀ p, p < NPRIO → W p = []

structure Inv (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  small : n ≤ NTHREADS
  lkLe  : ∀ b, s.g "lk_owner" b ≤ s.g "lk_next" b
  lkCpu : ∀ c, LockCpu (s.g "lk_owner" ((s.cpu c).l "b")) (s.g "lk_next" ((s.cpu c).l "b")) (s.cpu c)
  lkTk  : ∀ c c', c ≠ c' → holding (s.cpu c) → holding (s.cpu c') →
            (s.cpu c).l "b" = (s.cpu c').l "b" → (s.cpu c).l "tk" ≠ (s.cpu c').l "tk"
  lists : ∃ W, ListsOK s W ∧ ∀ c, CpuOK s.g W (s.cpu c)

/-! ## The statements owed

What the theorems of this family will say of a reachable state `s`,
each a definition here. The theorem keeps turnstile_step.lean's name
(`chain_exclusive`, `wake_finds_blocked`, `ownership`, `active_named`,
`fifos`, `pop_unlisted`, `pop_exclusive`) and has the form
`Reach prog (init n) s → P s`; `wake_takes_best` is new. -/

/-- `τ` is on the list at index `i`. -/
def onList (s : Sys n) (i τ : Nat) : Prop := ∃ L, Chain (Nxt s.g) (s.g "head" i) L ∧ τ ∈ L

/-- `chain_exclusive`: no two CPUs are inside the same chain's lock
section. -/
def ChainExclusive (s : Sys n) : Prop :=
  ∀ c c', inCrit (s.cpu c) → inCrit (s.cpu c') → (s.cpu c).l "b" = (s.cpu c').l "b" → c = c'

/-- `wake_finds_blocked`: the wake's compare-and-swap finds its thread
BLOCKED. -/
def WakeFindsBlocked (s : Sys n) : Prop :=
  ∀ c, (s.cpu c).pc = 92 → s.g "state" ((s.cpu c).l "t") = BLOCKED

/-- `ownership`: with no swap under way, the live threads' turnstiles
are distinct, each a live thread's by birth. -/
def Ownership (s : Sys n) : Prop :=
  (∀ τ, live s τ → live s (s.g "ts" τ)) ∧
  ((∀ c, (s.cpu c).pc ≠ 88) → ∀ τ τ', live s τ → live s τ' → τ ≠ τ' → s.g "ts" τ ≠ s.g "ts" τ')

/-- `active_named`: a lock's turnstile, outside the store that marks
it, names the lock; and no two locks name one turnstile. -/
def ActiveNamed (s : Sys n) : Prop :=
  (∀ l, s.g "lts" l ≠ 0 → (∀ c, ¬ sobjWin (s.cpu c) (s.g "lts" l)) →
     s.g "sobj" (s.g "lts" l) = l) ∧
  ∀ l l', s.g "lts" l ≠ 0 → s.g "lts" l = s.g "lts" l' → l = l'

/-- `fifos`, per lock and level: the lists are duplicate-free, a
thread is on at most one list of one lock, and with no window open
the lock's count is the sum of its levels' lengths. -/
def Fifos (s : Sys n) : Prop :=
  (∀ i L, Chain (Nxt s.g) (s.g "head" i) L → L.Nodup) ∧
  (∀ i i' τ, onList s i τ → onList s i' τ → i = i') ∧
  ∀ l, s.g "lts" l ≠ 0 → (∀ c, ¬ cntLow (s.cpu c) l) → (∀ c, ¬ cntHigh (s.cpu c) l) →
    ∀ W : Nat → List Nat, (∀ p, p < NPRIO →
      Chain (Nxt s.g) (s.g "head" (s.g "lts" l * NPRIO + p)) (W (s.g "lts" l * NPRIO + p))) →
    s.g "cnt" (s.g "lts" l) = total W (s.g "lts" l)

/-- `pop_unlisted`: the thread a waker has unlinked is on no list. -/
def PopUnlisted (s : Sys n) : Prop :=
  ∀ c, popping (s.cpu c) → ∀ i, ¬ onList s i (poppedT (s.cpu c))

/-- `pop_exclusive`: two wakers have unlinked different threads. -/
def PopExclusive (s : Sys n) : Prop :=
  ∀ c c', popping (s.cpu c) → popping (s.cpu c') →
    poppedT (s.cpu c) = poppedT (s.cpu c') → c = c'

/-- `wake_takes_best` (new): at the wake's unlink (pc 63) `t` is the
head of level `q` of the lock's turnstile and every better level is
empty. -/
def WakeTakesBest (s : Sys n) : Prop :=
  ∀ c, (s.cpu c).pc = 63 →
    (s.cpu c).l "q" < NPRIO ∧ (s.cpu c).l "ts" = s.g "lts" ((s.cpu c).l "l") ∧
    (∃ L, Chain (Nxt s.g) (s.g "head" (iQ (s.cpu c))) ((s.cpu c).l "t" :: L)) ∧
    ∀ j, j < (s.cpu c).l "q" → s.g "head" ((s.cpu c).l "ts" * NPRIO + j) = 0

/-! ## What the walk reads (concurrency/lend_walk2.lean)

Three statements for the walk, owed with the others. -/

/-- `on_under_chain`: a CPU inside the chain section of lock `l`,
outside its own block's enrolment, wake's unlink and move, that finds
`on[τ] = l` finds `τ` asleep on `l`, at the level its `tpri` says.
So the walk's second read of `on`, under the chain, is of a linked
thread. It holds because the blocker's exchange on `on` is made under
the chain lock. -/
def OnUnderChain (s : Sys n) : Prop :=
  ∀ (c : Fin n) (τ : Nat), inCrit (s.cpu c) → s.g "on" τ = (s.cpu c).l "l" →
    ¬ unlinked (s.cpu c) τ → ¬ enrolling (s.cpu c) τ → ¬ priStale (s.cpu c) τ →
    ∀ W : Nat → List Nat, (∀ i, Chain (Nxt s.g) (s.g "head" i) (W i)) →
      s.g "lts" ((s.cpu c).l "l") ≠ 0 ∧ s.g "tpri" τ < NPRIO ∧
      τ ∈ W (s.g "lts" ((s.cpu c).l "l") * NPRIO + s.g "tpri" τ)

/-- `awake_off`: a thread that is not in its block (before its
exchange on `on`, or running again after its wake) sleeps on no lock:
the wake cleared `on` under the chain lock before its
compare-and-swap, and only the thread's own block sets it. -/
def AwakeOff (s : Sys n) : Prop :=
  ∀ c : Fin n, ((s.cpu c).pc ≤ 17 ∨ 46 ≤ (s.cpu c).pc) → s.g "on" (c.val + 1) = 0

/-- `wake_cleared`: at the wake's compare-and-swap the thread's `on`
is already 0. -/
def WakeCleared (s : Sys n) : Prop :=
  ∀ c : Fin n, (71 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 92) → s.g "on" (poppedT (s.cpu c)) = 0

/-- `move_enrolled`: inside `turnstile_change_pri`, called as the walk
calls it (the thread's `on` read as the lock under the lock's chain),
the thread stays enrolled on the lock throughout. That the move
leaves it the last of level `p` is `last2` of `CpuOK` at pcs 118 to
121, and a statement of the step, made with the step theorem. -/
def MoveEnrolled (s : Sys n) : Prop :=
  ∀ c : Fin n, (98 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 122) →
    s.g "on" ((s.cpu c).l "t") = (s.cpu c).l "l" ∧ (s.cpu c).l "t" ≠ 0

end Concurrency.Turnstile2
