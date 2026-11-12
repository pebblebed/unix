-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Count
import model.TSO
import model.Tactics

/-!
# concurrency/lend.lean

The lending record (PLAN.md, "Lending", decided 2026-11-11, choice
(a): the counters; concurrency/INVARIANTS.md, "Lending record" and
"Priority is lent"). The record, and the scan that reads an
effective priority off it (`scan`, emitted as `lend_epri`; what a
run of it returns is concurrency/lend_scan.lean's). Who calls them,
the walk along a chain of blocked owners, the turnstile's queue by
level and the scheduler's requeue are not here.

What a thread has been lent is counted, not listed. A turnstile
carries its inheritor and the level it lends (`inh`, `tepri`;
Solaris's `ts_inheritor`, `ts_epri`), under its chain lock, which
the callers hold. A thread carries two words for each priority
level: `lent[t][p]`, how many times a turnstile began to lend it
level `p`, and `back[t][p]`, how many times one stopped. Both only
grow, each by one atomic fetch-and-add, so turnstiles on different
chains move one thread's counts with no lock between them; the
thread is lent level `p` while `back[t][p] < lent[t][p]`. (The
decision's one count per level is this pair: the model's language
has an atomic add and no atomic subtract, model/Lang.lean, and a
compare-and-swap loop has no bound on its retries.) A lower number is
a higher priority.

    lend_inherit(ts, t, p)   `ts` lends level `p` to thread `t`. If
                             `ts` lent to nobody: count `p`, then set
                             the level, then the inheritor. If it
                             lends to `t` at a lower level: count `p`,
                             set the level, then give the old level
                             back. New before old. Refuses (returns
                             0) if `ts` lends to another thread: the
                             caller waives first.
    lend_waive(ts)           `ts` stops lending: clear the inheritor,
                             then give its level back.
    lend_return(ts, t)       `t` gives back what `ts` lends it: as
                             `lend_waive` if the inheritor is `t`,
                             nothing otherwise. The releaser's: it
                             cleared the owner word before it took
                             the chain lock, and by then `ts` may
                             lend to the lock's next owner
                             (concurrency/lend_return_sim.py).

`lend_changed` is the place of Solaris's `thread_change_epri`: a
primitive called after a thread's counts moved. The model gives it
no effect.

## What is proved

Of every state the test program reaches (`inv_reach`), and of every
state x86-TSO reaches, the program being free of plain stores
(`prog_storeFree`, model/TSO.lean's `ReachT_storeFree`):

    lent_counts    lent[t][p] is back[t][p] plus what the turnstiles
                   add (`H`): one for each whose words say it lends
                   `p` to `t`, one for each whose count is ahead of
                   its words (pcs 15, 16, 21, 22, 33 and 65)
    lent_covers    so a turnstile whose words say it lends is counted,
                   at every instant: never less than is lent
    lent_attained  and a count that stands has a turnstile behind it
    epri_covers    the effective priority `best g t b`, the highest
                   level below a base `b` whose count stands, or `b`,
                   is at least every level lent to `t`, and at least
                   `b`
    epri_attained  and is `b` or a level some turnstile is behind

`best` is a function of one memory. The scan that computes it,
`lend_epri(t, b)`, reads up to 2 * NPRIO words one at a time while
the counts move, so it is not a snapshot: concurrency/lend_scan.lean
proves what it is instead (never better than the base or a level
lent at some instant of the scan, never worse than a level lent
throughout), and why `back` is read before `lent`. The test runs it
beside the three procedures, on any thread and any base up to NPRIO;
it writes nothing, so the invariant's step theorem takes its
instructions as it takes any that only move a CPU. What its caller
does with the result, under a lock these theorems do not know, is
PLAN.md's "Lending", (d).

## The proof

`Inv`: per CPU, what its pc implies of its turnstile's two words and
its locals (`CpuOK`); a turnstile that lends, lends a level below
NPRIO and is some CPU's; and the count equation, a sum over the CPUs
(model/Count.lean). A step moves one CPU's share and at most one
count (`Inv.step'`, `cpuSum_step`): fifty-nine instructions write
no memory, ten write, and each of the ten is the same three
lines but for the pair it moves.

## Assumptions

The callers' side, as assumptions of the test: operations on one
turnstile are serialised (by its chain lock; in the test a CPU works
its own turnstile only), the inheritor named is a thread, and the
level is below NPRIO. One turnstile per CPU. Sequential consistency,
discharged for x86-TSO as above. In the C the counts are 64-bit and
wrap; the comparison `back != lent` is exact while fewer than 2^64
lendings to one thread at one level are outstanding.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.Lend
open Model

/-! ## Constants and the program -/

/-- The test names threads 1..NTHREADS; the proof needs no bound. -/
def NTHREADS : Nat := 4
def NT1 : Nat := NTHREADS + 1
/-- Priority levels; scheduler/ccb.h's NPRIO. -/
def NPRIO : Nat := 4

/-- No thread. -/
def cNONE : Expr := .sym "THREAD_NONE" 0

/-- The word of thread `t` at level `p`. -/
def idx (t p : Expr) : Expr := .add (.mul t (.lit NPRIO)) p

def inhOf (ts : Expr) : Ref := Ref.at "inh" ts
def tepriOf (ts : Expr) : Ref := Ref.at "tepri" ts
def lentAt (t p : Expr) : Ref := Ref.at "lent" (idx t p)
def backAt (t p : Expr) : Ref := Ref.at "back" (idx t p)

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- `ok = lend_inherit(ts, t, p)`: chain lock of `ts` held. -/
def inherit : Stmt := .block (seqs [
  .load "i" (inhOf (.var "ts")),
  .ite (.and (.ne (.var "i") cNONE) (.ne (.var "i") (.var "t")))
    (.seq (.assign "ok" (.lit 0)) .ret) .skip,
  .ite (.eq (.var "i") cNONE)
    (seqs [.fetchAdd "_" (lentAt (.var "t") (.var "p")) (.lit 1),
           .xchg "_" (tepriOf (.var "ts")) (.var "p"),
           .xchg "_" (inhOf (.var "ts")) (.var "t")])
    (.seq (.load "e" (tepriOf (.var "ts")))
          (.ite (.lt (.var "p") (.var "e"))
            (seqs [.fetchAdd "_" (lentAt (.var "t") (.var "p")) (.lit 1),
                   .xchg "_" (tepriOf (.var "ts")) (.var "p"),
                   .fetchAdd "_" (backAt (.var "t") (.var "e")) (.lit 1)])
            .skip)),
  .prim "lend_changed",
  .assign "ok" (.lit 1)])

/-- `lend_waive(ts)`: chain lock of `ts` held. -/
def waive : Stmt := .block (seqs [
  .load "i" (inhOf (.var "ts")),
  .ite (.eq (.var "i") cNONE) .ret .skip,
  .load "e" (tepriOf (.var "ts")),
  .xchg "_" (inhOf (.var "ts")) cNONE,
  .fetchAdd "_" (backAt (.var "i") (.var "e")) (.lit 1),
  .assign "t" (.var "i"),
  .prim "lend_changed"])

/-- `lend_return(ts, t)`: `t` gives back what `ts` lends it: as
`lend_waive`, if the inheritor is `t`, and nothing otherwise. Chain
lock of `ts` held. For a releaser, which cleared the owner word
before it took the chain lock: by now another thread may own the
lock and the turnstile lend to it, and that loan is not the
releaser's to stop (concurrency/lend_return_sim.py runs the
schedule). -/
def giveBack : Stmt := .block (seqs [
  .load "i" (inhOf (.var "ts")),
  .ite (.ne (.var "i") (.var "t")) .ret .skip,
  .load "e" (tepriOf (.var "ts")),
  .xchg "_" (inhOf (.var "ts")) cNONE,
  .fetchAdd "_" (backAt (.var "t") (.var "e")) (.lit 1),
  .prim "lend_changed"])

/-- `r = lend_epri(t, b)`: the effective priority of thread `t` whose
base is `b`: the first level below `b` at which `t`'s two counts
differ, or `b`. No lock is held and the counts move under it; `back`
is read before `lent` (concurrency/lend_scan.lean says why the order
matters, and what the result means). -/
def scan : Stmt := .block (seqs [
  .assign "q" (.lit 0),
  .«while» (.lt (.var "q") (.var "b")) (seqs [
    .load "bk" (backAt (.var "t") (.var "q")),
    .load "ln" (lentAt (.var "t") (.var "q")),
    .ite (.ne (.var "bk") (.var "ln")) (.seq (.assign "r" (.var "q")) .ret) .skip,
    .assign "q" (.add (.var "q") (.lit 1))]),
  .assign "r" (.var "b")])

/-- What every CPU in the proof runs, forever: on its own turnstile,
lend a level to some thread, or stop lending; then, perhaps, read
some thread's effective priority. -/
def test : Stmt :=
  .«while» .tt (seqs [
    .assign "ts" (.add .cpu (.lit 1)),
    .choose "op" (.lit 2),
    .ite (.eq (.var "op") (.lit 0))
      (seqs [.choose "t" (.lit NT1),
             .choose "p" (.lit NPRIO),
             .ite (.eq (.var "t") cNONE) .skip inherit])
      waive,
    .choose "sc" (.lit 2),
    .ite (.eq (.var "sc") (.lit 1))
      (seqs [.choose "t" (.lit NT1),
             .choose "b" (.lit (NPRIO + 1)),
             .ite (.eq (.var "t") cNONE) .skip scan])
      .skip,
    .choose "rt" (.lit 2),
    .ite (.eq (.var "rt") (.lit 1))
      (seqs [.choose "t" (.lit NT1),
             .ite (.eq (.var "t") cNONE) .skip giveBack])
      .skip])

def prog : List Instr := compile test 0

theorem prog_length : prog.length = 69 := by decide

set_option maxRecDepth 8000 in
theorem prog_eq : prog =
    [
      .br .tt 69,   -- 0
      .assign "ts" (.add .cpu (.lit 1)),   -- 1
      .choose "op" (.lit 2),   -- 2
      .br (.eq (.var "op") (.lit 0)) 27,   -- 3
      .choose "t" (.lit 5),   -- 4
      .choose "p" (.lit 4),   -- 5
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 8,   -- 6
      .jmp 26,   -- 7
      .load "i" (Ref.at "inh" (.var "ts")),   -- 8
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 13,   -- 9
      .assign "ok" (.lit 0),   -- 10
      .jmp 26,   -- 11
      .jmp 13,   -- 12
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 18,   -- 13
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 14
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 15
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 16
      .jmp 24,   -- 17
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 18
      .br (.lt (.var "p") (.var "e")) 24,   -- 19
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 20
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 21
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 22
      .jmp 24,   -- 23
      .prim "lend_changed",   -- 24
      .assign "ok" (.lit 1),   -- 25
      .jmp 36,   -- 26
      .load "i" (Ref.at "inh" (.var "ts")),   -- 27
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 31,   -- 28
      .jmp 36,   -- 29
      .jmp 31,   -- 30
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 31
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 32
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "i") (.lit 4)) (.var "e"))) (.lit 1),   -- 33
      .assign "t" (.var "i"),   -- 34
      .prim "lend_changed",   -- 35
      .choose "sc" (.lit 2),   -- 36
      .br (.eq (.var "sc") (.lit 1)) 54,   -- 37
      .choose "t" (.lit 5),   -- 38
      .choose "b" (.lit 5),   -- 39
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 42,   -- 40
      .jmp 53,   -- 41
      .assign "q" (.lit 0),   -- 42
      .br (.lt (.var "q") (.var "b")) 52,   -- 43
      .load "bk" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 44
      .load "ln" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 45
      .br (.ne (.var "bk") (.var "ln")) 50,   -- 46
      .assign "r" (.var "q"),   -- 47
      .jmp 53,   -- 48
      .jmp 50,   -- 49
      .assign "q" (.add (.var "q") (.lit 1)),   -- 50
      .jmp 43,   -- 51
      .assign "r" (.var "b"),   -- 52
      .jmp 54,   -- 53
      .choose "rt" (.lit 2),   -- 54
      .br (.eq (.var "rt") (.lit 1)) 68,   -- 55
      .choose "t" (.lit 5),   -- 56
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 59,   -- 57
      .jmp 67,   -- 58
      .load "i" (Ref.at "inh" (.var "ts")),   -- 59
      .br (.ne (.var "i") (.var "t")) 63,   -- 60
      .jmp 67,   -- 61
      .jmp 63,   -- 62
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 63
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 64
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 65
      .prim "lend_changed",   -- 66
      .jmp 68,   -- 67
      .jmp 0   -- 68
    ] := by
  decide

/-- Every write is a read-modify-write. -/
theorem prog_storeFree : storeFree prog = true := by decide

/-! ## The invariant -/

/-- What CPU `c`'s turnstile, `c.id + 1`, adds to the count of thread
`t` at level `p`: one if its words say it lends `p` to `t`, and one
for a count it has moved ahead of its words (a `lent` added before
the words say so, a `back` not yet added after they stopped). -/
def H (g : Store) (t p : Nat) (c : Cpu) : Nat :=
  (if t = g "inh" (c.id + 1) ∧ p = g "tepri" (c.id + 1) then 1 else 0) +
  (if ((c.pc = 15 ∨ c.pc = 16 ∨ c.pc = 21) ∧ t = c.l "t" ∧ p = c.l "p") ∨
      (c.pc = 22 ∧ t = c.l "t" ∧ p = c.l "e") ∨
      (c.pc = 33 ∧ t = c.l "i" ∧ p = c.l "e") ∨
      (c.pc = 65 ∧ t = c.l "t" ∧ p = c.l "e") then 1 else 0)

/-- The per-CPU clauses. The CPU's turnstile is `c.id + 1`. -/
structure CpuOK (g : Store) (c : Cpu) : Prop where
  pcMax : c.pc ≤ 68
  dead : c.pc ≠ 12 ∧ c.pc ≠ 30 ∧ c.pc ≠ 49 ∧ c.pc ≠ 62
  tsId : 2 ≤ c.pc → c.l "ts" = c.id + 1
  pB : (6 ≤ c.pc ∧ c.pc ≤ 25) → c.l "p" < NPRIO
  tNe : (8 ≤ c.pc ∧ c.pc ≤ 25) → c.l "t" ≠ 0
  iInh : (9 ≤ c.pc ∧ c.pc ≤ 13) → c.l "i" = g "inh" (c.id + 1)
  i13 : c.pc = 13 → c.l "i" = 0 ∨ c.l "i" = c.l "t"
  fresh : (14 ≤ c.pc ∧ c.pc ≤ 16) → g "inh" (c.id + 1) = 0
  lvl16 : c.pc = 16 → g "tepri" (c.id + 1) = c.l "p"
  mine : (18 ≤ c.pc ∧ c.pc ≤ 22) → g "inh" (c.id + 1) = c.l "t"
  e19 : (19 ≤ c.pc ∧ c.pc ≤ 21) → c.l "e" = g "tepri" (c.id + 1)
  lt20 : (20 ≤ c.pc ∧ c.pc ≤ 22) → c.l "p" < c.l "e"
  lvl22 : c.pc = 22 → g "tepri" (c.id + 1) = c.l "p" ∧ c.l "e" < NPRIO
  wI : c.pc = 28 → c.l "i" = g "inh" (c.id + 1)
  wInh : (31 ≤ c.pc ∧ c.pc ≤ 32) → g "inh" (c.id + 1) = c.l "i" ∧ c.l "i" ≠ 0
  e32 : c.pc = 32 → c.l "e" = g "tepri" (c.id + 1)
  w33 : c.pc = 33 → g "inh" (c.id + 1) = 0 ∧ c.l "i" ≠ 0 ∧ c.l "e" < NPRIO
  /-- The scan's arguments: a thread, and a base that is a level or
  NPRIO. -/
  sT : (42 ≤ c.pc ∧ c.pc ≤ 52) → c.l "t" ≠ 0
  sB : (40 ≤ c.pc ∧ c.pc ≤ 52) → c.l "b" ≤ NPRIO
  /-- The return's thread, and what it has read under the chain lock:
  the inheritor is the thread, then nobody with the count owed. -/
  rT : (59 ≤ c.pc ∧ c.pc ≤ 66) → c.l "t" ≠ 0
  rI : c.pc = 60 → c.l "i" = g "inh" (c.id + 1)
  rInh : (63 ≤ c.pc ∧ c.pc ≤ 64) → g "inh" (c.id + 1) = c.l "t"
  rE : c.pc = 64 → c.l "e" = g "tepri" (c.id + 1)
  r65 : c.pc = 65 → g "inh" (c.id + 1) = 0 ∧ c.l "e" < NPRIO

structure Inv {n : Nat} (s : Sys n) : Prop where
  ids   : ∀ c, (s.cpu c).id = c.val
  cpu   : ∀ c, CpuOK s.g (s.cpu c)
  /-- A turnstile that lends, lends a level. -/
  lvl   : ∀ u, s.g "inh" u ≠ 0 → s.g "tepri" u < NPRIO
  /-- A turnstile that lends is some CPU's. -/
  own   : ∀ u, s.g "inh" u ≠ 0 → 1 ≤ u ∧ u ≤ n
  /-- A thread's count at a level is what the turnstiles add to it. -/
  cnt   : ∀ t p, t ≠ 0 → p < NPRIO →
            s.g "lent" (t * NPRIO + p) = s.g "back" (t * NPRIO + p) + cpuSum s.cpu (H s.g t p)

variable {n : Nat} {s : Sys n}

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by constructor <;> simp [init]
  lvl := fun u h => by simp [init] at h
  own := fun u h => by simp [init] at h
  cnt := fun t p ht _ => by
    have : cpuSum (init n).cpu (H (init n).g t p) = 0 :=
      cpuSum_eq_zero (fun c => by simp [H, init, ht])
    rw [this]; rfl

/-! ## One CPU's step -/

theorem sum_map_agree {n : Nat} (F G : Fin n → Nat) (k : Fin n) (h : ∀ c, c ≠ k → F c = G c) :
    ∀ (L : List (Fin n)), L.Nodup →
      (L.map F).sum + (if k ∈ L then G k else 0) = (L.map G).sum + (if k ∈ L then F k else 0)
  | [], _ => by simp
  | a :: L, hnd => by
    have ih := sum_map_agree F G k h L (List.nodup_cons.1 hnd).2
    have hna := (List.nodup_cons.1 hnd).1
    by_cases hak : a = k
    · subst hak
      have hk : ¬ a ∈ L := hna
      simp only [hk, ite_false, Nat.add_zero] at ih
      simp only [List.map_cons, List.sum_cons, List.mem_cons, true_or, ite_true]
      omega
    · have hmem : (k ∈ a :: L) ↔ (k ∈ L) := by
        simp only [List.mem_cons]; exact ⟨fun h => h.resolve_left (fun e => hak e.symm), Or.inr⟩
      simp only [List.map_cons, List.sum_cons, h a hak]
      by_cases hk : k ∈ L
      · simp only [hmem, hk, ite_true] at ih ⊢; omega
      · simp only [hmem, hk, ite_false, Nat.add_zero] at ih ⊢; omega

/-- One CPU changing, and what the others hold read through a memory
that changed nothing of theirs. -/
theorem cpuSum_step {n : Nat} (cpu : Fin n → Cpu) (k : Fin n) (c' : Cpu) (f f' : Cpu → Nat)
    (hoth : ∀ c, c ≠ k → f' (cpu c) = f (cpu c)) :
    cpuSum (upd cpu k c') f' + f (cpu k) = cpuSum cpu f + f' c' := by
  have := sum_map_agree (fun c => f' (upd cpu k c' c)) (fun c => f (cpu c)) k
    (fun c hc => by simp only [upd_ne _ _ _ _ hc, hoth c hc]) (List.finRange n)
    (List.nodup_finRange n)
  simp only [List.mem_finRange, ite_true, upd_same] at this
  exact this

theorem CpuOK.congr {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hi : g' "inh" (c.id + 1) = g "inh" (c.id + 1))
    (ht : g' "tepri" (c.id + 1) = g "tepri" (c.id + 1)) : CpuOK g' c where
  pcMax := h.pcMax
  dead := h.dead
  tsId := h.tsId
  pB := h.pB
  tNe := h.tNe
  iInh := fun x => by rw [hi]; exact h.iInh x
  i13 := h.i13
  fresh := fun x => by rw [hi]; exact h.fresh x
  lvl16 := fun x => by rw [ht]; exact h.lvl16 x
  mine := fun x => by rw [hi]; exact h.mine x
  e19 := fun x => by rw [ht]; exact h.e19 x
  lt20 := h.lt20
  lvl22 := fun x => by rw [ht]; exact h.lvl22 x
  wI := fun x => by rw [hi]; exact h.wI x
  wInh := fun x => by rw [hi]; exact h.wInh x
  e32 := fun x => by rw [ht]; exact h.e32 x
  w33 := fun x => by rw [hi]; exact h.w33 x
  sT := h.sT
  sB := h.sB
  rT := h.rT
  rI := fun x => by rw [hi]; exact h.rI x
  rInh := fun x => by rw [hi]; exact h.rInh x
  rE := fun x => by rw [ht]; exact h.rE x
  r65 := fun x => by rw [hi]; exact h.r65 x

/-- A step of CPU `k`: it writes no word of another CPU's turnstile,
its own clauses hold after, and each count moves as its own share
does. -/
theorem Inv.step' (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id)
    (hfr : ∀ u, u ≠ (s.cpu k).id + 1 → g' "inh" u = s.g "inh" u ∧ g' "tepri" u = s.g "tepri" u)
    (hcpu : CpuOK g' c')
    (hlvl : g' "inh" ((s.cpu k).id + 1) ≠ 0 → g' "tepri" ((s.cpu k).id + 1) < NPRIO)
    (hcnt : ∀ t p, t ≠ 0 → p < NPRIO →
      g' "lent" (t * NPRIO + p) + s.g "back" (t * NPRIO + p) + H s.g t p (s.cpu k) =
      s.g "lent" (t * NPRIO + p) + g' "back" (t * NPRIO + p) + H g' t p c') :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hidk := h.ids k
  have hkn := k.isLt
  have hne : ∀ c, c ≠ k → (s.cpu c).id + 1 ≠ (s.cpu k).id + 1 := fun c hc e =>
    hc (Fin.ext (by have := h.ids c; omega))
  refine { ids := forall_upd (P := fun c x => x.id = c.val) h.ids (hid.trans hidk),
           cpu := ?_, lvl := ?_, own := ?_, cnt := ?_ }
  · intro c
    show CpuOK g' (upd s.cpu k c' c)
    by_cases hck : c = k
    · subst hck; rw [upd_same]; exact hcpu
    · rw [upd_ne _ _ _ _ hck]
      exact (h.cpu c).congr (hfr _ (hne c hck)).1 (hfr _ (hne c hck)).2
  · intro u hu
    replace hu : g' "inh" u ≠ 0 := hu
    show g' "tepri" u < NPRIO
    by_cases e : u = (s.cpu k).id + 1
    · rw [e] at hu ⊢; exact hlvl hu
    · rw [(hfr u e).1] at hu; rw [(hfr u e).2]; exact h.lvl u hu
  · intro u hu
    replace hu : g' "inh" u ≠ 0 := hu
    by_cases e : u = (s.cpu k).id + 1
    · omega
    · rw [(hfr u e).1] at hu; exact h.own u hu
  · intro t p ht hp
    show g' "lent" (t * NPRIO + p) =
      g' "back" (t * NPRIO + p) + cpuSum (upd s.cpu k c') (H g' t p)
    have h1 := h.cnt t p ht hp
    have h2 := cpuSum_step s.cpu k c' (H s.g t p) (H g' t p) (fun c hc => by
      unfold H; rw [(hfr _ (hne c hc)).1, (hfr _ (hne c hc)).2])
    have h3 := hcnt t p ht hp
    omega

set_option hygiene false in
macro "cpu_close " hp:ident : tactic => `(tactic| (
  constructor
  all_goals (first
      | (simp [upd_apply, $hp:ident]; done)
      | (simp [upd_apply, $hp:ident] <;> omega)
      | (have hf := hk.tsId; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.pB; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.tNe; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.iInh; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.i13; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.fresh; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.lvl16; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.mine; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.e19; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.lt20; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.lvl22; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.wI; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.wInh; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.e32; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.w33; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.sT; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.sB; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.rT; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.rI; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.rInh; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.rE; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | (have hf := hk.r65; simp [$hp:ident] at hf; simpa [upd_apply, $hp:ident] using hf)
      | skip)))

set_option hygiene false in
/-- After `step_simp` of an instruction that writes no memory: what is
left open is what the instruction establishes of the CPU. -/
macro "lc_fin " hp:ident : tactic => `(tactic| (
  refine h.step' k _ _ rfl (fun u _ => ⟨rfl, rfl⟩) ?_ (h.lvl _)
    (fun t p _ _ => by simp [H, $hp:ident])
  cpu_close $hp))

set_option hygiene false in
macro "lc_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  lc_fin $hp))

set_option hygiene false in
macro "lb_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  split <;> rename_i hc <;>
    (try simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true, decide_eq_false_iff_not, Nat.not_lt, not_and, Decidable.not_not] at hc)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem inv_step (h : Inv s) (k : Fin n) (v : Nat) : Inv (step prog s k v) := by
  have hpm := (h.cpu k).pcMax
  pc_cases (s.cpu k).pc : 69 with hp
  · lb_k hp   -- 0
    · lc_fin hp
    · simp at hc
  · lc_k hp   -- 1
  · lc_k hp   -- 2
  · lb_k hp   -- 3
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 4
  · lc_k hp   -- 5
    intro _
    simp only [upd_same, NPRIO]
    by_cases hv : v < 4 <;> simp [hv]
  · lb_k hp   -- 6
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 7
  · lc_k hp   -- 8
    intro _
    simp [upd_apply, hk.tsId (by omega)]
  · lb_k hp   -- 9
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 10
  · lc_k hp   -- 11
  · exact absurd hp (h.cpu k).dead.1   -- 12
  · lb_k hp   -- 13
    · lc_fin hp
      intro _
      have a := hk.iInh (by omega)
      simp [upd_apply] at hc ⊢; omega
    · lc_fin hp
      intro _
      have a := hk.iInh (by omega)
      have b := hk.i13 hp
      simp [upd_apply] at hc ⊢; omega
  · have hk := h.cpu k   -- 14
    have hpb := hk.pB (by omega)
    step_simp hp prog_eq
    refine h.step' k _ _ rfl (fun u hu => by simp [Store.set_def]) ?_
      (by simpa [Store.set_def] using h.lvl _) ?_
    · cpu_close hp
    · intro t p ht hpp
      simp only [NPRIO] at hpb hpp ⊢
      by_cases e : t = (s.cpu k).l "t" ∧ p = (s.cpu k).l "p"
      · obtain ⟨rfl, rfl⟩ := e
        simp [H, hp, Store.set_def, upd_apply]; omega
      · have hne : t * 4 + p ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "p" := by omega
        simp [H, hp, Store.set_def, upd_apply, hne, e]
  · have hk := h.cpu k   -- 15
    have hts := hk.tsId (by omega)
    have hfre := hk.fresh (by omega)
    step_simp hp prog_eq
    refine h.step' k _ _ rfl (fun u hu => by simp [Store.set_def, hts, hu]) ?_
      (fun hne => absurd (by simpa [Store.set_def] using hfre) hne) ?_
    · cpu_close hp
    · intro t p ht hpp
      simp [H, hp, Store.set_def, upd_apply, hts, hfre, ht]
  · have hk := h.cpu k   -- 16
    have hts := hk.tsId (by omega)
    have hfre := hk.fresh (by omega)
    have hlv := hk.lvl16 hp
    have hpb := hk.pB (by omega)
    step_simp hp prog_eq
    refine h.step' k _ _ rfl (fun u hu => by simp [Store.set_def, hts, hu]) ?_
      (fun _ => by simpa [Store.set_def, hlv] using hpb) ?_
    · cpu_close hp
    · intro t p ht hpp
      simp [H, hp, Store.set_def, upd_apply, hts, hfre, hlv, ht]
  · lc_k hp   -- 17
  · lc_k hp   -- 18
    intro _
    simp [upd_apply, hk.tsId (by omega)]
  · lb_k hp   -- 19
    · have hlt : (s.cpu k).l "p" < (s.cpu k).l "e" := of_decide_eq_true hc
      lc_fin hp
    · lc_fin hp
  · have hk := h.cpu k   -- 20
    have hpb := hk.pB (by omega)
    step_simp hp prog_eq
    refine h.step' k _ _ rfl (fun u hu => by simp [Store.set_def]) ?_
      (by simpa [Store.set_def] using h.lvl _) ?_
    · cpu_close hp
    · intro t p ht hpp
      simp only [NPRIO] at hpb hpp ⊢
      by_cases e : t = (s.cpu k).l "t" ∧ p = (s.cpu k).l "p"
      · obtain ⟨rfl, rfl⟩ := e
        simp [H, hp, Store.set_def, upd_apply]; omega
      · have hne : t * 4 + p ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "p" := by omega
        simp [H, hp, Store.set_def, upd_apply, hne, e]
  · have hk := h.cpu k   -- 21
    have hts := hk.tsId (by omega)
    have hmi := hk.mine (by omega)
    have he := hk.e19 (by omega)
    have hlt := hk.lt20 (by omega)
    have hpb := hk.pB (by omega)
    have hel : (s.cpu k).l "e" < NPRIO := by
      rw [he]; exact h.lvl _ (by rw [hmi]; exact hk.tNe (by omega))
    step_simp hp prog_eq
    refine h.step' k _ _ rfl (fun u hu => by simp [Store.set_def, hts, hu]) ?_
      (fun _ => by simpa [Store.set_def, hts] using hpb) ?_
    · cpu_close hp
    · intro t p ht hpp
      simp [H, hp, Store.set_def, upd_apply, hts, hmi, ← he]
      by_cases a : t = (s.cpu k).l "t" <;> by_cases b : p = (s.cpu k).l "p" <;>
        by_cases c : p = (s.cpu k).l "e" <;> simp [a, b, c] <;> omega
  · have hk := h.cpu k   -- 22
    have hlv := hk.lvl22 hp
    step_simp hp prog_eq
    refine h.step' k _ _ rfl (fun u hu => by simp [Store.set_def]) ?_
      (by simpa [Store.set_def] using h.lvl _) ?_
    · cpu_close hp
    · intro t p ht hpp
      have hel := hlv.2
      simp only [NPRIO] at hel hpp ⊢
      by_cases e : t = (s.cpu k).l "t" ∧ p = (s.cpu k).l "e"
      · obtain ⟨rfl, rfl⟩ := e
        simp [H, hp, Store.set_def, upd_apply]; omega
      · have hne : t * 4 + p ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
        simp [H, hp, Store.set_def, upd_apply, hne, e]
  · lc_k hp   -- 23
  · lc_k hp   -- 24
  · lc_k hp   -- 25
  · lc_k hp   -- 26
  · lc_k hp   -- 27
    intro _
    simp [upd_apply, hk.tsId (by omega)]
  · lb_k hp   -- 28
    · lc_fin hp
    · lc_fin hp
      intro _
      have a := hk.wI hp
      simp [upd_apply] at hc ⊢; omega
  · lc_k hp   -- 29
  · exact absurd hp (h.cpu k).dead.2.1   -- 30
  · lc_k hp   -- 31
    intro _
    simp [upd_apply, hk.tsId (by omega)]
  · have hk := h.cpu k   -- 32
    have hts := hk.tsId (by omega)
    have hwi := hk.wInh (by omega)
    have he := hk.e32 hp
    have hel : (s.cpu k).l "e" < NPRIO := by
      rw [he]; exact h.lvl _ (by rw [hwi.1]; exact hwi.2)
    step_simp hp prog_eq
    refine h.step' k _ _ rfl (fun u hu => by simp [Store.set_def, hts, hu]) ?_
      (fun hne => absurd (by simp [Store.set_def, hts]) hne) ?_
    · cpu_close hp
    · intro t p ht hpp
      simp [H, hp, Store.set_def, upd_apply, hts, hwi.1, ← he, ht]
  · have hk := h.cpu k   -- 33
    have hw := hk.w33 hp
    step_simp hp prog_eq
    refine h.step' k _ _ rfl (fun u hu => by simp [Store.set_def]) ?_
      (by simpa [Store.set_def] using h.lvl _) ?_
    · cpu_close hp
    · intro t p ht hpp
      have hel := hw.2.2
      simp only [NPRIO] at hel hpp ⊢
      by_cases e : t = (s.cpu k).l "i" ∧ p = (s.cpu k).l "e"
      · obtain ⟨rfl, rfl⟩ := e
        simp [H, hp, Store.set_def, upd_apply]; omega
      · have hne : t * 4 + p ≠ (s.cpu k).l "i" * 4 + (s.cpu k).l "e" := by omega
        simp [H, hp, Store.set_def, upd_apply, hne, e]
  · lc_k hp   -- 34
  · lc_k hp   -- 35
  · lc_k hp   -- 36
  · lb_k hp   -- 37
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 38
  · lc_k hp   -- 39
    intro _
    simp only [upd_same, NPRIO]
    by_cases hv : v < 5 <;> simp [hv] <;> omega
  · lb_k hp   -- 40
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 41
  · lc_k hp   -- 42
  · lb_k hp   -- 43
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 44
  · lc_k hp   -- 45
  · lb_k hp   -- 46
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 47
  · lc_k hp   -- 48
  · exact absurd hp (h.cpu k).dead.2.2.1   -- 49
  · lc_k hp   -- 50
  · lc_k hp   -- 51
  · lc_k hp   -- 52
  · lc_k hp   -- 53
  · lc_k hp   -- 54
  · lb_k hp   -- 55
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 56
  · lb_k hp   -- 57
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 58
  · lc_k hp   -- 59
    intro _
    simp [upd_apply, hk.tsId (by omega)]
  · lb_k hp   -- 60
    · lc_fin hp
    · lc_fin hp
      intro _
      have a := hk.rI hp
      simp [upd_apply] at hc ⊢; omega
  · lc_k hp   -- 61
  · exact absurd hp (h.cpu k).dead.2.2.2   -- 62
  · lc_k hp   -- 63
    intro _
    simp [upd_apply, hk.tsId (by omega)]
  · have hk := h.cpu k   -- 64
    have hts := hk.tsId (by omega)
    have hwi := hk.rInh (by omega)
    have ht0 := hk.rT (by omega)
    have he := hk.rE hp
    have hel : (s.cpu k).l "e" < NPRIO := by
      rw [he]; exact h.lvl _ (by rw [hwi]; exact ht0)
    step_simp hp prog_eq
    refine h.step' k _ _ rfl (fun u hu => by simp [Store.set_def, hts, hu]) ?_
      (fun hne => absurd (by simp [Store.set_def, hts]) hne) ?_
    · cpu_close hp
    · intro t p ht hpp
      simp [H, hp, Store.set_def, upd_apply, hts, hwi, ← he, ht]
  · have hk := h.cpu k   -- 65
    have hw := hk.r65 hp
    have ht0 := hk.rT (by omega)
    step_simp hp prog_eq
    refine h.step' k _ _ rfl (fun u hu => by simp [Store.set_def]) ?_
      (by simpa [Store.set_def] using h.lvl _) ?_
    · cpu_close hp
    · intro t p ht hpp
      have hel := hw.2
      simp only [NPRIO] at hel hpp ⊢
      by_cases e : t = (s.cpu k).l "t" ∧ p = (s.cpu k).l "e"
      · obtain ⟨rfl, rfl⟩ := e
        simp [H, hp, Store.set_def, upd_apply]; omega
      · have hne : t * 4 + p ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
        simp [H, hp, Store.set_def, upd_apply, hne, e]
  · lc_k hp   -- 66
  · lc_k hp   -- 67
  · lc_k hp   -- 68
  · omega

theorem inv_reach (h : Reach prog (init n) s) : Inv s :=
  Reach.inv inv_init (fun _ i v hI => inv_step hI i v) h

/-! ## The theorems -/

/-- **A count is its lenders.** What thread `t` has been lent at level
`p` and not given back is the turnstiles that lend it `p`, and those
whose count is ahead of their words (`H`). -/
theorem lent_counts (h : Reach prog (init n) s) (t p : Nat) (ht : t ≠ 0) (hp : p < NPRIO) :
    s.g "lent" (t * NPRIO + p) = s.g "back" (t * NPRIO + p) + cpuSum s.cpu (H s.g t p) :=
  (inv_reach h).cnt t p ht hp

/-- **Never less than is lent.** At every instant, a turnstile whose
words say it lends is counted: its inheritor's count at its level
stands above what has been given back. The new level is added before
the old is given back, and the words are cleared before the count is. -/
theorem lent_covers (h : Reach prog (init n) s) (u : Nat) (hu : s.g "inh" u ≠ 0) :
    s.g "back" (s.g "inh" u * NPRIO + s.g "tepri" u) <
      s.g "lent" (s.g "inh" u * NPRIO + s.g "tepri" u) := by
  have hI := inv_reach h
  obtain ⟨h1, h2⟩ := hI.own u hu
  have hid : (s.cpu ⟨u - 1, by omega⟩).id + 1 = u := by rw [hI.ids]; show u - 1 + 1 = u; omega
  have hc := hI.cnt _ _ hu (hI.lvl u hu)
  have hge := cpuSum_ge s.cpu (H s.g (s.g "inh" u) (s.g "tepri" u)) ⟨u - 1, by omega⟩
  have : 1 ≤ H s.g (s.g "inh" u) (s.g "tepri" u) (s.cpu ⟨u - 1, by omega⟩) := by
    unfold H; rw [hid]; simp
  omega

/-- **Nothing is counted that nobody lends.** A count that stands
above what was given back has a turnstile behind it: one that lends
that level to that thread, or one in the few instructions in which
its count is ahead of its words. -/
theorem lent_attained (h : Reach prog (init n) s) (t p : Nat) (ht : t ≠ 0) (hp : p < NPRIO)
    (hlt : s.g "back" (t * NPRIO + p) < s.g "lent" (t * NPRIO + p)) :
    ∃ c, 0 < H s.g t p (s.cpu c) := by
  refine Classical.byContradiction fun hno => ?_
  have hz : cpuSum s.cpu (H s.g t p) = 0 := cpuSum_eq_zero (fun c => by
    by_cases hz : H s.g t p (s.cpu c) = 0
    · exact hz
    · exact absurd ⟨c, by omega⟩ hno)
  have := (inv_reach h).cnt t p ht hp
  omega

/-- The highest level (the least number) below `b` at which thread `t`
is lent to, or `b`: with `b` its base priority, its effective
priority. -/
def best (g : Store) (t : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 =>
    if best g t b < b then best g t b
    else if g "back" (t * NPRIO + b) < g "lent" (t * NPRIO + b) then b else b + 1

theorem best_le (g : Store) (t : Nat) : ∀ b, best g t b ≤ b
  | 0 => Nat.le_refl _
  | b + 1 => by
    have := best_le g t b
    simp only [best]; split
    · omega
    · split <;> omega

theorem best_lent (g : Store) (t : Nat) : ∀ b, best g t b < b →
    g "back" (t * NPRIO + best g t b) < g "lent" (t * NPRIO + best g t b)
  | 0 => fun h => by simp [best] at h
  | b + 1 => by
    have ih := best_lent g t b
    simp only [best]; split
    · intro _; exact ih (by assumption)
    · split
      · intro _; assumption
      · intro h; omega

theorem best_min (g : Store) (t : Nat) : ∀ b q, q < b →
    g "back" (t * NPRIO + q) < g "lent" (t * NPRIO + q) → best g t b ≤ q
  | 0 => fun q h => by omega
  | b + 1 => by
    intro q hq hl
    have ih := best_min g t b q
    have hle := best_le g t b
    simp only [best]; split
    · by_cases e : q < b
      · exact ih e hl
      · omega
    · split
      · by_cases e : q < b
        · have := ih e hl; omega
        · omega
      · rename_i hn
        by_cases e : q < b
        · have := ih e hl; omega
        · have : q = b := by omega
          subst this; exact absurd hl hn

/-- **Effective priority.** Computed from a base `b` and the counts,
it is at least the level of every turnstile that lends to the thread,
and at least the base. -/
theorem epri_covers (h : Reach prog (init n) s) (u : Nat) (hu : s.g "inh" u ≠ 0) (b : Nat) :
    best s.g (s.g "inh" u) b ≤ s.g "tepri" u ∧ best s.g (s.g "inh" u) b ≤ b := by
  refine ⟨?_, best_le _ _ _⟩
  by_cases e : s.g "tepri" u < b
  · exact best_min _ _ _ _ e (lent_covers h u hu)
  · have := best_le s.g (s.g "inh" u) b; omega

/-- And it is the base, or a level some turnstile is behind. -/
theorem epri_attained (h : Reach prog (init n) s) (t : Nat) (ht : t ≠ 0) (b : Nat)
    (hb : b ≤ NPRIO) :
    best s.g t b = b ∨ ∃ c, 0 < H s.g t (best s.g t b) (s.cpu c) := by
  by_cases e : best s.g t b < b
  · exact Or.inr (lent_attained h t _ ht (by omega) (best_lent _ _ _ e))
  · have := best_le s.g t b
    exact Or.inl (by omega)

/-! ### Under x86 total store order

Every write in the program is a read-modify-write, so every state
x86-TSO reaches is one of these with its buffers empty. -/

theorem lent_covers_tso {T : SysT n} (h : ReachT prog (initT n) T) (u : Nat)
    (hu : T.toSC.g "inh" u ≠ 0) :
    T.toSC.g "back" (T.toSC.g "inh" u * NPRIO + T.toSC.g "tepri" u) <
      T.toSC.g "lent" (T.toSC.g "inh" u * NPRIO + T.toSC.g "tepri" u) :=
  lent_covers (ReachT_storeFree prog_storeFree h).1 u hu

theorem epri_covers_tso {T : SysT n} (h : ReachT prog (initT n) T) (u : Nat)
    (hu : T.toSC.g "inh" u ≠ 0) (b : Nat) :
    best T.toSC.g (T.toSC.g "inh" u) b ≤ T.toSC.g "tepri" u ∧
      best T.toSC.g (T.toSC.g "inh" u) b ≤ b :=
  epri_covers (ReachT_storeFree prog_storeFree h).1 u hu b

theorem epri_attained_tso {T : SysT n} (h : ReachT prog (initT n) T) (t : Nat) (ht : t ≠ 0)
    (b : Nat) (hb : b ≤ NPRIO) :
    best T.toSC.g t b = b ∨ ∃ c, 0 < H T.toSC.g t (best T.toSC.g t b) (T.toSC.cpu c) :=
  epri_attained (ReachT_storeFree prog_storeFree h).1 t ht b hb

/-- info: 'Concurrency.Lend.lent_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_counts

/-- info: 'Concurrency.Lend.lent_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_covers

/-- info: 'Concurrency.Lend.lent_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_attained

/-- info: 'Concurrency.Lend.epri_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms epri_covers

/-- info: 'Concurrency.Lend.epri_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms epri_attained

/-- info: 'Concurrency.Lend.lent_covers_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_covers_tso

/-- info: 'Concurrency.Lend.epri_covers_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms epri_covers_tso

/-- info: 'Concurrency.Lend.epri_attained_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms epri_attained_tso

end Concurrency.Lend
