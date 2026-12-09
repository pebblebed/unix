-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_waive

/-!
# concurrency/gatelock2_lends.lean

C3 of concurrency/gatelock2_ws.lean, PROVED, for
concurrency/gatelock2.lean's 598 instructions (Linear PEB-1144):

* `lends_bounded : LendsBounded n`. Along any run in which a thread
  takes no step, the other CPUs add to its `lent` counts
  (lend_inherit's adds: 134, 140, 163, 527, 533; 353, 359, 382 in
  the losing release's walk) at most `NCLASS * NPRIO` times, twelve.
  The statement of gatelock2_ws.lean word for word, no hypothesis
  but that the state is reached; locks dying and records recycled
  are among the others' steps.

A new proof: C3 was proved of neither lock before.

THE BOUND IS BY THE MODEL'S THREE LOCKS, NCLASS STANDING FOR NLOCKS,
AND THAT A THREAD IS LENT TO THROUGH AT MOST NCLASS LOCKS IN A
KERNEL WITH MORE LOCKS THAN CLASSES IS NOT PROVED (it would need the
lock order to bound the gates held). What is proved is a room of
`NPRIO` at each lock, and the model has three locks; the three is
`NLOCKS`, which equals `NCLASS` here and is written `NCLASS` in the
statement.

## The argument

THE ROOM AT ONE LOCK (`room s w x`). For thread `w` and lock `x`,
the first of these that applies:

* a lend_inherit of another CPU is past its add for `w` at `x` and
  short of the record saying so (`Fl`; one CPU at most, it holds the
  lock's chain: `fl_unique`): the level it lends, `p`;
* the record of `x` lends to `w`: the level it lends at, `tepri[x]`;
* `w` can still be lent to afresh at `x` (`Lend`: the gate of `x` is
  its own; or it sleeps on `x` past its own return of the loan; or a
  walk of another CPU pinned at `x` read it as the thread to lend
  to; or a release of `x` by another CPU has popped it and not yet
  handed on the gate): `NPRIO`;
* else nothing.

Levels are below `NPRIO` (`room_le`), so three locks' rooms are
twelve at most.

AN ADD LOWERS IT (`add_room`, `room_add`). An add afresh is made
with the record empty by a walk pinned at the lock, or a release
with the thread in hand: the room was `NPRIO`, and is the level
lent after it. An add that betters a loan is made with the record
lending to the thread at level `e` and `p < e` (`raise_lt`: the
test before the add): the room was `e`, and is `p` after it.

NO STEP OF ANOTHER RAISES IT (`room_step`). A level being stored
becomes the record's (`tepEq`). The record's level is written only
by a lend_inherit past its add. The record stops lending to `w` by
a waive (the thread's own return is its own step; a retired lock's
record is empty already), and a waive of `w` by another leaves `w`
nothing to be lent at that lock (`waive_unlend`, on C1's
`waive_at`: the gate is another's, `w` is inside its own acquire or
release and on no queue, and every other way to lend at that lock
would hold the chain the waiving walk holds). And `w` does not
come to be lendable at a lock by another's step: a gate becomes its
own only by a release's hand of it, which had it in hand
(`gate_to`); a walk reads it from the gate or the record
(`pin_step`); a release pops it from the queue it sleeps on
(`pop_on`, `popped`).

THE COUNT (`lends_le`): the adds by others along the run are at most
the three rooms at its start.

## What is not said

Of adds by others only, in a stretch in which the thread takes NO
step; across two such stretches nothing. Of adds, not of calls of
lend_inherit that add nothing. NOT PROVED, and not needed: that
twelve is not reached. On 8 CPUs the most the simulator's
schedules built for it reach is 7 (`sched=lends`, `sched=lends2`),
and the reading is that each add needs another CPU's walk or
release, so `n - 1`; neither is a theorem. C2 (`BacksAcquire`) is
proved in gatelock2_wacq.lean (`backs_acquire`).

## What was run, and when

C3 itself is judged at every step of concurrency/gatelock2_sim.py
(`counts`: C3:; `c3lit` fails on `sched=lends2`). The room was run
BEFORE this proof was written (`c3pot`: P3:, that no step of
another raises a thread's three rooms together and that each add by
another lowers them by one at least; `c3potlit=pin`, the room
without the pinned walk's term, fails on `sched=backs`): on the
schedules `backs`, `backsacq`, `lends`, `lends2`, with threads held
still (`freeze=N`), and WIDELY from the committed simulator
(57b2445), on 8 CPUs: 27,000,000 steps in nine modes
(plain, waives made common, nested, losing releases, thin, waives
with stalls, and three with a thread held still), 189,000,000
judgements of a thread's rooms across another's step, 19,568 adds
by others, the largest sum of three rooms at a start 12; all held.
The proof was written while the last modes of that wide run were
still running, and compiled before they ended; it was not landed
before they had.
ONE DIFFERENCE between the room as first run and `room` here: the
release's thread in hand is `pT` (gatelock2_sleep.lean), which
reads `wk` from 495, where the run's read it from 496; the two
agree, `wk` being `t` at 495. The simulator's room now says 495
and was run again so: its selftest (87 of 87), and 6,000,000
steps on 8 CPUs (nested; nested with a thread held still), 4,407
adds by others, the same figures as the first run's two modes.
`raise_lt` (the level lent is below the level bettered, at 140,
359, 533) is a new clause, judged by the run through P3: at each
such add the room before is the record's level and after it the
level lent. Read against the listing and not run: the pcs of
`addP`, `flP`, `strP`, `inHandP` and of the tables here, which
`decide` checks against the 598 instructions. No sorry, no custom
axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS)

variable {n : Nat} {s : Sys n}

/-! ## The adds, and the two instructions after each -/

/-- lend_inherit's add to a `lent` count: lending afresh (134, 163,
527; 353, 382 in the losing release's walk) or bettering the level
lent (140, 533; 359). -/
abbrev addP (p : Nat) : Prop :=
  p = 134 ∨ p = 140 ∨ p = 163 ∨ p = 353 ∨ p = 359 ∨ p = 382 ∨ p = 527 ∨ p = 533

/-- Past the add and short of the record saying it: the level's
write and the thread's (or, bettering, the old level's giving back). -/
abbrev flP (p : Nat) : Prop :=
  (135 ≤ p ∧ p ≤ 136) ∨ (141 ≤ p ∧ p ≤ 142) ∨ (164 ≤ p ∧ p ≤ 165) ∨ (354 ≤ p ∧ p ≤ 355) ∨
  (360 ≤ p ∧ p ≤ 361) ∨ (383 ≤ p ∧ p ≤ 384) ∨ (528 ≤ p ∧ p ≤ 529) ∨ (534 ≤ p ∧ p ≤ 535)

/-- Straight-line instructions this file steps over: the adds, the
two after each, the waive's clear (152, 371), the unlink's clear of
the `on` word (484). -/
abbrev strP (p : Nat) : Prop :=
  addP p ∨ flP p ∨ p = 152 ∨ p = 371 ∨ p = 484

/-- From the pop's clear of the `on` word to the hand of the gate. -/
abbrev inHandP (p : Nat) : Prop := 485 ≤ p ∧ p ≤ 543

set_option maxRecDepth 100000 in
private theorem tblStr : allPcs progL.1 598 (fun p => !decide (strP p))
    (fun p ins => execOK ins && ins.def? == some "_" &&
      (ins.nextPcs p).all fun q => q == p + 1) = true := by
  decide +kernel

/-- Such an instruction goes to the next and writes no local but
the scratch one. -/
theorem str_step (hr : Reach prog (init n) s) (k : Fin n) (v : Nat) (h : strP (s.cpu k).pc) :
    ((step prog s k v).cpu k).pc = (s.cpu k).pc + 1 ∧
    ∀ y, y ≠ "_" → ((step prog s k v).cpu k).l y = (s.cpu k).l y := by
  have hN := pc_lt_598 hr k
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblStr hN (by simp [h])
  rw [← progL.2] at hi
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ho
  have hcpu : (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
    rw [step_execOK hi ho.1.1]; simp only [upd_same]
  rw [hcpu]
  refine ⟨ho.2 _ (Wait.exec_pc_mem s.g (s.cpu k) v ins), fun y hy => ?_⟩
  exact exec_frame s.g (s.cpu k) v ins y (by rw [ho.1.2]; simpa using fun e => hy e.symm)

set_option maxRecDepth 100000 in
private theorem tblFl : allPcs progL.1 598 (fun p => p == 5)
    (fun p ins => execOK ins &&
      (ins.nextPcs p).all fun q => decide (flP q → flP p ∨ addP p)) = true := by
  decide +kernel

/-- A CPU past an add after its step was so before it, or the step
is the add; with the same thread, record and level. -/
theorem fl_own (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (h : flP ((step prog s k v).cpu k).pc) :
    (flP (s.cpu k).pc ∨ addP (s.cpu k).pc) ∧
    ((step prog s k v).cpu k).l "t" = (s.cpu k).l "t" ∧
    ((step prog s k v).cpu k).l "ts" = (s.cpu k).l "ts" ∧
    ((step prog s k v).cpu k).l "p" = (s.cpu k).l "p" := by
  have hN := pc_lt_598 hr k
  by_cases h5 : (s.cpu k).pc = 5
  · exfalso; revert h; step_simp h5 prog_eq; simp [flP]
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblFl hN (by simp [h5])
  rw [← progL.2] at hi
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
  have hcpu : (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
    rw [step_execOK hi ho.1]; simp only [upd_same]
  have hpre := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu k) v ins) (by rw [← hcpu]; exact h)
  obtain ⟨-, efr⟩ := str_step hr k v (by rcases hpre with a | a <;> simp [strP, a])
  exact ⟨hpre, efr _ (by decide), efr _ (by decide), efr _ (by decide)⟩

set_option maxRecDepth 100000 in
private theorem tblHand : allPcs progL.1 598 (fun p => p == 5)
    (fun p ins => execOK ins && (ins.nextPcs p).all fun q =>
      decide (inHandP q → (484 ≤ p ∧ p ≤ 543) ∧ ins.def? ≠ some "l")) = true := by
  decide +kernel

/-- A release with a thread in hand after its step had it before
it, or the step is the clear of the thread's `on` word (484); at the
same lock. -/
theorem inhand_own (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (h : inHandP ((step prog s k v).cpu k).pc) :
    (484 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 543) ∧
    ((step prog s k v).cpu k).l "l" = (s.cpu k).l "l" := by
  have hN := pc_lt_598 hr k
  by_cases h5 : (s.cpu k).pc = 5
  · exfalso; revert h; step_simp h5 prog_eq; simp [inHandP]
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblHand hN (by simp [h5])
  rw [← progL.2] at hi
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
  have hcpu : (step prog s k v).cpu k = (execInstr s.g (s.cpu k) v ins).2 := by
    rw [step_execOK hi ho.1]; simp only [upd_same]
  obtain ⟨a1, a2⟩ := ho.2 _ (Wait.exec_pc_mem s.g (s.cpu k) v ins) (by rw [← hcpu]; exact h)
  rw [hcpu]
  exact ⟨a1, exec_frame s.g (s.cpu k) v ins _ a2⟩

/-! ## Who writes a count, a level, a gate -/

set_option maxRecDepth 100000 in
private theorem tblLent : allPcs progL.1 598
    (fun p => p == 5 || p == 134 || p == 140 || p == 163 || p == 169 || p == 353 || p == 359 ||
      p == 382 || p == 388 || p == 527 || p == 533 || p == 576)
    (fun _ ins => execOK ins && ins.keepsW "lent") = true := by
  decide +kernel

/-- The level lend_inherit lends at is a level. -/
theorem lend_p_lt (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n)
    (h : addP (s.cpu k).pc ∨ flP (s.cpu k).pc) : (s.cpu k).l "p" < 4 := by
  have hNP : NPRIO = 4 := rfl
  have hpc : (134 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 165) ∨
      (353 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 384) ∨ (527 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 535) := by
    omega
  rcases hpc with h1 | h1 | h1
  · have := ((inv_reach hr).cpu k).pB (by omega); omega
  · have := ((vinv_reach hn hr).scan k).pW (by omega) (Or.inr (Or.inl (by omega))); omega
  · exact ((cnt_reach hn hr).cpu k).pBR (by omega)

/-- **A step that adds to a count of a thread is one of
lend_inherit's adds, for that thread.** -/
theorem lends_pc (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {k : Fin n} {τ : Nat}
    (h : lendsTo τ s k) : addP (s.cpu k).pc ∧ (s.cpu k).l "t" = τ := by
  obtain ⟨p, hp, he⟩ := h
  have hNP : NPRIO = 4 := rfl
  rw [hNP] at hp he
  have hN := pc_lt_598 hr k
  have hnv := ((lcov_reach hn hr).cpu k).never
  by_cases h5 : (s.cpu k).pc = 5
  · exfalso; revert he; step_simp h5 prog_eq; intro he; omega
  by_cases h576 : (s.cpu k).pc = 576
  · exfalso; revert he; step_simp h576 prog_eq
    by_cases e : τ * 4 + p = (s.cpu k).l "self" * 4 + (s.cpu k).l "q" <;>
      simp [Store.set_def, e]
  by_cases hdead : (s.cpu k).pc = 169 ∨ (s.cpu k).pc = 388
  · exact absurd (by omega) hnv
  by_cases ha : addP (s.cpu k).pc
  · refine ⟨ha, ?_⟩
    have hpk := lend_p_lt hn hr k (Or.inl ha)
    by_cases e : (s.cpu k).l "t" * 4 + (s.cpu k).l "p" = τ * 4 + p
    · omega
    · exfalso; revert he
      rcases ha with hq | hq | hq | hq | hq | hq | hq | hq <;>
        (step_simp hq prog_eq
         simp [Store.set_def, show ¬ (τ * 4 + p = (s.cpu k).l "t" * 4 + (s.cpu k).l "p") from
           fun h => e h.symm])
  · exfalso
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblLent hN (by simp [h5, h576]; omega)
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1] at he
    have := congrFun (exec_keepsW ho.2 s.g (s.cpu k) 0) (τ * 4 + p)
    simp only at he
    omega

set_option maxRecDepth 100000 in
private theorem tblTep : allPcs progL.1 598
    (fun p => p == 5 || p == 135 || p == 141 || p == 164 || p == 170 || p == 354 || p == 360 ||
      p == 383 || p == 389 || p == 528 || p == 534)
    (fun _ ins => execOK ins && ins.keepsW "tepri") = true := by
  decide +kernel

/-- A step leaves a record's level, or is lend_inherit's write of
it. -/
theorem tep_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n) (v y : Nat) :
    (step prog s k v).g "tepri" y = s.g "tepri" y ∨
    (((s.cpu k).pc = 135 ∨ (s.cpu k).pc = 141 ∨ (s.cpu k).pc = 164 ∨ (s.cpu k).pc = 354 ∨
      (s.cpu k).pc = 360 ∨ (s.cpu k).pc = 383 ∨ (s.cpu k).pc = 528 ∨ (s.cpu k).pc = 534) ∧
      (s.cpu k).l "ts" = y) := by
  have hN := pc_lt_598 hr k
  have hnv := ((lcov_reach hn hr).cpu k).never
  by_cases h5 : (s.cpu k).pc = 5
  · left; step_simp h5 prog_eq
  by_cases hdead : (s.cpu k).pc = 170 ∨ (s.cpu k).pc = 389
  · exact absurd (by omega) hnv
  by_cases hw : (s.cpu k).pc = 135 ∨ (s.cpu k).pc = 141 ∨ (s.cpu k).pc = 164 ∨
      (s.cpu k).pc = 354 ∨ (s.cpu k).pc = 360 ∨ (s.cpu k).pc = 383 ∨ (s.cpu k).pc = 528 ∨
      (s.cpu k).pc = 534
  · by_cases e : (s.cpu k).l "ts" = y
    · exact Or.inr ⟨hw, e⟩
    · left
      rcases hw with hp | hp | hp | hp | hp | hp | hp | hp <;>
        (step_simp hp prog_eq; simp [Store.set_def, e, Ne.symm e])
  · left
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblTep hN (by simp [h5]; omega)
    rw [← progL.2] at hi
    simp only [Bool.and_eq_true] at ho
    rw [step_execOK hi ho.1]
    exact congrFun (exec_keepsW ho.2 _ _ _) y

/-- lend_inherit's store of its thread. -/
theorem store_fwd (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (h : (s.cpu k).pc = 136 ∨ (s.cpu k).pc = 165 ∨ (s.cpu k).pc = 355 ∨ (s.cpu k).pc = 384 ∨
      (s.cpu k).pc = 529) :
    (step prog s k v).g "inh" ((s.cpu k).l "ts") = (s.cpu k).l "t" := by
  have _ := hr
  rcases h with hp | hp | hp | hp | hp <;> (step_simp hp prog_eq; simp [Store.set_def])

/-- The unlink's clear of the popped thread's `on` word. -/
theorem unlink_on (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (h : (s.cpu k).pc = 484) : (step prog s k v).g "on" ((s.cpu k).l "t") = 0 := by
  have _ := hr
  step_simp h prog_eq; simp [Store.set_def]

/-- A gate that is a thread's after a step was its before, or the
step is that thread's own compare-and-swap, or a release's hand of
the gate to it. -/
theorem gate_to (hr : Reach prog (init n) s) (k : Fin n) (v y : Nat) {τ : Nat} (hτ : τ ≠ 0)
    (h : (step prog s k v).g "gate" y = τ) :
    s.g "gate" y = τ ∨
    (((s.cpu k).pc = 22 ∨ (s.cpu k).pc = 48 ∨ (s.cpu k).pc = 307) ∧ (s.cpu k).l "self" = τ) ∨
    ((s.cpu k).pc = 543 ∧ (s.cpu k).l "l" = y ∧ (s.cpu k).l "t" = τ) := by
  rcases gate_write hr k v y with e | ⟨hpc, hl, hz⟩ | ⟨hpc, hl⟩
  · exact Or.inl (e ▸ h)
  · right; left; refine ⟨hpc, ?_⟩
    subst hl
    revert h
    rcases hpc with hp | hp | hp <;> (step_simp hp prog_eq; simp [Store.set_def, hz])
  · subst hl
    rcases hpc with hp | hp | hp | hp
    · exfalso; revert h; step_simp hp prog_eq; simp [Store.set_def]; omega
    · exfalso; revert h; step_simp hp prog_eq; simp [Store.set_def]; omega
    · right; right; refine ⟨hp, rfl, ?_⟩
      revert h; step_simp hp prog_eq; simp [Store.set_def]
    · exfalso; revert h; step_simp hp prog_eq; simp [Store.set_def]; omega

/-! ## Bettering lowers the level -/

set_option maxRecDepth 100000 in
private theorem tblRz : allPcs progL.1 598 (fun p => p == 5 || p == 139 || p == 358 || p == 532)
    (fun p ins => execOK ins &&
      (ins.nextPcs p).all fun q => !(q == 140 || q == 359 || q == 533)) = true := by
  decide +kernel

/-- At the add that betters a loan the level to lend is below the
level lent: the test before it said so. -/
theorem raise_lt (hr : Reach prog (init n) s) (c : Fin n)
    (h : (s.cpu c).pc = 140 ∨ (s.cpu c).pc = 359 ∨ (s.cpu c).pc = 533) :
    (s.cpu c).l "p" < (s.cpu c).l "e" := by
  induction hr generalizing c with
  | refl => simp [init] at h
  | @next s' k v hr ih =>
    by_cases hck : c = k
    · subst hck
      have hN := pc_lt_598 hr c
      by_cases h5 : (s'.cpu c).pc = 5
      · exfalso; revert h; step_simp h5 prog_eq; simp
      by_cases h139 : (s'.cpu c).pc = 139
      · revert h; step_simp h139 prog_eq
        by_cases hc : (s'.cpu c).l "p" < (s'.cpu c).l "e" <;> simp [hc]
      by_cases h358 : (s'.cpu c).pc = 358
      · revert h; step_simp h358 prog_eq
        by_cases hc : (s'.cpu c).l "p" < (s'.cpu c).l "e" <;> simp [hc]
      by_cases h532 : (s'.cpu c).pc = 532
      · revert h; step_simp h532 prog_eq
        by_cases hc : (s'.cpu c).l "p" < (s'.cpu c).l "e" <;> simp [hc]
      · exfalso
        obtain ⟨ins, hi, ho⟩ := allPcs_get tblRz hN (by simp [h5, h139, h358, h532])
        rw [← progL.2] at hi
        simp only [Bool.and_eq_true, List.all_eq_true] at ho
        have hcpu : (step prog s' c v).cpu c = (execInstr s'.g (s'.cpu c) v ins).2 := by
          rw [step_execOK hi ho.1]; simp only [upd_same]
        have hq := ho.2 _ (Wait.exec_pc_mem s'.g (s'.cpu c) v ins)
        rw [← hcpu] at hq
        simp at hq
        omega
    · rw [step_other k c v hck] at h ⊢
      exact ih c h

/-! ## The room -/

/-- CPU `d`, another than `w`'s, is past an add for thread `w` at
record `x`. -/
def Fl (s : Sys n) (w : Fin n) (x : Nat) (d : Fin n) : Prop :=
  d ≠ w ∧ flP (s.cpu d).pc ∧ (s.cpu d).l "ts" = x ∧ (s.cpu d).l "t" = w.val + 1

/-- Thread `w` can still be lent to afresh at lock `x`: the gate is
its own; it sleeps there, past its own return of the loan; a walk
of another CPU pinned there read it; a release of another CPU has
it in hand. -/
def Lend (s : Sys n) (w : Fin n) (x : Nat) : Prop :=
  s.g "gate" x = w.val + 1 ∨
  (s.g "on" (w.val + 1) = x ∧ 66 ≤ (s.cpu w).pc) ∨
  (∃ d : Fin n, d ≠ w ∧ pinP (s.cpu d).pc ∧ (s.cpu d).l "x" = x ∧ (s.cpu d).l "o" = w.val + 1) ∨
  (∃ r : Fin n, r ≠ w ∧ inHandP (s.cpu r).pc ∧ (s.cpu r).l "l" = x ∧ pT (s.cpu r) = w.val + 1)

open Classical in
/-- **The room left at lock `x` for adds to thread `w`'s counts.**
The level being stored by a lend_inherit past its add; else the
level the record lends at, if it lends to `w`; else `NPRIO` while
`w` can be lent to afresh there; else none. -/
noncomputable def room (s : Sys n) (w : Fin n) (x : Nat) : Nat :=
  if h : ∃ d, Fl s w x d then (s.cpu (Classical.choose h)).l "p"
  else if s.g "inh" x = w.val + 1 then s.g "tepri" x
  else if Lend s w x then NPRIO else 0

theorem fl_holds (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {d : Fin n}
    (h : addP (s.cpu d).pc ∨ flP (s.cpu d).pc) :
    Holds (s.cpu d) (s.g "cls" ((s.cpu d).l "ts") + 1) :=
  ts_holds (inv_reach hr) (claim_reach hn hr) (finv_reach hn hr) (by omega)

/-- One CPU at most is past an add at a record: it holds the lock's
chain. -/
theorem fl_unique (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w d d' : Fin n} {x : Nat}
    (h : Fl s w x d) (h' : Fl s w x d') : d = d' := by
  have h1 := fl_holds hn hr (Or.inr h.2.1)
  have h2 := fl_holds hn hr (Or.inr h'.2.1)
  rw [h.2.2.1] at h1; rw [h'.2.2.1] at h2
  exact chain_exclusive hr d d' _ h1 h2

theorem room_fl (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w d : Fin n} {x : Nat}
    (h : Fl s w x d) : room s w x = (s.cpu d).l "p" := by
  have hex : ∃ d, Fl s w x d := ⟨d, h⟩
  simp only [room, hex, ↓reduceDIte]
  rw [fl_unique hn hr (Classical.choose_spec hex) h]

theorem room_rec {w : Fin n} {x : Nat} (hF : ¬ ∃ d, Fl s w x d)
    (hR : s.g "inh" x = w.val + 1) : room s w x = s.g "tepri" x := by
  simp only [room, hF, hR, ↓reduceDIte, ↓reduceIte]

theorem room_lend {w : Fin n} {x : Nat} (hF : ¬ ∃ d, Fl s w x d)
    (hR : s.g "inh" x ≠ w.val + 1) (hL : Lend s w x) : room s w x = NPRIO := by
  simp only [room, hF, hR, hL, ↓reduceDIte, ↓reduceIte]

theorem room_zero {w : Fin n} {x : Nat} (hF : ¬ ∃ d, Fl s w x d)
    (hR : s.g "inh" x ≠ w.val + 1) (hL : ¬ Lend s w x) : room s w x = 0 := by
  simp only [room, hF, hR, hL, ↓reduceDIte, ↓reduceIte]

/-- A lock's room is a level's at most. -/
theorem room_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (w : Fin n) (x : Nat) :
    room s w x ≤ NPRIO := by
  have hNP : NPRIO = 4 := rfl
  by_cases hF : ∃ d, Fl s w x d
  · obtain ⟨d, hd⟩ := hF
    rw [room_fl hn hr hd]
    have := lend_p_lt hn hr d (Or.inr hd.2.1); omega
  · by_cases hR : s.g "inh" x = w.val + 1
    · rw [room_rec hF hR]; have := (cnt_reach hn hr).tepB x; omega
    · by_cases hL : Lend s w x
      · rw [room_lend hF hR hL]; exact Nat.le_refl _
      · rw [room_zero hF hR hL]; exact Nat.zero_le _

/-- **Before an add to a count of `w` by another, the room at its
record is above the level it lends.** -/
theorem add_room (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w k : Fin n} (hkw : k ≠ w)
    (ha : addP (s.cpu k).pc) (ht : (s.cpu k).l "t" = w.val + 1) :
    (s.cpu k).l "p" + 1 ≤ room s w ((s.cpu k).l "ts") := by
  have hNP : NPRIO = 4 := rfl
  have hF := finv_reach hn hr
  have hV := lcov_reach hn hr
  have hC := cinv_reach hn hr
  have hkh := fl_holds hn hr (Or.inl ha)
  have hpk := lend_p_lt hn hr k (Or.inl ha)
  have hnF : ¬ ∃ d, Fl s w ((s.cpu k).l "ts") d := by
    rintro ⟨d, -, hfl, hts, -⟩
    have hdh := fl_holds hn hr (Or.inr hfl)
    rw [hts] at hdh
    have := chain_exclusive hr d k _ hdh hkh
    subst this; omega
  by_cases hfresh : (s.cpu k).pc = 134 ∨ (s.cpu k).pc = 163 ∨ (s.cpu k).pc = 353 ∨
      (s.cpu k).pc = 382 ∨ (s.cpu k).pc = 527
  · have hnone := (hV.cpu k).none (by omega)
    have hR : s.g "inh" ((s.cpu k).l "ts") ≠ w.val + 1 := by rw [hnone]; omega
    have hL : Lend s w ((s.cpu k).l "ts") := by
      by_cases h527 : (s.cpu k).pc = 527
      · exact Or.inr (Or.inr (Or.inr ⟨k, hkw, by omega, ((hF.cpu k).tsRel (by omega)).symm,
          by simp [pT, h527, ht]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨k, hkw, by omega, ((hF.cpu k).tsX (by omega)).symm,
          by rw [← (hC.cpu k).tO (by omega)]; exact ht⟩))
    rw [room_lend hnF hR hL]; omega
  · have hmine := (hV.cpu k).mine (by omega)
    have he := (hV.cpu k).eRd (by omega)
    have hlt := raise_lt hr k (by omega)
    rw [room_rec hnF (hmine.trans ht), ← he]; omega

/-- **A waive of `w`'s loan by another leaves `w` nothing to be lent
at that lock.** -/
theorem waive_unlend (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w k : Fin n}
    (hp : (s.cpu k).pc = 153 ∨ (s.cpu k).pc = 372) (hi : (s.cpu k).l "i" = w.val + 1) :
    ¬ Lend s w ((s.cpu k).l "x") := by
  have hI := inv_reach hr
  have hK := claim_reach hn hr
  obtain ⟨-, hwin, -, hko⟩ := waive_at hn hr hp hi
  have hg := (xinv_reach hn hr).wv k (by unfold wvW; omega)
  have hkh := pin_holds hI hK (c := k) (by omega)
  have hxB := (hI.cpu k).xB (by omega)
  rintro (h | ⟨hon, hpc⟩ | ⟨d, -, hdp, hdx, hdo⟩ | ⟨r, -, hrp, hrl, -⟩)
  · rw [hg] at h; exact hko h
  · rcases win_nopop hn hr hwin with h0 | h65
    · omega
    · omega
  · have hdh := pin_holds hI hK hdp
    rw [hdx] at hdh
    have := chain_exclusive hr d k _ hdh hkh
    subst this; exact hko hdo
  · have hrh := relHolds hI (c := r) (by unfold relP; omega)
    rw [hrl] at hrh
    have := chain_exclusive hr r k _ hrh hkh
    subst this; omega

/-- **No step of another CPU raises the room of `w` at a lock.** -/
theorem room_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w k : Fin n} (hkw : k ≠ w)
    (v : Nat) {x : Nat} (hx : x ≠ 0) : room (step prog s k v) w x ≤ room s w x := by
  have hr' := hr.next k v
  have hI := inv_reach hr
  have hF := finv_reach hn hr
  have hV := lcov_reach hn hr
  have hC := cinv_reach hn hr
  have hwk : w ≠ k := fun e => hkw e.symm
  have hoth : ∀ d : Fin n, d ≠ k → (Fl (step prog s k v) w x d ↔ Fl s w x d) := fun d hdk => by
    unfold Fl; rw [step_other k d v hdk]
  by_cases hF' : ∃ d, Fl (step prog s k v) w x d
  · obtain ⟨d, hd⟩ := hF'
    rw [room_fl hn hr' hd]
    by_cases hdk : d = k
    · subst hdk
      obtain ⟨hpre, et, ets, ep⟩ := fl_own hr d v hd.2.1
      have hts : (s.cpu d).l "ts" = x := ets.symm.trans hd.2.2.1
      have htt : (s.cpu d).l "t" = w.val + 1 := et.symm.trans hd.2.2.2
      rw [ep]
      rcases hpre with hfl | hadd
      · rw [room_fl hn hr ⟨hd.1, hfl, hts, htt⟩]; exact Nat.le_refl _
      · have := add_room hn hr hd.1 hadd htt
        rw [hts] at this; omega
    · rw [room_fl hn hr ((hoth d hdk).1 hd), step_other k d v hdk]; exact Nat.le_refl _
  · have hnk : ¬ Fl (step prog s k v) w x k := fun h => hF' ⟨k, h⟩
    -- A CPU past an add before the step is `k`, at the second of the
    -- two instructions.
    have hpre : ∀ d, Fl s w x d → d = k ∧ ((s.cpu k).pc = 136 ∨ (s.cpu k).pc = 142 ∨
        (s.cpu k).pc = 165 ∨ (s.cpu k).pc = 355 ∨ (s.cpu k).pc = 361 ∨ (s.cpu k).pc = 384 ∨
        (s.cpu k).pc = 529 ∨ (s.cpu k).pc = 535) := fun d hd => by
      by_cases hdk : d = k
      · subst hdk
        refine ⟨rfl, ?_⟩
        apply Classical.byContradiction
        intro h2
        obtain ⟨epc, efr⟩ := str_step hr d v (Or.inr (Or.inl hd.2.1))
        have hfl := hd.2.1
        exact hnk ⟨hd.1, by rw [epc]; omega, by rw [efr _ (by decide)]; exact hd.2.2.1,
          by rw [efr _ (by decide)]; exact hd.2.2.2⟩
      · exact absurd ⟨d, (hoth d hdk).2 hd⟩ hF'
    by_cases hR' : (step prog s k v).g "inh" x = w.val + 1
    · rw [room_rec hF' hR']
      by_cases hFs : ∃ d, Fl s w x d
      · obtain ⟨d, hd⟩ := hFs
        obtain ⟨rfl, h2⟩ := hpre d hd
        rw [room_fl hn hr hd]
        have hte := (hV.cpu d).tepEq (by omega)
        rw [hd.2.2.1] at hte
        rcases tep_step hn hr d v x with e | ⟨hpc, -⟩
        · rw [e, hte]; exact Nat.le_refl _
        · omega
      · by_cases hR : s.g "inh" x = w.val + 1
        · rw [room_rec hFs hR]
          rcases tep_step hn hr k v x with e | ⟨hpc, hts⟩
          · rw [e]; exact Nat.le_refl _
          · exfalso
            by_cases hb : (s.cpu k).pc = 141 ∨ (s.cpu k).pc = 360 ∨ (s.cpu k).pc = 534
            · have hm := (hV.cpu k).mine (by omega)
              rw [hts, hR] at hm
              exact hFs ⟨k, hkw, by omega, hts, hm.symm⟩
            · have hno := (hV.cpu k).none (by omega)
              rw [hts, hR] at hno; omega
        · exfalso
          rcases inh_step hn hr k v x with e | ⟨-, -, hz⟩ | ⟨hpc, hts, hv⟩
          · exact hR (e ▸ hR')
          · omega
          · exact hFs ⟨k, hkw, by omega, hts, by rw [← hv]; exact hR'⟩
    · by_cases hL' : Lend (step prog s k v) w x
      · have hFs : ¬ ∃ d, Fl s w x d := by
          rintro ⟨d, hd⟩
          obtain ⟨rfl, h2⟩ := hpre d hd
          by_cases hst : (s.cpu d).pc = 136 ∨ (s.cpu d).pc = 165 ∨ (s.cpu d).pc = 355 ∨
              (s.cpu d).pc = 384 ∨ (s.cpu d).pc = 529
          · have := store_fwd hr d v hst
            rw [hd.2.2.1, hd.2.2.2] at this
            exact hR' this
          · have hm := (hV.cpu d).mine (by omega)
            rw [hd.2.2.1, hd.2.2.2] at hm
            rcases inh_step hn hr d v x with e | ⟨hpc, -⟩ | ⟨hpc, -⟩
            · exact hR' (e.trans hm)
            · omega
            · omega
        have hR : s.g "inh" x ≠ w.val + 1 := by
          intro hR
          rcases inh_step hn hr k v x with e | ⟨hpc, hts, hz⟩ | ⟨hpc, hts, hv⟩
          · exact hR' (e.trans hR)
          · by_cases hown : (s.cpu k).pc = 65 ∨ (s.cpu k).pc = 303
            · have h1 := (hV.cpu k).iRd (by omega)
              have h2 := (hV.cpu k).iMine (by omega)
              have h3 := (hC.cpu k).tSelf (by omega)
              rw [hts, hR] at h1; rw [hI.ids k] at h3
              exact hkw (Fin.ext (by omega))
            · obtain ⟨epc, efr⟩ := str_step hr k v (by omega)
              have h1 := (hV.cpu k).iRd (by omega)
              have h2 := (hF.cpu k).tsX (by omega)
              have hun := waive_unlend hn hr' (w := w) (k := k) (by rw [epc]; omega)
                (by rw [efr _ (by decide), h1, hts, hR])
              rw [efr _ (by decide), ← h2, hts] at hun
              exact hun hL'
          · have hno := (hV.cpu k).none (by omega)
            rw [hts, hR] at hno; omega
        have hL : Lend s w x := by
          rcases hL' with hg | ⟨hon, hpc⟩ | ⟨d, hdw, hdp, hdx, hdo⟩ | ⟨r, hrw, hrp, hrl, hrt⟩
          · rcases gate_to hr k v x (by omega) hg with e | ⟨hpc, hs⟩ | ⟨hpc, hl, ht⟩
            · exact Or.inl e
            · exfalso
              have : (s.cpu k).l "self" = k.val + 1 := by
                rw [← hI.ids k]
                rcases hpc with h | h | h
                · exact (hI.cpu k).selfId (by omega)
                · exact (hI.cpu k).selfId (by omega)
                · exact (hI.cpu k).selfOff (by omega)
              exact hkw (Fin.ext (by omega))
            · exact Or.inr (Or.inr (Or.inr ⟨k, hkw, by omega, hl, by simp [pT, hpc, ht]⟩))
          · rw [step_other k w v hwk] at hpc
            refine Or.inr (Or.inl ⟨?_, hpc⟩)
            rw [← hon]; symm
            refine on_step hr k v (w.val + 1) ?_ ?_
            · rintro ⟨h56, hs⟩
              have := (hI.cpu k).selfId (by omega)
              rw [hI.ids k, hs] at this
              exact hkw (Fin.ext (by omega))
            · rintro ⟨h484, ht⟩
              have := unlink_on hr k v h484
              rw [ht, hon] at this; exact hx this
          · by_cases hdk : d = k
            · subst hdk
              rcases pin_step hr d v hdp with ⟨hp0, ex, eo⟩ | ⟨-, ex, eo⟩ | ⟨-, ex, eo⟩
              · rw [ex] at hdx; rw [eo] at hdo
                exact Or.inr (Or.inr (Or.inl ⟨d, hdw, hp0, hdx, hdo⟩))
              · rw [ex] at hdx; rw [eo, hdx] at hdo
                exact Or.inl hdo
              · rw [ex] at hdx; rw [eo, hdx] at hdo
                exact absurd hdo hR
            · rw [step_other k d v hdk] at hdp hdx hdo
              exact Or.inr (Or.inr (Or.inl ⟨d, hdw, hdp, hdx, hdo⟩))
          · by_cases hrk : r = k
            · subst hrk
              obtain ⟨hpre', el⟩ := inhand_own hr r v hrp
              rw [el] at hrl
              have hpop : popP (s.cpu r).pc := by omega
              rcases pop_own hn hr r v (by omega) with ⟨-, e⟩ | ⟨h477, -⟩
              · rw [e] at hrt
                by_cases h484 : (s.cpu r).pc = 484
                · have hpt : pT (s.cpu r) = (s.cpu r).l "t" := by simp [pT, h484]
                  have hon := pop_on hn hr r (by omega)
                  rw [← hpt, hrt, hrl] at hon
                  obtain ⟨j, ej, hjp, -⟩ := popped hn hr r hpop
                  have hjw : j = w := Fin.ext (by have := ej.trans hrt; omega)
                  subst hjw
                  exact Or.inr (Or.inl ⟨hon, by omega⟩)
                · exact Or.inr (Or.inr (Or.inr ⟨r, hrw, by omega, hrl, hrt⟩))
              · omega
            · rw [step_other k r v hrk] at hrp hrl hrt
              exact Or.inr (Or.inr (Or.inr ⟨r, hrw, hrp, hrl, hrt⟩))
        rw [room_lend hF' hR' hL', room_lend hFs hR hL]; exact Nat.le_refl _
      · rw [room_zero hF' hR' hL']; exact Nat.zero_le _

/-- **An add to a count of `w` by another lowers the room at its
record.** -/
theorem room_add (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {w k : Fin n} (hkw : k ≠ w)
    (v : Nat) (ha : addP (s.cpu k).pc) (ht : (s.cpu k).l "t" = w.val + 1) :
    room (step prog s k v) w ((s.cpu k).l "ts") + 1 ≤ room s w ((s.cpu k).l "ts") := by
  obtain ⟨epc, efr⟩ := str_step hr k v (Or.inl ha)
  have hfl : Fl (step prog s k v) w ((s.cpu k).l "ts") k :=
    ⟨hkw, by rw [epc]; omega, efr _ (by decide), by rw [efr _ (by decide)]; exact ht⟩
  rw [room_fl hn (hr.next k v) hfl, efr _ (by decide)]
  exact add_room hn hr hkw ha ht

/-- The record of an add is a lock's. -/
theorem add_ts (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) (k : Fin n)
    (ha : addP (s.cpu k).pc) : 1 ≤ (s.cpu k).l "ts" ∧ (s.cpu k).l "ts" ≤ NLOCKS := by
  have hI := inv_reach hr
  have hF := finv_reach hn hr
  by_cases hrel : (s.cpu k).pc = 527 ∨ (s.cpu k).pc = 533
  · obtain ⟨j, -, hjp, hjl, -⟩ := popped hn hr k (by omega)
    rw [(hF.cpu k).tsRel (by omega), ← hjl]
    exact (hI.cpu j).lRange (by omega)
  · rw [(hF.cpu k).tsX (by omega)]
    exact (hI.cpu k).xB (by omega)

/-! ## C3 -/

/-- The room of a thread: its three locks' together. -/
noncomputable def Room (s : Sys n) (w : Fin n) : Nat := room s w 1 + room s w 2 + room s w 3

theorem lends_le {w : Fin n} : ∀ {σ : Trace n} {s : Sys n} {c : Nat},
    n ≤ MAX_CPUS → Reach prog (init n) s → (∀ e ∈ σ, e.1 ≠ w) →
    Awaited prog (fun _ => True) (lendsTo (w.val + 1)) s σ c → c ≤ Room s w := by
  intro σ s c hn hr hσ ha
  induction ha with
  | nil => exact Nat.zero_le _
  | @hit s k v σ c _ hA _ ih =>
    have hkw : k ≠ w := hσ (k, v) (by simp)
    have := ih (hr.next k v) (fun e he => hσ e (by simp [he]))
    obtain ⟨hadd, ht⟩ := lends_pc hn hr hA
    have hts := add_ts hn hr k hadd
    have hNL : NLOCKS = 3 := rfl
    have h1 := room_step hn hr hkw v (x := 1) (by omega)
    have h2 := room_step hn hr hkw v (x := 2) (by omega)
    have h3 := room_step hn hr hkw v (x := 3) (by omega)
    have hlow := room_add hn hr hkw v hadd ht
    unfold Room at this ⊢
    have hc : (s.cpu k).l "ts" = 1 ∨ (s.cpu k).l "ts" = 2 ∨ (s.cpu k).l "ts" = 3 := by omega
    rcases hc with e | e | e <;> rw [e] at hlow <;> omega
  | @miss s k v σ c _ _ _ ih =>
    have hkw : k ≠ w := hσ (k, v) (by simp)
    have := ih (hr.next k v) (fun e he => hσ e (by simp [he]))
    have h1 := room_step hn hr hkw v (x := 1) (by omega)
    have h2 := room_step hn hr hkw v (x := 2) (by omega)
    have h3 := room_step hn hr hkw v (x := 3) (by omega)
    unfold Room at this ⊢
    omega

/-- **C3. Adds to a thread's `lent` counts by others while it takes
no step are at most `NCLASS * NPRIO`** (`LendsBounded` of
concurrency/gatelock2_ws.lean, word for word). -/
theorem lends_bounded (n : Nat) : LendsBounded n := by
  intro hn8 s hr w σ c hσ ha
  have hn : n ≤ MAX_CPUS := by unfold MAX_CPUS; unfold WS_MAX_CPUS at hn8; exact hn8
  have := lends_le hn hr hσ ha
  have h1 := room_le hn hr w 1
  have h2 := room_le hn hr w 2
  have h3 := room_le hn hr w 3
  have hNP : NPRIO = 4 := rfl
  have hNC : NCLASS = 3 := rfl
  unfold Room at this
  rw [hNP, hNC]; omega

/-- info: 'Concurrency.GateLock2.lends_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_bounded

end Concurrency.GateLock2
