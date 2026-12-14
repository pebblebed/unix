-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_live
import scheduler.whole4_checked

/-!
# scheduler/whole4_pass.lean

The whole checked pass (PLAN.md, G8p, Part 2, landing L1, the depth
assertion after it, and PEB-1129's constant-time class lookup):
SCHED_MAX of the program the kernel runs, with the permanent lock-order
checker's wrappers inside the masked pass and inside the work of every
holder it waits behind.

scheduler/whole4_live.lean bounds a pass for any `Costs`. This module
binds them to concurrency/lockorder_cost.lean's counts of the
checker's returning C paths (`CHECKED`), says what a step of the pass
may be charged by the witnesses scheduler/whole4_checked.lean uses
for one queue operation (`PassExtra`), and concludes
`checked_pass_bounded`: along any execution from the pass's entry,
the awaited steps of the model and the checker's source steps
attached to them come to at most

    SCHED_MAX_C n = DRAIN_BATCH * (60 + 93 n) + 472 + 558 n

(`sched_max_c_eq`), 9 616 at four CPUs (`sched_max_c_four`); 447
and 9 591 before the pick limited by level (Linear PEB-726), whose
limit is LIMIT_MAX, 25 steps of the model outside every lock. The
model's own steps are 4 908 of that (`whole4_live.lean`'s
`SCHED_MAX 4`); the rest is the checker: 22 acquires' admissions at
54 each, and a record and a drop, 40, in every tenure counted.

## What is charged, and where

* The admission (`admit`): the wrapper's constant-time class lookup,
  its order check against the CPU's record and its way to the ticket
  (lockorder_cost.lean, `admissionCost`, at most `ADMISSION_RQ` = 54
  by `admission_le_rq`), at the caller's own `preempt_disable` of an
  acquire. Only the pass's own acquires are charged: a holder ahead made
  its admission before it had a ticket, when nobody waited on it. The
  order check makes a trip a core lock the CPU holds. That it holds at
  most one where it takes a run-queue-class lock is not assumed:
  core_check panics otherwise (lockorder.c, RQ_UNDER; the owner,
  2026-11-27), and a returning admission's witness carries the test
  passed (`Admission.gate`). The bound is of a kernel that has not
  panicked.
* The record (`record`): at the step that enters a lock section, of
  the pass's CPU or of the holder it waits on (`recordPath`, 22).
* The drop (`release`): at the step that advances a queue's owner
  word, the returning `core_drop` before it, of a run-queue lock, the
  newest held (lockorder_held.lean; `queue_drop_le`, 18).
* The serve (`serve`): the finish's `corelock_serve(SQ_LOCK(lk))` on
  the blocked path (scheduler/loop.c) is `__wrap_corelock_serve`,
  which panics unless the lock is the one core lock the CPU holds and
  empties the record: no search, no copy (`servePath`, 13). This
  program has the serve as one `prim` step (294). It is not in the
  figure: the blocked arm of the finish, 11 steps and the serve, is
  shorter than the yielding arm's enqueue with its admission
  (`Costs.OK.serve`).

The admission's count includes the wrapper's own `preempt_disable`
and the ticket's fetch, which the model also has as steps of the real
acquire, so those two are counted twice; the bound is of more than
the text has, by 2 an acquire.

Trusted, as for one operation (arch/x86_64/INVARIANTS.md): that the
returning C paths of concurrency/lockorder.c have the operations
lockorder_cost.lean writes; that a `PassExtra` is what the wrapper
did at that step.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

namespace Scheduler.Whole4
open Model Concurrency.LockOrder

variable {n : Nat} {s : Sys n}

/-- The kernel's costs: a tenure of the loop's own, and the
checker's four returning paths. -/
def CHECKED : Costs :=
  { core := Whole3.CORE, adm := ADMISSION_RQ, record := recordPath.length,
    drop := QUEUE_DROP_MAX, serve := servePath.length }

theorem checked_ok : CHECKED.OK := ⟨Nat.le_refl _, by decide⟩

/-- **SCHED_MAX of the running text.** -/
def SCHED_MAX_C (n : Nat) : Nat := SCHED_MAX_OF CHECKED n

theorem sched_max_c_eq (n : Nat) (hn : 0 < n) :
    SCHED_MAX_C n = DB * (60 + 93 * n) + 472 + 558 * n := by
  have e : (n - 1) * 93 + 93 = n * 93 := by
    have : n = (n - 1) + 1 := by omega
    rw [this, Nat.succ_mul]; simp
  have h1 : ADMISSION_RQ = 54 := by decide
  have h2 : recordPath.length = 22 := by decide
  have h3 : QUEUE_DROP_MAX = 18 := by decide
  have hTB : TB CHECKED n = 60 + 93 * n := by
    simp only [TB, LKE, WAIT, Costs.tenure, CHECKED, Whole3.CORE, h1, h2, h3]; omega
  have hB : B157 CHECKED n = 436 + 558 * n := by
    simp only [B157, B207, RB, FIN0, LKE, LKP, WAIT, Costs.tenure, CHECKED, Whole3.CORE, h1,
      h2, h3]; omega
  unfold SCHED_MAX_C SCHED_MAX_OF B142
  rw [hTB, hB]
  have hL : LIMIT_MAX = 25 := by decide
  omega

theorem sched_max_c_four : SCHED_MAX_C 4 = 9616 := by decide

/-- What the same pass would be charged were nothing known of what
the CPU holds at an acquire, a trip for every entry of a full record:
the figure before the checker asserted RQ_UNDER, for comparison. -/
theorem sched_max_unasserted_four :
    SCHED_MAX_OF { CHECKED with adm := ADMISSION_MAX + rqGate.length } 4 = 13576 := by
  decide

/-- The model's own steps at four CPUs, for comparison (without the
checker's wrappers). -/
theorem sched_max_four : SCHED_MAX 4 = 4908 := by decide

/-! ## What a step is charged -/

/-- The checker's work at one step of an execution, by the witnesses
of its C paths: none; an admission at an acquire's entry; the record
at the step into a section; a run-queue lock's drop at the step that
advances an owner word; the wrapped serve at the finish's serve. -/
inductive PassExtra (s : Sys n) (k : Fin n) (v : Nat) : Nat → Prop where
  | none : PassExtra s k v 0
  | admit {q : Fin (2 * Loop.MAXCPUS)} (entry : AcquireEntry (s.cpu k) q) (a : Admission q) :
      PassExtra s k v (admissionCost a.tests a.leaves)
  | record (out : ¬ inSec (s.cpu k).pc) (into : inSec ((step prog s k v).cpu k).pc) :
      PassExtra s k v recordPath.length
  | release {q p m : Nat}
      (advance : (step prog s k v).g "lk_owner" q = s.g "lk_owner" q + 1)
      (drop : QueueDropPrefix p m) : PassExtra s k v (dropCost p m)
  | serve (here : (s.cpu k).pc = 294) : PassExtra s k v servePath.length

private def polls : List Nat := [28, 231, 43, 103, 171, 255]

private theorem into_tbl : allPcs prog 299 (fun p => decide (inSec p) || polls.contains p)
    (fun p i => i.plain && (i.succs p).all (fun q => !decide (inSec q))) = true := by
  decide +kernel

/-- A section is entered by the poll's branch that finds the ticket
served, and by nothing else: of any state whose saved contexts
resume at the entry, so of the loop's states with lenders beside it
too (scheduler/whole4_jf.lean, `jsaved`). -/
theorem record_edge_of (hsv : SavedAt s) (k : Fin n) (v : Nat)
    (out : ¬ inSec (s.cpu k).pc) (into : inSec ((step prog s k v).cpu k).pc) :
    (((s.cpu k).pc = 43 ∨ (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 255) ∧
        (s.cpu k).l "es" = (s.cpu k).l "ek") ∨
      ((s.cpu k).pc = 171 ∧ (s.cpu k).l "ps" = (s.cpu k).l "pk") := by
  by_cases hlt : (s.cpu k).pc < 299
  · by_cases hp : polls.contains (s.cpu k).pc = true
    · simp only [polls, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp | hp | hp | hp
      · exfalso; revert into
        step_simp hp prog_eq with [progL]
        simp [inSec, upd_same]
      · exfalso; revert into
        step_simp hp prog_eq with [progL]
        simp only [upd_same, upd_apply]
        intro hb
        split at hb
        · simp [inSec, ENTRY] at hb
        · rcases hsv ((s.cpu k).l "next") with e | e <;> rw [e] at hb <;>
            simp [inSec, ENTRY] at hb
      · by_cases he : (s.cpu k).l "es" = (s.cpu k).l "ek"
        · exact Or.inl ⟨Or.inl hp, he⟩
        · exfalso; revert into
          step_simp hp prog_eq with [progL]
          simp [inSec, upd_same, he]
      · by_cases he : (s.cpu k).l "es" = (s.cpu k).l "ek"
        · exact Or.inl ⟨Or.inr (Or.inl hp), he⟩
        · exfalso; revert into
          step_simp hp prog_eq with [progL]
          simp [inSec, upd_same, he]
      · by_cases he : (s.cpu k).l "ps" = (s.cpu k).l "pk"
        · exact Or.inr ⟨hp, he⟩
        · exfalso; revert into
          step_simp hp prog_eq with [progL]
          simp [inSec, upd_same, he]
      · by_cases he : (s.cpu k).l "es" = (s.cpu k).l "ek"
        · exact Or.inl ⟨Or.inr (Or.inr hp), he⟩
        · exfalso; revert into
          step_simp hp prog_eq with [progL]
          simp [inSec, upd_same, he]
    · have hp' : polls.contains (s.cpu k).pc = false := by simpa using hp
      obtain ⟨i, hi, chk⟩ := allPcs_get into_tbl hlt (by
        show (decide (inSec (s.cpu k).pc) || polls.contains (s.cpu k).pc) = false
        rw [hp', decide_eq_false out]; rfl)
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        at chk
      exact absurd into (chk.2 _ (step_pc_succs (v := v) hi chk.1))
  · have off : prog[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [step_none off] at into
    exact absurd into out

theorem record_edge (hr : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (out : ¬ inSec (s.cpu k).pc) (into : inSec ((step prog s k v).cpu k).pc) :
    (((s.cpu k).pc = 43 ∨ (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 255) ∧
        (s.cpu k).l "es" = (s.cpu k).l "ek") ∨
      ((s.cpu k).pc = 171 ∧ (s.cpu k).l "ps" = (s.cpu k).l "pk") :=
  record_edge_of (saved_reach hr) k v out into

/-- What the witnesses allow is within what the ranking charges, of
any state whose saved contexts resume at the entry. -/
theorem extra_le_charge_of (hsv : SavedAt s) {k : Fin n} {v x : Nat}
    (h : PassExtra s k v x) : x ≤ charge CHECKED (s.cpu k) := by
  cases h with
  | none => exact Nat.zero_le _
  | admit entry a =>
    have hp : (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 168 ∨ (s.cpu k).pc = 252 := by
      rcases entry with ⟨h | h | h, -⟩ | ⟨h, -⟩ <;> omega
    unfold charge
    rw [ite_eq_left hp]
    exact admission_le_rq a.lookup a.checks a.gate
  | record out into =>
    have hc := charge_poll (K := CHECKED) (c := s.cpu k)
    rcases record_edge_of hsv k v out into with ⟨hp, he⟩ | ⟨hp, he⟩
    · rw [hc (by unfold inTenure; omega) out, ite_eq_left (Or.inl ⟨hp, he⟩)]
      exact Nat.le_refl _
    · rw [hc (by unfold inTenure; omega) out, ite_eq_left (Or.inr ⟨hp, he⟩)]
      exact Nat.le_refl _
  | @release q p m advance drop =>
    have hp : (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 133 ∨ (s.cpu k).pc = 197 ∨ (s.cpu k).pc = 285 := by
      apply Classical.byContradiction
      intro hne
      have := owner_keep (s := s) k v q (by omega)
      omega
    unfold charge
    rw [ite_eq_right (by omega), ite_eq_left hp]
    exact queue_drop_le drop
  | serve here =>
    unfold charge
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left here]
    exact Nat.le_refl _

/-- What the witnesses allow is within what the ranking charges. -/
theorem extra_le_charge (hr : Reach prog (init n) s) {k : Fin n} {v x : Nat}
    (h : PassExtra s k v x) : x ≤ charge CHECKED (s.cpu k) :=
  extra_le_charge_of (saved_reach hr) h

/-! ## The checked pass -/

/-- A checked trace of a pass. A hit counts the model's instruction
once (`base`) and what the checker did at it (`extra`); the work
counted may be a slice of the attached block, so the bound also
covers a trace that ends inside one. -/
inductive CheckedPass (d : Fin n) : Sys n → Trace n → Nat → Nat → Prop where
  | nil (s : Sys n) : CheckedPass d s [] 0 0
  | hit {s : Sys n} {k : Fin n} {v : Nat} {σ : Trace n} {base extra full charged : Nat} :
      InSched d s → Aw d s k → PassExtra s k v full → charged ≤ full →
      CheckedPass d (step prog s k v) σ base extra →
      CheckedPass d s ((k, v) :: σ) (base + 1) (extra + charged)
  | miss {s : Sys n} {k : Fin n} {v : Nat} {σ : Trace n} {base extra : Nat} :
      InSched d s → ¬ Aw d s k → CheckedPass d (step prog s k v) σ base extra →
      CheckedPass d s ((k, v) :: σ) base extra

theorem CheckedPass.charged {d : Fin n} {σ : Trace n} {base extra : Nat}
    (hr : Reach prog (init n) s) (h : CheckedPass d s σ base extra) :
    ∃ c, Charged CHECKED (InSched d) (Aw d) s σ c ∧ base + extra ≤ c := by
  induction h with
  | nil s => exact ⟨0, .nil s, Nat.le_refl _⟩
  | @hit s k v σ base extra full charged hP hA hx hle _ ih =>
    obtain ⟨c, hc, hb⟩ := ih (hr.next k v)
    have := extra_le_charge hr hx
    exact ⟨_, .hit hP hA hc, by omega⟩
  | @miss s k v σ base extra hP hA _ ih =>
    obtain ⟨c, hc, hb⟩ := ih (hr.next k v)
    exact ⟨c, .miss hP hA hc, hb⟩

/-- **The whole checked pass.** On at most NCPU CPUs, from the pass's
entry (the remainder's exchange at 83), along any execution: the
steps of the CPU awaited (the CPU itself; the holder of the ticket
being served while it waits at a queue's lock; the pusher of a thread
whose link it reads as PENDING) and the lock-order checker's source
steps at them (an admission at each of the pass's own acquires; a
record and a drop in its own tenures and in every tenure it waits
behind; the wrapped serve at the finish's) come to at most
`SCHED_MAX_C n`. Nothing is assumed of what the CPU holds: where the
count needs it shallow the checker panics otherwise, and the
witnesses are of its returning paths. -/
theorem checked_pass_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 83) {σ : Trace n} {base extra : Nat}
    (h : CheckedPass d s σ base extra) : base + extra ≤ SCHED_MAX_C n := by
  obtain ⟨c, hc, hb⟩ := h.charged hr
  exact Nat.le_trans hb (pass_bounded checked_ok hn d hr hp hc)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole4.checked_pass_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked_pass_bounded

end Scheduler.Whole4
