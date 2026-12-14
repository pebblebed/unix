-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_pass
import scheduler.whole4_jl
import scheduler.whole4_jw

/-!
# scheduler/whole4_jh.lean

THE KERNEL'S FIGURES WITH LENDERS BESIDE THE LOOP (Linear PEB-1165).
scheduler/whole4_jl.lean and whole4_jw.lean bound a pass, an enqueue
outside one and a lender's call for any `Costs` whose `core` is at
least a lender's tenure. scheduler/whole4_pass.lean binds the loop
alone to the lock-order checker's counted C paths (`CHECKED`,
`checked_pass_bounded`). This module does the same for the loop with
lenders: the kernel's costs, the three bounds as theorems of those
costs with the checker's steps witnessed and not assumed, and their
figures.

## The costs

* `CHECKED_L`: `CHECKED` with a tenure's `core` the lender's,
  LENDER_TENURE_MAX = 69, where the loop's own longest is CORE = 53.
  That part of the growth is real: a requeue's section under the
  queue's lock is longer than any of the loop's.
* `LEND_K`: `CHECKED_L` with the admission ADMISSION_MAX, for a
  lender's own call. A lender takes the queue's lock over as many as
  RQ_UNDER_LENT = 2 sleep-queue locks, and its admission is within
  ADMISSION_MAX and not within ADMISSION_RQ
  (concurrency/lockorder_cost.lean, `admission_lent_le`). A pass
  never waits on a lender's admission (a lender it waits on holds
  the ticket being served, so is past it), so the pass's and the
  enqueue's costs keep ADMISSION_RQ.

## The bounds

    SCHED_MAX_CL n m  = SCHED_MAX_OF CHECKED_L (n + m)
                      = DRAIN_BATCH * (44 + 109 N) + 376 + 654 N,
                        N = n + m           (`sched_max_cl_eq`)
    WORK_CL n m       = WORK_OF CHECKED_L (n + m)
    LEND_CALL_MAX_C n m = LEND_CALL_MAX_OF LEND_K (n + m)

At four CPUs and four lenders: 20 264, 906 and 1 126
(`sched_max_cl_44`, `work_cl_44`, `lend_call_max_c_44`), where the
loop alone has 9 616 and 422.

## The over-count

Every lender is one more party at every lock. The kernel's CPU is in
its pass or lending and never both, so read at m = n the bounds count
each CPU twice: SOUND, AND ABOUT TWICE what a system with one party a
CPU would give (the owner, 2026-12-14: taken as it is). That system
is a different joined system and is not built (Linear PEB-1188).

## What is charged, and the witnesses

As whole4_pass.lean's `PassExtra` for a CPU of the loop, by the same
witnesses, of a state the joined system reaches
(`extra_le_charge_of`, by whole4_jf.lean's `jsaved`). For a lender
(`LenderExtra`), by where its listing has the checked primitive's
calls (scheduler/runqueue3.c, sched_requeue_lent: one
corelock_acquire, three corelock_release):

* the admission at its fetch (81), a returning admission over at
  most RQ_UNDER_LENT held locks;
* the record at the poll that finds its ticket served (83);
* the drop at a release (89, 108, 143), of a run-queue lock, the
  newest held.

A lender's witness is placed by its pc, as `lcharge` is: that those
are the pcs at which the wrapper runs is the listing's, read. A
CPU's record and drop are placed by what the step does, as in
whole4_pass.lean.

`JChecked` is whole4_pass.lean's `CheckedPass` of the joined system,
for any stretch and any awaited set; `joint_checked_pass_bounded`,
`joint_checked_work_bounded` and `lender_checked_call_bounded` are
J1, J2 and J3 of whole4_jq.lean at the kernel's costs.

## What these do not say

What whole4_jq.lean's do not: nothing of more than NCPU = 4 CPUs
(Linear PEB-1177), of x86-TSO (PEB-1182), or that a schedule gives a
lender its steps. Trusted, as for the loop alone
(arch/x86_64/INVARIANTS.md): that the returning C paths of
concurrency/lockorder.c have the operations lockorder_cost.lean
writes, and that a witness is what the wrapper did at that step.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 16000

namespace Scheduler.Whole4
open Model Concurrency.LockOrder

variable {n m : Nat}

/-! ## The costs -/

/-- The kernel's costs with lenders: the checker's four returning
paths, and a tenure of the lender's requeue. -/
def CHECKED_L : Costs := { CHECKED with core := LENDER_TENURE_MAX }

theorem checked_l_ok : CHECKED_L.OK := ⟨by decide, by decide⟩

/-- The costs of a lender's own call: its admission is the lent
one's bound. -/
def LEND_K : Costs := { CHECKED_L with adm := ADMISSION_MAX }

theorem lend_k_ok : LEND_K.OK := ⟨by decide, by decide⟩

/-- A charge reads no `core`. -/
theorem charge_checked_l (c : Cpu) : charge CHECKED_L c = charge CHECKED c := rfl

theorem lcharge_checked_l (c : Cpu) : lcharge CHECKED_L c = lcharge CHECKED c := rfl

/-- A CPU's charge at the lender's costs is at least the pass's: only
the admission differs, and it is the larger. -/
theorem charge_le_lend (c : Cpu) : charge CHECKED c ≤ charge LEND_K c := by
  have h : ADMISSION_RQ ≤ ADMISSION_MAX := by decide
  unfold charge
  by_cases h1 : c.pc = 40 ∨ c.pc = 100 ∨ c.pc = 168 ∨ c.pc = 252
  · rw [ite_eq_left h1, ite_eq_left h1]; exact h
  · rw [ite_eq_right h1, ite_eq_right h1]; exact Nat.le_refl _

/-! ## The bounds -/

/-- **SCHED_MAX of the running text, with lenders**: `m` lenders
beside `n` CPUs. -/
def SCHED_MAX_CL (n m : Nat) : Nat := SCHED_MAX_OF CHECKED_L (n + m)

/-- An enqueue outside a pass, with lenders. -/
def WORK_CL (n m : Nat) : Nat := WORK_OF CHECKED_L (n + m)

/-- A lender's call, of the running text. -/
def LEND_CALL_MAX_C (n m : Nat) : Nat := LEND_CALL_MAX_OF LEND_K (n + m)

theorem sched_max_cl_eq (N : Nat) (hN : 0 < N) :
    SCHED_MAX_OF CHECKED_L N = DB * (44 + 109 * N) + 376 + 654 * N := by
  have h0 : LENDER_TENURE_MAX = 69 := by decide
  have h1 : ADMISSION_RQ = 54 := by decide
  have h2 : recordPath.length = 22 := by decide
  have h3 : QUEUE_DROP_MAX = 18 := by decide
  have hTB : TB CHECKED_L N = 44 + 109 * N := by
    simp only [TB, LKE, WAIT, Costs.tenure, CHECKED_L, CHECKED, h0, h1, h2, h3]; omega
  have hB : B157 CHECKED_L N = 340 + 654 * N := by
    simp only [B157, B207, RB, FIN0, LKE, LKP, WAIT, Costs.tenure, CHECKED_L, CHECKED, h0, h1,
      h2, h3]; omega
  unfold SCHED_MAX_OF B142
  rw [hTB, hB]
  have hL : LIMIT_MAX = 25 := by decide
  omega

/-- The figures at four CPUs and four lenders. -/
theorem sched_max_cl_44 : SCHED_MAX_CL 4 4 = 20264 := by decide
theorem work_cl_44 : WORK_CL 4 4 = 906 := by decide
theorem lend_call_max_c_44 : LEND_CALL_MAX_C 4 4 = 1126 := by decide

/-- The loop alone's, for comparison (scheduler/whole4_pass.lean,
`sched_max_c_four`; scheduler/whole4_live.lean, `WORK_OF`). -/
theorem work_c_four : WORK_OF CHECKED 4 = 422 := by decide

/-! ## What a lender's step is charged -/

/-- The checker's work at a lender's next step, by the witnesses of
its C paths: none; a lent admission at its fetch; the record at the
poll that finds its ticket served; a run-queue lock's drop at a
release. -/
inductive LenderExtra (c : Cpu) : Nat → Prop where
  | none : LenderExtra c 0
  | admit {rqOff pinOff off tests depth : Nat} {leaves : List Bool} (here : c.pc = 81)
      (lookup : QueueLookup rqOff pinOff off tests) (reach : DepthReach depth)
      (check : Forward depth 0 leaves.length) (gate : depth ≤ RQ_UNDER_LENT) :
      LenderExtra c (admissionCostLent tests leaves)
  | record (here : c.pc = 83 ∧ c.l "sv" = c.l "tk") : LenderExtra c recordPath.length
  | release {p k : Nat} (here : c.pc = 89 ∨ c.pc = 108 ∨ c.pc = 143)
      (drop : QueueDropPrefix p k) : LenderExtra c (dropCost p k)

/-- A lender past its fetch: its witnesses are within the pass's
charge. -/
theorem lender_extra_le {c : Cpu} {e : Nat} (h : LenderExtra c e) (past : c.pc ≠ 81) :
    e ≤ lcharge CHECKED_L c := by
  cases h with
  | none => exact Nat.zero_le _
  | admit here => exact absurd here past
  | record here =>
    unfold lcharge
    rw [ite_eq_right past, ite_eq_right (by omega), ite_eq_left here]
    exact Nat.le_refl _
  | release here drop =>
    unfold lcharge
    rw [ite_eq_right past, ite_eq_left here]
    exact queue_drop_le drop

/-- Any lender: its witnesses are within the charge at its own
call's costs. -/
theorem lender_extra_le_call {c : Cpu} {e : Nat} (h : LenderExtra c e) :
    e ≤ lcharge LEND_K c := by
  cases h with
  | none => exact Nat.zero_le _
  | admit here lookup reach check gate =>
    unfold lcharge
    rw [ite_eq_left here]
    exact admission_lent_le lookup reach check gate
  | record here =>
    unfold lcharge
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left here]
    exact Nat.le_refl _
  | release here drop =>
    unfold lcharge
    rw [ite_eq_right (by omega), ite_eq_left here]
    exact queue_drop_le drop

/-- The checker's work at one step of the joined system: a CPU's as
in the loop alone, a lender's as above. -/
inductive JExtra (x : Joint n m) : Fin n ⊕ Fin m → Nat → Nat → Prop where
  | cpu {k : Fin n} {v e : Nat} : PassExtra x.p k v e → JExtra x (.inl k) v e
  | lender {j : Fin m} {v e : Nat} : LenderExtra (x.ag j) e → JExtra x (.inr j) v e

/-! ## A checked trace of the joined system -/

/-- A checked trace of a stretch `P` whose awaited set is `A`. A hit
counts the model's instruction once (`base`) and what the checker
did at it (`extra`); the work counted may be a slice of the attached
block, so a bound also covers a trace that ends inside one. -/
inductive JChecked (P : Joint n m → Prop) (A : Joint n m → Fin n ⊕ Fin m → Prop) :
    Joint n m → List ((Fin n ⊕ Fin m) × Nat) → Nat → Nat → Prop where
  | nil (x : Joint n m) : JChecked P A x [] 0 0
  | hit {x : Joint n m} {a : Fin n ⊕ Fin m} {v : Nat} {σ : List ((Fin n ⊕ Fin m) × Nat)}
      {base extra full charged : Nat} :
      P x → A x a → JExtra x a v full → charged ≤ full →
      JChecked P A (jact x a v) σ base extra →
      JChecked P A x ((a, v) :: σ) (base + 1) (extra + charged)
  | miss {x : Joint n m} {a : Fin n ⊕ Fin m} {v : Nat} {σ : List ((Fin n ⊕ Fin m) × Nat)}
      {base extra : Nat} :
      P x → ¬ A x a → JChecked P A (jact x a v) σ base extra →
      JChecked P A x ((a, v) :: σ) base extra

/-- A checked trace is a charged one, where the witnesses of every
awaited step are within the costs' charge. -/
theorem JChecked.charged {K : Costs} {P : Joint n m → Prop}
    {A : Joint n m → Fin n ⊕ Fin m → Prop}
    (hle : ∀ {y : Joint n m} {a : Fin n ⊕ Fin m} {v e : Nat},
      JReach y → A y a → JExtra y a v e → e ≤ jcharge K y a)
    {x : Joint n m} {σ : List ((Fin n ⊕ Fin m) × Nat)} {base extra : Nat}
    (hr : JReach x) (h : JChecked P A x σ base extra) :
    ∃ c, JCharged K P A x σ c ∧ base + extra ≤ c := by
  induction h with
  | nil x => exact ⟨0, .nil x, Nat.le_refl _⟩
  | @hit x a v σ base extra full charged hP hA hx hc _ ih =>
    obtain ⟨c, hc', hb⟩ := ih (jact_reach hr a v)
    have := hle hr hA hx
    exact ⟨_, .hit hP hA hc', by omega⟩
  | @miss x a v σ base extra hP hA _ ih =>
    obtain ⟨c, hc', hb⟩ := ih (jact_reach hr a v)
    exact ⟨c, .miss hP hA hc', hb⟩

/-- A lender that holds a ticket is past its fetch. -/
theorem lholds_past {c : Cpu} {q t : Nat} (h : lholds c q t) : c.pc ≠ 81 := by
  intro e
  have := h.1
  rw [e] at this
  exact this (by decide)

/-- A step a pass or an enqueue waits on: the witnesses are within
`CHECKED_L`'s charge. -/
theorem jextra_le_awaited {y : Joint n m} {a : Fin n ⊕ Fin m} {v e : Nat} (hr : JReach y)
    (hl : ∀ j : Fin m, a = .inr j → (y.ag j).pc ≠ 81) (h : JExtra y a v e) :
    e ≤ jcharge CHECKED_L y a := by
  cases h with
  | cpu hx => exact extra_le_charge_of (jsaved hr) hx
  | lender hx => exact lender_extra_le hx (hl _ rfl)

/-! ## The three bounds, of the kernel's costs -/

/-- **The whole checked pass, with lenders.** On at most NCPU CPUs
with any number `m` of lenders beside them, from the pass's entry
(83) in a state the joined system reaches, along any execution: the
steps of those the CPU waits on (itself; a CPU or a lender that
holds the ticket being served while it waits at a queue's lock; the
pusher of a thread whose link it reads as PENDING) and the
lock-order checker's source steps at them come to at most
`SCHED_MAX_CL n m`. -/
theorem joint_checked_pass_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {x : Joint n m}
    (hr : JReach x) (hp : (x.p.cpu d).pc = 83) {σ : List ((Fin n ⊕ Fin m) × Nat)}
    {base extra : Nat}
    (h : JChecked (fun y => inSched (y.p.cpu d).pc) (JAw d) x σ base extra) :
    base + extra ≤ SCHED_MAX_CL n m := by
  obtain ⟨c, hc, hb⟩ := JChecked.charged (K := CHECKED_L)
    (fun {y a v e} hy hA hx => jextra_le_awaited hy
      (fun j ej => by subst ej; exact lholds_past hA.2.2) hx) hr h
  exact Nat.le_trans hb
    (joint_pass_bounded CHECKED_L checked_l_ok (Nat.le_refl _) hn d x hr hp σ c hc)

/-- **One checked enqueue outside a pass, with lenders**: from the
thread's assignment (34), at most `WORK_CL n m`. -/
theorem joint_checked_work_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {x : Joint n m}
    (hr : JReach x) (hp : (x.p.cpu d).pc = 34) {σ : List ((Fin n ⊕ Fin m) × Nat)}
    {base extra : Nat}
    (h : JChecked (fun y => inWork (y.p.cpu d).pc) (JAwW d) x σ base extra) :
    base + extra ≤ WORK_CL n m := by
  obtain ⟨c, hc, hb⟩ := JChecked.charged (K := CHECKED_L)
    (fun {y a v e} hy hA hx => jextra_le_awaited hy
      (fun j ej => by subst ej; exact lholds_past hA.2.2) hx) hr h
  exact Nat.le_trans hb
    (joint_work_bounded CHECKED_L checked_l_ok (Nat.le_refl _) hn d x hr hp σ c hc)

/-- **A lender's checked call**: from its entry (runqueue3's 3) to
its return, the steps of those it waits on (itself; the holder of
the ticket being served while its own is not) and the checker's
source steps at them, its own lent admission among them, come to at
most `LEND_CALL_MAX_C n m`. -/
theorem lender_checked_call_bounded (hn : n ≤ Scheduler.Loop.NCPU) (j : Fin m) {x : Joint n m}
    (hr : JReach x) (hp : (x.ag j).pc = 3) {σ : List ((Fin n ⊕ Fin m) × Nat)}
    {base extra : Nat}
    (h : JChecked (fun y => inCall (y.ag j)) (LAw j) x σ base extra) :
    base + extra ≤ LEND_CALL_MAX_C n m := by
  obtain ⟨c, hc, hb⟩ := JChecked.charged (K := LEND_K)
    (fun {y a v e} hy _ hx => by
      cases hx with
      | cpu hx =>
        exact Nat.le_trans (extra_le_charge_of (jsaved hy) hx) (charge_le_lend _)
      | lender hx => exact lender_extra_le_call hx) hr h
  exact Nat.le_trans hb
    (lender_call_bounded LEND_K lend_k_ok (Nat.le_refl _) hn j x hr hp σ c hc)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole4.joint_checked_pass_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joint_checked_pass_bounded

/-- info: 'Scheduler.Whole4.joint_checked_work_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joint_checked_work_bounded

/-- info: 'Scheduler.Whole4.lender_checked_call_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lender_checked_call_bounded

end Scheduler.Whole4
