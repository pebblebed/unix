-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jr
import scheduler.whole4_jy

/-!
# scheduler/whole4_js.lean

WHAT BRINGS A CPU TO ITS PASS, WITH LENDERS BESIDE THE LOOP: THE
PROOFS (Linear PEB-1180) of scheduler/whole4_jr.lean's three
statements: `joint_enter_bounded`, `joint_arrival_bounded`,
`joint_enter_fair`. At most NCPU = 4 CPUs, NWORK = 8 worker threads,
NPRIO = 4, any number of lenders, SC.

How. scheduler/loop_irq4.lean's ranking with the joined system's
parts for the loop's:

* in `schedule`, whole4_jq.lean's `jmu LPLAIN` (the pass's measure
  with lenders; whole4_jl.lean's `jmu_own`, `jmu_cpu`, `jmu_lender`,
  `jmu_lcall` are its step lemmas) and the slice and the work still
  to come;
* outside it, the clock short of `TS`: what the clock has left and
  a whole arrival;
* outside it, the clock run out: `jwrk`, the steps left to the drain
  with no new arrival begun (`wbaseL`, loop_irq4's `wbase` at
  `LPLAIN` and `n + m` parties), and at the arrival's enqueue's
  lock `jlockPart LPLAIN`, the ticket's wait with lenders ahead.

What is new beside loop_irq4: a lender's step and a lender's next
call are steps of the joined system. Neither moves a CPU's pc or
locals; a lender's step lowers a CPU's lock part when the lender
holds the ticket being served there and raises it never
(`jlock_lender`); a lender's call changes nothing a CPU's measure
reads (`jmu_lcall`, `jwrk_lcall`).

`jsched_reach`: in a pass, of every state the joined system
reaches, the pass's locals are as the pass leaves them (`LocalInv`)
and its measure is at most its value at the entry; so every
reachable state has a ranking within the bound (`jemeas_any`).
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole4
open Model

variable {n m : Nat} {x : Joint n m}

/-! ## A CPU's pc, of the joined system -/

/-- A CPU of the loop is inside the listing. -/
theorem jpc_lt (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (k : Fin n) :
    (x.p.cpu k).pc < 299 := by
  induction hr with
  | init => simp [jinit, init]
  | @step x y hr hs ih =>
    cases hs with
    | prog j v =>
      by_cases hjk : k = j
      · subst hjk
        have hf := flow (jlink hn hr) k v ih
        show ((step prog x.p k v).cpu k).pc < 299
        by_cases h82 : (x.p.cpu k).pc ≤ 82
        · have := hf.1 h82; omega
        · rcases hf.2 (by omega) with h1 | h1
          · unfold inSched at h1; omega
          · omega
      · show ((step prog x.p j v).cpu k).pc < 299
        rw [step_cpu_other prog x.p j k v hjk]; exact ih
    | lender j v _ => exact ih
    | call j _ => exact ih

/-! ## The ranking outside `schedule` -/

/-- Steps left to the drain, by pc, with no new arrival begun:
loop_irq4's `wbase` with a lender's tenure for a ticket's and `N`
parties at the lock. -/
def wbaseL (N : Nat) (c : Cpu) : Nat :=
  if c.pc ≤ 21 then 23 - c.pc
  else if c.pc = 22 then 1 + (if c.l "more" = 1 then 25 + LKE LPLAIN N else 0)
  else if c.pc ≤ 33 then (48 - c.pc) + LKE LPLAIN N
  else if c.pc ≤ 74 then restW LPLAIN N c + 5
  else if c.pc = 75 then 5
  else if c.pc ≤ 80 then 84 - c.pc
  else if c.pc = 81 then 3
  else 2 + (if c.l "more" = 1 then 25 + LKE LPLAIN N else 0)

/-- The ranking once the clock has run out. -/
def jwrk (x : Joint n m) (c : Cpu) : Nat := wbaseL (n + m) c + jlockPart LPLAIN x c

theorem lplain_adm : LPLAIN.adm = 0 := rfl

private theorem ite_le {p : Prop} [Decidable p] {a b y : Nat} (h1 : p → a ≤ y)
    (h2 : ¬ p → b ≤ y) : (if p then a else b) ≤ y := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

private theorem pos_ite {p : Prop} [Decidable p] {a b : Nat} (h1 : p → 0 < a)
    (h2 : ¬ p → 0 < b) : 0 < if p then a else b := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

theorem wbaseL_le (N : Nat) (c : Cpu) : wbaseL N c ≤ 27 + LKE LPLAIN N := by
  unfold wbaseL restW
  rw [lplain_adm]
  repeat' (refine ite_le (fun _ => ?_) (fun _ => ?_))
  all_goals first
    | omega
    | ((repeat' split) <;> omega)

theorem wbaseL_pos (N : Nat) (c : Cpu) : 0 < wbaseL N c := by
  unfold wbaseL restW
  repeat' (refine pos_ite (fun _ => ?_) (fun _ => ?_))
  all_goals omega

theorem wbaseL_work {N : Nat} {c : Cpu} (h : 34 ≤ c.pc ∧ c.pc ≤ 74) :
    wbaseL N c = restW LPLAIN N c + 5 := by
  unfold wbaseL
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

theorem jwrk_out {y : Joint n m} {c : Cpu} (h : ¬ inTenure c.pc) : jwrk y c = wbaseL (n + m) c := by
  unfold jwrk; rw [jlockPart_out h]; rfl

theorem lke_lplain (N : Nat) : LKE LPLAIN N = 40 + (N - 1) * LENDER_TENURE_MAX := by
  unfold LKE WAIT Costs.tenure LPLAIN; simp

/-- Outside `schedule` the ranking is within a whole arrival. -/
theorem jwrk_le (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (d : Fin n)
    (h : (x.p.cpu d).pc ≤ 82) : jwrk x (x.p.cpu d) ≤ WORK_L (n + m) := by
  by_cases ht : inTenure (x.p.cpu d).pc
  · have hb : wbaseL (n + m) (x.p.cpu d) = 6 := by
      rw [wbaseL_work (by unfold inTenure at ht; omega)]
      unfold restW; unfold inTenure at ht
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hC : Whole3.CORE = 53 := rfl
    have hL := lke_lplain (n + m)
    have hW : WAIT LPLAIN (n + m) = (n + m - 1) * LENDER_TENURE_MAX := by
      unfold WAIT Costs.tenure LPLAIN; simp
    have hk : LPLAIN.record = 0 ∧ LPLAIN.drop = 0 := ⟨rfl, rfl⟩
    have hlp : jlockPart LPLAIN x (x.p.cpu d) ≤ 53 + (n + m - 1) * LENDER_TENURE_MAX := by
      unfold jlockPart
      rw [ite_eq_left ht]
      split
      · rename_i hs
        have hsv : HoldsTicket (x.p.cpu d) (lq (x.p.cpu d)) (x.p.g "lk_owner" (lq (x.p.cpu d))) := by
          rw [hs]; exact holds_self ht
        have := ((pfacts hr).work 0 hsv).2.1
        unfold ownerCost
        split <;> omega
      · have hw := jwait_le lplain_ok lplain_core hn hr d
        have hS : SECM (x.p.cpu d) ≤ 47 := by
          unfold SECM; split
          · exact Nat.le_refl _
          · decide
        omega
    unfold jwrk WORK_L
    omega
  · rw [jwrk_out ht]
    exact wbaseL_le _ _

theorem jwrk_pos (y : Joint n m) (c : Cpu) : 0 < jwrk y c := by
  have := wbaseL_pos (n + m) c
  unfold jwrk; omega

set_option hygiene false in
/-- One step of a CPU outside the enqueue lowers `wbaseL` and lands
outside every tenure. -/
macro "wl_k " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             first
               | (simp [wbaseL, restW, lplain_adm, inTenure, $hp:ident, upd_apply, *]
                  done)
               | (simp [wbaseL, restW, lplain_adm, inTenure, $hp:ident, upd_apply, *]
                  omega)
               | (simp [wbaseL, restW, lplain_adm, inTenure, $hp:ident, upd_apply, *] <;>
                  split <;> omega)))

/-- A CPU's own steps before an arrival's enqueue, of the loop's
program in any state. -/
theorem wbaseL_own_a {s : Sys n} (N : Nat) (d : Fin n) (v : Nat) (hr : (s.cpu d).pc ≤ 33)
    (hv : atMore (s.cpu d).pc → v ≠ 1) (hP' : ((step prog s d v).cpu d).pc ≠ 83) :
    wbaseL N ((step prog s d v).cpu d) < wbaseL N (s.cpu d) ∧
      ¬ inTenure ((step prog s d v).cpu d).pc := by
  pc_cases (s.cpu d).pc : 34 with hp
  · wl_k hp   -- 0
  · wl_k hp   -- 1
  · wl_k hp   -- 2
  · wl_k hp   -- 3
  · wl_k hp   -- 4
  · wl_k hp   -- 5
  · wl_k hp   -- 6
  · wl_k hp   -- 7
  · wl_k hp   -- 8
  · by_cases hc : (s.cpu d).l "op" = 1   -- 9
    · wl_k hp
    · wl_k hp
  · wl_k hp   -- 10
  · by_cases hc : (s.cpu d).l "self" = (s.cpu d).l "idl"   -- 11
    · wl_k hp
    · wl_k hp
  · wl_k hp   -- 12
  · wl_k hp   -- 13
  · wl_k hp   -- 14
  · wl_k hp   -- 15
  · wl_k hp   -- 16
  · wl_k hp   -- 17
  · wl_k hp   -- 18
  · wl_k hp   -- 19
  · wl_k hp   -- 20
  · have hv1 := hv (Or.inl hp)   -- 21
    by_cases hv2 : v < 2
    · wl_k hp
    · wl_k hp
  · by_cases hc : (s.cpu d).l "more" = 1   -- 22
    · wl_k hp
    · exfalso; apply hP'
      step_simp hp prog_eq with [progL]
      simp [upd_apply, hc]
  · wl_k hp   -- 23
  · wl_k hp   -- 24
  · wl_k hp   -- 25
  · by_cases hc : (s.cpu d).l "old" = 0   -- 26
    · wl_k hp
    · wl_k hp
  · wl_k hp   -- 27
  · wl_k hp   -- 28
  · wl_k hp   -- 29
  · wl_k hp   -- 30
  · wl_k hp   -- 31
  · wl_k hp   -- 32
  · by_cases hc : (s.cpu d).l "kind" = 0   -- 33
    · wl_k hp
    · wl_k hp
  · omega

/-- A CPU's own steps after an arrival's enqueue, and the push. -/
theorem wbaseL_own_c {s : Sys n} (N : Nat) (d : Fin n) (v : Nat)
    (hr : 75 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 82) (hv : atMore (s.cpu d).pc → v ≠ 1) :
    wbaseL N ((step prog s d v).cpu d) < wbaseL N (s.cpu d) ∧
      ¬ inTenure ((step prog s d v).cpu d).pc := by
  pc_cases (s.cpu d).pc : 75 .. 83 with hp
  · omega
  · wl_k hp   -- 75
  · wl_k hp   -- 76
  · wl_k hp   -- 77
  · wl_k hp   -- 78
  · wl_k hp   -- 79
  · wl_k hp   -- 80
  · have hv1 := hv (Or.inr hp)   -- 81
    by_cases hv2 : v < 2
    · wl_k hp
    · wl_k hp
  · wl_k hp   -- 82
  · omega

theorem lt_both' {a b : Nat} {p : Prop} (h : a < b) : a ≤ b ∧ (p → a < b) :=
  ⟨Nat.le_of_lt h, fun _ => h⟩

/-- Outside the drain's walk the pass's awaited CPU is the enqueue's. -/
theorem aw_workJ {s : Sys n} (d k : Fin n) (h : ¬ (90 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 93)) :
    Aw d s k ↔ AwW d s k := by
  unfold Aw AwW
  by_cases c1 : inTenure (s.cpu d).pc ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)
  · rw [ite_eq_left c1, ite_eq_left c1]
  · rw [ite_eq_right c1, ite_eq_right (fun c2 => h c2.1), ite_eq_right c1]

private def workStaysJ (p : Nat) (i : Instr) : Bool :=
  i.plain && (i.succs p).all (fun q => decide (34 ≤ q) && decide (q ≤ 74))

private theorem work_stays_tblJ : allPcs prog 299
    (fun p => !(decide (34 ≤ p) && decide (p ≤ 73))) workStaysJ = true := by decide +kernel

/-- A CPU's own steps in an arrival's enqueue: whole4_jl's ranking of
one enqueue with lenders, and the step out of it. -/
theorem jwrk_own_b (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (d : Fin n) (v : Nat)
    (hw : 34 ≤ (x.p.cpu d).pc ∧ (x.p.cpu d).pc ≤ 74) :
    jwrk { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) ≤ jwrk x (x.p.cpu d) ∧
    (Aw d x.p d →
      jwrk { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) < jwrk x (x.p.cpu d)) := by
  have hm := jmuW_own lplain_ok lplain_core hn hr d v (show inWork (x.p.cpu d).pc from hw)
  have hch : charge LPLAIN (x.p.cpu d) = 0 := charge_lplain _
  have e0 : jwrk x (x.p.cpu d) = jmuW LPLAIN x d + 5 := by
    unfold jwrk jmuW; rw [wbaseL_work hw]; omega
  by_cases h74 : (x.p.cpu d).pc = 74
  · have hpc : ((step prog x.p d v).cpu d).pc = 75 := by
      step_simp h74 prog_eq with [progL]; simp [upd_apply, h74]
    have h2 := hm.2 (by unfold inWork; omega)
    have e1 : jwrk { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) = 5 := by
      rw [jwrk_out (by unfold inTenure; omega)]
      unfold wbaseL
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left hpc]
    refine lt_both' ?_
    omega
  · obtain ⟨i, hi, chk⟩ := allPcs_get work_stays_tblJ (show (x.p.cpu d).pc < 299 by omega) (by
      simp; omega)
    simp only [workStaysJ, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
    have hpc := chk.2 _ (step_pc_succs (v := v) hi chk.1)
    obtain ⟨h1, h2⟩ := hm.1 (show inWork ((step prog x.p d v).cpu d).pc from hpc)
    have e1 : jwrk { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) =
        jmuW LPLAIN { x with p := step prog x.p d v } d + 5 := by
      unfold jwrk jmuW; dsimp only; rw [wbaseL_work hpc]; omega
    rw [e0, e1]
    exact ⟨by omega, fun ha => by
      have := h2 ((aw_workJ d d (by omega)).1 ha); omega⟩

/-- No step of `d` outside `schedule` raises `jwrk`, and a step it
takes while it waits on nobody else lowers it; the discipline's
choice is what makes this so at 21 and 81. -/
theorem jwrk_own (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (d : Fin n) (v : Nat)
    (h82 : (x.p.cpu d).pc ≤ 82) (hv : atMore (x.p.cpu d).pc → v ≠ 1)
    (hP' : ((step prog x.p d v).cpu d).pc ≠ 83) :
    jwrk { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) ≤ jwrk x (x.p.cpu d) ∧
    (Aw d x.p d →
      jwrk { x with p := step prog x.p d v } ((step prog x.p d v).cpu d) < jwrk x (x.p.cpu d)) := by
  by_cases h1 : (x.p.cpu d).pc ≤ 33
  · obtain ⟨hlt, hnt⟩ := wbaseL_own_a (n + m) d v h1 hv hP'
    rw [jwrk_out hnt, jwrk_out (by unfold inTenure; omega)]
    exact lt_both' hlt
  · by_cases h2 : (x.p.cpu d).pc ≤ 74
    · exact jwrk_own_b hn hr d v ⟨by omega, h2⟩
    · obtain ⟨hlt, hnt⟩ := wbaseL_own_c (n + m) d v ⟨by omega, h82⟩ hv
      rw [jwrk_out hnt, jwrk_out (by unfold inTenure; omega)]
      exact lt_both' hlt

/-- No step of another CPU raises `jwrk`, and a step of the CPU `d`
waits on lowers it. -/
theorem jwrk_cpu (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (d k : Fin n) (hkd : k ≠ d)
    (v : Nat) (h82 : (x.p.cpu d).pc ≤ 82) :
    jwrk { x with p := step prog x.p k v } (x.p.cpu d) ≤ jwrk x (x.p.cpu d) ∧
    (Aw d x.p k → jwrk { x with p := step prog x.p k v } (x.p.cpu d) < jwrk x (x.p.cpu d)) := by
  obtain ⟨h1, h2⟩ := jlock_cpu lplain_ok lplain_core hn hr d k hkd v
  unfold jwrk
  refine ⟨by omega, fun ha => ?_⟩
  unfold Aw at ha
  by_cases c1 : inTenure (x.p.cpu d).pc ∧ x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d)
  · rw [ite_eq_left c1] at ha
    have := h2 c1.1 c1.2 ha
    omega
  · rw [ite_eq_right c1, ite_eq_right (fun c2 => by have := c2.1; omega)] at ha
    exact absurd ha hkd

/-- No step of a lender raises `jwrk`, and a step of the lender `d`
waits on lowers it. -/
theorem jwrk_lender (hn : n ≤ Scheduler.Loop.NCPU) (hr : JReach x) (d : Fin n) (j : Fin m)
    (v : Nat) (hne : (x.ag j).pc ≠ LRET) :
    jwrk (lstep x j v) (x.p.cpu d) ≤ jwrk x (x.p.cpu d) ∧
    (JAw d x (.inr j) → jwrk (lstep x j v) (x.p.cpu d) < jwrk x (x.p.cpu d)) := by
  obtain ⟨h1, h2⟩ := jlock_lender lplain_ok lplain_core hn hr d j v hne
  unfold jwrk
  exact ⟨by omega, fun ha => by have := h2 ha.1 ha.2.1 ha.2.2; omega⟩

/-- A lender's next call changes no CPU's `jwrk`. -/
theorem jwrk_lcall (d : Fin n) (j : Fin m) (hp : (x.ag j).pc = LRET) :
    jwrk (lcall x j) (x.p.cpu d) = jwrk x (x.p.cpu d) := by
  have h := jmu_lcall (K := LPLAIN) d j hp
  unfold jmu at h
  have e : (lcall x j).p = x.p := rfl
  rw [e] at h
  unfold jwrk
  omega

/-! ## The ranking -/

/-- `r` is `d`'s ranking for reaching its drain against a clock that
reads `cl` and forces the choice at `B`, in a state the joined
system reaches: in `schedule`, the pass's measure with lenders (its
locals as the pass leaves them) and the clock's whole run and the
work to come; outside, what the clock has left and a whole arrival,
or, the clock run out, `jwrk`. -/
def JEMeas (B : Nat) (d : Fin n) (cl : Nat) (y : Joint n m) (r : Nat) : Prop :=
  JReach y ∧
  (inSched (y.p.cpu d).pc →
    LocalInv (y.p.cpu d) ∧ r = jmu LPLAIN y d + (B + WORK_L (n + m) + 1)) ∧
  (¬ inSched (y.p.cpu d).pc →
    r = if cl < B then B - cl + (WORK_L (n + m) + 1) else jwrk y (y.p.cpu d))

theorem jemeas_pos {B : Nat} {d : Fin n} {cl r : Nat} {y : Joint n m}
    (hm : JEMeas B d cl y r) : 0 < r := by
  by_cases hS : inSched (y.p.cpu d).pc
  · obtain ⟨-, e⟩ := hm.2.1 hS
    omega
  · have e := hm.2.2 hS
    have := jwrk_pos y (y.p.cpu d)
    rw [e]; split <;> omega

/-- **One step and the ranking**, whatever the clock: given that
outside `schedule` the clock does not run back and advances with
whoever is waited on, and that `d`'s choice of `more` is 0 once it
has reached `B`, no step of a CPU or a lender raises the ranking and
a step of the one waited on lowers it. -/
theorem jemeas_step (hn : n ≤ Scheduler.Loop.NCPU) {B : Nat} {d : Fin n} {cl cl' r : Nat}
    {y : Joint n m} (a : Fin n ⊕ Fin m) (v : Nat) (hP : OutJ d y) (hP' : OutJ d (jact y a v))
    (hm : JEMeas B d cl y r)
    (hclk : ¬ inSched (y.p.cpu d).pc → cl ≤ cl' ∧ (JAw d y a → cl < cl'))
    (hv : a = .inl d → atMore (y.p.cpu d).pc → B ≤ cl → v ≠ 1) :
    ∃ r', JEMeas B d cl' (jact y a v) r' ∧ r' ≤ r ∧ (JAw d y a → r' < r) := by
  obtain ⟨hr, hin, hout⟩ := hm
  have hr' : JReach (jact y a v) := jact_reach hr a v
  have hL := jlink hn hr
  have hlt := jpc_lt hn hr d
  have hP0 : (y.p.cpu d).pc ≠ 83 := hP
  cases a with
  | inl k =>
    have hP1 : ((step prog y.p k v).cpu d).pc ≠ 83 := hP'
    have ey : jact y (.inl k) v = { y with p := step prog y.p k v } := rfl
    rw [ey] at hr' ⊢
    by_cases hS : inSched (y.p.cpu d).pc
    · obtain ⟨hloc, e⟩ := hin hS
      by_cases hS' : inSched ((step prog y.p k v).cpu d).pc
      · by_cases hkd : k = d
        · subst hkd
          obtain ⟨hloc', h1, h2⟩ := jmu_own lplain_ok lplain_core hn hr k v hloc hS hS'
          refine ⟨jmu LPLAIN { y with p := step prog y.p k v } k + (B + WORK_L (n + m) + 1),
            ⟨hr', fun _ => ⟨hloc', rfl⟩, fun h => absurd hS' h⟩, by omega, fun ha => ?_⟩
          have := h2 ha
          rw [charge_lplain] at this
          omega
        · obtain ⟨h1, h2⟩ := jmu_cpu lplain_ok lplain_core hn hr d k hkd v
          have hc : (step prog y.p k v).cpu d = y.p.cpu d :=
            step_cpu_other prog y.p k d v (Ne.symm hkd)
          refine ⟨jmu LPLAIN { y with p := step prog y.p k v } d + (B + WORK_L (n + m) + 1),
            ⟨hr', fun _ => ⟨by show LocalInv ((step prog y.p k v).cpu d); rw [hc]; exact hloc, rfl⟩,
              fun h => absurd hS' h⟩, by omega, fun ha => ?_⟩
          have := h2 ha
          rw [charge_lplain] at this
          omega
      · have hkd : k = d := by
          apply Classical.byContradiction
          intro hne
          rw [step_cpu_other prog y.p k d v (Ne.symm hne)] at hS'
          exact hS' hS
        subst hkd
        have h82' : ((step prog y.p k v).cpu k).pc ≤ 82 := by
          rcases (flow hL k v hlt).2 (by unfold inSched at hS; omega) with h1 | h1
          · exact absurd h1 hS'
          · omega
        have hpos : 0 < jmu LPLAIN y k := by
          unfold jmu
          have := rest_pos (K := LPLAIN) (n := n + m) hS
          omega
        have hw := jwrk_le hn hr' k h82'
        refine ⟨_, ⟨hr', fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
        refine lt_both' ?_
        split <;> omega
    · have h82 : (y.p.cpu d).pc ≤ 82 := by unfold inSched at hS; omega
      have e := hout hS
      have hclk := hclk hS
      by_cases hkd : k = d
      · subst hkd
        have h82' : ((step prog y.p k v).cpu k).pc ≤ 82 := by
          have := (flow hL k v hlt).1 h82; omega
        have hS' : ¬ inSched ((step prog y.p k v).cpu k).pc := by unfold inSched; omega
        have hw : jwrk { y with p := step prog y.p k v } ((step prog y.p k v).cpu k) ≤
            WORK_L (n + m) := jwrk_le hn hr' k h82'
        refine ⟨_, ⟨hr', fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
        rw [e]
        show (if cl' < B then B - cl' + (WORK_L (n + m) + 1)
            else jwrk { y with p := step prog y.p k v } ((step prog y.p k v).cpu k)) ≤ _ ∧ (_ → _ < _)
        by_cases hm1 : cl < B
        · simp only [hm1, ↓reduceIte]
          by_cases hm2 : cl' < B
          · simp only [hm2, ↓reduceIte]
            exact ⟨by omega, fun ha => by have := hclk.2 ha; omega⟩
          · simp only [hm2, ↓reduceIte]
            exact ⟨by omega, fun _ => by omega⟩
        · have hm2 : ¬ cl' < B := by omega
          simp only [hm1, hm2, ↓reduceIte]
          exact jwrk_own hn hr k v h82 (fun ha => hv rfl ha (by omega)) hP1
      · have hc := step_cpu_other prog y.p k d v (Ne.symm hkd)
        have hS' : ¬ inSched ((step prog y.p k v).cpu d).pc := by rw [hc]; exact hS
        have hw : jwrk { y with p := step prog y.p k v } (y.p.cpu d) ≤ WORK_L (n + m) := by
          have := jwrk_le hn hr' d (by show ((step prog y.p k v).cpu d).pc ≤ 82; rw [hc]; exact h82)
          have e2 : ({ y with p := step prog y.p k v } : Joint n m).p.cpu d = y.p.cpu d := hc
          rwa [e2] at this
        refine ⟨_, ⟨hr', fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
        have e2 : ({ y with p := step prog y.p k v } : Joint n m).p.cpu d = y.p.cpu d := hc
        rw [e, e2]
        by_cases hm1 : cl < B
        · simp only [hm1, ↓reduceIte]
          by_cases hm2 : cl' < B
          · simp only [hm2, ↓reduceIte]
            exact ⟨by omega, fun ha => by have := hclk.2 ha; omega⟩
          · simp only [hm2, ↓reduceIte]
            exact ⟨by omega, fun _ => by omega⟩
        · have hm2 : ¬ cl' < B := by omega
          simp only [hm1, hm2, ↓reduceIte]
          exact jwrk_cpu hn hr d k hkd v h82
  | inr j =>
    by_cases hp : (y.ag j).pc = LRET
    · have ey : jact y (.inr j) v = lcall y j := by
        show (if (y.ag j).pc = LRET then lcall y j else lstep y j v) = _
        rw [ite_eq_left hp]
      rw [ey] at hr' ⊢
      have ec : (lcall y j).p.cpu d = y.p.cpu d := rfl
      have hnA : ¬ JAw d y (.inr j) := fun hA => absurd hA.2.2.1 (by rw [hp]; decide)
      by_cases hS : inSched (y.p.cpu d).pc
      · obtain ⟨hloc, e⟩ := hin hS
        exact ⟨r, ⟨hr', fun _ => ⟨hloc, by rw [jmu_lcall d j hp]; exact e⟩,
          fun h => absurd hS h⟩, Nat.le_refl _, fun hA => absurd hA hnA⟩
      · have e := hout hS
        have hclk := hclk hS
        refine ⟨_, ⟨hr', fun h => absurd h hS, fun _ => rfl⟩, ?_⟩
        rw [e, ec, jwrk_lcall d j hp]
        refine ⟨?_, fun hA => absurd hA hnA⟩
        by_cases hm1 : cl < B
        · simp only [hm1, ↓reduceIte]
          by_cases hm2 : cl' < B
          · simp only [hm2, ↓reduceIte]; omega
          · simp only [hm2, ↓reduceIte]
            have := jwrk_le hn hr d (by unfold inSched at hS; omega)
            omega
        · have hm2 : ¬ cl' < B := by omega
          simp only [hm1, hm2, ↓reduceIte]
          exact Nat.le_refl _
    · have ey : jact y (.inr j) v = lstep y j v := by
        show (if (y.ag j).pc = LRET then lcall y j else lstep y j v) = _
        rw [ite_eq_right hp]
      rw [ey] at hr' ⊢
      have ec : (lstep y j v).p.cpu d = y.p.cpu d := rfl
      by_cases hS : inSched (y.p.cpu d).pc
      · obtain ⟨hloc, e⟩ := hin hS
        obtain ⟨h1, h2⟩ := jmu_lender lplain_ok lplain_core hn hr d j v hp
        refine ⟨jmu LPLAIN (lstep y j v) d + (B + WORK_L (n + m) + 1),
          ⟨hr', fun _ => ⟨hloc, rfl⟩, fun h => absurd hS h⟩, by omega, fun hA => ?_⟩
        have := h2 hA
        rw [lcharge_lplain] at this
        omega
      · have e := hout hS
        have hclk := hclk hS
        have h82 : (y.p.cpu d).pc ≤ 82 := by unfold inSched at hS; omega
        obtain ⟨h1, h2⟩ := jwrk_lender hn hr d j v hp
        have hw : jwrk (lstep y j v) (y.p.cpu d) ≤ WORK_L (n + m) :=
          Nat.le_trans h1 (jwrk_le hn hr d h82)
        refine ⟨_, ⟨hr', fun h => absurd h hS, fun _ => rfl⟩, ?_⟩
        rw [e, ec]
        by_cases hm1 : cl < B
        · simp only [hm1, ↓reduceIte]
          by_cases hm2 : cl' < B
          · simp only [hm2, ↓reduceIte]
            exact ⟨by omega, fun ha => by have := hclk.2 ha; omega⟩
          · simp only [hm2, ↓reduceIte]
            exact ⟨by omega, fun _ => by omega⟩
        · have hm2 : ¬ cl' < B := by omega
          simp only [hm1, hm2, ↓reduceIte]
          exact ⟨h1, h2⟩

/-- **In a pass, of every reachable state**: the pass's locals are
as the pass leaves them, and its measure is at most its value at
the drain's exchange. -/
theorem jsched_reach (hn : n ≤ Scheduler.Loop.NCPU) {y : Joint n m} (hr : JReach y) (d : Fin n) :
    inSched (y.p.cpu d).pc →
      LocalInv (y.p.cpu d) ∧ jmu LPLAIN y d ≤ SCHED_MAX_L (n + m) := by
  induction hr with
  | init => intro h; simp [jinit, init, inSched] at h
  | @step x y hr hs ih =>
    cases hs with
    | prog k v =>
      intro hP'
      have hP1 : inSched ((step prog x.p k v).cpu d).pc := hP'
      by_cases hkd : k = d
      · subst hkd
        have hf := flow (jlink hn hr) k v (jpc_lt hn hr k)
        by_cases h82 : (x.p.cpu k).pc ≤ 82
        · have h83 : ((step prog x.p k v).cpu k).pc = 83 := by
            have := hf.1 h82; unfold inSched at hP1; omega
          refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_⟩
          · have : (({ x with p := step prog x.p k v } : Joint n m).p.cpu k).pc = 83 := h83
            omega
          · have : (({ x with p := step prog x.p k v } : Joint n m).p.cpu k).pc = 83 := h83
            omega
          · have : (({ x with p := step prog x.p k v } : Joint n m).p.cpu k).pc = 83 := h83
            omega
          · have : (({ x with p := step prog x.p k v } : Joint n m).p.cpu k).pc = 83 := h83
            omega
          · have e := jmu_entry (K := LPLAIN) (x := ({ x with p := step prog x.p k v } : Joint n m)) k h83
            unfold SCHED_MAX_L; omega
        · have hP : inSched (x.p.cpu k).pc := by
            unfold inSched; have := jpc_lt hn hr k; omega
          obtain ⟨hloc, hle⟩ := ih hP
          obtain ⟨hloc', h1, -⟩ := jmu_own lplain_ok lplain_core hn hr k v hloc hP hP1
          exact ⟨hloc', Nat.le_trans h1 hle⟩
      · have hc := step_cpu_other prog x.p k d v (Ne.symm hkd)
        have hP : inSched (x.p.cpu d).pc := by rw [← hc]; exact hP1
        obtain ⟨hloc, hle⟩ := ih hP
        refine ⟨by show LocalInv ((step prog x.p k v).cpu d); rw [hc]; exact hloc, ?_⟩
        exact Nat.le_trans (jmu_cpu lplain_ok lplain_core hn hr d k hkd v).1 hle
    | lender j v hne =>
      intro hP'
      obtain ⟨hloc, hle⟩ := ih hP'
      exact ⟨hloc, Nat.le_trans (jmu_lender lplain_ok lplain_core hn hr d j v hne).1 hle⟩
    | call j hp =>
      intro hP'
      obtain ⟨hloc, hle⟩ := ih hP'
      exact ⟨hloc, by rw [jmu_lcall d j hp]; exact hle⟩

/-- Every reachable state has a ranking, within the bound. -/
theorem jemeas_any (hn : n ≤ Scheduler.Loop.NCPU) {y : Joint n m} (hr : JReach y) (B : Nat)
    (d : Fin n) (cl : Nat) :
    ∃ r, JEMeas B d cl y r ∧ r ≤ SCHED_MAX_L (n + m) + B + WORK_L (n + m) + 1 ∧
      (¬ inSched (y.p.cpu d).pc → r ≤ B + WORK_L (n + m) + 1) := by
  by_cases hS : inSched (y.p.cpu d).pc
  · obtain ⟨hloc, hle⟩ := jsched_reach hn hr d hS
    exact ⟨_, ⟨hr, fun _ => ⟨hloc, rfl⟩, fun h => absurd hS h⟩, by omega, fun h => absurd hS h⟩
  · have h82 : (y.p.cpu d).pc ≤ 82 := by
      have := jpc_lt hn hr d; unfold inSched at hS; omega
    have hw := jwrk_le hn hr d h82
    have hb : (if cl < B then B - cl + (WORK_L (n + m) + 1) else jwrk y (y.p.cpu d)) ≤
        B + WORK_L (n + m) + 1 := by
      split <;> omega
    exact ⟨_, ⟨hr, fun h => absurd h hS, fun _ => rfl⟩, by omega, fun _ => hb⟩

/-- The ranking is one, on the schedules the tick allows. -/
theorem jenter_ranked (hn : n ≤ Scheduler.Loop.NCPU) (TS : Nat) (c0 : Clock n) (d : Fin n) :
    Actors.PRanked jact (jtick TS) c0 (jinit n m) (OutJ d) (JAw d)
      (fun c y r => JEMeas TS d (c d) y r) where
  pos := fun _ _ hm => jemeas_pos hm
  step := by
    intro c c' y r a v _ hP hm hok hnx hP'
    refine jemeas_step hn a v hP hP' hm (fun hS => ?_) (fun hkd ha hb => ?_)
    · rcases hnx d with ⟨hdk, hrs⟩ | h
      · subst hdk; unfold atReset at hrs; unfold inSched at hS; omega
      · exact h
    · exact hok d hkd ha hb

/-! ## The theorems -/

/-- **T1, THE TICK BRINGS A CPU TO ITS DRAIN WITH LENDERS BESIDE THE
LOOP** (scheduler/whole4_jr.lean's `JointEnterBounded`). -/
theorem joint_enter_bounded : JointEnterBounded n m := by
  intro hn d TS c0 c x hr σ k hd ha
  have hR : JReach x := jreach_of_actors .init hr.reach
  obtain ⟨r, hm, hle, -⟩ := jemeas_any hn hR TS d (c d)
  have := (jenter_ranked hn TS c0 d).bound hr hm hd ha
  unfold ENTER_MAX_L; omega

/-- **T2, FROM A THREAD'S OWN WORK** (`JointArrivalBounded`). -/
theorem joint_arrival_bounded : JointArrivalBounded n m := by
  intro hn d TS c0 c x hr hS σ k hd ha
  have hR : JReach x := jreach_of_actors .init hr.reach
  obtain ⟨r, hm, -, hle⟩ := jemeas_any hn hR TS d (c d)
  exact Nat.le_trans ((jenter_ranked hn TS c0 d).bound hr hm hd ha) (hle hS)

/-- **T3, UNDER A SCHEDULER** (`JointEnterFair`). -/
theorem joint_enter_fair : JointEnterFair n m := by
  intro hn d TS F c0 c x hr hP σ hd hF hlen
  have hR : JReach x := jreach_of_actors .init hr.reach
  obtain ⟨r, hm, hle, -⟩ := jemeas_any hn hR TS d (c d)
  exact (jenter_ranked hn TS c0 d).fair_exit (jwaits hn .init d _) r c x σ hr hP hm hd hF
    (Nat.le_trans (Nat.mul_le_mul_left F (by unfold ENTER_MAX_L; omega)) hlen)

/-- info: 'Scheduler.Whole4.joint_enter_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_enter_bounded

/-- info: 'Scheduler.Whole4.joint_arrival_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_arrival_bounded

/-- info: 'Scheduler.Whole4.joint_enter_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_enter_fair

end Scheduler.Whole4
