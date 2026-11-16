-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_pass
import model.Progress

/-!
# time/callout_round.lean

A cancel's wait ends (PLAN.md, t1; X12a's "what is left" (4)): of
time/callout.lean's program, for any number of CPUs, on every
schedule. A cancel that finds its callout disarmed while the arming
CPU's timer thread has it popped goes round (pc 163) until the
running word no longer names it. The function is a `prim`, so how
long it runs is not the model's: it is the hypothesis.

* `pop_bounded`: the timer thread is past its clearing of the running
  word within `CALLOUT_POP_MAX = 16` of its own steps from the pop
  (pc 55), the function's call one of them. A function of `F` steps
  makes it `15 + F`: what the canceller waits for is the timer
  thread's run, which time/callout_glue.c keeps on its CPU (a
  preemption count across it; arch/x86_64/INVARIANTS.md).
* `rounds_le`: along any execution a CPU makes at most
  `(m + 16) / 17` rounds of a cancel in `m` steps of its own: a round
  is seventeen instructions at the least (`dst`, a distance by the
  program's text).
* `after_clear`: once its callout is disarmed and no CPU has it
  popped, a cancel goes round at most once more, the round it may
  already have decided on: a function of an arming that is gone
  cannot be named again (`run_inv`: the running word names only a
  callout its CPU has popped), and no new arming comes while the
  cancel holds the owner's claim.
* `cancel_rounds`, the two joined: if the function has returned, and
  the word been cleared, within `F` steps of the execution, the
  cancel goes round at most `(F + 16) / 17 + 1` times.

For the two functions the kernel has (callout_glue.c): sleep_ticks'
is a wake (sched_wake), the timeout's a kick (sleepq_kick); `F` is
their run, which the cancel waits out unmasked, holding no lock.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-! ## Counting a CPU's steps -/

/-- The steps CPU `c` takes along `σ` from `s` at pc `p`. -/
def visits (c : Fin n) (p : Nat) : Sys n → Trace n → Nat
  | _, [] => 0
  | s, (j, v) :: σ => (if j = c ∧ (s.cpu c).pc = p then 1 else 0) + visits c p (step prog s j v) σ

/-- The steps CPU `c` takes along `σ` from `s`. -/
def csteps (c : Fin n) : Sys n → Trace n → Nat
  | _, [] => 0
  | s, (j, v) :: σ => (if j = c then 1 else 0) + csteps c (step prog s j v) σ

theorem csteps_le (c : Fin n) : ∀ (s : Sys n) (σ : Trace n), csteps c s σ ≤ σ.length
  | _, [] => Nat.le_refl _
  | s, (j, v) :: σ => by
    have := csteps_le c (step prog s j v) σ
    simp only [csteps, List.length_cons]; split <;> omega

theorem visits_append (c : Fin n) (p : Nat) : ∀ (s : Sys n) (σ τ : Trace n),
    visits c p s (σ ++ τ) = visits c p s σ + visits c p (runTrace prog s σ) τ
  | _, [], _ => by simp [visits]
  | s, (j, v) :: σ, τ => by
    simp only [List.cons_append, visits, runTrace_cons]
    rw [visits_append c p (step prog s j v) σ τ]; omega

/-! ## The rounds' length, by the program's text -/

/-- The fewest steps from a pc to the cancel's `again = 1` (pc 163),
at most 16. -/
def dstT : List Nat := [
  16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
  16, 16, 16, 16, 16, 16, 16, 16, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5,
  8, 7, 6, 4, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
  16, 2, 1, 0, 16, 15, 14, 13, 12, 16, 16, 16]

def dst (p : Nat) : Nat := dstT.getD p 16

/-- Along every edge of the listing but 163's the distance falls by
at most one; every distance is at most 16, the one past 163 is 16. -/
def dstCheck : Bool :=
  dstT.length == progL.length && dstT.all (· ≤ 16) && dst 163 == 0 && dst 164 == 16 &&
  (List.range progL.length).all fun p =>
    p == 163 ||
    match progL[p]? with
    | none => true
    | some ins => ins.plain && (ins.nextPcs p).all fun q => dst p ≤ dst q + 1

set_option maxRecDepth 100000 in
theorem dst_check : dstCheck = true := by decide +kernel

theorem dst_le (p : Nat) : dst p ≤ 16 := by
  unfold dst
  have h := dst_check
  simp only [dstCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, hle⟩, -⟩, -⟩, -⟩ := h
  rw [List.getD_eq_getElem?_getD]
  cases e : dstT[p]? with
  | none => simp
  | some d => simp only [Option.getD_some]; exact hle d (List.mem_of_getElem? e)

theorem dst_163 : dst 163 = 0 := by decide
theorem dst_164 : dst 164 = 16 := by decide

/-- One step of `c` away from pc 163: the distance falls by at most
one. -/
theorem dst_step (c : Fin n) (v : Nat) (hp : (s.cpu c).pc ≠ 163) :
    dst (s.cpu c).pc ≤ dst ((step prog s c v).cpu c).pc + 1 := by
  rcases hins : prog[(s.cpu c).pc]? with _ | ins
  · simp only [step, hins]; omega
  · have hins' := hins
    rw [prog_eq] at hins'
    have hlt : (s.cpu c).pc < progL.length := (List.getElem?_eq_some_iff.1 hins').1
    have h := dst_check
    simp only [dstCheck, Bool.and_eq_true] at h
    have := List.all_eq_true.1 h.2 _ (List.mem_range.2 hlt)
    have hne : ((s.cpu c).pc == 163) = false := by simp [hp]
    simp only [hne, hins', Bool.false_or, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at this
    obtain ⟨hpl, hnx⟩ := this
    rw [step_cpu hins hpl]
    exact hnx _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)

theorem step_163 (c : Fin n) (v : Nat) (hp : (s.cpu c).pc = 163) :
    ((step prog s c v).cpu c).pc = 164 := by
  step_simp hp prog_eq with [progL]; simp

/-- The potential: seventeen a round, against the steps taken and the
distance to the next. -/
theorem rounds_pot (c : Fin n) : ∀ (s : Sys n) (σ : Trace n),
    17 * visits c 163 s σ + dst (s.cpu c).pc ≤ csteps c s σ + dst ((runTrace prog s σ).cpu c).pc
  | _, [] => by simp [visits, csteps]
  | s, (j, v) :: σ => by
    have ih := rounds_pot c (step prog s j v) σ
    simp only [visits, csteps, runTrace_cons]
    by_cases hjc : j = c
    · subst hjc
      by_cases hp : (s.cpu j).pc = 163
      · rw [step_163 j v hp, dst_164] at ih
        rw [hp, dst_163]; simp only [hp, and_self, ↓reduceIte]; omega
      · have := dst_step j v hp
        simp only [hp, and_false, ↓reduceIte]; omega
    · rw [step_other j c v hjc] at ih
      simp only [hjc, false_and, ↓reduceIte]; omega

/-- **A round is seventeen of the canceller's steps at the least.** -/
theorem rounds_le (c : Fin n) (s : Sys n) (σ : Trace n) :
    17 * visits c 163 s σ ≤ csteps c s σ + 16 := by
  have := rounds_pot c s σ
  have := dst_le ((runTrace prog s σ).cpu c).pc
  omega

/-! ## The running word names a popped callout -/

/-- The running word of a CPU is null, or names the callout that CPU
has popped, past its exchange; beyond the CPUs it is null. -/
def RunInv (s : Sys n) : Prop :=
  (∀ q, n ≤ q → s.g "crun" q = 0) ∧
  ∀ t : Fin n, s.g "crun" t.val = 0 ∨
    (popAt (s.cpu t) ∧ 61 < (s.cpu t).pc ∧ s.g "crun" t.val = (s.cpu t).l "rc")

set_option maxRecDepth 100000 in
theorem keeps_crun : keeps "crun" [61, 80] = true := by decide +kernel

theorem crun_other {Q : Nat → List Nat} (h : Inv s Q) (j : Fin n) (v : Nat) (q : Nat)
    (hq : q ≠ j.val) : (step prog s j v).g "crun" q = s.g "crun" q := by
  have hc := h.cpu j
  by_cases h61 : (s.cpu j).pc = 61
  · step_simp h61 prog_eq with [progL]
    simp [Store.set_def, hc.me (by omega), h.ids j, hq]
  by_cases h80 : (s.cpu j).pc = 80
  · step_simp h80 prog_eq with [progL]
    simp [Store.set_def, hc.me (by omega), h.ids j, hq]
  exact keeps_frame keeps_crun j v (by simp [h61, h80]) q

set_option maxHeartbeats 1600000 in
theorem run_step {Q : Nat → List Nat} (h : Inv s Q) (hR : RunInv s) (j : Fin n) (v : Nat) :
    RunInv (step prog s j v) := by
  refine ⟨fun q hq => ?_, fun t => ?_⟩
  · rw [crun_other h j v q (by have := j.2; omega)]; exact hR.1 q hq
  by_cases htj : t = j
  · subst htj
    have hc := h.cpu t
    have hid := h.ids t
    by_cases h61 : (s.cpu t).pc = 61
    · right
      step_simp h61 prog_eq with [progL]
      simp [Store.set_def, hc.me (by omega), hid, popAt, upd_apply]
    by_cases h80 : (s.cpu t).pc = 80
    · left
      step_simp h80 prog_eq with [progL]
      simp [Store.set_def, hc.me (by omega), hid]
    have hk := keeps_frame (s := s) keeps_crun t v (by simp [h61, h80]) t.val
    rw [hk]
    rcases hR.2 t with h0 | ⟨hat, hgt, he⟩
    · exact Or.inl h0
    · right
      have hpc : (62 ≤ (s.cpu t).pc ∧ (s.cpu t).pc ≤ 65) ∨
          (75 ≤ (s.cpu t).pc ∧ (s.cpu t).pc ≤ 79) := by unfold popAt at hat; omega
      have hdue : (75 ≤ (s.cpu t).pc ∧ (s.cpu t).pc ≤ 78) → (s.cpu t).l "due" = 1 := by
        intro e; unfold popAt at hat; omega
      have hdP : (62 ≤ (s.cpu t).pc ∧ (s.cpu t).pc ≤ 65) → (s.cpu t).l "due" = 1 :=
        fun e => hc.dueP (by omega)
      pc_cases (s.cpu t).pc : 62 .. 80 with hp
      · omega
      all_goals first
        | omega
        | (step_simp hp prog_eq with [progL]
           simp [popAt, upd_apply, he, hp, hdue (by omega)])
        | (step_simp hp prog_eq with [progL]
           simp [popAt, upd_apply, he, hp, hdP (by omega)])
        | (step_simp hp prog_eq with [progL]
           simp [popAt, upd_apply, he, hp])
  · rw [step_other j t v (Ne.symm htj), crun_other h j v t.val (fun e => htj (Fin.ext e))]
    exact hR.2 t

theorem run_inv (hr : Reach prog (init n) s) : RunInv s := by
  induction hr with
  | refl => exact ⟨fun _ _ => rfl, fun _ => Or.inl rfl⟩
  | next j v hr' ih =>
    obtain ⟨Q, hQ⟩ := inv_reach hr'
    exact run_step hQ ih j v

/-! ## No new pop of a disarmed callout -/

set_option maxRecDepth 100000 in
theorem def_rc : defCheck "rc" [49] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem def_due : defCheck "due" [33, 46] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem keeps_armed : keeps "armed" [60, 117, 158] = true := by decide +kernel

/-- The pcs of `popAt`, but for the test of `due`. -/
def popPc (q : Nat) : Bool := q == 55 || (57 ≤ q && q ≤ 65) || (75 ≤ q && q ≤ 80)

/-- Outside the pop's own stretch (54 to 80) nothing leads into a
pop's pcs. -/
def popCheck : Bool :=
  (List.range progL.length).all fun p =>
    (54 ≤ p && p ≤ 80) ||
    match progL[p]? with
    | none => true
    | some ins => ins.plain && (ins.nextPcs p).all fun q => !popPc q

set_option maxRecDepth 100000 in
theorem pop_check : popCheck = true := by decide +kernel

/-- A step makes no CPU's pop of `x` that was not one, while `x` is
disarmed: a pop unlinks a listed callout, which is armed. -/
theorem pop_new {Q : Nat → List Nat} (h : Inv s Q) (j : Fin n) (v : Nat) {x : Nat}
    (h0 : s.g "armed" x = 0) (t : Fin n) (hp' : popped ((step prog s j v).cpu t) x) :
    popped (s.cpu t) x := by
  by_cases htj : t = j
  · subst htj
    have hc := h.cpu t
    obtain ⟨hrc', hat'⟩ := hp'
    by_cases h49 : (s.cpu t).pc = 49
    · exfalso
      have : ((step prog s t v).cpu t).pc = 50 := by step_simp h49 prog_eq with [progL]; simp
      unfold popAt at hat'; omega
    have hrc : (s.cpu t).l "rc" = x := by rw [← keeps_local def_rc t v (by simp [h49])]; exact hrc'
    refine ⟨hrc, ?_⟩
    by_cases h5456 : (s.cpu t).pc = 54 ∨ (s.cpu t).pc = 56
    · exfalso
      have := (h.mem _ _ (hc.rcOn (by omega))).1
      rw [hrc] at this; omega
    by_cases hin : 54 ≤ (s.cpu t).pc ∧ (s.cpu t).pc ≤ 80
    · have hd : ((step prog s t v).cpu t).l "due" = (s.cpu t).l "due" :=
        keeps_local def_due t v (by simp; omega)
      pc_cases (s.cpu t).pc : 54 .. 81 with hp
      · omega
      all_goals first
        | omega
        | (unfold popAt; omega)
        | (have hq : ((step prog s t v).cpu t).pc = (s.cpu t).pc + 1 := by
             step_simp hp prog_eq with [progL]; simp [hp]
           unfold popAt at hat' ⊢; omega)
        | (have hN := hc.dueN (by omega)
           have hq : ((step prog s t v).cpu t).pc = 68 ∨ ((step prog s t v).cpu t).pc = 75 := by
             by_cases hc0 : (s.cpu t).l "cu" = 0
             · step_simp hp prog_eq with [progL]; simp [hp, hc0]
             · step_simp hp prog_eq with [progL]; simp [hp, hc0]
           unfold popAt at hat'; omega)
        | (have hN := hc.dueN (by omega)
           have hq : ((step prog s t v).cpu t).pc = 75 := by
             step_simp hp prog_eq with [progL]; simp [hp]
           unfold popAt at hat'; omega)
        | (have hq : ((step prog s t v).cpu t).pc = 74 := by
             step_simp hp prog_eq with [progL]; simp [hp]
           unfold popAt at hat'; omega)
        | (have hq : ((step prog s t v).cpu t).pc = 71 ∨ ((step prog s t v).cpu t).pc = 73 := by
             by_cases hb : (s.cpu t).l "now" < (s.cpu t).l "mn"
             · step_simp hp prog_eq with [progL]; simp [hp, hb]
             · step_simp hp prog_eq with [progL]; simp [hp, hb]
           unfold popAt at hat'; omega)
        | (by_cases hc0 : (s.cpu t).l "due" = 1
           · unfold popAt; omega
           · exfalso
             have hq : ((step prog s t v).cpu t).pc = 83 := by
               step_simp hp prog_eq with [progL]; simp [hp, hc0]
             unfold popAt at hat'; omega)
    · exfalso
      rcases hins : prog[(s.cpu t).pc]? with _ | ins
      · have : (step prog s t v).cpu t = s.cpu t := by simp only [step, hins]
        rw [this] at hat'; unfold popAt at hat'; omega
      · have hins' := hins
        rw [prog_eq] at hins'
        have hlt : (s.cpu t).pc < progL.length := (List.getElem?_eq_some_iff.1 hins').1
        have := List.all_eq_true.1 pop_check _ (List.mem_range.2 hlt)
        have h1 : (54 ≤ (s.cpu t).pc && (s.cpu t).pc ≤ 80) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [h1, hins', Bool.false_or, Bool.and_eq_true, List.all_eq_true] at this
        obtain ⟨hpl, hnx⟩ := this
        have hm := hnx _ (Wait.exec_pc_mem s.g (s.cpu t) v ins)
        rw [← step_cpu hins hpl] at hm
        unfold popAt at hat'; unfold popPc at hm
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
          Bool.and_eq_false_iff, decide_eq_false_iff_not] at hm
        omega
  · rwa [step_other j t v (Ne.symm htj)] at hp'

/-- While its canceller holds the owner's claim, a disarmed callout is
armed by no step. -/
theorem armed_step {Q : Nat → List Nat} (h : Inv s Q) (j : Fin n) (v : Nat) {c : Fin n} {x : Nat}
    (hcan : cancelling (s.cpu c) x) (h0 : s.g "armed" x = 0) :
    (step prog s j v).g "armed" x = 0 := by
  by_cases h60 : (s.cpu j).pc = 60
  · step_simp h60 prog_eq with [progL]; simp only [Store.set_def]; split <;> simp_all
  by_cases h158 : (s.cpu j).pc = 158
  · step_simp h158 prog_eq with [progL]; simp only [Store.set_def]; split <;> simp_all
  by_cases h117 : (s.cpu j).pc = 117
  · step_simp h117 prog_eq with [progL]
    simp only [Store.set_def]
    have hne : (s.cpu j).l "co" ≠ x := by
      intro e
      have := h.claimU j c x (Or.inl ⟨e, Or.inr ⟨by omega, by omega⟩⟩) (Or.inr hcan)
      subst this
      obtain ⟨-, hpc⟩ := hcan; omega
    simp [Ne.symm hne, h0]
  · rw [keeps_frame keeps_armed j v (by simp [h60, h117, h158]) x]; exact h0

/-! ## After the clearing, one round at most -/

/-- The callout disarmed and its function done. -/
def Done (x : Nat) (s : Sys n) : Prop := s.g "armed" x = 0 ∧ ∀ t, ¬ popped (s.cpu t) x

/-- And the canceller has not decided on a round. -/
def Fresh (c : Fin n) (x : Nat) (s : Sys n) : Prop :=
  Done x s ∧ ((s.cpu c).pc = 162 → (s.cpu c).l "rn" ≠ x) ∧ (s.cpu c).pc ≠ 163

noncomputable instance (c : Fin n) (x : Nat) (s : Sys n) : Decidable (Fresh c x s) :=
  Classical.propDecidable _

theorem done_step {Q : Nat → List Nat} (h : Inv s Q) (j : Fin n) (v : Nat) {c : Fin n} {x : Nat}
    (hcan : cancelling (s.cpu c) x) (hd : Done x s) : Done x (step prog s j v) :=
  ⟨armed_step h j v hcan hd.1, fun t hp => hd.2 t (pop_new h j v hd.1 t hp)⟩

/-- Under `Done`, no running word names the callout. -/
theorem crun_ne (hR : RunInv s) {x : Nat} (hx : x ≠ 0) (hd : Done x s) (q : Nat) :
    s.g "crun" q ≠ x := by
  intro e
  by_cases hq : n ≤ q
  · rw [hR.1 q hq] at e; exact hx e.symm
  · rcases hR.2 ⟨q, by omega⟩ with h0 | ⟨hat, -, he⟩
    · rw [h0] at e; exact hx e.symm
    · exact hd.2 ⟨q, by omega⟩ ⟨he ▸ e, hat⟩

/-- Only pc 161 leads to 162, and only 162 to 163. -/
def predCheck : Bool :=
  (List.range progL.length).all fun p =>
    match progL[p]? with
    | none => true
    | some ins => ins.plain &&
        (ins.nextPcs p).all fun q => (q != 162 || p == 161) && (q != 163 || p == 162)

set_option maxRecDepth 100000 in
theorem pred_check : predCheck = true := by decide +kernel

theorem pred_pc (c : Fin n) (v : Nat) :
    (((step prog s c v).cpu c).pc = 162 → (s.cpu c).pc = 161 ∨ (s.cpu c).pc = 162) ∧
    (((step prog s c v).cpu c).pc = 163 → (s.cpu c).pc = 162 ∨ (s.cpu c).pc = 163) := by
  rcases hins : prog[(s.cpu c).pc]? with _ | ins
  · simp only [step, hins]; omega
  · have hins' := hins
    rw [prog_eq] at hins'
    have hlt : (s.cpu c).pc < progL.length := (List.getElem?_eq_some_iff.1 hins').1
    have := List.all_eq_true.1 pred_check _ (List.mem_range.2 hlt)
    simp only [hins', Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨hpl, hnx⟩ := this
    have hm := hnx _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
    rw [← step_cpu hins hpl] at hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hm
    omega

/-- `Fresh` is kept: the cancel reads the running word anew. -/
theorem fresh_step {Q : Nat → List Nat} (h : Inv s Q) (hR : RunInv s) (j : Fin n) (v : Nat)
    {c : Fin n} {x : Nat} (hcan : cancelling (s.cpu c) x) (hf : Fresh c x s) :
    Fresh c x (step prog s j v) := by
  obtain ⟨hd, h162, h163⟩ := hf
  refine ⟨done_step h j v hcan hd, ?_, ?_⟩
  · by_cases hjc : j = c
    · subst hjc
      intro e
      have hc := h.cpu j
      obtain ⟨hco, hpc⟩ := hcan
      rcases (pred_pc j v).1 e with h161 | h162'
      · have hx0 : x ≠ 0 := by have := hc.co (by omega); omega
        have hcc := hc.cCc (by omega)
        step_simp h161 prog_eq with [progL]
        simp only [upd_same, upd_apply, ↓reduceIte]
        rw [hcc, hco]
        exact crun_ne hR hx0 hd _
      · exfalso
        have hrn := h162 h162'
        have : ((step prog s j v).cpu j).pc = 165 := by
          step_simp h162' prog_eq with [progL]; simp [hco, hrn]
        omega
    · rw [step_other j c v hjc]; exact h162
  · by_cases hjc : j = c
    · subst hjc
      intro e
      obtain ⟨hco, -⟩ := hcan
      rcases (pred_pc j v).2 e with h162' | h163'
      · have hrn := h162 h162'
        have : ((step prog s j v).cpu j).pc = 165 := by
          step_simp h162' prog_eq with [progL]; simp [hco, hrn]
        omega
      · exact h163 h163'
    · rw [step_other j c v hjc]; exact h163

theorem after_step {Q : Nat → List Nat} (h : Inv s Q) (hR : RunInv s) (j : Fin n) (v : Nat)
    {c : Fin n} {x : Nat} (hcan : cancelling (s.cpu c) x) (hd : Done x s) (r : Nat)
    (ih : r ≤ (if Fresh c x (step prog s j v) then 0 else 1)) :
    (if j = c ∧ (s.cpu c).pc = 163 then 1 else 0) + r ≤ (if Fresh c x s then 0 else 1) := by
  by_cases hf : Fresh c x s
  · have hf' := fresh_step h hR j v hcan hf
    have hv : ¬ (j = c ∧ (s.cpu c).pc = 163) := fun e => hf.2.2 e.2
    simp only [hf', ↓reduceIte] at ih
    simp only [hv, hf, ↓reduceIte]; omega
  · simp only [hf, ↓reduceIte]
    by_cases hv : j = c ∧ (s.cpu c).pc = 163
    · obtain ⟨rfl, h163⟩ := hv
      have hf' : Fresh j x (step prog s j v) := by
        refine ⟨done_step h j v hcan hd, fun e => ?_, fun e => ?_⟩ <;>
        · rw [step_163 j v h163] at e; omega
      simp only [hf', ↓reduceIte] at ih
      simp only [h163, and_self, ↓reduceIte]; omega
    · simp only [hv, ↓reduceIte]; split at ih <;> omega

/-- **After the clearing, at most one round more**: from a state in
which the callout is disarmed and no CPU has it popped, along an
execution on which the cancel lasts, the canceller is at its
`again = 1` once at most, and not at all if it had not yet decided
on a round. -/
theorem after_clear (c : Fin n) (x : Nat) {s : Sys n} {σ : Trace n} {m : Nat}
    (hw : Awaited prog (fun s => cancelling (s.cpu c) x) (fun _ _ => True) s σ m) :
    Reach prog (init n) s → Done x s →
    visits c 163 s σ ≤ (if Fresh c x s then 0 else 1) := by
  induction hw with
  | nil s => intro _ _; simp [visits]
  | @hit s j v σ m hcan _ hrest ih =>
    intro hr hd
    obtain ⟨Q, hQ⟩ := inv_reach hr
    exact after_step hQ (run_inv hr) j v hcan hd _ (ih (hr.next j v) (done_step hQ j v hcan hd))
  | @miss s j v σ m hcan _ hrest ih =>
    intro hr hd
    obtain ⟨Q, hQ⟩ := inv_reach hr
    exact after_step hQ (run_inv hr) j v hcan hd _ (ih (hr.next j v) (done_step hQ j v hcan hd))

/-! ## The rounds -/

/-- **A cancel's wait ends, and its rounds are counted.** Split an
execution at the state where callout `x` is disarmed and no CPU has
it popped (its function has returned and the running word been
cleared), reached within `F` steps (`hF`: the function's run, which
the model's `prim` does not have, is the hypothesis). If CPU `c`'s
cancel of `x` lasts along the rest, `c` goes round at most
`(F + 16) / 17 + 1` times along the whole. -/
theorem cancel_rounds (c : Fin n) (x F : Nat) (hr : Reach prog (init n) s) {σ1 σ2 : Trace n}
    {m : Nat} (hF : σ1.length ≤ F) (hd : Done x (runTrace prog s σ1))
    (hcan : Awaited prog (fun s => cancelling (s.cpu c) x) (fun _ _ => True)
      (runTrace prog s σ1) σ2 m) :
    visits c 163 s (σ1 ++ σ2) ≤ (F + 16) / 17 + 1 := by
  rw [visits_append]
  have h1 := rounds_le c s σ1
  have h2 := csteps_le c s σ1
  have h3 := after_clear c x hcan (hr.runTrace σ1) hd
  have h4 : visits c 163 (runTrace prog s σ1) σ2 ≤ 1 := by split at h3 <;> omega
  have h5 : visits c 163 s σ1 ≤ (F + 16) / 17 := by
    apply (Nat.le_div_iff_mul_le (by decide)).2; omega
  omega

/-! ## The function's side: the pop's window is bounded -/

/-- The timer thread's steps from its pop to the clearing of the
running word, at most (the function's call is one). -/
def ftail (c : Cpu) : Nat := if 75 ≤ c.pc then 81 - c.pc else if 57 ≤ c.pc then 72 - c.pc else 16

def CALLOUT_POP_MAX : Nat := 16

/-- **The pop's window is ranked**: positive while the timer thread
`t` has `x` popped, lowered by each step of `t`, untouched by the
others'. -/
theorem pop_ranked (t : Fin n) (x : Nat) :
    Ranked prog (init n) (fun s => popped (s.cpu t) x) (fun _ j => j = t)
      (fun s m => m = ftail (s.cpu t)) where
  pos := by
    intro s m _ hP hm
    obtain ⟨-, hat⟩ := hP
    rw [hm]; unfold ftail; unfold popAt at hat
    by_cases h1 : 75 ≤ (s.cpu t).pc
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : 57 ≤ (s.cpu t).pc
      · simp only [h1, h2, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]; omega
  step := by
    intro s m j v hr hP hm hP'
    subst hm
    by_cases hjt : j = t
    · subst hjt
      refine ⟨_, rfl, ?_⟩
      obtain ⟨-, hat⟩ := hP
      obtain ⟨-, hat'⟩ := hP'
      obtain ⟨Q, hQ⟩ := inv_reach hr
      have hc := hQ.cpu j
      have hdue : (75 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 78) → (s.cpu j).l "due" = 1 := by
        intro e; unfold popAt at hat; omega
      have hpc : (s.cpu j).pc = 55 ∨ (57 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 65) ∨
          (75 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 80) := by unfold popAt at hat; omega
      have hdP : (57 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 65) → (s.cpu j).l "due" = 1 :=
        fun e => hc.dueP (by omega)
      unfold popAt at hat'
      pc_cases (s.cpu j).pc : 55 .. 81 with hp
      · omega
      all_goals first
        | omega
        | (by_cases hc0 : (s.cpu j).l "nx" = 0
           · step_simp hp prog_eq with [progL]; simp [ftail, hp, hc0] at hat' ⊢
           · step_simp hp prog_eq with [progL]; simp [ftail, hp, hc0] at hat' ⊢)
        | (step_simp hp prog_eq with [progL]
           simp [ftail, hp, hdue (by omega)] at hat' ⊢)
        | (step_simp hp prog_eq with [progL]
           simp [ftail, hp, hdP (by omega)] at hat' ⊢)
        | (step_simp hp prog_eq with [progL]
           simp [ftail, hp] at hat' ⊢)
    · refine ⟨_, rfl, ?_, fun e => absurd e hjt⟩
      rw [step_other j t v hjt]; exact Nat.le_refl _

/-- **The pop's window is bounded**: from its unlink of `x` (pc 55)
the timer thread `t` takes at most `CALLOUT_POP_MAX` steps of its own
while it has `x` popped; then the running word no longer names `x`.
The function's call is one of those steps; with a function of `F`
steps the window is `CALLOUT_POP_MAX - 1 + F` of the timer thread's. -/
theorem pop_bounded (t : Fin n) (x : Nat) (hr : Reach prog (init n) s)
    {σ : Trace n} {m : Nat}
    (ha : Awaited prog (fun s => popped (s.cpu t) x) (fun _ j => j = t) s σ m) :
    m ≤ CALLOUT_POP_MAX := by
  have h1 := (pop_ranked t x).bound hr rfl ha
  have h2 : ftail (s.cpu t) ≤ 16 := by
    unfold ftail
    by_cases h1 : 75 ≤ (s.cpu t).pc
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : 57 ≤ (s.cpu t).pc
      · simp only [h1, h2, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]; omega
  unfold CALLOUT_POP_MAX; omega

/-! No `sorry` beneath the theorems. -/

/-- info: 'Time.Callout.cancel_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_rounds

/-- info: 'Time.Callout.pop_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_bounded

end Time.Callout
