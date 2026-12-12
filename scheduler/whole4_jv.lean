-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_ju

/-!
# scheduler/whole4_jv.lean

ROOT LIVENESS WITH LENDERS BESIDE THE LOOP: THE RANKING AND THE FOUR
BOUNDS (Linear PEB-1179) of scheduler/whole4_jt.lean:
`joint_claim_bounded`, `joint_claim_from_work`, `joint_claim_in_pass`,
`joint_claim_fair`. (`joint_claimed_running` and `joint_pick_best`
are scheduler/whole4_ju.lean's.) At most NCPU = 4 CPUs, NWORK = 8,
NPRIO = 4, any number of lenders, SC.

How. scheduler/root_live4.lean's ranking (`LMeas`) with the joined
system's parts:

* in a pass that has the queue's round ahead (`willClaim`), the
  pass's measure with lenders, `jmu LPLAIN`;
* elsewhere in `schedule`, that, the way back to the drain and a
  whole pass;
* outside, the clock or `jwrk` (scheduler/whole4_js.lean) and a
  whole pass.

A pass that has the round ahead keeps it until the claim
(root_live4's `will_step`, reused as it stands: its hypotheses are
whole4_ju.lean's `jqfacts`, `jscan_reach`, `jpick_reach`,
`jid_reach`). A lender's step moves no CPU's pc or locals, so it
neither ends such a pass nor begins one; what it does to the
measure is whole4_jl.lean's and whole4_js.lean's lemmas, gathered
here as one step lemma for each part (`jmu_step`, `jwrk_step`).
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## One step, by part -/

/-- A step of anyone but CPU `d` leaves `d`'s pc and locals. -/
theorem jact_cpu_other {y : Joint n m} {d : Fin n} {a : Fin n ⊕ Fin m} (v : Nat)
    (h : a ≠ .inl d) : (jact y a v).p.cpu d = y.p.cpu d := by
  cases a with
  | inl k =>
    show (step prog y.p k v).cpu d = y.p.cpu d
    exact step_cpu_other prog y.p k d v (fun e => h (by rw [e]))
  | inr j =>
    show (if (y.ag j).pc = LRET then lcall y j else lstep y j v).p.cpu d = _
    split <;> rfl

/-- **One step and the pass's measure**: in a pass before and after,
the pass's locals stay as it leaves them, no step of a CPU or a
lender raises the measure, and a step of the one waited on lowers
it. -/
theorem jmu_step (hn : n ≤ Scheduler.Loop.NCPU) {y : Joint n m} (hr : JReach y) (d : Fin n)
    (a : Fin n ⊕ Fin m) (v : Nat) (hloc : LocalInv (y.p.cpu d)) (hP : inSched (y.p.cpu d).pc)
    (hP' : inSched ((jact y a v).p.cpu d).pc) :
    LocalInv ((jact y a v).p.cpu d) ∧ jmu LPLAIN (jact y a v) d ≤ jmu LPLAIN y d ∧
      (JAw d y a → jmu LPLAIN (jact y a v) d < jmu LPLAIN y d) := by
  cases a with
  | inl k =>
    by_cases hk : k = d
    · subst hk
      obtain ⟨hl, h1, h2⟩ := jmu_own lplain_ok lplain_core hn hr k v hloc hP hP'
      refine ⟨hl, h1, fun hA => ?_⟩
      have := h2 hA
      rw [charge_lplain] at this
      show jmu LPLAIN { y with p := step prog y.p k v } k < jmu LPLAIN y k
      omega
    · obtain ⟨h1, h2⟩ := jmu_cpu lplain_ok lplain_core hn hr d k hk v
      refine ⟨by rw [jact_cpu_other v (fun e => hk (Sum.inl.inj e))]; exact hloc, h1, fun hA => ?_⟩
      have := h2 hA
      rw [charge_lplain] at this
      show jmu LPLAIN { y with p := step prog y.p k v } d < jmu LPLAIN y d
      omega
  | inr j =>
    refine ⟨by rw [jact_cpu_other v (by simp)]; exact hloc, ?_⟩
    by_cases hp : (y.ag j).pc = LRET
    · have e : jact y (.inr j) v = lcall y j := by
        show (if (y.ag j).pc = LRET then lcall y j else lstep y j v) = _
        rw [ite_eq_left hp]
      rw [e, jmu_lcall d j hp]
      exact ⟨Nat.le_refl _, fun hA => absurd hA.2.2.1 (by rw [hp]; decide)⟩
    · have e : jact y (.inr j) v = lstep y j v := by
        show (if (y.ag j).pc = LRET then lcall y j else lstep y j v) = _
        rw [ite_eq_right hp]
      rw [e]
      obtain ⟨h1, h2⟩ := jmu_lender lplain_ok lplain_core hn hr d j v hp
      refine ⟨h1, fun hA => ?_⟩
      have := h2 hA
      rw [lcharge_lplain] at this
      omega

/-- **One step and `jwrk`**: outside `schedule` before and after, no
step raises it and a step of the one waited on lowers it; the
discipline's choice at 21 and 81 is the hypothesis. -/
theorem jwrk_step (hn : n ≤ Scheduler.Loop.NCPU) {y : Joint n m} (hr : JReach y) (d : Fin n)
    (a : Fin n ⊕ Fin m) (v : Nat) (h82 : (y.p.cpu d).pc ≤ 82)
    (hv : a = .inl d → atMore (y.p.cpu d).pc → v ≠ 1)
    (hP' : ((jact y a v).p.cpu d).pc ≠ 83) :
    jwrk (jact y a v) ((jact y a v).p.cpu d) ≤ jwrk y (y.p.cpu d) ∧
      (JAw d y a → jwrk (jact y a v) ((jact y a v).p.cpu d) < jwrk y (y.p.cpu d)) := by
  cases a with
  | inl k =>
    by_cases hk : k = d
    · subst hk
      exact jwrk_own hn hr k v h82 (hv rfl) hP'
    · rw [jact_cpu_other v (fun e => hk (Sum.inl.inj e))]
      exact jwrk_cpu hn hr d k hk v h82
  | inr j =>
    rw [jact_cpu_other v (by simp)]
    by_cases hp : (y.ag j).pc = LRET
    · have e : jact y (.inr j) v = lcall y j := by
        show (if (y.ag j).pc = LRET then lcall y j else lstep y j v) = _
        rw [ite_eq_left hp]
      rw [e, jwrk_lcall d j hp]
      exact ⟨Nat.le_refl _, fun hA => absurd hA.2.2.1 (by rw [hp]; decide)⟩
    · have e : jact y (.inr j) v = lstep y j v := by
        show (if (y.ag j).pc = LRET then lcall y j else lstep y j v) = _
        rw [ite_eq_right hp]
      rw [e]
      exact jwrk_lender hn hr d j v hp

/-! ## The ranking -/

/-- `r` is `d`'s ranking for claiming from its queue, in a state the
joined system reaches: the pass's own where the queue's round is
ahead; elsewhere in `schedule` that, the way back to the drain and
a whole pass; outside, the way to the drain and a whole pass. -/
def JLMeas (TS : Nat) (d : Fin n) (pin : Bool) (c : Clock n) (y : Joint n m) (r : Nat) : Prop :=
  JReach y ∧
  (willClaim pin (y.p.cpu d) → r = jmu LPLAIN y d) ∧
  (inSched (y.p.cpu d).pc → ¬ willClaim pin (y.p.cpu d) →
    r = jmu LPLAIN y d + (TS + WORK_L (n + m) + 1) + SCHED_MAX_L (n + m)) ∧
  (¬ inSched (y.p.cpu d).pc →
    r = (if c d < TS then TS - c d + (WORK_L (n + m) + 1) else jwrk y (y.p.cpu d)) +
      SCHED_MAX_L (n + m))

theorem jmu_pos {y : Joint n m} {d : Fin n} (hS : inSched (y.p.cpu d).pc) :
    0 < jmu LPLAIN y d := by
  unfold jmu
  have := rest_pos (K := LPLAIN) (n := n + m) hS
  omega

theorem jlmeas_pos {TS : Nat} {d : Fin n} {pin : Bool} {c : Clock n} {y : Joint n m} {r : Nat}
    (hm : JLMeas TS d pin c y r) : 0 < r := by
  obtain ⟨-, h1, h2, h3⟩ := hm
  by_cases hS : inSched (y.p.cpu d).pc
  · have := jmu_pos (y := y) hS
    by_cases hA : willClaim pin (y.p.cpu d)
    · rw [h1 hA]; exact this
    · rw [h2 hS hA]; omega
  · have := jwrk_pos y (y.p.cpu d)
    rw [h3 hS]; split <;> omega

/-- One step and the ranking, the queue due by the limit a pass read
(root_live4.lean, `DueL`): no allowed step of a
CPU or a lender raises it and a step of the one waited on lowers
it, but for the claim itself, the step of `d`'s compare-and-swap in
a pass that had the queue's round ahead. -/
theorem jlmeas_step (hn : n ≤ Scheduler.Loop.NCPU) {TS : Nat} {c0 c c' : Clock n} {d : Fin n}
    {pin : Bool} {r : Nat} {y : Joint n m}
    (hr : Actors.PReach jact (jsched TS) c0 (jinit n m) c y) (a : Fin n ⊕ Fin m) (v : Nat)
    (hok : (jsched TS : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n)).ok c y a v)
    (hnx : (jsched TS : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n)).next c y a v c')
    (hB : DueL d (qOf d pin) y.p) (hm : JLMeas TS d pin c y r) :
    (a = .inl d ∧ (y.p.cpu d).pc = 195 ∧ willClaim pin (y.p.cpu d) ∧
        Claimed d (jact y a v).p) ∨
    ∃ r', JLMeas TS d pin c' (jact y a v) r' ∧ r' ≤ r ∧ (JAw d y a → r' < r) := by
  obtain ⟨hR, m1, m2, m3⟩ := hm
  have hR' : JReach (jact y a v) := jact_reach hR a v
  have hL := jlink hn hR
  have hlt := jpc_lt hn hR d
  -- where `d` can go in one step
  have own : a = .inl d → (jact y a v).p.cpu d = (step prog y.p d v).cpu d := fun e => by
    subst e; rfl
  by_cases hS : inSched (y.p.cpu d).pc
  · obtain ⟨hloc, -⟩ := jsched_reach hn hR d hS
    have hstep : inSched ((jact y a v).p.cpu d).pc →
        jmu LPLAIN (jact y a v) d ≤ jmu LPLAIN y d ∧
          (JAw d y a → jmu LPLAIN (jact y a v) d < jmu LPLAIN y d) :=
      fun hS' => (jmu_step hn hR d a v hloc hS hS').2
    by_cases hA : willClaim pin (y.p.cpu d)
    · have e := m1 hA
      have hA' : (a = .inl d ∧ (y.p.cpu d).pc = 195 ∧ Claimed d (jact y a v).p) ∨
          willClaim pin ((jact y a v).p.cpu d) := by
        by_cases had : a = .inl d
        · rw [own had]
          rcases will_step (jqfacts hn hR) d v pin (jid_reach hR d) (jpick_reach hn hr d)
              (jscan_reach hn hR d) hB hA with ⟨h195, hc⟩ | hw
          · refine Or.inl ⟨had, h195, ?_⟩
            subst had; exact hc
          · exact Or.inr hw
        · rw [jact_cpu_other v had]; exact Or.inr hA
      rcases hA' with ⟨had, h195, hc⟩ | hA'
      · exact Or.inl ⟨had, h195, hA, hc⟩
      · obtain ⟨hle, hlt1⟩ := hstep hA'.sched
        exact Or.inr ⟨_, ⟨hR', fun _ => rfl, fun _ h => absurd hA' h,
          fun h => absurd hA'.sched h⟩, by omega, fun ha => by have := hlt1 ha; omega⟩
    · refine Or.inr ?_
      have e := m2 hS hA
      by_cases hS' : inSched ((jact y a v).p.cpu d).pc
      · obtain ⟨hle, hlt1⟩ := hstep hS'
        have hle2 := (jsched_reach hn hR d hS).2
        by_cases hA' : willClaim pin ((jact y a v).p.cpu d)
        · exact ⟨_, ⟨hR', fun _ => rfl, fun _ h => absurd hA' h, fun h => absurd hS' h⟩,
            by omega, fun ha => by have := hlt1 ha; omega⟩
        · exact ⟨_, ⟨hR', fun h => absurd h hA', fun _ _ => rfl, fun h => absurd hS' h⟩,
            by omega, fun ha => by have := hlt1 ha; omega⟩
      · have had : a = .inl d := by
          apply Classical.byContradiction
          intro hne
          rw [jact_cpu_other v hne] at hS'
          exact hS' hS
        have h82' : ((jact y a v).p.cpu d).pc ≤ 82 := by
          rw [own had]
          rcases (flow hL d v hlt).2 (by unfold inSched at hS; omega) with h1 | h1
          · rw [own had] at hS'; exact absurd h1 hS'
          · omega
        have hpos := jmu_pos (y := y) hS
        have hw := jwrk_le hn hR' d h82'
        refine ⟨_, ⟨hR', fun h => absurd h.sched hS', fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
        refine lt_both' ?_
        split <;> omega
  · refine Or.inr ?_
    have h82 : (y.p.cpu d).pc ≤ 82 := by unfold inSched at hS; omega
    have e := m3 hS
    have hclk : c d ≤ c' d ∧ (JAw d y a → c d < c' d) := by
      rcases hnx d with ⟨hdk, hrs⟩ | h
      · unfold atReset at hrs; omega
      · exact h
    have hpc' : ((jact y a v).p.cpu d).pc ≤ 83 := by
      by_cases had : a = .inl d
      · rw [own had]; exact (flow hL d v hlt).1 h82
      · rw [jact_cpu_other v had]; omega
    have hwp := jwrk_pos y (y.p.cpu d)
    by_cases h83 : ((jact y a v).p.cpu d).pc = 83
    · have hA' : willClaim pin ((jact y a v).p.cpu d) := Or.inl (by omega)
      have hM : jmu LPLAIN (jact y a v) d = SCHED_MAX_L (n + m) :=
        jmu_entry (K := LPLAIN) d h83
      refine ⟨_, ⟨hR', fun _ => rfl, fun _ h => absurd hA' h, fun h => absurd hA'.sched h⟩, ?_⟩
      refine lt_both' ?_
      rw [e, hM]; split <;> omega
    · have h82' : ((jact y a v).p.cpu d).pc ≤ 82 := by omega
      have hS' : ¬ inSched ((jact y a v).p.cpu d).pc := by unfold inSched; omega
      have hw := jwrk_le hn hR' d h82'
      refine ⟨_, ⟨hR', fun h => absurd h.sched hS', fun h => absurd h hS', fun _ => rfl⟩, ?_⟩
      rw [e]
      by_cases hm1 : c d < TS
      · simp only [hm1, ↓reduceIte]
        by_cases hm2 : c' d < TS
        · simp only [hm2, ↓reduceIte]
          exact ⟨by omega, fun ha => by have := hclk.2 ha; omega⟩
        · simp only [hm2, ↓reduceIte]
          exact ⟨by omega, fun _ => by omega⟩
      · have hm2 : ¬ c' d < TS := by omega
        simp only [hm1, hm2, ↓reduceIte]
        have := jwrk_step hn hR d a v h82 (fun had ha => hok.1 d had ha (by omega)) h83
        exact ⟨by omega, fun ha => by have := this.2 ha; omega⟩

/-- The ranking is one, on the schedules `jsched TS` allows. -/
theorem jlive_ranked (hn : n ≤ Scheduler.Loop.NCPU) (TS : Nat) (c0 : Clock n) (d : Fin n)
    (pin : Bool) :
    Actors.PRanked jact (jsched TS) c0 (jinit n m) (JStarved d (qOf d pin)) (JAw d)
      (JLMeas TS d pin) where
  pos := fun _ _ hm => jlmeas_pos hm
  step := by
    intro c c' y r a v hr hP hm hok hnx hP'
    rcases jlmeas_step hn hr a v hok hnx hP.1 hm with ⟨-, -, -, hc⟩ | h
    · exact absurd hc hP'.2
    · exact h

/-- Every state the joined system reaches has a ranking, within the
bound; within a pass's own where the queue's round is ahead. -/
theorem jlmeas_reach (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (pin : Bool) (TS : Nat)
    (c : Clock n) {y : Joint n m} (hR : JReach y) :
    ∃ r, JLMeas TS d pin c y r ∧ r ≤ LIVE_MAX_L (n + m) TS ∧
      (willClaim pin (y.p.cpu d) → r ≤ SCHED_MAX_L (n + m)) ∧
      (¬ inSched (y.p.cpu d).pc → r ≤ TS + WORK_L (n + m) + 1 + SCHED_MAX_L (n + m)) := by
  by_cases hS : inSched (y.p.cpu d).pc
  · have hle := (jsched_reach hn hR d hS).2
    by_cases hA : willClaim pin (y.p.cpu d)
    · exact ⟨_, ⟨hR, fun _ => rfl, fun _ h => absurd hA h, fun h => absurd hS h⟩,
        by unfold LIVE_MAX_L; omega, fun _ => hle, fun h => absurd hS h⟩
    · exact ⟨_, ⟨hR, fun h => absurd h hA, fun _ _ => rfl, fun h => absurd hS h⟩,
        by unfold LIVE_MAX_L; omega, fun h => absurd h hA, fun h => absurd hS h⟩
  · have h82 : (y.p.cpu d).pc ≤ 82 := by
      have := jpc_lt hn hR d; unfold inSched at hS; omega
    have hw := jwrk_le hn hR d h82
    have hb : (if c d < TS then TS - c d + (WORK_L (n + m) + 1) else jwrk y (y.p.cpu d)) ≤
        TS + WORK_L (n + m) + 1 := by
      split <;> omega
    exact ⟨_, ⟨hR, fun h => absurd h.sched hS, fun h => absurd h hS, fun _ => rfl⟩,
      by unfold LIVE_MAX_L; omega, fun h => absurd h.sched hS, fun _ => by omega⟩

/-- A run this discipline allows is one the tick's allows. -/
theorem jsched_tick {TS : Nat} {c0 c : Clock n} {y : Joint n m}
    (hr : Actors.PReach jact (jsched TS) c0 (jinit n m) c y) :
    Actors.PReach jact (jtick TS) c0 (jinit n m) c y := by
  induction hr with
  | refl => exact .refl
  | next a v _ hok hnx ih => exact ih.next a v hok.1 hnx

/-! ## The theorems -/

/-- **L1, THE ROOT GUARANTEE WITH LENDERS BESIDE THE LOOP**
(scheduler/whole4_jt.lean's `JointClaimBounded`). -/
theorem joint_claim_bounded : JointClaimBounded n m := by
  intro hn d pin TS c0 c x hr σ k hd ha
  have hR : JReach x := jreach_of_actors .init hr.reach
  obtain ⟨r, hm, hle, -⟩ := jlmeas_reach hn d pin TS c hR
  exact Nat.le_trans ((jlive_ranked hn TS c0 d pin).bound hr hm hd ha) hle

/-- **L2, FROM A THREAD'S OWN WORK** (`JointClaimFromWork`). -/
theorem joint_claim_from_work : JointClaimFromWork n m := by
  intro hn d pin TS c0 c x hr hS σ k hd ha
  have hR : JReach x := jreach_of_actors .init hr.reach
  obtain ⟨r, hm, -, -, hle⟩ := jlmeas_reach hn d pin TS c hR
  exact Nat.le_trans ((jlive_ranked hn TS c0 d pin).bound hr hm hd ha) (hle hS)

/-- **L3, FROM A PASS WITH THE QUEUE'S ROUND AHEAD**
(`JointClaimInPass`). -/
theorem joint_claim_in_pass : JointClaimInPass n m := by
  intro hn d pin TS c0 c x hr hA σ k hd ha
  have hR : JReach x := jreach_of_actors .init hr.reach
  obtain ⟨r, hm, -, hle, -⟩ := jlmeas_reach hn d pin TS c hR
  exact Nat.le_trans ((jlive_ranked hn TS c0 d pin).bound hr hm hd ha) (hle hA)

/-- **L4, UNDER A SCHEDULER** (`JointClaimFair`). -/
theorem joint_claim_fair : JointClaimFair n m := by
  intro hn d pin TS F c0 c x hr hP σ hd hF hlen
  have hR : JReach x := jreach_of_actors .init hr.reach
  obtain ⟨r, hm, hle, -⟩ := jlmeas_reach hn d pin TS c hR
  exact (jlive_ranked hn TS c0 d pin).fair_exit (jwaits hn .init d _) r c x σ hr hP hm hd hF
    (Nat.le_trans (Nat.mul_le_mul_left F hle) hlen)

/-- info: 'Scheduler.Whole4.joint_claim_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_claim_bounded

/-- info: 'Scheduler.Whole4.joint_claim_from_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_claim_from_work

/-- info: 'Scheduler.Whole4.joint_claim_in_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_claim_in_pass

/-- info: 'Scheduler.Whole4.joint_claim_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_claim_fair

end Scheduler.Whole4
