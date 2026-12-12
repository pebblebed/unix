-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jw
import scheduler.whole4_fair

/-!
# scheduler/whole4_jy.lean

A PASS ENDS UNDER A FAIR SCHEDULE, WITH LENDERS BESIDE THE LOOP
(Linear PEB-1165, piece D4): scheduler/whole4_jq.lean's J4.

    joint_schedule_fair   n ≤ NCPU = 4 CPUs, any number m of
                          lenders (NWORK = 8, NPRIO = 4): if every
                          CPU and every lender takes a step in every
                          F consecutive steps, a CPU that has
                          entered its pass (83) in a reachable state
                          of the joined system has left it within
                          F * SCHED_MAX_L (n + m) steps

## How

model/Actors.lean's `fair_exit`, as scheduler/whole3_ql.lean's
`schedule_fair` has it for the loop before, from two things:

    jranked   the pass's measure at LPLAIN (a lender's tenure,
              nothing charged; `lplain_ok`: LPLAIN satisfies
              Costs.OK) is a ranking: positive in the pass, raised
              by no step, lowered by every step of whoever the CPU
              waits on (scheduler/whole4_jl.lean's `jmu_own`,
              `jmu_cpu`, `jmu_lender`, `jmu_lcall`)
    jwaits    someone is always waited on (`jawaited_exists`: the
              holder of the ticket being served, a CPU or a lender,
              by scheduler/whole4_jf.lean's `jcovered`; the pusher
              of a PENDING link; the CPU itself) and stays waited
              on until it moves (scheduler/whole4_fair.lean's
              `waits_of`, with lenders: no lender's step moves an
              owner word whose ticket another holds, or a wake
              link)

How a run of the kernel is read as one of these, and the over-count
in F and in the constant: scheduler/whole4_jq.lean, "Under a
schedule (J4)".

J4 is stated from a pass's ENTRY (pc 83), where the measure is the
constant and the pass's locals are trivially as it leaves them.
scheduler/whole4_js.lean's `jsched_reach` has both of every state
the joined system reaches inside a pass, so the tick's bounds there
(Linear PEB-1180) start from any state and do not need the entry.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

theorem lplain_ok : LPLAIN.OK := ⟨by decide, by decide⟩

theorem lplain_core : LENDER_TENURE_MAX ≤ LPLAIN.core := Nat.le_refl _

theorem charge_lplain (c : Cpu) : charge LPLAIN c = 0 := by
  unfold charge LPLAIN; (repeat' split) <;> rfl

theorem lcharge_lplain (c : Cpu) : lcharge LPLAIN c = 0 := by
  unfold lcharge LPLAIN; (repeat' split) <;> rfl

/-- What the joined system reaches from a state it reaches, it
reaches. -/
theorem jreach_of_actors {x0 y : Joint n m} (h0 : JReach x0)
    (h : Actors.Reach jact x0 y) : JReach y := by
  induction h with
  | refl => exact h0
  | next a v _ ih => exact jact_reach ih a v

/-- While a CPU holds the ticket being served, no lender's step moves
its queue's owner word. -/
theorem owner_stable_lender_cpu {x : Joint n m} (hr : JReach x) (k : Fin n) {q : Nat}
    (held : HoldsTicket (x.p.cpu k) q (x.p.g "lk_owner" q)) (j : Fin m) (v : Nat) :
    (lstep x j v).p.g "lk_owner" q = x.p.g "lk_owner" q := by
  have js := jsafe_reach hr
  by_cases hrel : (x.ag j).pc = 89 ∨ (x.ag j).pc = 108 ∨ (x.ag j).pc = 143
  · obtain ⟨hown, _⟩ := lender_release (x := x) j v hrel q
    by_cases hq : q = (x.ag j).l "q"
    · exfalso
      have hc46 : lph (x.ag j).pc = 46 := by rcases hrel with h | h | h <;> simp [lph, h]
      have hjtk := (lender_lock js j).2 hc46
      exact cpu_lender_distinct js k j held ⟨by rw [hc46]; decide, hq.symm, by rw [hq]; exact hjtk⟩
    · rw [ite_eq_right hq] at hown; exact hown
  · exact lender_owner_keep (x := x) j v (lpath_reach hr j) (by omega) q

/-- A link has one pusher, of the loop with lenders. -/
theorem jlinker_unique (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x)
    (j k : Fin n) (τ : Nat) (hj : linking (x.p.cpu j) τ) (hk : linking (x.p.cpu k) τ) : j = k := by
  obtain ⟨L, S, jw, _, _, _⟩ := rel_jreach hn hr
  exact jw.lnk1 j k τ hj hk

/-! ## Someone is always awaited -/

theorem JAw_inl (d k : Fin n) (x : Joint n m) : JAw d x (.inl k) = Aw d x.p k := rfl

/-- **Someone is awaited**: a ticket ahead has its holder, a CPU or a
lender; a PENDING link its pusher; otherwise the CPU itself. -/
theorem jawaited_exists (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x)
    (d : Fin n) : ∃ a, JAw d x a := by
  have F := pfacts hr
  by_cases c1 : inTenure (x.p.cpu d).pc ∧ x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d)
  · have hb := held_bounds_of F.safe (holds_self c1.1)
    rcases jcovered hr (lq (x.p.cpu d)) (x.p.g "lk_owner" (lq (x.p.cpu d))) (Nat.le_refl _)
        (by have := c1.2; omega) with ⟨k, hk⟩ | ⟨j, hj⟩
    · exact ⟨.inl k, by rw [JAw_inl, Aw_lock d k c1]; exact hk⟩
    · exact ⟨.inr j, c1.1, c1.2, hj⟩
  · by_cases c2 : (90 ≤ (x.p.cpu d).pc ∧ (x.p.cpu d).pc ≤ 93) ∧
        x.p.g "wnext" ((x.p.cpu d).l "wc") = PENDING
    · obtain ⟨k, hk⟩ := (jlink hn hr).linker d c2.1.1 c2.1.2 c2.2
      exact ⟨.inl k, by rw [JAw_inl, Aw_pend d k c1 c2]; exact hk⟩
    · exact ⟨.inl d, by rw [JAw_inl, Aw_self d d c1 c2]⟩

/-- **Someone is waited on, and stays waited on until it moves.** -/
theorem jwaits (hn : n ≤ Scheduler.Loop.NCPU) {x0 : Joint n m} (h0 : JReach x0) (d : Fin n)
    (P : Joint n m → Prop) : Actors.Waits jact x0 P (JAw d) where
  some := fun hr _ => jawaited_exists hn (jreach_of_actors h0 hr) d
  stable := by
    intro y a b v hry _ hA hba _
    have hr := jreach_of_actors h0 hry
    have F := pfacts hr
    have js := jsafe_reach hr
    have hL := jlink hn hr
    -- the facts the cases share, by who moves
    cases b with
    | inl j =>
      have hcpu : ∀ i, i ≠ j → (jact y (.inl j) v).p.cpu i = y.p.cpu i := fun i hi =>
        step_cpu_other prog y.p j i v hi
      have hag : (jact y (.inl j) v).ag = y.ag := rfl
      have hg : (jact y (.inl j) v).p.g = (step prog y.p j v).g := rfl
      by_cases c1 : inTenure (y.p.cpu d).pc ∧ y.p.g "lk_owner" (lq (y.p.cpu d)) ≠ ltk (y.p.cpu d)
      · -- `d` spins behind the holder `a`
        have hown : (step prog y.p j v).g "lk_owner" (lq (y.p.cpu d)) =
            y.p.g "lk_owner" (lq (y.p.cpu d)) := by
          cases a with
          | inl k =>
            rw [JAw_inl, Aw_lock d k c1] at hA
            have hjk : j ≠ k := fun e => hba (by rw [e])
            exact served_owner_stable_of v hjk F.safe hA
          | inr l => exact owner_stable_cpu hr l hA.2.2 j v
        have hgoal : inTenure ((step prog y.p j v).cpu d).pc ∧
            lq ((step prog y.p j v).cpu d) = lq (y.p.cpu d) ∧
            ltk ((step prog y.p j v).cpu d) = ltk (y.p.cpu d) := by
          by_cases hjd : j = d
          · subst hjd
            have hd := holds_self c1.1
            have hb := held_bounds_of F.safe hd
            have hd' := keep_issued j j v _ _ F.safe hd (by rw [hown]; exact hb.1)
            exact holds_tenure.1 hd'
          · rw [step_cpu_other prog y.p j d v (Ne.symm hjd)]
            exact ⟨c1.1, rfl, rfl⟩
        obtain ⟨g1, g2, g3⟩ := hgoal
        have c1' : inTenure ((jact y (.inl j) v).p.cpu d).pc ∧
            (jact y (.inl j) v).p.g "lk_owner" (lq ((jact y (.inl j) v).p.cpu d)) ≠
              ltk ((jact y (.inl j) v).p.cpu d) := by
          show inTenure ((step prog y.p j v).cpu d).pc ∧
            (step prog y.p j v).g "lk_owner" (lq ((step prog y.p j v).cpu d)) ≠
              ltk ((step prog y.p j v).cpu d)
          rw [g2, g3, hown]; exact ⟨g1, c1.2⟩
        cases a with
        | inl k =>
          rw [JAw_inl, Aw_lock d k c1] at hA
          have hjk : j ≠ k := fun e => hba (by rw [e])
          rw [JAw_inl, Aw_lock d k c1', hcpu k (Ne.symm hjk)]
          show HoldsTicket (y.p.cpu k) (lq ((step prog y.p j v).cpu d))
            ((step prog y.p j v).g "lk_owner" (lq ((step prog y.p j v).cpu d)))
          rw [g2, hown]; exact hA
        | inr l =>
          refine ⟨c1'.1, c1'.2, ?_⟩
          show lholds (y.ag l) (lq ((step prog y.p j v).cpu d))
            ((step prog y.p j v).g "lk_owner" (lq ((step prog y.p j v).cpu d)))
          rw [g2, hown]; exact hA.2.2
      · -- `a` is a CPU of the loop
        cases a with
        | inr l => exact absurd ⟨hA.1, hA.2.1⟩ c1
        | inl k =>
          have hjk : j ≠ k := fun e => hba (by rw [e])
          have hck : (step prog y.p j v).cpu k = y.p.cpu k := step_cpu_other prog y.p j k v (Ne.symm hjk)
          by_cases c2 : (90 ≤ (y.p.cpu d).pc ∧ (y.p.cpu d).pc ≤ 93) ∧
              y.p.g "wnext" ((y.p.cpu d).l "wc") = PENDING
          · rw [JAw_inl, Aw_pend d k c1 c2] at hA
            have hgoal : (90 ≤ ((step prog y.p j v).cpu d).pc ∧ ((step prog y.p j v).cpu d).pc ≤ 93) ∧
                ((step prog y.p j v).cpu d).l "wc" = (y.p.cpu d).l "wc" ∧
                (step prog y.p j v).g "wnext" ((y.p.cpu d).l "wc") = PENDING := by
              by_cases hjd : j = d
              · subst hjd
                obtain ⟨p1, p2, p3⟩ := pend_step hL j v c2.1 c2.2
                exact ⟨p1, p2, by rw [p3]; exact c2.2⟩
              · rw [step_cpu_other prog y.p j d v (Ne.symm hjd)]
                refine ⟨c2.1, rfl, ?_⟩
                rw [wnext_step j v]
                have h79 : ¬ ((y.p.cpu j).pc = 79 ∧ (y.p.cpu d).l "wc" = (y.p.cpu j).l "t") := fun h =>
                  hjk (jlinker_unique hn hr j k _ ⟨h.2.symm, h.1⟩ hA)
                rw [ite_eq_right h79]
                split
                · rfl
                · exact c2.2
            obtain ⟨g1, g2, g3⟩ := hgoal
            have n1 : ¬ (inTenure ((step prog y.p j v).cpu d).pc ∧
                (step prog y.p j v).g "lk_owner" (lq ((step prog y.p j v).cpu d)) ≠
                  ltk ((step prog y.p j v).cpu d)) := fun h => by
              have := h.1; unfold inTenure at this; omega
            show Aw d (step prog y.p j v) k
            rw [Aw_pend d k n1 ⟨g1, by rw [g2]; exact g3⟩, hck, g2]
            exact hA
          · rw [JAw_inl, Aw_self d k c1 c2] at hA
            subst hA
            have hcd : (step prog y.p j v).cpu k = y.p.cpu k := hck
            have n1 : ¬ (inTenure ((step prog y.p j v).cpu k).pc ∧
                (step prog y.p j v).g "lk_owner" (lq ((step prog y.p j v).cpu k)) ≠
                  ltk ((step prog y.p j v).cpu k)) := by
              rw [hcd]
              intro h
              have ht : y.p.g "lk_owner" (lq (y.p.cpu k)) = ltk (y.p.cpu k) := by
                apply Classical.byContradiction
                intro hne; exact c1 ⟨h.1, hne⟩
              have held : HoldsTicket (y.p.cpu k) (lq (y.p.cpu k))
                  (y.p.g "lk_owner" (lq (y.p.cpu k))) := by rw [ht]; exact holds_self h.1
              exact h.2 (by rw [served_owner_stable_of v hjk F.safe held, ht])
            have n2 : ¬ ((90 ≤ ((step prog y.p j v).cpu k).pc ∧ ((step prog y.p j v).cpu k).pc ≤ 93) ∧
                (step prog y.p j v).g "wnext" (((step prog y.p j v).cpu k).l "wc") = PENDING) := by
              rw [hcd]
              intro h
              have hv := h.2
              rw [wnext_step j v] at hv
              by_cases h77 : (y.p.cpu j).pc = 77 ∧ (y.p.cpu k).l "wc" = (y.p.cpu j).l "t"
              · exact hL.fresh k j h.1.1 h.1.2 h77.1 h77.2
              · by_cases h79 : (y.p.cpu j).pc = 79 ∧ (y.p.cpu k).l "wc" = (y.p.cpu j).l "t"
                · rw [ite_eq_right h77, ite_eq_left h79] at hv
                  exact hL.wp j h79.1 hv
                · rw [ite_eq_right h77, ite_eq_right h79] at hv
                  exact c2 ⟨h.1, hv⟩
            show Aw k (step prog y.p j v) k
            rw [Aw_self k k n1 n2]
    | inr j' =>
      by_cases hp : (y.ag j').pc = LRET
      · have e : jact y (.inr j') v = lcall y j' := by
          show (if (y.ag j').pc = LRET then lcall y j' else lstep y j' v) = _
          rw [ite_eq_left hp]
        rw [e]
        cases a with
        | inl k => exact hA
        | inr l =>
          have hl : l ≠ j' := fun e' => hba (by rw [e'])
          have hag : (lcall y j').ag l = y.ag l := by
            show upd y.ag j' { y.ag j' with pc := 3 } l = _; rw [upd_ne _ _ _ _ hl]
          refine ⟨hA.1, hA.2.1, ?_⟩
          rw [hag]; exact hA.2.2
      · have e : jact y (.inr j') v = lstep y j' v := by
          show (if (y.ag j').pc = LRET then lcall y j' else lstep y j' v) = _
          rw [ite_eq_right hp]
        rw [e]
        have hcpu : (lstep y j' v).p.cpu = y.p.cpu := rfl
        have hw : ∀ t, (lstep y j' v).p.g "wnext" t = y.p.g "wnext" t := lstep_wnext hr j' v
        by_cases c1 : inTenure (y.p.cpu d).pc ∧ y.p.g "lk_owner" (lq (y.p.cpu d)) ≠ ltk (y.p.cpu d)
        · have hown : (lstep y j' v).p.g "lk_owner" (lq (y.p.cpu d)) =
              y.p.g "lk_owner" (lq (y.p.cpu d)) := by
            cases a with
            | inl k =>
              rw [JAw_inl, Aw_lock d k c1] at hA
              exact owner_stable_lender_cpu hr k hA j' v
            | inr l =>
              have hl : j' ≠ l := fun e' => hba (by rw [e'])
              exact owner_stable_lender hr l hA.2.2 j' hl v
          have c1' : inTenure ((lstep y j' v).p.cpu d).pc ∧
              (lstep y j' v).p.g "lk_owner" (lq ((lstep y j' v).p.cpu d)) ≠
                ltk ((lstep y j' v).p.cpu d) := by
            rw [hcpu, hown]; exact c1
          cases a with
          | inl k =>
            rw [JAw_inl, Aw_lock d k c1] at hA
            rw [JAw_inl, Aw_lock d k c1', hcpu, hown]; exact hA
          | inr l =>
            have hl : l ≠ j' := fun e' => hba (by rw [e'])
            have hag : (lstep y j' v).ag l = y.ag l := step_cpu_other RunQueue3.prog y.sa j' l v hl
            refine ⟨c1'.1, c1'.2, ?_⟩
            rw [hag, hcpu, hown]; exact hA.2.2
        · cases a with
          | inr l => exact absurd ⟨hA.1, hA.2.1⟩ c1
          | inl k =>
            by_cases c2 : (90 ≤ (y.p.cpu d).pc ∧ (y.p.cpu d).pc ≤ 93) ∧
                y.p.g "wnext" ((y.p.cpu d).l "wc") = PENDING
            · rw [JAw_inl, Aw_pend d k c1 c2] at hA
              have n1 : ¬ (inTenure ((lstep y j' v).p.cpu d).pc ∧
                  (lstep y j' v).p.g "lk_owner" (lq ((lstep y j' v).p.cpu d)) ≠
                    ltk ((lstep y j' v).p.cpu d)) := fun h => by
                rw [hcpu] at h; have := h.1; unfold inTenure at this; omega
              rw [JAw_inl, Aw_pend d k n1 (by rw [hcpu, hw]; exact c2), hcpu]
              exact hA
            · rw [JAw_inl, Aw_self d k c1 c2] at hA
              subst hA
              have n1 : ¬ (inTenure ((lstep y j' v).p.cpu k).pc ∧
                  (lstep y j' v).p.g "lk_owner" (lq ((lstep y j' v).p.cpu k)) ≠
                    ltk ((lstep y j' v).p.cpu k)) := by
                rw [hcpu]
                intro h
                have ht : y.p.g "lk_owner" (lq (y.p.cpu k)) = ltk (y.p.cpu k) := by
                  apply Classical.byContradiction
                  intro hne; exact c1 ⟨h.1, hne⟩
                have held : HoldsTicket (y.p.cpu k) (lq (y.p.cpu k))
                    (y.p.g "lk_owner" (lq (y.p.cpu k))) := by rw [ht]; exact holds_self h.1
                exact h.2 (by rw [owner_stable_lender_cpu hr k held j' v, ht])
              have n2 : ¬ ((90 ≤ ((lstep y j' v).p.cpu k).pc ∧ ((lstep y j' v).p.cpu k).pc ≤ 93) ∧
                  (lstep y j' v).p.g "wnext" (((lstep y j' v).p.cpu k).l "wc") = PENDING) := by
                rw [hcpu, hw]; exact c2
              rw [JAw_inl, Aw_self k k n1 n2]

/-! ## The ranking under a schedule -/

/-- `r` is `d`'s measure at LPLAIN, the pass's locals as it leaves
them, in a state the joined system reaches. -/
def JMeas (d : Fin n) (_ : Unit) (y : Joint n m) (r : Nat) : Prop :=
  r = jmu LPLAIN y d ∧ LocalInv (y.p.cpu d) ∧ JReach y

theorem jranked (hn : n ≤ Scheduler.Loop.NCPU) (x0 : Joint n m) (d : Fin n) :
    Actors.PRanked jact (Actors.Pace.free : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) Unit) () x0
      (fun y => inSched (y.p.cpu d).pc) (JAw d) (JMeas d) where
  pos := by
    intro _ y r _ hP hm
    obtain ⟨e, _, _⟩ := hm
    rw [e]; unfold jmu
    have := rest_pos (K := LPLAIN) (n := n + m) hP
    omega
  step := by
    intro _ _ y r a v _ hP hm _ _ hP'
    obtain ⟨e, hloc, hr⟩ := hm
    subst e
    refine ⟨jmu LPLAIN (jact y a v) d, ⟨rfl, ?_, jact_reach hr a v⟩, ?_⟩
    · cases a with
      | inl k =>
        by_cases hk : k = d
        · subst hk; exact (jmu_own lplain_ok lplain_core hn hr k v hloc hP hP').1
        · show LocalInv ((step prog y.p k v).cpu d)
          rw [step_cpu_other prog y.p k d v (Ne.symm hk)]; exact hloc
      | inr j =>
        show LocalInv ((if (y.ag j).pc = LRET then lcall y j else lstep y j v).p.cpu d)
        split <;> exact hloc
    · cases a with
      | inl k =>
        by_cases hk : k = d
        · subst hk
          obtain ⟨_, h1, h2⟩ := jmu_own lplain_ok lplain_core hn hr k v hloc hP hP'
          refine ⟨h1, fun hA => ?_⟩
          have := h2 hA
          rw [charge_lplain] at this
          show jmu LPLAIN { y with p := step prog y.p k v } k < jmu LPLAIN y k
          omega
        · obtain ⟨h1, h2⟩ := jmu_cpu lplain_ok lplain_core hn hr d k hk v
          refine ⟨h1, fun hA => ?_⟩
          have := h2 hA
          rw [charge_lplain] at this
          show jmu LPLAIN { y with p := step prog y.p k v } d < jmu LPLAIN y d
          omega
      | inr j =>
        by_cases hp : (y.ag j).pc = LRET
        · have e : jact y (.inr j) v = lcall y j := by
            show (if (y.ag j).pc = LRET then lcall y j else lstep y j v) = _
            rw [ite_eq_left hp]
          rw [e, jmu_lcall d j hp]
          refine ⟨Nat.le_refl _, fun hA => absurd hA.2.2.1 (by rw [hp]; decide)⟩
        · have e : jact y (.inr j) v = lstep y j v := by
            show (if (y.ag j).pc = LRET then lcall y j else lstep y j v) = _
            rw [ite_eq_right hp]
          rw [e]
          obtain ⟨h1, h2⟩ := jmu_lender lplain_ok lplain_core hn hr d j v hp
          refine ⟨h1, fun hA => ?_⟩
          have := h2 hA
          rw [lcharge_lplain] at this
          omega

/-- **J4, A PASS ENDS UNDER A FAIR SCHEDULE WITH LENDERS BESIDE THE
LOOP** (scheduler/whole4_jq.lean's `JointScheduleFair`). -/
theorem joint_schedule_fair : JointScheduleFair n m := by
  intro hn d x hr hp F σ hF hlen
  have hm : JMeas d () x (SCHED_MAX_L (n + m)) :=
    ⟨(jmu_entry (K := LPLAIN) d hp).symm,
      ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩, hr⟩
  exact (jranked hn x d).fair_exit (jwaits hn hr d _) _ () x σ .refl
    (by show inSched (x.p.cpu d).pc; unfold inSched; omega) hm (Actors.Paced.free jact x σ) hF hlen

/-- info: 'Scheduler.Whole4.joint_schedule_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_schedule_fair

/-- **J5, THE DRAIN IS BOUNDED BY ITS BATCH WITH LENDERS BESIDE THE
LOOP** (scheduler/whole4_jq.lean's `JointDrainBounded`; Linear
PEB-1183): the pass's measure stays above what the rest of the pass
needs (`rest_floor`) while the CPU is in its drain, so the awaited
steps taken meanwhile are within what it has above that. -/
theorem joint_drain_bounded : JointDrainBounded n m := by
  intro hn d x hr hp σ k ha
  have hm : JMeas d () x (SCHED_MAX_L (n + m)) :=
    ⟨(jmu_entry (K := LPLAIN) d hp).symm,
      ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩, hr⟩
  have := (jranked hn x d).bound_above (P' := JInDrain d) (lo := B142 LPLAIN (n + m))
    (fun y h => (show inSched (y.p.cpu d).pc from ⟨h.1, Nat.le_trans h.2 (by decide)⟩))
    (fun {_ y r} _ hP hm => by
      obtain ⟨e, -, -⟩ := hm
      have := rest_floor (K := LPLAIN) (n := n + m) (c := y.p.cpu d) hP
      rw [e]; unfold jmu; omega)
    .refl (show JInDrain d x from ⟨by omega, by omega⟩) hm (Actors.Paced.free jact x σ) ha
  unfold SCHED_MAX_L SCHED_MAX_OF at this
  unfold DRAIN_MAX_L
  omega

/-- info: 'Scheduler.Whole4.joint_drain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms joint_drain_bounded

end Scheduler.Whole4
