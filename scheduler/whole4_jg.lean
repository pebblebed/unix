-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_live

/-!
# scheduler/whole4_jg.lean

THE RANKING'S LOCK LEMMAS, OF ANY STATE WITH THE FACTS (Linear
PEB-1165, piece D4). scheduler/whole4_live.lean proves the pass's
bound of the loop alone; its lemmas at the lock take a state the
loop reaches ALONE and read three things of it. A state of the
loop with lenders beside it (scheduler/whole4_la.lean) is not such
a state and has the three things (scheduler/whole4_jf.lean). This
file is those lemmas again with the three things as a hypothesis
(`PassFacts`) and one more term in the wait.

scheduler/whole4_live.lean is NOT changed: every theorem of the
loop alone keeps its name, statement and proof. The proofs here ARE
its proofs, copied, with

    a state the loop reaches       `PassFacts s` (and, where the
                                   proof reads the state after the
                                   step, `PassFacts` of that)
    held_bounds, section_served,   their `_of` forms on the lock's
    holders_distinct,              invariant
    served_owner_stable            (scheduler/whole4_tickets.lean)
    owner_work                     `owner_work_of` on "bases are
                                   levels" (whole4_wait.lean)
    tickets_covered, at the one    `PassFacts.fresh`: a CPU not in
    place it is read               a tenure does not come to hold
                                   an outstanding ticket
    lockPart                       `lockPartE`: the same with an
                                   extra term `E` beside the CPUs'
                                   wait, for the lenders' tenures

`lockPart_other_gen` asks that the extra term does not grow (E' ≤
E); with E = E' = 0 it is `lockPart_other`.

    served_step_of, ownerCost_le_of, costAhead_le_of, wait_le_of,
    lockPart_other_gen
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n : Nat} {s : Sys n} {K : Costs}

/-- What the ranking's lock lemmas read of a state. -/
structure PassFacts (s : Sys n) : Prop where
  /-- The lock's invariant. -/
  safe : TicketsSafe s
  /-- Bases are levels. -/
  prio : PriorityInv s
  /-- A CPU outside every tenure does not, by its step, come to hold
  a ticket that was outstanding. -/
  fresh : ∀ (k : Fin n) (v q t : Nat), ¬ inTenure (s.cpu k).pc →
    HoldsTicket ((step prog s k v).cpu k) q t → s.g "lk_owner" q ≤ t → t < s.g "lk_next" q → False

theorem PassFacts.work (F : PassFacts s) {k : Fin n} {q : Nat} (v : Nat)
    (held : HoldsTicket (s.cpu k) q (s.g "lk_owner" q)) :
    0 < ownerRank (s.cpu k) ∧ ownerRank (s.cpu k) ≤ Whole3.CORE ∧
      ownerRank ((step prog s k v).cpu k) < ownerRank (s.cpu k) :=
  owner_work_of v F.prio held

/-- A ticket's tenure for its holder, with `E` more beside the CPUs'
tenures ahead. -/
def lockPartE (K : Costs) (s : Sys n) (E : Nat) (c : Cpu) : Nat :=
  if inTenure c.pc then
    (if s.g "lk_owner" (lq c) = ltk c then ownerCost K c
     else SECM c + 6 + K.record + K.drop + wait K s c + E)
  else 0

theorem lockPartE_out {E : Nat} {c : Cpu} (h : ¬ inTenure c.pc) : lockPartE K s E c = 0 := by
  simp [lockPartE, h]

theorem lockPartE_zero (c : Cpu) : lockPartE K s 0 c = lockPart K s c := by
  simp [lockPartE, lockPart]

private def secStays : List Nat := [73, 133, 182, 270]

private theorem sec_tbl : allPcs prog 284 (fun p => !decide (inSec p) || secStays.contains p)
    (fun p i => i.plain && (i.succs p).all (fun q => decide (inSec q))) = true := by
  decide +kernel

theorem ownerCost_le_of (hK : K.OK) (F : PassFacts s) {k : Fin n} {q : Nat}
    (held : HoldsTicket (s.cpu k) q (s.g "lk_owner" q)) : ownerCost K (s.cpu k) ≤ K.tenure := by
  have := (F.work 0 held).2.1
  have := hK.core
  unfold ownerCost Costs.tenure
  split <;> omega

theorem costAhead_le_of (hK : K.OK) (F : PassFacts s) (q tk : Nat) (j : Fin n) :
    costAhead K (s.g "lk_owner" q) q tk (s.cpu j) ≤ K.tenure := by
  unfold costAhead
  split
  · rename_i h
    split
    · rename_i ho
      exact ownerCost_le_of hK F (holds_tenure.2 ⟨h.1, h.2.1, ho⟩)
    · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- At most every other CPU is ahead. -/
theorem wait_le_of (hK : K.OK) (F : PassFacts s) (d : Fin n) :
    wait K s (s.cpu d) ≤ WAIT K n := by
  unfold wait WAIT
  refine cpuSum_spare (fun j => costAhead_le_of hK F _ _ j) d ?_
  simp [costAhead]

theorem served_step_of (F : PassFacts s) (k : Fin n) (v : Nat) {q : Nat}
    (held : HoldsTicket (s.cpu k) q (s.g "lk_owner" q))
    (hnr : (s.cpu k).pc ≠ 73 ∧ (s.cpu k).pc ≠ 133 ∧ (s.cpu k).pc ≠ 182 ∧ (s.cpu k).pc ≠ 270) :
    HoldsTicket ((step prog s k v).cpu k) q ((step prog s k v).g "lk_owner" q) ∧
    ownerCost K ((step prog s k v).cpu k) + 1 + charge K (s.cpu k) ≤ ownerCost K (s.cpu k) := by
  have hown := owner_keep (s := s) k v q hnr
  have hkeep := keep_issued k k v q _ F.safe held (Nat.le_of_eq hown)
  have hdec := (F.work v held).2.2
  have ht := (holds_tenure.1 held).1
  refine ⟨by rw [hown]; exact hkeep, ?_⟩
  unfold ownerCost
  by_cases hs : inSec (s.cpu k).pc
  · have hlt : (s.cpu k).pc < 284 := by unfold inSec at hs; omega
    obtain ⟨i, hi, chk⟩ := allPcs_get sec_tbl hlt (by
      simp [hs, secStays]; omega)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at chk
    have hs' := chk.2 _ (step_pc_succs (v := v) hi chk.1)
    rw [charge_sec hs hnr]
    simp only [hs, hs', ite_true]
    omega
  · rw [charge_poll ht hs]
    by_cases hc : ((s.cpu k).pc = 43 ∨ (s.cpu k).pc = 103 ∨ (s.cpu k).pc = 240) ∧
        (s.cpu k).l "es" = (s.cpu k).l "ek" ∨ ((s.cpu k).pc = 156 ∧
        (s.cpu k).l "ps" = (s.cpu k).l "pk")
    · have hs' : inSec ((step prog s k v).cpu k).pc := by
        rcases hc with ⟨hp | hp | hp, he⟩ | ⟨hp, he⟩
        all_goals
          step_simp hp prog_eq with [progL]
          simp [inSec, upd_same, he]
      simp only [hc, hs, hs', ite_true, ite_false]
      omega
    · simp only [hc, hs, ite_false]
      split <;> omega

/-- Another CPU's step at the lock `d` holds a ticket of: `d`'s part
does not grow, and falls by the step and its charge if the CPU is the
one `d` waits on. -/
theorem lockPart_other_gen (hK : K.OK) (F : PassFacts s) (d k : Fin n) (hkd : k ≠ d)
    (v : Nat) (F' : PassFacts (step prog s k v)) (E E' : Nat) (hE : E' ≤ E) :
    lockPartE K (step prog s k v) E' (s.cpu d) ≤ lockPartE K s E (s.cpu d) ∧
    (inTenure (s.cpu d).pc → s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) →
      HoldsTicket (s.cpu k) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) →
      lockPartE K (step prog s k v) E' (s.cpu d) + 1 + charge K (s.cpu k) ≤
        lockPartE K s E (s.cpu d)) := by
  by_cases hnt : ¬ inTenure (s.cpu d).pc
  · rw [lockPartE_out hnt, lockPartE_out hnt]; exact ⟨Nat.le_refl _, fun h => absurd h hnt⟩
  have ht : inTenure (s.cpu d).pc := Decidable.not_not.1 hnt
  have hd := holds_self ht
  have hother : ∀ j, j ≠ k → (step prog s k v).cpu j = s.cpu j :=
    fun j hj => step_cpu_other prog s k j v hj
  have hd' : HoldsTicket ((step prog s k v).cpu d) (lq (s.cpu d)) (ltk (s.cpu d)) := by
    rw [hother d (Ne.symm hkd)]; exact hd
  by_cases hs : s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d)
  · -- served: no other CPU moves the owner word
    have hown := served_owner_stable_of v hkd F.safe (hs ▸ hd)
    simp only [lockPartE, ht, hs, hown, ite_true, ite_false]
    exact ⟨Nat.le_refl _, fun _ h => absurd rfl h⟩
  · have hb := held_bounds_of F.safe hd
    by_cases hrel : (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 133 ∨ (s.cpu k).pc = 182 ∨
        (s.cpu k).pc = 270
    · -- a release
      have hsk : inSec (s.cpu k).pc := by unfold inSec; omega
      have htk : inTenure (s.cpu k).pc := by unfold inTenure; omega
      have hk := holds_self htk
      have hksv := section_served_of F.safe k hsk
      have hk' : ¬ inTenure ((step prog s k v).cpu k).pc := by
        rcases hrel with hp | hp | hp | hp
        all_goals
          step_simp hp prog_eq with [progL]
          simp [inTenure, upd_same]
      have hch : charge K (s.cpu k) = K.drop := by
        unfold charge
        rw [ite_eq_right (by omega), ite_eq_left hrel]
      have hown := owner_release (s := s) k v (lq (s.cpu d)) hrel
      by_cases hq : lq (s.cpu d) = lq (s.cpu k)
      · -- at `d`'s lock: `k` held the ticket served
        rw [ite_eq_left hq] at hown
        have hk0 : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d)) := by rw [hq]; exact hksv
        have hkc : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
            (s.cpu k) = ownerCost K (s.cpu k) := by
          unfold costAhead
          rw [ite_eq_left ⟨htk, hq.symm, by omega⟩, ite_eq_left hk0]
        have hpos := (F.work v (hq ▸ hksv ▸ hk : HoldsTicket (s.cpu k) (lq (s.cpu d))
          (s.g "lk_owner" (lq (s.cpu d))))).1
        have hkcost : 1 + K.drop ≤ ownerCost K (s.cpu k) := by
          unfold ownerCost; simp only [hsk, ite_true]; omega
        have hge := cpuSum_ge s.cpu
          (costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))) k
        rw [hkc] at hge
        by_cases ht' : s.g "lk_owner" (lq (s.cpu d)) + 1 = ltk (s.cpu d)
        · -- `d`'s turn
          have hnsd : ¬ inSec (s.cpu d).pc := fun h => hs (section_served_of F.safe d h).symm
          have hpl := ownerRank_poll_le ht hnsd
          have e : (step prog s k v).g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d) :=
            hown.trans ht'
          simp only [lockPartE, ht, hs, e, ite_true, ite_false]
          unfold wait
          unfold ownerCost
          simp only [hnsd, ite_false]
          rw [hch]
          constructor <;> intros <;> omega
        · -- still behind: `k`'s tenure is gone, the next is at most a tenure
          have e : (step prog s k v).g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) := by
            rw [hown]; exact ht'
          have X : wait K (step prog s k v) (s.cpu d) + (1 + K.drop) ≤ wait K s (s.cpu d) := by
            unfold wait
            rw [hown]
            refine cpuSum_drop (fun j => ?_) k (1 + K.drop) ?_
            · by_cases hj : j = k
              · subst hj
                unfold costAhead
                rw [ite_eq_right (fun h => hk' h.1)]; exact Nat.zero_le _
              · rw [hother j hj]
                unfold costAhead
                by_cases ha : inTenure (s.cpu j).pc ∧ lq (s.cpu j) = lq (s.cpu d) ∧
                    ltk (s.cpu j) < ltk (s.cpu d)
                · have hjo : ltk (s.cpu j) ≠ s.g "lk_owner" (lq (s.cpu d)) := fun e' =>
                    hj (holders_distinct_of F.safe (holds_tenure.2 ⟨ha.1, ha.2.1, e'⟩)
                      (holds_tenure.2 ⟨htk, hq.symm, hk0⟩))
                  rw [ite_eq_left ha, ite_eq_left ha, ite_eq_right hjo]
                  split
                  · rename_i e'
                    have hj' : HoldsTicket ((step prog s k v).cpu j) (lq (s.cpu d))
                        ((step prog s k v).g "lk_owner" (lq (s.cpu d))) := by
                      rw [hother j hj, hown]; exact holds_tenure.2 ⟨ha.1, ha.2.1, e'⟩
                    have := ownerCost_le_of hK F' hj'
                    rwa [hother j hj] at this
                  · exact Nat.le_refl _
                · rw [ite_eq_right ha, ite_eq_right ha]; exact Nat.le_refl _
            · unfold costAhead
              rw [ite_eq_right (fun h => hk' h.1)]
              have : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                  (s.cpu k) = ownerCost K (s.cpu k) := hkc
              unfold costAhead at this
              rw [this]; omega
          simp only [lockPartE, ht, hs, e, ite_false, ite_true]
          rw [hch]
          constructor <;> intros <;> omega
      · -- at another lock: nothing of `d`'s moves
        rw [ite_eq_right hq] at hown
        have e : (step prog s k v).g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) := by
          rw [hown]; exact hs
        have X : wait K (step prog s k v) (s.cpu d) ≤ wait K s (s.cpu d) := by
          unfold wait
          rw [hown]
          refine cpuSum_mono (fun j => ?_)
          by_cases hj : j = k
          · subst hj
            unfold costAhead
            rw [ite_eq_right (fun h => hk' h.1)]; exact Nat.zero_le _
          · rw [hother j hj]; exact Nat.le_refl _
        simp only [lockPartE, ht, hs, e, ite_false, ite_true]
        refine ⟨by omega, fun _ _ h => ?_⟩
        exact absurd ((holds_tenure.1 h).2.1) (fun e' => hq e'.symm)
    · -- no release: the owner word stands
      have hnr : (s.cpu k).pc ≠ 73 ∧ (s.cpu k).pc ≠ 133 ∧ (s.cpu k).pc ≠ 182 ∧
          (s.cpu k).pc ≠ 270 := by omega
      have hown := owner_keep (s := s) k v (lq (s.cpu d)) hnr
      have e : (step prog s k v).g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) := by
        rw [hown]; exact hs
      -- `k`'s own term
      have hterm : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
            ((step prog s k v).cpu k) ≤
          costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d)) (s.cpu k) ∧
          (HoldsTicket (s.cpu k) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) →
            costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                ((step prog s k v).cpu k) + (1 + charge K (s.cpu k)) ≤
              costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                (s.cpu k)) := by
        by_cases hkt : inTenure (s.cpu k).pc
        · have hk := holds_self hkt
          have hkb := held_bounds_of F.safe hk
          have hkown := owner_keep (s := s) k v (lq (s.cpu k)) hnr
          have hk' := keep_issued k k v _ _ F.safe hk
            (by rw [hkown]; exact hkb.1)
          obtain ⟨hkt', hq', htk'⟩ := holds_tenure.1 hk'
          by_cases ha : lq (s.cpu k) = lq (s.cpu d) ∧ ltk (s.cpu k) < ltk (s.cpu d)
          · have e1 : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                (s.cpu k) = (if ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d)) then
                  ownerCost K (s.cpu k) else K.tenure) := by
              unfold costAhead; exact ite_eq_left ⟨hkt, ha⟩
            have e2 : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                ((step prog s k v).cpu k) = (if ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d)) then
                  ownerCost K ((step prog s k v).cpu k) else K.tenure) := by
              unfold costAhead
              rw [ite_eq_left ⟨hkt', by rw [hq']; exact ha.1, by rw [htk']; exact ha.2⟩, htk']
            rw [e1, e2]
            by_cases ho : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d))
            · rw [ite_eq_left ho, ite_eq_left ho]
              have hsv : HoldsTicket (s.cpu k) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) :=
                holds_tenure.2 ⟨hkt, ha.1, ho⟩
              have := (served_step_of (K := K) F k v hsv hnr).2
              exact ⟨by omega, fun _ => by omega⟩
            · rw [ite_eq_right ho, ite_eq_right ho]
              exact ⟨Nat.le_refl _, fun h => absurd (holds_tenure.1 h).2.2 ho⟩
          · have e1 : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                (s.cpu k) = 0 := by
              unfold costAhead; exact ite_eq_right (fun h => ha h.2)
            have e2 : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
                ((step prog s k v).cpu k) = 0 := by
              unfold costAhead
              exact ite_eq_right (fun h => ha ⟨by rw [← hq']; exact h.2.1, by
                rw [← htk']; exact h.2.2⟩)
            rw [e1, e2]
            exact ⟨Nat.le_refl _, fun h => absurd ⟨(holds_tenure.1 h).2.1, by
              have := (holds_tenure.1 h).2.2; have := hb.1; omega⟩ ha⟩
        · -- outside a tenure: a ticket taken now is behind `d`'s
          refine ⟨?_, fun h => absurd (holds_tenure.1 h).1 hkt⟩
          have hz : costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
              ((step prog s k v).cpu k) = 0 := by
            unfold costAhead
            refine ite_eq_right (fun h => ?_)
            have hk' := holds_tenure.2 ⟨h.1, h.2.1, rfl⟩
            have hkb' := held_bounds_of F'.safe hk'
            have hlo : s.g "lk_owner" (lq (s.cpu d)) ≤ ltk ((step prog s k v).cpu k) := by
              have := hkb'.1; rw [hown] at this; exact this
            exact F.fresh k v _ _ hkt hk' hlo (by omega)
          rw [hz]; exact Nat.zero_le _
      have X : wait K (step prog s k v) (s.cpu d) ≤ wait K s (s.cpu d) ∧
          (HoldsTicket (s.cpu k) (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) →
            wait K (step prog s k v) (s.cpu d) + (1 + charge K (s.cpu k)) ≤
              wait K s (s.cpu d)) := by
        unfold wait
        rw [hown]
        have hle : ∀ j, costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d))
            (ltk (s.cpu d)) ((step prog s k v).cpu j) ≤
            costAhead K (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
              (s.cpu j) := fun j => by
          by_cases hj : j = k
          · subst hj; exact hterm.1
          · rw [hother j hj]; exact Nat.le_refl _
        exact ⟨cpuSum_mono hle, fun h => cpuSum_drop hle k _ (hterm.2 h)⟩
      simp only [lockPartE, ht, hs, e, ite_false, ite_true]
      exact ⟨by omega, fun _ _ h => by have := X.2 h; omega⟩

end Scheduler.Whole4
