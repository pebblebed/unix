-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jl

/-!
# scheduler/whole4_jw.lean

A LENDER'S CALL IS BOUNDED (Linear PEB-1165, piece D4):
scheduler/whole4_jq.lean's J3.

    lender_call_bounded   K.OK, LENDER_TENURE_MAX ≤ K.core,
                          n ≤ NCPU = 4 CPUs, any number m of lenders
                          (NWORK = 8, NPRIO = 4): from a lender's
                          call's entry (runqueue3's 3) in a
                          reachable state of the joined system, the
                          steps of the lender and of whoever holds
                          the ticket being served while its own is
                          not, with their charges, come to at most
                          LEND_CALL_MAX_OF K (n + m) = LHEAD + 1 +
                          K.adm + WAIT K (n + m) +
                          (LENDER_TENURE_MAX + K.record + K.drop) +
                          LTAIL

## The measure

`muL`: before the lock (`preL`), the lender's own steps to its
fetch-add (`headL`, at most LHEAD = 16 from the entry) and then
`LBIG`, the rest of the bound; holding a ticket (`lph` not 0), the
lock's part `lockL` and the tail LTAIL = 6; past the lock, or past
it without taking it, the steps to the return (`tailL`). The
lock's part is the lender's own cost once its ticket is served
(scheduler/whole4_jq.lean's `lcost`, at most LENDER_TENURE_MAX +
K.record + K.drop) and before that that much and the tenures ahead
(`waitQ`: the CPUs' and the other lenders', at most every other
party's whole tenure, WAIT K (n + m), `waitQ_le`).

LHEAD and LTAIL are read off the listing by two decided tables
(`preChecked`, `tailChecked`): every step on the lender's path
before the lock goes one nearer the fetch-add or out past it (76),
every step past the lock one nearer the return; `headL 3 = LHEAD`.

## The steps

    the lender itself    `muL_own`: before the lock and past it by
                         the tables; at the fetch-add the measure
                         gives up the step, the admission and at
                         least the tenures ahead and the ceiling;
                         waiting, its steps round the spin change
                         nothing; served, its cost falls by the step
                         and its charge (scheduler/whole4_jl.lean's
                         `lcost_step`), its release gives up the
                         drop
    a CPU                `muL_cpu`: by `waitQ_cpu`, the loop's own
                         argument (whole4_live's lockPart_other)
                         with the waiting ticket a lender's; served,
                         no CPU moves the lender's queue's owner word
                         (`owner_stable_cpu`)
    another lender       `muL_lender`, by `waitQ_lender` and
                         `owner_stable_lender`
    another's call       changes nothing (`muL_lcall`)

A lender waits on no wake link: no instruction on its path names
one (scheduler/whole4_jl.lean's `lwnextChecked`).

## What this does not say

Nothing of more than NCPU = 4 CPUs (Linear PEB-1177) or of x86-TSO
(PEB-1182). It is per call: the model's lender calls again at once,
which is the adversary, not the kernel. That some schedule gives a
lender those steps is not said.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat} {K : Costs}

/-- The tenures ahead of a ticket `tk` at queue `q`: the CPUs' and
the lenders'. -/
def waitQ (K : Costs) (x : Joint n m) (q tk : Nat) : Nat :=
  cpuSum x.p.cpu (costAhead K (x.p.g "lk_owner" q) q tk) +
    cpuSum x.ag (lcostAhead K (x.p.g "lk_owner" q) q tk)

section cpu
variable {x : Joint n m}

/-- **A CPU's step and a ticket waiting at a queue.** If the owner
word does not come to the ticket, the wait does not grow, and falls
by the step and its charge if the CPU holds the ticket being
served; if it does, the CPU held the ticket being served, and the
step and its charge are within the wait. -/
theorem waitQ_cpu (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : JReach x) (k : Fin n) (v : Nat) (q tk : Nat)
    (hb : x.p.g "lk_owner" q ≤ tk ∧ tk < x.p.g "lk_next" q) (hs : x.p.g "lk_owner" q ≠ tk) :
    ((step prog x.p k v).g "lk_owner" q ≠ tk →
      waitQ K { x with p := step prog x.p k v } q tk ≤ waitQ K x q tk ∧
      (HoldsTicket (x.p.cpu k) q (x.p.g "lk_owner" q) →
        waitQ K { x with p := step prog x.p k v } q tk + 1 + charge K (x.p.cpu k) ≤
          waitQ K x q tk)) ∧
    ((step prog x.p k v).g "lk_owner" q = tk →
      HoldsTicket (x.p.cpu k) q (x.p.g "lk_owner" q) ∧ 1 + charge K (x.p.cpu k) ≤ waitQ K x q tk) := by
  have hr' : JReach ({ x with p := step prog x.p k v } : Joint n m) := hr.step (.prog k v)
  have F := pfacts hr
  have F' := pfacts hr'
  have js := jsafe_reach hr
  have hother : ∀ j, j ≠ k → (step prog x.p k v).cpu j = x.p.cpu j :=
    fun j hj => step_cpu_other prog x.p k j v hj
  have eW : ∀ y : Joint n m, waitQ K y q tk = cpuSum y.p.cpu (costAhead K (y.p.g "lk_owner" q) q tk) +
      cpuSum y.ag (lcostAhead K (y.p.g "lk_owner" q) q tk) := fun _ => rfl
  rw [eW, eW]
  dsimp only
  by_cases hrel : (x.p.cpu k).pc = 73 ∨ (x.p.cpu k).pc = 133 ∨ (x.p.cpu k).pc = 197 ∨
      (x.p.cpu k).pc = 285
  · have hsk : inSec (x.p.cpu k).pc := by unfold inSec; omega
    have htk : inTenure (x.p.cpu k).pc := by unfold inTenure; omega
    have hk := holds_self htk
    have hksv := section_served_of F.safe k hsk
    have hk' : ¬ inTenure ((step prog x.p k v).cpu k).pc := by
      rcases hrel with hp | hp | hp | hp
      all_goals
        step_simp hp prog_eq with [progL]
        simp [inTenure, upd_same]
    have hch : charge K (x.p.cpu k) = K.drop := by
      unfold charge
      rw [ite_eq_right (by omega), ite_eq_left hrel]
    have hown := owner_release (s := x.p) k v q hrel
    by_cases hq : q = lq (x.p.cpu k)
    · rw [ite_eq_left hq] at hown
      have hk0 : ltk (x.p.cpu k) = x.p.g "lk_owner" q := by rw [hq]; exact hksv
      have hkh : HoldsTicket (x.p.cpu k) q (x.p.g "lk_owner" q) := by
        rw [← hk0]; exact holds_tenure.2 ⟨htk, hq.symm, rfl⟩
      have hkc : costAhead K (x.p.g "lk_owner" q) q tk (x.p.cpu k) = ownerCost K (x.p.cpu k) := by
        unfold costAhead
        rw [ite_eq_left ⟨htk, hq.symm, by omega⟩, ite_eq_left hk0]
      have hpos := (F.work v hkh).1
      have hkcost : 1 + K.drop ≤ ownerCost K (x.p.cpu k) := by
        unfold ownerCost; simp only [hsk, ite_true]; omega
      have hge := cpuSum_ge x.p.cpu (costAhead K (x.p.g "lk_owner" q) q tk) k
      rw [hkc] at hge
      rw [hown, hch]
      refine ⟨fun ht' => ⟨?_, fun _ => ?_⟩, fun _ => ⟨hkh, by omega⟩⟩
      all_goals
        have X : cpuSum (step prog x.p k v).cpu (costAhead K (x.p.g "lk_owner" q + 1) q tk) +
            (1 + K.drop) ≤ cpuSum x.p.cpu (costAhead K (x.p.g "lk_owner" q) q tk) := by
          refine cpuSum_drop (fun j => ?_) k (1 + K.drop) ?_
          · by_cases hj : j = k
            · subst hj
              unfold costAhead
              rw [ite_eq_right (fun h => hk' h.1)]; exact Nat.zero_le _
            · rw [hother j hj]
              unfold costAhead
              by_cases ha : inTenure (x.p.cpu j).pc ∧ lq (x.p.cpu j) = q ∧ ltk (x.p.cpu j) < tk
              · have hjo : ltk (x.p.cpu j) ≠ x.p.g "lk_owner" q := fun e' =>
                  hj (holders_distinct_of F.safe (holds_tenure.2 ⟨ha.1, ha.2.1, e'⟩) hkh)
                rw [ite_eq_left ha, ite_eq_left ha, ite_eq_right hjo]
                split
                · rename_i e'
                  have hj' : HoldsTicket ((step prog x.p k v).cpu j) q
                      ((step prog x.p k v).g "lk_owner" q) := by
                    rw [hother j hj, hown]; exact holds_tenure.2 ⟨ha.1, ha.2.1, e'⟩
                  have := ownerCost_le_of hK F' hj'
                  rwa [hother j hj] at this
                · exact Nat.le_refl _
              · rw [ite_eq_right ha, ite_eq_right ha]; exact Nat.le_refl _
          · have z : costAhead K (x.p.g "lk_owner" q + 1) q tk ((step prog x.p k v).cpu k) = 0 := by
              unfold costAhead; exact ite_eq_right (fun h => hk' h.1)
            rw [z, hkc]; omega
        have Y : cpuSum x.ag (lcostAhead K (x.p.g "lk_owner" q + 1) q tk) ≤
            cpuSum x.ag (lcostAhead K (x.p.g "lk_owner" q) q tk) := by
          refine cpuSum_mono (fun j => ?_)
          unfold lcostAhead
          by_cases ha : lph (x.ag j).pc ≠ 0 ∧ (x.ag j).l "q" = q ∧ (x.ag j).l "tk" < tk
          · have hno : (x.ag j).l "tk" ≠ x.p.g "lk_owner" q := fun e =>
              cpu_lender_distinct js k j hkh ⟨ha.1, ha.2.1, e⟩
            rw [ite_eq_left ha, ite_eq_left ha, ite_eq_right hno]
            split
            · rename_i e
              have held : lholds (x.ag j) q ((step prog x.p k v).g "lk_owner" q) :=
                ⟨ha.1, ha.2.1, by rw [hown]; exact e⟩
              exact lcost_le hL (lender_work hn hr' j 0 held).2.1
            · exact Nat.le_refl _
          · rw [ite_eq_right ha, ite_eq_right ha]; exact Nat.le_refl _
        omega
    · rw [ite_eq_right hq] at hown
      rw [hown]
      have hnk : ¬ HoldsTicket (x.p.cpu k) q (x.p.g "lk_owner" q) := fun h =>
        hq ((holds_tenure.1 h).2.1.symm.trans (holds_tenure.1 hk).2.1)
      refine ⟨fun _ => ⟨?_, fun h => absurd h hnk⟩, fun e => absurd e hs⟩
      have : cpuSum (step prog x.p k v).cpu (costAhead K (x.p.g "lk_owner" q) q tk) ≤
          cpuSum x.p.cpu (costAhead K (x.p.g "lk_owner" q) q tk) := by
        refine cpuSum_mono (fun j => ?_)
        by_cases hj : j = k
        · subst hj
          unfold costAhead
          rw [ite_eq_right (fun h => hk' h.1)]; exact Nat.zero_le _
        · rw [hother j hj]; exact Nat.le_refl _
      omega
  · have hnr : (x.p.cpu k).pc ≠ 73 ∧ (x.p.cpu k).pc ≠ 133 ∧ (x.p.cpu k).pc ≠ 197 ∧
        (x.p.cpu k).pc ≠ 285 := by omega
    have hown := owner_keep (s := x.p) k v q hnr
    rw [hown]
    refine ⟨fun _ => ?_, fun e => absurd e hs⟩
    have hterm : costAhead K (x.p.g "lk_owner" q) q tk ((step prog x.p k v).cpu k) ≤
          costAhead K (x.p.g "lk_owner" q) q tk (x.p.cpu k) ∧
        (HoldsTicket (x.p.cpu k) q (x.p.g "lk_owner" q) →
          costAhead K (x.p.g "lk_owner" q) q tk ((step prog x.p k v).cpu k) +
            (1 + charge K (x.p.cpu k)) ≤ costAhead K (x.p.g "lk_owner" q) q tk (x.p.cpu k)) := by
      by_cases hkt : inTenure (x.p.cpu k).pc
      · have hk := holds_self hkt
        have hkb := held_bounds_of F.safe hk
        have hkown := owner_keep (s := x.p) k v (lq (x.p.cpu k)) hnr
        have hk' := keep_issued k k v _ _ F.safe hk (by rw [hkown]; exact hkb.1)
        obtain ⟨hkt', hq', htk'⟩ := holds_tenure.1 hk'
        by_cases ha : lq (x.p.cpu k) = q ∧ ltk (x.p.cpu k) < tk
        · have e1 : costAhead K (x.p.g "lk_owner" q) q tk (x.p.cpu k) =
              (if ltk (x.p.cpu k) = x.p.g "lk_owner" q then ownerCost K (x.p.cpu k)
               else K.tenure) := by
            unfold costAhead; exact ite_eq_left ⟨hkt, ha⟩
          have e2 : costAhead K (x.p.g "lk_owner" q) q tk ((step prog x.p k v).cpu k) =
              (if ltk (x.p.cpu k) = x.p.g "lk_owner" q then
                ownerCost K ((step prog x.p k v).cpu k) else K.tenure) := by
            unfold costAhead
            rw [ite_eq_left ⟨hkt', by rw [hq']; exact ha.1, by rw [htk']; exact ha.2⟩, htk']
          rw [e1, e2]
          by_cases ho : ltk (x.p.cpu k) = x.p.g "lk_owner" q
          · rw [ite_eq_left ho, ite_eq_left ho]
            have hsv : HoldsTicket (x.p.cpu k) q (x.p.g "lk_owner" q) :=
              holds_tenure.2 ⟨hkt, ha.1, ho⟩
            have := (served_step_of (K := K) F k v hsv hnr).2
            exact ⟨by omega, fun _ => by omega⟩
          · rw [ite_eq_right ho, ite_eq_right ho]
            exact ⟨Nat.le_refl _, fun h => absurd (holds_tenure.1 h).2.2 ho⟩
        · have e1 : costAhead K (x.p.g "lk_owner" q) q tk (x.p.cpu k) = 0 := by
            unfold costAhead; exact ite_eq_right (fun h => ha h.2)
          have e2 : costAhead K (x.p.g "lk_owner" q) q tk ((step prog x.p k v).cpu k) = 0 := by
            unfold costAhead
            exact ite_eq_right (fun h => ha ⟨by rw [← hq']; exact h.2.1, by
              rw [← htk']; exact h.2.2⟩)
          rw [e1, e2]
          refine ⟨Nat.le_refl _, fun h => absurd ⟨(holds_tenure.1 h).2.1, ?_⟩ ha⟩
          have := (holds_tenure.1 h).2.2
          have : x.p.g "lk_owner" q ≠ tk := hs
          omega
      · refine ⟨?_, fun h => absurd (holds_tenure.1 h).1 hkt⟩
        have hz : costAhead K (x.p.g "lk_owner" q) q tk ((step prog x.p k v).cpu k) = 0 := by
          unfold costAhead
          refine ite_eq_right (fun h => ?_)
          have hk' := holds_tenure.2 ⟨h.1, h.2.1, rfl⟩
          have hkb' := held_bounds_of F'.safe hk'
          have hlo : x.p.g "lk_owner" q ≤ ltk ((step prog x.p k v).cpu k) := by
            have e : ({ x with p := step prog x.p k v } : Joint n m).p.g "lk_owner" q =
                x.p.g "lk_owner" q := hown
            have := hkb'.1; rw [e] at this; exact this
          exact F.fresh k v q _ hkt hk' hlo (by have := h.2.2; omega)
        rw [hz]; exact Nat.zero_le _
    have hle : ∀ j, costAhead K (x.p.g "lk_owner" q) q tk ((step prog x.p k v).cpu j) ≤
        costAhead K (x.p.g "lk_owner" q) q tk (x.p.cpu j) := fun j => by
      by_cases hj : j = k
      · subst hj; exact hterm.1
      · rw [hother j hj]; exact Nat.le_refl _
    exact ⟨by have := cpuSum_mono hle; omega,
      fun h => by have := cpuSum_drop hle k _ (hterm.2 h); omega⟩

end cpu

section lender
variable {x : Joint n m}

/-- **Another lender's step and a ticket waiting at a queue**, held
by lender `w`. As `waitQ_cpu`. -/
theorem waitQ_lender (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : JReach x) (j : Fin m) (v : Nat) (hne : (x.ag j).pc ≠ LRET) (q tk : Nat)
    (hb : x.p.g "lk_owner" q ≤ tk ∧ tk < x.p.g "lk_next" q) (hs : x.p.g "lk_owner" q ≠ tk) :
    ((lstep x j v).p.g "lk_owner" q ≠ tk →
      waitQ K (lstep x j v) q tk ≤ waitQ K x q tk ∧
      (lholds (x.ag j) q (x.p.g "lk_owner" q) →
        waitQ K (lstep x j v) q tk + 1 + lcharge K (x.ag j) ≤ waitQ K x q tk)) ∧
    ((lstep x j v).p.g "lk_owner" q = tk →
      lholds (x.ag j) q (x.p.g "lk_owner" q) ∧ 1 + lcharge K (x.ag j) ≤ waitQ K x q tk) := by
  have js := jsafe_reach hr
  have hl := lpath_reach hr j
  have hr' : JReach (lstep x j v) := hr.step (.lender j v hne)
  have F := pfacts hr
  have F' := pfacts hr'
  have hothers : ∀ j', j' ≠ j → (lstep x j v).ag j' = x.ag j' := fun j' h =>
    step_cpu_other RunQueue3.prog x.sa j j' v h
  have hcpu : (lstep x j v).p.cpu = x.p.cpu := rfl
  have eW : ∀ y : Joint n m, waitQ K y q tk = cpuSum y.p.cpu (costAhead K (y.p.g "lk_owner" q) q tk) +
      cpuSum y.ag (lcostAhead K (y.p.g "lk_owner" q) q tk) := fun _ => rfl
  rw [eW, eW, hcpu]
  by_cases hrel : (x.ag j).pc = 89 ∨ (x.ag j).pc = 108 ∨ (x.ag j).pc = 143
  · obtain ⟨hown, hph'⟩ := lender_release (x := x) j v hrel q
    have hc46 : lph (x.ag j).pc = 46 := by rcases hrel with h | h | h <;> simp [lph, h]
    have hjtk := (lender_lock js j).2 hc46
    have hch : lcharge K (x.ag j) = K.drop := by
      unfold lcharge
      rw [ite_eq_right (by omega), ite_eq_left hrel]
    by_cases hq : q = (x.ag j).l "q"
    · rw [ite_eq_left hq] at hown
      have hjh : lholds (x.ag j) q (x.p.g "lk_owner" q) :=
        ⟨by rw [hc46]; decide, hq.symm, by rw [hq]; exact hjtk⟩
      have hjc : lcostAhead K (x.p.g "lk_owner" q) q tk (x.ag j) = lcost K (x.ag j) := by
        unfold lcostAhead
        rw [ite_eq_left ⟨hjh.1, hjh.2.1, by have := hjh.2.2; omega⟩, ite_eq_left hjh.2.2]
      have hpos := (lender_work hn hr j v hjh).1
      have hjcost : 1 + K.drop ≤ lcost K (x.ag j) := by
        unfold lcost; simp only [hc46, ite_true]; omega
      have hge := cpuSum_ge x.ag (lcostAhead K (x.p.g "lk_owner" q) q tk) j
      rw [hjc] at hge
      rw [hown, hch]
      refine ⟨fun _ => ⟨?_, fun _ => ?_⟩, fun _ => ⟨hjh, by omega⟩⟩
      all_goals
        have W : cpuSum x.p.cpu (costAhead K (x.p.g "lk_owner" q + 1) q tk) ≤
            cpuSum x.p.cpu (costAhead K (x.p.g "lk_owner" q) q tk) := by
          refine cpuSum_mono (fun k => ?_)
          unfold costAhead
          by_cases ha : inTenure (x.p.cpu k).pc ∧ lq (x.p.cpu k) = q ∧ ltk (x.p.cpu k) < tk
          · have hko : ltk (x.p.cpu k) ≠ x.p.g "lk_owner" q := fun e' =>
              cpu_lender_distinct js k j (holds_tenure.2 ⟨ha.1, ha.2.1, e'⟩) hjh
            rw [ite_eq_left ha, ite_eq_left ha, ite_eq_right hko]
            split
            · rename_i e'
              have hk' : HoldsTicket ((lstep x j v).p.cpu k) q ((lstep x j v).p.g "lk_owner" q) := by
                have e2 : (lstep x j v).p.g "lk_owner" q = x.p.g "lk_owner" q + 1 := hown
                rw [e2]; exact holds_tenure.2 ⟨ha.1, ha.2.1, e'⟩
              exact ownerCost_le_of hK F' hk'
            · exact Nat.le_refl _
          · rw [ite_eq_right ha, ite_eq_right ha]; exact Nat.le_refl _
        have Lx : cpuSum (lstep x j v).ag (lcostAhead K (x.p.g "lk_owner" q + 1) q tk) +
            (1 + K.drop) ≤ cpuSum x.ag (lcostAhead K (x.p.g "lk_owner" q) q tk) := by
          refine cpuSum_drop (fun j' => ?_) j (1 + K.drop) ?_
          · by_cases hj' : j' = j
            · subst hj'
              unfold lcostAhead
              rw [ite_eq_right (fun h => h.1 hph')]; exact Nat.zero_le _
            · rw [hothers j' hj']
              unfold lcostAhead
              by_cases ha : lph (x.ag j').pc ≠ 0 ∧ (x.ag j').l "q" = q ∧ (x.ag j').l "tk" < tk
              · have hno : (x.ag j').l "tk" ≠ x.p.g "lk_owner" q := fun e' =>
                  hj' (lenders_distinct js j' j ⟨ha.1, ha.2.1, e'⟩ hjh)
                rw [ite_eq_left ha, ite_eq_left ha, ite_eq_right hno]
                split
                · rename_i e'
                  have held' : lholds ((lstep x j v).ag j') q ((lstep x j v).p.g "lk_owner" q) := by
                    have e2 : (lstep x j v).p.g "lk_owner" q = x.p.g "lk_owner" q + 1 := hown
                    rw [hothers j' hj', e2]; exact ⟨ha.1, ha.2.1, e'⟩
                  have := lcost_le (K := K) hL (lender_work hn hr' j' 0 held').2.1
                  rwa [hothers j' hj'] at this
                · exact Nat.le_refl _
              · rw [ite_eq_right ha, ite_eq_right ha]; exact Nat.le_refl _
          · have z : lcostAhead K (x.p.g "lk_owner" q + 1) q tk ((lstep x j v).ag j) = 0 := by
              unfold lcostAhead
              exact ite_eq_right (fun h => h.1 hph')
            rw [z, hjc]; omega
        omega
    · rw [ite_eq_right hq] at hown
      rw [hown]
      have hnj : ¬ lholds (x.ag j) q (x.p.g "lk_owner" q) := fun h => hq h.2.1.symm
      refine ⟨fun _ => ⟨?_, fun h => absurd h hnj⟩, fun e => absurd e hs⟩
      have : cpuSum (lstep x j v).ag (lcostAhead K (x.p.g "lk_owner" q) q tk) ≤
          cpuSum x.ag (lcostAhead K (x.p.g "lk_owner" q) q tk) := by
        refine cpuSum_mono (fun j' => ?_)
        by_cases hj' : j' = j
        · subst hj'
          unfold lcostAhead
          rw [ite_eq_right (fun h => h.1 hph')]; exact Nat.zero_le _
        · rw [hothers j' hj']; exact Nat.le_refl _
      omega
  · have hnr : (x.ag j).pc ≠ 89 ∧ (x.ag j).pc ≠ 108 ∧ (x.ag j).pc ≠ 143 := by omega
    have hown := lender_owner_keep (x := x) j v hl hnr q
    rw [hown]
    refine ⟨fun _ => ?_, fun e => absurd e hs⟩
    have hterm : lcostAhead K (x.p.g "lk_owner" q) q tk ((lstep x j v).ag j) ≤
          lcostAhead K (x.p.g "lk_owner" q) q tk (x.ag j) ∧
        (lholds (x.ag j) q (x.p.g "lk_owner" q) →
          lcostAhead K (x.p.g "lk_owner" q) q tk ((lstep x j v).ag j) + (1 + lcharge K (x.ag j)) ≤
            lcostAhead K (x.p.g "lk_owner" q) q tk (x.ag j)) := by
      by_cases hh : lph (x.ag j).pc ≠ 0
      · obtain ⟨hph', hq', htk'⟩ := lender_keeps js j v hl hnr hh
        by_cases ha : (x.ag j).l "q" = q ∧ (x.ag j).l "tk" < tk
        · have e1 : lcostAhead K (x.p.g "lk_owner" q) q tk (x.ag j) =
              (if (x.ag j).l "tk" = x.p.g "lk_owner" q then lcost K (x.ag j) else K.tenure) := by
            unfold lcostAhead; exact ite_eq_left ⟨hh, ha⟩
          have e2 : lcostAhead K (x.p.g "lk_owner" q) q tk ((lstep x j v).ag j) =
              (if (x.ag j).l "tk" = x.p.g "lk_owner" q then lcost K ((lstep x j v).ag j)
               else K.tenure) := by
            unfold lcostAhead
            rw [ite_eq_left ⟨hph', by rw [hq']; exact ha.1, by rw [htk']; exact ha.2⟩, htk']
          rw [e1, e2]
          by_cases ho : (x.ag j).l "tk" = x.p.g "lk_owner" q
          · rw [ite_eq_left ho, ite_eq_left ho]
            have := lcost_step (K := K) hn hr j v hnr (q := q) ⟨hh, ha.1, ho⟩
            exact ⟨by omega, fun _ => by omega⟩
          · rw [ite_eq_right ho, ite_eq_right ho]
            exact ⟨Nat.le_refl _, fun h => absurd h.2.2 ho⟩
        · have e1 : lcostAhead K (x.p.g "lk_owner" q) q tk (x.ag j) = 0 := by
            unfold lcostAhead; exact ite_eq_right (fun h => ha h.2)
          have e2 : lcostAhead K (x.p.g "lk_owner" q) q tk ((lstep x j v).ag j) = 0 := by
            unfold lcostAhead
            exact ite_eq_right (fun h => ha ⟨by rw [← hq']; exact h.2.1, by
              rw [← htk']; exact h.2.2⟩)
          rw [e1, e2]
          exact ⟨Nat.le_refl _, fun h => absurd ⟨h.2.1, by
            have := h.2.2; have := hb.1; omega⟩ ha⟩
      · have h0 : lph (x.ag j).pc = 0 := Decidable.not_not.1 hh
        refine ⟨?_, fun h => absurd h.1 hh⟩
        have hz : lcostAhead K (x.p.g "lk_owner" q) q tk ((lstep x j v).ag j) = 0 := by
          unfold lcostAhead
          refine ite_eq_right (fun h => ?_)
          have := lender_enter (x := x) j v hl h0 h.1
          rw [h.2.1] at this
          have := h.2.2; have := hb.2; omega
        rw [hz]; exact Nat.zero_le _
    have hle : ∀ j', lcostAhead K (x.p.g "lk_owner" q) q tk ((lstep x j v).ag j') ≤
        lcostAhead K (x.p.g "lk_owner" q) q tk (x.ag j') := fun j' => by
      by_cases hj' : j' = j
      · subst hj'; exact hterm.1
      · rw [hothers j' hj']; exact Nat.le_refl _
    exact ⟨by have := cpuSum_mono hle; omega,
      fun h => by have := cpuSum_drop hle j _ (hterm.2 h); omega⟩

end lender

/-! ## The measure of a lender's call -/

/-- Before the lock: from the call's entry to the ticket's fetch-add. -/
def preL (p : Nat) : Bool :=
  (3 ≤ p && p ≤ 6) || (63 ≤ p && p ≤ 71) || p == 74 || p == 75 || p == 79 || p == 80 || p == 81

/-- A lender's own steps to its ticket's fetch-add, at most. -/
def headL (p : Nat) : Nat :=
  if p ≤ 6 then 19 - p
  else if p ≤ 66 then 75 - p
  else if p = 67 then 8
  else if p = 68 ∨ p = 69 then 7
  else if p = 70 then 6
  else if p = 71 then 5
  else if p = 74 then 4
  else if p = 75 then 3
  else if p = 79 then 2
  else if p = 80 then 1
  else 0

/-- After the lock, or past it without taking it: steps to the
return, at most. -/
def tailL (p : Nat) : Nat :=
  if p = 90 ∨ p = 109 then 6
  else if p = 91 ∨ p = 110 ∨ p = 144 ∨ p = 76 then 5
  else if p = 92 ∨ p = 111 ∨ p = 145 ∨ p = 77 then 4
  else if p = 146 then 3
  else if p = 147 then 2
  else if p = 148 then 1
  else 0

theorem headL_entry : headL 3 = LHEAD := by decide

/-- From the fetch-add to the return, at most: the step itself, its
admission, the tenures ahead, the lender's own tenure, the tail. -/
def LBIG (K : Costs) (N : Nat) : Nat :=
  1 + K.adm + WAIT K N + (LENDER_TENURE_MAX + K.record + K.drop) + LTAIL

/-- The lock's part of a lender's call, from its fetch-add to its
release: its own tenure once served; before that a whole lender's
tenure and the tenures ahead. -/
def lockL (K : Costs) (x : Joint n m) (j : Fin m) : Nat :=
  if x.p.g "lk_owner" ((x.ag j).l "q") = (x.ag j).l "tk" then lcost K (x.ag j)
  else LENDER_TENURE_MAX + K.record + K.drop + waitQ K x ((x.ag j).l "q") ((x.ag j).l "tk")

/-- **The measure of lender `j`'s call.** -/
def muL (K : Costs) (x : Joint n m) (j : Fin m) : Nat :=
  if lph (x.ag j).pc ≠ 0 then lockL K x j + LTAIL
  else if preL (x.ag j).pc then headL (x.ag j).pc + LBIG K (n + m)
  else tailL (x.ag j).pc

theorem muL_entry {x : Joint n m} (j : Fin m) (hp : (x.ag j).pc = 3) :
    muL K x j = LEND_CALL_MAX_OF K (n + m) := by
  unfold muL LEND_CALL_MAX_OF LBIG
  rw [hp]
  simp [lph, preL, headL, WAIT, LHEAD]
  omega

/-- A step before the lock: to a pc before the lock one step nearer
the fetch-add, or out past the lock (76). -/
theorem preChecked :
    allPcs RunQueue3.prog 190 (fun p => !(preL p && p != 81) || !onPathB p)
      (fun p i => i.plain && (i.succs p).all (fun q =>
        !onPathB q || (preL q && lph q == 0 && headL q + 1 ≤ headL p) || q == 76)) = true := by
  decide +kernel

/-- A step past the lock: one step nearer the return. -/
theorem tailChecked :
    allPcs RunQueue3.prog 190
      (fun p => !(lph p == 0 && !preL p && p != LRET) || !onPathB p)
      (fun p i => i.plain && 1 ≤ tailL p && (i.succs p).all (fun q =>
        !onPathB q || q == LRET || (lph q == 0 && !preL q && tailL q + 1 ≤ tailL p))) = true := by
  decide +kernel

section own
variable {x : Joint n m}

theorem lcostAhead_self (c : Cpu) (o q : Nat) : lcostAhead K o q (c.l "tk") c = 0 := by
  unfold lcostAhead; exact ite_eq_right (fun h => Nat.lt_irrefl _ h.2.2)

/-- What a ticket held by lender `w` at its queue waits behind, at
most: every other party's whole tenure. -/
theorem waitQ_le (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : JReach x) (w : Fin m) :
    waitQ K x ((x.ag w).l "q") ((x.ag w).l "tk") ≤ WAIT K (n + m) := by
  have F := pfacts hr
  have h1 : cpuSum x.p.cpu (costAhead K (x.p.g "lk_owner" ((x.ag w).l "q")) ((x.ag w).l "q")
      ((x.ag w).l "tk")) ≤ n * K.tenure :=
    cpuSum_le_mul (fun k => costAhead_le_of hK F _ _ k)
  have h2 : cpuSum x.ag (lcostAhead K (x.p.g "lk_owner" ((x.ag w).l "q")) ((x.ag w).l "q")
      ((x.ag w).l "tk")) ≤ (m - 1) * K.tenure := by
    refine cpuSum_spare (fun j => ?_) w (lcostAhead_self _ _ _)
    unfold lcostAhead
    split
    · rename_i ha
      split
      · rename_i e
        exact lcost_le hL (lender_work hn hr j 0 ⟨ha.1, ha.2.1, e⟩).2.1
      · exact Nat.le_refl _
    · exact Nat.zero_le _
  have hw := w.isLt
  unfold waitQ WAIT
  have e : (n + m - 1) * K.tenure = n * K.tenure + (m - 1) * K.tenure := by
    rw [← Nat.add_mul]; congr 1; omega
  rw [e]; omega

theorem lcost_le_ceiling {c : Cpu} (h : 82 ≤ c.pc ∧ c.pc ≤ 143) :
    lcost K c ≤ LENDER_TENURE_MAX + K.record + K.drop := by
  have := lrank_le c h
  unfold lcost; split <;> omega

theorem lph_range {p : Nat} (h : lph p ≠ 0) : 82 ≤ p ∧ p ≤ 143 := by
  unfold lph at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  by_cases a : (87 ≤ p ∧ p ≤ 89 ∨ 94 ≤ p ∧ p ≤ 108) ∨ 113 ≤ p ∧ p ≤ 143
  · omega
  · by_cases b : p = 83 ∨ p = 86
    · omega
    · by_cases c : 82 ≤ p ∧ p ≤ 86
      · exact ⟨c.1, by omega⟩
      · simp [a, b, c] at h

/-- **A lender's own step.** While its call goes on its measure does
not rise, and falls by the step and its charge when the lender waits
on no one; a step that returns is within it. -/
theorem muL_own (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : JReach x) (j : Fin m) (v : Nat) (hne : (x.ag j).pc ≠ LRET) :
    (inCall ((lstep x j v).ag j) →
      muL K (lstep x j v) j ≤ muL K x j ∧
      (LAw j x (.inr j) → muL K (lstep x j v) j + 1 + lcharge K (x.ag j) ≤ muL K x j)) ∧
    (¬ inCall ((lstep x j v).ag j) → LAw j x (.inr j) → 1 + lcharge K (x.ag j) ≤ muL K x j) := by
  have js := jsafe_reach hr
  have hl := lpath_reach hr j
  have hr' : JReach (lstep x j v) := hr.step (.lender j v hne)
  have hl' := lpath_reach hr' j
  have hb : (x.ag j).pc < 190 := by unfold LPath at hl; omega
  have hsa : (x.sa.cpu j) = x.ag j := rfl
  have hstep : (lstep x j v).ag j = (step RunQueue3.prog x.sa j v).cpu j := rfl
  by_cases hph : lph (x.ag j).pc ≠ 0
  · have hrng := lph_range hph
    by_cases hs : x.p.g "lk_owner" ((x.ag j).l "q") = (x.ag j).l "tk"
    · have held : lholds (x.ag j) ((x.ag j).l "q") (x.p.g "lk_owner" ((x.ag j).l "q")) :=
        ⟨hph, rfl, hs.symm⟩
      by_cases hrel : (x.ag j).pc = 89 ∨ (x.ag j).pc = 108 ∨ (x.ag j).pc = 143
      · obtain ⟨_, hph'⟩ := lender_release (x := x) j v hrel 0
        have hc46 : lph (x.ag j).pc = 46 := by rcases hrel with h | h | h <;> simp [lph, h]
        have hch : lcharge K (x.ag j) = K.drop := by
          unfold lcharge
          rw [ite_eq_right (by omega), ite_eq_left hrel]
        have hr1 : lrank (x.ag j) = 1 := by
          unfold lrank; rw [ite_eq_right (by omega)]
          rcases hrel with h | h | h <;> simp [RunQueue3.rank, h]
        have hpc' : ((lstep x j v).ag j).pc = 90 ∨ ((lstep x j v).ag j).pc = 109 ∨
            ((lstep x j v).ag j).pc = 144 := by
          rw [hstep]
          rcases hrel with h | h | h
          all_goals
            have h' : (x.sa.cpu j).pc = _ := h
            step_simp h' RunQueue3.prog_eq
            simp
        have hmu : muL K x j = lcost K (x.ag j) + LTAIL := by
          unfold muL lockL; rw [ite_eq_left hph, ite_eq_left hs]
        have hmu' : muL K (lstep x j v) j ≤ 6 := by
          unfold muL
          rw [ite_eq_right (by simpa using hph')]
          rcases hpc' with h | h | h <;> rw [h] <;> simp [preL, tailL]
        have hlc : lcost K (x.ag j) = 1 + K.drop := by
          unfold lcost; rw [hr1, ite_eq_left hc46]
        rw [hmu, hch, hlc]
        unfold LTAIL
        refine ⟨fun _ => ⟨by omega, fun _ => by omega⟩, fun _ _ => by omega⟩
      · have hnr : (x.ag j).pc ≠ 89 ∧ (x.ag j).pc ≠ 108 ∧ (x.ag j).pc ≠ 143 := by omega
        obtain ⟨hph', hq', htk'⟩ := lender_keeps js j v hl hnr hph
        have hown := lender_owner_keep (x := x) j v hl hnr ((x.ag j).l "q")
        have hdec := lcost_step (K := K) hn hr j v hnr held
        have hmu : muL K x j = lcost K (x.ag j) + LTAIL := by
          unfold muL lockL; rw [ite_eq_left hph, ite_eq_left hs]
        have hmu' : muL K (lstep x j v) j = lcost K ((lstep x j v).ag j) + LTAIL := by
          unfold muL lockL
          rw [ite_eq_left hph', hq', htk', hown, ite_eq_left hs]
        rw [hmu, hmu']
        refine ⟨fun _ => ⟨by omega, fun _ => by omega⟩, fun hout _ => absurd ?_ hout⟩
        unfold inCall
        intro e; rw [e] at hph'; exact hph' (by decide)
    · -- waiting: the step goes round the spin and changes nothing
      have hnr : (x.ag j).pc ≠ 89 ∧ (x.ag j).pc ≠ 108 ∧ (x.ag j).pc ≠ 143 := by
        have h46 : lph (x.ag j).pc = 46 → False := fun h =>
          hs ((lender_lock js j).2 h).symm
        refine ⟨fun e => h46 (by rw [e]; decide), fun e => h46 (by rw [e]; decide),
          fun e => h46 (by rw [e]; decide)⟩
      obtain ⟨hph', hq', htk'⟩ := lender_keeps js j v hl hnr hph
      have hown := lender_owner_keep (x := x) j v hl hnr ((x.ag j).l "q")
      have hothers : ∀ j', j' ≠ j → (lstep x j v).ag j' = x.ag j' := fun j' h =>
        step_cpu_other RunQueue3.prog x.sa j j' v h
      have hw : waitQ K (lstep x j v) ((x.ag j).l "q") ((x.ag j).l "tk") =
          waitQ K x ((x.ag j).l "q") ((x.ag j).l "tk") := by
        unfold waitQ
        rw [hown]
        congr 1
        refine cpuSum_congr (fun j' => ?_)
        by_cases hj : j' = j
        · subst hj
          rw [← htk', lcostAhead_self, htk', lcostAhead_self]
        · rw [hothers j' hj]
      have hmu' : muL K (lstep x j v) j = muL K x j := by
        unfold muL lockL
        rw [ite_eq_left hph', ite_eq_left hph, hq', htk', hown, ite_eq_right hs, ite_eq_right hs, hw]
      rw [hmu']
      refine ⟨fun _ => ⟨Nat.le_refl _, fun ha => ?_⟩, fun hout _ => absurd ?_ hout⟩
      · unfold LAw at ha
        rw [ite_eq_left ⟨hph, hs⟩] at ha
        exact absurd ha.2.2 (Ne.symm hs)
      · unfold inCall; intro e; rw [e] at hph'; exact hph' (by decide)
  · have h0 : lph (x.ag j).pc = 0 := Decidable.not_not.1 hph
    by_cases hpre : preL (x.ag j).pc = true
    · by_cases h81 : (x.ag j).pc = 81
      · -- the ticket's fetch-add
        have hpc' : ((lstep x j v).ag j).pc = 82 := by
          rw [hstep]; have h' : (x.sa.cpu j).pc = 81 := h81
          step_simp h' RunQueue3.prog_eq; simp
        have hph' : lph ((lstep x j v).ag j).pc ≠ 0 := by rw [hpc']; decide
        have hch : lcharge K (x.ag j) = K.adm := by unfold lcharge; rw [ite_eq_left h81]
        have hmu : muL K x j = headL 81 + LBIG K (n + m) := by
          unfold muL; rw [ite_eq_right (by simpa using h0), ite_eq_left hpre, h81]
        have hwait := waitQ_le (K := K) hK hL hn hr' j
        have hlk : lockL K (lstep x j v) j ≤
            LENDER_TENURE_MAX + K.record + K.drop + WAIT K (n + m) := by
          unfold lockL
          split
          · have := lcost_le_ceiling (K := K) (c := (lstep x j v).ag j) (by rw [hpc']; omega)
            omega
          · omega
        have hmu' : muL K (lstep x j v) j = lockL K (lstep x j v) j + LTAIL := by
          unfold muL; rw [ite_eq_left hph']
        rw [hmu, hmu', hch]
        unfold LBIG
        simp only [headL]
        refine ⟨fun _ => ⟨by omega, fun _ => by omega⟩, fun _ _ => by omega⟩
      · obtain ⟨i, hi, chk⟩ := allPcs_get preChecked hb
          (by simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
                bne_iff_ne, ne_eq]
              exact ⟨⟨hpre, h81⟩, onPathB_of hl⟩)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          beq_iff_eq, decide_eq_true_eq] at chk
        have hi' : RunQueue3.prog[(x.sa.cpu j).pc]? = some i := hi
        have hpc := step_pc_succs (v := v) hi' chk.1
        rw [← hstep] at hpc
        have hon : onPathB ((lstep x j v).ag j).pc = true := by
          by_cases e : ((lstep x j v).ag j).pc = LRET
          · rw [e]; decide
          · exact onPathB_of (lpath_step x.sa j v hl hne)
        have hch : lcharge K (x.ag j) = 0 := by
          unfold lcharge
          unfold preL at hpre
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre
          rw [ite_eq_right h81, ite_eq_right (by omega), ite_eq_right (by omega)]
        have hmu : muL K x j = headL (x.ag j).pc + LBIG K (n + m) := by
          unfold muL; rw [ite_eq_right (by simpa using h0), ite_eq_left hpre]
        rcases chk.2 _ hpc with (h | ⟨⟨hpre', hph0'⟩, hd⟩) | h76
        · rw [hon] at h; exact absurd h (by decide)
        · have hmu' : muL K (lstep x j v) j = headL ((lstep x j v).ag j).pc + LBIG K (n + m) := by
            unfold muL; rw [ite_eq_right (by simpa using hph0'), ite_eq_left hpre']
          rw [hmu, hmu', hch]
          refine ⟨fun _ => ⟨by omega, fun _ => by omega⟩, fun hout _ => absurd ?_ hout⟩
          unfold inCall; intro e; rw [e] at hpre'; exact absurd hpre' (by decide)
        · have hmu' : muL K (lstep x j v) j = 5 := by
            unfold muL; rw [h76]; simp [lph, preL, tailL]
          rw [hmu, hmu', hch]
          unfold LBIG LTAIL
          refine ⟨fun _ => ⟨by omega, fun _ => by omega⟩, fun _ _ => by omega⟩
    · -- past the lock: the tail
      have hpre0 : preL (x.ag j).pc = false := by simpa using hpre
      obtain ⟨i, hi, chk⟩ := allPcs_get tailChecked hb
        (by simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq,
              Bool.not_eq_true', bne_iff_ne, ne_eq]
            exact ⟨⟨⟨h0, hpre0⟩, hne⟩, onPathB_of hl⟩)
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq, decide_eq_true_eq] at chk
      have hi' : RunQueue3.prog[(x.sa.cpu j).pc]? = some i := hi
      have hpc := step_pc_succs (v := v) hi' chk.1.1
      rw [← hstep] at hpc
      have hmu : muL K x j = tailL (x.ag j).pc := by
        unfold muL; rw [ite_eq_right (by simpa using h0), ite_eq_right (by simpa using hpre0)]
      have hch : lcharge K (x.ag j) = 0 := by
        have h89 : (x.ag j).pc ≠ 89 ∧ (x.ag j).pc ≠ 108 ∧ (x.ag j).pc ≠ 143 ∧
            (x.ag j).pc ≠ 83 := by
          refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h0 <;>
            exact absurd h0 (by decide)
        unfold lcharge
        unfold preL at hpre0
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
          beq_eq_false_iff_ne] at hpre0
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hon : ((lstep x j v).ag j).pc = LRET ∨ onPathB ((lstep x j v).ag j).pc = true := by
        by_cases e : ((lstep x j v).ag j).pc = LRET
        · exact Or.inl e
        · exact Or.inr (onPathB_of (lpath_step x.sa j v hl hne))
      rw [hmu, hch]
      have h1 := chk.1.2
      rcases chk.2 _ hpc with (h | e) | ⟨⟨hph0', hpre'⟩, hd⟩
      · rcases hon with e | e
        · refine ⟨fun hin => absurd e hin, fun _ _ => by omega⟩
        · rw [e] at h; exact absurd h (by decide)
      · refine ⟨fun hin => absurd e hin, fun _ _ => by omega⟩
      · have hmu' : muL K (lstep x j v) j = tailL ((lstep x j v).ag j).pc := by
          unfold muL; rw [ite_eq_right (by simpa using hph0'), ite_eq_right (by simpa using hpre')]
        rw [hmu']
        refine ⟨fun _ => ⟨by omega, fun _ => by omega⟩, fun _ _ => by omega⟩

end own

section others
variable {x : Joint n m}

theorem muL_of_lph0 {y : Joint n m} {j : Fin m} (h : lph (x.ag j).pc = 0) (e : y.ag j = x.ag j) :
    muL K y j = muL K x j := by
  have h' : ¬ (lph (x.ag j).pc ≠ 0) := fun h'' => h'' h
  unfold muL; rw [e, ite_eq_right h', ite_eq_right h']

/-- While lender `j` holds the ticket being served, no CPU's step
moves its queue's owner word. -/
theorem owner_stable_cpu (hr : JReach x) (j : Fin m) {q : Nat}
    (held : lholds (x.ag j) q (x.p.g "lk_owner" q)) (k : Fin n) (v : Nat) :
    (step prog x.p k v).g "lk_owner" q = x.p.g "lk_owner" q := by
  have F := pfacts hr
  by_cases hrel : (x.p.cpu k).pc = 73 ∨ (x.p.cpu k).pc = 133 ∨ (x.p.cpu k).pc = 197 ∨
      (x.p.cpu k).pc = 285
  · have hown := owner_release (s := x.p) k v q hrel
    by_cases hq : q = lq (x.p.cpu k)
    · exfalso
      have hsk : inSec (x.p.cpu k).pc := by unfold inSec; omega
      have htk : inTenure (x.p.cpu k).pc := by unfold inTenure; omega
      have hksv := section_served_of F.safe k hsk
      have hkh : HoldsTicket (x.p.cpu k) q (x.p.g "lk_owner" q) := by
        rw [hq, ← hksv]; exact holds_self htk
      exact cpu_lender_distinct (jsafe_reach hr) k j hkh held
    · rw [ite_eq_right hq] at hown; exact hown
  · exact owner_keep (s := x.p) k v q (by omega)

/-- Nor another lender's. -/
theorem owner_stable_lender (hr : JReach x) (j : Fin m) {q : Nat}
    (held : lholds (x.ag j) q (x.p.g "lk_owner" q)) (j' : Fin m) (hj : j' ≠ j) (v : Nat) :
    (lstep x j' v).p.g "lk_owner" q = x.p.g "lk_owner" q := by
  have js := jsafe_reach hr
  by_cases hrel : (x.ag j').pc = 89 ∨ (x.ag j').pc = 108 ∨ (x.ag j').pc = 143
  · obtain ⟨hown, _⟩ := lender_release (x := x) j' v hrel q
    by_cases hq : q = (x.ag j').l "q"
    · exfalso
      have hc46 : lph (x.ag j').pc = 46 := by rcases hrel with h | h | h <;> simp [lph, h]
      have hjtk := (lender_lock js j').2 hc46
      exact hj (lenders_distinct js j' j ⟨by rw [hc46]; decide, hq.symm, by rw [hq]; exact hjtk⟩
        held)
    · rw [ite_eq_right hq] at hown; exact hown
  · exact lender_owner_keep (x := x) j' v (lpath_reach hr j') (by omega) q

/-- **A CPU's step and a lender's call**: the lender's measure does not
grow, and falls by the step and its charge if the lender waits on the
CPU. -/
theorem muL_cpu (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : JReach x) (j : Fin m) (k : Fin n) (v : Nat) :
    muL K { x with p := step prog x.p k v } j ≤ muL K x j ∧
    (LAw j x (.inl k) → muL K { x with p := step prog x.p k v } j + 1 + charge K (x.p.cpu k) ≤
      muL K x j) := by
  have hag : ({ x with p := step prog x.p k v } : Joint n m).ag j = x.ag j := rfl
  by_cases hph : lph (x.ag j).pc ≠ 0
  · have js := jsafe_reach hr
    have hb := (lender_lock js j).1 hph
    by_cases hs : x.p.g "lk_owner" ((x.ag j).l "q") = (x.ag j).l "tk"
    · have hown := owner_stable_cpu hr j ⟨hph, rfl, hs.symm⟩ k v
      have e : muL K { x with p := step prog x.p k v } j = muL K x j := by
        unfold muL lockL
        rw [hag, ite_eq_left hph, ite_eq_left hph]
        show (if (step prog x.p k v).g "lk_owner" ((x.ag j).l "q") = (x.ag j).l "tk" then _ else _) + _ = _
        rw [hown, ite_eq_left hs, ite_eq_left hs]
      rw [e]
      refine ⟨Nat.le_refl _, fun ha => ?_⟩
      unfold LAw at ha
      rw [ite_eq_right (fun h => h.2 hs)] at ha
      exact absurd ha (by simp)
    · have W := waitQ_cpu hK hL hn hr k v ((x.ag j).l "q") ((x.ag j).l "tk") hb hs
      have hmu : muL K x j = LENDER_TENURE_MAX + K.record + K.drop +
          waitQ K x ((x.ag j).l "q") ((x.ag j).l "tk") + LTAIL := by
        unfold muL lockL; rw [ite_eq_left hph, ite_eq_right hs]
      have haw : LAw j x (.inl k) →
          HoldsTicket (x.p.cpu k) ((x.ag j).l "q") (x.p.g "lk_owner" ((x.ag j).l "q")) := fun ha => by
        unfold LAw at ha; rw [ite_eq_left ⟨hph, hs⟩] at ha; exact ha
      by_cases e : (step prog x.p k v).g "lk_owner" ((x.ag j).l "q") = (x.ag j).l "tk"
      · have hmu' : muL K { x with p := step prog x.p k v } j = lcost K (x.ag j) + LTAIL := by
          unfold muL lockL
          rw [hag, ite_eq_left hph]
          show (if (step prog x.p k v).g "lk_owner" ((x.ag j).l "q") = (x.ag j).l "tk" then _ else _) + _ = _
          rw [ite_eq_left e]
        have hc := lcost_le_ceiling (K := K) (lph_range hph)
        have := (W.2 e).2
        rw [hmu, hmu']
        exact ⟨by omega, fun _ => by omega⟩
      · have hmu' : muL K { x with p := step prog x.p k v } j = LENDER_TENURE_MAX + K.record +
            K.drop + waitQ K { x with p := step prog x.p k v } ((x.ag j).l "q") ((x.ag j).l "tk") +
            LTAIL := by
          unfold muL lockL
          rw [hag, ite_eq_left hph]
          show (if (step prog x.p k v).g "lk_owner" ((x.ag j).l "q") = (x.ag j).l "tk" then _ else _) + _ = _
          rw [ite_eq_right e]
        have W1 := W.1 e
        rw [hmu, hmu']
        exact ⟨by omega, fun ha => by have := W1.2 (haw ha); omega⟩
  · have h0 : lph (x.ag j).pc = 0 := Decidable.not_not.1 hph
    rw [muL_of_lph0 h0 hag]
    refine ⟨Nat.le_refl _, fun ha => ?_⟩
    unfold LAw at ha
    rw [ite_eq_right (fun h => h.1 h0)] at ha
    exact absurd ha (by simp)

/-- **Another lender's step and a lender's call**, as `muL_cpu`. -/
theorem muL_lender (hK : K.OK) (hL : LENDER_TENURE_MAX ≤ K.core) (hn : n ≤ Scheduler.Loop.NCPU)
    (hr : JReach x) (j j' : Fin m) (hj : j' ≠ j) (v : Nat) (hne : (x.ag j').pc ≠ LRET) :
    muL K (lstep x j' v) j ≤ muL K x j ∧
    (LAw j x (.inr j') → muL K (lstep x j' v) j + 1 + lcharge K (x.ag j') ≤ muL K x j) := by
  have hag : (lstep x j' v).ag j = x.ag j := step_cpu_other RunQueue3.prog x.sa j' j v (Ne.symm hj)
  by_cases hph : lph (x.ag j).pc ≠ 0
  · have js := jsafe_reach hr
    have hb := (lender_lock js j).1 hph
    by_cases hs : x.p.g "lk_owner" ((x.ag j).l "q") = (x.ag j).l "tk"
    · have hown := owner_stable_lender hr j ⟨hph, rfl, hs.symm⟩ j' hj v
      have e : muL K (lstep x j' v) j = muL K x j := by
        unfold muL lockL
        rw [hag, ite_eq_left hph, ite_eq_left hph, hown, ite_eq_left hs, ite_eq_left hs]
      rw [e]
      refine ⟨Nat.le_refl _, fun ha => ?_⟩
      unfold LAw at ha
      rw [ite_eq_right (fun h => h.2 hs)] at ha
      exact absurd (Sum.inr.inj ha) hj
    · have W := waitQ_lender hK hL hn hr j' v hne ((x.ag j).l "q") ((x.ag j).l "tk") hb hs
      have hmu : muL K x j = LENDER_TENURE_MAX + K.record + K.drop +
          waitQ K x ((x.ag j).l "q") ((x.ag j).l "tk") + LTAIL := by
        unfold muL lockL; rw [ite_eq_left hph, ite_eq_right hs]
      have haw : LAw j x (.inr j') →
          lholds (x.ag j') ((x.ag j).l "q") (x.p.g "lk_owner" ((x.ag j).l "q")) := fun ha => by
        unfold LAw at ha; rw [ite_eq_left ⟨hph, hs⟩] at ha; exact ha
      by_cases e : (lstep x j' v).p.g "lk_owner" ((x.ag j).l "q") = (x.ag j).l "tk"
      · have hmu' : muL K (lstep x j' v) j = lcost K (x.ag j) + LTAIL := by
          unfold muL lockL
          rw [hag, ite_eq_left hph, ite_eq_left e]
        have hc := lcost_le_ceiling (K := K) (lph_range hph)
        have := (W.2 e).2
        rw [hmu, hmu']
        exact ⟨by omega, fun _ => by omega⟩
      · have hmu' : muL K (lstep x j' v) j = LENDER_TENURE_MAX + K.record + K.drop +
            waitQ K (lstep x j' v) ((x.ag j).l "q") ((x.ag j).l "tk") + LTAIL := by
          unfold muL lockL
          rw [hag, ite_eq_left hph, ite_eq_right e]
        have W1 := W.1 e
        rw [hmu, hmu']
        exact ⟨by omega, fun ha => by have := W1.2 (haw ha); omega⟩
  · have h0 : lph (x.ag j).pc = 0 := Decidable.not_not.1 hph
    rw [muL_of_lph0 h0 hag]
    refine ⟨Nat.le_refl _, fun ha => ?_⟩
    unfold LAw at ha
    rw [ite_eq_right (fun h => h.1 h0)] at ha
    exact absurd (Sum.inr.inj ha) hj

/-- Another lender's next call changes no lender's measure. -/
theorem muL_lcall (j j' : Fin m) (hj : j' ≠ j) (hp : (x.ag j').pc = LRET) :
    muL K (lcall x j') j = muL K x j := by
  have hag : (lcall x j').ag j = x.ag j := by
    show upd x.ag j' { x.ag j' with pc := 3 } j = _; rw [upd_ne _ _ _ _ (Ne.symm hj)]
  have hw : ∀ q tk, waitQ K (lcall x j') q tk = waitQ K x q tk := fun q tk => by
    unfold waitQ
    congr 1
    refine cpuSum_congr (fun i => ?_)
    by_cases hi : i = j'
    · subst hi
      show lcostAhead K _ _ _ (upd x.ag i { x.ag i with pc := 3 } i) = _
      rw [upd_same]
      unfold lcostAhead
      rw [ite_eq_right (fun h => h.1 (by show lph 3 = 0; decide)),
        ite_eq_right (fun h => h.1 (by rw [hp]; show lph LRET = 0; decide))]
    · show lcostAhead K _ _ _ (upd x.ag j' { x.ag j' with pc := 3 } i) = _
      rw [upd_ne _ _ _ _ hi]
  unfold muL lockL
  rw [hag, hw]
  rfl

end others

/-! ## J3 -/

/-- **J3, A LENDER'S CALL IS BOUNDED** (scheduler/whole4_jq.lean's
`LenderCallBounded`). -/
theorem lender_call_bounded : LenderCallBounded n m := by
  intro K hK hL hn j x hr hp σ c ha
  rw [← muL_entry (K := K) j hp]
  refine JCharged.bound (I := fun _ => True) (M := fun y => muL K y j) ?_ hr trivial ha
  intro x a v hr _ hP
  have hne : (x.ag j).pc ≠ LRET := hP
  cases a with
  | inl k =>
    have hc : (jact x (.inl k) v).ag j = x.ag j := rfl
    have W := muL_cpu hK hL hn hr j k v
    refine ⟨fun _ => ⟨trivial, W.1, W.2⟩, fun hP' _ => absurd ?_ hP'⟩
    show inCall ((jact x (.inl k) v).ag j)
    rw [hc]; exact hP
  | inr j' =>
    by_cases hj : j' = j
    · subst hj
      have e : jact x (.inr j') v = lstep x j' v := by
        show (if (x.ag j').pc = LRET then lcall x j' else lstep x j' v) = _
        rw [ite_eq_right hne]
      obtain ⟨h1, h2⟩ := muL_own (K := K) hK hL hn hr j' v hne
      refine ⟨fun hP' => ⟨trivial, ?_⟩, fun hP' hA => ?_⟩
      · rw [e] at hP' ⊢; exact h1 hP'
      · rw [e] at hP'; exact h2 hP' hA
    · by_cases hp' : (x.ag j').pc = LRET
      · have e : jact x (.inr j') v = lcall x j' := by
          show (if (x.ag j').pc = LRET then lcall x j' else lstep x j' v) = _
          rw [ite_eq_left hp']
        have hag : (lcall x j').ag j = x.ag j := by
          show upd x.ag j' { x.ag j' with pc := 3 } j = _; rw [upd_ne _ _ _ _ (Ne.symm hj)]
        have nA : ¬ LAw j x (.inr j') := fun ha => by
          unfold LAw at ha
          split at ha
          · exact absurd ha.1 (by rw [hp']; decide)
          · exact hj (Sum.inr.inj ha)
        refine ⟨fun _ => ⟨trivial, ?_, fun hA => absurd hA nA⟩, fun hP' _ => absurd ?_ hP'⟩
        · show muL K (jact x (.inr j') v) j ≤ muL K x j
          rw [e, muL_lcall j j' hj hp']
          exact Nat.le_refl _
        · show inCall ((jact x (.inr j') v).ag j)
          rw [e, hag]; exact hP
      · have e : jact x (.inr j') v = lstep x j' v := by
          show (if (x.ag j').pc = LRET then lcall x j' else lstep x j' v) = _
          rw [ite_eq_right hp']
        have hag : (lstep x j' v).ag j = x.ag j :=
          step_cpu_other RunQueue3.prog x.sa j' j v (Ne.symm hj)
        have W := muL_lender hK hL hn hr j j' hj v hp'
        refine ⟨fun _ => ⟨trivial, ?_, ?_⟩, fun hP' _ => absurd ?_ hP'⟩
        · show muL K (jact x (.inr j') v) j ≤ muL K x j
          rw [e]; exact W.1
        · intro hA
          show muL K (jact x (.inr j') v) j + 1 + lcharge K (x.ag j') ≤ muL K x j
          rw [e]; exact W.2 hA
        · show inCall ((jact x (.inr j') v).ag j)
          rw [e, hag]; exact hP

/-- info: 'Scheduler.Whole4.lender_call_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lender_call_bounded

end Scheduler.Whole4
