-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_wait

/-!
# time/callout_wait_c.lean

The callout lock's wait in the build the kernel is (PLAN.md, G8p,
Part 2, L2a). The default build binds corelock_acquire and
corelock_release to concurrency/lockorder.c's wrappers, and a callout
segment takes its lock masked (time/callout.c), so the wrappers' work
is masked work of the segment and of every tenure it waits behind:
the record of the lock after the real acquire returns, and the drop
before the real release. callout_wait.lean's `lock_wait_bounded`
counts the model's steps and none of these.

This module charges them, as scheduler/whole4_live.lean does for the
scheduler's pass: a step of the CPU awaited that takes it into its
section is charged `record`, and a step that advances the lock's
owner word is charged `drop` (`wcharge`). `lock_wait_charged`: the
steps and the charges of the CPUs awaited, from a waiter's spin to
its own entry, come to at most

    CALLOUT_WAIT_MAX n + record + (n - 1) * (record + drop)

the waiter's own record at its entry and a record and a drop for each
of the n - 1 tenures there can be ahead of it. The ranking is
callout_wait's with what the CPUs ahead still owe the checker added
(`pend`); that no step raises it is read off callout_wait's own
lemmas of `term` (a CPU not ahead has term 0 and stays so; a CPU
inside its section cannot go back to its spin, whose term is larger),
so no instruction of the program is stepped again here.

Trusted, as for the scheduler's pass (arch/x86_64/INVARIANTS.md): that
the wrapper's record and drop are done at those two steps, and that
their returning C paths have the operations
concurrency/lockorder_cost.lean writes.
-/

set_option warningAsError true

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

instance (k : Fin n) (s : Sys n) (j : Fin n) : Decidable (AwL k s j) := by
  unfold AwL; infer_instance

/-- What the build charges a tenure of a callout lock: the wrapper's
record after the acquire, its drop before the release. -/
structure Charges where
  record : Nat
  drop : Nat

/-- What a CPU ahead of ticket `t` at lock `q` still owes the checker:
its drop inside the section, its record and its drop before. -/
def pend (K : Charges) (q t : Nat) (c : Cpu) : Nat :=
  if ahead q t c then (if inCrit c then K.drop else K.record + K.drop) else 0

theorem pend_le (K : Charges) (q t : Nat) (c : Cpu) : pend K q t c ≤ K.record + K.drop := by
  unfold pend; repeat' split
  all_goals omega

theorem pend_zero {K : Charges} {q t : Nat} {c : Cpu} (h : ¬ ahead q t c) : pend K q t c = 0 := by
  unfold pend; simp only [h, ↓reduceIte]

theorem pend_crit {K : Charges} {q t : Nat} {c : Cpu} (h : inCrit c) : pend K q t c ≤ K.drop := by
  unfold pend; simp only [h, ↓reduceIte]; split <;> omega

/-- The checker's work at a step of CPU `j`, for the waiter `k`: the
record where the step takes `j` into its section, the drop where it
advances the owner word of the lock `k` waits for. -/
def wcharge (K : Charges) (k : Fin n) (s : Sys n) (j : Fin n) (v : Nat) : Nat :=
  (if ¬ inCrit (s.cpu j) ∧ inCrit ((step prog s j v).cpu j) then K.record else 0) +
  (if (step prog s j v).g "cl_owner" (lq (s.cpu k)) = s.g "cl_owner" (lq (s.cpu k)) + 1
    then K.drop else 0)

/-- model/Progress.lean's `Awaited` for the wait, weighted: a step of
the CPU awaited counts once and with the checker's work at it. -/
inductive ChargedW (K : Charges) (k : Fin n) : Sys n → Trace n → Nat → Prop
  | nil (s : Sys n) : ChargedW K k s [] 0
  | hit {s : Sys n} {j : Fin n} {v : Nat} {σ : Trace n} {c : Nat} :
      Waiting k s → AwL k s j → ChargedW K k (step prog s j v) σ c →
      ChargedW K k s ((j, v) :: σ) (c + 1 + wcharge K k s j v)
  | miss {s : Sys n} {j : Fin n} {v : Nat} {σ : Trace n} {c : Nat} :
      Waiting k s → ¬ AwL k s j → ChargedW K k (step prog s j v) σ c →
      ChargedW K k s ((j, v) :: σ) c

theorem ChargedW.zero_of_done {K : Charges} {k : Fin n} {σ : Trace n} {c : Nat}
    (h : ChargedW K k s σ c) (hP : ¬ Waiting k s) : c = 0 := by
  cases h with
  | nil => rfl
  | hit h1 _ _ => exact absurd h1 hP
  | miss h1 _ _ => exact absurd h1 hP

/-- The rank of callout_wait.lean: the waiter's spin and the terms of
the CPUs ahead. -/
def waitRank (k : Fin n) (s : Sys n) : Nat :=
  spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k) +
    cpuSum s.cpu (term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k))))

/-- What the CPUs ahead of the waiter owe the checker. -/
def owed (K : Charges) (k : Fin n) (s : Sys n) : Nat :=
  cpuSum s.cpu (pend K (lq (s.cpu k)) ((s.cpu k).l "tk"))

private theorem sum_fall {α : Type} (f f' : α → Nat) (δ : Nat) :
    ∀ (L : List α), (∀ x ∈ L, f' x ≤ f x) → ∀ k ∈ L, f' k + δ ≤ f k →
      (L.map f').sum + δ ≤ (L.map f).sum
  | [], _, _, hk, _ => by simp at hk
  | a :: L, hle, k, hk, hd => by
    have h1 := hle a (List.mem_cons.2 (Or.inl rfl))
    have h2 := sum_map_le f' f L (fun b hb => hle b (List.mem_cons.2 (Or.inr hb)))
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hk with e | e
    · subst e; omega
    · have := sum_fall f f' δ L (fun b hb => hle b (List.mem_cons.2 (Or.inr hb))) k e hd
      omega

/-- A step of another CPU while the waiter waits: what is owed does
not rise, and falls by the step's charge when the CPU is the one
awaited. -/
theorem owed_other (K : Charges) (k i : Fin n) (v : Nat) (hr : Reach prog (init n) s)
    (hP : Waiting k s) (hik : i ≠ k) :
    owed K k (step prog s i v) + (if AwL k s i then wcharge K k s i v else 0) ≤ owed K k s := by
  obtain ⟨Q, hQ⟩ := inv_reach hr
  have hLk := (hQ.lock.2.1 k).1 hP.1
  have hk : (step prog s i v).cpu k = s.cpu k := step_other i k v hik
  have hoth : ∀ c, c ≠ i → (step prog s i v).cpu c = s.cpu c :=
    fun c hc => step_other i c v (Ne.symm hc)
  have hown := term_own (lq (s.cpu k)) ((s.cpu k).l "tk") i v hLk.2
  -- a CPU whose ticket is the owner's is ahead of the waiter
  have hahead : holding (s.cpu i) → lq (s.cpu i) = lq (s.cpu k) →
      (s.cpu i).l "tk" = s.g "cl_owner" (lq (s.cpu k)) →
      ahead (lq (s.cpu k)) ((s.cpu k).l "tk") (s.cpu i) := by
    intro h1 h2 h3
    have hne := hQ.lock.2.2 i k hik h1 hP.1 h2
    exact ⟨h1, h2, by omega⟩
  have hX : (if AwL k s i then wcharge K k s i v else 0) ≤ wcharge K k s i v := by
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  unfold owed
  rw [hk]
  -- the stepping CPU's own debt falls by the charge
  have hi : pend K (lq (s.cpu k)) ((s.cpu k).l "tk") ((step prog s i v).cpu i) +
      (if AwL k s i then wcharge K k s i v else 0) ≤
      pend K (lq (s.cpu k)) ((s.cpu k).l "tk") (s.cpu i) := by
    rcases owner_step (s := s) i v (lq (s.cpu k)) with ho | ⟨hci, hqi, ho, hnh⟩
    · have hd : (if (step prog s i v).g "cl_owner" (lq (s.cpu k)) =
          s.g "cl_owner" (lq (s.cpu k)) + 1 then K.drop else 0) = 0 := by
        rw [ho]; simp
      have hw : wcharge K k s i v =
          (if ¬ inCrit (s.cpu i) ∧ inCrit ((step prog s i v).cpu i) then K.record else 0) := by
        unfold wcharge; rw [hd, Nat.add_zero]
      by_cases ha : ahead (lq (s.cpu k)) ((s.cpu k).l "tk") (s.cpu i)
      · refine Nat.le_trans (Nat.add_le_add_left hX _) ?_
        rw [hw]
        by_cases hc : inCrit (s.cpu i)
        · rw [ite_eq_right (fun h => h.1 hc), Nat.add_zero]
          have hpre : pend K (lq (s.cpu k)) ((s.cpu k).l "tk") (s.cpu i) = K.drop := by
            unfold pend; simp only [ha, hc, ↓reduceIte]
          rw [hpre]
          by_cases ha' : ahead (lq (s.cpu k)) ((s.cpu k).l "tk") ((step prog s i v).cpu i)
          · by_cases hc' : inCrit ((step prog s i v).cpu i)
            · exact pend_crit hc'
            · -- back from the section to the spin: the term would rise
              exfalso
              have h1 := hown.1
              have hT : term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k)))
                  (s.cpu i) = rk (s.cpu i) := by
                unfold term; simp only [ha, hc, ↓reduceIte]
              have hT' : term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k)))
                  ((step prog s i v).cpu i) =
                  spin (s.g "cl_owner" (lq (s.cpu k))) ((step prog s i v).cpu i) +
                    CALLOUT_SECTION_MAX := by
                unfold term; simp only [ha', hc', ↓reduceIte]
              have := rk_le_section (s.cpu i) (inSeg_of_inCrit hc)
              have := spin_pos (s.g "cl_owner" (lq (s.cpu k))) ((step prog s i v).cpu i)
              omega
          · rw [pend_zero ha']; exact Nat.zero_le _
        · have hpre : pend K (lq (s.cpu k)) ((s.cpu k).l "tk") (s.cpu i) =
              K.record + K.drop := by
            unfold pend; simp only [ha, hc, ↓reduceIte]
          rw [hpre]
          by_cases hc' : inCrit ((step prog s i v).cpu i)
          · rw [ite_eq_left ⟨hc, hc'⟩]
            have := pend_crit (K := K) (q := lq (s.cpu k)) (t := (s.cpu k).l "tk") hc'
            omega
          · rw [ite_eq_right (fun h => hc' h.2), Nat.add_zero]
            exact pend_le _ _ _ _
      · -- not ahead: not awaited; its term is 0 and stays 0, so it is not ahead after
        have hnA : ¬ AwL k s i := fun hA => ha (hahead hA.1 hA.2.1 hA.2.2)
        have h0 := term_zero (o := s.g "cl_owner" (lq (s.cpu k))) ha
        have ha' : ¬ ahead (lq (s.cpu k)) ((s.cpu k).l "tk") ((step prog s i v).cpu i) := by
          intro h
          have := term_pos (o := s.g "cl_owner" (lq (s.cpu k))) h
          have := hown.1
          omega
        rw [pend_zero ha', ite_eq_right hnA]; exact Nat.zero_le _
    · -- the release of the waiter's lock by `i`, inside its section
      refine Nat.le_trans (Nat.add_le_add_left hX _) ?_
      have htki : (s.cpu i).l "tk" = s.g "cl_owner" (lq (s.cpu k)) := by
        have := (hQ.lock.2.1 i).2.2 hci; rw [hqi] at this; exact this
      have hai := hahead (holding_of_inCrit hci) hqi htki
      have hpre : pend K (lq (s.cpu k)) ((s.cpu k).l "tk") (s.cpu i) = K.drop := by
        unfold pend; simp only [hai, hci, ↓reduceIte]
      rw [hpre, pend_zero (fun h => hnh h.1), Nat.zero_add]
      unfold wcharge
      rw [ite_eq_right (fun h => h.1 hci), Nat.zero_add]
      split <;> omega
  -- every other CPU's debt is as it was
  have hle : ∀ c ∈ List.finRange n,
      pend K (lq (s.cpu k)) ((s.cpu k).l "tk") ((step prog s i v).cpu c) ≤
        pend K (lq (s.cpu k)) ((s.cpu k).l "tk") (s.cpu c) := by
    intro c _
    by_cases hc : c = i
    · subst hc; omega
    · rw [hoth c hc]; exact Nat.le_refl _
  exact sum_fall (fun c => pend K (lq (s.cpu k)) ((s.cpu k).l "tk") (s.cpu c))
    (fun c => pend K (lq (s.cpu k)) ((s.cpu k).l "tk") ((step prog s i v).cpu c)) _
    (List.finRange n) hle i (List.mem_finRange i) hi

/-- The waiter's own step that leaves it waiting: nothing owed
changes, and the step is charged nothing. -/
theorem owed_own (K : Charges) (k : Fin n) (v : Nat) (hP : Waiting k s)
    (hP' : Waiting k (step prog s k v)) :
    owed K k (step prog s k v) = owed K k s ∧ wcharge K k s k v = 0 := by
  obtain ⟨hlq, htk, hg, -, -⟩ := spin_own k v hP hP'.2
  constructor
  · unfold owed
    rw [hlq, htk]
    unfold cpuSum
    congr 1
    refine List.map_congr_left (fun c _ => ?_)
    by_cases hc : c = k
    · subst hc
      rw [pend_zero (by rw [← htk]; unfold ahead; omega), pend_zero (by unfold ahead; omega)]
    · rw [step_other (s := s) k c v (Ne.symm hc)]
  · unfold wcharge
    rw [ite_eq_right (fun h => hP'.2 h.2), hg]
    simp

/-- The step that ends the wait is the waiter's own, into its
section: charged its record and no drop. -/
theorem wcharge_last (K : Charges) (k j : Fin n) (v : Nat) (hP : Waiting k s)
    (hP' : ¬ Waiting k (step prog s j v)) : j = k ∧ wcharge K k s j v ≤ K.record := by
  have hjk : j = k := by
    apply Classical.byContradiction
    intro hne
    apply hP'
    unfold Waiting
    rw [step_other (s := s) j k v hne]
    exact hP
  subst hjk
  refine ⟨rfl, ?_⟩
  unfold wcharge
  have hd : (if (step prog s j v).g "cl_owner" (lq (s.cpu j)) =
      s.g "cl_owner" (lq (s.cpu j)) + 1 then K.drop else 0) = 0 := by
    rcases owner_step (s := s) j v (lq (s.cpu j)) with ho | ⟨hci, -, -, -⟩
    · rw [ho]; simp
    · exact absurd hci hP.2
  rw [hd, Nat.add_zero]
  split <;> omega

/-- The weighted rank never rises while the waiter waits, falls by
one and the charge at a step of the CPU awaited, and covers the last
step. -/
theorem charged_le (K : Charges) (k : Fin n) {σ : Trace n} {c : Nat}
    (hr : Reach prog (init n) s) (ha : ChargedW K k s σ c) :
    c ≤ waitRank k s + K.record + owed K k s := by
  induction ha with
  | nil => exact Nat.zero_le _
  | @hit s j v σ c hP hA hrest ih =>
    by_cases hP' : Waiting k (step prog s j v)
    · obtain ⟨m', hm', -, hlt⟩ := (wait_ranked k).step j v hr hP rfl hP'
      have hm : m' = waitRank k (step prog s j v) := hm'
      have h1 := ih (hr.next j v)
      have h2 := hlt hA
      have h3 : waitRank k s = spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k) +
          cpuSum s.cpu (term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k)))) :=
        rfl
      by_cases hjk : j = k
      · subst hjk
        obtain ⟨e1, e2⟩ := owed_own K j v hP hP'
        rw [e1] at h1; rw [e2]; omega
      · have := owed_other K k j v hr hP hjk
        rw [ite_eq_left hA] at this
        omega
    · have h0 := hrest.zero_of_done hP'
      obtain ⟨-, hw⟩ := wcharge_last K k j v hP hP'
      have hpos := spin_pos (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k)
      unfold waitRank
      omega
  | @miss s j v σ c hP hA hrest ih =>
    by_cases hP' : Waiting k (step prog s j v)
    · obtain ⟨m', hm', hle, -⟩ := (wait_ranked k).step j v hr hP rfl hP'
      have hm : m' = waitRank k (step prog s j v) := hm'
      have h1 := ih (hr.next j v)
      have h3 : waitRank k s = spin (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k) +
          cpuSum s.cpu (term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k)))) :=
        rfl
      by_cases hjk : j = k
      · subst hjk
        obtain ⟨e1, -⟩ := owed_own K j v hP hP'
        rw [e1] at h1; omega
      · have := owed_other K k j v hr hP hjk
        rw [ite_eq_right hA] at this
        omega
    · have h0 := hrest.zero_of_done hP'
      omega

/-- The wait for a callout lock with the checker's work in it. -/
def CALLOUT_WAIT_OF (K : Charges) (n : Nat) : Nat :=
  CALLOUT_WAIT_MAX n + K.record + (n - 1) * (K.record + K.drop)

/-- **The callout lock's wait in a checked build is bounded.** A CPU
with a ticket for a callout lock, in its spin: along any execution,
the steps of the CPUs whose tickets are served before it is inside
its section, and the checker's record and drop charged to them (each
tenure ahead its record and its drop; the waiter's own record at its
entry), come to at most `CALLOUT_WAIT_OF K n`. -/
theorem lock_wait_charged (K : Charges) (k : Fin n) (hr : Reach prog (init n) s)
    {σ : Trace n} {c : Nat} (ha : ChargedW K k s σ c) : c ≤ CALLOUT_WAIT_OF K n := by
  have hb := charged_le K k hr ha
  have hsp := spin_le (s.g "cl_owner" (lq (s.cpu k))) (s.cpu k)
  have hsum : cpuSum s.cpu (term (lq (s.cpu k)) ((s.cpu k).l "tk") (s.g "cl_owner" (lq (s.cpu k)))) +
      (6 + CALLOUT_SECTION_MAX) ≤ n * (6 + CALLOUT_SECTION_MAX) := by
    have := sum_le_pred (fun c => term (lq (s.cpu k)) ((s.cpu k).l "tk")
      (s.g "cl_owner" (lq (s.cpu k))) (s.cpu c)) (6 + CALLOUT_SECTION_MAX) k
      (term_zero (by unfold ahead; omega)) (List.finRange n) (List.mem_finRange k)
      (fun a _ => term_le _ _ _ _)
    rwa [List.length_finRange] at this
  have hown : owed K k s + (K.record + K.drop) ≤ n * (K.record + K.drop) := by
    have := sum_le_pred (fun c => pend K (lq (s.cpu k)) ((s.cpu k).l "tk") (s.cpu c))
      (K.record + K.drop) k (pend_zero (by unfold ahead; omega)) (List.finRange n)
      (List.mem_finRange k) (fun a _ => pend_le _ _ _ _)
    rwa [List.length_finRange] at this
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold CALLOUT_WAIT_OF CALLOUT_WAIT_MAX
  unfold waitRank at hb
  simp only [Nat.add_sub_cancel, Nat.succ_mul] at hsum hown ⊢
  omega

/-- With nothing charged it is callout_wait.lean's bound. -/
theorem wait_of_zero (n : Nat) : CALLOUT_WAIT_OF ⟨0, 0⟩ n = CALLOUT_WAIT_MAX n := by
  simp [CALLOUT_WAIT_OF]

/-- A segment from its ticket to its unmask, with its own section and
its own drop: n tenures, each a spin's end, a section, a record and a
drop. -/
theorem wait_and_section_of (K : Charges) (hn : 1 ≤ n) :
    CALLOUT_WAIT_OF K n + CALLOUT_SECTION_MAX + K.drop =
      n * (6 + CALLOUT_SECTION_MAX + K.record + K.drop) := by
  unfold CALLOUT_WAIT_OF CALLOUT_WAIT_MAX
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_add]
  omega

/-! No `sorry` beneath the theorem. -/

/-- info: 'Time.Callout.lock_wait_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_wait_charged

end Time.Callout
