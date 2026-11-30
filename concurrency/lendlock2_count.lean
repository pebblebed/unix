-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_cover
import concurrency.lend_walk2_count

/-!
# concurrency/lendlock2_count.lean

The lending is counted, of `concurrency/lendlock2.lean`'s listing (PEB-1098,
stage three): `lend.lean`'s equation over the locks' records, extended for
dead-lock retirement (`405`) and thread-record recycling (`386..395`):

  lent(t, p) = back(t, p) + lockSum s.g t p NLOCKS + cpuSum s.cpu (J t p)

for every `(t, p)` not in the one-instruction recycle window between zeroing
`lent[t, p]` (pc `390`) and zeroing `back[t, p]` (pc `391`, `recZeroing`).
Every thread lent to by a record is a candidate of that lock (`Cand`), hence
never recycling; so `lends_counted`, `epri_covers`, and `hop_covers` hold
unconditionally at every reachable state on `n ≤ MAX_CPUS = 8` CPUs under SC:

* `lend_counts`: the count equation off `recZeroing`.
* `lends_counted`: a record that lends is counted at every instant (`C:`).
* `epri_covers`: `Lend.best s.g (inh[u]) b ≤ tepri[u]` for every lending lock `u`.
* `hop_covers`: after a hop's `lend_inherit`, `Lend.best s.g o b ≤ p`.
* `counted_attained`: a nonzero net count has a lending record or a `J` CPU.
* `counts_exact`: with no chain lock held (and off `recZeroing`), the count
  equals `lockSum` exactly (`C=`).
* `recycle_clean_loans` (`R:`, loan half): a recycling thread at `386..390`
  has no lock lending to it, no CPU in `J` for it, and `lent = back` at every
  level.

No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Concurrency.LendLock2
open Model
open Concurrency.LendWalk2.Base (lk lockSum lockSum_step lk_le_lockSum lockSum_zero)

variable {n : Nat} {s : Sys n}

/-- What a CPU holds of a count that its record's words do not show:
a `lent` added before the words are set, a `back` not yet added
after they are changed. -/
def J (t p : Nat) (c : Cpu) : Nat :=
  if ((c.pc = 126 ∨ c.pc = 127 ∨ c.pc = 132 ∨ c.pc = 155 ∨ c.pc = 156 ∨ c.pc = 161 ∨ c.pc = 349 ∨
        c.pc = 350 ∨ c.pc = 355) ∧ t = c.l "t" ∧ p = c.l "p") ∨
      ((c.pc = 57 ∨ c.pc = 133 ∨ c.pc = 162 ∨ c.pc = 283 ∨ c.pc = 356) ∧ t = c.l "t" ∧
        p = c.l "e") ∨
      (c.pc = 144 ∧ t = c.l "i" ∧ p = c.l "e") then 1 else 0

/-- Thread `t` is between zeroing `lent[t*4+p]` (pc `390`) and zeroing
`back[t*4+p]` (pc `391`) during record recycling. -/
def recZeroing (s : Sys n) (t p : Nat) : Prop :=
  ∃ c : Fin n, c.val + 1 = t ∧ (s.cpu c).pc = 391 ∧ (s.cpu c).l "q" = p

/-- Per-CPU auxiliary bounds for `Cnt`. -/
structure CntOK (c : Cpu) : Prop where
  pBR : (342 ≤ c.pc ∧ c.pc ≤ 359) → c.l "p" < 4
  eB : ((56 ≤ c.pc ∧ c.pc ≤ 57) ∨ (130 ≤ c.pc ∧ c.pc ≤ 133) ∨ (143 ≤ c.pc ∧ c.pc ≤ 144) ∨
    (282 ≤ c.pc ∧ c.pc ≤ 283) ∨ (353 ≤ c.pc ∧ c.pc ≤ 356)) → c.l "e" < 4
  recTop : (386 ≤ c.pc ∧ c.pc ≤ 395) → c.l "top" = 0
  recQ : (390 ≤ c.pc ∧ c.pc ≤ 391) → c.l "q" < 4

/-- **The counts' invariant.** -/
structure Cnt (s : Sys n) : Prop where
  cpu : ∀ c, CntOK (s.cpu c)
  tepB : ∀ u, s.g "tepri" u < 4
  inhR : ∀ b, s.g "inh" b ≠ 0 → 1 ≤ b ∧ b ≤ NLOCKS
  /-- A CPU at pc `144` (between `inh[ts] := 0` and `back[i*4+e] += 1` in
  `lend_waive`) still has `i` as a candidate of `x`, because it holds `x`'s
  chain and `waiters[x] = 1`. -/
  waiveC : ∀ c : Fin n, (s.cpu c).pc = 144 → Cand s ((s.cpu c).l "i") ((s.cpu c).l "x")
  /-- At pc `391`, `lent[(c+1)*4+q]` was just zeroed at pc `390`. -/
  recLent : ∀ c : Fin n, (s.cpu c).pc = 391 →
    s.g "lent" ((c.val + 1) * 4 + (s.cpu c).l "q") = 0
  /-- Off the one-instruction recycle window `390 -> 391`, a thread's count
  at a level equals the lending records plus the CPUs in `J`. -/
  cnt : ∀ t p, t ≠ 0 → p < 4 → ¬ recZeroing s t p →
    s.g "lent" (t * 4 + p) =
      s.g "back" (t * 4 + p) + lockSum s.g t p NLOCKS + cpuSum s.cpu (J t p)

/-! ## General helpers -/

theorem cnt_upd {P : Cpu → Prop} (h : ∀ c : Fin n, P (s.cpu c)) (k : Fin n) (c' : Cpu)
    (hc : P c') : ∀ c, P (upd s.cpu k c' c) := by
  intro c
  by_cases e : c = k
  · subst e; rw [upd_same]; exact hc
  · rw [upd_ne _ _ _ _ e]; exact h c

/-- Two levels below `NPRIO`: the count's index names the thread and level. -/
theorem idx_inj {t p a q : Nat} (hp : p < 4) (hq : q < 4) :
    t * 4 + p = a * 4 + q ↔ t = a ∧ p = q := by omega

/-- A recycling thread (`386..395`) is not a candidate of any lock. -/
theorem rec_not_cand (hI : Inv s) (h : Cnt s) {c : Fin n}
    (hr : 386 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 395) (b : Nat) :
    ¬ Cand s (c.val + 1) b := by
  intro hc
  rcases hc with ho | ⟨j, ej, -, hw⟩
  · have htop := (h.cpu c).recTop hr
    have hown := (hI.cpu c).ownsA (by omega) b (by rw [hI.ids c]; exact ho)
    exact hown.1 htop
  · have hje : j = c := Fin.ext (by omega)
    subst hje
    rcases hw with h1 | h2
    · unfold relWin at h1; omega
    · unfold tranWin at h2; omega

/-- A recycling thread (`386..395`) has no lock lending to it (`lockSum = 0`). -/
theorem rec_lockSum_zero (hI : Inv s) (hC : CInv s) (h : Cnt s) {c : Fin n}
    (hr : 386 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 395) (p : Nat) :
    lockSum s.g (c.val + 1) p NLOCKS = 0 := by
  apply lockSum_zero
  intro b he
  have hcand := hC.lends b (by rw [he]; omega)
  rw [he] at hcand
  exact rec_not_cand hI h hr b hcand

/-- No CPU `j` has `J (c.val + 1) p (s.cpu j) ≠ 0` while `c` is recycling (`386..395`). -/
theorem rec_J_zero (hI : Inv s) (hC : CInv s) (hPop : Popped s) (hV : Cov s) (h : Cnt s)
    {c : Fin n} (hr : 386 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 395) (j : Fin n) (p : Nat) :
    J (c.val + 1) p (s.cpu j) = 0 := by
  unfold J
  split
  · rename_i hJ
    exfalso
    rcases hJ with ⟨hp, ht, -⟩ | ⟨hp, ht, -⟩ | ⟨hp, ht, -⟩
    · rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI h hr _ hcand
      · obtain ⟨w, hw1, hw2, -⟩ := hPop j (by omega)
        simp only [pT, hp, show ¬ (316 ≤ 349 ∧ 349 ≤ 324) by omega, ↓reduceIte] at hw1
        have hwc : w = c := Fin.ext (by omega)
        subst hwc; omega
      · obtain ⟨w, hw1, hw2, -⟩ := hPop j (by omega)
        simp only [pT, hp, show ¬ (316 ≤ 350 ∧ 350 ≤ 324) by omega, ↓reduceIte] at hw1
        have hwc : w = c := Fin.ext (by omega)
        subst hwc; omega
      · obtain ⟨w, hw1, hw2, -⟩ := hPop j (by omega)
        simp only [pT, hp, show ¬ (316 ≤ 355 ∧ 355 ≤ 324) by omega, ↓reduceIte] at hw1
        have hwc : w = c := Fin.ext (by omega)
        subst hwc; omega
    · rcases hp with hp | hp | hp | hp | hp
      · have hts := (hC.cpu j).tSelf (by omega)
        have hjc : j = c := Fin.ext (by have := hI.ids j; omega)
        subst hjc; omega
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI h hr _ hcand
      · have hto := (hC.cpu j).tO (by omega)
        have ho := (hV.cpu j).oPos (by omega)
        have hcand := hC.pinned j (by unfold pinP; omega) ho
        rw [← hto, ← ht] at hcand; exact rec_not_cand hI h hr _ hcand
      · have hts := (hC.cpu j).tSelf (by omega)
        have hjc : j = c := Fin.ext (by have := hI.ids j; omega)
        subst hjc; omega
      · obtain ⟨w, hw1, hw2, -⟩ := hPop j (by omega)
        simp only [pT, hp, show ¬ (316 ≤ 356 ∧ 356 ≤ 324) by omega, ↓reduceIte] at hw1
        have hwc : w = c := Fin.ext (by omega)
        subst hwc; omega
    · have hcand := h.waiveC j hp
      rw [← ht] at hcand
      exact rec_not_cand hI h hr _ hcand
  · rfl

theorem rec_cpuSum_zero (hI : Inv s) (hC : CInv s) (hPop : Popped s) (hV : Cov s) (h : Cnt s)
    {c : Fin n} (hr : 386 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 395) (p : Nat) :
    cpuSum s.cpu (J (c.val + 1) p) = 0 :=
  cpuSum_eq_zero (fun j => rec_J_zero hI hC hPop hV h hr j p)

/-- While CPU `c` is pinned at `x` (`pinP`), any step of another CPU `k ≠ c`
preserves `Cand s t ((s.cpu c).l "x")` for any `t ≠ 0`. -/
theorem cand_step_pin (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s)
    {c k : Fin n} (hck : c ≠ k) (hpin : pinP (s.cpu c).pc) {t : Nat} (ht : t ≠ 0)
    (hcand : Cand s t ((s.cpu c).l "x")) (v : Nat) :
    Cand (step prog s k v) t ((s.cpu c).l "x") := by
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hcand
  have hN : (s.cpu k).pc < 412 := by omega
  have hhold : Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := pin_holds hI hK hpin
  have hflg : s.g "waiters" ((s.cpu c).l "x") = 1 := pin_flag hI hK hF c hpin
  cases hx : cdPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblCd hN hx
    rw [← progL.2] at hi
    simp only [cdOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at ho
    obtain ⟨⟨⟨⟨⟨⟨he, k1⟩, k2⟩, -⟩, h6⟩, h7⟩, hq⟩ := ho
    rw [step_execOK hi he]
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, q6⟩, -⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
    have e1 := exec_keepsW k1 s.g (s.cpu k) v
    have e2 := exec_keepsW k2 s.g (s.cpu k) v
    have hl := exec_frame s.g (s.cpu k) v ins
    have hid := Wait.exec_id s.g (s.cpu k) v ins
    exact hcand.keep hI.ids k
      (fun he => Or.inl (by rw [e1]; exact he))
      (fun u hu _ => by rw [e2]; exact hu)
      (fun hwin _ _ => Or.inl (by rw [tranWin_congr e2]; exact win_sound hid hl h6 h7 q6 hwin))
  | true =>
    simp only [cdPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · -- 17: br tt 244
      step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl (by simp only [↓reduceIte]; omega)))), rfl⟩)
    · -- 18: cas owner[l] 0 self
      step_simp hp prog_eq
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
      · simp only [h0, ↓reduceIte]
        exact hcand.keep hI.ids k
          (fun he => Or.inl (by
            simp only [Store.set_def]
            split
            · rename_i eb; exfalso
              have hne : (s.cpu c).l "x" ≠ (s.cpu k).l "l" := by
                intro e; rw [e] at he; omega
              exact hne eb.2
            · exact he))
          (fun _ hu _ => hu)
          (fun _ _ e2 => Or.inr (by simp [Store.set_def, hself]))
      · simp only [h0, ↓reduceIte]
        exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
          (fun _ _ _ => Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only; omega)))), by simp [upd_apply]⟩)
    · -- 19: br (old == 0) 22
      step_simp hp prog_eq
      by_cases h0 : (s.cpu k).l "old" = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte]
        exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
          (fun _ _ _ => Or.inr (by rw [(hI.cpu k).wonB (Or.inl hp) h0, hI.ids k]))
      · simp only [h0, beq_iff_eq, ↓reduceIte]
        exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
          (fun _ _ _ => Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only; omega))))), rfl⟩)
    · -- 40: cas owner[l] 0 self (holds cls[l]+1 -> l ≠ x)
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
      · simp only [h0, ↓reduceIte]
        exact hcand.keep hI.ids k
          (fun he => Or.inl (by simp [Store.set_def, Ne.symm hne, he]))
          (fun _ hu _ => hu)
          (fun _ _ e2 => absurd e2 hne)
      · simp only [h0, ↓reduceIte]
        exact hcand.keep hI.ids k
          (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · -- 41: br (old == 0) 46
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      split <;> exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · -- 47: xchg on[self] l
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      have hself : (s.cpu k).l "self" = k.val + 1 := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he)
        (fun u hu hne' => by
          simp only [Store.set_def]
          split
          · rename_i eu; rw [hself] at eu; exact absurd eu.2 hne'
          · exact hu)
        (fun _ _ e2 => absurd e2 hne)
    · -- 50..53, 56: hold cls[l]+1 -> l ≠ x
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      split <;> exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (outHolds hI (by unfold outerP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · -- 93, 95, 103, 118, 127, 143, 147, 156
      step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · exact ((hI.cpu k).dead (Or.inl hp)).elim
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · -- 256: xchg owner[l] 0
      have hrl := (hI.cpu k).relL (by omega)
      have hown := (hI.cpu k).topOwned (Or.inl (by omega)) (by rw [← hrl.1]; exact hrl.2)
      rw [← hrl.1, hI.ids k] at hown
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => by
          by_cases eb : (s.cpu c).l "x" = (s.cpu k).l "l"
          · right
            rw [eb] at he
            exact ⟨by rw [← he, hown], eb.symm, Or.inl (Or.inl rfl)⟩
          · left; simp [Store.set_def, eb, he])
        (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · -- 257: load w waiters[l]
      step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun _ _ e2 => Or.inl ⟨Or.inl (Or.inr (Or.inl ⟨rfl, by simp [upd_apply, e2, hflg]⟩)), by simp [upd_apply]⟩)
    · -- 258: br (w == 0) 261
      step_simp hp prog_eq
      by_cases hw0 : (s.cpu k).l "w" = 0
      · simp only [hw0, beq_self_eq_true, ↓reduceIte]
        exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
          (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
      · simp only [hw0, beq_iff_eq, ↓reduceIte]
        exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
          (fun _ _ _ => Or.inl ⟨Or.inl (Or.inr (Or.inr (by dsimp only; omega))), rfl⟩)
    · -- 274, 276, 277, 278, 279, 282, 305, 350: all hold cls[l]+1 -> l ≠ x
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      split <;> exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · -- 305: xchg on[t] 0
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he)
        (fun u hu _ => by
          simp only [Store.set_def]
          split
          · rfl
          · exact hu)
        (fun _ _ e2 => absurd e2 hne)
    · -- 350: xchg inh[ts] t
      have hne : (s.cpu k).l "l" ≠ (s.cpu c).l "x" :=
        Ne.symm (lock_ne_of_chain hI hck hhold (relHolds hI (by unfold relP; omega)))
      step_simp hp prog_eq
      exact hcand.keep hI.ids k
        (fun he => Or.inl he) (fun _ hu _ => hu) (fun _ _ e2 => absurd e2 hne)
    · -- 405: xchg inh[rl] 0
      step_simp hp prog_eq
      exact hcand.keep hI.ids k (fun he => Or.inl he) (fun _ hu _ => hu)
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)

/-- Preservation of `waiveC` when `k` is not entering pc `144`. -/
theorem waiveC_step_other (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    (h : Cnt s) (k : Fin n) (v : Nat) (hnotEnter : ((step prog s k v).cpu k).pc ≠ 144) :
    ∀ c : Fin n, ((step prog s k v).cpu c).pc = 144 →
      Cand (step prog s k v) (((step prog s k v).cpu c).l "i")
        (((step prog s k v).cpu c).l "x") := by
  intro c hc
  by_cases e : c = k
  · subst e; exact absurd hc hnotEnter
  · have hc' : (step prog s k v).cpu c = s.cpu c := step_cpu_other prog s k c v e
    rw [hc'] at hc ⊢
    exact cand_step_pin hI hK hF hC e (by unfold pinP; omega) ((hV.cpu c).iPos (by omega))
      (h.waiveC c hc) v

/-! ## Across a step -/

/-- Helper: `recZeroing` is unchanged when `k` neither enters nor leaves pc `391`. -/
theorem recZeroing_same {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt} (k : Fin n)
    (h0 : (s.cpu k).pc ≠ 391) (h1 : c'.pc ≠ 391) (t p : Nat) :
    recZeroing { g := g', cpu := upd s.cpu k c', ctx := ctx } t p ↔ recZeroing s t p := by
  unfold recZeroing
  constructor
  · rintro ⟨c, e1, e2, e3⟩
    by_cases e : c = k
    · subst e; simp only [upd_same] at e2; exact absurd e2 h1
    · simp only [upd_ne _ _ _ _ e] at e2 e3; exact ⟨c, e1, e2, e3⟩
  · rintro ⟨c, e1, e2, e3⟩
    by_cases e : c = k
    · subst e; exact absurd e2 h0
    · refine ⟨c, e1, ?_, ?_⟩ <;> simp only [upd_ne _ _ _ _ e] <;> assumption

/-- A step that writes no count and no record, and neither enters nor leaves `391`. -/
theorem Cnt.keep (h : Cnt s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hl : g' "lent" = s.g "lent") (hb : g' "back" = s.g "back")
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hno391a : (s.cpu k).pc ≠ 391) (hno391b : c'.pc ≠ 391)
    (hwaive : ∀ c : Fin n, (upd s.cpu k c' c).pc = 144 →
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx }
        ((upd s.cpu k c' c).l "i") ((upd s.cpu k c' c).l "x"))
    (hc : CntOK c') (hJ : ∀ t p, J t p c' = J t p (s.cpu k)) :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine ⟨cnt_upd h.cpu k c' hc, fun u => ?_, fun b hb' => ?_, hwaive, ?_, fun t p ht' hp' hrz => ?_⟩
  · show g' "tepri" u < 4
    rw [ht]; exact h.tepB u
  · replace hb' : g' "inh" b ≠ 0 := hb'
    rw [hi] at hb'; exact h.inhR b hb'
  · intro c hc391
    by_cases e : c = k
    · subst e; simp only [upd_same] at hc391; exact absurd hc391 hno391b
    · simp only [upd_ne _ _ _ _ e] at hc391 ⊢; rw [hl]; exact h.recLent c hc391
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have hrz0 : ¬ recZeroing s t p := fun hr => hrz ((recZeroing_same k hno391a hno391b t p).2 hr)
    have h1 := h.cnt t p ht' hp' hrz0
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p 0 (fun b _ => by unfold lk; rw [hi, ht]) NLOCKS).2
      (by omega)
    rw [hl, hb, h3, hJ] at *
    omega

/-- A step that adds to a count (`lent` or `back`). -/
theorem Cnt.count (h : Cnt s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt}
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hno391a : (s.cpu k).pc ≠ 391) (hno391b : c'.pc ≠ 391)
    (hwaive : ∀ c : Fin n, (upd s.cpu k c' c).pc = 144 →
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx }
        ((upd s.cpu k c' c).l "i") ((upd s.cpu k c' c).l "x"))
    (hrecL : ∀ c : Fin n, (s.cpu c).pc = 391 →
      g' "lent" ((c.val + 1) * 4 + (s.cpu c).l "q") = 0)
    (hc : CntOK c')
    (hcnt : ∀ t p, t ≠ 0 → p < 4 →
      g' "lent" (t * 4 + p) + s.g "back" (t * 4 + p) + J t p (s.cpu k) =
      s.g "lent" (t * 4 + p) + g' "back" (t * 4 + p) + J t p c') :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine ⟨cnt_upd h.cpu k c' hc, fun u => ?_, fun b hb' => ?_, hwaive, ?_, fun t p ht' hp' hrz => ?_⟩
  · show g' "tepri" u < 4
    rw [ht]; exact h.tepB u
  · replace hb' : g' "inh" b ≠ 0 := hb'
    rw [hi] at hb'; exact h.inhR b hb'
  · intro c hc391
    by_cases e : c = k
    · subst e; simp only [upd_same] at hc391; exact absurd hc391 hno391b
    · simp only [upd_ne _ _ _ _ e] at hc391 ⊢; exact hrecL c hc391
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have hrz0 : ¬ recZeroing s t p := fun hr => hrz ((recZeroing_same k hno391a hno391b t p).2 hr)
    have h1 := h.cnt t p ht' hp' hrz0
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p 0 (fun b _ => by unfold lk; rw [hi, ht]) NLOCKS).2
      (by omega)
    have h4 := hcnt t p ht' hp'
    rw [h3]
    omega

/-- A step that writes a word of the record of lock `x`. -/
theorem Cnt.words (h : Cnt s) (k : Fin n) {c' : Cpu} {g' : Store} {ctx : Nat → Ctxt} (x : Nat)
    (hl : g' "lent" = s.g "lent") (hb : g' "back" = s.g "back")
    (hfr : ∀ b, b ≠ x → g' "inh" b = s.g "inh" b ∧ g' "tepri" b = s.g "tepri" b)
    (hx : 1 ≤ x ∧ x ≤ NLOCKS)
    (hno391a : (s.cpu k).pc ≠ 391) (hno391b : c'.pc ≠ 391)
    (hwaive : ∀ c : Fin n, (upd s.cpu k c' c).pc = 144 →
      Cand { g := g', cpu := upd s.cpu k c', ctx := ctx }
        ((upd s.cpu k c' c).l "i") ((upd s.cpu k c' c).l "x"))
    (hc : CntOK c')
    (htep : g' "tepri" x < 4)
    (hcnt : ∀ t p, t ≠ 0 → p < 4 →
      lk s.g t p x + J t p (s.cpu k) = lk g' t p x + J t p c') :
    Cnt { g := g', cpu := upd s.cpu k c', ctx := ctx } := by
  refine ⟨cnt_upd h.cpu k c' hc, fun u => ?_, fun b hb' => ?_, hwaive, ?_, fun t p ht' hp' hrz => ?_⟩
  · show g' "tepri" u < 4
    by_cases e : u = x
    · rw [e]; exact htep
    · rw [(hfr u e).2]; exact h.tepB u
  · replace hb' : g' "inh" b ≠ 0 := hb'
    by_cases e : b = x
    · rw [e]; exact hx
    · rw [(hfr b e).1] at hb'; exact h.inhR b hb'
  · intro c hc391
    by_cases e : c = k
    · subst e; simp only [upd_same] at hc391; exact absurd hc391 hno391b
    · simp only [upd_ne _ _ _ _ e] at hc391 ⊢; rw [hl]; exact h.recLent c hc391
  · show g' "lent" (t * 4 + p) =
      g' "back" (t * 4 + p) + lockSum g' t p NLOCKS + cpuSum (upd s.cpu k c') (J t p)
    have hrz0 : ¬ recZeroing s t p := fun hr => hrz ((recZeroing_same k hno391a hno391b t p).2 hr)
    have h1 := h.cnt t p ht' hp' hrz0
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have h3 := (lockSum_step s.g g' t p x (fun b e => by
      unfold lk; rw [(hfr b e).1, (hfr b e).2]) NLOCKS).1 hx
    have h4 := hcnt t p ht' hp'
    rw [hl, hb]
    omega

/-! ## The table -/

/-- The pcs at which a CPU holds something of a count. -/
def jB (p : Nat) : Bool :=
  p == 126 || p == 127 || p == 132 || p == 155 || p == 156 || p == 161 || p == 349 || p == 350 ||
  p == 355 || p == 57 || p == 133 || p == 162 || p == 283 || p == 356 || p == 144

theorem J_out {c : Cpu} (h : jB c.pc = false) (t p : Nat) : J t p c = 0 := by
  simp only [jB, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  unfold J
  split
  · rename_i hc; omega
  · rfl

def nPBR (p : Nat) : Bool := rg 342 359 p
def nEB (p : Nat) : Bool := rg 56 57 p || rg 130 133 p || rg 143 144 p || rg 282 283 p || rg 353 356 p
def nRecTop (p : Nat) : Bool := rg 386 395 p
def nRecQ (p : Nat) : Bool := rg 390 391 p

/-- The instruction writes no count and no record, is outside `J`, `391`, `143`, `144`,
and carries every clause of `CntOK`. -/
def cnOK (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "lent" && ins.keepsW "back" && ins.keepsW "inh" &&
  ins.keepsW "tepri" && !jB p && p != 391 && p != 143 &&
  (ins.nextPcs p).all fun q =>
    !jB q && q != 391 && q != 144 &&
    stayOK nPBR ["p"] p q ins.def? &&
    stayOK nEB ["e"] p q ins.def? &&
    stayOK nRecTop ["top"] p q ins.def? &&
    stayOK nRecQ ["q"] p q ins.def?

def nPcs : List Nat :=
  [55, 56, 57, 125, 126, 127, 129, 131, 132, 133, 142, 143, 144, 150, 151, 152, 154, 155, 156,
   158, 159, 160, 161, 162, 163, 281, 282, 283, 341, 348, 349, 350, 352, 354, 355, 356,
   385, 389, 390, 391, 405]

theorem tblN : allPcs progL.1 412 (fun p => nPcs.contains p) cnOK = true := by
  decide +kernel

theorem CntOK.keep {c c' : Cpu} {d : Option String} (h : CntOK c)
    (hl : ∀ y, d ≠ some y → c'.l y = c.l y)
    (k1 : stayOK nPBR ["p"] c.pc c'.pc d = true)
    (k2 : stayOK nEB ["e"] c.pc c'.pc d = true)
    (k3 : stayOK nRecTop ["top"] c.pc c'.pc d = true)
    (k4 : stayOK nRecQ ["q"] c.pc c'.pc d = true) :
    CntOK c' := by
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨a1, a2⟩ := stay_sound (R := nPBR) k1 (by simp only [nPBR, rg_iff]; omega)
    simp only [nPBR, rg_iff] at a1
    rw [hl _ (a2 "p" (by simp))]
    exact h.pBR (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := nEB) k2
      (by simp only [nEB, Bool.or_eq_true, rg_iff]; omega)
    simp only [nEB, Bool.or_eq_true, rg_iff] at a1
    rw [hl _ (a2 "e" (by simp))]
    exact h.eB (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := nRecTop) k3 (by simp only [nRecTop, rg_iff]; omega)
    simp only [nRecTop, rg_iff] at a1
    rw [hl _ (a2 "top" (by simp))]
    exact h.recTop (by omega)
  · obtain ⟨a1, a2⟩ := stay_sound (R := nRecQ) k4 (by simp only [nRecQ, rg_iff]; omega)
    simp only [nRecQ, rg_iff] at a1
    rw [hl _ (a2 "q" (by simp))]
    exact h.recQ (by omega)

theorem neutral_n (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    {k : Fin n} {v : Nat} {ins : Instr} (h : Cnt s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : cnOK (s.cpu k).pc ins = true) :
    Cnt (step prog s k v) := by
  simp only [cnOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpl, k1⟩, k2⟩, k3⟩, k4⟩, hj⟩, h391a⟩, h143⟩, hq⟩ := hx
  obtain ⟨⟨⟨⟨⟨⟨q1, q391⟩, q144⟩, q2⟩, q3⟩, q4⟩, q5⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hw := waiveC_step_other hI hK hF hC hV h k v (by rw [step_plain hi hpl]; simp [upd_same, q144])
  rw [step_plain hi hpl] at hw ⊢
  exact h.keep k (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _)
    (exec_keepsW k3 _ _ _) (exec_keepsW k4 _ _ _) h391a q391 hw
    ((h.cpu k).keep (exec_frame _ _ _ _) q2 q3 q4 q5)
    (fun t p => by rw [J_out q1, J_out hj])

/-! ## The cases by name -/

/-- A `lent` added for a non-recycling thread `a`: the CPU holds one more of that count. -/
theorem Cnt.lentAdd (h : Cnt s) (k : Fin n) {c' : Cpu} {ctx : Nat → Ctxt} (a q : Nat)
    (hq : q < 4)
    (hno391a : (s.cpu k).pc ≠ 391) (hno391b : c'.pc ≠ 391)
    (hwaive : ∀ c : Fin n, (upd s.cpu k c' c).pc = 144 →
      Cand { g := s.g.set "lent" (a * 4 + q) (s.g "lent" (a * 4 + q) + 1),
             cpu := upd s.cpu k c', ctx := ctx }
        ((upd s.cpu k c' c).l "i") ((upd s.cpu k c' c).l "x"))
    (hnotRec : ∀ c : Fin n, (s.cpu c).pc = 391 → a ≠ c.val + 1)
    (hc : CntOK c')
    (hJ : ∀ t p, J t p c' = J t p (s.cpu k) + (if t = a ∧ p = q then 1 else 0)) :
    Cnt { g := s.g.set "lent" (a * 4 + q) (s.g "lent" (a * 4 + q) + 1),
          cpu := upd s.cpu k c', ctx := ctx } := by
  refine h.count k
    (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
    hno391a hno391b hwaive ?_ hc (fun t p ht hp => ?_)
  · intro c hc391
    have hq' := (h.cpu c).recQ (by omega)
    have hne : (c.val + 1) * 4 + (s.cpu c).l "q" ≠ a * 4 + q := fun e =>
      hnotRec c hc391 ((idx_inj hq' hq).1 e).1.symm
    simp only [Store.set_def, hne, and_false, ↓reduceIte]
    exact h.recLent c hc391
  · rw [hJ t p]
    by_cases e : t = a ∧ p = q
    · obtain ⟨rfl, rfl⟩ := e
      simp [Store.set_def] <;> omega
    · have : t * 4 + p ≠ a * 4 + q := fun e' => e ((idx_inj hp hq).1 e')
      simp [Store.set_def, this, e] <;> omega

/-- A `back` added: the CPU holds one less. -/
theorem Cnt.backAdd (h : Cnt s) (k : Fin n) {c' : Cpu} {ctx : Nat → Ctxt} (a q : Nat)
    (hq : q < 4)
    (hno391a : (s.cpu k).pc ≠ 391) (hno391b : c'.pc ≠ 391)
    (hwaive : ∀ c : Fin n, (upd s.cpu k c' c).pc = 144 →
      Cand { g := s.g.set "back" (a * 4 + q) (s.g "back" (a * 4 + q) + 1),
             cpu := upd s.cpu k c', ctx := ctx }
        ((upd s.cpu k c' c).l "i") ((upd s.cpu k c' c).l "x"))
    (hc : CntOK c')
    (hJ : ∀ t p, J t p (s.cpu k) = J t p c' + (if t = a ∧ p = q then 1 else 0)) :
    Cnt { g := s.g.set "back" (a * 4 + q) (s.g "back" (a * 4 + q) + 1),
          cpu := upd s.cpu k c', ctx := ctx } := by
  refine h.count k
    (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
    hno391a hno391b hwaive
    (fun c hc391 => by simp only [Store.set_def]; exact h.recLent c hc391) hc (fun t p ht hp => ?_)
  rw [hJ t p]
  by_cases e : t = a ∧ p = q
  · obtain ⟨rfl, rfl⟩ := e
    simp [Store.set_def] <;> omega
  · have : t * 4 + p ≠ a * 4 + q := fun e' => e ((idx_inj hp hq).1 e')
    simp [Store.set_def, this, e] <;> omega

set_option hygiene false in
/-- The stepping CPU's four `CntOK` clauses at its new pc. -/
macro "jk " hp:ident : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_⟩
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).pBR (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).eB (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).recTop (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left
  first
    | (focus (intro hq; dsimp only at hq; omega))
    | (focus (
        intro hq
        have hf := (h.cpu k).recQ (by dsimp only at hq; omega)
        first | (simp [upd_apply]; done) | (simpa [upd_apply] using hf)))
    | rotate_left))

/-- A load of the level a record lends: a level. -/
theorem n_lde (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 129 ∨ (s.cpu k).pc = 142 ∨ (s.cpu k).pc = 281 ∨
      (s.cpu k).pc = 352) : Cnt (step prog s k v) := by
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp hp prog_eq; simp [upd_same])
    revert hw; step_simp hp prog_eq; intro hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp
    intro _; simpa [upd_apply] using h.tepB _

/-- The release found a level among the sleepers that remain. -/
theorem n_341 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 341) :
    Cnt (step prog s k v) := by
  have hw := waiveC_step_other hI hK hF hC hV h k v (by
    step_simp hp prog_eq; split <;> simp [upd_same])
  revert hw; step_simp hp prog_eq; intro hw
  split <;> rename_i hc
  · simp only [hc, ↓reduceIte] at hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp; intro _; exact of_decide_eq_true hc
  · simp only [hc, ↓reduceIte] at hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp

/-- The lock whose record the CPU is at is a lock. -/
theorem ts_lock (hI : Inv s) (hF : FInv s) (k : Fin n)
    (hp : (52 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 56) ∨ (119 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 156) ∨
      (278 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 282) ∨ (342 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 359)) :
    1 ≤ (s.cpu k).l "ts" ∧ (s.cpu k).l "ts" ≤ NLOCKS := by
  rcases hp with hp | hp | hp | hp
  · rw [(hF.cpu k).tsBlk (by omega)]; exact (hI.cpu k).lRange (by omega)
  · rw [(hF.cpu k).tsX (by omega)]; exact (hI.cpu k).xB (by omega)
  · rw [(hF.cpu k).tsRel (by omega)]
    have h1 := (hI.cpu k).relL (by omega)
    have h2 := (hI.cpu k).topB
    omega
  · rw [(hF.cpu k).tsRel (by omega)]
    have h1 := (hI.cpu k).relL (by omega)
    have h2 := (hI.cpu k).topB
    omega

/-- `lend_inherit` counts the level it is about to lend. -/
theorem n_lent (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hPop : Popped s)
    (hV : Cov s) (h : Cnt s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 125 ∨ (s.cpu k).pc = 131 ∨ (s.cpu k).pc = 154 ∨ (s.cpu k).pc = 348 ∨
      (s.cpu k).pc = 354) : Cnt (step prog s k v) := by
  have hpb : (s.cpu k).l "p" < 4 := by
    by_cases hw : (s.cpu k).pc ≤ 233
    · simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega)
    · exact (h.cpu k).pBR (by omega)
  have hnotRec : ∀ c : Fin n, (s.cpu c).pc = 391 → (s.cpu k).l "t" ≠ c.val + 1 := by
    intro c hc391 he
    rcases hp with hp | hp | hp | hp | hp
    · have hto := (hC.cpu k).tO (by omega)
      have ho := (hV.cpu k).oPos (by omega)
      have hcand := hC.pinned k (by unfold pinP; omega) ho
      rw [← hto, he] at hcand; exact rec_not_cand hI h (by omega) _ hcand
    · have hto := (hC.cpu k).tO (by omega)
      have ho := (hV.cpu k).oPos (by omega)
      have hcand := hC.pinned k (by unfold pinP; omega) ho
      rw [← hto, he] at hcand; exact rec_not_cand hI h (by omega) _ hcand
    · have hto := (hC.cpu k).tO (by omega)
      have ho := (hV.cpu k).oPos (by omega)
      have hcand := hC.pinned k (by unfold pinP; omega) ho
      rw [← hto, he] at hcand; exact rec_not_cand hI h (by omega) _ hcand
    · obtain ⟨w, hw1, hw2, -⟩ := hPop k (by omega)
      simp only [pT, hp, show ¬ (316 ≤ 348 ∧ 348 ≤ 324) by omega, ↓reduceIte] at hw1
      have hwc : w = c := Fin.ext (by omega); subst hwc; omega
    · obtain ⟨w, hw1, hw2, -⟩ := hPop k (by omega)
      simp only [pT, hp, show ¬ (316 ≤ 354 ∧ 354 ≤ 324) by omega, ↓reduceIte] at hw1
      have hwc : w = c := Fin.ext (by omega); subst hwc; omega
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp hp prog_eq; simp [upd_same])
    revert hw; step_simp hp prog_eq; intro hw
    refine h.lentAdd k _ _ hpb (by omega) (by simp) hw hnotRec ?_
      (fun t p => by simp [J, hp, upd_apply])
    jk hp

/-- The old level is given back: by `lend_return`, `lend_inherit` after a raise, or `lend_waive`. -/
theorem n_back (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s)
    (h : Cnt s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 57 ∨ (s.cpu k).pc = 133 ∨ (s.cpu k).pc = 144 ∨ (s.cpu k).pc = 283 ∨
      (s.cpu k).pc = 356) : Cnt (step prog s k v) := by
  have heb : (s.cpu k).l "e" < 4 := (h.cpu k).eB (by omega)
  rcases hp with hp | hp | hp | hp | hp
  all_goals
    have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp hp prog_eq; simp [upd_same])
    revert hw; step_simp hp prog_eq; intro hw
    refine h.backAdd k _ _ heb (by omega) (by simp) hw ?_
      (fun t p => by simp [J, hp, upd_apply])
    jk hp

set_option hygiene false in
/-- A write of a record's word (not pc `143`), leaving `htep` and the `lk`/`J` equation. -/
macro "jwr " hp:ident : tactic => `(tactic| (
  have hx := ts_lock hI hF k (by omega)
  have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp $hp prog_eq; simp [upd_same])
  revert hw; step_simp $hp prog_eq; intro hw
  refine h.words k ((s.cpu k).l "ts")
    (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (fun b hb => by simp [Store.set_def, hb]) hx (by omega) (by simp) hw ?_ ?_ (fun t p ht hp4 => ?_)
  · jk $hp))

/-- The record's thread cleared: what it lent is owed back. -/
theorem n_clr (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 282) :
    Cnt (step prog s k v) := by
  rcases hp with hp | hp
  all_goals
    have hi := (hV.cpu k).iRd (by omega)
    have him := (hV.cpu k).iMine (by omega)
    have he := (hV.cpu k).eRd (by omega)
    jwr hp
    · simpa [Store.set_def] using h.tepB _
    · have e1 : s.g "inh" ((s.cpu k).l "ts") = (s.cpu k).l "t" := by rw [← hi]; exact him
      by_cases e : t = (s.cpu k).l "t" ∧ p = (s.cpu k).l "e"
      · obtain ⟨rfl, rfl⟩ := e
        simp [lk, J, hp, upd_apply, Store.set_def, e1, ← he, ht]
      · have e' : ¬ (t = (s.cpu k).l "t" ∧ p = s.g "tepri" ((s.cpu k).l "ts")) := by
          rw [← he]; exact e
        simp [lk, J, hp, upd_apply, Store.set_def, e1, e, e', ht]

/-- `lend_waive` clears `inh[ts]` and enters pc `144`, establishing `waiveC`. -/
theorem n_143 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 143) : Cnt (step prog s k v) := by
  have hx := ts_lock hI hF k (by omega)
  have hi := (hV.cpu k).iRd (by omega)
  have he := (hV.cpu k).eRd (by omega)
  have hipos := (hV.cpu k).iPos (by omega)
  have hts := (hF.cpu k).tsX (by omega)
  have hcandK : Cand s ((s.cpu k).l "i") ((s.cpu k).l "x") := by
    have hinh : s.g "inh" ((s.cpu k).l "x") = (s.cpu k).l "i" := by rw [← hts, hi]
    have hne : s.g "inh" ((s.cpu k).l "x") ≠ 0 := by rw [hinh]; exact hipos
    rw [← hinh]; exact hC.lends _ hne
  have hother : ∀ c : Fin n, c ≠ k → (s.cpu c).pc = 144 →
      Cand (step prog s k v) ((s.cpu c).l "i") ((s.cpu c).l "x") :=
    fun c ek hc => cand_step_pin hI hK hF hC ek (by unfold pinP; omega) ((hV.cpu c).iPos (by omega))
      (h.waiveC c hc) v
  revert hother; step_simp hp prog_eq; intro hother
  refine h.words k ((s.cpu k).l "ts")
    (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
    (fun b hb => by simp [Store.set_def, hb]) hx (by omega) (by simp) ?_ ?_ ?_ (fun t p ht hp4 => ?_)
  · intro c hc
    by_cases ek : c = k
    · subst ek
      simp only [upd_same, upd_apply]
      exact hcandK.keep hI.ids c
        (fun h1 => Or.inl (by simp [Store.set_def, h1]))
        (fun _ hu _ => by simp [Store.set_def, hu])
        (fun hw _ _ => by simp only [relWin, tranWin] at hw; omega)
    · simp only [upd_ne _ _ _ _ ek] at hc ⊢
      exact hother c ek hc
  · jk hp
  · simpa [Store.set_def] using h.tepB _
  · by_cases e : t = (s.cpu k).l "i" ∧ p = (s.cpu k).l "e"
    · obtain ⟨rfl, rfl⟩ := e
      simp [lk, J, hp, upd_apply, Store.set_def, ← hi, ← he, ht]
    · have e' : ¬ (t = s.g "inh" ((s.cpu k).l "ts") ∧ p = s.g "tepri" ((s.cpu k).l "ts")) := by
        rw [← he, ← hi]; exact e
      simp [lk, J, hp, upd_apply, Store.set_def, e, e', ht]

/-- The level written before the thread: the record lends to nobody yet. -/
theorem n_lvl0 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 126 ∨ (s.cpu k).pc = 155 ∨ (s.cpu k).pc = 349) :
    Cnt (step prog s k v) := by
  have hpb : (s.cpu k).l "p" < 4 := by
    by_cases hw : (s.cpu k).pc ≤ 233
    · simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega)
    · exact (h.cpu k).pBR (by omega)
  rcases hp with hp | hp | hp
  all_goals
    have hn := (hV.cpu k).none (by omega)
    jwr hp
    · simpa [Store.set_def] using hpb
    · have e0 : t ≠ 0 := ht
      simp [lk, J, hp, upd_apply, Store.set_def, hn, e0]

/-- The thread written: the record shows what the CPU counted. -/
theorem n_inh (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 127 ∨ (s.cpu k).pc = 156 ∨ (s.cpu k).pc = 350) :
    Cnt (step prog s k v) := by
  rcases hp with hp | hp | hp
  all_goals
    have hn := (hV.cpu k).none (by omega)
    have htp := (hV.cpu k).tepEq (by omega)
    jwr hp
    · simpa [Store.set_def] using h.tepB _
    · have e0 : t ≠ 0 := ht
      simp [lk, J, hp, upd_apply, Store.set_def, hn, htp, e0]

/-- A raise: the new level is the record's, the old one owed back. -/
theorem n_lvl1 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 132 ∨ (s.cpu k).pc = 355) : Cnt (step prog s k v) := by
  have hpb : (s.cpu k).l "p" < 4 := by
    by_cases hw : (s.cpu k).pc ≤ 233
    · simpa [NPRIO, Concurrency.Lend.NPRIO] using (hI.cpu k).pB (by omega)
    · exact (h.cpu k).pBR (by omega)
  rcases hp with hp | hp
  all_goals
    have hm := (hV.cpu k).mine (by omega)
    have he := (hV.cpu k).eRd (by omega)
    jwr hp
    · simpa [Store.set_def] using hpb
    · by_cases e1 : t = (s.cpu k).l "t" <;> by_cases e2 : p = (s.cpu k).l "p" <;>
        by_cases e3 : p = (s.cpu k).l "e" <;>
        simp [lk, J, hp, upd_apply, Store.set_def, hm, ← he, e1, e2, e3] <;> omega

/-- Recycle entry check (`385: br (top == 0) 397`): establishes `recTop`. -/
theorem n_385 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 385) : Cnt (step prog s k v) := by
  have hw := waiveC_step_other hI hK hF hC hV h k v (by
    step_simp hp prog_eq; split <;> simp [upd_same])
  revert hw; step_simp hp prog_eq; intro hw
  split <;> rename_i hc
  · simp only [hc, ↓reduceIte] at hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp; intro _; exact beq_iff_eq.1 hc
  · simp only [hc, ↓reduceIte] at hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp

/-- Recycle loop header (`389: br (q < 4) 394`): establishes `recQ`. -/
theorem n_389 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 389) : Cnt (step prog s k v) := by
  have hw := waiveC_step_other hI hK hF hC hV h k v (by
    step_simp hp prog_eq; split <;> simp [upd_same])
  revert hw; step_simp hp prog_eq; intro hw
  split <;> rename_i hc
  · simp only [hc, ↓reduceIte] at hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp; intro _; exact of_decide_eq_true hc
  · simp only [hc, ↓reduceIte] at hw
    refine h.keep k rfl rfl rfl rfl (by omega) (by simp) hw ?_ (fun t p => by simp [J, hp])
    jk hp

/-- Recycle zeroes `lent[self*4+q]` (`390 -> 391`), entering `recZeroing` with `recLent = 0`. -/
theorem n_390 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 390) : Cnt (step prog s k v) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by
    rw [(hI.cpu k).selfOff (by omega), hI.ids k]
  have hq4 : (s.cpu k).l "q" < 4 := (h.cpu k).recQ (by omega)
  have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp hp prog_eq; simp [upd_same])
  revert hw; step_simp hp prog_eq; intro hw
  refine ⟨cnt_upd h.cpu k _ (by jk hp), h.tepB, h.inhR, hw, ?_, fun t p ht hp4 hrz => ?_⟩
  · intro c hc391
    by_cases e : c = k
    · subst e; simp [upd_same, Store.set_def, hself]
    · simp only [upd_ne _ _ _ _ e] at hc391 ⊢
      have hqc := (h.cpu c).recQ (by omega)
      have hne : (c.val + 1) * 4 + (s.cpu c).l "q" ≠ (s.cpu k).l "self" * 4 + (s.cpu k).l "q" := by
        rw [hself]; intro e'; exact e (Fin.ext (by have := (idx_inj hqc hq4).1 e'; omega))
      simp only [Store.set_def, hne, and_false, ↓reduceIte]
      exact h.recLent c hc391
  · have hne : t ≠ k.val + 1 ∨ p ≠ (s.cpu k).l "q" := by
      refine Classical.byContradiction fun hne' => hrz ⟨k, ?_, ?_, ?_⟩
      · omega
      · simp [upd_same]
      · simp [upd_same, upd_apply]; omega
    have hidx : t * 4 + p ≠ (s.cpu k).l "self" * 4 + (s.cpu k).l "q" := by
      rw [hself]; intro e'; have := (idx_inj hp4 hq4).1 e'; omega
    have hrz0 : ¬ recZeroing s t p := by
      rintro ⟨c, ec1, ec2, ec3⟩
      have eck : c ≠ k := fun e => by subst e; omega
      exact hrz ⟨c, ec1, by simp only [upd_ne _ _ _ _ eck]; exact ec2,
        by simp only [upd_ne _ _ _ _ eck]; exact ec3⟩
    have h1 := h.cnt t p ht hp4 hrz0
    let c' : Cpu := { pc := 390 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "_" (s.g "lent" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q")) }
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have hJ0 : J t p c' = J t p (s.cpu k) := by simp [c', J, hp]
    have hls : lockSum (s.g.set "lent" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) t p NLOCKS =
        lockSum s.g t p NLOCKS :=
      (lockSum_step s.g _ t p 0 (fun _ _ => by simp [lk, Store.set_def]) NLOCKS).2 (by omega)
    show (s.g.set "lent" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) "lent" (t * 4 + p) =
      (s.g.set "lent" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) "back" (t * 4 + p) +
        lockSum (s.g.set "lent" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) t p NLOCKS +
        cpuSum (upd s.cpu k c') (J t p)
    simp only [Store.set_def, hidx, and_false, ↓reduceIte, hls] at *
    omega

/-- Recycle zeroes `back[self*4+q]` (`391 -> 392`), restoring `0 = 0 + 0 + 0`. -/
theorem n_391 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hPop : Popped s)
    (hV : Cov s) (h : Cnt s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 391) :
    Cnt (step prog s k v) := by
  have hself : (s.cpu k).l "self" = k.val + 1 := by
    rw [(hI.cpu k).selfOff (by omega), hI.ids k]
  have hq4 : (s.cpu k).l "q" < 4 := (h.cpu k).recQ (by omega)
  have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp hp prog_eq; simp [upd_same])
  revert hw; step_simp hp prog_eq; intro hw
  refine ⟨cnt_upd h.cpu k _ (by jk hp), h.tepB, h.inhR, hw, ?_, fun t p ht hp4 hrz => ?_⟩
  · intro c hc391
    by_cases e : c = k
    · subst e; simp [upd_same] at hc391
    · simp only [upd_ne _ _ _ _ e] at hc391 ⊢
      simp only [Store.set_def]
      exact h.recLent c hc391
  · let c' : Cpu := { pc := 391 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "_" (s.g "back" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q")) }
    have h2 := cpuSum_upd s.cpu k c' (J t p)
    have hJ0 : J t p c' = J t p (s.cpu k) := by simp [c', J, hp]
    have hls : lockSum (s.g.set "back" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) t p NLOCKS =
        lockSum s.g t p NLOCKS :=
      (lockSum_step s.g _ t p 0 (fun _ _ => by simp [lk, Store.set_def]) NLOCKS).2 (by omega)
    show (s.g.set "back" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) "lent" (t * 4 + p) =
      (s.g.set "back" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) "back" (t * 4 + p) +
        lockSum (s.g.set "back" ((s.cpu k).l "self" * 4 + (s.cpu k).l "q") 0) t p NLOCKS +
        cpuSum (upd s.cpu k c') (J t p)
    by_cases etp : t = k.val + 1 ∧ p = (s.cpu k).l "q"
    · obtain ⟨rfl, rfl⟩ := etp
      have hl0 := h.recLent k hp
      have hls0 := rec_lockSum_zero hI hC h (c := k) (by omega) ((s.cpu k).l "q")
      have hcs0 := rec_cpuSum_zero hI hC hPop hV h (c := k) (by omega) ((s.cpu k).l "q")
      simp only [Store.set_def, hself, and_self, show ("lent" = "back") = False by decide,
        false_and, ↓reduceIte, hls, hls0, hl0, hJ0, hcs0] at *
      omega
    · have hidx : t * 4 + p ≠ (s.cpu k).l "self" * 4 + (s.cpu k).l "q" := by
        rw [hself]; intro e'; exact etp ((idx_inj hp4 hq4).1 e')
      have hrz0 : ¬ recZeroing s t p := by
        rintro ⟨c, ec1, ec2, ec3⟩
        by_cases eck : c = k
        · subst eck; exact etp ⟨ec1.symm, ec3.symm⟩
        · exact hrz ⟨c, ec1, by simp only [upd_ne _ _ _ _ eck]; exact ec2,
            by simp only [upd_ne _ _ _ _ eck]; exact ec3⟩
      have h1 := h.cnt t p ht hp4 hrz0
      simp only [Store.set_def, hidx, and_false, ↓reduceIte, hls] at *
      omega

/-- Retire clears `inh[rl]` on a dead lock whose `inh` is already `0`. -/
theorem n_405 (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hV : Cov s) (h : Cnt s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 405) : Cnt (step prog s k v) := by
  have hdead : s.g "gets" ((s.cpu k).l "rl") % 2 = 1 :=
    ((hI.cpu k).retB (by omega)).1
  have hinh0 : s.g "inh" ((s.cpu k).l "rl") = 0 :=
    Classical.byContradiction fun hne => by
      rcases hC.lends _ hne with e | ⟨j, -, hl, hwin⟩
      · exact hne (e.symm.trans (hI.life.dead _ hdead).2.1)
      · have hal : s.g "gets" ((s.cpu j).l "l") % 2 = 0 := by
          rcases hwin with hr | ht
          · unfold relWin at hr
            exact inUse_alive hI (by unfold inUse; omega)
          · unfold tranWin at ht
            rcases ht with ⟨h1, h2, -⟩ | h | h | h | h
            · exact inUse_alive hI (by unfold inUse; omega)
            · exact inUse_alive hI (by unfold inUse; omega)
            · by_cases h19 : (s.cpu j).pc = 19 ∧ (s.cpu j).l "old" = 0
              · exact owned_alive hI (by rw [(hI.cpu j).wonB (Or.inl h19.1) h19.2]; omega)
              · exact inUse_alive hI (by unfold inUse; omega)
            · by_cases h41 : (s.cpu j).pc = 41 ∧ (s.cpu j).l "old" = 0
              · exact owned_alive hI (by rw [(hI.cpu j).wonB (Or.inr h41.1) h41.2]; omega)
              · exact inUse_alive hI (by unfold inUse; omega)
            · exact inUse_alive hI (by unfold inUse; omega)
        rw [hl] at hal; omega
  have hw := waiveC_step_other hI hK hF hC hV h k v (by step_simp hp prog_eq; simp [upd_same])
  revert hw; step_simp hp prog_eq; intro hw
  refine h.keep k rfl rfl (funext fun y => by
      simp only [Store.set_def]
      split
      · rename_i ey; rw [ey.2, hinh0]
      · rfl) rfl (by omega) (by simp) hw (by jk hp)
    (fun t p => by simp [J, hp])

/-! ## Every step, every reachable state -/

theorem cnt_step (hI : Inv s) (hK : Claim s) (hF : FInv s) (hC : CInv s) (hPop : Popped s)
    (hV : Cov s) (h : Cnt s) (k : Fin n) (v : Nat) :
    Cnt (step prog s k v) := by
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact h
  have hN : (s.cpu k).pc < 412 := by omega
  by_cases hnv : (150 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 152) ∨ (158 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 163)
  · exact absurd hnv (hV.cpu k).never
  cases hx : nPcs.contains (s.cpu k).pc with
  | false =>
    obtain ⟨ins, hi, ho⟩ := allPcs_get tblN hN hx
    rw [← progL.2] at hi
    exact neutral_n hI hK hF hC hV h hi ho
  | true =>
    simp only [nPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    have a1 := n_lde hI hK hF hC hV h k v
    have a2 := n_lent hI hK hF hC hPop hV h k v
    have a3 := n_back hI hK hF hC hV h k v
    have a4 := n_clr hI hK hF hC hV h k v
    have a5 := n_lvl0 hI hK hF hC hV h k v
    have a6 := n_inh hI hK hF hC hV h k v
    have a7 := n_lvl1 hI hK hF hC hV h k v
    have a8 := n_143 hI hK hF hC hV h k v
    have a9 := n_341 hI hK hF hC hV h k v
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp
    all_goals first
      | exact a1 (by omega) | exact a2 (by omega) | exact a3 (by omega) | exact a4 (by omega)
      | exact a5 (by omega) | exact a6 (by omega) | exact a7 (by omega) | exact a8 (by omega)
      | exact a9 (by omega) | exact n_385 hI hK hF hC hV h k v hp
      | exact n_389 hI hK hF hC hV h k v hp | exact n_390 hI hK hF hC hV h k v hp
      | exact n_391 hI hK hF hC hPop hV h k v hp | exact n_405 hI hK hF hC hV h k v hp
      | exact absurd (by omega) hnv

theorem cnt_init : Cnt (init n) where
  cpu := fun c => by constructor <;> simp [init]
  tepB := fun u => by simp [init]
  inhR := fun b hb => by simp [init] at hb
  waiveC := fun c hc => by simp [init] at hc
  recLent := fun c hc => by simp [init] at hc
  cnt := fun t p ht _ _ => by
    have h1 : cpuSum (init n).cpu (J t p) = 0 := cpuSum_eq_zero (fun c => by simp [J, init])
    have h2 := lockSum_zero (init n).g t p (fun b => by simpa [init] using Ne.symm ht) NLOCKS
    rw [h1, h2]; rfl

/-- **The counts' invariant, of every reachable state.** -/
theorem cnt_reach (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s) :
    Cnt s := by
  induction h with
  | refl => exact cnt_init
  | next i v hr ih =>
    exact cnt_step (inv_reach hr) (claim_reach hn hr) (finv_reach hn hr) (cinv_reach hn hr)
      (popped hn hr) (cov_reach hn hr) ih i v

/-! ## The theorems -/

/-- **A count is its lenders.** Off the one-instruction recycle window `390 -> 391`,
what thread `t` has been lent at level `p` and not given back equals the records
lending it `p` plus the CPUs in `J`. -/
theorem lend_counts (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (t p : Nat) (ht : t ≠ 0) (hp : p < NPRIO) (hrz : ¬ recZeroing s t p) :
    s.g "lent" (t * NPRIO + p) =
      s.g "back" (t * NPRIO + p) + lockSum s.g t p NLOCKS + cpuSum s.cpu (J t p) :=
  (cnt_reach hn h).cnt t p ht hp hrz

/-- **Never less than is lent (`C:`).** At every instant, unconditionally, a record
that lends is counted (`back < lent`). -/
theorem lends_counted (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (b : Nat) (hb : s.g "inh" b ≠ 0) :
    s.g "back" (s.g "inh" b * NPRIO + s.g "tepri" b) <
      s.g "lent" (s.g "inh" b * NPRIO + s.g "tepri" b) := by
  have hCnt := cnt_reach hn h
  have hI := inv_reach h
  have hC := cinv_reach hn h
  obtain ⟨h1, h2⟩ := hCnt.inhR b hb
  have hrz : ¬ recZeroing s (s.g "inh" b) (s.g "tepri" b) := by
    rintro ⟨c, ec1, ec2, -⟩
    have hcand := hC.lends b hb
    rw [← ec1] at hcand
    exact rec_not_cand hI hCnt (by omega) b hcand
  have hc := hCnt.cnt _ _ hb (hCnt.tepB b) hrz
  have hle := lk_le_lockSum s.g (s.g "inh" b) (s.g "tepri" b) b NLOCKS h1 h2
  have : lk s.g (s.g "inh" b) (s.g "tepri" b) b = 1 := by simp [lk]
  show s.g "back" (s.g "inh" b * 4 + s.g "tepri" b) < s.g "lent" (s.g "inh" b * 4 + s.g "tepri" b)
  omega

/-- **Effective priority.** Computed from any base `b` and the counts (`Lend.best`),
it is at least as good as the level of every record that lends to the thread. -/
theorem epri_covers (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (u : Nat) (hu : s.g "inh" u ≠ 0) (b : Nat) :
    Concurrency.Lend.best s.g (s.g "inh" u) b ≤ s.g "tepri" u := by
  by_cases e : s.g "tepri" u < b
  · exact Concurrency.Lend.best_min _ _ _ _ e (lends_counted hn h u hu)
  · have := Concurrency.Lend.best_le s.g (s.g "inh" u) b; omega

/-- **What a hop leaves, in the counts.** -/
theorem hop_covers (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n)
    (hp : (164 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 168) ∨
      (169 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 170 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l"))
    (b : Nat) :
    Concurrency.Lend.best s.g ((s.cpu c).l "o") b ≤ (s.cpu c).l "p" := by
  obtain ⟨a1, a2, a3⟩ := hop_lends hn h c hp
  have := epri_covers hn h ((s.cpu c).l "x") (by rw [a1]; exact a2) b
  rw [a1] at this
  omega

/-- **Nothing is counted that nobody lends.** -/
theorem counted_attained (hn : n ≤ MAX_CPUS)
    (h : Reach prog (init n) s) (t p : Nat) (ht : t ≠ 0) (hp : p < NPRIO)
    (hrz : ¬ recZeroing s t p)
    (hlt : s.g "back" (t * NPRIO + p) < s.g "lent" (t * NPRIO + p)) :
    0 < lockSum s.g t p NLOCKS ∨ ∃ c, 0 < J t p (s.cpu c) := by
  refine Classical.byContradiction fun hno => ?_
  have hz : cpuSum s.cpu (J t p) = 0 := cpuSum_eq_zero (fun c => by
    by_cases hz : J t p (s.cpu c) = 0
    · exact hz
    · exact absurd (Or.inr ⟨c, by omega⟩) hno)
  have h0 : lockSum s.g t p NLOCKS = 0 := by
    by_cases hz : lockSum s.g t p NLOCKS = 0
    · exact hz
    · exact absurd (Or.inl (by omega)) hno
  have := lend_counts hn h t p ht hp hrz
  omega

/-- A CPU between a count and its words holds the chain of the lock whose record it is at. -/
theorem j_holds (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n) (t p : Nat) (hj : 0 < J t p (s.cpu c)) :
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "l") + 1) ∨
    Holds (s.cpu c) (s.g "cls" ((s.cpu c).l "x") + 1) := by
  have hb : jB (s.cpu c).pc = true := by
    cases hb : jB (s.cpu c).pc with
    | true => rfl
    | false => rw [J_out hb] at hj; omega
  have hI := inv_reach h
  have hK := claim_reach hn h
  simp only [jB, Bool.or_eq_true, beq_iff_eq] at hb
  by_cases hw : 119 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 168
  · exact Or.inr (pin_holds hI hK (by unfold pinP; omega))
  · by_cases hr : 274 ≤ (s.cpu c).pc
    · exact Or.inl (relHolds hI (by unfold relP; omega))
    · exact Or.inl (outHolds hI (by unfold outerP; omega))

/-- **The counts are exact where no chain lock is held (`C=`).** -/
theorem counts_exact (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (hq : ∀ c : Fin n, ∀ b, ¬ Holds (s.cpu c) b) (t p : Nat) (ht : t ≠ 0) (hp : p < NPRIO)
    (hrz : ¬ recZeroing s t p) :
    s.g "lent" (t * NPRIO + p) = s.g "back" (t * NPRIO + p) + lockSum s.g t p NLOCKS := by
  have hz : cpuSum s.cpu (J t p) = 0 := cpuSum_eq_zero (fun c => by
    by_cases hz : J t p (s.cpu c) = 0
    · exact hz
    · rcases j_holds hn h c t p (by omega) with a | a
      · exact absurd a (hq c _)
      · exact absurd a (hq c _))
  have := lend_counts hn h t p ht hp hrz
  omega

/-- **`R:` (loan half)** — a recycling thread at `386..390` has no record lending to it,
no CPU in `J` for it, and `lent = back` at every level. -/
theorem recycle_clean_loans (hn : n ≤ MAX_CPUS) (h : Reach prog (init n) s)
    (c : Fin n) (hr : 386 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 390) :
    (∀ b, s.g "inh" b ≠ c.val + 1) ∧
    (∀ j p, J (c.val + 1) p (s.cpu j) = 0) ∧
    (∀ p, p < NPRIO → s.g "lent" ((c.val + 1) * NPRIO + p) =
      s.g "back" ((c.val + 1) * NPRIO + p)) := by
  have hI := inv_reach h
  have hC := cinv_reach hn h
  have hCnt := cnt_reach hn h
  have hPop := popped hn h
  have hV := cov_reach hn h
  refine ⟨fun b he => by
      have hcand := hC.lends b (by rw [he]; omega)
      rw [he] at hcand
      exact rec_not_cand hI hCnt (c := c) (by omega) b hcand,
    fun j p => rec_J_zero hI hC hPop hV hCnt (c := c) (by omega) j p, fun p hp => ?_⟩
  have hrz : ¬ recZeroing s (c.val + 1) p := by
    rintro ⟨c', ec1, ec2, -⟩
    have e : c' = c := Fin.ext (by omega)
    subst e; omega
  have hc := lend_counts hn h (c.val + 1) p (by omega) hp hrz
  have hls := rec_lockSum_zero hI hC hCnt (c := c) (by omega) p
  have hcs := rec_cpuSum_zero hI hC hPop hV hCnt (c := c) (by omega) p
  rw [hls, hcs] at hc; omega

/-- info: 'Concurrency.LendLock2.cnt_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cnt_reach

/-- info: 'Concurrency.LendLock2.lends_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_counted

/-- info: 'Concurrency.LendLock2.epri_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms epri_covers

/-- info: 'Concurrency.LendLock2.counts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counts_exact

/-- info: 'Concurrency.LendLock2.recycle_clean_loans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_clean_loans

end Concurrency.LendLock2
