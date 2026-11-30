-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_progress
import concurrency.lendlock2_whole

/-!
# concurrency/lendlock2_lent.lean

Bounded priority-lending propagation and the off-CPU holder liveness theorem
(`lent_bounded`, discharging `LendingOwes.lent` on `concurrency/lendlock2.lean`
for PEB-1098 stage three).

## What is proved

For any `n ≤ MAX_CPUS = 8` CPUs under SC, lock `l`, and off-CPU holder `h`
(`HolderOff s l`: `1 ≤ l ≤ NLOCKS`, some sleeper `w` has `on[w+1] = l`, and
`owner[l] = h + 1`, `(s.cpu h).pc = 382`, `state[h+1] = RUNNABLE`):

* `LendBoosted s l h`: lock `l` lends to `h` (`inh[l] = h + 1`) and
  `tepri[l] ≤ tpri[w + 1]` for every queued sleeper `w` on `l` (`on[w+1] = l`,
  `87 ≤ w.pc`). By `LendBoosted.epri`, `Lend.best s.g (h + 1) base ≤ tpri[w + 1]`
  for every base priority `base`.
* `waiveNe_reach`: a walker in `121..122`, `137 (ok = 0)`, or `138..143`
  always sees `inh[x] ≠ o` (so once `inh[l] = h + 1` with `¬ hasRel ∧ ¬ hasStale`,
  no step can clear `inh[l]` or raise `tepri[l]`: `inh_h_stays`).
* `moveDown_reach`: a walker in `202` or `206..229` always has `p < tpri[o]`
  (so while `¬ hasRel`, `minSleeper s l` is monotonically non-increasing:
  `minSleeper_step`).
* `not_boosted_phase`: whenever `HolderOff s l` holds and `¬ LendBoosted s l h`,
  at least one of four active lending-protocol phases is non-empty:
  1. `relBusy`: a releaser of `l` in `clearing` or `relP` (`257..369`).
  2. `staleWalk`: the unique walker in `pinP` (`94..97 ∨ 104..168`) on `x = l`
     carrying stale `o ≠ h + 1`.
  3. `staleInh`: `inh[l] = j + 1 ≠ 0` with `j ≠ h` (so `j` is in `tranWin`
     for `l` with `state[j+1] = WAKING` when `237..241`).
  4. `winBusy`: the unique chain holder in `unWin c l ∨ Win c l`.
* `LAwD`: while `¬ LendBoosted s l h`, awaits **only** the lending protocol CPU
  of the active phase (never `h`); once `LendBoosted s l h` holds, awaits `h`.
* `lent_awaited`: every reachable `HolderOff s l` state names a real awaited
  CPU `m` (`LAwD R T l s m`).
* `lent_bounded`: while `HolderOff s l` holds, awaited steps under `LAwD R T l`
  are at most `LEND_BOOST_MAX n` (symbolic in `n`, `LEND_SECTION_MAX`,
  `LEND_WAIT`, `LEND_POP`, `ACQ_SLOW` — zero dependence on lower-priority
  threads).
* `holderOff_reached`: non-vacuity witness on 2 CPUs (from `block_reached`,
  where CPU 0 sleeps on lock 1 and CPU 1 holds lock 1 off-CPU at pc `382`).

No sorry, no custom axioms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Concurrency.LendLock2
open Model

variable {n : Nat} {s : Sys n}

/-! ## Definitions: `HolderOff`, `LendBoosted`, `minSleeper`, and the 4 lending phases -/

/-- Lock `l` has a sleeper enrolled on it and its holder `h` is off-CPU and runnable
(`pc = 382`, `state[h+1] = RUNNABLE`). -/
def HolderOff (s : Sys n) (l : Nat) : Prop :=
  (1 ≤ l ∧ l ≤ NLOCKS) ∧
  (∃ w : Fin n, s.g "on" (w.val + 1) = l) ∧
  (∃ h : Fin n, s.g "owner" l = h.val + 1 ∧ (s.cpu h).pc = 382 ∧
    s.g "state" (h.val + 1) = RUNNABLE)

/-- Holder `h` of lock `l` has inherited `l`'s loan at a level at least as good
as every queued sleeper on `l`. -/
def LendBoosted (s : Sys n) (l : Nat) (h : Fin n) : Prop :=
  s.g "inh" l = h.val + 1 ∧
  ∀ w : Fin n, s.g "on" (w.val + 1) = l → 87 ≤ (s.cpu w).pc →
    s.g "tepri" l ≤ s.g "tpri" (w.val + 1)

instance (s : Sys n) (l : Nat) (h : Fin n) : Decidable (LendBoosted s l h) := by
  unfold LendBoosted; infer_instance

/-- **Effective priority guarantee of `LendBoosted`**: from any base `base`,
`h`'s effective priority `Lend.best` is at least as good as every queued sleeper on `l`. -/
theorem LendBoosted.epri (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    {l : Nat} {h : Fin n} (hb : LendBoosted s l h) (w : Fin n)
    (hon : s.g "on" (w.val + 1) = l) (h87 : 87 ≤ (s.cpu w).pc) (base : Nat) :
    Concurrency.Lend.best s.g (h.val + 1) base ≤ s.g "tpri" (w.val + 1) := by
  have hep := epri_covers hn hr l (by rw [hb.1]; omega) base
  rw [hb.1] at hep
  exact Nat.le_trans hep (hb.2 w hon h87)

/-- Minimum priority level `tpri[w+1]` among all queued sleepers on `l`
(`on[w+1] = l ∧ 87 ≤ w.pc`), capped at `NPRIO = 4`. Independent of `inh`/`tepri`. -/
def sleeperVal (s : Sys n) (l : Nat) (w : Fin n) : Nat :=
  if s.g "on" (w.val + 1) = l ∧ 87 ≤ (s.cpu w).pc then s.g "tpri" (w.val + 1) else NPRIO

def minSleeper (s : Sys n) (l : Nat) : Nat :=
  (List.finRange n).foldl (fun acc w => min acc (sleeperVal s l w)) NPRIO

private theorem foldl_min_le {α : Type} (f : α → Nat) :
    ∀ (L : List α) (a : Nat),
      L.foldl (fun acc x => min acc (f x)) a ≤ a ∧
      ∀ x ∈ L, L.foldl (fun acc x => min acc (f x)) a ≤ f x
  | [], a => ⟨Nat.le_refl a, fun _ h => by simp at h⟩
  | y :: L, a => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_min_le f L (min a (f y))
    refine ⟨Nat.le_trans h1 (Nat.min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | ht
    · exact Nat.le_trans h1 (Nat.min_le_right _ _)
    · exact h2 x ht

private theorem foldl_ge_min {α : Type} (f : α → Nat) :
    ∀ (L : List α) (a b : Nat), b ≤ a → (∀ x ∈ L, b ≤ f x) →
      b ≤ L.foldl (fun acc x => min acc (f x)) a
  | [], _, _, hba, _ => hba
  | y :: L, a, b, hba, hall => by
    simp only [List.foldl_cons]
    exact foldl_ge_min f L (min a (f y)) b
      (Nat.le_min.2 ⟨hba, hall y (List.mem_cons_self ..)⟩)
      (fun x hx => hall x (List.mem_cons_of_mem y hx))

theorem minSleeper_le_nprio (s : Sys n) (l : Nat) : minSleeper s l ≤ NPRIO :=
  (foldl_min_le (sleeperVal s l) (List.finRange n) NPRIO).1

theorem minSleeper_le_of (s : Sys n) (l : Nat) (w : Fin n)
    (hon : s.g "on" (w.val + 1) = l) (h87 : 87 ≤ (s.cpu w).pc) :
    minSleeper s l ≤ s.g "tpri" (w.val + 1) := by
  have := (foldl_min_le (sleeperVal s l) (List.finRange n) NPRIO).2 w (List.mem_finRange w)
  simpa [minSleeper, sleeperVal, hon, h87] using this

theorem ge_minSleeper (s : Sys n) (l b : Nat) (hb : b ≤ NPRIO)
    (hsl : ∀ w : Fin n, s.g "on" (w.val + 1) = l → 87 ≤ (s.cpu w).pc → b ≤ s.g "tpri" (w.val + 1)) :
    b ≤ minSleeper s l := by
  refine foldl_ge_min (sleeperVal s l) (List.finRange n) NPRIO b hb (fun w _ => ?_)
  unfold sleeperVal
  split
  · rename_i hc; exact hsl w hc.1 hc.2
  · exact hb

/-- Phase 1: CPU `c` is a releaser of `l` in `clearing` (`257..273`) or `relP` (`274..369`). -/
def relBusy (c : Cpu) (l : Nat) : Prop :=
  (clearing c ∨ relP c.pc) ∧ c.l "l" = l

instance (c : Cpu) (l : Nat) : Decidable (relBusy c l) := by
  unfold relBusy clearing relP; infer_instance

/-- Phase 2: CPU `c` is a walker in `pinP` (`94..97 ∨ 104..168`) on `x = l` with `o ≠ h + 1`. -/
def staleWalk (c : Cpu) (l : Nat) (h : Fin n) : Prop :=
  pinP c.pc ∧ c.l "x" = l ∧ c.l "o" ≠ h.val + 1

instance (c : Cpu) (l : Nat) (h : Fin n) : Decidable (staleWalk c l h) := by
  unfold staleWalk pinP; infer_instance

/-- Phase 4: CPU `c` is in `unWin c l` or `Win c l`. -/
def winBusy (c : Cpu) (l : Nat) : Prop :=
  unWin c l ∨ Win c l

instance (c : Cpu) (l : Nat) : Decidable (winBusy c l) := by
  unfold winBusy unWin Win lendingWin raisedWin; infer_instance

def hasRel (s : Sys n) (l : Nat) : Prop := ∃ c : Fin n, relBusy (s.cpu c) l
def hasStale (s : Sys n) (l : Nat) (h : Fin n) : Prop := ∃ c : Fin n, staleWalk (s.cpu c) l h
def hasStaleInh (s : Sys n) (l : Nat) (h : Fin n) : Prop :=
  s.g "inh" l ≠ 0 ∧ s.g "inh" l ≠ h.val + 1
def hasWin (s : Sys n) (l : Nat) : Prop := ∃ c : Fin n, winBusy (s.cpu c) l

instance (s : Sys n) (l : Nat) : Decidable (hasRel s l) := by unfold hasRel; infer_instance
instance (s : Sys n) (l : Nat) (h : Fin n) : Decidable (hasStale s l h) := by
  unfold hasStale; infer_instance
instance (s : Sys n) (l : Nat) (h : Fin n) : Decidable (hasStaleInh s l h) := by
  unfold hasStaleInh; infer_instance
instance (s : Sys n) (l : Nat) : Decidable (hasWin s l) := by unfold hasWin; infer_instance

def nRel (s : Sys n) (l : Nat) : Nat :=
  cpuSum s.cpu (fun c => if relBusy c l then 1 else 0)

theorem nRel_le (s : Sys n) (l : Nat) : nRel s l ≤ n := by
  unfold nRel
  have := cpuSum_le_mul (cpu := s.cpu) (h := fun c => if relBusy c l then 1 else 0) (B := 1)
    (fun _ => by split <;> omega)
  omega

theorem nRel_pos_iff (s : Sys n) (l : Nat) : 0 < nRel s l ↔ hasRel s l := by
  constructor
  · intro hpos
    refine Classical.byContradiction fun hno => ?_
    have hz : nRel s l = 0 := cpuSum_eq_zero (fun c => by
      have : ¬ relBusy (s.cpu c) l := fun hc => hno ⟨c, hc⟩
      simp [this])
    omega
  · rintro ⟨c, hc⟩
    unfold nRel
    have hle := cpuSum_ge s.cpu (fun x => if relBusy x l then 1 else 0) c
    simp only [hc, ↓reduceIte] at hle
    omega

/-! ## Helper invariants: `DeadPc`, `RaiseLt`, `WaiveNe`, `MoveDown`, `cls_step_owned` -/

/-- Dead jump targets `103` and `260` (after unconditional `ret`/`jmp`) are unreachable. -/
theorem deadPc_reach (hr : Reach prog (init n) s) (c : Fin n) :
    (s.cpu c).pc ≠ 103 ∧ (s.cpu c).pc ≠ 260 := by
  induction hr with
  | refl => simp [init]
  | @next s' k v hr ih =>
    by_cases ek : c = k
    · subst ek
      by_cases hN' : 412 ≤ (s'.cpu c).pc
      · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih
      · have hch : ∀ p < 412,
            (match progL.1[p]? with
            | some ins => ins.plain && (ins.nextPcs p).all (fun q => q != 103 && q != 260)
            | none => false) = true := by decide +kernel
        have hc := hch (s'.cpu c).pc (by omega)
        cases hget : progL.1[(s'.cpu c).pc]? with
        | none => rw [hget] at hc; simp at hc
        | some ins =>
          rw [hget] at hc; simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hc
          rw [← progL.2] at hget; rw [step_cpu hget hc.1]
          exact hc.2 _ (Wait.exec_pc_mem s'.g (s'.cpu c) v ins)
    · rw [step_cpu_other prog s' k c v ek]; exact ih

/-- At pcs `131` and `132` (raise branch of `lend_inherit`), `p < e`. -/
theorem raiseLt_reach (hr : Reach prog (init n) s) :
    ∀ c : Fin n, ((s.cpu c).pc = 131 ∨ (s.cpu c).pc = 132) → (s.cpu c).l "p" < (s.cpu c).l "e" := by
  induction hr with
  | refl => intro c hc; simp [init] at hc
  | @next s' k v hr ih =>
    intro c hc
    by_cases ek : c = k
    · subst ek
      by_cases hN' : 412 ≤ (s'.cpu c).pc
      · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)] at hc ⊢
        exact ih c hc
      by_cases h130 : (s'.cpu c).pc = 130
      · revert hc; step_simp h130 prog_eq; intro hc
        by_cases hlt : (s'.cpu c).l "p" < (s'.cpu c).l "e"
        · simp [hlt, upd_same]
        · simp [hlt, upd_same] at hc
      by_cases h131 : (s'.cpu c).pc = 131
      · have hprev := ih c (Or.inl h131)
        step_simp h131 prog_eq; simpa [upd_same, upd_apply] using hprev
      · exfalso
        have hch : ∀ p < 412, p ≠ 130 → p ≠ 131 →
            (match progL.1[p]? with
            | some ins => ins.plain && (ins.nextPcs p).all (fun q => q != 131 && q != 132)
            | none => false) = true := by decide +kernel
        have hck := hch (s'.cpu c).pc (by omega) h130 h131
        cases hget : progL.1[(s'.cpu c).pc]? with
        | none => rw [hget] at hck; simp at hck
        | some ins =>
          rw [hget] at hck; simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hck
          rw [← progL.2] at hget; rw [step_cpu hget hck.1] at hc
          have hmem := hck.2 _ (Wait.exec_pc_mem s'.g (s'.cpu c) v ins)
          rcases hc with a | a
          · exact hmem.1 a
          · exact hmem.2 a
    · rw [step_cpu_other prog s' k c v ek] at hc ⊢; exact ih c hc

/-- A walker that failed the first `lend_inherit` (`121..122`, `137 (ok = 0)`,
`138..143`) holds `cls[x] + 1` with `inh[x] ≠ o`. -/
def waiveNeP (c : Cpu) : Prop :=
  c.pc = 121 ∨ c.pc = 122 ∨ (c.pc = 137 ∧ c.l "ok" = 0) ∨ (138 ≤ c.pc ∧ c.pc ≤ 143)

def WaiveNe (s : Sys n) : Prop :=
  ∀ c : Fin n, waiveNeP (s.cpu c) → s.g "inh" ((s.cpu c).l "x") ≠ (s.cpu c).l "o"

theorem waiveNe_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : WaiveNe s := by
  induction hr with
  | refl => intro c hc; unfold waiveNeP at hc; simp [init] at hc
  | @next s' k v hr ih =>
    have hI := inv_reach hr
    have hK := claim_reach hn hr
    have hF := finv_reach hn hr
    have hC := cinv_reach hn hr
    have hV := lcov_reach hn hr
    intro c hc
    by_cases ek : c = k
    · subst ek
      by_cases hN' : 412 ≤ (s'.cpu c).pc
      · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)] at hc ⊢
        exact ih c hc
      by_cases h120 : (s'.cpu c).pc = 120
      · have hir := (hV.cpu c).iRd (by omega)
        have hts := (hF.cpu c).tsX (by omega)
        have hto := (hC.cpu c).tO (by omega)
        revert hc; step_simp h120 prog_eq; intro hc
        by_cases hcond : ((s'.cpu c).l "i" != 0 && (s'.cpu c).l "i" != (s'.cpu c).l "t") = true
        · have hne : (s'.cpu c).l "i" ≠ (s'.cpu c).l "t" := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond; exact hcond.2
          rw [hir, hts, hto] at hne
          simpa [hcond, upd_same] using hne
        · simp [hcond, waiveNeP, upd_same] at hc
      by_cases h121 : (s'.cpu c).pc = 121
      · have hprev := ih c (Or.inl h121)
        step_simp h121 prog_eq; simpa [upd_same, upd_apply] using hprev
      by_cases h122 : (s'.cpu c).pc = 122
      · have hprev := ih c (Or.inr (Or.inl h122))
        step_simp h122 prog_eq; simpa [upd_same] using hprev
      by_cases h137 : (s'.cpu c).pc = 137
      · revert hc; step_simp h137 prog_eq; intro hc
        by_cases hok0 : (s'.cpu c).l "ok" = 0
        · have hprev := ih c (Or.inr (Or.inr (Or.inl ⟨h137, hok0⟩)))
          simpa [hok0, upd_same] using hprev
        · simp [hok0, waiveNeP, upd_same] at hc
      by_cases h138 : 138 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 142
      · have hprev := ih c (Or.inr (Or.inr (Or.inr (by omega))))
        have hch : ∀ p < 143, 138 ≤ p →
            (match progL.1[p]? with
            | some ins => ins.plain && ins.keepsW "inh" && ins.def? != some "x" && ins.def? != some "o"
            | none => false) = true := by decide +kernel
        have hck := hch (s'.cpu c).pc (by omega) h138.1
        cases hget : progL.1[(s'.cpu c).pc]? with
        | none => rw [hget] at hck; simp at hck
        | some ins =>
          rw [hget] at hck
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hck
          rw [← progL.2] at hget
          rw [step_plain hget hck.1.1.1]
          have hkw := congrFun (exec_keepsW hck.1.1.2 s'.g (s'.cpu c) v)
          simp only [upd_same]
          rw [Wait.exec_keeps s'.g (s'.cpu c) v hck.1.2,
              Wait.exec_keeps s'.g (s'.cpu c) v hck.2, hkw]
          exact hprev
      · by_cases h136 : (s'.cpu c).pc = 136
        · revert hc; step_simp h136 prog_eq; intro hc
          unfold waiveNeP at hc; simp [upd_same, upd_apply] at hc
        · exfalso
          have hch : ∀ p < 412,
              ((p == 120 || p == 121 || p == 122 || p == 136 || p == 137 || rg 138 142 p) ||
              (match progL.1[p]? with
              | some ins => ins.plain && (ins.nextPcs p).all (fun q =>
                  q != 121 && q != 122 && q != 137 && !rg 138 143 q)
              | none => false)) = true := by decide +kernel
          have hck := hch (s'.cpu c).pc (by omega)
          have hnot : (s'.cpu c).pc ≠ 120 ∧ (s'.cpu c).pc ≠ 121 ∧ (s'.cpu c).pc ≠ 122 ∧
              (s'.cpu c).pc ≠ 136 ∧ (s'.cpu c).pc ≠ 137 ∧ ¬ (138 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 142) :=
            ⟨h120, h121, h122, h136, h137, h138⟩
          simp only [Bool.or_eq_true, beq_iff_eq, rg_iff, hnot, false_or, or_false] at hck
          cases hget : progL.1[(s'.cpu c).pc]? with
          | none => rw [hget] at hck; simp at hck
          | some ins =>
            rw [hget] at hck
            simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hck
            rw [← progL.2] at hget
            rw [step_cpu hget hck.1] at hc
            have hmem := hck.2 _ (Wait.exec_pc_mem s'.g (s'.cpu c) v ins)
            unfold waiveNeP at hc
            rcases hc with a | a | ⟨a, -⟩ | a
            · exact hmem.1.1.1 a
            · exact hmem.1.1.2 a
            · exact hmem.1.2 a
            · have : rg 138 143 (execInstr s'.g (s'.cpu c) v ins).2.pc = true := rg_iff.2 a
              rw [hmem.2] at this; simp at this
    · have hcc : (step prog s' k v).cpu c = s'.cpu c := step_cpu_other prog s' k c v ek
      rw [hcc] at hc ⊢
      have hhold : Holds (s'.cpu c) (s'.g "cls" ((s'.cpu c).l "x") + 1) :=
        pin_holds hI hK (by unfold waiveNeP at hc; unfold pinP; omega)
      have hinh_eq : (step prog s' k v).g "inh" ((s'.cpu c).l "x") =
          s'.g "inh" ((s'.cpu c).l "x") := by
        by_cases hN' : 412 ≤ (s'.cpu k).pc
        · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
        by_cases hwr : (s'.cpu k).pc = 56 ∨ (s'.cpu k).pc = 127 ∨ (s'.cpu k).pc = 143 ∨
            (s'.cpu k).pc = 156 ∨ (s'.cpu k).pc = 282 ∨ (s'.cpu k).pc = 350 ∨ (s'.cpu k).pc = 405
        · rcases hwr with hp | hp | hp | hp | hp | hp | hp
          · have hh := ts_holds hI hK hF (c := k) (by omega)
            have hne := lock_ne_of_chain hI ek hhold hh
            step_simp hp prog_eq; simp [Store.set_def, hne]
          · have hh := ts_holds hI hK hF (c := k) (by omega)
            have hne := lock_ne_of_chain hI ek hhold hh
            step_simp hp prog_eq; simp [Store.set_def, hne]
          · have hh := ts_holds hI hK hF (c := k) (by omega)
            have hne := lock_ne_of_chain hI ek hhold hh
            step_simp hp prog_eq; simp [Store.set_def, hne]
          · have hh := ts_holds hI hK hF (c := k) (by omega)
            have hne := lock_ne_of_chain hI ek hhold hh
            step_simp hp prog_eq; simp [Store.set_def, hne]
          · have hh := ts_holds hI hK hF (c := k) (by omega)
            have hne := lock_ne_of_chain hI ek hhold hh
            step_simp hp prog_eq; simp [Store.set_def, hne]
          · have hh := ts_holds hI hK hF (c := k) (by omega)
            have hne := lock_ne_of_chain hI ek hhold hh
            step_simp hp prog_eq; simp [Store.set_def, hne]
          · have hdead : s'.g "gets" ((s'.cpu k).l "rl") % 2 = 1 := ((hI.cpu k).retB (by omega)).1
            have hinh0 : s'.g "inh" ((s'.cpu k).l "rl") = 0 := retire_clean_inh hn hr hdead
            step_simp hp prog_eq
            simp only [Store.set_def]
            split
            · rename_i ey; rw [ey.2, hinh0]
            · rfl
        · have hch : ∀ p < 412,
              ((p == 56 || p == 127 || p == 143 || p == 156 || p == 282 || p == 350 || p == 405) ||
              (match progL.1[p]? with
              | some ins => ins.plain && ins.keepsW "inh"
              | none => false)) = true := by decide +kernel
          have hck := hch (s'.cpu k).pc (by omega)
          simp only [Bool.or_eq_true, beq_iff_eq] at hck
          have hck' : (match progL.1[(s'.cpu k).pc]? with
              | some ins => ins.plain && ins.keepsW "inh"
              | none => false) = true := by
            rcases hck with ((((((a | a) | a) | a) | a) | a) | a) | a
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · exact a
          cases hget : progL.1[(s'.cpu k).pc]? with
          | none => rw [hget] at hck'; simp at hck'
          | some ins =>
            rw [hget] at hck'; simp only [Bool.and_eq_true] at hck'
            rw [← progL.2] at hget; rw [step_plain hget hck'.1]
            exact congrFun (exec_keepsW hck'.2 s'.g (s'.cpu k) v) _
      rw [hinh_eq]; exact ih c hc

/-- A walker in `changePriBody` (`202` or `206..229`) strictly lowers `tpri[o]`: `p < tpri[o]`. -/
def MoveDown (s : Sys n) : Prop :=
  ∀ c : Fin n,
    ((s.cpu c).pc = 201 → (s.cpu c).l "q" = s.g "tpri" ((s.cpu c).l "o")) ∧
    (((s.cpu c).pc = 202 ∨ (206 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 229)) →
      (s.cpu c).l "p" < s.g "tpri" ((s.cpu c).l "o"))

theorem moveDown_reach (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) : MoveDown s := by
  induction hr with
  | refl => intro c; constructor <;> intro hc <;> simp [init] at hc
  | @next s' k v hr ih =>
    have hI := inv_reach hr
    have hK := claim_reach hn hr
    have hF := finv_reach hn hr
    intro c
    by_cases ek : c = k
    · subst ek
      by_cases hN' : 412 ≤ (s'.cpu c).pc
      · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact ih c
      by_cases h200 : (s'.cpu c).pc = 200
      · step_simp h200 prog_eq; simp [upd_same, upd_apply]
      by_cases h201 : (s'.cpu c).pc = 201
      · have hq := (ih c).1 h201
        step_simp h201 prog_eq
        by_cases hlt : (s'.cpu c).l "p" < (s'.cpu c).l "q"
        · simp [hlt, upd_same, ← hq]
        · simp [hlt, upd_same]
      by_cases h202 : (s'.cpu c).pc = 202
      · have hlt := (ih c).2 (Or.inl h202)
        step_simp h202 prog_eq; simpa [upd_same] using hlt
      by_cases h206 : 206 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 228
      · have hlt := (ih c).2 (Or.inr (by omega))
        have hch : ∀ p < 229, 206 ≤ p →
            (match progL.1[p]? with
            | some ins => ins.plain && ins.keepsW "tpri" && ins.def? != some "p" && ins.def? != some "o" &&
                (ins.nextPcs p).all (fun q => q != 201)
            | none => false) = true := by decide +kernel
        have hck := hch (s'.cpu c).pc (by omega) h206.1
        cases hget : progL.1[(s'.cpu c).pc]? with
        | none => rw [hget] at hck; simp at hck
        | some ins =>
          rw [hget] at hck
          simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hck
          rw [← progL.2] at hget
          rw [step_plain hget hck.1.1.1.1]
          simp only [upd_same]
          refine ⟨fun h201' => absurd h201' (hck.2 _ (Wait.exec_pc_mem s'.g (s'.cpu c) v ins)), fun _ => ?_⟩
          rw [Wait.exec_keeps s'.g (s'.cpu c) v hck.1.1.2,
              Wait.exec_keeps s'.g (s'.cpu c) v hck.1.2,
              congrFun (exec_keepsW hck.1.1.1.2 s'.g (s'.cpu c) v)]
          exact hlt
      · have hch : ∀ p < 412,
            ((p == 200 || p == 201 || p == 202 || rg 206 228 p) ||
            (match progL.1[p]? with
            | some ins => ins.plain && (ins.nextPcs p).all (fun q =>
                q != 201 && q != 202 && !rg 206 229 q)
            | none => false)) = true := by decide +kernel
        have hck := hch (s'.cpu c).pc (by omega)
        have hnot : (s'.cpu c).pc ≠ 200 ∧ (s'.cpu c).pc ≠ 201 ∧ (s'.cpu c).pc ≠ 202 ∧
            ¬ (206 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 228) := ⟨h200, h201, h202, h206⟩
        simp only [Bool.or_eq_true, beq_iff_eq, rg_iff, hnot, false_or, or_false] at hck
        cases hget : progL.1[(s'.cpu c).pc]? with
        | none => rw [hget] at hck; simp at hck
        | some ins =>
          rw [hget] at hck
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hck
          rw [← progL.2] at hget
          rw [step_cpu hget hck.1]
          have hmem := hck.2 _ (Wait.exec_pc_mem s'.g (s'.cpu c) v ins)
          refine ⟨fun a => absurd a hmem.1.1, fun a => False.elim ?_⟩
          rcases a with b | b
          · exact hmem.1.2 b
          · have : rg 206 229 (execInstr s'.g (s'.cpu c) v ins).2.pc = true := rg_iff.2 b
            rw [hmem.2] at this; simp at this
    · have hcc : (step prog s' k v).cpu c = s'.cpu c := step_cpu_other prog s' k c v ek
      rw [hcc]
      have htpri_eq : ((s'.cpu c).pc = 201 ∨ (s'.cpu c).pc = 202 ∨
          (206 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 229)) →
          (step prog s' k v).g "tpri" ((s'.cpu c).l "o") = s'.g "tpri" ((s'.cpu c).l "o") := by
        intro hpcC
        have hpass := (hK.cpu c).passK (by omega)
        have hholdC : Holds (s'.cpu c) (s'.g "cls" ((s'.cpu c).l "l2") + 1) := by
          rw [← hpass.2.1]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩)
        by_cases hN' : 412 ≤ (s'.cpu k).pc
        · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
        by_cases h86 : (s'.cpu k).pc = 86
        · have hne : (s'.cpu c).l "o" ≠ (s'.cpu k).l "self" := fun e => by
            have honK : s'.g "on" (k.val + 1) = (s'.cpu k).l "l" := by
              obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
              obtain ⟨W, -, hC2⟩ := hT.lists
              have hC := hR.cpu k
              have hp2 : (s2.cpu (aI k)).pc = 34 := by rw [hC.apc, h86]; rfl
              have hl2 : (s2.cpu (aI k)).l "l" = (s'.cpu k).l "l" := by
                simpa [ρa] using hC.la "l" (by rw [h86]; decide)
              have hid2 : (s2.cpu (aI k)).id = k.val := by
                rw [hT.ids (aI k)]; rfl
              have h1 := (hC2 (aI k)).onSelf (by omega)
              rw [hid2, hl2, hR.mem.lw "on" (by decide)] at h1
              exact h1
            have hselfK : (s'.cpu k).l "self" = k.val + 1 := by
              rw [(hI.cpu k).selfId (by omega), hI.ids k]
            have hl_eq : (s'.cpu c).l "l2" = (s'.cpu k).l "l" := by
              rw [← hpass.1, e, hselfK, honK]
            have hholdK : Holds (s'.cpu k) (s'.g "cls" ((s'.cpu k).l "l") + 1) := by
              rw [← (hI.cpu k).ocK (Or.inl (by omega))]
              exact Or.inl ⟨Or.inl (Or.inr (by omega)), rfl⟩
            rw [← hl_eq] at hholdK
            exact ek (hI.chains.one c k _ hholdC hholdK)
          step_simp h86 prog_eq; simp [Store.set_def, hne]
        by_cases h229 : (s'.cpu k).pc = 229
        · have hne : (s'.cpu c).l "o" ≠ (s'.cpu k).l "o" := fun e => by
            have hpassK := (hK.cpu k).passK (Or.inr (by omega))
            have hl_eq : (s'.cpu c).l "l2" = (s'.cpu k).l "l2" := by
              rw [← hpass.1, e, hpassK.1]
            have hholdK : Holds (s'.cpu k) (s'.g "cls" ((s'.cpu k).l "l2") + 1) := by
              rw [← hpassK.2.1]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩)
            rw [← hl_eq] at hholdK
            exact ek (hI.chains.one c k _ hholdC hholdK)
          step_simp h229 prog_eq; simp [Store.set_def, hne]
        · have hch : ∀ p < 412, p ≠ 86 → p ≠ 229 →
              (match progL.1[p]? with
              | some ins => ins.plain && ins.keepsW "tpri"
              | none => false) = true := by decide +kernel
          have hck := hch (s'.cpu k).pc (by omega) h86 h229
          cases hget : progL.1[(s'.cpu k).pc]? with
          | none => rw [hget] at hck; simp at hck
          | some ins =>
            rw [hget] at hck; simp only [Bool.and_eq_true] at hck
            rw [← progL.2] at hget; rw [step_plain hget hck.1]
            exact congrFun (exec_keepsW hck.2 s'.g (s'.cpu k) v) _
      refine ⟨fun h1 => ?_, fun h2 => ?_⟩
      · rw [htpri_eq (Or.inl h1)]; exact (ih c).1 h1
      · rw [htpri_eq (Or.inr h2)]; exact (ih c).2 h2

/-- `cls[l]` never changes while `owner[l] ≠ 0`. -/
theorem cls_step_owned (hr : Reach prog (init n) s) {l : Nat}
    (hown : s.g "owner" l ≠ 0) (k : Fin n) (v : Nat) :
    (step prog s k v).g "cls" l = s.g "cls" l := by
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
  by_cases hret : (s.cpu k).pc = 404 ∨ (s.cpu k).pc = 408
  · have hown0 : s.g "owner" ((s.cpu k).l "rl") = 0 :=
      ((retired_unused hr) k (by unfold retP; omega)).1
    have hne : l ≠ (s.cpu k).l "rl" := fun e => hown (e ▸ hown0)
    rcases hret with hp | hp <;> (step_simp hp prog_eq; simp [Store.set_def, hne])
  · have hch : ∀ p < 412, p ≠ 404 → p ≠ 408 →
        (match progL.1[p]? with
        | some ins => ins.plain && ins.keepsW "cls"
        | none => false) = true := by decide +kernel
    have hc := hch (s.cpu k).pc (by omega) (by omega) (by omega)
    cases hget : progL.1[(s.cpu k).pc]? with
    | none => rw [hget] at hc; simp at hc
    | some ins =>
      rw [hget] at hc; simp only [Bool.and_eq_true] at hc
      rw [← progL.2] at hget; rw [step_plain hget hc.1]
      exact congrFun (exec_keepsW hc.2 s.g (s.cpu k) v) l

/-! ## Basic structural lemmas and rank bounds -/

theorem holder_unique {s : Sys n} {l : Nat} {h1 h2 : Fin n}
    (ho1 : s.g "owner" l = h1.val + 1) (ho2 : s.g "owner" l = h2.val + 1) : h1 = h2 :=
  Fin.ext (by omega)

theorem relBusy_busy {c : Cpu} {l : Nat} (h : relBusy c l) : busyP c.pc := by
  rcases h.1 with hc | hr
  · unfold clearing at hc; unfold busyP; omega
  · unfold relP at hr; unfold busyP; omega

theorem relBusy_rank_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {c : Fin n} {l : Nat}
    (h : relBusy (s.cpu c) l) : rank DEPTH s (s.cpu c) ≤ REL_TAIL n := by
  have hpc : 257 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 369 := by
    rcases h.1 with hc | hr'
    · unfold clearing at hc; omega
    · unfold relP at hr'; omega
  have hle := rank_rel_le hn hr c hpc
  have hwa := wait_anti n (a := 1) (b := s.g "cls" ((s.cpu c).l "l") + 1) (by omega)
  unfold REL_TAIL; omega

theorem staleWalk_holds (hI : Inv s) (hK : Claim s) {c : Fin n} {l : Nat} {h : Fin n}
    (hs : staleWalk (s.cpu c) l h) : Holds (s.cpu c) (s.g "cls" l + 1) := by
  rw [← hs.2.1]; exact pin_holds hI hK hs.1

theorem staleWalk_unique (hI : Inv s) (hK : Claim s) {c1 c2 : Fin n} {l : Nat} {h : Fin n}
    (h1 : staleWalk (s.cpu c1) l h) (h2 : staleWalk (s.cpu c2) l h) : c1 = c2 :=
  hI.chains.one c1 c2 _ (staleWalk_holds hI hK h1) (staleWalk_holds hI hK h2)

theorem winBusy_holds (hI : Inv s) (hK : Claim s) (hL : Lvl s) {c : Fin n} {l : Nat}
    (hw : winBusy (s.cpu c) l) : Holds (s.cpu c) (s.g "cls" l + 1) := by
  rcases hw with hu | hwi
  · exact unWin_holds hI hK hu
  · exact win_holds hI hK hL c l hwi

theorem winBusy_unique (hI : Inv s) (hK : Claim s) (hL : Lvl s) {c1 c2 : Fin n} {l : Nat}
    (h1 : winBusy (s.cpu c1) l) (h2 : winBusy (s.cpu c2) l) : c1 = c2 :=
  hI.chains.one c1 c2 _ (winBusy_holds hI hK hL h1) (winBusy_holds hI hK hL h2)

/-- **6-line chain-persistence theorem**: if `c` holds `cls[l] + 1` in `s` (with `owner[l] ≠ 0`)
and `c'` holds `cls'[l] + 1` in `step prog s k v`, then `c' = c`! -/
theorem chain_holder_same (hr : Reach prog (init n) s) {l : Nat} (hown : s.g "owner" l ≠ 0)
    (k : Fin n) (v : Nat) {c c' : Fin n}
    (hc : Holds (s.cpu c) (s.g "cls" l + 1))
    (hc' : Holds ((step prog s k v).cpu c') ((step prog s k v).g "cls" l + 1)) :
    c' = c := by
  have hI := inv_reach hr
  have hI' := inv_reach (hr.next k v)
  have hcls : (step prog s k v).g "cls" l = s.g "cls" l := cls_step_owned hr hown k v
  rw [hcls] at hc'
  by_cases ek : k = c'
  · refine Classical.byContradiction fun hne => ?_
    have hkc : k ≠ c := fun e => hne (ek.symm.trans e)
    have hc_in' : Holds ((step prog s k v).cpu c) (s.g "cls" l + 1) := by
      rw [step_cpu_other prog s k c v (Ne.symm hkc)]; exact hc
    exact hne (hI'.chains.one c' c _ hc' hc_in')
  · rw [step_cpu_other prog s k c' v (Ne.symm ek)] at hc'
    exact hI.chains.one c' c _ hc' hc

theorem outer_rank_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {c : Fin n}
    (hp : 46 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 236) :
    rank DEPTH s (s.cpu c) ≤ LEND_SECTION_MAX n 1 := by
  have hI := inv_reach hr
  let b := (s.cpu c).l "oc"
  have hb1 : 1 ≤ b := by have := (hI.cpu c).ocK (Or.inl (by omega)); omega
  have hos : ownServ s.g (s.cpu c) b := Or.inl ⟨Or.inl (Or.inr hp), rfl⟩
  exact Nat.le_trans (rank_le hn hr DEPTH c b hos) (ten_anti n hb1)

theorem staleWalk_rank_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {c : Fin n}
    {l : Nat} {h : Fin n} (hs : staleWalk (s.cpu c) l h) :
    rank DEPTH s (s.cpu c) ≤ LEND_SECTION_MAX n 1 :=
  outer_rank_le hn hr (by have := hs.1; unfold pinP at this; omega)

theorem winBusy_outer {c : Cpu} {l : Nat} (hnr : ¬ relBusy c l) (hw : winBusy c l) :
    46 ≤ c.pc ∧ c.pc ≤ 236 := by
  rcases hw with (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩) | (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) | ⟨h1, h2, -⟩
  · omega
  · omega
  · exfalso; exact hnr ⟨Or.inr (by unfold relP; omega), h2⟩
  · omega
  · omega
  · omega

theorem winBusy_rank_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {c : Fin n} {l : Nat}
    (hnr : ¬ relBusy (s.cpu c) l) (hw : winBusy (s.cpu c) l) :
    rank DEPTH s (s.cpu c) ≤ LEND_SECTION_MAX n 1 :=
  outer_rank_le hn hr (winBusy_outer hnr hw)

/-- **Phase completeness (`not_boosted_phase`)**: whenever `HolderOff s l` holds
(with holder `h`) and `¬ LendBoosted s l h`, at least one of the 4 phases is active. -/
theorem not_boosted_phase (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    {l : Nat} {h : Fin n} (hHO : HolderOff s l)
    (hnb : ¬ LendBoosted s l h) :
    hasRel s l ∨ hasStale s l h ∨ hasStaleInh s l h ∨ hasWin s l := by
  refine Classical.byContradiction fun hnone => hnb ?_
  have hnr : ¬ hasRel s l := fun x => hnone (Or.inl x)
  have hns : ¬ hasStale s l h := fun x => hnone (Or.inr (Or.inl x))
  have hni : ¬ hasStaleInh s l h := fun x => hnone (Or.inr (Or.inr (Or.inl x)))
  have hnw : ¬ hasWin s l := fun x => hnone (Or.inr (Or.inr (Or.inr x)))
  obtain ⟨hlb, ⟨w0, hw0⟩, -⟩ := hHO
  have hl0 : l ≠ 0 := by omega
  have hinh_ne0 : s.g "inh" l ≠ 0 := by
    rcases lends_or_busy hn hr l hl0 _ hw0 with a | ⟨c, hc1, hc2⟩ | ⟨c, hu⟩
    · exact a
    · exact absurd ⟨c, Or.inl hc1, hc2⟩ hnr
    · exact absurd ⟨c, Or.inl hu⟩ hnw
  have hinh_eq : s.g "inh" l = h.val + 1 :=
    Classical.byContradiction fun hne => hni ⟨hinh_ne0, hne⟩
  refine ⟨hinh_eq, fun w hw h87 => ?_⟩
  exact level_covers hn hr l hl0
    (fun c => ⟨fun h1 => hnw ⟨c, Or.inr (Or.inl h1)⟩, fun h1 => hnw ⟨c, Or.inr (Or.inr h1)⟩⟩)
    hinh_ne0 w hw h87

/-! ## Phase 3 (`tranWin` CPU `j` with `inh[l] = j + 1 ≠ h + 1`): ranking and step -/

noncomputable def tranRk (n : Nat) (s : Sys n) (c : Cpu) (h : Fin n) : Nat :=
  if 26 ≤ c.pc ∧ c.pc ≤ 56 then rank DEPTH s c
  else if c.pc = 23 then (if c.l "st" = RUNNING then 18 else 6) + ACQ_SLOW n
  else if c.pc = 22 then (if c.l "old" = h.val + 1 then 7 else 19) + ACQ_SLOW n
  else if c.pc = 19 then (if c.l "old" = h.val + 1 then 8 else 20) + ACQ_SLOW n
  else if c.pc = 18 then 9 + ACQ_SLOW n
  else if c.pc = 17 then 10 + ACQ_SLOW n
  else if c.pc = 243 then 15 + ACQ_SLOW n
  else if c.pc = 242 then 16 + ACQ_SLOW n
  else if c.pc = 25 then 16 + ACQ_SLOW n
  else if c.pc = 24 then 17 + ACQ_SLOW n
  else if c.pc = 238 then (if c.l "st2" = 0 then 22 else 17) + ACQ_SLOW n
  else if c.pc = 237 then 18 + ACQ_SLOW n
  else if c.pc = 241 then (if c.l "st2" = 0 then 23 else 18) + ACQ_SLOW n
  else if c.pc = 240 then 20 + ACQ_SLOW n
  else if c.pc = 239 then 21 + ACQ_SLOW n
  else 24 + ACQ_SLOW n

def TRAN_MAX (n : Nat) : Nat := 24 + ACQ_SLOW n

theorem tranRk_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    {j : Fin n} (h : Fin n) (htr : tranWin s.g (s.cpu j)) :
    tranRk n s (s.cpu j) h ≤ TRAN_MAX n := by
  unfold tranRk TRAN_MAX
  by_cases hp : 26 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 56
  · rw [ite_eq_left hp]
    by_cases h40 : (s.cpu j).pc ≤ 40
    · have := rank_acq_le hn hr j ⟨hp.1, h40⟩; omega
    · by_cases h41 : (s.cpu j).pc = 41
      · have hI := inv_reach hr
        let b := (s.cpu j).l "oc"
        have hb1 : 1 ≤ b := by have := (hI.cpu j).ocK (Or.inl (by omega)); omega
        have hos : ownServ s.g (s.cpu j) b := Or.inl ⟨Or.inl (Or.inl (by omega)), rfl⟩
        have h1 := Nat.le_trans (rank_le hn hr DEPTH j b hos) (ten_anti n hb1)
        unfold ACQ_SLOW; omega
      · have h1 := outer_rank_le hn hr (c := j) (by unfold tranWin at htr; omega)
        unfold ACQ_SLOW; omega
  · rw [ite_eq_right hp]
    generalize (s.cpu j).pc = p
    generalize ACQ_SLOW n = A
    by_cases h23 : p = 23; · rw [ite_eq_left h23]; split <;> omega
    rw [ite_eq_right h23]
    by_cases h22 : p = 22; · rw [ite_eq_left h22]; split <;> omega
    rw [ite_eq_right h22]
    by_cases h19 : p = 19; · rw [ite_eq_left h19]; split <;> omega
    rw [ite_eq_right h19]
    by_cases h18 : p = 18; · rw [ite_eq_left h18]; omega
    rw [ite_eq_right h18]
    by_cases h17 : p = 17; · rw [ite_eq_left h17]; omega
    rw [ite_eq_right h17]
    by_cases h243 : p = 243; · rw [ite_eq_left h243]; omega
    rw [ite_eq_right h243]
    by_cases h242 : p = 242; · rw [ite_eq_left h242]; omega
    rw [ite_eq_right h242]
    by_cases h25 : p = 25; · rw [ite_eq_left h25]; omega
    rw [ite_eq_right h25]
    by_cases h24 : p = 24; · rw [ite_eq_left h24]; omega
    rw [ite_eq_right h24]
    by_cases h238 : p = 238; · rw [ite_eq_left h238]; split <;> omega
    rw [ite_eq_right h238]
    by_cases h237 : p = 237; · rw [ite_eq_left h237]; omega
    rw [ite_eq_right h237]
    by_cases h241 : p = 241; · rw [ite_eq_left h241]; split <;> omega
    rw [ite_eq_right h241]
    by_cases h240 : p = 240; · rw [ite_eq_left h240]; omega
    rw [ite_eq_right h240]
    by_cases h239 : p = 239; · rw [ite_eq_left h239]; omega
    rw [ite_eq_right h239]; omega

def tranAw (s : Sys n) (j m : Fin n) : Prop :=
  if 26 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 56 then LAw j s m else m = j

theorem staleInh_tran (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    {l : Nat} {h : Fin n} (hl : 1 ≤ l) (hown : s.g "owner" l = h.val + 1)
    (hnr : ¬ hasRel s l) (hsi : hasStaleInh s l h) :
    ∃ j : Fin n, j.val + 1 = s.g "inh" l ∧ j ≠ h ∧
      (s.cpu j).l "l" = l ∧ tranWin s.g (s.cpu j) ∧
      (237 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 241 → s.g "state" (j.val + 1) = WAKING) := by
  have hcand := lends_to_cand hn hr l hsi.1
  rcases hcand with ho | ⟨j, ej, hjl, hw⟩
  · exact absurd (ho.symm.trans hown) hsi.2
  · have hjh : j ≠ h := fun e => hsi.2 (by rw [← ej, e])
    rcases hw with hrel | htr
    · exfalso
      have hrb : relBusy (s.cpu j) l := by
        refine ⟨?_, hjl⟩
        unfold relWin at hrel
        rcases hrel with h1 | h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inl h1))
        · by_cases h274 : 274 ≤ (s.cpu j).pc
          · exact Or.inr (by unfold relP; omega)
          · exact Or.inl (Or.inr (Or.inr ⟨by omega, by omega⟩))
      exact hnr ⟨j, hrb⟩
    · refine ⟨j, ej, hjh, hjl, htr, fun hp => ?_⟩
      have hon0 : s.g "on" (j.val + 1) = 0 := by
        have hid := (inv_reach hr).ids j
        unfold tranWin at htr; rw [hid] at htr; omega
      rcases sleep_or_pop_reach hn hr j (by omega) with a | a | ⟨r, hr1, -, hr3⟩
      · rw [hon0, hjl] at a; omega
      · exact a
      · exact absurd ⟨r, Or.inr (by unfold relP; omega), hr3.trans hjl⟩ hnr

theorem tranRk_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    {l : Nat} {h j : Fin n} (hown : s.g "owner" l = h.val + 1)
    (hstH : s.g "state" (h.val + 1) = RUNNABLE)
    (ej : j.val + 1 = s.g "inh" l) (hjh : j ≠ h)
    (hjl : (s.cpu j).l "l" = l) (htr : tranWin s.g (s.cpu j))
    (hwk : 237 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 241 → s.g "state" (j.val + 1) = WAKING)
    (k : Fin n) (v : Nat)
    (hinh' : (step prog s k v).g "inh" l = j.val + 1) :
    tranRk n (step prog s k v) ((step prog s k v).cpu j) h ≤ tranRk n s (s.cpu j) h ∧
    (tranAw s j k →
      tranRk n (step prog s k v) ((step prog s k v).cpu j) h < tranRk n s (s.cpu j) h) := by
  have hI := inv_reach hr
  have hC := cinv_reach hn hr
  have hF := finv_reach hn hr
  have hV := lcov_reach hn hr
  by_cases h26 : 26 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 56
  · have hjb : busyP (s.cpu j).pc := by unfold tranWin at htr; unfold busyP; omega
    have h56 : (s.cpu j).pc = 56 → k ≠ j := by
      intro hp56 ek; subst ek
      have hts := (hF.cpu k).tsBlk (by omega)
      revert hinh'; step_simp hp56 prog_eq; intro hinh'
      simp [Store.set_def, hts, hjl] at hinh'
    have h41 : (s.cpu j).pc = 41 → (s.cpu j).l "old" ≠ 0 := fun hp41 h0 => by
      have hw := (hI.cpu j).wonB (Or.inr hp41) h0
      rw [hjl, hI.ids j] at hw
      exact hjh (Fin.ext (by omega))
    have h52 : (s.cpu j).pc = 52 → (s.cpu j).l "i" = (s.cpu j).l "t" := fun hp52 => by
      have hi := (hV.cpu j).iRd (by omega)
      have hts := (hF.cpu j).tsBlk (by omega)
      have htf := (hC.cpu j).tSelf (by omega)
      rw [hi, hts, hjl, htf, hI.ids j, ej]
    have h26' : 26 ≤ ((step prog s k v).cpu j).pc ∧ ((step prog s k v).cpu j).pc ≤ 56 := by
      by_cases ek : k = j
      · subst ek
        have hpc : (s.cpu k).pc ≠ 56 := fun e => h56 e rfl
        have hpj : (26 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 41) ∨
            (46 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 55) := by unfold tranWin at htr; omega
        by_cases h41c : (s.cpu k).pc = 41
        · have ho := h41 h41c
          step_simp h41c prog_eq; simp [upd_same, ho]
        · by_cases h52c : (s.cpu k).pc = 52
          · have he := h52 h52c
            step_simp h52c prog_eq; simp [upd_same, he]
          · by_cases h53c : (s.cpu k).pc = 53
            · exfalso
              have hnot := (hC.cpu k).gNot (Or.inl h53c)
              rw [hjl, hI.ids k] at hnot; exact hnot ej.symm
            · by_cases h54c : (s.cpu k).pc = 54
              · step_simp h54c prog_eq; simp [upd_same]
              · have hst : ∀ p < 56, ((26 ≤ p ∧ p ≤ 40) ∨ (46 ≤ p ∧ p ≤ 51) ∨ p = 55) →
                    (match progL.1[p]? with
                    | some ins => ins.plain && (ins.nextPcs p).all (fun q => decide (26 ≤ q) && decide (q ≤ 56))
                    | none => false) = true := by decide +kernel
                have hcases : (26 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 40) ∨
                    (46 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 51) ∨ (s.cpu k).pc = 55 := by omega
                have hc := hst _ (by omega) hcases
                cases hget : progL.1[(s.cpu k).pc]? with
                | none => rw [hget] at hc; simp at hc
                | some ins =>
                  rw [hget] at hc
                  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
                  rw [← progL.2] at hget
                  rw [step_cpu hget hc.1]
                  exact hc.2 _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
      · rw [step_cpu_other prog s k j v (Ne.symm ek)]; exact h26
    have hrs := rank_step hn hr k v DEPTH j hjb
    simp only [tranRk, h26, h26', ↓reduceIte, tranAw]
    exact ⟨hrs.1, fun ha => hrs.2 ha⟩
  · simp only [tranAw, h26, ↓reduceIte]
    by_cases ek : k = j
    · subst ek
      have hpc : (17 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 19) ∨
          (22 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 25) ∨ (237 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 243) := by
        unfold tranWin at htr; omega
      have hlt : tranRk n (step prog s k v) ((step prog s k v).cpu k) h < tranRk n s (s.cpu k) h := by
        have hpc' : (s.cpu k).pc = 17 ∨ (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 19 ∨
            (s.cpu k).pc = 22 ∨ (s.cpu k).pc = 23 ∨ (s.cpu k).pc = 24 ∨ (s.cpu k).pc = 25 ∨
            (s.cpu k).pc = 237 ∨ (s.cpu k).pc = 238 ∨ (s.cpu k).pc = 239 ∨
            (s.cpu k).pc = 240 ∨ (s.cpu k).pc = 241 ∨ (s.cpu k).pc = 242 ∨
            (s.cpu k).pc = 243 := by omega
        rcases hpc' with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
        · step_simp hp prog_eq; simp [tranRk, hp, upd_same]
        · step_simp hp prog_eq
          have ho : s.g "owner" ((s.cpu k).l "l") = h.val + 1 := by rw [hjl]; exact hown
          have hne0 : s.g "owner" ((s.cpu k).l "l") ≠ 0 := by omega
          simp [hne0, tranRk, hp, upd_same, upd_apply, ho]
        · have hne0 : (s.cpu k).l "old" ≠ 0 := fun h0 => by
            have hw := (hI.cpu k).wonB (Or.inl hp) h0
            rw [hjl, hI.ids k] at hw; exact hjh (Fin.ext (by omega))
          step_simp hp prog_eq
          simp [hne0, tranRk, hp, upd_same]; split <;> omega
        · step_simp hp prog_eq
          by_cases e : (s.cpu k).l "old" = h.val + 1
          · simp [e, hstH, RUNNABLE, RUNNING, tranRk, hp, upd_same, upd_apply]
          · simp [e, tranRk, hp, upd_same, upd_apply]; split <;> omega
        · by_cases e : (s.cpu k).l "st" = RUNNING
          · step_simp hp prog_eq; simp [e, RUNNING, tranRk, hp, upd_same]
          · have e1 : (s.cpu k).l "st" ≠ 1 := by simpa [RUNNING] using e
            have hr26 : rank DEPTH (step prog s k v) ((step prog s k v).cpu k) ≤ ACQ_SLOW n := by
              have hpc26 : ((step prog s k v).cpu k).pc = 26 := by
                step_simp hp prog_eq; simp [e1, upd_same]
              exact rank_acq_le hn (hr.next k v) k (by omega)
            revert hr26; step_simp hp prog_eq; intro hr26
            simp [e1, RUNNING, tranRk, hp, upd_same] at hr26 ⊢; omega
        · step_simp hp prog_eq; simp [tranRk, hp, upd_same]
        · step_simp hp prog_eq; simp [tranRk, hp, upd_same]
        · have hself : (s.cpu k).l "self" = k.val + 1 := by
            rw [(hI.cpu k).selfId (by omega), hI.ids k]
          have hst := hwk (by omega)
          step_simp hp prog_eq
          simp [hself, hst, WAKING, tranRk, hp, upd_same, upd_apply]
        · step_simp hp prog_eq
          by_cases e : (s.cpu k).l "st2" = 0 <;> simp [e, tranRk, hp, upd_same]
        · step_simp hp prog_eq; simp [tranRk, hp, upd_same]
        · have hself : (s.cpu k).l "self" = k.val + 1 := by
            rw [(hI.cpu k).selfId (by omega), hI.ids k]
          have hst := hwk (by omega)
          step_simp hp prog_eq
          simp [hself, hst, WAKING, tranRk, hp, upd_same, upd_apply]
        · step_simp hp prog_eq
          by_cases e : (s.cpu k).l "st2" = 0 <;> simp [e, tranRk, hp, upd_same]
        · step_simp hp prog_eq; simp [tranRk, hp, upd_same]
        · step_simp hp prog_eq; simp [tranRk, hp, upd_same]
      exact ⟨Nat.le_of_lt hlt, fun _ => hlt⟩
    · have hcj : (step prog s k v).cpu j = s.cpu j := step_cpu_other prog s k j v (Ne.symm ek)
      have heq : tranRk n (step prog s k v) ((step prog s k v).cpu j) h = tranRk n s (s.cpu j) h := by
        rw [hcj]; unfold tranRk; simp only [h26, ↓reduceIte]
      exact ⟨Nat.le_of_eq heq, fun ha => absurd ha ek⟩

/-! ## Monotonicity of Phases 1–4, `inh_h_stays`, and `minSleeper_step` -/

theorem relBusy_no_enter (hr : Reach prog (init n) s) {l : Nat} {h : Fin n}
    (hown : s.g "owner" l = h.val + 1) (h382 : (s.cpu h).pc = 382)
    (k : Fin n) (v : Nat) (c : Fin n) (hrb : relBusy ((step prog s k v).cpu c) l) :
    relBusy (s.cpu c) l := by
  by_cases ek : c = k
  · subst ek
    have hI := inv_reach hr
    have hdead := deadPc_reach hr c
    by_cases hN' : 412 ≤ (s.cpu c).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)] at hrb; exact hrb
    by_cases h256 : (s.cpu c).pc = 256
    · exfalso
      have hrl := (hI.cpu c).relL (by omega)
      have htop := (hI.cpu c).topOwned (Or.inl (by omega)) (by rw [← hrl.1]; exact hrl.2)
      rw [← hrl.1, hI.ids c] at htop
      have hcl : (s.cpu c).l "l" = l := by
        have := hrb.2
        revert this; step_simp h256 prog_eq; intro this; simpa [upd_same, upd_apply] using this
      rw [hcl] at htop
      have ech : c = h := Fin.ext (by omega)
      subst ech; omega
    · by_cases hal : relBusy (s.cpu c) l
      · exact hal
      · exfalso
        have hch : ∀ p < 412, p ≠ 256 → p ≠ 260 →
            (match progL.1[p]? with
            | some ins => ins.plain && (ins.nextPcs p).all (fun q =>
                !(q == 257 || q == 258 || rg 261 369 q) ||
                ((p == 257 || p == 258 || rg 261 369 p) && ins.def? != some "l"))
            | none => false) = true := by decide +kernel
        have hc := hch (s.cpu c).pc (by omega) h256 hdead.2
        cases hget : progL.1[(s.cpu c).pc]? with
        | none => rw [hget] at hc; simp at hc
        | some ins =>
          rw [hget] at hc
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq, rg_iff, bne_iff_ne, ne_eq] at hc
          rw [← progL.2] at hget
          have hst := step_cpu (s := s) (k := c) (v := v) hget hc.1
          rw [hst] at hrb
          have hmem := hc.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
          have hpc' : (execInstr s.g (s.cpu c) v ins).2.pc = 257 ∨
              (execInstr s.g (s.cpu c) v ins).2.pc = 258 ∨
              (261 ≤ (execInstr s.g (s.cpu c) v ins).2.pc ∧
               (execInstr s.g (s.cpu c) v ins).2.pc ≤ 369) := by
            rcases hrb.1 with h1 | h1
            · unfold clearing at h1; omega
            · unfold relP at h1; omega
          rcases hmem with hno | ⟨hp0, hdef⟩
          · rcases hpc' with a | a | a
            · exact hno.1.1 a
            · exact hno.1.2 a
            · have : rg 261 369 (execInstr s.g (s.cpu c) v ins).2.pc = true := rg_iff.2 a
              rw [hno.2] at this; simp at this
          · have hll : (s.cpu c).l "l" = l := by
              rw [← Wait.exec_keeps s.g (s.cpu c) v hdef]; exact hrb.2
            have h258 : (s.cpu c).pc = 258 → (s.cpu c).l "w" ≠ 0 := by
              intro hp258 hw0
              have : (execInstr s.g (s.cpu c) v ins).2.pc = 259 := by
                rw [← hst]; step_simp hp258 prog_eq; simp [hw0, upd_same]
              omega
            refine hal ⟨?_, hll⟩
            rcases hp0 with (h1 | h1) | h1
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr (Or.inl ⟨h1, h258 h1⟩))
            · by_cases h274 : 274 ≤ (s.cpu c).pc
              · exact Or.inr ⟨h274, h1.2⟩
              · exact Or.inl (Or.inr (Or.inr ⟨h1.1, by omega⟩))
  · rw [step_cpu_other prog s k c v ek] at hrb; exact hrb

theorem nRel_step (hr : Reach prog (init n) s) {l : Nat} {h : Fin n}
    (hown : s.g "owner" l = h.val + 1) (h382 : (s.cpu h).pc = 382)
    (k : Fin n) (v : Nat) :
    nRel (step prog s k v) l ≤ nRel s l := by
  apply cpuSum_mono
  intro c
  split
  · rename_i hrb
    have h0 := relBusy_no_enter hr hown h382 k v c hrb
    simp [h0]
  · exact Nat.zero_le _

theorem staleWalk_no_enter (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {h : Fin n}
    (hown : s.g "owner" l = h.val + 1)
    (k : Fin n) (v : Nat) (c : Fin n) (hs : staleWalk ((step prog s k v).cpu c) l h) :
    staleWalk (s.cpu c) l h := by
  by_cases ek : c = k
  · subst ek
    have hdead := deadPc_reach hr c
    by_cases hN' : 412 ≤ (s.cpu c).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)] at hs; exact hs
    by_cases h93 : (s.cpu c).pc = 93
    · exfalso
      have hx : (s.cpu c).l "x" = l := by
        have := hs.2.1; revert this; step_simp h93 prog_eq; intro this; simpa [upd_same, upd_apply] using this
      have ho : ((step prog s c v).cpu c).l "o" = h.val + 1 := by
        step_simp h93 prog_eq; simp [upd_same, upd_apply, hx, hown]
      exact hs.2.2 ho
    · by_cases h95 : (s.cpu c).pc = 95
      · have hx : (s.cpu c).l "x" = l := by
          have := hs.2.1; revert this; step_simp h95 prog_eq; intro this; simpa [upd_same, upd_apply] using this
        have ho0 : (s.cpu c).l "o" = 0 := ((un_reach hn hr).cpu c).o95 h95
        exact ⟨Or.inl (by omega), hx, by omega⟩
      · have hch : ∀ p < 412, p ≠ 93 → p ≠ 95 → p ≠ 103 →
            (match progL.1[p]? with
            | some ins => ins.plain && (ins.nextPcs p).all (fun q =>
                !(rg 94 97 q || rg 104 168 q) ||
                ((rg 94 97 p || rg 104 168 p) && ins.def? != some "x" && ins.def? != some "o"))
            | none => false) = true := by decide +kernel
        have hc := hch (s.cpu c).pc (by omega) h93 h95 hdead.1
        cases hget : progL.1[(s.cpu c).pc]? with
        | none => rw [hget] at hc; simp at hc
        | some ins =>
          rw [hget] at hc
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            Bool.or_eq_false_iff, rg_iff, bne_iff_ne, ne_eq] at hc
          rw [← progL.2] at hget
          have hst := step_cpu (s := s) (k := c) (v := v) hget hc.1
          rw [hst] at hs
          have hmem := hc.2 _ (Wait.exec_pc_mem s.g (s.cpu c) v ins)
          rcases hmem with hno | ⟨⟨hp0, hdx⟩, hdo⟩
          · exfalso
            rcases hs.1 with a | a
            · have : rg 94 97 (execInstr s.g (s.cpu c) v ins).2.pc = true := rg_iff.2 a
              rw [hno.1] at this; simp at this
            · have : rg 104 168 (execInstr s.g (s.cpu c) v ins).2.pc = true := rg_iff.2 a
              rw [hno.2] at this; simp at this
          · exact ⟨hp0, by rw [← Wait.exec_keeps s.g (s.cpu c) v hdx]; exact hs.2.1,
              by rw [← Wait.exec_keeps s.g (s.cpu c) v hdo]; exact hs.2.2⟩
  · rw [step_cpu_other prog s k c v ek] at hs; exact hs

theorem staleInh_no_enter (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    {l : Nat} {h : Fin n} (hnr : ¬ hasRel s l) (hns : ¬ hasStale s l h)
    (k : Fin n) (v : Nat) (hsi' : hasStaleInh (step prog s k v) l h) :
    hasStaleInh s l h := by
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)] at hsi'; exact hsi'
  by_cases hwr : (s.cpu k).pc = 127 ∨ (s.cpu k).pc = 156 ∨ (s.cpu k).pc = 350
  · rcases hwr with hp | hp | hp
    · have hts := ((finv_reach hn hr).cpu k).tsX (by omega)
      have hto := ((cinv_reach hn hr).cpu k).tO (by omega)
      revert hsi'; step_simp hp prog_eq; intro hsi'
      by_cases e : l = (s.cpu k).l "ts"
      · exfalso
        have ho : (s.cpu k).l "o" = h.val + 1 :=
          Classical.byContradiction fun hne => hns ⟨k, Or.inr (by omega), by rw [← hts, e], hne⟩
        simp only [hasStaleInh, Store.set_def, e, and_self, ↓reduceIte, hto, ho] at hsi'
        exact hsi'.2 rfl
      · simpa [hasStaleInh, Store.set_def, e] using hsi'
    · have hts := ((finv_reach hn hr).cpu k).tsX (by omega)
      have hto := ((cinv_reach hn hr).cpu k).tO (by omega)
      revert hsi'; step_simp hp prog_eq; intro hsi'
      by_cases e : l = (s.cpu k).l "ts"
      · exfalso
        have ho : (s.cpu k).l "o" = h.val + 1 :=
          Classical.byContradiction fun hne => hns ⟨k, Or.inr (by omega), by rw [← hts, e], hne⟩
        simp only [hasStaleInh, Store.set_def, e, and_self, ↓reduceIte, hto, ho] at hsi'
        exact hsi'.2 rfl
      · simpa [hasStaleInh, Store.set_def, e] using hsi'
    · have hts := ((finv_reach hn hr).cpu k).tsRel (by omega)
      revert hsi'; step_simp hp prog_eq; intro hsi'
      by_cases e : l = (s.cpu k).l "ts"
      · exact absurd ⟨k, Or.inr (by unfold relP; omega), by rw [← hts, e]⟩ hnr
      · simpa [hasStaleInh, Store.set_def, e] using hsi'
  · by_cases hclr : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 143 ∨ (s.cpu k).pc = 282 ∨ (s.cpu k).pc = 405
    · rcases hclr with hp | hp | hp | hp <;>
        (revert hsi'; step_simp hp prog_eq; intro hsi';
         simp only [hasStaleInh, Store.set_def] at hsi';
         split at hsi';
         · exact absurd rfl hsi'.1
         · exact hsi')
    · have hch : ∀ p < 412,
          ((p == 56 || p == 127 || p == 143 || p == 156 || p == 282 || p == 350 || p == 405) ||
          (match progL.1[p]? with
          | some ins => ins.plain && ins.keepsW "inh"
          | none => false)) = true := by decide +kernel
      have hc := hch (s.cpu k).pc (by omega)
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      have hc' : (match progL.1[(s.cpu k).pc]? with
          | some ins => ins.plain && ins.keepsW "inh"
          | none => false) = true := by
        rcases hc with ((((((a | a) | a) | a) | a) | a) | a) | a
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact a
      cases hget : progL.1[(s.cpu k).pc]? with
      | none => rw [hget] at hc'; simp at hc'
      | some ins =>
        rw [hget] at hc'; simp only [Bool.and_eq_true] at hc'
        rw [← progL.2] at hget; rw [step_plain hget hc'.1] at hsi'
        have hkw := congrFun (exec_keepsW hc'.2 s.g (s.cpu k) v) l
        dsimp only [hasStaleInh] at hsi' ⊢; rwa [hkw] at hsi'

theorem inh_h_stays (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    {l : Nat} {h : Fin n} (h382 : (s.cpu h).pc = 382)
    (hnr : ¬ hasRel s l) (hns : ¬ hasStale s l h) (hinh : s.g "inh" l = h.val + 1)
    (k : Fin n) (v : Nat) :
    (step prog s k v).g "inh" l = h.val + 1 ∧
    (step prog s k v).g "tepri" l ≤ s.g "tepri" l := by
  have hI := inv_reach hr
  have hF := finv_reach hn hr
  have hV := lcov_reach hn hr
  have hC := cinv_reach hn hr
  have hW := waiveNe_reach hn hr
  have hR := raiseLt_reach hr
  by_cases hN' : 412 ≤ (s.cpu k).pc
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
    exact ⟨hinh, Nat.le_refl _⟩
  by_cases h161 : (s.cpu k).pc = 161
  · exfalso; exact second_inherit_accepts hn hr k (Or.inr (by omega))
  by_cases hwr : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 126 ∨ (s.cpu k).pc = 127 ∨
      (s.cpu k).pc = 132 ∨ (s.cpu k).pc = 143 ∨ (s.cpu k).pc = 155 ∨ (s.cpu k).pc = 156 ∨
      (s.cpu k).pc = 282 ∨ (s.cpu k).pc = 349 ∨ (s.cpu k).pc = 350 ∨ (s.cpu k).pc = 355 ∨
      (s.cpu k).pc = 405
  · rcases hwr with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · have him := (hV.cpu k).iMine (by omega)
      have hir := (hV.cpu k).iRd (by omega)
      have htf := (hC.cpu k).tSelf (by omega)
      step_simp hp prog_eq
      have hne : l ≠ (s.cpu k).l "ts" := fun e => by
        rw [← e] at hir; rw [hir, hinh, htf, hI.ids k] at him
        have ekh : k = h := Fin.ext (by omega)
        subst ekh; omega
      simp [Store.set_def, hne, hinh]
    · have hno := (hV.cpu k).none (by omega)
      have hne : l ≠ (s.cpu k).l "ts" := fun e => by rw [← e, hinh] at hno; omega
      step_simp hp prog_eq; simp [Store.set_def, hne, hinh]
    · have hno := (hV.cpu k).none (by omega)
      have hne : l ≠ (s.cpu k).l "ts" := fun e => by rw [← e, hinh] at hno; omega
      step_simp hp prog_eq; simp [Store.set_def, hne, hinh]
    · have hlt := hR k (Or.inr hp)
      have her := (hV.cpu k).eRd (by omega)
      step_simp hp prog_eq
      by_cases e : l = (s.cpu k).l "ts"
      · rw [e] at hinh; simp [Store.set_def, e, hinh]; omega
      · simp [Store.set_def, e, hinh]
    · have hts := (hF.cpu k).tsX (by omega)
      have hwn := hW k (Or.inr (Or.inr (Or.inr (by omega))))
      have hne : l ≠ (s.cpu k).l "ts" := fun e => by
        have hx : (s.cpu k).l "x" = l := by rw [← hts, e]
        have ho : (s.cpu k).l "o" = h.val + 1 :=
          Classical.byContradiction fun hne' => hns ⟨k, Or.inr (by omega), hx, hne'⟩
        rw [hx, ho] at hwn; exact hwn hinh
      step_simp hp prog_eq; simp [Store.set_def, hne, hinh]
    · have hno := (hV.cpu k).none (by omega)
      have hne : l ≠ (s.cpu k).l "ts" := fun e => by rw [← e, hinh] at hno; omega
      step_simp hp prog_eq; simp [Store.set_def, hne, hinh]
    · have hno := (hV.cpu k).none (by omega)
      have hne : l ≠ (s.cpu k).l "ts" := fun e => by rw [← e, hinh] at hno; omega
      step_simp hp prog_eq; simp [Store.set_def, hne, hinh]
    · have hts := (hF.cpu k).tsRel (by omega)
      have hne : l ≠ (s.cpu k).l "ts" := fun e =>
        hnr ⟨k, Or.inr (by unfold relP; omega), by rw [← hts, e]⟩
      step_simp hp prog_eq; simp [Store.set_def, hne, hinh]
    · have hts := (hF.cpu k).tsRel (by omega)
      have hne : l ≠ (s.cpu k).l "ts" := fun e =>
        hnr ⟨k, Or.inr (by unfold relP; omega), by rw [← hts, e]⟩
      step_simp hp prog_eq; simp [Store.set_def, hne, hinh]
    · have hts := (hF.cpu k).tsRel (by omega)
      have hne : l ≠ (s.cpu k).l "ts" := fun e =>
        hnr ⟨k, Or.inr (by unfold relP; omega), by rw [← hts, e]⟩
      step_simp hp prog_eq; simp [Store.set_def, hne, hinh]
    · have hts := (hF.cpu k).tsRel (by omega)
      have hne : l ≠ (s.cpu k).l "ts" := fun e =>
        hnr ⟨k, Or.inr (by unfold relP; omega), by rw [← hts, e]⟩
      step_simp hp prog_eq; simp [Store.set_def, hne, hinh]
    · have hdead : s.g "gets" ((s.cpu k).l "rl") % 2 = 1 := ((hI.cpu k).retB (by omega)).1
      have hinh0 : s.g "inh" ((s.cpu k).l "rl") = 0 := retire_clean_inh hn hr hdead
      have hne : l ≠ (s.cpu k).l "rl" := fun e => by rw [← e, hinh] at hinh0; omega
      step_simp hp prog_eq; simp [Store.set_def, hne, hinh]
  · have hch : ∀ p < 412,
        ((p == 56 || p == 126 || p == 127 || p == 132 || p == 143 || p == 155 || p == 156 ||
          p == 161 || p == 282 || p == 349 || p == 350 || p == 355 || p == 405) ||
        (match progL.1[p]? with
        | some ins => ins.plain && ins.keepsW "inh" && ins.keepsW "tepri"
        | none => false)) = true := by decide +kernel
    have hc := hch (s.cpu k).pc (by omega)
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    have hc' : (match progL.1[(s.cpu k).pc]? with
        | some ins => ins.plain && ins.keepsW "inh" && ins.keepsW "tepri"
        | none => false) = true := by
      rcases hc with ((((((((((((a | a) | a) | a) | a) | a) | a) | a) | a) | a) | a) | a) | a) | a
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact a
    cases hget : progL.1[(s.cpu k).pc]? with
    | none => rw [hget] at hc'; simp at hc'
    | some ins =>
      rw [hget] at hc'; simp only [Bool.and_eq_true] at hc'
      rw [← progL.2] at hget; rw [step_plain hget hc'.1.1]
      exact ⟨(congrFun (exec_keepsW hc'.1.2 s.g (s.cpu k) v) l).trans hinh,
        Nat.le_of_eq (congrFun (exec_keepsW hc'.2 s.g (s.cpu k) v) l)⟩

theorem minSleeper_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    {l : Nat} (hl : 1 ≤ l) (hnr : ¬ hasRel s l) (k : Fin n) (v : Nat) :
    minSleeper (step prog s k v) l ≤ minSleeper s l := by
  have hI := inv_reach hr
  have hA := asleep_above hn hr
  have hM := moveDown_reach hn hr
  apply ge_minSleeper s l (minSleeper (step prog s k v) l) (minSleeper_le_nprio _ l)
  intro w hon h87
  have hpcW := (hA w (by rw [hon]; omega)).1
  have hwl : (s.cpu w).l "l" = l := by
    have := (hA w (by rw [hon]; omega)).2; rw [hon] at this; exact this.symm
  have hon' : (step prog s k v).g "on" (w.val + 1) = l := by
    by_cases hN' : 412 ≤ (s.cpu k).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hon
    by_cases h47 : (s.cpu k).pc = 47
    · have hne : w.val + 1 ≠ (s.cpu k).l "self" := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
        intro e; have ewk : w = k := Fin.ext (by omega); subst ewk; omega
      step_simp h47 prog_eq; simp [Store.set_def, hne, hon]
    by_cases h305 : (s.cpu k).pc = 305
    · have hpop := popped hn hr k (by omega)
      have hne : w.val + 1 ≠ (s.cpu k).l "t" := by
        intro e
        obtain ⟨j, ej1, -, ej3, -⟩ := hpop
        have ept : pT (s.cpu k) = (s.cpu k).l "t" := by simp [pT, h305]
        rw [ept] at ej1
        have ejw : j = w := Fin.ext (by omega)
        subst ejw
        exact hnr ⟨k, Or.inr (by unfold relP; omega), ej3.symm.trans hwl⟩
      step_simp h305 prog_eq; simp [Store.set_def, hne, hon]
    · have hch : ∀ p < 412, p ≠ 47 → p ≠ 305 →
          (match progL.1[p]? with
          | some ins => ins.plain && ins.keepsW "on"
          | none => false) = true := by decide +kernel
      have hc := hch (s.cpu k).pc (by omega) h47 h305
      cases hget : progL.1[(s.cpu k).pc]? with
      | none => rw [hget] at hc; simp at hc
      | some ins =>
        rw [hget] at hc; simp only [Bool.and_eq_true] at hc
        rw [← progL.2] at hget; rw [step_plain hget hc.1]
        exact (congrFun (exec_keepsW hc.2 s.g (s.cpu k) v) _).trans hon
  have h87' : 87 ≤ ((step prog s k v).cpu w).pc := by
    by_cases ek : w = k
    · subst ek
      have hst : ∀ p < 242, 87 ≤ p →
          (match progL.1[p]? with
          | some ins => ins.plain && (ins.nextPcs p).all (fun q => decide (87 ≤ q))
          | none => false) = true := by decide +kernel
      have hc := hst (s.cpu w).pc (by omega) h87
      cases hget : progL.1[(s.cpu w).pc]? with
      | none => rw [hget] at hc; simp at hc
      | some ins =>
        rw [hget] at hc; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
        rw [← progL.2] at hget; rw [step_cpu hget hc.1]
        exact hc.2 _ (Wait.exec_pc_mem s.g (s.cpu w) v ins)
    · rw [step_cpu_other prog s k w v ek]; exact h87
  have htpri : (step prog s k v).g "tpri" (w.val + 1) ≤ s.g "tpri" (w.val + 1) := by
    by_cases hN' : 412 ≤ (s.cpu k).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact Nat.le_refl _
    by_cases h86 : (s.cpu k).pc = 86
    · have hne : w.val + 1 ≠ (s.cpu k).l "self" := by
        rw [(hI.cpu k).selfId (by omega), hI.ids k]
        intro e; have ewk : w = k := Fin.ext (by omega); subst ewk; omega
      step_simp h86 prog_eq; simp [Store.set_def, hne]
    by_cases h229 : (s.cpu k).pc = 229
    · have hlt := (hM k).2 (Or.inr (by omega))
      step_simp h229 prog_eq
      by_cases eo : w.val + 1 = (s.cpu k).l "o"
      · rw [Store.set_def]; simp only [true_and, eo, ↓reduceIte]; exact Nat.le_of_lt hlt
      · rw [Store.set_def]; simp [eo]
    · have hch : ∀ p < 412, p ≠ 86 → p ≠ 229 →
          (match progL.1[p]? with
          | some ins => ins.plain && ins.keepsW "tpri"
          | none => false) = true := by decide +kernel
      have hc := hch (s.cpu k).pc (by omega) h86 h229
      cases hget : progL.1[(s.cpu k).pc]? with
      | none => rw [hget] at hc; simp at hc
      | some ins =>
        rw [hget] at hc; simp only [Bool.and_eq_true] at hc
        rw [← progL.2] at hget; rw [step_plain hget hc.1]
        exact Nat.le_of_eq (congrFun (exec_keepsW hc.2 s.g (s.cpu k) v) _)
  exact Nat.le_trans (minSleeper_le_of _ l w hon' h87') htpri

/-! ## Awaited relation `LAwD`, ranking `boostRk`, and the main bound `lent_bounded` -/

/-- Minimum rank among all CPUs in `relBusy` on `l`. -/
noncomputable def minRelRank (s : Sys n) (l : Nat) : Nat :=
  (List.finRange n).foldl
    (fun acc c => if relBusy (s.cpu c) l then min acc (rank DEPTH s (s.cpu c)) else acc)
    (REL_TAIL n + 1)

theorem minRelRank_le_of {s : Sys n} {l : Nat} (c : Fin n) (hc : relBusy (s.cpu c) l) :
    minRelRank s l ≤ rank DEPTH s (s.cpu c) := by
  unfold minRelRank
  have hgen : ∀ (L : List (Fin n)) (a : Nat),
      c ∈ L → L.foldl (fun acc x => if relBusy (s.cpu x) l then min acc (rank DEPTH s (s.cpu x)) else acc) a
        ≤ rank DEPTH s (s.cpu c) := by
    intro L
    induction L with
    | nil => intro _ h; simp at h
    | cons y L ih =>
      intro a hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.1 hmem with rfl | ht
      · simp only [hc, ↓reduceIte]
        have hle : ∀ (M : List (Fin n)) (b : Nat),
            M.foldl (fun acc x => if relBusy (s.cpu x) l then min acc (rank DEPTH s (s.cpu x)) else acc) b ≤ b := by
          intro M; induction M with
          | nil => intro b; exact Nat.le_refl b
          | cons z M ihM =>
            intro b; simp only [List.foldl_cons]
            split
            · exact Nat.le_trans (ihM _) (Nat.min_le_left _ _)
            · exact ihM b
        exact Nat.le_trans (hle L _) (Nat.min_le_right _ _)
      · exact ih _ ht
  exact hgen (List.finRange n) _ (List.mem_finRange c)

theorem minRelRank_attained (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat}
    (hrel : hasRel s l) :
    ∃ c : Fin n, relBusy (s.cpu c) l ∧ rank DEPTH s (s.cpu c) = minRelRank s l := by
  obtain ⟨c0, hc0⟩ := hrel
  have hle0 := relBusy_rank_le hn hr hc0
  have hgen : ∀ (L : List (Fin n)) (a : Nat),
      (∃ c : Fin n, relBusy (s.cpu c) l ∧ rank DEPTH s (s.cpu c) = a) →
      ∃ c : Fin n, relBusy (s.cpu c) l ∧
        rank DEPTH s (s.cpu c) =
          L.foldl (fun acc x => if relBusy (s.cpu x) l then min acc (rank DEPTH s (s.cpu x)) else acc) a := by
    intro L
    induction L with
    | nil => intro a ha; exact ha
    | cons y L ih =>
      intro a ha
      simp only [List.foldl_cons]
      split
      · rename_i hy
        apply ih
        by_cases hcmp : a ≤ rank DEPTH s (s.cpu y)
        · rw [Nat.min_eq_left hcmp]; exact ha
        · rw [Nat.min_eq_right (by omega)]; exact ⟨y, hy, rfl⟩
      · exact ih a ha
  have hfin : ∀ (L : List (Fin n)) (a : Nat),
      (∃ c ∈ L, relBusy (s.cpu c) l ∧ rank DEPTH s (s.cpu c) ≤ a) →
      ∃ c : Fin n, relBusy (s.cpu c) l ∧
        rank DEPTH s (s.cpu c) =
          L.foldl (fun acc x => if relBusy (s.cpu x) l then min acc (rank DEPTH s (s.cpu x)) else acc) a := by
    intro L
    induction L with
    | nil => rintro _ ⟨_, h, -⟩; simp at h
    | cons y L ih =>
      rintro a ⟨c, hcM, hcr, hcle⟩
      simp only [List.foldl_cons]
      rcases List.mem_cons.1 hcM with rfl | ht
      · simp only [hcr, ↓reduceIte, Nat.min_eq_right hcle]
        exact hgen L _ ⟨c, hcr, rfl⟩
      · split
        · rename_i hy
          by_cases hcmp : a ≤ rank DEPTH s (s.cpu y)
          · rw [Nat.min_eq_left hcmp]; exact ih a ⟨c, ht, hcr, hcle⟩
          · rw [Nat.min_eq_right (by omega)]; exact hgen L _ ⟨y, hy, rfl⟩
        · exact ih a ⟨c, ht, hcr, hcle⟩
  exact hfin (List.finRange n) (REL_TAIL n + 1) ⟨c0, List.mem_finRange c0, hc0, by omega⟩

/-- Awaited CPU for `HolderOff s l` (discharging `LendingOwes.lent`).
While `¬ LendBoosted s l h`, awaits only the active lending-protocol CPU (never `h`);
once `LendBoosted s l h` holds, awaits `h`. -/
noncomputable def LAwD (_R _T l : Nat) (s : Sys n) (m : Fin n) : Prop :=
  if hH : ∃ h : Fin n, s.g "owner" l = h.val + 1 then
    let h := Classical.choose hH
    if hasRel s l then
      ∃ c : Fin n, relBusy (s.cpu c) l ∧ rank DEPTH s (s.cpu c) = minRelRank s l ∧ LAw c s m
    else if hasStale s l h then
      ∃ c : Fin n, staleWalk (s.cpu c) l h ∧ LAw c s m
    else if hasStaleInh s l h then
      ∃ j : Fin n, j.val + 1 = s.g "inh" l ∧ tranAw s j m
    else if ¬ LendBoosted s l h then
      ∃ c : Fin n, winBusy (s.cpu c) l ∧ LAw c s m
    else
      m = h
  else False

/-- Phase weights for the lending-propagation + off-CPU holder measure `boostRk`. -/
def PH4_MAX (n : Nat) : Nat := (NPRIO + 1) * (LEND_SECTION_MAX n 1 + 2)
def PH3_BASE (n : Nat) : Nat := PH4_MAX n + 1
def PH2_BASE (n : Nat) : Nat := PH3_BASE n + TRAN_MAX n + 1
def PH1_BASE (n : Nat) : Nat := PH2_BASE n + LEND_SECTION_MAX n 1 + 1

/-- Symbolic bound on awaited steps while `HolderOff s l` holds. -/
def LEND_BOOST_MAX (n : Nat) : Nat :=
  PH1_BASE n + n * (REL_TAIL n + 1)

/-- Total measure for `HolderOff s l` under `LAwD`. -/
noncomputable def boostRk (s : Sys n) (l : Nat) : Nat :=
  if hH : ∃ h : Fin n, s.g "owner" l = h.val + 1 then
    let h := Classical.choose hH
    if hasRel s l then
      PH1_BASE n + (nRel s l - 1) * (REL_TAIL n + 1) + minRelRank s l
    else if hSt : hasStale s l h then
      PH2_BASE n + rank DEPTH s (s.cpu (Classical.choose hSt))
    else if hasStaleInh s l h then
      if hJ : ∃ j : Fin n, j.val + 1 = s.g "inh" l then
        PH3_BASE n + tranRk n s (s.cpu (Classical.choose hJ)) h
      else PH3_BASE n + TRAN_MAX n
    else if LendBoosted s l h then
      minSleeper s l * (LEND_SECTION_MAX n 1 + 2)
    else if hW : hasWin s l then
      minSleeper s l * (LEND_SECTION_MAX n 1 + 2) +
        rank DEPTH s (s.cpu (Classical.choose hW)) + 1
    else
      PH4_MAX n
  else 0

theorem boostRk_lt_ph3 (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {h : Fin n}
    (hown : s.g "owner" l = h.val + 1)
    (h1 : ¬ hasRel s l) (h2 : ¬ hasStale s l h) (h3 : ¬ hasStaleInh s l h) :
    boostRk s l < PH3_BASE n := by
  have hH : ∃ h0 : Fin n, s.g "owner" l = h0.val + 1 := ⟨h, hown⟩
  have hheq : Classical.choose hH = h := holder_unique (Classical.choose_spec hH) hown
  unfold boostRk; rw [dite_eq_left hH]; dsimp only; rw [hheq, ite_eq_right h1, dite_eq_right h2, ite_eq_right h3]
  by_cases h4 : LendBoosted s l h
  · rw [ite_eq_left h4]
    have hm := minSleeper_le_nprio s l
    have : minSleeper s l * (LEND_SECTION_MAX n 1 + 2) ≤ PH4_MAX n := by
      unfold PH4_MAX; exact Nat.mul_le_mul_right _ (by omega)
    unfold PH3_BASE; omega
  · rw [ite_eq_right h4]
    by_cases h5 : hasWin s l
    · rw [dite_eq_left h5]
      have hm := minSleeper_le_nprio s l
      have hrle := winBusy_rank_le hn hr (fun hc => h1 ⟨_, hc⟩) (Classical.choose_spec h5)
      have h1'' : minSleeper s l * (LEND_SECTION_MAX n 1 + 2) ≤
          NPRIO * (LEND_SECTION_MAX n 1 + 2) := Nat.mul_le_mul_right _ hm
      have h2'' : (NPRIO + 1) * (LEND_SECTION_MAX n 1 + 2) =
          NPRIO * (LEND_SECTION_MAX n 1 + 2) + (LEND_SECTION_MAX n 1 + 2) := Nat.succ_mul ..
      unfold PH3_BASE PH4_MAX; omega
    · rw [dite_eq_right h5]; unfold PH3_BASE; omega

theorem boostRk_lt_ph2 (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {h : Fin n}
    (hl : 1 ≤ l) (hown : s.g "owner" l = h.val + 1)
    (h1 : ¬ hasRel s l) (h2 : ¬ hasStale s l h) :
    boostRk s l < PH2_BASE n := by
  by_cases h3 : hasStaleInh s l h
  · have hH : ∃ h0 : Fin n, s.g "owner" l = h0.val + 1 := ⟨h, hown⟩
    have hheq : Classical.choose hH = h := holder_unique (Classical.choose_spec hH) hown
    unfold boostRk; rw [dite_eq_left hH]; dsimp only; rw [hheq, ite_eq_right h1, dite_eq_right h2, ite_eq_left h3]
    obtain ⟨j, ej, -, -, htr, -⟩ := staleInh_tran hn hr hl hown h1 h3
    have hJ : ∃ j0 : Fin n, j0.val + 1 = s.g "inh" l := ⟨j, ej⟩
    rw [dite_eq_left hJ]
    have ejeq : Classical.choose hJ = j := Fin.ext (by have := Classical.choose_spec hJ; omega)
    rw [ejeq]; have ht := tranRk_le hn hr h htr; unfold PH2_BASE; omega
  · have := boostRk_lt_ph3 hn hr hown h1 h2 h3; unfold PH2_BASE; omega

theorem boostRk_lt_ph1 (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat} {h : Fin n}
    (hl : 1 ≤ l) (hown : s.g "owner" l = h.val + 1) (h1 : ¬ hasRel s l) :
    boostRk s l < PH1_BASE n := by
  by_cases h2 : hasStale s l h
  · have hH : ∃ h0 : Fin n, s.g "owner" l = h0.val + 1 := ⟨h, hown⟩
    have hheq : Classical.choose hH = h := holder_unique (Classical.choose_spec hH) hown
    unfold boostRk; rw [dite_eq_left hH]; dsimp only; rw [hheq, ite_eq_right h1, dite_eq_left h2]
    have hs := staleWalk_rank_le hn hr (Classical.choose_spec h2)
    unfold PH1_BASE; omega
  · have := boostRk_lt_ph2 hn hr hl hown h1 h2; unfold PH1_BASE; omega

theorem boostRk_le (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {l : Nat}
    (hHO : HolderOff s l) : boostRk s l ≤ LEND_BOOST_MAX n := by
  obtain ⟨hl, -, h, hown, -⟩ := hHO
  by_cases h1 : hasRel s l
  · have hH : ∃ h0 : Fin n, s.g "owner" l = h0.val + 1 := ⟨h, hown⟩
    unfold boostRk LEND_BOOST_MAX; rw [dite_eq_left hH]; dsimp only; rw [ite_eq_left h1]
    obtain ⟨c, hc, hrc⟩ := minRelRank_attained hn hr h1
    have hrle := relBusy_rank_le hn hr hc
    have hnr := nRel_le s l
    have hpos := (nRel_pos_iff s l).2 h1
    have hmul : (nRel s l - 1) * (REL_TAIL n + 1) + REL_TAIL n ≤ n * (REL_TAIL n + 1) := by
      have : nRel s l - 1 + 1 ≤ n := by omega
      calc (nRel s l - 1) * (REL_TAIL n + 1) + REL_TAIL n
          ≤ (nRel s l - 1) * (REL_TAIL n + 1) + (REL_TAIL n + 1) := by omega
        _ = (nRel s l - 1 + 1) * (REL_TAIL n + 1) := by rw [Nat.succ_mul]
        _ ≤ n * (REL_TAIL n + 1) := Nat.mul_le_mul_right _ this
    omega
  · have := boostRk_lt_ph1 hn hr hl.1 hown h1; unfold LEND_BOOST_MAX; omega

/-- Every reachable `HolderOff s l` state names a real awaited CPU under `LAwD R T l`. -/
theorem lent_awaited (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {R T l : Nat}
    (hHO : HolderOff s l) : ∃ m : Fin n, LAwD R T l s m := by
  have hHO0 := hHO
  obtain ⟨hl, -, h, hown, -⟩ := hHO
  have hH : ∃ h0 : Fin n, s.g "owner" l = h0.val + 1 := ⟨h, hown⟩
  have hheq : Classical.choose hH = h := holder_unique (Classical.choose_spec hH) hown
  unfold LAwD
  by_cases h1 : hasRel s l
  · obtain ⟨c, hc, hrc⟩ := minRelRank_attained hn hr h1
    obtain ⟨m, hm⟩ := awaited_exists hn hr c
    exact ⟨m, by rw [dite_eq_left hH]; dsimp only; rw [ite_eq_left h1]; exact ⟨c, hc, hrc, hm⟩⟩
  · by_cases h2 : hasStale s l h
    · obtain ⟨c, hc⟩ := h2
      obtain ⟨m, hm⟩ := awaited_exists hn hr c
      exact ⟨m, by
        rw [dite_eq_left hH]; dsimp only; rw [hheq, ite_eq_right h1, ite_eq_left ⟨c, hc⟩]
        exact ⟨c, hc, hm⟩⟩
    · by_cases h3 : hasStaleInh s l h
      · obtain ⟨j, ej, -, -, -, -⟩ := staleInh_tran hn hr hl.1 hown h1 h3
        by_cases h26 : 26 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 56
        · obtain ⟨m, hm⟩ := awaited_exists hn hr j
          exact ⟨m, by
            rw [dite_eq_left hH]; dsimp only; rw [hheq, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            exact ⟨j, ej, by unfold tranAw; rw [ite_eq_left h26]; exact hm⟩⟩
        · exact ⟨j, by
            rw [dite_eq_left hH]; dsimp only; rw [hheq, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            exact ⟨j, ej, by unfold tranAw; rw [ite_eq_right h26]⟩⟩
      · by_cases h4 : ¬ LendBoosted s l h
        · have h5 : hasWin s l := by
            rcases not_boosted_phase hn hr hHO0 h4 with a | a | a | a
            · exact absurd a h1
            · exact absurd a h2
            · exact absurd a h3
            · exact a
          obtain ⟨c, hc⟩ := h5
          obtain ⟨m, hm⟩ := awaited_exists hn hr c
          exact ⟨m, by
            rw [dite_eq_left hH]; dsimp only
            rw [hheq, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
            exact ⟨c, hc, hm⟩⟩
        · exact ⟨h, by
            rw [dite_eq_left hH]; dsimp only
            rw [hheq, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]⟩

/-- **Single-step descent of `boostRk`**: while `HolderOff` stays true across `step prog s k v`,
`boostRk` never increases, and strictly drops whenever `LAwD R T l s k` holds! -/
theorem boostRk_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {R T l : Nat}
    (hHO : HolderOff s l) (k : Fin n) (v : Nat)
    (hHO' : HolderOff (step prog s k v) l) :
    boostRk (step prog s k v) l ≤ boostRk s l ∧
    (LAwD R T l s k → boostRk (step prog s k v) l < boostRk s l) := by
  have hHO0 := hHO
  have hHO0' := hHO'
  have hr' : Reach prog (init n) (step prog s k v) := hr.next k v
  obtain ⟨hl, -, h, hown, h382, hstH⟩ := hHO
  obtain ⟨-, -, h', hown', h382', -⟩ := hHO'
  have hown_stay : (step prog s k v).g "owner" l = h.val + 1 := by
    by_cases hN' : 412 ≤ (s.cpu k).pc
    · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]; exact hown
    by_cases hwr : (s.cpu k).pc = 18 ∨ (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 256
    · rcases hwr with hp | hp | hp
      · step_simp hp prog_eq
        by_cases hz : s.g "owner" ((s.cpu k).l "l") = 0
        · have hne : l ≠ (s.cpu k).l "l" := fun e => by rw [← e, hown] at hz; omega
          simp [hz, Store.set_def, hne, hown]
        · simp [hz, hown]
      · step_simp hp prog_eq
        by_cases hz : s.g "owner" ((s.cpu k).l "l") = 0
        · have hne : l ≠ (s.cpu k).l "l" := fun e => by rw [← e, hown] at hz; omega
          simp [hz, Store.set_def, hne, hown]
        · simp [hz, hown]
      · have hrl := ((inv_reach hr).cpu k).relL (by omega)
        have htop := ((inv_reach hr).cpu k).topOwned (Or.inl (by omega)) (by rw [← hrl.1]; exact hrl.2)
        rw [← hrl.1, (inv_reach hr).ids k] at htop
        have hne : l ≠ (s.cpu k).l "l" := fun e => by
          rw [← e] at htop; have ekh : k = h := Fin.ext (by omega); subst ekh; omega
        step_simp hp prog_eq; simp [Store.set_def, hne, hown]
    · have hch : ∀ p < 412, p ≠ 18 → p ≠ 40 → p ≠ 256 →
          (match progL.1[p]? with
          | some ins => ins.plain && ins.keepsW "owner"
          | none => false) = true := by decide +kernel
      have hc := hch (s.cpu k).pc (by omega) (by omega) (by omega) (by omega)
      cases hget : progL.1[(s.cpu k).pc]? with
      | none => rw [hget] at hc; simp at hc
      | some ins =>
        rw [hget] at hc; simp only [Bool.and_eq_true] at hc
        rw [← progL.2] at hget; rw [step_plain hget hc.1]
        exact (congrFun (exec_keepsW hc.2 s.g (s.cpu k) v) l).trans hown
  have hehh : h' = h := holder_unique hown' hown_stay
  subst hehh
  have hH : ∃ h0 : Fin n, s.g "owner" l = h0.val + 1 := ⟨h', hown⟩
  have hH' : ∃ h0 : Fin n, (step prog s k v).g "owner" l = h0.val + 1 := ⟨h', hown_stay⟩
  have hheq : Classical.choose hH = h' := holder_unique (Classical.choose_spec hH) hown
  have hheq' : Classical.choose hH' = h' := holder_unique (Classical.choose_spec hH') hown_stay
  have hI := inv_reach hr
  have hI' := inv_reach hr'
  have hK := claim_reach hn hr
  have hK' := claim_reach hn hr'
  have hL := lvl_reach hn hr
  have hL' := lvl_reach hn hr'
  by_cases h1 : hasRel s l
  · -- Phase 1: `hasRel s l`
    have hvalS : boostRk s l = PH1_BASE n + (nRel s l - 1) * (REL_TAIL n + 1) + minRelRank s l := by
      unfold boostRk; rw [dite_eq_left hH]; dsimp only; rw [ite_eq_left h1]
    by_cases h1' : hasRel (step prog s k v) l
    · have hvalS' : boostRk (step prog s k v) l =
          PH1_BASE n + (nRel (step prog s k v) l - 1) * (REL_TAIL n + 1) + minRelRank (step prog s k v) l := by
        unfold boostRk; rw [dite_eq_left hH']; dsimp only; rw [ite_eq_left h1']
      have hnle := nRel_step hr hown h382 k v
      have hpos' := (nRel_pos_iff (step prog s k v) l).2 h1'
      obtain ⟨c', hc', hrc'⟩ := minRelRank_attained hn hr' h1'
      have hmr'_le : minRelRank (step prog s k v) l ≤ REL_TAIL n := by
        rw [← hrc']; exact relBusy_rank_le hn hr' hc'
      by_cases hndrop : nRel (step prog s k v) l < nRel s l
      · have hlt : boostRk (step prog s k v) l < boostRk s l := by
          rw [hvalS', hvalS]
          have hsub : nRel (step prog s k v) l - 1 + 1 ≤ nRel s l - 1 := by omega
          have hmul : (nRel (step prog s k v) l - 1) * (REL_TAIL n + 1) + (REL_TAIL n + 1) ≤
              (nRel s l - 1) * (REL_TAIL n + 1) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hsub
          omega
        exact ⟨Nat.le_of_lt hlt, fun _ => hlt⟩
      · have hneq : nRel (step prog s k v) l = nRel s l := by omega
        have hall_stay : ∀ c : Fin n, relBusy (s.cpu c) l → relBusy ((step prog s k v).cpu c) l := by
          intro c hc
          refine Classical.byContradiction fun hno => ?_
          have hlt_sum : nRel (step prog s k v) l < nRel s l := by
            unfold nRel
            have hpoint : ∀ x : Fin n,
                (if relBusy ((step prog s k v).cpu x) l then 1 else 0) ≤ (if relBusy (s.cpu x) l then 1 else 0) := by
              intro x; split
              · rename_i h'; have h0 := relBusy_no_enter hr hown h382 k v x h'; simp [h0]
              · exact Nat.zero_le _
            have hlt_c : (if relBusy ((step prog s k v).cpu c) l then 1 else 0) <
                (if relBusy (s.cpu c) l then 1 else 0) := by simp [hno, hc]
            exact cpuSum_lt hpoint c hlt_c
          omega
        obtain ⟨c0, hc0, hrc0⟩ := minRelRank_attained hn hr h1
        have hc0' := hall_stay c0 hc0
        have hrs0 := rank_step hn hr k v DEPTH c0 (relBusy_busy hc0)
        have hmr_le : minRelRank (step prog s k v) l ≤ minRelRank s l := by
          calc minRelRank (step prog s k v) l ≤ rank DEPTH (step prog s k v) ((step prog s k v).cpu c0) :=
                minRelRank_le_of c0 hc0'
            _ ≤ rank DEPTH s (s.cpu c0) := hrs0.1
            _ = minRelRank s l := hrc0
        refine ⟨by rw [hvalS', hvalS, hneq]; omega, fun haw => ?_⟩
        unfold LAwD at haw; rw [dite_eq_left hH] at haw; dsimp only at haw; rw [ite_eq_left h1] at haw
        obtain ⟨c1, hc1, hrc1, hlaw1⟩ := haw
        have hc1' := hall_stay c1 hc1
        have hrs1 := rank_step hn hr k v DEPTH c1 (relBusy_busy hc1)
        have hmr_lt : minRelRank (step prog s k v) l < minRelRank s l := by
          calc minRelRank (step prog s k v) l ≤ rank DEPTH (step prog s k v) ((step prog s k v).cpu c1) :=
                minRelRank_le_of c1 hc1'
            _ < rank DEPTH s (s.cpu c1) := hrs1.2 hlaw1
            _ = minRelRank s l := hrc1
        rw [hvalS', hvalS, hneq]; omega
    · have hlt : boostRk (step prog s k v) l < boostRk s l := by
        have := boostRk_lt_ph1 hn hr' hl.1 hown_stay h1'; rw [hvalS]; omega
      exact ⟨Nat.le_of_lt hlt, fun _ => hlt⟩
  have h1' : ¬ hasRel (step prog s k v) l := fun ⟨c, hc⟩ => h1 ⟨c, relBusy_no_enter hr hown h382 k v c hc⟩
  by_cases h2 : hasStale s l h'
  · -- Phase 2: `hasStale s l h'`
    let c := Classical.choose h2
    have hc : staleWalk (s.cpu c) l h' := Classical.choose_spec h2
    have hvalS : boostRk s l = PH2_BASE n + rank DEPTH s (s.cpu c) := by
      unfold boostRk; rw [dite_eq_left hH]; dsimp only; rw [hheq, ite_eq_right h1, dite_eq_left h2]
    by_cases h2' : hasStale (step prog s k v) l h'
    · let c' := Classical.choose h2'
      have hc' : staleWalk ((step prog s k v).cpu c') l h' := Classical.choose_spec h2'
      have hcc : c' = c := staleWalk_unique hI hK (staleWalk_no_enter hn hr hown k v c' hc') hc
      have hcb : busyP (s.cpu c).pc := by have := hc.1; unfold pinP at this; unfold busyP; omega
      have hrs := rank_step hn hr k v DEPTH c hcb
      have hvalS' : boostRk (step prog s k v) l = PH2_BASE n + rank DEPTH (step prog s k v) ((step prog s k v).cpu c) := by
        unfold boostRk; rw [dite_eq_left hH']; dsimp only; rw [hheq', ite_eq_right h1', dite_eq_left h2']
        dsimp only [c'] at hcc; rw [hcc]
      refine ⟨by rw [hvalS', hvalS]; omega, fun haw => ?_⟩
      unfold LAwD at haw; rw [dite_eq_left hH] at haw; dsimp only at haw
      rw [hheq, ite_eq_right h1, ite_eq_left h2] at haw
      obtain ⟨c1, hc1, hlaw1⟩ := haw
      have ec1 : c1 = c := staleWalk_unique hI hK hc1 hc
      subst ec1
      have := hrs.2 hlaw1; rw [hvalS', hvalS]; omega
    · have hlt : boostRk (step prog s k v) l < boostRk s l := by
        have := boostRk_lt_ph2 hn hr' hl.1 hown_stay h1' h2'; rw [hvalS]; omega
      exact ⟨Nat.le_of_lt hlt, fun _ => hlt⟩
  have h2' : ¬ hasStale (step prog s k v) l h' := fun ⟨c, hc⟩ => h2 ⟨c, staleWalk_no_enter hn hr hown k v c hc⟩
  by_cases h3 : hasStaleInh s l h'
  · -- Phase 3: `hasStaleInh s l h'`
    obtain ⟨j, ej, hjh, hjl, htr, hwk⟩ := staleInh_tran hn hr hl.1 hown h1 h3
    have hJ : ∃ j0 : Fin n, j0.val + 1 = s.g "inh" l := ⟨j, ej⟩
    have ejeq : Classical.choose hJ = j := Fin.ext (by have := Classical.choose_spec hJ; omega)
    have hvalS : boostRk s l = PH3_BASE n + tranRk n s (s.cpu j) h' := by
      unfold boostRk; rw [dite_eq_left hH]; dsimp only
      rw [hheq, ite_eq_right h1, dite_eq_right h2, ite_eq_left h3, dite_eq_left hJ, ejeq]
    by_cases h3' : hasStaleInh (step prog s k v) l h'
    · have hinh_eq : (step prog s k v).g "inh" l = j.val + 1 := by
        rw [ej]
        by_cases hN' : 412 ≤ (s.cpu k).pc
        · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
        by_cases hwr : (s.cpu k).pc = 127 ∨ (s.cpu k).pc = 156 ∨ (s.cpu k).pc = 350
        · rcases hwr with hp | hp | hp
          · have hts := ((finv_reach hn hr).cpu k).tsX (by omega)
            have hto := ((cinv_reach hn hr).cpu k).tO (by omega)
            revert h3'; step_simp hp prog_eq; intro h3'
            by_cases e : l = (s.cpu k).l "ts"
            · exfalso
              have ho : (s.cpu k).l "o" = h'.val + 1 :=
                Classical.byContradiction fun hne => h2 ⟨k, Or.inr (by omega), by rw [← hts, e], hne⟩
              simp [hasStaleInh, Store.set_def, e, hto, ho] at h3'
            · simp [Store.set_def, e]
          · have hts := ((finv_reach hn hr).cpu k).tsX (by omega)
            have hto := ((cinv_reach hn hr).cpu k).tO (by omega)
            revert h3'; step_simp hp prog_eq; intro h3'
            by_cases e : l = (s.cpu k).l "ts"
            · exfalso
              have ho : (s.cpu k).l "o" = h'.val + 1 :=
                Classical.byContradiction fun hne => h2 ⟨k, Or.inr (by omega), by rw [← hts, e], hne⟩
              simp [hasStaleInh, Store.set_def, e, hto, ho] at h3'
            · simp [Store.set_def, e]
          · have hts := ((finv_reach hn hr).cpu k).tsRel (by omega)
            by_cases e : l = (s.cpu k).l "ts"
            · exact absurd ⟨k, Or.inr (by unfold relP; omega), by rw [← hts, e]⟩ h1
            · step_simp hp prog_eq; simp [Store.set_def, e]
        · by_cases hclr : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 143 ∨ (s.cpu k).pc = 282 ∨ (s.cpu k).pc = 405
          · rcases hclr with hp | hp | hp | hp
            · revert h3'; step_simp hp prog_eq; intro h3'
              by_cases e : l = (s.cpu k).l "ts"
              · simp [hasStaleInh, Store.set_def, e] at h3'
              · simp [Store.set_def, e]
            · revert h3'; step_simp hp prog_eq; intro h3'
              by_cases e : l = (s.cpu k).l "ts"
              · simp [hasStaleInh, Store.set_def, e] at h3'
              · simp [Store.set_def, e]
            · revert h3'; step_simp hp prog_eq; intro h3'
              by_cases e : l = (s.cpu k).l "ts"
              · simp [hasStaleInh, Store.set_def, e] at h3'
              · simp [Store.set_def, e]
            · revert h3'; step_simp hp prog_eq; intro h3'
              by_cases e : l = (s.cpu k).l "rl"
              · simp [hasStaleInh, Store.set_def, e] at h3'
              · simp [Store.set_def, e]
          · have hch : ∀ p < 412,
                ((p == 56 || p == 127 || p == 143 || p == 156 || p == 282 || p == 350 || p == 405) ||
                (match progL.1[p]? with
                | some ins => ins.plain && ins.keepsW "inh"
                | none => false)) = true := by decide +kernel
            have hc := hch (s.cpu k).pc (by omega)
            simp only [Bool.or_eq_true, beq_iff_eq] at hc
            have hc' : (match progL.1[(s.cpu k).pc]? with
                | some ins => ins.plain && ins.keepsW "inh"
                | none => false) = true := by
              rcases hc with ((((((a | a) | a) | a) | a) | a) | a) | a
              · omega
              · omega
              · omega
              · omega
              · omega
              · omega
              · omega
              · exact a
            cases hget : progL.1[(s.cpu k).pc]? with
            | none => rw [hget] at hc'; simp at hc'
            | some ins =>
              rw [hget] at hc'; simp only [Bool.and_eq_true] at hc'
              rw [← progL.2] at hget; rw [step_plain hget hc'.1]
              exact congrFun (exec_keepsW hc'.2 s.g (s.cpu k) v) l
      have hJ' : ∃ j0 : Fin n, j0.val + 1 = (step prog s k v).g "inh" l := ⟨j, hinh_eq.symm⟩
      have ejeq' : Classical.choose hJ' = j := Fin.ext (by have := Classical.choose_spec hJ'; omega)
      have hvalS' : boostRk (step prog s k v) l = PH3_BASE n + tranRk n (step prog s k v) ((step prog s k v).cpu j) h' := by
        unfold boostRk; rw [dite_eq_left hH']; dsimp only
        rw [hheq', ite_eq_right h1', dite_eq_right h2', ite_eq_left h3', dite_eq_left hJ', ejeq']
      have hts := tranRk_step hn hr hown hstH ej hjh hjl htr hwk k v hinh_eq
      refine ⟨by rw [hvalS', hvalS]; omega, fun haw => ?_⟩
      unfold LAwD at haw; rw [dite_eq_left hH] at haw; dsimp only at haw
      rw [hheq, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at haw
      obtain ⟨j1, ej1, htaw⟩ := haw
      have ej1eq : j1 = j := Fin.ext (by omega)
      subst ej1eq
      have := hts.2 htaw; rw [hvalS', hvalS]; omega
    · have hlt : boostRk (step prog s k v) l < boostRk s l := by
        have := boostRk_lt_ph3 hn hr' hown_stay h1' h2' h3'; rw [hvalS]; omega
      exact ⟨Nat.le_of_lt hlt, fun _ => hlt⟩
  have h3' : ¬ hasStaleInh (step prog s k v) l h' := fun hsi' => h3 (staleInh_no_enter hn hr h1 h2 k v hsi')
  have hms : minSleeper (step prog s k v) l ≤ minSleeper s l := minSleeper_step hn hr hl.1 h1 k v
  by_cases hB : LendBoosted s l h'
  · -- Phase 5: `LendBoosted s l h'` holds!
    have hvalS : boostRk s l = minSleeper s l * (LEND_SECTION_MAX n 1 + 2) := by
      unfold boostRk; rw [dite_eq_left hH]; dsimp only
      rw [hheq, ite_eq_right h1, dite_eq_right h2, ite_eq_right h3, ite_eq_left hB]
    have hno_aw : ¬ LAwD R T l s k := by
      intro haw
      unfold LAwD at haw; rw [dite_eq_left hH] at haw; dsimp only at haw
      rw [hheq, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right (fun hn' => hn' hB)] at haw
      subst haw
      revert h382'; step_simp h382 prog_eq; intro h382'
      simp [upd_same] at h382'
    refine ⟨?_, fun haw => absurd haw hno_aw⟩
    by_cases hB' : LendBoosted (step prog s k v) l h'
    · have hvalS' : boostRk (step prog s k v) l = minSleeper (step prog s k v) l * (LEND_SECTION_MAX n 1 + 2) := by
        unfold boostRk; rw [dite_eq_left hH']; dsimp only
        rw [hheq', ite_eq_right h1', dite_eq_right h2', ite_eq_right h3', ite_eq_left hB']
      rw [hvalS', hvalS]; exact Nat.mul_le_mul_right _ hms
    · have h5' : hasWin (step prog s k v) l := by
        rcases not_boosted_phase hn hr' hHO0' hB' with a | a | a | a
        · exact absurd a h1'
        · exact absurd a h2'
        · exact absurd a h3'
        · exact a
      have hinh_stay := inh_h_stays hn hr h382 h1 h2 hB.1 k v
      have hms_lt : minSleeper (step prog s k v) l < minSleeper s l := by
        have htep_le_ms : s.g "tepri" l ≤ minSleeper s l := by
          have htep4 : s.g "tepri" l ≤ NPRIO := by
            have := (cnt_reach hn hr).tepB l; unfold NPRIO Concurrency.Lend.NPRIO; omega
          exact ge_minSleeper s l (s.g "tepri" l) htep4 hB.2
        have hex : ∃ w : Fin n, (step prog s k v).g "on" (w.val + 1) = l ∧
            87 ≤ ((step prog s k v).cpu w).pc ∧
            (step prog s k v).g "tpri" (w.val + 1) < (step prog s k v).g "tepri" l := by
          refine Classical.byContradiction fun hno => hB' ⟨hinh_stay.1, fun w hw h87 => ?_⟩
          exact Classical.byContradiction fun hlt => hno ⟨w, hw, h87, by omega⟩
        obtain ⟨w, hw, h87, hlt⟩ := hex
        have h1'' := minSleeper_le_of (step prog s k v) l w hw h87
        omega
      have hvalS' : boostRk (step prog s k v) l =
          minSleeper (step prog s k v) l * (LEND_SECTION_MAX n 1 + 2) +
          rank DEPTH (step prog s k v) ((step prog s k v).cpu (Classical.choose h5')) + 1 := by
        unfold boostRk; rw [dite_eq_left hH']; dsimp only
        rw [hheq', ite_eq_right h1', dite_eq_right h2', ite_eq_right h3', ite_eq_right hB', dite_eq_left h5']
      have hrle := winBusy_rank_le hn hr' (fun hc => h1' ⟨_, hc⟩) (Classical.choose_spec h5')
      rw [hvalS', hvalS]
      have hmul : minSleeper (step prog s k v) l * (LEND_SECTION_MAX n 1 + 2) + (LEND_SECTION_MAX n 1 + 2) ≤
          minSleeper s l * (LEND_SECTION_MAX n 1 + 2) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hms_lt
      omega
  · -- Phase 4: `¬ LendBoosted s l h'`, so `hasWin s l` with unique `c`!
    have h5 : hasWin s l := by
      rcases not_boosted_phase hn hr hHO0 hB with a | a | a | a
      · exact absurd a h1
      · exact absurd a h2
      · exact absurd a h3
      · exact a
    let c := Classical.choose h5
    have hc : winBusy (s.cpu c) l := Classical.choose_spec h5
    have hvalS : boostRk s l = minSleeper s l * (LEND_SECTION_MAX n 1 + 2) +
        rank DEPTH s (s.cpu c) + 1 := by
      unfold boostRk; rw [dite_eq_left hH]; dsimp only
      rw [hheq, ite_eq_right h1, dite_eq_right h2, ite_eq_right h3, ite_eq_right hB, dite_eq_left h5]
    by_cases hB' : LendBoosted (step prog s k v) l h'
    · have hvalS' : boostRk (step prog s k v) l = minSleeper (step prog s k v) l * (LEND_SECTION_MAX n 1 + 2) := by
        unfold boostRk; rw [dite_eq_left hH']; dsimp only
        rw [hheq', ite_eq_right h1', dite_eq_right h2', ite_eq_right h3', ite_eq_left hB']
      have hmul := Nat.mul_le_mul_right (LEND_SECTION_MAX n 1 + 2) hms
      have hlt : boostRk (step prog s k v) l < boostRk s l := by rw [hvalS', hvalS]; omega
      exact ⟨Nat.le_of_lt hlt, fun _ => hlt⟩
    · have h5' : hasWin (step prog s k v) l := by
        rcases not_boosted_phase hn hr' hHO0' hB' with a | a | a | a
        · exact absurd a h1'
        · exact absurd a h2'
        · exact absurd a h3'
        · exact a
      let c' := Classical.choose h5'
      have hc' : winBusy ((step prog s k v).cpu c') l := Classical.choose_spec h5'
      have hcc : c' = c :=
        chain_holder_same hr (by omega) k v (winBusy_holds hI hK hL hc) (winBusy_holds hI' hK' hL' hc')
      have hvalS' : boostRk (step prog s k v) l = minSleeper (step prog s k v) l * (LEND_SECTION_MAX n 1 + 2) +
          rank DEPTH (step prog s k v) ((step prog s k v).cpu c) + 1 := by
        unfold boostRk; rw [dite_eq_left hH']; dsimp only
        rw [hheq', ite_eq_right h1', dite_eq_right h2', ite_eq_right h3', ite_eq_right hB', dite_eq_left h5']
        dsimp only [c'] at hcc; rw [hcc]
      have hcb : busyP (s.cpu c).pc := by
        have := winBusy_outer (fun hr' => h1 ⟨c, hr'⟩) hc; unfold busyP; omega
      have hrs := rank_step hn hr k v DEPTH c hcb
      have hmul := Nat.mul_le_mul_right (LEND_SECTION_MAX n 1 + 2) hms
      refine ⟨by rw [hvalS', hvalS]; omega, fun haw => ?_⟩
      unfold LAwD at haw; rw [dite_eq_left hH] at haw; dsimp only at haw
      rw [hheq, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hB] at haw
      obtain ⟨c1, hc1, hlaw1⟩ := haw
      have ec1 : c1 = c := winBusy_unique hI hK hL hc1 hc
      subst ec1
      have := hrs.2 hlaw1
      rw [hvalS', hvalS]; omega

/-- **Holder-off-CPU liveness bound (`lent_bounded`, discharging `LendingOwes.lent`)**:
from any reachable state, while `HolderOff · l` holds along a trace `σ`,
awaited steps `c` under `LAwD R T l` are at most `LEND_BOOST_MAX n + 1`. -/
theorem lent_bounded (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s) {R T l : Nat}
    {σ : Trace n} {c : Nat}
    (ha : Awaited prog (fun s => HolderOff s l) (LAwD R T l) s σ c) :
    c ≤ LEND_BOOST_MAX n + 1 := by
  by_cases hHO : HolderOff s l
  · suffices h : ∀ {s0 : Sys n} {σ0 : Trace n} {c0 : Nat},
        Reach prog (init n) s0 →
        Awaited prog (fun s => HolderOff s l) (LAwD R T l) s0 σ0 c0 →
        c0 ≤ boostRk s0 l + 1 from
      Nat.le_trans (h hr ha) (Nat.add_le_add_right (boostRk_le hn hr hHO) 1)
    intro s0 σ0 c0 hr0 ha0
    induction ha0 with
    | nil _ => exact Nat.zero_le _
    | @hit s1 k v σ1 c1 hP haw hrest ih =>
      by_cases hP' : HolderOff (step prog s1 k v) l
      · have hst := boostRk_step hn hr0 (R := R) (T := T) hP k v hP'
        have hih := ih (hr0.next k v)
        have := hst.2 haw
        omega
      · have hc0 := hrest.zero_of_done hP'
        omega
    | @miss s1 k v σ1 c1 hP hnaw hrest ih =>
      by_cases hP' : HolderOff (step prog s1 k v) l
      · have hst := boostRk_step hn hr0 (R := R) (T := T) hP k v hP'
        have hih := ih (hr0.next k v)
        have := hst.1
        omega
      · have hc0 := hrest.zero_of_done hP'
        omega
  · have := ha.zero_of_done hHO; omega

/-- **Non-vacuity (`holderOff_reached`)**: on 2 CPUs, a state with `HolderOff s 1`
(CPU 0 sleeping on lock 1 and CPU 1 holding lock 1 off-CPU at pc `382`, `RUNNABLE`)
is genuinely reachable. -/
theorem holderOff_reached :
    ∃ s : Sys 2, Reach prog (init 2) s ∧ HolderOff s 1 := by
  obtain ⟨-, -, -, hon, h382, hown, hst, -⟩ := block_reached
  exact ⟨sAsleep, sAsleep_reach, ⟨⟨by decide, by decide⟩, ⟨⟨0, by omega⟩, hon⟩,
    ⟨⟨1, by omega⟩, hown, h382, hst⟩⟩⟩

/-- info: 'Concurrency.LendLock2.LendBoosted.epri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LendBoosted.epri
/-- info: 'Concurrency.LendLock2.lent_awaited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_awaited
/-- info: 'Concurrency.LendLock2.lent_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lent_bounded
/-- info: 'Concurrency.LendLock2.holderOff_reached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms holderOff_reached

end Concurrency.LendLock2
