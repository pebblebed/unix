-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_pass_rank

/-!
# time/callout_pass_own.lean

The pass's CPU's own steps (PLAN.md, t1): what it knows beside the
invariant is kept (`own_aux`), and its rank falls (`own_rank`), one
case a pc of `callout_run_due` (15 to 84) but the ticket and the
spin (21 to 26), which time/callout_pass_thm.lean joins to the lock's
wait.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

set_option hygiene false in
/-- One step of the pass's CPU: each fact of `PassAux` at the new pc,
from the old ones at the old pc and the step's own facts; `ls` are
the facts that decide the step's branch. -/
syntax "oa " ident (" with " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| oa $hp:ident) => `(tactic| oa $hp:ident with [])
  | `(tactic| oa $hp:ident with [$ls,*]) =>
    `(tactic| (step_simp $hp prog_eq with [progL]
               obtain ⟨a1, a2, a3, a3', a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := ha
               refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                 simp [$hp:ident, upd_apply, Store.set_def, NEVER, $ls,*] at * <;>
                 first | omega | simp_all | (intros; simp_all) | (intros; omega)))

set_option maxHeartbeats 4000000 in
/-- **What the pass's CPU knows is kept by its own steps.** -/
theorem own_aux (k : Fin n) (v : Nat) (hP : inPass (s.cpu k)) (ha : PassAux s.g (s.cpu k))
    (hme : (16 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 83) → (s.cpu k).l "me" = (s.cpu k).id)
    (hn38 : (s.cpu k).pc = 38 → (s.cpu k).l "now" = s.g "ticks" (s.cpu k).id)
    (hm70 : (s.cpu k).pc = 70 → (s.cpu k).l "mn" = s.g "cmin" (s.cpu k).id)
    (hd01 : (34 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 78) → (s.cpu k).l "due" = 0 ∨ (s.cpu k).l "due" = 1)
    (hdN : (66 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 74) → (s.cpu k).l "due" = 0) :
    PassAux (step prog s k v).g ((step prog s k v).cpu k) := by
  unfold inPass at hP
  pc_cases (s.cpu k).pc : 15 .. 85 with hp
  · omega
  · oa hp   -- 15
  · oa hp   -- 16
  · oa hp   -- 17
  · by_cases hc0 : (s.cpu k).l "more" = 1   -- 18
    · oa hp with [hc0]
    · oa hp with [hc0]
  · oa hp   -- 19
  · oa hp   -- 20
  · oa hp   -- 21
  · oa hp   -- 22
  · by_cases hc0 : (s.cpu k).l "sv" = (s.cpu k).l "tk"   -- 23
    · oa hp with [hc0]
    · oa hp with [hc0]
  · oa hp   -- 24
  · oa hp   -- 25
  · oa hp   -- 26
  · by_cases hc0 : (s.cpu k).l "st" = 0   -- 27
    · oa hp with [hc0]
    · oa hp with [hc0]
  · oa hp   -- 28
  · oa hp   -- 29
  · oa hp   -- 30
  · oa hp   -- 31
  · oa hp   -- 32
  · oa hp   -- 33
  · oa hp   -- 34
  · by_cases hc0 : (s.cpu k).l "cu" = 0   -- 35
    · oa hp with [hc0]
    · by_cases hc1 : (s.cpu k).l "due" = 0
      · by_cases hc2 : (s.cpu k).l "n" < 16
        · oa hp with [hc0, hc1, hc2]
        · oa hp with [hc0, hc1, hc2]
      · oa hp with [hc0, hc1]
  · oa hp   -- 36
  · oa hp   -- 37
  · by_cases hc0 : (s.cpu k).l "now" < (s.cpu k).l "rd"   -- 38
    · have hc1 : s.g "ticks" (s.cpu k).id < (s.cpu k).l "rd" := hn38 hp ▸ hc0
      oa hp with [hc0, hc1]
    · have hc1 : ¬ s.g "ticks" (s.cpu k).id < (s.cpu k).l "rd" := hn38 hp ▸ hc0
      oa hp with [hc0, hc1]
  · oa hp   -- 39
  · by_cases hc0 : (s.cpu k).l "rd" < (s.cpu k).l "mn"   -- 40
    · oa hp with [hc0]
    · oa hp with [hc0]
  · oa hp   -- 41
  · oa hp   -- 42
  · oa hp   -- 43
  · oa hp   -- 44
  · oa hp   -- 45
  · oa hp   -- 46
  · oa hp   -- 47
  · by_cases hc0 : (s.cpu k).l "due" = 1   -- 48
    · oa hp with [hc0]
    · oa hp with [hc0]
  · oa hp   -- 49
  · oa hp   -- 50
  · oa hp   -- 51
  · oa hp   -- 52
  · by_cases hc0 : (s.cpu k).l "pv" = 0   -- 53
    · oa hp with [hc0]
    · oa hp with [hc0]
  · oa hp   -- 54
  · oa hp   -- 55
  · oa hp   -- 56
  · by_cases hc0 : (s.cpu k).l "nx" = 0   -- 57
    · oa hp with [hc0]
    · oa hp with [hc0]
  · oa hp   -- 58
  · oa hp   -- 59
  · oa hp   -- 60
  · oa hp   -- 61
  · oa hp   -- 62
  · oa hp   -- 63
  · oa hp   -- 64
  · oa hp   -- 65
  · oa hp   -- 66
  · by_cases hc0 : (s.cpu k).l "cu" = 0   -- 67
    · oa hp with [hc0]
    · oa hp with [hc0]
  · oa hp   -- 68
  · oa hp   -- 69
  · by_cases hc0 : (s.cpu k).l "now" < (s.cpu k).l "mn"   -- 70
    · oa hp with [hc0]
    · exfalso
      have := ha.hint (Or.inl ⟨ha.st1 (by omega), by omega, by omega⟩)
      have := ha.now70 (by omega)
      have := hc0
      have := hm70 hp
      omega
  · oa hp   -- 71
  · oa hp   -- 72
  · exact absurd hp ha.not73   -- 73
  · oa hp   -- 74
  · oa hp   -- 75
  · oa hp   -- 76
  · oa hp   -- 77
  · by_cases hc0 : (s.cpu k).l "due" = 1   -- 78
    · oa hp with [hc0]
    · oa hp with [hc0]
  · oa hp   -- 79
  · oa hp   -- 80
  · oa hp   -- 81
  · oa hp   -- 82
  · oa hp   -- 83
  · oa hp   -- 84
  · omega

set_option hygiene false in
/-- One step of the pass's CPU: its rank falls; `ls` are the facts
that decide the step's branch and relate the places in the list. -/
syntax "orx " ident (" with " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| orx $hp:ident) => `(tactic| orx $hp:ident with [])
  | `(tactic| orx $hp:ident with [$ls,*]) =>
    `(tactic| (step_simp $hp prog_eq with [progL]
               simp [prk, rH, rC, rS, cz, bR, wk, t1, t0, eR_succ, eR_zero, secE_eq, $hp:ident,
                 upd_apply, Store.set_def, hid, $ls,*] <;>
               (repeat' split) <;> omega))

set_option maxHeartbeats 4000000 in
/-- **The pass's rank falls at every step of its own CPU** outside the
ticket and the spin, the list as it was (the two unlinks are
`own_rank_unlink`'s). -/
theorem own_rank {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (v : Nat) (hP : inPass (s.cpu k))
    (ha : PassAux s.g (s.cpu k)) (hnw : ¬ (21 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 26))
    (h54 : (s.cpu k).pc ≠ 54 ∧ (s.cpu k).pc ≠ 56) (hP' : inPass ((step prog s k v).cpu k)) :
    prk n (Q k.val) (step prog s k v).g ((step prog s k v).cpu k) < prk n (Q k.val) s.g (s.cpu k) := by
  have hc := h.cpu k
  have hid : (s.cpu k).id = k.val := h.ids k
  unfold inPass at hP
  pc_cases (s.cpu k).pc : 15 .. 85 with hp
  · omega
  · orx hp   -- 15
  · orx hp   -- 16
  · have hst := ha.st0 (Or.inl hp)   -- 17
    orx hp with [hst]
  · have hm := ha.more (by omega)   -- 18
    by_cases hc0 : (s.cpu k).l "more" = 1
    · have hme := hc.me (by omega)
      orx hp with [hc0, hme]
    · have hm0 : (s.cpu k).l "more" = 0 := by omega
      orx hp with [hc0, hm0]
  · have hme := hc.me (by omega)   -- 19
    orx hp with [hme]
  · have hme := hc.me (by omega)   -- 20
    orx hp with [hme]
  · omega   -- 21
  · omega
  · omega
  · omega
  · omega
  · omega   -- 26
  · have hme := hc.me (by omega)   -- 27
    by_cases hc0 : (s.cpu k).l "st" = 0
    · orx hp with [hc0, hme]
    · orx hp with [hc0, hme]
  · have hme := hc.me (by omega)   -- 28
    have hf := fore_head h k.val
    orx hp with [hme, hf]
  · have hme := hc.me (by omega)   -- 29
    orx hp with [hme]
  · orx hp   -- 30
  · orx hp   -- 31
  · have hme := hc.me (by omega)   -- 32
    orx hp with [hme]
  · orx hp   -- 33
  · orx hp   -- 34
  · have hd := hc.due01 (by omega)   -- 35
    by_cases hc0 : (s.cpu k).l "cu" = 0
    · have hf := fore_zero h k.val
      by_cases hc1 : (s.cpu k).l "due" = 0
      · orx hp with [hc0, hc1, hf]
      · have hc2 : (s.cpu k).l "due" = 1 := by omega
        orx hp with [hc0, hc2, hf]
    · by_cases hc1 : (s.cpu k).l "due" = 0
      · by_cases hc2 : (s.cpu k).l "n" < 16
        · orx hp with [hc0, hc1, hc2]
        · orx hp with [hc0, hc1, hc2]
      · have hc2 : (s.cpu k).l "due" = 1 := by omega
        orx hp with [hc0, hc2]
  · orx hp   -- 36
  · orx hp   -- 37
  · by_cases hc0 : (s.cpu k).l "now" < (s.cpu k).l "rd"   -- 38
    · orx hp with [hc0]
    · orx hp with [hc0]
  · orx hp   -- 39
  · by_cases hc0 : (s.cpu k).l "rd" < (s.cpu k).l "mn"   -- 40
    · orx hp with [hc0]
    · orx hp with [hc0]
  · orx hp   -- 41
  · orx hp   -- 42
  · obtain ⟨A, B, hcut, -⟩ := hc.scan (Or.inr (Or.inl ⟨by omega, by omega⟩))   -- 43
    have hf := fore_succ h (hid ▸ hcut) (hc.cuNZ (Or.inl ⟨by omega, by omega⟩))
    orx hp with [hf]
  · orx hp   -- 44
  · have hd := hc.due0 (Or.inr ⟨by omega, by omega⟩)   -- 45
    orx hp with [hd]
  · orx hp   -- 46
  · by_cases hc0 : (s.cpu k).l "due" = 1   -- 47
    · orx hp with [hc0]
    · orx hp with [hc0]
  · by_cases hc0 : (s.cpu k).l "due" = 1   -- 48
    · orx hp with [hc0]
    · orx hp with [hc0]
  · have hd := hc.dueP (by omega)   -- 49
    orx hp with [hd]
  · have hd := hc.dueP (by omega)   -- 50
    orx hp with [hd]
  · have hd := hc.dueP (by omega)   -- 51
    orx hp with [hd]
  · have hd := hc.dueP (by omega)   -- 52
    have hme := hc.me (by omega)
    obtain ⟨A, B, hcut, -⟩ := hc.scan (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hrc := hc.rcCu (by omega)
    have hcu : (s.cpu k).l "cu" ≠ 0 := by
      rw [← hrc]; exact (h.chain _).mem_ne_zero (hc.rcOn (by omega))
    have hf := fore_succ h (hid ▸ hcut) hcu
    have hnx := hc.pNx (by omega)
    rw [hrc] at hnx
    orx hp with [hd, hme, hf, hnx]
  · by_cases hc0 : (s.cpu k).l "pv" = 0   -- 53
    · orx hp with [hc0]
    · orx hp with [hc0]
  · omega   -- 54
  · orx hp   -- 55
  · omega   -- 56
  · by_cases hc0 : (s.cpu k).l "nx" = 0   -- 57
    · orx hp with [hc0]
    · orx hp with [hc0]
  · orx hp   -- 58
  · orx hp   -- 59
  · orx hp   -- 60
  · have hme := hc.me (by omega)   -- 61
    orx hp with [hme]
  · orx hp   -- 62
  · orx hp   -- 63
  · orx hp   -- 64
  · have hm := ha.more (by omega)   -- 65
    have hd := hc.dueP (by omega)
    have hm1 : (s.cpu k).l "more" = 1 := by omega
    orx hp with [hm1, hd]
  · have hme := hc.me (by omega)   -- 66
    orx hp with [hme]
  · have hm := ha.more (by omega)   -- 67
    have hd := hc.dueN (by omega)
    have hm1 : (s.cpu k).l "more" = 1 := by omega
    by_cases hc0 : (s.cpu k).l "cu" = 0
    · orx hp with [hc0, hm1, hd]
    · orx hp with [hc0, hm1, hd]
  · orx hp   -- 68
  · orx hp   -- 69
  · by_cases hc0 : (s.cpu k).l "now" < (s.cpu k).l "mn"   -- 70
    · orx hp with [hc0]
    · exfalso
      have := ha.hint (Or.inl ⟨ha.st1 (by omega), by omega, by omega⟩)
      have := ha.now70 (by omega)
      have := hc.eMn (Or.inr hp)
      rw [hid] at *
      omega
  · orx hp   -- 71
  · have hm := ha.m74 (Or.inl hp)   -- 72
    orx hp with [hm]
  · exact absurd hp ha.not73   -- 73
  · have hm := ha.m74 (Or.inr (Or.inl hp))   -- 74
    orx hp with [hm]
  · have hm := ha.more (by omega)   -- 75
    have hd := hc.due01 (by omega)
    by_cases hc0 : (s.cpu k).l "more" = 0
    · orx hp with [hc0]
    · have hm1 : (s.cpu k).l "more" = 1 := by omega
      by_cases hc1 : (s.cpu k).l "due" = 1
      · orx hp with [hm1, hc1]
      · orx hp with [hm1, hc1]
  · have hm := ha.more (by omega)   -- 76
    by_cases hc0 : (s.cpu k).l "more" = 0
    · orx hp with [hc0]
    · have hm1 : (s.cpu k).l "more" = 1 := by omega
      by_cases hc1 : (s.cpu k).l "due" = 1
      · orx hp with [hm1, hc1]
      · orx hp with [hm1, hc1]
  · have hm := ha.more (by omega)   -- 77
    by_cases hc0 : (s.cpu k).l "more" = 0
    · orx hp with [hc0]
    · have hm1 : (s.cpu k).l "more" = 1 := by omega
      by_cases hc1 : (s.cpu k).l "due" = 1
      · orx hp with [hm1, hc1]
      · orx hp with [hm1, hc1]
  · have hm := ha.more (by omega)   -- 78
    by_cases hc0 : (s.cpu k).l "more" = 0
    · have hd : (s.cpu k).l "due" = 0 := by omega
      orx hp with [hc0, hd]
    · have hm1 : (s.cpu k).l "more" = 1 := by omega
      by_cases hc1 : (s.cpu k).l "due" = 1
      · orx hp with [hm1, hc1]
      · orx hp with [hm1, hc1]
  · have hm := ha.more (by omega)   -- 79
    have hd := ha.dueF (by omega)
    have hm1 : (s.cpu k).l "more" = 1 := by omega
    orx hp with [hm1, hd]
  · have hm := ha.more (by omega)   -- 80
    have hd := ha.dueF (by omega)
    have hm1 : (s.cpu k).l "more" = 1 := by omega
    have hme := hc.me (by omega)
    orx hp with [hm1, hd, hme]
  · have hm := ha.more (by omega)   -- 81
    have hd := ha.dueF (by omega)
    have hm1 : (s.cpu k).l "more" = 1 := by omega
    orx hp with [hm1, hd]
  · have hm := ha.more (by omega)   -- 82
    have hd := ha.dueF (by omega)
    have hm1 : (s.cpu k).l "more" = 1 := by omega
    orx hp with [hm1, hd]
  · have hm := ha.more (by omega)   -- 83
    have hd := ha.due83 hp
    by_cases hc0 : (s.cpu k).l "more" = 0
    · orx hp with [hc0]
    · have hm1 : (s.cpu k).l "more" = 1 := by omega
      have hst := ha.st1 (by omega)
      by_cases hc1 : (s.cpu k).l "due" = 1
      · orx hp with [hm1, hc1, hst]
      · orx hp with [hm1, hc1, hst]
  · exfalso   -- 84
    have : ((step prog s k v).cpu k).pc = 171 := by
      step_simp hp prog_eq with [progL]; simp
    unfold inPass at hP'; omega
  · omega

end Time.Callout
