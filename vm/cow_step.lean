-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.cow_lem
import model.Cut

/-!
# vm/cow_step.lean

The invariant of vm/cow.lean's program (vm/cow_inv.lean) holds in
every reachable state, for any number of CPUs under every
interleaving (`inv_reach`). The step theorem is one case per
instruction, in five windows; each case is the tactic of its kind of
step (vm/cow_lem.lean) and, for the stores to an entry and to a
frame's two words, the facts that step needs. vm/cow_thm.lean has
what follows from it.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Cow
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

set_option hygiene false in
/-- A new rule for vm/cow_lem.lean's `cpu_close`, which simplified
every clause of the old state again for each clause's goal: the
clauses are cut once to those in force at the pc, before the goal
is split (model/Cut.lean, which also says why this rule is the one
used from here on, in `cw_fin` and the macros over it as well). -/
macro_rules (kind := VM.Cow.tacticCpu_close_)
  | `(tactic| cpu_close $hp:ident) => `(tactic| (
  cases hk
  cut_clauses2 [$hp:ident, holdsL, inWin, upd_apply, Store.set_def, String.reduceEq,
                Nat.reduceAdd, Nat.reduceMul, ne_eq, imp_self, forall_const,
                Nat.add_one_ne_zero, Nat.succ_ne_zero, reduceCtorEq] <;>
    first | omega | assumption | (exact choose_lt _ _ (by omega)) | (simp_all; done) | (refine ⟨?_, ?_⟩ <;> omega)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inv_step_0 (h : Inv s) (k : Fin n) (v : Nat) (hhi : (s.cpu k).pc < 36) :
    Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 36 with hp
  · omega
  · have hk := h.cpu k   -- 0
    step_simp hp progA_eq
    refine h.step_keep k _ _ rfl (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun c hck => by simp [Store.set_def, h.id_ne hck]) (fun _ _ _ => by simp [Store.set_def])
      ?_ (fun x hx => ?_) (fun x hx hl => h.free x hx (by simpa [Store.set_def] using hl))
      (fun x => by simpa [Store.set_def] using h.liveB x) (fun t => by simp [T, inWin, hp, upd_apply] at t)
    · cpu_close hp
    · simp [H, B, hp, upd_apply, Store.set_def, Ne.symm hx]
  · have hk := h.cpu k   -- 1
    step_simp hp progA_eq
    cw_mem hp
    · cpu_close hp
    · simp [H, B, hp, upd_apply, Store.set_def, Ne.symm hx]
    · exact h.free x hx (by simpa [Store.set_def] using hl)
    · simpa [Store.set_def] using h.liveB x
  · cw_local hp   -- 2
  · cw_local hp   -- 3
  · cw_local hp   -- 4
  · cw_local hp   -- 5
  · cw_local hp   -- 6
  · cw_branch hp   -- 7
  · cw_local hp   -- 8
  · cw_branch hp   -- 9
  · cw_alloc hp   -- 10
  · cw_branch hp   -- 11
  · cw_local hp   -- 12
  · cw_local hp   -- 13
  · cw_local hp   -- 14
  · cw_branch hp   -- 15
  · cw_local hp   -- 16
  · cw_local hp   -- 17
  · cw_local hp   -- 18
  · cw_local hp   -- 19
  · cw_local hp   -- 20
  · cw_acq hp   -- 21
  · cw_branch hp   -- 22
  · cw_local hp   -- 23
  · cw_local hp   -- 24
  · cw_local hp   -- 25
  · cw_local hp   -- 26
  · cw_local hp   -- 27
  · cw_branch hp   -- 28
  · have hk := h.cpu k   -- 29
    have hem := hk.empty (by omega)
    have hmp := hk.mapProt (by omega)
    cw_prm hp
    · exact absurd hem h1
    · unfold Code3; omega
  · have hk := h.cpu k   -- 30
    have hem := hk.empty (by omega)
    have hnf := hk.nFresh
    have hnn := hk.nNe (by omega)
    cw_pte hp
    · by_cases en : (s.cpu k).l "n" = x <;> simp [H, hp, upd_apply, hem, en, Ne.symm hx]
    · exact hnf ⟨by omega, hnn⟩
  · cw_local hp   -- 31
  · cw_local hp   -- 32
    simp [H, B, hp, upd_apply, hk.nGone (by omega), Ne.symm hx]
  · cw_rel hp   -- 33
  · cw_branch hp   -- 34
  · cw_local hp   -- 35
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inv_step_36 (h : Inv s) (k : Fin n) (v : Nat) (hlo : 36 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 84) :
    Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 36 .. 84 with hp
  · omega
  · cw_drop hp   -- 36
  · cw_read hp   -- 37
  · cw_branch hp   -- 38
  · cw_rest hp   -- 39
  · cw_free hp   -- 40
  · cw_local hp   -- 41
  · cw_local hp   -- 42
  · cw_local hp   -- 43
  · cw_local hp   -- 44
  · cw_branch hp   -- 45
  · cw_local hp   -- 46
  · cw_local hp   -- 47
  · cw_local hp   -- 48
  · cw_local hp   -- 49
  · cw_acq hp   -- 50
  · cw_branch hp   -- 51
  · cw_local hp   -- 52
  · cw_local hp   -- 53
  · cw_local hp   -- 54
  · cw_local hp   -- 55
  · cw_local hp   -- 56
  · cw_branch hp   -- 57
  · cw_local hp   -- 58
  · cw_local hp   -- 59
    simp [H, B, hp, upd_apply, hk.fGone hp, Ne.symm hx]
  · cw_local hp   -- 60
  · cw_local hp   -- 61
  · have hk := h.cpu k   -- 62
    have hpc := h.prmC ((s.cpu k).l "e")
    have hpr := hk.shProt (by omega)
    unfold Code3 at hpc
    step_simp hp progA_eq
    cw_split <;> cw_fin hp
  · cw_local hp   -- 63
  · cw_local hp   -- 64
  · have hk := h.cpu k   -- 65
    have hw := hk.shWord hp
    cw_prm hp
    · omega
    · rw [hw]; exact Or.inr (Or.inr rfl)
  · cw_local hp   -- 66
  · cw_local hp   -- 67
  · cw_local hp   -- 68
  · have hk := h.cpu k   -- 69
    have hsf := hk.shF (by omega)
    have hpr := hk.shProt (by omega)
    have hcd := hk.shCode (by omega) hsf.2
    have hE : inE (s.cpu k) := by unfold inE; omega
    have hlt := h.entry_lt hE
    have hlv := h.mapped_live _ (by rw [hsf.1]; exact hsf.2)
    step_simp hp progA_eq
    refine h.step_cnt k _ _ ((s.cpu k).l "f") rfl (fun c hck => h.noSens_entry hck _ hsf.2 hE hsf.1)
      (fun i hi => by simp [Store.set_def, hi]) (fun i hi => by simp [Store.set_def]) (by simp [Store.set_def])
      (fun w h1 h2 i => by simp [Store.set_def, h1])
      ?_ ?_ (fun y hy => ?_) (fun hl => by rw [hsf.1] at hlv; omega)
      (fun c hck t => by simpa [T, Store.set_def] using t)
      (fun t => by simp [T, inWin, hp, upd_apply] at t)
      (fun e he h1 h2 h3 => ?_)
    · cpu_close hp
    · simp [H, hp, upd_apply, Store.set_def]; (try omega)
    · simp [H, hp, upd_apply, Ne.symm hy]
    · by_cases ee : e = (s.cpu k).l "e"
      · subst ee; omega
      · have h4 := h.writable_single e h2 h3
        rw [h1] at h4
        rcases Nat.lt_or_gt_of_ne ee with lt | gt
        · have := countBelow_two s.g "pte" ((s.cpu k).l "f") NE _ _ lt hlt h1 hsf.1; omega
        · have := countBelow_two s.g "pte" ((s.cpu k).l "f") NE _ _ gt he hsf.1 h1; omega
  · cw_rel hp   -- 70
  · cw_branch hp   -- 71
  · have hk := h.cpu k   -- 72
    have hfn := hk.dropF (by omega)
    have hcd := hk.shCode (by omega) hfn
    step_simp hp progA_eq
    cw_mem hp
    · cpu_close hp
    · rcases hcd with e0 | e0 <;>
        by_cases e1 : (s.cpu k).l "f" = x <;> by_cases e2 : s.g "box" 0 = x <;> by_cases e3 : s.g "box" 1 = x <;>
        simp [H, B, hp, upd_apply, Store.set_def, e0, e1, e2, e3]
    · exact h.free x hx (by simpa [Store.set_def] using hl)
    · simpa [Store.set_def] using h.liveB x
  · cw_branch hp   -- 73
  · cw_drop hp   -- 74
  · cw_read hp   -- 75
  · cw_branch hp   -- 76
  · cw_rest hp   -- 77
  · cw_free hp   -- 78
  · cw_local hp   -- 79
  · cw_local hp   -- 80
  · cw_local hp   -- 81
  · cw_local hp   -- 82
  · cw_branch hp   -- 83
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inv_step_84 (h : Inv s) (k : Fin n) (v : Nat) (hlo : 84 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 116) :
    Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 84 .. 116 with hp
  · omega
  · cw_local hp   -- 84
  · have hk := h.cpu k   -- 85
    have hkr := hk.kR (by omega)
    step_simp hp progA_eq
    cw_mem hp
    · cpu_close hp
    · have hk2 : (s.cpu k).l "k" = 0 ∨ (s.cpu k).l "k" = 1 := by omega
      rcases hk2 with e0 | e0 <;> by_cases e2 : s.g "box" 0 = x <;> by_cases e3 : s.g "box" 1 = x <;>
        simp [H, B, hp, upd_apply, Store.set_def, e0, e2, e3, Ne.symm hx]
    · exact h.free x hx (by simpa [Store.set_def] using hl)
    · simpa [Store.set_def] using h.liveB x
  · cw_branch hp   -- 86
  · cw_local hp   -- 87
  · cw_local hp   -- 88
  · cw_local hp   -- 89
  · cw_local hp   -- 90
  · cw_acq hp   -- 91
  · cw_branch hp   -- 92
  · cw_local hp   -- 93
  · cw_local hp   -- 94
  · cw_local hp   -- 95
  · cw_local hp   -- 96
  · cw_local hp   -- 97
  · cw_branch hp   -- 98
  · have hk := h.cpu k   -- 99
    have hem := hk.empty (by omega)
    have hkr := hk.kR (by omega)
    cw_prm hp
    · exact absurd hem h1
    · unfold Code3; omega
  · have hk := h.cpu k   -- 100
    have hem := hk.empty (by omega)
    have hbp := hk.bxPrm hp
    have hkr := hk.kR (by omega)
    cw_pte hp
    · by_cases en : (s.cpu k).l "n" = x <;> simp [H, hp, upd_apply, hem, en, Ne.symm hx]
    · omega
  · cw_local hp   -- 101
  · cw_local hp   -- 102
    simp [H, B, hp, upd_apply, hk.nGone (by omega), Ne.symm hx]
  · cw_rel hp   -- 103
  · cw_branch hp   -- 104
  · cw_local hp   -- 105
  · cw_drop hp   -- 106
  · cw_read hp   -- 107
  · cw_branch hp   -- 108
  · cw_rest hp   -- 109
  · cw_free hp   -- 110
  · cw_local hp   -- 111
  · cw_local hp   -- 112
  · cw_local hp   -- 113
  · cw_local hp   -- 114
  · cw_branch hp   -- 115
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inv_step_116 (h : Inv s) (k : Fin n) (v : Nat) (hlo : 116 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 160) :
    Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 116 .. 160 with hp
  · omega
  · cw_local hp   -- 116
  · cw_local hp   -- 117
  · cw_local hp   -- 118
  · cw_local hp   -- 119
  · cw_local hp   -- 120
  · cw_acq hp   -- 121
  · cw_branch hp   -- 122
  · cw_local hp   -- 123
  · cw_local hp   -- 124
  · cw_local hp   -- 125
  · cw_local hp   -- 126
  · cw_local hp   -- 127
  · cw_branch hp   -- 128
    simp [H, B, hp, upd_apply, hk.g0 (by omega), Ne.symm hx]
  · cw_local hp   -- 129
  · cw_branch hp   -- 130
    simp [H, B, hp, upd_apply, hk.g0 (by omega), Ne.symm hx]
  · cw_local hp   -- 131
  · cw_local hp   -- 132
  · have hk := h.cpu k   -- 133
    have hcf := hk.cwF (by omega)
    have hcx := hk.cwX (by omega)
    have hE : inE (s.cpu k) := by unfold inE; omega
    have hpos := countBelow_pos s.g "pte" ((s.cpu k).l "f") NE _ (h.entry_lt hE) (by rw [hcx.1, hcf.1])
    have hs1 := hk.so1 hp
    have hC := h.cnt _ hcf.2
    have hB := h.liveB ((s.cpu k).l "f")
    step_simp hp progA_eq
    cw_fin hp
  · cw_branch hp   -- 134
  · cw_local hp   -- 135
  · have hk := h.cpu k   -- 136
    have hcf := hk.cwF (by omega)
    have hcx := hk.cwX (by omega)
    have hs3 := hk.so3 (by omega)
    cw_prm hp
    · rw [hcx.1, ← hcf.1]; exact hs3
    · rw [hk.cwW1 hp]; exact Or.inr (Or.inl rfl)
  · cw_local hp   -- 137
    simp [H, B, hp, upd_apply, hk.g0 (by omega), Ne.symm hx]
  · cw_local hp   -- 138
  · cw_branch hp   -- 139
  · cw_alloc hp   -- 140
  · cw_branch hp   -- 141
  · cw_local hp   -- 142
  · cw_local hp   -- 143
  · cw_local hp   -- 144
  · cw_branch hp   -- 145
    simp [H, B, hp, upd_apply, hk.g0 (by omega), hc, Ne.symm hx]
  · cw_local hp   -- 146
  · have hk := h.cpu k   -- 147
    have hcf := hk.cwF (by omega)
    have hcx := hk.cwX (by omega)
    cw_pte hp
    · have e1 : s.g "pte" ((s.cpu k).l "e") = (s.cpu k).l "f" := by rw [hcx.1, hcf.1]
      by_cases en : (s.cpu k).l "n" = x <;> by_cases ef : (s.cpu k).l "f" = x <;>
        simp [H, hp, upd_apply, e1, en, ef, hx, Ne.symm hx]
    · exact absurd rfl h1
  · cw_local hp   -- 148
  · cw_local hp   -- 149
  · cw_local hp   -- 150
  · have hk := h.cpu k   -- 151
    have hem := hk.empty (by omega)
    cw_prm hp
    · exact absurd hem h1
    · exact Or.inr (Or.inl rfl)
  · have hk := h.cpu k   -- 152
    have hem := hk.empty (by omega)
    have hwd := hk.cwWord (by omega)
    have hnf := hk.nFresh
    cw_pte hp
    · by_cases en : (s.cpu k).l "n" = x <;> by_cases ef : (s.cpu k).l "f" = x <;>
        simp [H, hp, upd_apply, hem, hwd, en, ef, Ne.symm hx]
    · rw [hwd] at h1 ⊢; exact hnf ⟨by omega, h1⟩
  · cw_local hp   -- 153
  · cw_local hp   -- 154
  · cw_local hp   -- 155
  · cw_local hp   -- 156
  · cw_rel hp   -- 157
  · cw_branch hp   -- 158
  · cw_local hp   -- 159
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem inv_step_160 (h : Inv s) (k : Fin n) (v : Nat) (hlo : 160 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 196) :
    Inv (step progA s k v) := by
  pc_cases (s.cpu k).pc : 160 .. 196 with hp
  · omega
  · cw_drop hp   -- 160
  · cw_read hp   -- 161
  · cw_branch hp   -- 162
  · cw_rest hp   -- 163
  · cw_free hp   -- 164
  · cw_local hp   -- 165
  · cw_local hp   -- 166
  · cw_local hp   -- 167
  · cw_local hp   -- 168
  · cw_local hp   -- 169
  · cw_local hp   -- 170
  · cw_local hp   -- 171
  · cw_acq hp   -- 172
  · cw_branch hp   -- 173
  · cw_local hp   -- 174
  · cw_local hp   -- 175
  · cw_local hp   -- 176
  · cw_local hp   -- 177
  · cw_local hp   -- 178
  · cw_branch hp   -- 179
  · cw_local hp   -- 180
  · have hk := h.cpu k   -- 181
    have hux := hk.unX (by omega)
    have huf := hk.unF hp
    cw_pte hp
    · have e1 : s.g "pte" ((s.cpu k).l "e") = (s.cpu k).l "f" := by rw [hux.1, huf]
      by_cases ef : (s.cpu k).l "f" = x <;> simp [H, hp, upd_apply, e1, ef, hx, Ne.symm hx]
    · exact absurd rfl h1
  · cw_local hp   -- 182
  · cw_local hp   -- 183
  · cw_local hp   -- 184
  · cw_local hp   -- 185
  · cw_rel hp   -- 186
  · cw_branch hp   -- 187
  · cw_drop hp   -- 188
  · cw_read hp   -- 189
  · cw_branch hp   -- 190
  · cw_rest hp   -- 191
  · cw_free hp   -- 192
  · cw_local hp   -- 193
  · cw_local hp   -- 194
  · cw_local hp   -- 195
  · omega

set_option maxRecDepth 100000 in
theorem inv_step (h : Inv s) (k : Fin n) (v : Nat) : Inv (step progA s k v) := by
  have hpm := (h.cpu k).pcMax
  by_cases h1 : (s.cpu k).pc < 36
  · exact inv_step_0 h k v h1
  by_cases h2 : (s.cpu k).pc < 84
  · exact inv_step_36 h k v (by omega) h2
  by_cases h3 : (s.cpu k).pc < 116
  · exact inv_step_84 h k v (by omega) h3
  by_cases h4 : (s.cpu k).pc < 160
  · exact inv_step_116 h k v (by omega) h4
  by_cases h5 : (s.cpu k).pc < 196
  · exact inv_step_160 h k v (by omega) h5
  · step_halted progA progA_eq h (s.cpu k).pc

theorem inv_reach (h : Reach progA (init n) s) : Inv s :=
  Model.Reach.inv inv_init (fun _ k v hs => inv_step hs k v) h

end VM.Cow
