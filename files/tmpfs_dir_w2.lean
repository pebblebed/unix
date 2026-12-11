-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir_inv

/-!
# files/tmpfs_dir_w2.lean

The step theorem of files/tmpfs_dir.lean's program, instructions 100
to 199: `Inv` (files/tmpfs_dir_inv.lean) is kept by each of them, of
any CPU. Written by files/tmpfs_dir_mkstep.py: a case an instruction,
by the macro of the instruction's kind, and by hand (the script's
CUSTOM, files/tmpfs_dir_custom.py) where a word of a directory, of a
record, of a link count, of a state or of a parent word is written or
a fact of a list is first had. files/tmpfs_dir_step.lean joins the
windows.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.TmpfsDir
open Model

variable {n : Nat}


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_100 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 100 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 120) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 100 .. 120 with hp
  · omega
  · mloc hp      -- 100
  · mloc hp      -- 101
  · mlocw hp (exact Or.inl ⟨c_in0, Scan.start hL _⟩)      -- 102
  · mbrw hp (first
      | (rcases q_inS with ⟨hx, hs⟩ | hf
         · exact ⟨hx, hs, hc.1⟩
         · exact absurd hc.2 hf.2.2.2)
      | (rcases q_inS with ⟨hx, hs⟩ | hf
         · have hz : (s.cpu k).l "cur" = 0 := Classical.byContradiction (fun e => hc e hx)
           rw [hz] at hs
           exact Or.inr ⟨hx, hs.done⟩
         · exact Or.inl hf))      -- 103
  · mloc hp      -- 104
  · mbr hp      -- 105
  · mloc hp      -- 106
  · mloc hp      -- 107
  · mloc hp      -- 108
  · mbrw hp (exact ⟨q_inC.1, q_inC.2.1.mem q_inC.2.2⟩)      -- 109
  · mlocw hp (exact Found.of hL q_inX.2 c_inY)      -- 110
  · mloc hp      -- 111
  · mloc hp      -- 112
  · mlocw hp (exact Or.inl ⟨q_inC.1, q_inC.2.1.next q_inC.2.2 c_inN⟩)      -- 113
  · mloc hp      -- 114
  · mbrw hp (first
      | (rcases q_inR with hf | hfr
         · exact absurd hc hf.2.2.2
         · exact hfr)
      | (intro hne; rcases q_inR with hf | hfr
         · exact hf
         · exact absurd hfr.1 hne))      -- 115
  · mloc hp      -- 116
  · mbr hp      -- 117
  · mloc hp      -- 118
  · mbr hp      -- 119
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_120 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 120 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 140) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 120 .. 140 with hp
  · omega
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
    have he1 := (h.cpu k).eb (by omega)
    have heL : ∀ d, (s.cpu k).l "e" ∉ L d := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)
    obtain ⟨hT', hfr⟩ := hT.off "ename" ((s.cpu k).l "e") ((s.cpu k).l "nm") (fun _ => heL) (by decide) (by decide)
    refine Inv.dirw h k _ "ename" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 120
  · mloc hp      -- 121
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    obtain ⟨hT', hfr⟩ := hT.off "dnextc" ((s.cpu k).l "d") ((s.cpu k).l "c" + 1) (fun hw => absurd hw (by decide)) (by decide) (by decide)
    refine Inv.dirw h k _ "dnextc" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 122
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    obtain ⟨hT', hfr⟩ := hT.off "ecookie" ((s.cpu k).l "e") ((s.cpu k).l "c") (fun hw => absurd hw (by decide)) (by decide) (by decide)
    refine Inv.dirw h k _ "ecookie" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 123
  · mloc hp      -- 124
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    obtain ⟨hT', hfr⟩ := hT.off "nlink" ((s.cpu k).l "x") ((s.cpu k).l "nl" + 1) (fun hw => absurd hw (by decide)) (by decide) (by decide)
    refine Inv.dirw h k _ "nlink" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      have c1 := (h.cpu k).inNl (by omega)
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 125
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
    have he1 := (h.cpu k).eb (by omega)
    have hx3 := (h.cpu k).xb (by omega)
    have heL : ∀ d, (s.cpu k).l "e" ∉ L d := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)
    have hb : blank (s.cpu k) := ⟨by rw [hhas]; omega, by omega, by omega, by omega⟩
    have he0 := (h.cpu k).blankW hb
    rw [hhas] at he0
    obtain ⟨hT', hfr⟩ := hT.off "enode" ((s.cpu k).l "e") ((s.cpu k).l "x") (fun _ => heL) (by decide) (by decide)
    refine Inv.dirw h k _ "enode" _ _ (by simp) rfl (by simp [heldP, hp])
      (fun _ => ⟨hhas.symm, by rw [hhas]; omega, hx3.2⟩)
      ?_ ?_ ?_ (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      have cs := countBelow_set s.g "enode" x ((s.cpu k).l "e") ((s.cpu k).l "x") 4 (by omega)
      rw [he0] at cs
      have hx0 : ¬ 0 = x := by omega
      by_cases hX : (s.cpu k).l "x" = x <;> simp only [hX, hx0, ite_true, ite_false, Nat.add_zero] at cs <;> hvq hp
    · intro x hx
      have cs := countBelow_set s.g "enode" x ((s.cpu k).l "e") ((s.cpu k).l "x") 4 (by omega)
      rw [he0] at cs
      have hx0 : ¬ 0 = x := by omega
      by_cases hX : (s.cpu k).l "x" = x <;> simp only [hX, hx0, ite_true, ite_false, Nat.add_zero] at cs <;> hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 126
  · mloc hp      -- 127
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
    have he1 := (h.cpu k).eb (by omega)
    have heL : ∀ d, (s.cpu k).l "e" ∉ L d := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)
    obtain ⟨hT', hfr⟩ := hT.off "enext" ((s.cpu k).l "e") ((s.cpu k).l "nx") (fun _ => heL) (by decide) (by decide)
    refine Inv.dirw h k _ "enext" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 128
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
    have he1 := (h.cpu k).eb (by omega)
    have heL : ∀ d, (s.cpu k).l "e" ∉ L d := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)
    have hinL := (h.cpu k).inL hp
    have hinE := (h.cpu k).inE (by omega)
    have hinM := (h.cpu k).inM (by omega)
    have hxv := (h.cpu k).xv (by omega)
    have hvn := (h.cpu k).hvnz (by omega)
    have hlv := (h.cpu k).inLv (by omega)
    have hst := ((h.cpu k).hasS (by rw [hhas]; omega)).1
    rw [hhas] at hst
    have hA := ((hC k).inA (by omega)).2
    have hT' := hT.push (e := (s.cpu k).l "e") (nm := (s.cpu k).l "nm") (by omega) he1.2 heL hinL
      (by rw [hinE, hxv]; exact hvn) hst hinM hA hlv
    refine Inv.dirw h k _ "dhead" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨_, hT', ?_, fun c hck hne d hm => ?_⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · exact CurOK.at130 rfl ⟨by simp [upd_apply], by simpa [Store.set_def, upd_apply] using hinM,
        by simpa [Store.set_def, upd_apply] using hinE⟩
    · simp only [upd_apply] at hm
      split at hm
      · rcases List.mem_cons.1 hm with e | hm
        · exact h.ox c k hck hne (by rw [hhas]; exact e)
        · exact (hC c).hasL hne _ hm
      · exact (hC c).hasL hne _ hm      -- 129
  · mbr hp      -- 130
  · mloc hp      -- 131
  · mbrc hp (exact h.k0 _ c_xb.1 (by omega)); skip      -- 132
  · mloc hp      -- 133
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    obtain ⟨hT', hfr⟩ := hT.off "nlink" ((s.cpu k).l "x") ((s.cpu k).l "c" + 1) (fun hw => absurd hw (by decide)) (by decide) (by decide)
    refine Inv.dirw h k _ "nlink" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      have c1 := (h.cpu k).cx (by omega)
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 134
  · step_simp hp prog_eq
    have hx3 := (h.cpu k).xb (by omega)
    refine Inv.dstw h k _ "dstate" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_ (by ehas hp) ?_ ?_ (by omega) ?_ ?_
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro X hX
      have hfr := (h.cpu k).fr (by omega)
      have hs0 := (h.cpu k).s0 (by omega)
      have e1 := subs_set_dstate s.g X ((s.cpu k).l "x") 1 4 (by omega)
      have hp0 : ¬ (s.g "parent" ((s.cpu k).l "x") = X) := by rw [hfr.1]; omega
      simp only [hp0, false_and, ite_false, Nat.add_zero] at e1
      rw [e1, live_set]
      by_cases hxX : X = (s.cpu k).l "x"
      · subst hxX; simp [live, hs0, heldN, hp, upd_apply]
      · have hxX' : ¬ ((s.cpu k).l "x" = X) := fun e => hxX e.symm
        simp [hxX, hxX', heldN, hp, upd_apply]
    · exact h.k0.set_dstate _ _ (fun e => absurd e (by decide))
    · exact h.rk.congr (fun i => by simp [Store.set_def])
    · exact fun _ hu => absurd rfl hu
    · ecur0 hp      -- 135
  · mloc hp      -- 136
  · mloc hp      -- 137
  · step_simp hp prog_eq
    obtain ⟨L, hT, hC⟩ := h.lst
    obtain ⟨hT', hfr⟩ := hT.off "nlink" ((s.cpu k).l "d") ((s.cpu k).l "c" + 1) (fun hw => absurd hw (by decide)) (by decide) (by decide)
    refine Inv.dirw h k _ "nlink" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hT', ?_, fun c _ => (hC c).hasL⟩
    · (ecl hp) <;> (split <;> simp_all <;> omega)
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      have c1 := (h.cpu k).inC3 hp
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 138
  · step_simp hp prog_eq
    have hx3 := (h.cpu k).xb (by omega)
    refine Inv.dstw h k _ "parent" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_ (by ehas hp) ?_ ?_ (by omega) ?_ ?_
    · ecl hp
    · intro X hX
      have hfr := (h.cpu k).fr (by omega)
      have cs := countBelow_set s.g "parent" X ((s.cpu k).l "x") ((s.cpu k).l "d") 4 (by omega)
      rw [hfr.1] at cs
      have hX0 : ¬ 0 = X := by omega
      by_cases hdX : ((s.cpu k).l "d") = X <;> simp only [hdX, hX0, ite_true, ite_false, Nat.add_zero] at cs <;> hvq hp
    · intro X hX
      have hfr := (h.cpu k).fr (by omega)
      have hs1 := (h.cpu k).s1 (by omega)
      have e1 := subs_set_parent s.g X ((s.cpu k).l "x") ((s.cpu k).l "d") 4 (by omega)
      rw [hfr.1, hs1] at e1
      have hX0 : ¬ 0 = X := by omega
      rw [live_set_other _ _ (by decide)]
      by_cases hdX : ((s.cpu k).l "d") = X <;>
        simp only [hdX, hX0, ite_true, ite_false, Nat.add_zero, and_true, false_and, true_and] at e1 <;> hcore hp
    · have hs1 := (h.cpu k).s1 (by omega)
      exact h.k0.set_parent _ _ (by rw [hs1]; decide) (Or.inr (by rw [(h.cpu k).inLv (by omega)]; decide))
    · exact h.rk.set_parent _ _ ((h.cpu k).fr (by omega)).2
    · exact fun e => absurd e (by decide)
    · ecur0 hp      -- 139
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_140 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 140 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 160) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 140 .. 160 with hp
  · omega
  · mloc hp      -- 140
  · mloc hp      -- 141
  · mloc hp      -- 142
  · mloc hp      -- 143
  · mloc hp      -- 144
  · mloc hp      -- 145
  · mloc hp      -- 146
  · mrel hp skip      -- 147
  · mbr hp      -- 148
  · step_simp hp prog_eq
    have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hasC, hp]
    have hnz : has (s.cpu k) ≠ 0 := by rw [hhas]; have := (h.cpu k).eb (by omega); omega
    have hb : blank (s.cpu k) := ⟨hnz, by omega, by omega, by omega⟩
    have he0 := (h.cpu k).blankW hb
    rw [hhas] at he0
    refine Inv.esw h k _ _ _ rfl (Or.inr ⟨hhas.symm, hnz⟩) ?_ (fun _ => he0) ?_ ?_ (h.ox_mono k _ (by ehas hp)) ?_
    · ecl hp
    · intro x hx
      hvq hp
    · intro x hx
      hcore hp
    · ecur0 hp      -- 149
  · mloc hp      -- 150
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "x2") :=
      h.held_pos k (by have := (h.cpu k).x2nz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x2") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 151
  · mbr hp      -- 152
  · mloc hp      -- 153
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "x2") :=
      h.held_pos k (by have := (h.cpu k).x2nz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x2") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 154
  · mloc hp      -- 155
  · mbr hp      -- 156
  · mloc hp      -- 157
  · mloc hp      -- 158
  · mloc hp      -- 159
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_160 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 160 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 180) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 160 .. 180 with hp
  · omega
  · mbr hp      -- 160
  · step_simp hp prog_eq
    have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hasC, hp]
    have hnz : has (s.cpu k) ≠ 0 := by rw [hhas]; have := (h.cpu k).eb (by omega); omega
    have hb : blank (s.cpu k) := ⟨hnz, by omega, by omega, by omega⟩
    have he0 := (h.cpu k).blankW hb
    rw [hhas] at he0
    refine Inv.esw h k _ _ _ rfl (Or.inr ⟨hhas.symm, hnz⟩) ?_ (fun _ => he0) ?_ ?_ (h.ox_mono k _ (by ehas hp)) ?_
    · ecl hp
    · intro x hx
      hvq hp
    · intro x hx
      hcore hp
    · ecur0 hp      -- 161
  · mloc hp      -- 162
  · mloc hp      -- 163
  · mloc hp      -- 164
  · mloc hp      -- 165
  · mbr hp      -- 166
  · mloc hp      -- 167
  · mloc hp      -- 168
  · mloc hp      -- 169
  · mloc hp      -- 170
  · mloc hp      -- 171
  · mloc hp      -- 172
  · mloc hp      -- 173
  · mbr hp      -- 174
  · macq hp      -- 175
  · mbr hp      -- 176
  · mloc hp      -- 177
  · mloc hp      -- 178
  · mloc hp      -- 179
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_180 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 180 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 200) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 180 .. 200 with hp
  · omega
  · mloc hp      -- 180
  · mloc hp      -- 181
  · mlocw hp (rw [c_rmP]; exact ScanP.start hL _)      -- 182
  · mbrw hp (first
      | exact ⟨q_rmS ⟨hc.1.2, hc.2⟩, hc.1.1⟩
      | (intro hm
         by_cases hz : (s.cpu k).l "nd" = 0
         · by_cases he : (s.cpu k).l "er" = 0
           · have hz2 : (s.cpu k).l "cur" = 0 := Classical.byContradiction (fun e => hc e hz he)
             have hs := (q_rmS ⟨hz, he⟩).scan
             rw [hz2] at hs
             exact hs.done _ hm
           · simp_all
         · exact q_rmG hz _ hm))      -- 183
  · mloc hp      -- 184
  · mbr hp      -- 185
  · mloc hp      -- 186
  · mloc hp      -- 187
  · mloc hp      -- 188
  · mbr hp      -- 189
  · mloc hp      -- 190
  · mloc hp      -- 191
  · mbr hp      -- 192
  · mbr hp      -- 193
  · mloc hp      -- 194
  · mloc hp      -- 195
  · mloc hp      -- 196
  · mbr hp      -- 197
  · mloc hp      -- 198
  · mloc hp      -- 199
  · omega

end Files.TmpfsDir
