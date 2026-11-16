-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir_inv

/-!
# files/tmpfs_dir_step.lean

The step theorem of files/tmpfs_dir.lean's program: `Inv` (files/
tmpfs_dir_inv.lean) is kept by every instruction of every CPU, and so
holds of every state reached. Written by files/tmpfs_dir_mkstep.py: a
case an instruction, by the macro of the instruction's kind, and by
hand (the script's CUSTOM) where a word of the directory, of a record
or of a link count is written or a fact of the list is first had.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.TmpfsDir
open Model

variable {n : Nat}


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_0 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 0 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 20) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 20 with hp
  · omega
  · mboot hp      -- 0
  · mloc hp      -- 1
  · mbr hp      -- 2
  · mloc hp      -- 3
  · mbr hp      -- 4
  · mbr hp      -- 5
  · mloc hp      -- 6
  · mbr hp      -- 7
  · mcas hp (s.g "vcnt" ((s.cpu k).l "x") = 0)      -- 8
  · mbr hp      -- 9
  · mloc hp      -- 10
  · mloc hp      -- 11
  · mloc hp      -- 12
  · mloc hp      -- 13
  · mloc hp      -- 14
  · mbr hp      -- 15
  · mbr hp      -- 16
  · mloc hp      -- 17
  · mloc hp      -- 18
  · mloc hp      -- 19
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_20 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 20 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 40) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 20 .. 40 with hp
  · omega
  · mloc hp      -- 20
  · mloc hp      -- 21
  · mbr hp      -- 22
  · mbr hp      -- 23
  · mloc hp      -- 24
  · mloc hp      -- 25
  · mbr hp      -- 26
  · mcas hp (s.g "ext" ((s.cpu k).l "x") = (s.cpu k).l "k")      -- 27
  · mbr hp      -- 28
  · mloc hp      -- 29
  · mloc hp      -- 30
  · mloc hp      -- 31
  · mloc hp      -- 32
  · mloc hp      -- 33
  · mbr hp      -- 34
  · mbr hp      -- 35
  · mloc hp      -- 36
  · mloc hp      -- 37
  · mloc hp      -- 38
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "x") :=
      h.held_pos k (by have := (h.cpu k).xnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 39
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 40 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 60) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 40 .. 60 with hp
  · omega
  · mbr hp      -- 40
  · mloc hp      -- 41
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "x") :=
      h.held_pos k (by have := (h.cpu k).xnz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 42
  · mloc hp      -- 43
  · mbr hp      -- 44
  · mloc hp      -- 45
  · mloc hp      -- 46
  · mloc hp      -- 47
  · mloc hp      -- 48
  · mbr hp      -- 49
  · mbr hp      -- 50
  · mloc hp      -- 51
  · mloc hp      -- 52
  · mloc hp      -- 53
  · mloc hp      -- 54
  · mloc hp      -- 55
  · mbr hp      -- 56
  · macq hp      -- 57
  · mbr hp      -- 58
  · mloc hp      -- 59
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_60 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 60 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 80) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 60 .. 80 with hp
  · omega
  · mloc hp      -- 60
  · mloc hp      -- 61
  · mloc hp      -- 62
  · mlocw hp (exact Or.inl ⟨c_lk0, by rw [c_d0]; exact Scan.start hL _⟩)      -- 63
  · mbrw hp (first
      | (rcases q_lkS with ⟨hx, hs⟩ | hf
         · exact ⟨hx, hs, hc.1⟩
         · exact absurd hc.2 hf.2.2.2)
      | (rcases q_lkS with ⟨hx, hs⟩ | hf
         · have hz : (s.cpu k).l "cur" = 0 := Classical.byContradiction (fun e => hc e hx)
           rw [hz] at hs
           exact Or.inr ⟨hx, hs.done⟩
         · exact Or.inl hf))      -- 64
  · mloc hp      -- 65
  · mbr hp      -- 66
  · mloc hp      -- 67
  · mloc hp      -- 68
  · mloc hp      -- 69
  · mbrw hp (exact ⟨q_lkC.1, q_lkC.2.1.mem q_lkC.2.2⟩)      -- 70
  · mlocw hp (exact Found.of hL q_lkX.2 c_lkY)      -- 71
  · mloc hp      -- 72
  · mloc hp      -- 73
  · mlocw hp (exact Or.inl ⟨q_lkC.1, q_lkC.2.1.next q_lkC.2.2 c_lkN⟩)      -- 74
  · mloc hp      -- 75
  · mrel hp skip      -- 76
  · mloc hp      -- 77
  · mloc hp      -- 78
  · mloc hp      -- 79
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_80 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 80 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 100) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 80 .. 100 with hp
  · omega
  · mbr hp      -- 80
  · mbr hp      -- 81
  · mloc hp      -- 82
  · mloc hp      -- 83
  · step_simp hp prog_eq
    by_cases hc : s.g "estate" ((s.cpu k).l "e") = 0
    · simp only [hc, ite_true]
      have hd := h.dead _ hc
      refine Inv.esw h k _ _ _ rfl (Or.inl hc) ?_ (fun e => absurd e (by decide)) ?_ ?_ ?_ ?_
      · ecl hp
      · intro x hx
        hvq hp
      · intro x hx
        hcore hp
      · intro c hck _ h2 e
        have h3 := ((h.cpu c).hasS h2).1
        rw [← e] at h3
        simp [has, hasE, hasC, upd_apply] at h3
        exact h3 hc
      · (ecur0 hp) <;> (first | exact hL.st _ (by assumption) hc | (intro hm; exact hL.st _ hm hc))
    · simp only [hc, ite_false]
      mq hp      -- 84
  · mbr hp      -- 85
  · mloc hp      -- 86
  · mloc hp      -- 87
  · mloc hp      -- 88
  · mloc hp      -- 89
  · mloc hp      -- 90
  · mloc hp      -- 91
  · mbr hp      -- 92
  · macq hp      -- 93
  · mbr hp      -- 94
  · mloc hp      -- 95
  · mloc hp      -- 96
  · mloc hp      -- 97
  · mloc hp      -- 98
  · mlocw hp (exact Or.inl ⟨c_in0, by rw [c_d0]; exact Scan.start hL _⟩)      -- 99
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_100 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 100 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 120) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 100 .. 120 with hp
  · omega
  · mbrw hp (first
      | (rcases q_inS with ⟨hx, hs⟩ | hf
         · exact ⟨hx, hs, hc.1⟩
         · exact absurd hc.2 hf.2.2.2)
      | (rcases q_inS with ⟨hx, hs⟩ | hf
         · have hz : (s.cpu k).l "cur" = 0 := Classical.byContradiction (fun e => hc e hx)
           rw [hz] at hs
           exact Or.inr ⟨hx, hs.done⟩
         · exact Or.inl hf))      -- 100
  · mloc hp      -- 101
  · mbr hp      -- 102
  · mloc hp      -- 103
  · mloc hp      -- 104
  · mloc hp      -- 105
  · mbrw hp (exact ⟨q_inC.1, q_inC.2.1.mem q_inC.2.2⟩)      -- 106
  · mlocw hp (exact Found.of hL q_inX.2 c_inY)      -- 107
  · mloc hp      -- 108
  · mloc hp      -- 109
  · mlocw hp (exact Or.inl ⟨q_inC.1, q_inC.2.1.next q_inC.2.2 c_inN⟩)      -- 110
  · mloc hp      -- 111
  · mbrw hp (first
      | (rcases q_inR with hf | hfr
         · exact absurd hc hf.2.2.2
         · exact hfr)
      | (intro hne; rcases q_inR with hf | hfr
         · exact hf
         · exact absurd hfr.1 hne))      -- 112
  · step_simp hp prog_eq
    obtain ⟨L, hL, hC⟩ := h.lst
    have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
    have he1 := (h.cpu k).eb (by omega)
    have heL : (s.cpu k).l "e" ∉ L := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)
    obtain ⟨hL', hfr⟩ := hL.off "ename" ((s.cpu k).l "e") ((s.cpu k).l "nm") (fun _ => heL) (by decide)
    refine Inv.dirw h k _ "ename" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hL', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 113
  · mloc hp      -- 114
  · step_simp hp prog_eq
    obtain ⟨L, hL, hC⟩ := h.lst
    obtain ⟨hL', hfr⟩ := hL.off "dnextc" ((s.cpu k).l "d") ((s.cpu k).l "c" + 1) (fun hw => absurd hw (by decide)) (by decide)
    refine Inv.dirw h k _ "dnextc" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hL', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 115
  · step_simp hp prog_eq
    obtain ⟨L, hL, hC⟩ := h.lst
    obtain ⟨hL', hfr⟩ := hL.off "ecookie" ((s.cpu k).l "e") ((s.cpu k).l "c") (fun hw => absurd hw (by decide)) (by decide)
    refine Inv.dirw h k _ "ecookie" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hL', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 116
  · mloc hp      -- 117
  · mloc hp      -- 118
  · step_simp hp prog_eq
    obtain ⟨L, hL, hC⟩ := h.lst
    obtain ⟨hL', hfr⟩ := hL.off "nlink" ((s.cpu k).l "x") ((s.cpu k).l "c" + 1) (fun hw => absurd hw (by decide)) (by decide)
    refine Inv.dirw h k _ "nlink" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hL', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      have c1 := (h.cpu k).inC hp
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 119
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_120 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 120 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 140) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 120 .. 140 with hp
  · omega
  · step_simp hp prog_eq
    obtain ⟨L, hL, hC⟩ := h.lst
    have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
    have he1 := (h.cpu k).eb (by omega)
    have heL : (s.cpu k).l "e" ∉ L := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)
    have hb : blank (s.cpu k) := ⟨by rw [hhas]; omega, by omega, by omega, by omega⟩
    have he0 := (h.cpu k).blankW hb
    rw [hhas] at he0
    obtain ⟨hL', hfr⟩ := hL.off "enode" ((s.cpu k).l "e") ((s.cpu k).l "x") (fun _ => heL) (by decide)
    refine Inv.dirw h k _ "enode" _ _ (by simp) rfl (by simp [heldP, hp]) (fun _ => ⟨hhas.symm, by rw [hhas]; omega⟩)
      ?_ ?_ ?_ (h.ox_mono k _ (by ehas hp)) ⟨L, hL', ?_, fun c _ => (hC c).hasL⟩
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
      ecurg hp      -- 120
  · mloc hp      -- 121
  · step_simp hp prog_eq
    obtain ⟨L, hL, hC⟩ := h.lst
    have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
    have he1 := (h.cpu k).eb (by omega)
    have heL : (s.cpu k).l "e" ∉ L := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)
    obtain ⟨hL', hfr⟩ := hL.off "enext" ((s.cpu k).l "e") ((s.cpu k).l "nx") (fun _ => heL) (by decide)
    refine Inv.dirw h k _ "enext" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hL', ?_, fun c _ => (hC c).hasL⟩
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
    obtain ⟨L, hL, hC⟩ := h.lst
    have hhas : has (s.cpu k) = (s.cpu k).l "e" := by simp [has, hasE, hp]
    have he1 := (h.cpu k).eb (by omega)
    have heL : (s.cpu k).l "e" ∉ L := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; omega)
    have hd0 := (h.cpu k).d0 (by omega)
    have hinL := (h.cpu k).inL hp
    have hinE := (h.cpu k).inE (by omega)
    have hinM := (h.cpu k).inM (by omega)
    have hxv := (h.cpu k).xv (by omega)
    have hvn := (h.cpu k).hvnz (by omega)
    have hst := ((h.cpu k).hasS (by rw [hhas]; omega)).1
    rw [hhas] at hst
    have hA := ((hC k).inA (by omega)).2
    have hL' := hL.push (e := (s.cpu k).l "e") (nm := (s.cpu k).l "nm") (by omega) he1.2 heL hinL
      (by rw [hinE, hxv]; exact hvn) hst hinM hA
    rw [hd0]
    refine Inv.dirw h k _ "dhead" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨_ :: L, hL', ?_, fun c hck hne hm => ?_⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · exact CurOK.at124 rfl (fun _ => ⟨List.mem_cons_self, by simpa [Store.set_def, upd_apply] using hinM,
        by simpa [Store.set_def, upd_apply] using hinE⟩)
    · rcases List.mem_cons.1 hm with e | hm
      · exact h.ox c k hck hne (by rw [hhas]; exact e)
      · exact (hC c).hasL hne hm      -- 123
  · mloc hp      -- 124
  · mrel hp skip      -- 125
  · mbr hp      -- 126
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
    · ecur0 hp      -- 127
  · mloc hp      -- 128
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "x2") :=
      h.held_pos k (by have := (h.cpu k).x2nz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x2") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 129
  · mbr hp      -- 130
  · mloc hp      -- 131
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "x2") :=
      h.held_pos k (by have := (h.cpu k).x2nz (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x2") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 132
  · mloc hp      -- 133
  · mbr hp      -- 134
  · mloc hp      -- 135
  · mloc hp      -- 136
  · mloc hp      -- 137
  · mloc hp      -- 138
  · mloc hp      -- 139
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_140 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 140 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 160) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 140 .. 160 with hp
  · omega
  · mloc hp      -- 140
  · mbr hp      -- 141
  · mloc hp      -- 142
  · mloc hp      -- 143
  · mloc hp      -- 144
  · mloc hp      -- 145
  · mloc hp      -- 146
  · mbr hp      -- 147
  · macq hp      -- 148
  · mbr hp      -- 149
  · mloc hp      -- 150
  · mloc hp      -- 151
  · mloc hp      -- 152
  · mloc hp      -- 153
  · mloc hp      -- 154
  · mlocw hp (rw [c_d0, c_rmP]; exact ScanP.start hL _)      -- 155
  · mbrw hp (first
      | exact ⟨q_rmS hc.2, hc.1⟩
      | (intro hm
         by_cases hz : (s.cpu k).l "nd" = 0
         · have hz2 : (s.cpu k).l "cur" = 0 := Classical.byContradiction (fun e => hc e hz)
           have hs := (q_rmS hz).scan
           rw [hz2] at hs
           exact hs.done _ hm
         · exact q_rmG hz _ hm))      -- 156
  · mloc hp      -- 157
  · mbr hp      -- 158
  · mloc hp      -- 159
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_160 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 160 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 180) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 160 .. 180 with hp
  · omega
  · mloc hp      -- 160
  · mloc hp      -- 161
  · mbr hp      -- 162
  · mloc hp      -- 163
  · mbr hp      -- 164
  · step_simp hp prog_eq
    obtain ⟨L, hL, hC⟩ := h.lst
    have hd0 := (h.cpu k).d0 (by omega)
    have hS := (hC k).rmC (by omega)
    have hY := (h.cpu k).rmY (by omega)
    have hX := (h.cpu k).rmX (by omega)
    have hV := (h.cpu k).rmV hp
    have hcm := hS.1.scan.mem hS.2
    have hst := hL.st _ hcm
    have hrg := hL.rng _ hcm
    have hlv := hL.live _ hcm
    obtain ⟨L', hL', hcL, hfree, hsub⟩ := hL.unlink hS.1 hS.2 hY "dhead" 0 (Or.inl ⟨hV, rfl, rfl⟩)
    rw [hd0, hX]
    refine Inv.dirw h k _ "dhead" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (fun c hck _ h2 e => (hC c).hasL h2 (by rw [← e]; simpa [has, hasE, hasC] using hcm))
      ⟨L', hL', CurOK.atU (by simp) hcL hfree, fun c hck hne hm => (hC c).hasL hne (hsub _ hm)⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp      -- 165
  · mloc hp      -- 166
  · step_simp hp prog_eq
    obtain ⟨L, hL, hC⟩ := h.lst
    have hd0 := (h.cpu k).d0 (by omega)
    have hS := (hC k).rmC (by omega)
    have hY := (h.cpu k).rmY (by omega)
    have hX := (h.cpu k).rmX (by omega)
    have hV := (h.cpu k).rmW hp
    have hcm := hS.1.scan.mem hS.2
    have hst := hL.st _ hcm
    have hrg := hL.rng _ hcm
    have hlv := hL.live _ hcm
    obtain ⟨L', hL', hcL, hfree, hsub⟩ := hL.unlink hS.1 hS.2 hY "enext" ((s.cpu k).l "prev") (Or.inr ⟨hV, rfl, rfl⟩)
    rw [hX]
    refine Inv.dirw h k _ "enext" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (fun c hck _ h2 e => (hC c).hasL h2 (by rw [← e]; simpa [has, hasE, hasC] using hcm))
      ⟨L', hL', CurOK.atU (by simp) hcL hfree, fun c hck hne hm => (hC c).hasL hne (hsub _ hm)⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp      -- 167
  · step_simp hp prog_eq
    obtain ⟨L, hL, hC⟩ := h.lst
    have hhas : has (s.cpu k) = (s.cpu k).l "cur" := by simp [has, hasE, hasC, hp]
    have hcn := (h.cpu k).cnz (by omega)
    have hc3 := ((h.cpu k).hasS (by rw [hhas]; exact hcn)).2
    rw [hhas] at hc3
    have hn0 := (h.cpu k).rm0 (by omega)
    have heL : (s.cpu k).l "cur" ∉ L := by rw [← hhas]; exact (hC k).hasL (by rw [hhas]; exact hcn)
    obtain ⟨hL', hfr⟩ := hL.off "enode" ((s.cpu k).l "cur") 0 (fun _ => heL) (by decide)
    refine Inv.dirw h k _ "enode" _ _ (by simp) rfl (by simp [heldP, hp]) (fun _ => ⟨hhas.symm, by rw [hhas]; exact hcn⟩)
      ?_ ?_ ?_ (h.ox_mono k _ (by ehas hp)) ⟨L, hL', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      have cs := countBelow_set s.g "enode" x ((s.cpu k).l "cur") 0 4 (by omega)
      have hx0 : ¬ 0 = x := by omega
      by_cases hX : s.g "enode" ((s.cpu k).l "cur") = x <;>
        simp only [hX, hx0, ite_true, ite_false, Nat.add_zero] at cs <;> hvq hp
    · intro x hx
      have cs := countBelow_set s.g "enode" x ((s.cpu k).l "cur") 0 4 (by omega)
      have hx0 : ¬ 0 = x := by omega
      by_cases hX : s.g "enode" ((s.cpu k).l "cur") = x <;>
        simp only [hX, hx0, ite_true, ite_false, Nat.add_zero] at cs <;> hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 168
  · mloc hp      -- 169
  · step_simp hp prog_eq
    obtain ⟨L, hL, hC⟩ := h.lst
    obtain ⟨hL', hfr⟩ := hL.off "nlink" ((s.cpu k).l "nd") ((s.cpu k).l "c" - 1) (fun hw => absurd hw (by decide)) (by decide)
    refine Inv.dirw h k _ "nlink" _ _ (by simp) rfl (by simp [heldP, hp]) (fun e => absurd e (by decide)) ?_ ?_ ?_
      (h.ox_mono k _ (by ehas hp)) ⟨L, hL', ?_, fun c _ => (hC c).hasL⟩
    · ecl hp
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      hvq hp
    · intro x hx
      have hnd := (h.cpu k).ndnz (by omega)
      have c1 := (h.cpu k).rmL hp
      have hpos : 1 ≤ s.g "nlink" ((s.cpu k).l "nd") := by
        have e1 := h.nl _ (Nat.pos_of_ne_zero hnd)
        have e2 := cpuSum_ge s.cpu (fun c => (heldN c).count ((s.cpu k).l "nd")) k
        have e3 : 1 ≤ (heldN (s.cpu k)).count ((s.cpu k).l "nd") := count_pos_of_mem (by simp [heldN, hp])
        omega
      rw [countBelow_set_other _ _ _ (by decide)]
      hcore hp
    · have hCk := hfr _ (hC k)
      ecurg hp      -- 170
  · mloc hp      -- 171
  · mlocw hp (exact ⟨q_rmC.1.scan, q_rmC.2⟩)      -- 172
  · mlocw hp (rw [q_rmT.2.2]; exact q_rmT.1.nextP q_rmT.2.1 c_rmN)      -- 173
  · mloc hp      -- 174
  · mrel hp skip      -- 175
  · mbr hp      -- 176
  · mloc hp      -- 177
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "nd") :=
      h.held_pos k (by have := (h.cpu k).ndp (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "nd") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 178
  · mbr hp      -- 179
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_180 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 180 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 200) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 180 .. 200 with hp
  · omega
  · mloc hp      -- 180
  · step_simp hp prog_eq
    have hpos : 1 ≤ s.g "vcnt" ((s.cpu k).l "nd") :=
      h.held_pos k (by have := (h.cpu k).ndp (by simp [hp]); omega)
        (count_pos_of_mem (by simp [heldV, putP, hp]))
    by_cases hc : s.g "vcnt" ((s.cpu k).l "nd") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      rw [hc] at hpos
      mq hp
    · simp only [hc, ite_false]
      mq hp      -- 181
  · mloc hp      -- 182
  · mbr hp      -- 183
  · mloc hp      -- 184
  · mloc hp      -- 185
  · mloc hp      -- 186
  · mbr hp      -- 187
  · step_simp hp prog_eq
    have hhas : has (s.cpu k) = (s.cpu k).l "cur" := by simp [has, hasE, hasC, hp]
    have hnz : has (s.cpu k) ≠ 0 := by rw [hhas]; have := (h.cpu k).cnz (by omega); omega
    have hb : blank (s.cpu k) := ⟨hnz, by omega, by omega, by omega⟩
    have he0 := (h.cpu k).blankW hb
    rw [hhas] at he0
    refine Inv.esw h k _ _ _ rfl (Or.inr ⟨hhas.symm, hnz⟩) ?_ (fun _ => he0) ?_ ?_ (h.ox_mono k _ (by ehas hp)) ?_
    · ecl hp
    · intro x hx
      hvq hp
    · intro x hx
      hcore hp
    · ecur0 hp      -- 188
  · mloc hp      -- 189
  · mloc hp      -- 190
  · mloc hp      -- 191
  · mloc hp      -- 192
  · mloc hp      -- 193
  · mloc hp      -- 194
  · mloc hp      -- 195
  · mbr hp      -- 196
  · macq hp      -- 197
  · mbr hp      -- 198
  · mloc hp      -- 199
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_200 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 200 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 218) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 200 .. 218 with hp
  · omega
  · mloc hp      -- 200
  · mloc hp      -- 201
  · mloc hp      -- 202
  · mlocw hp (exact Or.inl c_nx0)      -- 203
  · mlocw hp (rw [c_d0]; exact hL.ch.head_cases)      -- 204
  · mbr hp      -- 205
  · mloc hp      -- 206
  · mbr hp      -- 207
  · mloc hp      -- 208
  · mloc hp      -- 209
  · mloc hp      -- 210
  · mlocw hp (exact hL.next_cases (q_nxC.resolve_left c_nxN))      -- 211
  · mloc hp      -- 212
  · mbr hp      -- 213
  · mloc hp      -- 214
  · mloc hp      -- 215
  · mrel hp skip      -- 216
  · mloc hp      -- 217
  · omega

set_option maxRecDepth 100000 in
/-- Every instruction keeps the invariant. -/
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hend : 218 ≤ (s.cpu k).pc
  · step_halted prog prog_eq h (s.cpu k).pc
  by_cases h20 : (s.cpu k).pc < 20
  · exact step_0 s k v h (by omega) h20
  by_cases h40 : (s.cpu k).pc < 40
  · exact step_20 s k v h (by omega) h40
  by_cases h60 : (s.cpu k).pc < 60
  · exact step_40 s k v h (by omega) h60
  by_cases h80 : (s.cpu k).pc < 80
  · exact step_60 s k v h (by omega) h80
  by_cases h100 : (s.cpu k).pc < 100
  · exact step_80 s k v h (by omega) h100
  by_cases h120 : (s.cpu k).pc < 120
  · exact step_100 s k v h (by omega) h120
  by_cases h140 : (s.cpu k).pc < 140
  · exact step_120 s k v h (by omega) h140
  by_cases h160 : (s.cpu k).pc < 160
  · exact step_140 s k v h (by omega) h160
  by_cases h180 : (s.cpu k).pc < 180
  · exact step_160 s k v h (by omega) h180
  by_cases h200 : (s.cpu k).pc < 200
  · exact step_180 s k v h (by omega) h200
  by_cases h218 : (s.cpu k).pc < 218
  · exact step_200 s k v h (by omega) h218
  omega

end Files.TmpfsDir
