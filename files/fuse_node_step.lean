-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fuse_node_inv

/-!
# files/fuse_node_step.lean

The step theorem of files/fuse_node.lean's program: `Inv` (files/
fuse_node_inv.lean) is kept by every instruction of every CPU, and
so holds of every state reached. A case an instruction, by the
macro of the instruction's kind, and by hand where a slot's word or
a vnode's count is written or a fact of the table is first had.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.FuseNode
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
  · step_simp hp prog_eq      -- 8
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x") = 0
    · simp only [hc, ite_true]
      mqm hp
        have := moves_set hne
        subst this
        exact Or.inl hc
    · simp only [hc, ite_false]
      mq hp
  · mbr hp      -- 9
  · mloc hp      -- 10
  · mloc hp      -- 11
  · mloc hp      -- 12
  · mloc hp      -- 13
  · mloc hp      -- 14
  · mbr hp      -- 15
  · mbr hp      -- 16
  · mloc hp      -- 17
  · step_simp hp prog_eq      -- 18
    have hx := (h.cpu k).x18 hp
    have hd : (s.cpu k).l "nv" = 0 ∨ (s.cpu k).l "nv" ≠ (s.cpu k).l "x" := by
      by_cases h0 : (s.cpu k).l "nv" = 0
      · exact Or.inl h0
      · exact Or.inr (fun e => h.fresh_hv k ⟨h0, by omega, by omega⟩ (by rw [← hx, e]))
    mqm hp
      have := moves_set hne
      subst this
      exact Or.inr (Or.inl (by rw [hx]; exact hv_count _))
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
  · step_simp hp prog_eq      -- 27
    by_cases hc : s.g "ext" ((s.cpu k).l "x") = (s.cpu k).l "e"
    · simp only [hc, ite_true]
      refine Inv.quiet h k _ _ rfl ?_ ?_ ?_ ?_
      · efr
      · emv
      · ecl hp
      · heq0 hp
    · simp only [hc, ite_false]
      mq hp
  · mbr hp      -- 28
  · mloc hp      -- 29
  · mloc hp      -- 30
  · mloc hp      -- 31
  · mloc hp      -- 32
  · mloc hp      -- 33
  · mbr hp      -- 34
  · mloc hp      -- 35
  · mbr hp      -- 36
  · mloc hp      -- 37
  · mloc hp      -- 38
  · mloc hp      -- 39
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 40 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 60) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 40 .. 60 with hp
  · omega
  · mbr hp      -- 40
  · mloc hp      -- 41
  · mloc hp      -- 42
  · mloc hp      -- 43
  · mbr hp      -- 44
  · mloc hp      -- 45
  · step_simp hp prog_eq      -- 46
    have hxz := (h.cpu k).xnz (by omega)
    have hpos := h.held_pos k (Nat.pos_of_ne_zero hxz) (by simp [heldV, hp])
    have hd : (s.cpu k).l "nv" = 0 ∨ (s.cpu k).l "nv" ≠ (s.cpu k).l "x" := by
      by_cases h0 : (s.cpu k).l "nv" = 0
      · exact Or.inl h0
      · refine Or.inr (fun e => ?_)
        have h1 := (h.fresh_le k ⟨h0, by omega, by omega⟩).1
        have h2 : 2 ≤ (heldV (s.cpu k)).count ((s.cpu k).l "nv") := by
          simp [heldV, hp, ← e]
          exact count_two _ _
        omega
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      mqm hp
        have := moves_set hne
        subst this
        exact Or.inr (Or.inl (by simp [heldV, hp]))
    · simp only [hc, ite_false]
      mq hp
  · mbr hp      -- 47
  · mloc hp      -- 48
  · step_simp hp prog_eq      -- 49
    have hxz := (h.cpu k).xnz (by omega)
    have hpos := h.held_pos k (Nat.pos_of_ne_zero hxz) (by simp [heldV, hp])
    have hd : (s.cpu k).l "nv" = 0 ∨ (s.cpu k).l "nv" ≠ (s.cpu k).l "x" := by
      by_cases h0 : (s.cpu k).l "nv" = 0
      · exact Or.inl h0
      · refine Or.inr (fun e => ?_)
        have h1 := (h.fresh_le k ⟨h0, by omega, by omega⟩).1
        have h2 : 2 ≤ (heldV (s.cpu k)).count ((s.cpu k).l "nv") := by
          simp [heldV, hp, ← e]
          exact count_two _ _
        omega
    by_cases hc : s.g "vcnt" ((s.cpu k).l "x") = (s.cpu k).l "ov"
    · simp only [hc, ite_true]
      mqm hp
        have := moves_set hne
        subst this
        exact Or.inr (Or.inl (by simp [heldV, hp]))
    · simp only [hc, ite_false]
      mq hp
  · mloc hp      -- 50
  · mbr hp      -- 51
  · mloc hp      -- 52
  · mloc hp      -- 53
  · mloc hp      -- 54
  · mloc hp      -- 55
  · mbr hp      -- 56
  · mbr hp      -- 57
  · mloc hp      -- 58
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
  · mbr hp      -- 63
  · macq hp      -- 64
  · mbr hp      -- 65
  · mloc hp      -- 66
  · mloc hp      -- 67
  · mloc hp      -- 68
  · mloc hp      -- 69
  · mloc hp      -- 70
  · mloc hp      -- 71
  · mbr2 hp      -- 72
      intro hh2 j hj
      exact c_nohitA hh2 j (by omega)
  · mloc hp      -- 73
  · mbr2 hp      -- 74
      intro hh2 j hj
      by_cases e : j = (s.cpu k).l "i"
      · subst e; rw [← c_kq]; exact hc
      · exact c_nohitA hh2 j (by omega)
  · mloc hp      -- 75
  · mloc hp      -- 76
  · mloc hp      -- 77
  · mbr hp      -- 78
  · mloc hp      -- 79
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_80 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 80 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 100) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 80 .. 100 with hp
  · omega
  · mloc hp      -- 80
  · mloc hp      -- 81
  · mloc hp      -- 82
  · mbr hp      -- 83
  · step_simp hp prog_eq      -- 84
    have hH := (h.cpu k).hitF (by omega) ((h.cpu k).hne (by omega))
    have hdz := (h.cpu k).ndz (by omega)
    have hnz := (h.cpu k).nvnz (by omega)
    have hR : s.g "nvn" ((s.cpu k).l "hit") ≠ 0 ∧ s.g "nvn" ((s.cpu k).l "hit") ≠ (s.cpu k).l "nv" :=
      ⟨h.tab.nv _ hH.1 (by rw [hH.2]; exact hdz), h.fresh_out k ⟨hnz, by omega, by omega⟩ hH.1⟩
    mq2 hp
      exact hR
  · step_simp hp prog_eq      -- 85
    have hH := (h.cpu k).hitF (by omega) ((h.cpu k).hne (by omega))
    have hr := (h.cpu k).r85 hp
    mqm hp
      have := moves_set hne
      subst this
      exact Or.inr (Or.inr ⟨by simp [heldP, hp], _, hH.1, hr⟩)
  · mtw hp "cnt"      -- 86
      have hH := c_hitF c_hne
      first
      | (have hS := (c_cons _ hH.1 (by omega)).1 (by rw [hH.2]; exact c_ndz)
         rw [hS, hH.2]; done)
      | (intro j hj hjh; exact (c_cons j hj (by omega)).other (Or.inl rfl) hjh)
  · mtw hp "owed"      -- 87
      have hH := c_hitF c_hne
      intro j hj _
      by_cases e : j = (s.cpu k).l "hit"
      · subst e
        refine ⟨fun _ => ?_, fun hv => by simpa [Store.set_def] using (by rw [hH.2]; exact c_ndz)⟩
        simp [Store.set_def, hH.2, c_c87]
      · refine (c_cons j hj e).owed_other (fun e2 => ?_)
        exact h.tab.nuq _ j hH.1 hj (Ne.symm e) (by rw [hH.2]; exact c_ndz) (by rw [hH.2, e2])
  · mloc hp      -- 88
  · mbr hp      -- 89
  · step_simp hp prog_eq      -- 90
    mqm hp
      have := moves_set hne
      subst this
      exact Or.inr (Or.inl (nv_count _))
  · step_simp hp prog_eq      -- 91
    have hfb := (h.cpu k).frb (by omega)
    have hfr := ((h.cpu k).frF (by omega) (by omega)).2
    have hnz := (h.cpu k).nvnz (by omega)
    have hn0 : s.g "nid" ((s.cpu k).l "fr") = 0 := by
      apply Classical.byContradiction
      intro hc
      exact h.tab.nv _ hfb hc hfr
    refine Inv.tabw h k _ "nvn" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_
    · (ecl hp) <;>
        first
        | exact hn0
        | (intro j hj hjf; exact (c_cons j hj (by omega)).other (Or.inr (Or.inl rfl)) hjf)
    · refine ⟨fun i j => by simpa [Store.set_def] using h.tab.nuq i j, fun i j hi hj => ?_, fun i hi => ?_⟩
      · by_cases ei : i = (s.cpu k).l "fr" <;> by_cases ej : j = (s.cpu k).l "fr" <;>
          simp only [Store.set_def, ei, ej, true_and, and_self, and_true, ite_true, ite_false]
        · intro _ _; trivial
        · intro e _; exact absurd e.symm (h.fresh2_out k hp hj)
        · intro e _; exact absurd e (h.fresh2_out k hp hi)
        · exact h.tab.vuq i j hi hj
      · by_cases ei : i = (s.cpu k).l "fr"
        · simp [Store.set_def, ei, hnz]
        · simpa [Store.set_def, ei] using h.tab.nv i hi
    · intro x hx
      have hcb := countBelow_set s.g "nvn" x ((s.cpu k).l "fr") ((s.cpu k).l "nv") NT hfb
      rw [hfr] at hcb
      have hx0 : ¬ (0 = x) := by omega
      simp only [hx0, ite_false, Nat.add_zero] at hcb
      simp only [heldV, hp, upd_apply, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
        or_false, false_or, ite_true, ite_false, List.count_append, List.count_cons, List.count_nil,
        List.append_nil, beq_iff_eq, String.reduceEq]
      split at hcb <;> simp_all <;> omega
  · mtw hp "cnt"      -- 92
      intro j hj hjf
      exact (c_cons j hj (by omega)).other (Or.inl rfl) hjf
  · mtw hp "owed"      -- 93
      intro j hj hjf
      exact (c_cons j hj hjf).owed_other (c_miss c_hmiss j hj)
  · step_simp hp prog_eq      -- 94
    have hfb := (h.cpu k).frb (by omega)
    have hn := (h.cpu k).nid0 (by omega)
    have hnz := (h.cpu k).nvnz (by omega)
    have hdz := (h.cpu k).ndz (by omega)
    have hms := (h.cpu k).miss (by omega) ((h.cpu k).hmiss (by omega))
    refine Inv.tabw h k _ "nid" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_
    · (ecl hp) <;>
        (intro j hj _
         by_cases e : j = (s.cpu k).l "fr"
         · subst e
           refine ⟨fun _ => ?_, fun _ => by simpa [Store.set_def] using hdz⟩
           simp [Store.set_def, c_c93, c_c94]
         · exact (c_cons j hj e).other (Or.inr (Or.inr rfl)) e)
    · refine ⟨fun i j hi hj hij => ?_, fun i j => by simpa [Store.set_def] using h.tab.vuq i j, fun i hi => ?_⟩
      · by_cases ei : i = (s.cpu k).l "fr" <;> by_cases ej : j = (s.cpu k).l "fr" <;>
          simp only [Store.set_def, ei, ej, true_and, and_self, and_true, ite_true, ite_false]
        · exact absurd (ei.trans ej.symm) hij
        · intro _ e; exact hms j hj e.symm
        · intro _ e; exact hms i hi e
        · exact h.tab.nuq i j hi hj hij
      · by_cases ei : i = (s.cpu k).l "fr"
        · subst ei; intro _; simp only [Store.set_def]; rw [hn.2] <;> simp [hnz]
        · simpa [Store.set_def, ei] using h.tab.nv i hi
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      heq1 hp
  · mloc hp      -- 95
  · mloc hp      -- 96
  · mloc hp      -- 97
  · mrel hp      -- 98
  · mbr hp      -- 99
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_100 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 100 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 120) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 100 .. 120 with hp
  · omega
  · mloc hp      -- 100
  · mloc hp      -- 101
  · mloc hp      -- 102
  · mloc hp      -- 103
  · mloc hp      -- 104
  · mloc hp      -- 105
  · mbr hp      -- 106
  · mloc hp      -- 107
  · mloc hp      -- 108
  · mloc hp      -- 109
  · mbr hp      -- 110
  · macq hp      -- 111
  · mbr hp      -- 112
  · mloc hp      -- 113
  · mloc hp      -- 114
  · mloc hp      -- 115
  · mloc hp      -- 116
  · mloc hp      -- 117
  · mloc hp      -- 118
  · mloc hp      -- 119
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_120 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 120 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 140) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 120 .. 140 with hp
  · omega
  · mbr hp      -- 120
  · mbr hp      -- 121
  · mloc hp      -- 122
  · mbr hp      -- 123
  · mloc hp      -- 124
  · mbr hp      -- 125
  · step_simp hp prog_eq      -- 126
    have hie := (h.cpu k).ie (by omega)
    have hxi := (h.cpu k).xi (by omega)
    have hxz := (h.cpu k).xnz2 (by omega)
    have hS := (h.cpu k).cons (Or.inl (by simp [heldP, hp])) _ hie (by simp [exc, hp]; omega)
    have hni : s.g "nid" ((s.cpu k).l "i") ≠ 0 := hS.2 (by rw [hxi]; exact hxz)
    refine Inv.tabw h k _ "nid" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_
    · (ecl hp) <;>
        first
        | (refine ⟨hni, fun j hj hji => ?_⟩
           simp only [Store.set_def, hji, and_false, ite_false]
           exact Ne.symm (h.tab.nuq _ j hie hj (Ne.symm hji) hni))
        | exact hS.1 hni
        | (intro j hj hji; exact (c_cons j hj (by omega)).other (Or.inr (Or.inr rfl)) hji)
    · refine ⟨fun a b ha hb hab => ?_, fun a b => by simpa [Store.set_def] using h.tab.vuq a b, fun a ha => ?_⟩
      · by_cases ea : a = (s.cpu k).l "i" <;> by_cases eb : b = (s.cpu k).l "i" <;>
          simp only [Store.set_def, ea, eb, true_and, and_self, and_true, ite_true, ite_false]
        · intro e; exact absurd rfl e
        · intro e; exact absurd rfl e
        · intro e; exact e
        · exact h.tab.nuq a b ha hb hab
      · by_cases ea : a = (s.cpu k).l "i"
        · simp [Store.set_def, ea]
        · simpa [Store.set_def, ea] using h.tab.nv a ha
    · intro x hx
      rw [countBelow_set_other _ _ _ (by decide)]
      heq1 hp
  · mtw hp "cnt"      -- 127
      intro j hj hji
      exact (c_cons j hj hji).other (Or.inl rfl) hji
  · mtw hp "owed"      -- 128
      intro j hj hji
      exact (c_cons j hj hji).owed_other (c_enU.2 j hj hji)
  · step_simp hp prog_eq      -- 129
    have hie := (h.cpu k).ie (by omega)
    have hxi := (h.cpu k).xi (by omega)
    have hn0 := (h.cpu k).n129 (by omega)
    have hr0 := (h.cpu k).r0 (by omega)
    refine Inv.tabw h k _ "nvn" _ _ (by simp) rfl (by simp [heldP, hp]) ?_ ?_ ?_
    · (ecl hp) <;>
        (intro j hj _
         by_cases e : j = (s.cpu k).l "i"
         · subst e
           exact ⟨fun hc => absurd (by simpa [Store.set_def] using hc) (by simp [hn0]),
             fun hc => absurd (by simp [Store.set_def]) hc⟩
         · exact (c_cons j hj e).other (Or.inr (Or.inl rfl)) e)
    · refine ⟨fun a b => by simpa [Store.set_def] using h.tab.nuq a b, fun a b ha hb => ?_, fun a ha => ?_⟩
      · by_cases ea : a = (s.cpu k).l "i" <;> by_cases eb : b = (s.cpu k).l "i" <;>
          simp only [Store.set_def, ea, eb, true_and, and_self, and_true, ite_true, ite_false]
        · intro _ _; trivial
        · intro _ e; exact absurd rfl e
        · intro e1 e2; exact absurd e1 e2
        · exact h.tab.vuq a b ha hb
      · by_cases ea : a = (s.cpu k).l "i"
        · subst ea; intro hc; exact absurd hn0 (by simpa [Store.set_def] using hc)
        · simpa [Store.set_def, ea] using h.tab.nv a ha
    · intro x hx
      have hcb := countBelow_set s.g "nvn" x ((s.cpu k).l "i") 0 NT hie
      rw [hxi] at hcb
      have hx0 : ¬ (0 = x) := by omega
      simp only [hx0, ite_false, Nat.add_zero] at hcb
      simp only [heldV, hp, upd_apply, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
        or_false, false_or, ite_true, ite_false, List.count_append, List.count_cons, List.count_nil,
        List.append_nil, beq_iff_eq, String.reduceEq]
      split at hcb <;> simp_all <;> omega
  · mloc hp      -- 130
  · mloc hp      -- 131
  · mloc hp      -- 132
  · mloc hp      -- 133
  · mloc hp      -- 134
  · mloc hp      -- 135
  · mrel hp      -- 136
  · mloc hp      -- 137
  · mloc hp      -- 138
  · mloc hp      -- 139
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_140 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 140 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 142) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 140 .. 142 with hp
  · omega
  · mloc hp      -- 140
  · mloc hp      -- 141
  · omega

theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hend : 142 ≤ (s.cpu k).pc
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
  exact step_140 s k v h (by omega) (by omega)

end Files.FuseNode
