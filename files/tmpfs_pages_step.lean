-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_pages_inv

/-!
# files/tmpfs_pages_step.lean

The step theorem of files/tmpfs_pages.lean's program: `Inv` (files/
tmpfs_pages_inv.lean) is kept by every instruction of every CPU, and so
holds of every state reached. Written by files/tmpfs_pages_mkstep.py: a
case an instruction, by the macro of the instruction's kind, and by
hand (the script's CUSTOM) where a word of an index, of a frame or of the
charge is written or a fact of the index is first had.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.TmpfsPages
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
  · mloc hp      -- 4
  · mloc hp      -- 5
  · mloc hp      -- 6
  · mloc hp      -- 7
  · mloc hp      -- 8
  · mbr hp      -- 9
  · mloc hp      -- 10
  · mloc hp      -- 11
  · mloc hp      -- 12
  · mbr hp      -- 13
  · macq hp      -- 14
  · mbr hp      -- 15
  · mloc hp      -- 16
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
  · mbrw hp (first | exact hc | exact ⟨of_decide_eq_true hc.1, of_decide_eq_true hc.2⟩ | (simp at hc; exact hc))      -- 20
  · mloc hp      -- 21
  · mbr hp      -- 22
  · mloc hp      -- 23
  · mbr hp      -- 24
  · mloc hp      -- 25
  · mloc hp      -- 26
  · mloc hp      -- 27
  · mloc hp      -- 28
  · mrel hp      -- 29
  · mloc hp      -- 30
  · mbr hp      -- 31
  · mloc hp      -- 32
  · mloc hp      -- 33
  · mloc hp      -- 34
  · mbr hp      -- 35
  · macq hp      -- 36
  · mbr hp      -- 37
  · mloc hp      -- 38
  · mloc hp      -- 39
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 40 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 60) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 40 .. 60 with hp
  · omega
  · mloc hp      -- 40
  · mbrw hp (first | exact hc | exact ⟨of_decide_eq_true hc.1, of_decide_eq_true hc.2⟩ | (simp at hc; exact hc))      -- 41
  · mloc hp      -- 42
  · mloc hp      -- 43
  · mbr hp      -- 44
  · mloc hp      -- 45
  · mbr hp      -- 46
  · step_simp hp prog_eq
    by_cases hc : s.g "fown" ((s.cpu k).l "rt") = 0
    · simp only [hc, ite_true]
      have hz0 : s.g "fkind" ((s.cpu k).l "rt") = 0 := Classical.byContradiction (fun e => by
        have := h.kz _ e; omega)
      have hbX := (h.cpu k).rb (Or.inr hp)
      refine Inv.fownw h k _ _ 1 rfl (by omega) (fun e => absurd e (by decide)) ?_ ?_ ?_
      · ecl hp
      · intro f hf
        pulls hp
        hcore hp
      · hC0 hp
    · simp only [hc, ite_false]
      mq hp      -- 47
  · mbr hp      -- 48
  · mloc hp      -- 49
  · mloc hp      -- 50
  · mloc hp      -- 51
  · mbr hp      -- 52
  · mloc hp      -- 53
  · mloc hp      -- 54
  · step_simp hp prog_eq
    have hx := (h.cpu k).m3 (by omega)
    have hm : (s.cpu k).l "rt" ∈ heldF (s.cpu k) := mem_rt (by omega)
    have hk0 := (h.cpu k).z1 (by omega) hx
    refine Inv.kindw h k _ _ 1 rfl hx hm (h.blank_slots (Or.inl hk0)) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · rw [hk0]; simp [chg, chgP, decP, hp]      -- 55
  · step_simp hp prog_eq
    have e0 := (h.cpu k).m2 (by omega)
    have hk1 := (h.cpu k).m3k hp
    refine Inv.rootw h k _ _ rfl (by simp [heldP, hp]) (fun _ => hk1) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      rw [e0]
      pulls hp
      hcore hp
    · hC0 hp      -- 56
  · mloc hp      -- 57
  · mbr hp      -- 58
  · mloc hp      -- 59
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_60 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 60 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 80) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 60 .. 80 with hp
  · omega
  · mbr hp      -- 60
  · mloc hp      -- 61
  · mbr hp      -- 62
  · step_simp hp prog_eq
    by_cases hc : s.g "fown" ((s.cpu k).l "lf") = 0
    · simp only [hc, ite_true]
      have hz0 : s.g "fkind" ((s.cpu k).l "lf") = 0 := Classical.byContradiction (fun e => by
        have := h.kz _ e; omega)
      have hbX := (h.cpu k).lb (Or.inr hp)
      refine Inv.fownw h k _ _ 1 rfl (by omega) (fun e => absurd e (by decide)) ?_ ?_ ?_
      · ecl hp
      · intro f hf
        pulls hp
        hcore hp
      · hC0 hp
    · simp only [hc, ite_false]
      mq hp      -- 63
  · mbr hp      -- 64
  · mloc hp      -- 65
  · mloc hp      -- 66
  · mloc hp      -- 67
  · mbr hp      -- 68
  · mloc hp      -- 69
  · mloc hp      -- 70
  · step_simp hp prog_eq
    have hx := (h.cpu k).m8 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    have hk0 := (h.cpu k).z2 (by omega) hx
    refine Inv.kindw h k _ _ 2 rfl hx hm (h.blank_slots (Or.inl hk0)) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · rw [hk0]; simp [chg, chgP, decP, hp]      -- 71
  · step_simp hp prog_eq
    have a := (h.cpu k).m5 (by omega)
    have hh := (h.cpu k).hl (by omega)
    have e0 := (h.cpu k).m7 (by omega)
    have hk1 : s.g "fkind" ((s.cpu k).l "rt") = 1 := by
      have := h.k1 ((s.cpu k).l "n") (by rw [a.1]; exact a.2)
      rwa [a.1] at this
    have hb := (h.kb _ (by rw [hk1]; decide)).2
    have hk2 := (h.cpu k).m8k hp
    refine Inv.slotw h k _ ((s.cpu k).l "rt") ((s.cpu k).l "hi") _ rfl a.2 hh.1 hb
      (Or.inr (Or.inl ⟨by simp [heldP, hp], a.1⟩)) (fun _ => Or.inl ⟨hk1, hk2⟩) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      rw [e0]
      pulls hp
      hcore hp
    · hC0 hp      -- 72
  · mloc hp      -- 73
  · mbr hp      -- 74
  · mloc hp      -- 75
  · mbr hp      -- 76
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
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    have hlim := (h.cpu k).lim (by omega)
    have hul := (h.cpu k).ul hp
    simp only [htf] at hlim ⊢
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      refine Inv.usedw h k _ _ rfl ?_ ?_ ?_ (by omega)
      · ecl hp
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply]; omega
    · simp only [hc, ite_false]
      mq hp      -- 82
  · mbr hp      -- 83
  · mloc hp      -- 84
  · mloc hp      -- 85
  · mloc hp      -- 86
  · mloc hp      -- 87
  · mloc hp      -- 88
  · mloc hp      -- 89
  · mbr hp      -- 90
  · mloc hp      -- 91
  · mbr hp      -- 92
  · step_simp hp prog_eq
    by_cases hc : s.g "fown" ((s.cpu k).l "f") = 0
    · simp only [hc, ite_true]
      have hz0 : s.g "fkind" ((s.cpu k).l "f") = 0 := Classical.byContradiction (fun e => by
        have := h.kz _ e; omega)
      have hbX := (h.cpu k).pb (Or.inr hp)
      refine Inv.fownw h k _ _ 1 rfl (by omega) (fun e => absurd e (by decide)) ?_ ?_ ?_
      · ecl hp
      · intro f hf
        pulls hp
        hcore hp
      · hC0 hp
    · simp only [hc, ite_false]
      mq hp      -- 93
  · mbr hp      -- 94
  · mloc hp      -- 95
  · mloc hp      -- 96
  · mloc hp      -- 97
  · mbr hp      -- 98
  · mloc hp      -- 99
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_100 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 100 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 120) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 100 .. 120 with hp
  · omega
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hpos := h.used_pos k (by simp [chg, chgP, decP, hp])
    have hlm := h.lm
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      rw [hc] at hpos hlm
      refine Inv.usedw h k _ _ rfl ?_ ?_ ?_ (by omega)
      · ecl hp
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply]; omega
    · simp only [hc, ite_false]
      mq hp      -- 100
  · mbr hp      -- 101
  · mloc hp      -- 102
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hpos := h.used_pos k (by simp [chg, chgP, decP, hp])
    have hlm := h.lm
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      rw [hc] at hpos hlm
      refine Inv.usedw h k _ _ rfl ?_ ?_ ?_ (by omega)
      · ecl hp
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply]; omega
    · simp only [hc, ite_false]
      mq hp      -- 103
  · mloc hp      -- 104
  · mloc hp      -- 105
  · mloc hp      -- 106
  · step_simp hp prog_eq
    have hx := (h.cpu k).m13 (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    have hk0 := (h.cpu k).z3 (by omega) hx
    refine Inv.kindw h k _ _ 3 rfl hx hm (h.blank_slots (Or.inl hk0)) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · rw [hk0]; simp [chg, chgP, decP, hp]      -- 107
  · step_simp hp prog_eq
    have a := (h.cpu k).m5 (by omega)
    have hh := (h.cpu k).hl (by omega)
    have b := (h.cpu k).m10 (by omega)
    have e0 := (h.cpu k).m12 (by omega)
    have hk1 : s.g "fkind" ((s.cpu k).l "rt") = 1 := by
      have := h.k1 ((s.cpu k).l "n") (by rw [a.1]; exact a.2)
      rwa [a.1] at this
    have hk2 : s.g "fkind" ((s.cpu k).l "lf") = 2 := by
      have := h.k2 (sl ((s.cpu k).l "rt") ((s.cpu k).l "hi")) (by rw [b.1]; exact b.2)
      have e2 : sl ((s.cpu k).l "rt") ((s.cpu k).l "hi") / 512 = (s.cpu k).l "rt" := by unfold sl; omega
      rw [e2, b.1, hk1] at this
      rcases this with ⟨_, x⟩ | ⟨x, _⟩
      · exact x
      · omega
    have hb := (h.kb _ (by rw [hk2]; decide)).2
    have hk3 := (h.cpu k).m13k hp
    have nb := (h.cpu k).nb (by omega)
    have hne : (s.cpu k).l "rt" ≠ (s.cpu k).l "lf" := fun e =>
      (h.root_only a.2 (by omega) a.1).2.1 _ (b.1.trans e.symm)
    have hj : (s.cpu k).l "rt" * 512 + (s.cpu k).l "hi" ≠ (s.cpu k).l "lf" * 512 + (s.cpu k).l "lo" := by omega
    refine Inv.slotw h k _ ((s.cpu k).l "lf") ((s.cpu k).l "lo") _ rfl b.2 hh.2 hb
      (Or.inr (Or.inr ⟨by simp [heldP, hp], by rw [a.1]; exact a.2, (s.cpu k).l "hi", hh.1, by rw [a.1]; exact b.1⟩))
      (fun _ => Or.inr ⟨hk2, hk3⟩) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      rw [e0]
      pulls hp
      hcore hp
    · hC0 hp      -- 108
  · mloc hp      -- 109
  · mloc hp      -- 110
  · mloc hp      -- 111
  · mloc hp      -- 112
  · mloc hp      -- 113
  · mloc hp      -- 114
  · mrel hp      -- 115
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
  · macq hp      -- 121
  · mbr hp      -- 122
  · mloc hp      -- 123
  · mloc hp      -- 124
  · mloc hp      -- 125
  · step_simp hp prog_eq
    have hk1 := h.k1 ((s.cpu k).l "n")
    have hkb := h.kb (s.g "proot" ((s.cpu k).l "n"))
    refine Inv.rootw h k _ 0 rfl (by simp [heldP, hp]) (fun e => absurd rfl e) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 126
  · mrel hp      -- 127
  · mbr hp      -- 128
  · mloc hp      -- 129
  · mbrw hp (intro hj; exact c_t2.2 _ (by omega))      -- 130
  · step_simp hp prog_eq
    have hx := (h.cpu k).t1 (by omega)
    have hm : (s.cpu k).l "rt" ∈ heldF (s.cpu k) := mem_rt (by omega)
    have hh := (h.cpu k).t3 hp
    have hb := (h.cpu k).hb _ hm
    have hk1 := (h.cpu k).t1k (by omega)
    have hk2 := h.k2 (sl ((s.cpu k).l "rt") ((s.cpu k).l "hi"))
    have e2 : sl ((s.cpu k).l "rt") ((s.cpu k).l "hi") / 512 = (s.cpu k).l "rt" := by unfold sl; omega
    rw [e2, hk1] at hk2
    have hkb := h.kb (s.g "slot" (sl ((s.cpu k).l "rt") ((s.cpu k).l "hi")))
    refine Inv.slotw h k _ ((s.cpu k).l "rt") ((s.cpu k).l "hi") 0 rfl hx hh hb (Or.inl hm)
      (fun e => absurd rfl e) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 131
  · mbr hp      -- 132
  · mloc hp      -- 133
  · mbrw hp (intro hj; exact c_t7.2 _ (by omega))      -- 134
  · step_simp hp prog_eq
    have hx := (h.cpu k).t6 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    have hh := (h.cpu k).t8 hp
    have hb := (h.cpu k).hb _ hm
    have hk1 := (h.cpu k).t6k (by omega)
    have hk2 := h.k2 (sl ((s.cpu k).l "lf") ((s.cpu k).l "lo"))
    have e2 : sl ((s.cpu k).l "lf") ((s.cpu k).l "lo") / 512 = (s.cpu k).l "lf" := by unfold sl; omega
    rw [e2, hk1] at hk2
    have hkb := h.kb (s.g "slot" (sl ((s.cpu k).l "lf") ((s.cpu k).l "lo")))
    refine Inv.slotw h k _ ((s.cpu k).l "lf") ((s.cpu k).l "lo") 0 rfl hx hh hb (Or.inl hm)
      (fun e => absurd rfl e) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 135
  · mbr hp      -- 136
  · step_simp hp prog_eq
    have hx := (h.cpu k).t11 (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    have hkd := (h.cpu k).t11k (by omega)
    have hne1 : (s.cpu k).l "rt" ≠ (s.cpu k).l "f" := fun e => by
      have := (h.cpu k).t1k (by omega); rw [e, hkd] at this; omega
    have hne2 : (s.cpu k).l "lf" ≠ (s.cpu k).l "f" := fun e => by
      have := (h.cpu k).t6k (by omega); rw [e, hkd] at this; omega
    refine Inv.kindw h k _ _ 0 rfl hx hm (h.blank_slots (Or.inr hkd)) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 137
  · step_simp hp prog_eq
    have hx := (h.cpu k).t11 (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    have hfo := h.held_fown hx hm
    have hkd := (h.cpu k).t12k hp
    refine Inv.fownw h k _ _ 0 rfl (by omega) (fun _ => hkd) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 138
  · mloc hp      -- 139
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_140 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 140 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 157) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 140 .. 157 with hp
  · omega
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hpos := h.used_pos k (by simp [chg, chgP, decP, hp])
    have hlm := h.lm
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      rw [hc] at hpos hlm
      refine Inv.usedw h k _ _ rfl ?_ ?_ ?_ (by omega)
      · ecl hp
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply]; omega
    · simp only [hc, ite_false]
      mq hp      -- 140
  · mbr hp      -- 141
  · mloc hp      -- 142
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hpos := h.used_pos k (by simp [chg, chgP, decP, hp])
    have hlm := h.lm
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      rw [hc] at hpos hlm
      refine Inv.usedw h k _ _ rfl ?_ ?_ ?_ (by omega)
      · ecl hp
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply]; omega
    · simp only [hc, ite_false]
      mq hp      -- 143
  · mloc hp      -- 144
  · mloc hp      -- 145
  · mlocw hp (exact ⟨by omega, fun j hj => by
      by_cases e : j = (s.cpu k).l "lo"
      · rw [e]; exact c_t9.2
      · exact c_t7.2 j (by omega)⟩)      -- 146
  · mloc hp      -- 147
  · step_simp hp prog_eq
    have hx := (h.cpu k).t6 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    have hkd := (h.cpu k).t6k (by omega)
    have hne1 : (s.cpu k).l "rt" ≠ (s.cpu k).l "lf" := fun e => by
      have := (h.cpu k).t1k (by omega); rw [e, hkd] at this; omega
    refine Inv.kindw h k _ _ 0 rfl hx hm ((h.cpu k).t10 (by omega)) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 148
  · step_simp hp prog_eq
    have hx := (h.cpu k).t6 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    have hfo := h.held_fown hx hm
    have hkd := (h.cpu k).t13k hp
    refine Inv.fownw h k _ _ 0 rfl (by omega) (fun _ => hkd) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 149
  · mloc hp      -- 150
  · mlocw hp (exact ⟨by omega, fun j hj => by
      by_cases e : j = (s.cpu k).l "hi"
      · rw [e]; exact c_t4.2
      · exact c_t2.2 j (by omega)⟩)      -- 151
  · mloc hp      -- 152
  · step_simp hp prog_eq
    have hx := (h.cpu k).t1 (by omega)
    have hm : (s.cpu k).l "rt" ∈ heldF (s.cpu k) := mem_rt (by omega)
    have hkd := (h.cpu k).t1k (by omega)
    refine Inv.kindw h k _ _ 0 rfl hx hm ((h.cpu k).t5 (by omega)) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 153
  · step_simp hp prog_eq
    have hx := (h.cpu k).t1 (by omega)
    have hm : (s.cpu k).l "rt" ∈ heldF (s.cpu k) := mem_rt (by omega)
    have hfo := h.held_fown hx hm
    have hkd := (h.cpu k).t14k hp
    refine Inv.fownw h k _ _ 0 rfl (by omega) (fun _ => hkd) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 154
  · mloc hp      -- 155
  · mloc hp      -- 156
  · omega

set_option maxRecDepth 100000 in
/-- Every instruction keeps the invariant. -/
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hend : 157 ≤ (s.cpu k).pc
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
  by_cases h157 : (s.cpu k).pc < 157
  · exact step_140 s k v h (by omega) h157
  omega

end Files.TmpfsPages
