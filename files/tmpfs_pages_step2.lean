-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_pages_step

/-!
# files/tmpfs_pages_step2.lean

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
theorem step_100 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 100 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 120) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 100 .. 120 with hp
  · omega
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hq := h.used_pos k (by simp [chg, chgP, decP, hp])
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
      · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
      · ecl hp
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
      · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega
    · simp only [hc, ite_false]
      mq hp      -- 100
  · mbr hp      -- 101
  · mloc hp      -- 102
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hq := h.used_pos k (by simp [chg, chgP, decP, hp])
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
      · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
      · ecl hp
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
      · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega
    · simp only [hc, ite_false]
      mq hp      -- 103
  · mloc hp      -- 104
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
    · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
    · ecl hp
    · hF0 hp
    · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
    · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega      -- 105
  · mloc hp      -- 106
  · mloc hp      -- 107
  · step_simp hp prog_eq
    have hx := (h.cpu k).m13 (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    have hk0 := (h.cpu k).z3 (by omega) hx
    refine Inv.kindw h k _ _ 3 rfl hx hm (h.blank_slots (Or.inl hk0)) ?_ ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · room0 hp
    · rw [hk0]; simp [chg, chgP, decP, hp]      -- 108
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
      (fun _ => Or.inr ⟨hk2, hk3⟩)
      (zp_slot_page h _ _ _ b.2 hh.2 ⟨_, b.1⟩ ((h.cpu k).zd (by omega) ((h.cpu k).m13 (Or.inr hp)))) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      rw [e0]
      pulls hp
      hcore hp
    · hC0 hp      -- 109
  · mloc hp      -- 110
  · mloc hp      -- 111
  · mloc hp      -- 112
  · mloc hp      -- 113
  · mloc hp      -- 114
  · mloc hp      -- 115
  · mbr hp      -- 116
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
  · mloc hp      -- 121
  · mloc hp      -- 122
  · mloc hp      -- 123
  · mloc hp      -- 124
  · mbr hp      -- 125
  · step_simp hp prog_eq
    have hw := (h.cpu k).w8 hp
    refine Inv.sizew h k _ _ rfl (by simp [heldP, hp]) (zpat_mono (by omega) (h.zp _)) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · hC0 hp      -- 126
  · mloc hp      -- 127
  · mloc hp      -- 128
  · mbr hp      -- 129
  · step_simp hp prog_eq
    have a := (h.cpu k).w1 (by omega)
    have e := (h.cpu k).w2 (by omega)
    have h5 := (h.cpu k).w5 (by omega)
    have h6 := (h.cpu k).w6 (by omega)
    have h9 := (h.cpu k).w9 (by omega)
    have ep : pathF s.g ((s.cpu k).l "n") ((s.cpu k).l "hi") ((s.cpu k).l "lo") = (s.cpu k).l "f" := by
      unfold pathF; rw [a.2.2.1, a.2.2.2.2.1, e]
    have hz : (s.cpu k).l "f" ≠ 0 := by rw [e]; exact a.2.2.2.2.2.2
    have hzp := zp_dirty_page h _ _ _ ((s.cpu k).l "in" + (s.cpu k).l "k") a.1 a.2.1 (by rw [ep]; exact hz)
      (Or.inr (by omega))
    rw [ep] at hzp
    refine Inv.dirtyw h k _ _ _ rfl hz (Or.inr ⟨by simp [heldP, hp], _, _, a.1, a.2.1, ep⟩) (by omega)
      (fun e0 => absurd (h.slot_fown hz e.symm) (by omega)) hzp ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · hC0 hp      -- 130
  · mloc hp      -- 131
  · mloc hp      -- 132
  · mrel hp      -- 133
  · mloc hp      -- 134
  · mloc hp      -- 135
  · mloc hp      -- 136
  · mloc hp      -- 137
  · mbr hp      -- 138
  · macq hp      -- 139
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_140 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 140 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 160) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 140 .. 160 with hp
  · omega
  · mbr hp      -- 140
  · mloc hp      -- 141
  · mloc hp      -- 142
  · mloc hp      -- 143
  · mloc hp      -- 144
  · mloc hp      -- 145
  · mbr hp      -- 146
  · step_simp hp prog_eq
    have hk1 := h.k1 ((s.cpu k).l "n")
    have hkb := h.kb (s.g "proot" ((s.cpu k).l "n"))
    refine Inv.rootw h k _ 0 rfl (by simp [heldP, hp]) (fun e => absurd rfl e)
      (fun i hi => h.slot0 _ (by unfold sl; omega)) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 147
  · step_simp hp prog_eq
    have hd := (h.cpu k).dz (Or.inl hp)
    refine Inv.sizew h k _ _ rfl (by simp [heldP, hp]) (zpat_none h hd) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · hC0 hp      -- 148
  · mloc hp      -- 149
  · mbr hp      -- 150
  · mloc hp      -- 151
  · mloc hp      -- 152
  · mbr hp      -- 153
  · mloc hp      -- 154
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
  · mloc hp      -- 160
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); first | exact zpat_mono (sz := s.g "psize" ((s.cpu k).l "n")) (sz' := (s.cpu k).l "ns") (by omega) (h.zp _) | exact zpat_mono (sz := s.g "psize" ((s.cpu k).l "n")) (sz' := (s.cpu k).l "ns") (by omega) (h.zp _) _)      -- 161
  · mbr hp      -- 162
  · mloc hp      -- 163
  · mloc hp      -- 164
  · mbr hp      -- 165
  · mloc hp      -- 166
  · mloc hp      -- 167
  · mloc hp      -- 168
  · mloc hp      -- 169
  · mbrw hp (first | exact of_decide_eq_true hc.1 | (refine pp_none ?_; intro a b ha hb e; exfalso; rcases Nat.lt_or_ge ((s.cpu k).l "hi") 512 with hh3 | hh3 <;> first | (have := hc (decide_eq_true hh3); simp [c_tpp.2] at this) | omega))      -- 170
  · mloc hp      -- 171
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); exact pp_none (fun a b ha hb e => Classical.byContradiction (fun hne => (h.path_links (m := (s.cpu k).l "n") ha hb hne).1 (by omega))))      -- 172
  · mloc hp      -- 173
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); refine pp_none (fun a b ha hb e => ?_); obtain ⟨ea, eb⟩ := pp_at hb c_tpp.2 e c_tpp.1; subst ea; subst eb; unfold pathF; rw [c_z172.1, ← c_z173, show (s.cpu k).l "lf" = 0 by omega]; exact h.slot0 _ (by first | omega | (unfold sl; omega)))      -- 174
  · mloc hp      -- 175
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); refine pp_none (fun a b ha hb e => ?_); obtain ⟨ea, eb⟩ := pp_at hb c_tpp.2 e c_tpp.1; subst ea; subst eb; unfold pathF; rw [c_z172.1, c_z174.1, ← c_z175]; omega)      -- 176
  · step_simp hp prog_eq
    have a := (h.cpu k).z172 (by omega)
    have b := (h.cpu k).z174 (by omega)
    have c := (h.cpu k).z176 hp
    have hb0 := (h.cpu k).zb (by omega)
    have pp := (h.cpu k).tpp (by omega)
    have hzz := (h.cpu k).tzz (by omega)
    have hns := ((h.cpu k).tns (by omega)).2 hzz
    have hsh := (h.cpu k).tsh (by omega)
    have hz4 := (h.cpu k).tz (by omega)
    have ep : pathF s.g ((s.cpu k).l "n") ((s.cpu k).l "hi") ((s.cpu k).l "lo") = (s.cpu k).l "f" := by
      unfold pathF; rw [a.1, b.1, c.1]
    have hzp := zp_dirty_page h _ _ _ ((s.cpu k).l "z") hb0 pp.2 (by rw [ep]; exact c.2) (Or.inr (by omega))
    rw [ep] at hzp
    have hpp := pp_dirty_page (s := s) (m := (s.cpu k).l "n") (z := (s.cpu k).l "z") hb0 pp.2 pp.1
    rw [ep] at hpp
    refine Inv.dirtyw h k _ _ _ rfl c.2 (Or.inr ⟨by simp [heldP, hp], _, _, hb0, pp.2, ep⟩) (by omega)
      (fun e0 => absurd (h.slot_fown c.2 c.1) (by omega)) hzp ?_ ?_ ?_
    · (ecl hp) <;> first | (exact hpp)
    · hF0 hp
    · hC0 hp      -- 177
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
  · mloc hp      -- 182
  · mloc hp      -- 183
  · mloc hp      -- 184
  · mloc hp      -- 185
  · mbrw hp (first | exact of_decide_eq_true hc.1 | (intro hh3; exfalso; have := hc (decide_eq_true hh3); simp [c_tlo] at this) | (exfalso; have := hc (decide_eq_true ‹_›); simp [c_tlo] at this))      -- 186
  · mloc hp      -- 187
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); have er : s.g "proot" ((s.cpu k).l "n") = 0 := (by omega); first | exact rc_noroot h er | (intro hh3; exact tc_noroot h hh3 er))      -- 188
  · mloc hp      -- 189
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); simp only [cutFrom] at *; split <;> refine ⟨by omega, by omega, fun j h1 h2 => absurd h2 (by omega)⟩)      -- 190
  · mloc hp      -- 191
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); intro _ i h1 h2; show pathF s.g _ _ _ = 0; unfold pathF; rw [c_c2.1, ← c_pl1b, show (s.cpu k).l "lf" = 0 by omega]; exact h.slot0 _ (by first | omega | (unfold sl; omega)))      -- 192
  · mlocw hp (exact ⟨Nat.le_refl _, by omega, fun i h1 h2 => absurd h2 (by omega)⟩)      -- 193
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); intro _ i h1 h2; show pathF s.g _ _ _ = 0; unfold pathF; rw [c_c2.1, c_pl1c.1]; exact c_pl2.2.2 i h1 (by omega))      -- 194
  · step_simp hp prog_eq
    have a := (h.cpu k).c2 (by omega)
    have hb0 := (h.cpu k).cb (by omega)
    have b := (h.cpu k).pl1c (by omega)
    have hj := (h.cpu k).pl3 hp
    have hsb := h.slot_le4 (sl ((s.cpu k).l "lf") ((s.cpu k).l "j"))
    have hsb' : s.g "slot" ((s.cpu k).l "lf" * 512 + (s.cpu k).l "j") ≤ 4 := hsb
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
    have hrl : (s.cpu k).l "rt" ≠ (s.cpu k).l "lf" := fun e => by rw [e, hk2] at hk1; omega
    have hjne : ¬ ((s.cpu k).l "rt" * 512 + (s.cpu k).l "hi" = (s.cpu k).l "lf" * 512 + (s.cpu k).l "j") :=
      fun e => hrl (sl_inj hb0 hj e).1
    have hk3 : s.g "slot" (sl ((s.cpu k).l "lf") ((s.cpu k).l "j")) ≠ 0 →
        s.g "fkind" (s.g "slot" (sl ((s.cpu k).l "lf") ((s.cpu k).l "j"))) = 3 := fun e => by
      have := h.k2 _ e
      have e2 : sl ((s.cpu k).l "lf") ((s.cpu k).l "j") / 512 = (s.cpu k).l "lf" := by unfold sl; omega
      rw [e2, hk2] at this
      rcases this with ⟨x, _⟩ | ⟨_, x⟩
      · omega
      · exact x
    refine Inv.slotw h k _ ((s.cpu k).l "lf") ((s.cpu k).l "j") 0 rfl b.2 hj hb
      (Or.inr (Or.inr ⟨by simp [heldP, hp], by rw [a.1]; exact a.2, (s.cpu k).l "hi", hb0, by rw [a.1]; exact b.1⟩))
      (fun e => absurd rfl e) (zp_slot_clear h _ (by unfold sl; omega)) ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_slot_clear h (by first | omega | (unfold sl; omega)) (c_zz ‹_›)) | ((simp only [hjne, ite_false]; exact c_pl1c)) | (exact hk3 ‹_›)
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 195
  · mbr hp      -- 196
  · step_simp hp prog_eq
    have hx := (h.cpu k).pl4 (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    have hkd := (h.cpu k).pl4k (by omega)
    refine Inv.kindw h k _ _ 0 rfl hx hm (h.blank_slots (Or.inr hkd)) ?_ ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
    · hF0 hp
    · room0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 197
  · step_simp hp prog_eq
    have hx := (h.cpu k).pl4 (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    refine Inv.dirtyw h k _ _ 0 rfl hx (Or.inl hm) (by omega) (fun _ => rfl) (zp_dirty_zero h _) ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_dirty_zero (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
    · hF0 hp
    · hC0 hp      -- 198
  · step_simp hp prog_eq
    have hx := (h.cpu k).pl4 (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    have hfo := h.held_fown hx hm
    have hkd := (h.cpu k).pl4z (by omega)
    have hdd := (h.cpu k).pl4d hp
    refine Inv.fownw h k _ _ 0 rfl (by omega) (fun _ => hkd) (fun _ => hdd) ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 199
  · omega

end Files.TmpfsPages
