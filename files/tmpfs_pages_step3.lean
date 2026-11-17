-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_pages_step2

/-!
# files/tmpfs_pages_step3.lean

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
theorem step_200 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 200 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 220) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 200 .. 220 with hp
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
      · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply]; omega
    · simp only [hc, ite_false]
      mq hp      -- 200
  · mbr hp      -- 201
  · mloc hp      -- 202
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hpos := h.used_pos k (by simp [chg, chgP, decP, hp])
    have hlm := h.lm
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      rw [hc] at hpos hlm
      refine Inv.usedw h k _ _ rfl ?_ ?_ ?_ (by omega)
      · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply]; omega
    · simp only [hc, ite_false]
      mq hp      -- 203
  · mloc hp      -- 204
  · mloc hp      -- 205
  · mlocw hp (exact ⟨by omega, by omega, fun i h1 h2 => if e : i = (s.cpu k).l "j" then (by rw [e]; exact c_pl3b.2) else c_pl2.2.2 i h1 (by omega)⟩)      -- 206
  · mloc hp      -- 207
  · mloc hp      -- 208
  · mloc hp      -- 209
  · mlocw hp (simp only [cutFrom] at *; split <;> refine ⟨by omega, by omega, fun j h1 h2 => absurd h2 (by omega)⟩)      -- 210
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); intro j h1 h2; show s.g "slot" _ = 0; rw [c_c2.1]; exact c_P2a.2.2 j h1 (by omega))      -- 211
  · step_simp hp prog_eq
    have a := (h.cpu k).c2 (by omega)
    have hj := (h.cpu k).c4 hp
    have hsb := h.slot_le4 (sl ((s.cpu k).l "rt") ((s.cpu k).l "h"))
    have hsb' : s.g "slot" ((s.cpu k).l "rt" * 512 + (s.cpu k).l "h") ≤ 4 := hsb
    have hk1 : s.g "fkind" ((s.cpu k).l "rt") = 1 := by
      have := h.k1 ((s.cpu k).l "n") (by rw [a.1]; exact a.2)
      rwa [a.1] at this
    have hb := (h.kb _ (by rw [hk1]; decide)).2
    have hP1' : (s.cpu k).l "lo" ≠ 0 → (s.cpu k).l "hi" < 512 →
        TailClear (s.g.set "slot" (sl ((s.cpu k).l "rt") ((s.cpu k).l "h")) 0) ((s.cpu k).l "n") ((s.cpu k).l "hi")
          ((s.cpu k).l "lo") := fun hl hh => by
      have p2 := (h.cpu k).P2a (by omega)
      have t := tc_slot_root h (m := (s.cpu k).l "n") (hh := (s.cpu k).l "h") (by have := (h.cpu k).nb (by omega); omega)
        (by rw [a.1]; exact a.2) (by simp only [cutFrom, hl, ite_false] at p2; omega) hj ((h.cpu k).P1 (by omega) hl hh)
      rwa [a.1] at t
    have hk2' : s.g "slot" (sl ((s.cpu k).l "rt") ((s.cpu k).l "h")) ≠ 0 →
        s.g "fkind" (s.g "slot" (sl ((s.cpu k).l "rt") ((s.cpu k).l "h"))) = 2 := fun e => by
      have := h.k2 _ e
      have e2 : sl ((s.cpu k).l "rt") ((s.cpu k).l "h") / 512 = (s.cpu k).l "rt" := by unfold sl; omega
      rw [e2, hk1] at this
      rcases this with ⟨_, x⟩ | ⟨x, _⟩
      · exact x
      · omega
    refine Inv.slotw h k _ ((s.cpu k).l "rt") ((s.cpu k).l "h") 0 rfl a.2 hj hb
      (Or.inr (Or.inl ⟨by simp [heldP, hp], a.1⟩))
      (fun e => absurd rfl e) (zp_slot_clear h _ (by unfold sl; omega)) ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_slot_clear h (by first | omega | (unfold sl; omega)) (c_zz ‹_›)) | ((intro hh3; exact hP1' ‹_› hh3)) | ((refine ⟨c_P2a.1, c_P2a.2.1, fun j h1 h2 => ?_⟩; simp only [show ¬ ((s.cpu k).l "rt" * 512 + j = (s.cpu k).l "rt" * 512 + (s.cpu k).l "h") by omega, ite_false]; exact c_P2a.2.2 j h1 h2)) | (exact hk2' ‹_›)
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 212
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); first | (intro j h1 h2; exact c_ws ‹_› j (by omega) h2) | (exact c_ws ‹_› _ (by omega) ‹_›))      -- 213
  · mbr hp      -- 214
  · mloc hp      -- 215
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); first | (intro hi; exact c_c7.2 _ (by omega)) | (intro i hi; exact c_c7.2 i (by omega)))      -- 216
  · step_simp hp prog_eq
    have hx := (h.cpu k).c6 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    have hh := (h.cpu k).c7a hp
    have hb := (h.cpu k).hb _ hm
    have hk1 := (h.cpu k).c6k (by omega)
    have hk2 := h.k2 (sl ((s.cpu k).l "lf") ((s.cpu k).l "j"))
    have e2 : sl ((s.cpu k).l "lf") ((s.cpu k).l "j") / 512 = (s.cpu k).l "lf" := by unfold sl; omega
    rw [e2, hk1] at hk2
    have hkb := h.kb (s.g "slot" (sl ((s.cpu k).l "lf") ((s.cpu k).l "j")))
    have hP1' : (s.cpu k).l "lo" ≠ 0 → (s.cpu k).l "hi" < 512 →
        TailClear (s.g.set "slot" (sl ((s.cpu k).l "lf") ((s.cpu k).l "j")) 0) ((s.cpu k).l "n") ((s.cpu k).l "hi")
          ((s.cpu k).l "lo") := fun hl hhi => tc_slot_hand h hx hm hh hhi ((h.cpu k).P1 (by omega) hl hhi)
    have hrl2 : ∀ j', j' < 512 → ¬ ((s.cpu k).l "rt" * 512 + j' = (s.cpu k).l "lf" * 512 + (s.cpu k).l "j") :=
      fun j' hj' e => by
        have c2 := (h.cpu k).c2 (by omega)
        have nb := (h.cpu k).nb (by omega)
        exact (h.held_only hx hm).1 ((s.cpu k).l "n") (by omega) (by rw [c2.1]; exact (sl_inj hj' hh e).1)
    refine Inv.slotw h k _ ((s.cpu k).l "lf") ((s.cpu k).l "j") 0 rfl hx hh hb (Or.inl hm)
      (fun e => absurd rfl e) (zp_slot_clear h _ (by unfold sl; omega)) ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_slot_clear h (by first | omega | (unfold sl; omega)) (c_zz ‹_›)) | ((intro hh3; exact hP1' ‹_› hh3)) | ((refine ⟨c_P2a.1, c_P2a.2.1, fun j h1 h2 => ?_⟩; simp only [hrl2 j (by omega), ite_false]; exact c_P2a.2.2 j h1 h2))
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 217
  · mbr hp      -- 218
  · step_simp hp prog_eq
    have hx := (h.cpu k).c7c (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    have hkd := (h.cpu k).c7k (by omega)
    have hne2 : (s.cpu k).l "lf" ≠ (s.cpu k).l "f" := fun e => by
      have := (h.cpu k).c6k (by omega); rw [e, hkd] at this; omega
    refine Inv.kindw h k _ _ 0 rfl hx hm (h.blank_slots (Or.inr hkd)) ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
    · hF0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 219
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_220 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 220 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 240) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 220 .. 240 with hp
  · omega
  · step_simp hp prog_eq
    have hx := (h.cpu k).c7c (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    refine Inv.dirtyw h k _ _ 0 rfl hx (Or.inl hm) (by omega) (fun _ => rfl) (zp_dirty_zero h _) ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_dirty_zero (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
    · hF0 hp
    · hC0 hp      -- 220
  · step_simp hp prog_eq
    have hx := (h.cpu k).c7c (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    have hfo := h.held_fown hx hm
    have hkd := (h.cpu k).c7z (by omega)
    have hdd := (h.cpu k).c7d hp
    refine Inv.fownw h k _ _ 0 rfl (by omega) (fun _ => hkd) (fun _ => hdd) ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 221
  · mloc hp      -- 222
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hpos := h.used_pos k (by simp [chg, chgP, decP, hp])
    have hlm := h.lm
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      rw [hc] at hpos hlm
      refine Inv.usedw h k _ _ rfl ?_ ?_ ?_ (by omega)
      · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply]; omega
    · simp only [hc, ite_false]
      mq hp      -- 223
  · mbr hp      -- 224
  · mloc hp      -- 225
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hpos := h.used_pos k (by simp [chg, chgP, decP, hp])
    have hlm := h.lm
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      rw [hc] at hpos hlm
      refine Inv.usedw h k _ _ rfl ?_ ?_ ?_ (by omega)
      · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply]; omega
    · simp only [hc, ite_false]
      mq hp      -- 226
  · mloc hp      -- 227
  · mloc hp      -- 228
  · mlocw hp (exact ⟨by omega, fun i hi => if e : i = (s.cpu k).l "j" then (by rw [e]; exact c_c7b.2) else c_c7.2 i (by omega)⟩)      -- 229
  · mloc hp      -- 230
  · step_simp hp prog_eq
    have hx := (h.cpu k).c6 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    have hkd := (h.cpu k).c6k (by omega)
    refine Inv.kindw h k _ _ 1 rfl hx hm ((h.cpu k).c8 (Or.inl hp)) ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
    · hF0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 231
  · mloc hp      -- 232
  · mlocw hp (first | (intro j h1 h2; exact c_ws ‹_› j (by omega) h2) | (exact c_ws ‹_› _ (by omega) ‹_›))      -- 233
  · step_simp hp prog_eq
    have hw := (h.cpu k).c9 hp
    have hwm : (s.cpu k).l "w" ∈ heldF (s.cpu k) := mem_w (by omega)
    have hwk := (h.cpu k).wk (by omega) hw
    have hlk := (h.cpu k).c6k (by omega)
    have hhh := (h.cpu k).c5 (by omega)
    have hb := (h.cpu k).hb _ hwm
    have ho := h.held_only hw hwm
    have e0 := (h.cpu k).ws (by omega) hw _ (Nat.le_refl _) hhh.1
    have hP1' : (s.cpu k).l "lo" ≠ 0 → (s.cpu k).l "hi" < 512 →
        TailClear (s.g.set "slot" (sl ((s.cpu k).l "w") ((s.cpu k).l "h")) ((s.cpu k).l "lf")) ((s.cpu k).l "n")
          ((s.cpu k).l "hi") ((s.cpu k).l "lo") := fun hl hhi =>
      tc_slot_hand h hw hwm hhh.1 hhi ((h.cpu k).P1 (by omega) hl hhi)
    have hrw : ∀ j', j' < 512 → ¬ ((s.cpu k).l "rt" * 512 + j' = (s.cpu k).l "w" * 512 + (s.cpu k).l "h") :=
      fun j' hj' e => by
        have c2 := (h.cpu k).c2 (by omega)
        have nb := (h.cpu k).nb (by omega)
        exact ho.1 ((s.cpu k).l "n") (by omega) (by rw [c2.1]; exact (sl_inj hj' hhh.1 e).1)
    refine Inv.slotw h k _ ((s.cpu k).l "w") ((s.cpu k).l "h") _ rfl hw hhh.1 hb (Or.inl hwm)
      (fun _ => Or.inl ⟨hwk, hlk⟩) (zp_slot_free h _ _ _ hw hhh.1 ho.1 ho.2.1) ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_slot_free h hw hhh.1 ho.1 ho.2.1 (c_zz ‹_›)) | ((intro hh3; exact hP1' ‹_› hh3)) | ((refine ⟨c_P2a.1, c_P2a.2.1, fun j h1 h2 => ?_⟩; simp only [hrw j (by omega), ite_false]; exact c_P2a.2.2 j h1 h2)) | ((simp only [hrw _ c_c5.1, ite_false]; exact c_c5)) | ((intro j h1 h2; simp only [show ¬ ((s.cpu k).l "w" * 512 + j = (s.cpu k).l "w" * 512 + (s.cpu k).l "h") by omega, ite_false]; exact c_ws hw j (by omega) h2))
    · intro f hf
      rw [e0]
      pulls hp
      hcore hp
    · hC0 hp      -- 234
  · mloc hp      -- 235
  · mlocw hp (simp only [cutFrom, upd_apply, String.reduceEq, ite_false] at *; first | exact ⟨by omega, by omega, fun j h1 h2 => if e : j = (s.cpu k).l "h" then (by rw [e]; exact c_c5.2) else c_P2a.2.2 j h1 (by omega)⟩ | (intro j h1 h2; exact c_ws2 ‹_› j (by omega) h2) | exact c_ws2 ‹_› _ (by omega) ‹_›)      -- 236
  · mloc hp      -- 237
  · mloc hp      -- 238
  · mloc hp      -- 239
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_240 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 240 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 260) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 240 .. 260 with hp
  · omega
  · mlocw hp (simp only [cutFrom] at *; first | exact c_P2b ‹_› | exact c_P1 ‹_› ‹_›)      -- 240
  · mlocw hp (first | exact zpat_cut h c_tlo c_tpg c_tns c_P1 c_P2b c_zz | exact zpat_cut h c_tlo c_tpg c_tns c_P1 c_P2b c_zz _)      -- 241
  · step_simp hp prog_eq
    refine Inv.sizew h k _ _ rfl (by simp [heldP, hp]) ((h.cpu k).zpn hp) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · hC0 hp      -- 242
  · mloc hp      -- 243
  · mrel hp      -- 244
  · mbr hp      -- 245
  · mloc hp      -- 246
  · mbrw hp (intro hj; exact c_t2.2 _ (by omega))      -- 247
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
      (fun e => absurd rfl e) (zp_slot_clear h _ (by unfold sl; omega)) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 248
  · mbr hp      -- 249
  · mloc hp      -- 250
  · mbrw hp (intro hj; exact c_t7.2 _ (by omega))      -- 251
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
      (fun e => absurd rfl e) (zp_slot_clear h _ (by unfold sl; omega)) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 252
  · mbr hp      -- 253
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
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 254
  · step_simp hp prog_eq
    have hx := (h.cpu k).t11 (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    refine Inv.dirtyw h k _ _ 0 rfl hx (Or.inl hm) (by omega) (fun _ => rfl) (zp_dirty_zero h _) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · hC0 hp      -- 255
  · step_simp hp prog_eq
    have hx := (h.cpu k).t11 (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    have hfo := h.held_fown hx hm
    have hkd := (h.cpu k).t12k (by omega)
    have hdd := (h.cpu k).t12d hp
    refine Inv.fownw h k _ _ 0 rfl (by omega) (fun _ => hkd) (fun _ => hdd) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 256
  · mloc hp      -- 257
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
      mq hp      -- 258
  · mbr hp      -- 259
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_260 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 260 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 277) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 260 .. 277 with hp
  · omega
  · mloc hp      -- 260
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
      mq hp      -- 261
  · mloc hp      -- 262
  · mloc hp      -- 263
  · mlocw hp (exact ⟨by omega, fun j hj => by
      by_cases e : j = (s.cpu k).l "lo"
      · rw [e]; exact c_t9.2
      · exact c_t7.2 j (by omega)⟩)      -- 264
  · mloc hp      -- 265
  · step_simp hp prog_eq
    have hx := (h.cpu k).t6 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    have hkd := (h.cpu k).t6k (by omega)
    have hne1 : (s.cpu k).l "rt" ≠ (s.cpu k).l "lf" := fun e => by
      have := (h.cpu k).t1k (by omega); rw [e, hkd] at this; omega
    refine Inv.kindw h k _ _ 0 rfl hx hm ((h.cpu k).t10 (by omega)) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 266
  · step_simp hp prog_eq
    have hx := (h.cpu k).t6 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    refine Inv.dirtyw h k _ _ 0 rfl hx (Or.inl hm) (by omega) (fun _ => rfl) (zp_dirty_zero h _) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · hC0 hp      -- 267
  · step_simp hp prog_eq
    have hx := (h.cpu k).t6 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    have hfo := h.held_fown hx hm
    have hkd := (h.cpu k).t13k (by omega)
    have hdd := (h.cpu k).t13d hp
    refine Inv.fownw h k _ _ 0 rfl (by omega) (fun _ => hkd) (fun _ => hdd) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 268
  · mloc hp      -- 269
  · mlocw hp (exact ⟨by omega, fun j hj => by
      by_cases e : j = (s.cpu k).l "hi"
      · rw [e]; exact c_t4.2
      · exact c_t2.2 j (by omega)⟩)      -- 270
  · mloc hp      -- 271
  · step_simp hp prog_eq
    have hx := (h.cpu k).t1 (by omega)
    have hm : (s.cpu k).l "rt" ∈ heldF (s.cpu k) := mem_rt (by omega)
    have hkd := (h.cpu k).t1k (by omega)
    refine Inv.kindw h k _ _ 0 rfl hx hm ((h.cpu k).t5 (by omega)) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 272
  · step_simp hp prog_eq
    have hx := (h.cpu k).t1 (by omega)
    have hm : (s.cpu k).l "rt" ∈ heldF (s.cpu k) := mem_rt (by omega)
    refine Inv.dirtyw h k _ _ 0 rfl hx (Or.inl hm) (by omega) (fun _ => rfl) (zp_dirty_zero h _) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · hC0 hp      -- 273
  · step_simp hp prog_eq
    have hx := (h.cpu k).t1 (by omega)
    have hm : (s.cpu k).l "rt" ∈ heldF (s.cpu k) := mem_rt (by omega)
    have hfo := h.held_fown hx hm
    have hkd := (h.cpu k).t14k (by omega)
    have hdd := (h.cpu k).t14d hp
    refine Inv.fownw h k _ _ 0 rfl (by omega) (fun _ => hkd) (fun _ => hdd) ?_ ?_ ?_
    · ecl hp
    · intro f hf
      pulls hp
      hcore hp
    · hC0 hp      -- 274
  · mloc hp      -- 275
  · mloc hp      -- 276
  · omega

set_option maxRecDepth 100000 in
/-- Every instruction keeps the invariant. -/
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hend : 277 ≤ (s.cpu k).pc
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
  by_cases h220 : (s.cpu k).pc < 220
  · exact step_200 s k v h (by omega) h220
  by_cases h240 : (s.cpu k).pc < 240
  · exact step_220 s k v h (by omega) h240
  by_cases h260 : (s.cpu k).pc < 260
  · exact step_240 s k v h (by omega) h260
  by_cases h277 : (s.cpu k).pc < 277
  · exact step_260 s k v h (by omega) h277
  omega

end Files.TmpfsPages
