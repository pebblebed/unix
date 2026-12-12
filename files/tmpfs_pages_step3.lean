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
  · mloc hp      -- 200
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hq := h.used_pos k (by simp [chg, chgP, decP, hp])
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
      · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
      · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
      · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega
    · simp only [hc, ite_false]
      mq hp      -- 201
  · mbr hp      -- 202
  · mloc hp      -- 203
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hq := h.used_pos k (by simp [chg, chgP, decP, hp])
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
      · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
      · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
      · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega
    · simp only [hc, ite_false]
      mq hp      -- 204
  · mloc hp      -- 205
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
    · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
    · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
    · hF0 hp
    · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
    · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega      -- 206
  · mloc hp      -- 207
  · mlocw hp (exact ⟨by omega, by omega, fun i h1 h2 => if e : i = (s.cpu k).l "j" then (by rw [e]; exact c_pl3b.2) else c_pl2.2.2 i h1 (by omega)⟩)      -- 208
  · mloc hp      -- 209
  · mloc hp      -- 210
  · mloc hp      -- 211
  · mlocw hp (simp only [cutFrom] at *; split <;> refine ⟨by omega, by omega, fun j h1 h2 => absurd h2 (by omega)⟩)      -- 212
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); intro j h1 h2; show s.g "slot" _ = 0; rw [c_c2.1]; exact c_P2a.2.2 j h1 (by omega))      -- 213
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
    · hC0 hp      -- 214
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); first | (intro j h1 h2; exact c_ws ‹_› j (by omega) h2) | (exact c_ws ‹_› _ (by omega) ‹_›))      -- 215
  · mbr hp      -- 216
  · mloc hp      -- 217
  · mbrw hp ((try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc); first | (intro hi; exact c_c7.2 _ (by omega)) | (intro i hi; exact c_c7.2 i (by omega)))      -- 218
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
    · hC0 hp      -- 219
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_220 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 220 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 240) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 220 .. 240 with hp
  · omega
  · mbr hp      -- 220
  · step_simp hp prog_eq
    have hx := (h.cpu k).c7c (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    have hkd := (h.cpu k).c7k (by omega)
    have hne2 : (s.cpu k).l "lf" ≠ (s.cpu k).l "f" := fun e => by
      have := (h.cpu k).c6k (by omega); rw [e, hkd] at this; omega
    refine Inv.kindw h k _ _ 0 rfl hx hm (h.blank_slots (Or.inr hkd)) ?_ ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
    · hF0 hp
    · room0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 221
  · step_simp hp prog_eq
    have hx := (h.cpu k).c7c (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    refine Inv.dirtyw h k _ _ 0 rfl hx (Or.inl hm) (by omega) (fun _ => rfl) (zp_dirty_zero h _) ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_dirty_zero (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
    · hF0 hp
    · hC0 hp      -- 222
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
    · hC0 hp      -- 223
  · mloc hp      -- 224
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hq := h.used_pos k (by simp [chg, chgP, decP, hp])
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
      · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
      · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
      · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega
    · simp only [hc, ite_false]
      mq hp      -- 225
  · mbr hp      -- 226
  · mloc hp      -- 227
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hq := h.used_pos k (by simp [chg, chgP, decP, hp])
    by_cases hc : s.g "used" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
      · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
      · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
      · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega
    · simp only [hc, ite_false]
      mq hp      -- 228
  · mloc hp      -- 229
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
    · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
    · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
    · hF0 hp
    · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
    · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega      -- 230
  · mloc hp      -- 231
  · mlocw hp (exact ⟨by omega, fun i hi => if e : i = (s.cpu k).l "j" then (by rw [e]; exact c_c7b.2) else c_c7.2 i (by omega)⟩)      -- 232
  · mloc hp      -- 233
  · step_simp hp prog_eq
    have hx := (h.cpu k).c6 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    have hkd := (h.cpu k).c6k (by omega)
    refine Inv.kindw h k _ _ 1 rfl hx hm ((h.cpu k).c8 (Or.inl hp)) ?_ ?_ ?_ ?_
    · (ecl hp) <;> first | (exact pp_set_other (by decide) (by decide) (by decide) (c_zz ‹_›)) | ((intro hh3; exact tc_set_other (by decide) (by decide) (c_P1 ‹_› hh3)))
    · hF0 hp
    · room0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 234
  · mloc hp      -- 235
  · mlocw hp (first | (intro j h1 h2; exact c_ws ‹_› j (by omega) h2) | (exact c_ws ‹_› _ (by omega) ‹_›))      -- 236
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
    · hC0 hp      -- 237
  · mloc hp      -- 238
  · mlocw hp (simp only [cutFrom, upd_apply, String.reduceEq, ite_false] at *; first | exact ⟨by omega, by omega, fun j h1 h2 => if e : j = (s.cpu k).l "h" then (by rw [e]; exact c_c5.2) else c_P2a.2.2 j h1 (by omega)⟩ | (intro j h1 h2; exact c_ws2 ‹_› j (by omega) h2) | exact c_ws2 ‹_› _ (by omega) ‹_›)      -- 239
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_240 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 240 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 260) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 240 .. 260 with hp
  · omega
  · mloc hp      -- 240
  · mloc hp      -- 241
  · mloc hp      -- 242
  · mlocw hp (simp only [cutFrom] at *; first | exact c_P2b ‹_› | exact c_P1 ‹_› ‹_›)      -- 243
  · mlocw hp (first | exact zpat_cut h c_tlo c_tpg c_tns c_P1 c_P2b c_zz | exact zpat_cut h c_tlo c_tpg c_tns c_P1 c_P2b c_zz _)      -- 244
  · step_simp hp prog_eq
    refine Inv.sizew h k _ _ rfl (by simp [heldP, hp]) ((h.cpu k).zpn hp) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · hC0 hp      -- 245
  · mloc hp      -- 246
  · mrel hp      -- 247
  · mbr hp      -- 248
  · mloc hp      -- 249
  · mbrw hp (intro hj; exact c_t2.2 _ (by omega))      -- 250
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
    · hC0 hp      -- 251
  · mbr hp      -- 252
  · mloc hp      -- 253
  · mbrw hp (intro hj; exact c_t7.2 _ (by omega))      -- 254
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
    · hC0 hp      -- 255
  · mbr hp      -- 256
  · step_simp hp prog_eq
    have hx := (h.cpu k).t11 (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    have hkd := (h.cpu k).t11k (by omega)
    have hne1 : (s.cpu k).l "rt" ≠ (s.cpu k).l "f" := fun e => by
      have := (h.cpu k).t1k (by omega); rw [e, hkd] at this; omega
    have hne2 : (s.cpu k).l "lf" ≠ (s.cpu k).l "f" := fun e => by
      have := (h.cpu k).t6k (by omega); rw [e, hkd] at this; omega
    refine Inv.kindw h k _ _ 0 rfl hx hm (h.blank_slots (Or.inr hkd)) ?_ ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · room0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 257
  · step_simp hp prog_eq
    have hx := (h.cpu k).t11 (by omega)
    have hm : (s.cpu k).l "f" ∈ heldF (s.cpu k) := mem_f (by omega)
    refine Inv.dirtyw h k _ _ 0 rfl hx (Or.inl hm) (by omega) (fun _ => rfl) (zp_dirty_zero h _) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · hC0 hp      -- 258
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
    · hC0 hp      -- 259
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_260 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 260 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 280) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 260 .. 280 with hp
  · omega
  · mloc hp      -- 260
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
      mq hp      -- 261
  · mbr hp      -- 262
  · mloc hp      -- 263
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
      mq hp      -- 264
  · mloc hp      -- 265
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
    · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
    · ecl hp
    · hF0 hp
    · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
    · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega      -- 266
  · mloc hp      -- 267
  · mlocw hp (exact ⟨by omega, fun j hj => by
      by_cases e : j = (s.cpu k).l "lo"
      · rw [e]; exact c_t9.2
      · exact c_t7.2 j (by omega)⟩)      -- 268
  · mloc hp      -- 269
  · step_simp hp prog_eq
    have hx := (h.cpu k).t6 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    have hkd := (h.cpu k).t6k (by omega)
    have hne1 : (s.cpu k).l "rt" ≠ (s.cpu k).l "lf" := fun e => by
      have := (h.cpu k).t1k (by omega); rw [e, hkd] at this; omega
    refine Inv.kindw h k _ _ 0 rfl hx hm ((h.cpu k).t10 (by omega)) ?_ ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · room0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 270
  · step_simp hp prog_eq
    have hx := (h.cpu k).t6 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    refine Inv.dirtyw h k _ _ 0 rfl hx (Or.inl hm) (by omega) (fun _ => rfl) (zp_dirty_zero h _) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · hC0 hp      -- 271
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
    · hC0 hp      -- 272
  · mloc hp      -- 273
  · mlocw hp (exact ⟨by omega, fun j hj => by
      by_cases e : j = (s.cpu k).l "hi"
      · rw [e]; exact c_t4.2
      · exact c_t2.2 j (by omega)⟩)      -- 274
  · mloc hp      -- 275
  · step_simp hp prog_eq
    have hx := (h.cpu k).t1 (by omega)
    have hm : (s.cpu k).l "rt" ∈ heldF (s.cpu k) := mem_rt (by omega)
    have hkd := (h.cpu k).t1k (by omega)
    refine Inv.kindw h k _ _ 0 rfl hx hm ((h.cpu k).t5 (by omega)) ?_ ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · room0 hp
    · rw [hkd]; simp [chg, chgP, decP, hp]      -- 276
  · step_simp hp prog_eq
    have hx := (h.cpu k).t1 (by omega)
    have hm : (s.cpu k).l "rt" ∈ heldF (s.cpu k) := mem_rt (by omega)
    refine Inv.dirtyw h k _ _ 0 rfl hx (Or.inl hm) (by omega) (fun _ => rfl) (zp_dirty_zero h _) ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · hC0 hp      -- 277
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
    · hC0 hp      -- 278
  · mloc hp      -- 279
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_280 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 280 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 300) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 280 .. 300 with hp
  · omega
  · mloc hp      -- 280
  · mbr hp      -- 281
  · mloc hp      -- 282
  · mloc hp      -- 283
  · mloc hp      -- 284
  · mbr hp      -- 285
  · mloc hp      -- 286
  · mloc hp      -- 287
  · mloc hp      -- 288
  · mbrw hp (exact ⟨hc.1.1, hc.1.2.elim (fun hl => Nat.le_of_lt (of_decide_eq_true hl)) Nat.le_of_eq⟩)      -- 289
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hq := (h.cpu k).reserve hp
    by_cases hc : s.g "room" 0 = (s.cpu k).l "avail"
    · simp only [hc, ite_true]
      refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
      · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
      · ecl hp
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
      · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega
    · simp only [hc, ite_false]
      mq hp      -- 290
  · mbr hp      -- 291
  · mloc hp      -- 292
  · mloc hp      -- 293
  · mloc hp      -- 294
  · mloc hp      -- 295
  · mloc hp      -- 296
  · mbrw hp (exact hc.1)      -- 297
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hq := (h.cpu k).drain hp
    refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
    · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
    · ecl hp
    · hF0 hp
    · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
    · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega      -- 298
  · mloc hp      -- 299
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_300 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 300 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 314) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 300 .. 314 with hp
  · omega
  · mloc hp      -- 300
  · mloc hp      -- 301
  · mbrw hp (exact hc.elim (fun hl => Nat.le_of_lt (of_decide_eq_true hl)) Nat.le_of_eq)      -- 302
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hq := (h.cpu k).publish hp
    by_cases hc : s.g "limit" 0 = (s.cpu k).l "prior"
    · simp only [hc, ite_true]
      refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
      · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
      · ecl hp
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
      · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega
    · simp only [hc, ite_false]
      mq hp      -- 303
  · mbr hp      -- 304
  · mloc hp      -- 305
  · mloc hp      -- 306
  · mloc hp      -- 307
  · mloc hp      -- 308
  · mbr hp      -- 309
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
    · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
    · ecl hp
    · hF0 hp
    · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
    · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega      -- 310
  · mloc hp      -- 311
  · mloc hp      -- 312
  · mloc hp      -- 313
  · omega

set_option maxRecDepth 100000 in
/-- Every instruction keeps the invariant. -/
theorem Inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases hend : 314 ≤ (s.cpu k).pc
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
  by_cases h280 : (s.cpu k).pc < 280
  · exact step_260 s k v h (by omega) h280
  by_cases h300 : (s.cpu k).pc < 300
  · exact step_280 s k v h (by omega) h300
  by_cases h314 : (s.cpu k).pc < 314
  · exact step_300 s k v h (by omega) h314
  omega

end Files.TmpfsPages
