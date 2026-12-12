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
      refine Inv.fownw h k _ _ 1 rfl (by omega) (fun e => absurd e (by decide)) (fun e => absurd e (by decide))
        ?_ ?_ ?_
      · (ecl hp) <;> (first | exact h.fd0 _ hc | skip)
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
  · mbrw hp (intro hi; exact h.blank_slots (Or.inl (c_z1 hc)) _ hi)      -- 52
  · mloc hp      -- 53
  · mloc hp      -- 54
  · step_simp hp prog_eq
    have hx := (h.cpu k).m3 (by omega)
    have hm : (s.cpu k).l "rt" ∈ heldF (s.cpu k) := mem_rt (by omega)
    have hk0 := (h.cpu k).z1 (by omega) hx
    refine Inv.kindw h k _ _ 1 rfl hx hm (h.blank_slots (Or.inl hk0)) ?_ ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · room0 hp
    · rw [hk0]; simp [chg, chgP, decP, hp]      -- 55
  · step_simp hp prog_eq
    have e0 := (h.cpu k).m2 (by omega)
    have hk1 := (h.cpu k).m3k hp
    refine Inv.rootw h k _ _ rfl (by simp [heldP, hp]) (fun _ => hk1) ((h.cpu k).m3s (Or.inr hp)) ?_ ?_ ?_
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
      refine Inv.fownw h k _ _ 1 rfl (by omega) (fun e => absurd e (by decide)) (fun e => absurd e (by decide))
        ?_ ?_ ?_
      · (ecl hp) <;> (first | exact h.fd0 _ hc | skip)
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
  · mbrw hp (intro hi; exact h.blank_slots (Or.inl (c_z2 hc)) _ hi)      -- 68
  · mloc hp      -- 69
  · mloc hp      -- 70
  · step_simp hp prog_eq
    have hx := (h.cpu k).m8 (by omega)
    have hm : (s.cpu k).l "lf" ∈ heldF (s.cpu k) := mem_lf (by omega)
    have hk0 := (h.cpu k).z2 (by omega) hx
    refine Inv.kindw h k _ _ 2 rfl hx hm (h.blank_slots (Or.inl hk0)) ?_ ?_ ?_ ?_
    · ecl hp
    · hF0 hp
    · room0 hp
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
      (Or.inr (Or.inl ⟨by simp [heldP, hp], a.1⟩)) (fun _ => Or.inl ⟨hk1, hk2⟩)
      (zp_slot_leaf h _ _ _ a.2 hh.1 ⟨_, by have := (h.cpu k).nb (by omega); omega, a.1⟩
        (fun e => by rw [e, hk1] at hk2; omega) ((h.cpu k).m8s (Or.inr hp))) ?_ ?_ ?_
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
  · mbr hp      -- 79
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem step_80 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hlo : 80 ≤ (s.cpu k).pc)
    (hhi : (s.cpu k).pc < 100) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 80 .. 100 with hp
  · omega
  · mbr hp      -- 80
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    have hq := (h.cpu k).ul hp
    by_cases hc : s.g "room" 0 = (s.cpu k).l "u"
    · simp only [hc, ite_true]
      refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
      · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
      · ecl hp
      · hF0 hp
      · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
      · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega
    · simp only [hc, ite_false]
      mq hp      -- 81
  · mbr hp      -- 82
  · step_simp hp prog_eq
    have htf := (h.cpu k).tf0 (by omega)
    simp only [htf]
    refine Inv.quota h k _ _ rfl ?_ ?_ ?_ ?_ ?_
    · intro w hw hr hl i; simp [Store.set_def, hw, hr, hl]
    · ecl hp
    · hF0 hp
    · simp [chg, chgP, decP, hp, upd_apply, Store.set_def] <;> omega
    · simp [heldRoom, refund, hp, upd_apply, Store.set_def] <;> omega      -- 83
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
      refine Inv.fownw h k _ _ 1 rfl (by omega) (fun e => absurd e (by decide)) (fun e => absurd e (by decide))
        ?_ ?_ ?_
      · (ecl hp) <;> (first | exact h.fd0 _ hc | skip)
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

end Files.TmpfsPages
