-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_dir_inv

/-!
# files/tmpfs_dir_w1.lean

The step theorem of files/tmpfs_dir.lean's program, instructions 0
to 99: `Inv` (files/tmpfs_dir_inv.lean) is kept by each of them, of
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
  · mlocw hp (exact Or.inl ⟨c_lk0, Scan.start hL _⟩)      -- 63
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
      · (ecur0 hp) <;> (first | exact (hT.lok _).st _ (by assumption) hc | (intro hm; exact (hT.lok _).st _ hm hc) |
          (intro d hm; exact (hT.lok d).st _ hm hc))
    · simp only [hc, ite_false]
      mq hp      -- 84
  · mbr hp      -- 85
  · mloc hp      -- 86
  · mloc hp      -- 87
  · mloc hp      -- 88
  · mloc hp      -- 89
  · mloc hp      -- 90
  · mloc hp      -- 91
  · mloc hp      -- 92
  · mloc hp      -- 93
  · mloc hp      -- 94
  · mbr hp      -- 95
  · macq hp      -- 96
  · mbr hp      -- 97
  · mloc hp      -- 98
  · mloc hp      -- 99
  · omega

end Files.TmpfsDir
