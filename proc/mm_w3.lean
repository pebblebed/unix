-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm_step

/-!
# proc/mm_w3.lean

proc/mm_inv.lean's invariant across a step of each instruction of
proc/mm.lean's program that writes a word of an mm, a space or a
vnode (PLAN.md, p7 and PEB-1121; proc/mm_step.lean has the lemma and
the tactics), and the two of the prologue:

    0, 1                  the CPU's `current` and its thread's state
    8, 86, 152, 215       vnode_get (`vcnt` up)
    12, 90, 207           a space made: `slive` from 0 to 1
    23, 101, 186          the allocator's exchange of `mlive`
    25, 103, 188          the allocator's count, `refs` 1
    30, 108, 216          the executable vnode stored into the new mm
    31, 109, 218          the space stored into the new mm
    35, 113, 265          space_put
    40, 43, 118, 121      vnode_put on newImage failure
    153                   external holder's `vext` up
    161                   external holder's `vext` down
    164, 167              external holder's vnode_put
    181                   mm_get
    223, 224              mm_fork's free of a copy with no space
    247, 250              mm_put's count down
    255                   the last put takes the executable vnode out
    258, 261              the last put's vnode_put
    264                   the last put takes the space out
    266, 267              mm_free

Each is the step lemma with the kinds it does not touch kept, and
the mm, the space or the vnode it writes split off: what this CPU
held and holds of it, the old clauses there, and arithmetic. What a
step needs of another kind it gets first (the mm of a space or exe
stored is allocated, so one of the test's: `hnB`).
-/

set_option warningAsError true
set_option maxRecDepth 16000
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Proc.Mm
open Model

variable {n : Nat}

theorem st0 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 0) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hc
    exact (h.glob c).frame (by simp [Store.set_def, id_ne h hc]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])

theorem st1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 1) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp

theorem st8 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 8) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_vn hp ((s.cpu k).l "E") [hp]

theorem st12 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 12) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "slive" ((s.cpu k).l "S") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% ?_ ?_ (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_spc hp ((s.cpu k).l "S") [hc]
    · intro x
      have := h.slive1 x
      mm_w [hp]; split <;> omega
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st23 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 23) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "mlive" ((s.cpu k).l "n") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ?_ ?_ (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_mm hp ((s.cpu k).l "n") [f_ptZ, hc]
    · intro x
      have := h.mlive1 x
      mm_w [hp]; split <;> omega
    · intro x hx
      have := h.mliveB x hx
      mm_w [hp] at *; split <;> omega
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st25 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 25) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k alM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  have hex0 : s.g "mexe" ((s.cpu k).l "n") = 0 := by
    have := (h.mm ((s.cpu k).l "n") (by omega)).exClean
    omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ]

theorem st30 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 30) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k fillM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  have hn1 : 1 ≤ ((s.cpu k).l "n") := by omega
  obtain ⟨qc, qa0, qa1, qn, qs, qt, qex⟩ := h.mm _ hn1
  have hnB : ((s.cpu k).l "n") ≤ NM := by
    have hB := h.mliveB ((s.cpu k).l "n")
    simp only [NM] at hB ⊢; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ ?_ ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hck
    exact glob_mexe_fill h hck hn1 (by mm_rd [hp])
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ]
  · intro x hx HV e1
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    have o := h.vnode x hx
    have u := exOf_upd s.g ((s.cpu k).l "n") ((s.cpu k).l "E") x hnB
    have p1 := eq1_spec (s.g "mexe" ((s.cpu k).l "n")) x
    have p2 := eq1_spec ((s.cpu k).l "E") x
    by_cases hxi : ((s.cpu k).l "E") = x
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega

theorem st31 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 31) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k fillM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  have hn1 : 1 ≤ ((s.cpu k).l "n") := by omega
  obtain ⟨qc, qa0, qa1, qn, qs, qt, qex⟩ := h.mm _ hn1
  have hm0 : s.g "mspace" ((s.cpu k).l "n") = 0 := by omega
  have hnB : ((s.cpu k).l "n") ≤ NM := by
    have hB := h.mliveB ((s.cpu k).l "n")
    simp only [NM] at hB ⊢; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% ?_ sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ]
  · intro x hx HS e1
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    have o := h.space x hx
    have u := mmOf_upd s.g ((s.cpu k).l "n") ((s.cpu k).l "S") x hnB
    have p1 := eq1_spec (s.g "mspace" ((s.cpu k).l "n")) x
    have p2 := eq1_spec ((s.cpu k).l "S") x
    by_cases hxi : ((s.cpu k).l "S") = x
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega

theorem st35 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 35) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldS ((s.cpu k).l "S")
  mm_rd [hp] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% ?_ ?_ (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_spc hp ((s.cpu k).l "S") [hp]
  · intro x
    have := h.slive1 x
    mm_w [hp]; split <;> omega

theorem st40 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 40) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldV ((s.cpu k).l "E")
  mm_rd [hp] at g1
  by_cases hc : s.g "vcnt" ((s.cpu k).l "E") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_vn hp ((s.cpu k).l "E") [hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st43 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 43) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldV ((s.cpu k).l "E")
  mm_rd [hp] at g1
  by_cases hc : s.g "vcnt" ((s.cpu k).l "E") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_vn hp ((s.cpu k).l "E") [hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st86 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 86) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_vn hp ((s.cpu k).l "E") [hp]

theorem st90 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 90) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "slive" ((s.cpu k).l "S") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% ?_ ?_ (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_spc hp ((s.cpu k).l "S") [hc]
    · intro x
      have := h.slive1 x
      mm_w [hp]; split <;> omega
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st101 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 101) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "mlive" ((s.cpu k).l "n") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ?_ ?_ (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_mm hp ((s.cpu k).l "n") [f_ptZ, hc]
    · intro x
      have := h.mlive1 x
      mm_w [hp]; split <;> omega
    · intro x hx
      have := h.mliveB x hx
      mm_w [hp] at *; split <;> omega
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st103 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 103) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k alM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  have hex0 : s.g "mexe" ((s.cpu k).l "n") = 0 := by
    have := (h.mm ((s.cpu k).l "n") (by omega)).exClean
    omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ]

theorem st108 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 108) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k fillM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  have hn1 : 1 ≤ ((s.cpu k).l "n") := by omega
  obtain ⟨qc, qa0, qa1, qn, qs, qt, qex⟩ := h.mm _ hn1
  have hnB : ((s.cpu k).l "n") ≤ NM := by
    have hB := h.mliveB ((s.cpu k).l "n")
    simp only [NM] at hB ⊢; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ ?_ ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hck
    exact glob_mexe_fill h hck hn1 (by mm_rd [hp])
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ]
  · intro x hx HV e1
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    have o := h.vnode x hx
    have u := exOf_upd s.g ((s.cpu k).l "n") ((s.cpu k).l "E") x hnB
    have p1 := eq1_spec (s.g "mexe" ((s.cpu k).l "n")) x
    have p2 := eq1_spec ((s.cpu k).l "E") x
    by_cases hxi : ((s.cpu k).l "E") = x
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega

theorem st109 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 109) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k fillM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  have hn1 : 1 ≤ ((s.cpu k).l "n") := by omega
  obtain ⟨qc, qa0, qa1, qn, qs, qt, qex⟩ := h.mm _ hn1
  have hm0 : s.g "mspace" ((s.cpu k).l "n") = 0 := by omega
  have hnB : ((s.cpu k).l "n") ≤ NM := by
    have hB := h.mliveB ((s.cpu k).l "n")
    simp only [NM] at hB ⊢; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% ?_ sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ]
  · intro x hx HS e1
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    have o := h.space x hx
    have u := mmOf_upd s.g ((s.cpu k).l "n") ((s.cpu k).l "S") x hnB
    have p1 := eq1_spec (s.g "mspace" ((s.cpu k).l "n")) x
    have p2 := eq1_spec ((s.cpu k).l "S") x
    by_cases hxi : ((s.cpu k).l "S") = x
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega

theorem st113 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 113) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldS ((s.cpu k).l "S")
  mm_rd [hp] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% ?_ ?_ (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_spc hp ((s.cpu k).l "S") [hp]
  · intro x
    have := h.slive1 x
    mm_w [hp]; split <;> omega

theorem st118 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 118) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldV ((s.cpu k).l "E")
  mm_rd [hp] at g1
  by_cases hc : s.g "vcnt" ((s.cpu k).l "E") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_vn hp ((s.cpu k).l "E") [hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st121 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 121) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldV ((s.cpu k).l "E")
  mm_rd [hp] at g1
  by_cases hc : s.g "vcnt" ((s.cpu k).l "E") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_vn hp ((s.cpu k).l "E") [hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st152 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 152) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_vn hp ((s.cpu k).l "ev") [hp]

theorem st153 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 153) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_vn hp ((s.cpu k).l "ev") [hp]

theorem st161 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 161) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "vext" ((s.cpu k).l "ev") = ((s.cpu k).l "eo")
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_vn hp ((s.cpu k).l "ev") [hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st164 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 164) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldV ((s.cpu k).l "ev")
  mm_rd [hp] at g1
  by_cases hc : s.g "vcnt" ((s.cpu k).l "ev") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_vn hp ((s.cpu k).l "ev") [hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st167 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 167) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldV ((s.cpu k).l "ev")
  mm_rd [hp] at g1
  by_cases hc : s.g "vcnt" ((s.cpu k).l "ev") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_vn hp ((s.cpu k).l "ev") [hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st181 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 181) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have hg := thr_at h k (Or.inl (by simp [usesP, hp]))
  have g2 := grpOf_pos s.g ((s.cpu k).l "g") ((s.cpu k).l "mm") hg.2.1 f_uses
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "mm") [f_ptZ]

theorem st186 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 186) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "mlive" ((s.cpu k).l "n") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ?_ ?_ (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_mm hp ((s.cpu k).l "n") [f_ptZ, hc]
    · intro x
      have := h.mlive1 x
      mm_w [hp]; split <;> omega
    · intro x hx
      have := h.mliveB x hx
      mm_w [hp] at *; split <;> omega
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st188 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 188) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k alM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  have hex0 : s.g "mexe" ((s.cpu k).l "n") = 0 := by
    have := (h.mm ((s.cpu k).l "n") (by omega)).exClean
    omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ]

theorem st207 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 207) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "slive" ((s.cpu k).l "ns") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% ?_ ?_ (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_spc hp ((s.cpu k).l "ns") [hc]
    · intro x
      have := h.slive1 x
      mm_w [hp]; split <;> omega
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st215 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 215) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_vn hp ((s.cpu k).l "ex") [hp]

theorem st216 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 216) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k fillM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  have hn1 : 1 ≤ ((s.cpu k).l "n") := by omega
  obtain ⟨qc, qa0, qa1, qn, qs, qt, qex⟩ := h.mm _ hn1
  have hnB : ((s.cpu k).l "n") ≤ NM := by
    have hB := h.mliveB ((s.cpu k).l "n")
    simp only [NM] at hB ⊢; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ ?_ ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hck
    exact glob_mexe_fill h hck hn1 (by mm_rd [hp])
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ]
  · intro x hx HV e1
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    have o := h.vnode x hx
    have u := exOf_upd s.g ((s.cpu k).l "n") ((s.cpu k).l "ex") x hnB
    have p1 := eq1_spec (s.g "mexe" ((s.cpu k).l "n")) x
    have p2 := eq1_spec ((s.cpu k).l "ex") x
    by_cases hxi : ((s.cpu k).l "ex") = x
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega

theorem st218 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 218) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k fillM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  have hn1 : 1 ≤ ((s.cpu k).l "n") := by omega
  obtain ⟨qc, qa0, qa1, qn, qs, qt, qex⟩ := h.mm _ hn1
  have hm0 : s.g "mspace" ((s.cpu k).l "n") = 0 := by omega
  have hnB : ((s.cpu k).l "n") ≤ NM := by
    have hB := h.mliveB ((s.cpu k).l "n")
    simp only [NM] at hB ⊢; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% ?_ sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ]
  · intro x hx HS e1
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    have o := h.space x hx
    have u := mmOf_upd s.g ((s.cpu k).l "n") ((s.cpu k).l "ns") x hnB
    have p1 := eq1_spec (s.g "mspace" ((s.cpu k).l "n")) x
    have p2 := eq1_spec ((s.cpu k).l "ns") x
    by_cases hxi : ((s.cpu k).l "ns") = x
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega

theorem st223 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 223) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k fillM ((s.cpu k).l "n")
  mm_rd [hp, f_nsZ] at g1
  have hex0 : s.g "mexe" ((s.cpu k).l "n") = 0 := f_exZ f_nsZ
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ, f_nsZ, hex0]

theorem st224 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 224) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k ffM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ?_ ?_ (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [hp]
  · intro x
    have := h.mlive1 x
    mm_w [hp]; split <;> omega
  · intro x hx
    have := h.mliveB x hx
    mm_w [hp]; split <;> omega

theorem st247 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 247) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  simp only [f_ptMm]
  have g1 := sum_ge s k heldM ((s.cpu k).l "pt")
  mm_rd [hp, f_ptMm] at g1
  by_cases hc : s.g "refs" ((s.cpu k).l "pt") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    by_cases h1 : ((s.cpu k).l "ov") = 1
    · refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
      · constructor <;> mm_cl hp
      · constructor <;> mm_cl hp
      · mm_mm hp ((s.cpu k).l "pt") [f_ptMm, h1, hc]
    · refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
      · constructor <;> mm_cl hp
      · constructor <;> mm_cl hp
      · mm_mm hp ((s.cpu k).l "pt") [f_ptMm, h1, hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st250 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 250) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  simp only [f_ptMm]
  have g1 := sum_ge s k heldM ((s.cpu k).l "pt")
  mm_rd [hp, f_ptMm] at g1
  by_cases hc : s.g "refs" ((s.cpu k).l "pt") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    by_cases h1 : ((s.cpu k).l "ov") = 1
    · refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
      · constructor <;> mm_cl hp
      · constructor <;> mm_cl hp
      · mm_mm hp ((s.cpu k).l "pt") [f_ptMm, h1, hc]
    · refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
      · constructor <;> mm_cl hp
      · constructor <;> mm_cl hp
      · mm_mm hp ((s.cpu k).l "pt") [f_ptMm, h1, hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st255 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 255) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  simp only [f_ptMm]
  have hpt1 : 1 ≤ ((s.cpu k).l "pt") := by omega
  have g1 := sum_ge s k tdA ((s.cpu k).l "pt")
  mm_rd [hp, f_ptMm] at g1
  obtain ⟨qc, qa0, qa1, qn, qs, qt, qex⟩ := h.mm _ hpt1
  have hB : ((s.cpu k).l "pt") ≤ NM := by
    have hB := h.mliveB ((s.cpu k).l "pt")
    simp only [NM] at hB ⊢; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ ?_ ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hck
    exact glob_mexe_td h hck hpt1 (by mm_rd [hp, f_ptMm])
  · mm_mm hp ((s.cpu k).l "pt") [f_ptMm]
  · intro x hx HV e1
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    have o := h.vnode x hx
    have u := exOf_upd s.g ((s.cpu k).l "pt") 0 x hB
    have p1 := eq1_spec (s.g "mexe" ((s.cpu k).l "pt")) x
    have p2 := eq1_spec 0 x
    by_cases hxi : s.g "mexe" ((s.cpu k).l "pt") = x
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega

theorem st258 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 258) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldV ((s.cpu k).l "ex")
  mm_rd [hp] at g1
  by_cases hc : s.g "vcnt" ((s.cpu k).l "ex") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_vn hp ((s.cpu k).l "ex") [hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st261 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 261) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldV ((s.cpu k).l "ex")
  mm_rd [hp] at g1
  by_cases hc : s.g "vcnt" ((s.cpu k).l "ex") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% ?_ (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_vn hp ((s.cpu k).l "ex") [hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st264 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 264) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  simp only [f_ptMm]
  have hpt1 : 1 ≤ ((s.cpu k).l "pt") := by omega
  have g1 := sum_ge s k tdA ((s.cpu k).l "pt")
  mm_rd [hp, f_ptMm] at g1
  obtain ⟨qc, qa0, qa1, qn, qs, qt, qex⟩ := h.mm _ hpt1
  have hsp : s.g "mspace" ((s.cpu k).l "pt") ≠ 0 := qt g1
  have hex0 : s.g "mexe" ((s.cpu k).l "pt") = 0 := by rw [← f_ptMm]; exact f_putExZ
  have hB : ((s.cpu k).l "pt") ≤ NM := by
    have hB := h.mliveB ((s.cpu k).l "pt")
    simp only [NM] at hB ⊢; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% ?_ sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "pt") [f_ptMm, hex0]
  · intro x hx HS e1
    have hx0 : x ≠ 0 := by omega
    have hx0' : (0 : Nat) ≠ x := by omega
    have o := h.space x hx
    have u := mmOf_upd s.g ((s.cpu k).l "pt") 0 x hB
    have p1 := eq1_spec (s.g "mspace" ((s.cpu k).l "pt")) x
    have p2 := eq1_spec 0 x
    by_cases hxi : s.g "mspace" ((s.cpu k).l "pt") = x
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega
    · (try mm_rd [hp, hx0, hx0', hxi] at e1)
      (try mm_w [hp]) <;> omega

theorem st265 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 265) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldS ((s.cpu k).l "sp")
  mm_rd [hp] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% ?_ ?_ (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_spc hp ((s.cpu k).l "sp") [hp]
  · intro x
    have := h.slive1 x
    mm_w [hp]; split <;> omega

theorem st266 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 266) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  simp only [f_ptMm]
  have hpt1 : 1 ≤ ((s.cpu k).l "pt") := by omega
  have g1 := sum_ge s k tdB ((s.cpu k).l "pt")
  mm_rd [hp, f_ptMm] at g1
  obtain ⟨qc, qa0, qa1, qn, qs, qt, qex⟩ := h.mm _ hpt1
  have hr0 : s.g "refs" ((s.cpu k).l "pt") = 0 := by omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "pt") [f_ptMm, hr0]

theorem st267 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 267) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  simp only [f_ptMm]
  have g1 := sum_ge s k tdB ((s.cpu k).l "pt")
  mm_rd [hp, f_ptMm] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ?_ ?_ (spK% hp) sl1K% (vnK% hp) (grK% hp) (boxK% hp) boxBK% (exK% hp) ex1K%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "pt") [hp, f_ptMm]
  · intro x
    have := h.mlive1 x
    mm_w [hp]; split <;> omega
  · intro x hx
    have := h.mliveB x hx
    mm_w [hp]; split <;> omega

end Proc.Mm
