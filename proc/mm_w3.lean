-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm_step

/-!
# proc/mm_w3.lean

proc/mm_inv.lean's invariant across a step of each instruction of
proc/mm.lean's program that writes a word of an mm or of a space
(PLAN.md, p7; proc/mm_step.lean has the lemma and the tactics), and
the two of the prologue:

    0, 1            the CPU's `current` and its thread's state
    8, 70, 146      a space made: `slive` from 0 to 1
    16, 78, 125     the allocator's exchange of `mlive`
    18, 80, 127     the allocator's count, `refs` 1
    23, 85, 152     the space stored into the new mm
    26, 88, 190     space_put
    120             mm_get
    157, 158        mm_fork's free of a copy with no space
    181, 184        mm_put's count down
    189             the last put takes the space out
    191, 192        mm_free

Each is the step lemma with the kinds it does not touch kept, and
the mm or the space it writes split off: what this CPU held and
holds of it, the old clauses there, and arithmetic. What a step
needs of another kind it gets first (the mm of a space stored is
allocated, so one of the test's: `hnB`).
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false

namespace Proc.Mm
open Model

variable {n : Nat}

theorem st0 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 0) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ?_ ?_ (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · intro c hc
    exact (h.glob c).frame (by simp [Store.set_def, id_ne h hc]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])

theorem st1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 1) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp

theorem st8 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 8) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "slive" ((s.cpu k).l "S") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% ?_ ?_ (grK% hp) (boxK% hp) boxBK%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_spc hp ((s.cpu k).l "S") [hc]
    · intro x
      have := h.slive1 x
      mm_w [hp]; split <;> omega
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st16 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 16) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "mlive" ((s.cpu k).l "n") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ?_ ?_ (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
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

theorem st18 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 18) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k alM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ]

theorem st23 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 23) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k fillM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  have hn1 : 1 ≤ ((s.cpu k).l "n") := by omega
  obtain ⟨qc, qa0, qa1, qn, qs, qt⟩ := h.mm _ hn1
  have hm0 : s.g "mspace" ((s.cpu k).l "n") = 0 := by omega
  have hnB : ((s.cpu k).l "n") ≤ NM := by
    have hB := h.mliveB ((s.cpu k).l "n")
    simp only [NM] at hB ⊢; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% ?_ sl1K% (grK% hp) (boxK% hp) boxBK%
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

theorem st26 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 26) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldS ((s.cpu k).l "S")
  mm_rd [hp] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% ?_ ?_ (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_spc hp ((s.cpu k).l "S") [hp]
  · intro x
    have := h.slive1 x
    mm_w [hp]; split <;> omega

theorem st70 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 70) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "slive" ((s.cpu k).l "S") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% ?_ ?_ (grK% hp) (boxK% hp) boxBK%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_spc hp ((s.cpu k).l "S") [hc]
    · intro x
      have := h.slive1 x
      mm_w [hp]; split <;> omega
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st78 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 78) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "mlive" ((s.cpu k).l "n") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ?_ ?_ (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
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

theorem st80 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 80) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k alM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ]

theorem st85 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 85) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k fillM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  have hn1 : 1 ≤ ((s.cpu k).l "n") := by omega
  obtain ⟨qc, qa0, qa1, qn, qs, qt⟩ := h.mm _ hn1
  have hm0 : s.g "mspace" ((s.cpu k).l "n") = 0 := by omega
  have hnB : ((s.cpu k).l "n") ≤ NM := by
    have hB := h.mliveB ((s.cpu k).l "n")
    simp only [NM] at hB ⊢; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% ?_ sl1K% (grK% hp) (boxK% hp) boxBK%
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

theorem st88 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 88) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldS ((s.cpu k).l "S")
  mm_rd [hp] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% ?_ ?_ (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_spc hp ((s.cpu k).l "S") [hp]
  · intro x
    have := h.slive1 x
    mm_w [hp]; split <;> omega

theorem st120 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 120) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have hg := thr_at h k (Or.inl (by simp [usesP, hp]))
  have g2 := grpOf_pos s.g ((s.cpu k).l "g") ((s.cpu k).l "mm") hg.2.1 f_uses
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "mm") [f_ptZ]

theorem st125 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 125) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "mlive" ((s.cpu k).l "n") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ?_ ?_ (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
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

theorem st127 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 127) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k alM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ]

theorem st146 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 146) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "slive" ((s.cpu k).l "ns") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% ?_ ?_ (grK% hp) (boxK% hp) boxBK%
    · constructor <;> mm_cl hp
    · constructor <;> mm_cl hp
    · mm_spc hp ((s.cpu k).l "ns") [hc]
    · intro x
      have := h.slive1 x
      mm_w [hp]; split <;> omega
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st152 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 152) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k fillM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  have hn1 : 1 ≤ ((s.cpu k).l "n") := by omega
  obtain ⟨qc, qa0, qa1, qn, qs, qt⟩ := h.mm _ hn1
  have hm0 : s.g "mspace" ((s.cpu k).l "n") = 0 := by omega
  have hnB : ((s.cpu k).l "n") ≤ NM := by
    have hB := h.mliveB ((s.cpu k).l "n")
    simp only [NM] at hB ⊢; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% ?_ sl1K% (grK% hp) (boxK% hp) boxBK%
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

theorem st157 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 157) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k fillM ((s.cpu k).l "n")
  mm_rd [hp, f_nsZ] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [f_ptZ, f_nsZ]

theorem st158 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 158) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k ffM ((s.cpu k).l "n")
  mm_rd [hp] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ?_ ?_ (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "n") [hp]
  · intro x
    have := h.mlive1 x
    mm_w [hp]; split <;> omega
  · intro x hx
    have := h.mliveB x hx
    mm_w [hp]; split <;> omega

theorem st181 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 181) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  simp only [f_ptMm]
  have g1 := sum_ge s k heldM ((s.cpu k).l "pt")
  mm_rd [hp, f_ptMm] at g1
  by_cases hc : s.g "refs" ((s.cpu k).l "pt") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    by_cases h1 : ((s.cpu k).l "ov") = 1
    · refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
      · constructor <;> mm_cl hp
      · constructor <;> mm_cl hp
      · mm_mm hp ((s.cpu k).l "pt") [f_ptMm, h1, hc]
    · refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
      · constructor <;> mm_cl hp
      · constructor <;> mm_cl hp
      · mm_mm hp ((s.cpu k).l "pt") [f_ptMm, h1, hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st184 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 184) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  simp only [f_ptMm]
  have g1 := sum_ge s k heldM ((s.cpu k).l "pt")
  mm_rd [hp, f_ptMm] at g1
  by_cases hc : s.g "refs" ((s.cpu k).l "pt") = ((s.cpu k).l "ov")
  · simp only [hc, ite_true]
    by_cases h1 : ((s.cpu k).l "ov") = 1
    · refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
      · constructor <;> mm_cl hp
      · constructor <;> mm_cl hp
      · mm_mm hp ((s.cpu k).l "pt") [f_ptMm, h1, hc]
    · refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
      · constructor <;> mm_cl hp
      · constructor <;> mm_cl hp
      · mm_mm hp ((s.cpu k).l "pt") [f_ptMm, h1, hc]
  · simp only [hc, ite_false]
    mm_loc1 hp

theorem st189 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 189) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  simp only [f_ptMm]
  have hpt1 : 1 ≤ ((s.cpu k).l "pt") := by omega
  have g1 := sum_ge s k tdA ((s.cpu k).l "pt")
  mm_rd [hp, f_ptMm] at g1
  obtain ⟨qc, qa0, qa1, qn, qs, qt⟩ := h.mm _ hpt1
  have hsp : s.g "mspace" ((s.cpu k).l "pt") ≠ 0 := qt g1
  have hB : ((s.cpu k).l "pt") ≤ NM := by
    have hB := h.mliveB ((s.cpu k).l "pt")
    simp only [NM] at hB ⊢; omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% ?_ sl1K% (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "pt") [f_ptMm]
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

theorem st190 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 190) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  have g1 := sum_ge s k heldS ((s.cpu k).l "sp")
  mm_rd [hp] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% (mmK% hp) ml1K% mlBK% ?_ ?_ (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_spc hp ((s.cpu k).l "sp") [hp]
  · intro x
    have := h.slive1 x
    mm_w [hp]; split <;> omega

theorem st191 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 191) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  simp only [f_ptMm]
  have hpt1 : 1 ≤ ((s.cpu k).l "pt") := by omega
  have g1 := sum_ge s k tdB ((s.cpu k).l "pt")
  mm_rd [hp, f_ptMm] at g1
  obtain ⟨qc, qa0, qa1, qn, qs, qt⟩ := h.mm _ hpt1
  have hr0 : s.g "refs" ((s.cpu k).l "pt") = 0 := by omega
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ml1K% mlBK% (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
  · constructor <;> mm_cl hp
  · constructor <;> mm_cl hp
  · mm_mm hp ((s.cpu k).l "pt") [f_ptMm, hr0]

theorem st192 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 192) :
    Inv (step prog s k v) := by
  mm_facts hp
  step_simp hp prog_eq
  simp only [f_ptMm]
  have g1 := sum_ge s k tdB ((s.cpu k).l "pt")
  mm_rd [hp, f_ptMm] at g1
  refine Inv.of_step h k _ _ rfl ?_ ?_ frK% ?_ ?_ ?_ (spK% hp) sl1K% (grK% hp) (boxK% hp) boxBK%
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
