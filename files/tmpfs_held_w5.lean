-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_held_step

/-!
# files/tmpfs_held_w5.lean

files/tmpfs_held_inv.lean's invariant across a step of each
instruction of files/tmpfs_held.lean's program that writes a shared
word, pcs 179 to 230: a name's making and tmpfs_hand_out (PLAN.md,
x-tmpfs-held-emit; files/tmpfs_held_step.lean has the lemma and the
tactics):

    184, 185        a name made: the name's reference, its record
    196             tmpfs_hand_out's add to a count that is not zero
    215, 216        its use opened from zero: `held` one more, the
                    count exchanged for 1 (under the name lock, the
                    count read as zero there: `zs`)
    223, 226        its put of the caller's storage reference
    230             the storage node freed by that put (never
                    taken: the use's unit is another; the step is
                    proved all the same)
    179, 206 and 186, 219
                    the name lock's compare-and-swaps and releases

A count down that finds one is two cases, by what the role's
condition reads (`oo = 1`), since `omega` does not split an `if`.
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false
-- `step_simp` reads the instruction out of a literal of 279.
set_option maxRecDepth 100000

namespace Files.TmpfsHeld
open Model

variable {n : Nat}

theorem st179 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 179) :
    Inv (step prog s k v) := by
  th_acq hp f_lN 0

theorem st184 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 184) :
    Inv (step prog s k v) := by
  th_facts hp
  have hi1 : 1 ≤ (s.cpu k).l "ins" := by omega
  have hpos : s.g "ocnt" ((s.cpu k).l "ins") ≠ 0 := by
    rcases f_insOK (by decide) f_insNZ with e | e
    · exact own_pos h k hi1 (by th_rd [hp, e]; omega)
    · exact unit_pos h hi1 (vn_pos h k hi1 (by th_rd [hp, e]; omega))
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp ((s.cpu k).l "ins") []

theorem st185 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 185) :
    Inv (step prog s k v) := by
  th_facts hp
  have hN : holdsN (s.cpu k) := by simp [holdsN, hp]
  have hst : standing (s.cpu k) := st_in (h.loc k) (by omega)
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ (fr_names h k _ _ (Or.inl ⟨hN, hst⟩)) ?_ nl1K% (cntK% hp)
    (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp ((s.cpu k).l "ins") []

theorem st186 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 186) :
    Inv (step prog s k v) := by
  th_rel hp f_lN f_hN

theorem st196 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 196) :
    Inv (step prog s k v) := by
  th_facts hp
  have hst : standing (s.cpu k) := st_in (h.loc k) (by omega)
  have hn1 : 1 ≤ (s.cpu k).l "n" := by omega
  have hn2 : (s.cpu k).l "n" ≤ NV := by rw [f_nHo]; exact f_hoLe
  have hum := f_umHo f_hoNZ
  step_simp hp prog_eq
  by_cases hc : s.g "vcnt" ((s.cpu k).l "n") = (s.cpu k).l "c"
  · simp only [hc, ite_true]
    have hnz : s.g "vcnt" ((s.cpu k).l "n") ≠ 0 := by omega
    refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_vcnt h k _ _ (Or.inl hst) (Or.inl hnz)) ?_ nl1K% ?_
      (soleK% hp) mstBK% noneK%
    · th_lo hp
    · constructor <;> th_cl hp
    · constructor <;> intro hs <;> simp [spec, hum] at hs
    · rw [f_nHo] at hc hnz
      th_nd hp ((s.cpu k).l "ho") [f_nHo, hc, f_gotZ, f_hoHv f_hoNZ, f_hoPv f_hoNZ]
    · intro R M e1 e2
      th_rd [hp] at e1 e2
      have iu := inUse_upd s.g ((s.cpu k).l "n") ((s.cpu k).l "c" + 1) hn1 hn2
      have z0 := nz_spec (s.g "vcnt" ((s.cpu k).l "n"))
      have z1 := nz_spec ((s.cpu k).l "c" + 1)
      have hcn := h.count
      th_w []
      omega
  · simp only [hc, ite_false]
    th_loc1 hp

theorem st206 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 206) :
    Inv (step prog s k v) := by
  th_acq hp f_lN 0

theorem st215 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 215) :
    Inv (step prog s k v) := by
  th_facts hp
  have hst : standing (s.cpu k) := st_in (h.loc k) (by omega)
  have hN : holdsN (s.cpu k) := holdsN_lk f_lkNZ (by omega)
  have hmz := mst_nz h hst
  have hum := f_umHo f_hoNZ
  have hcn := h.count
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_held h k _ hst (Or.inr (Or.inl hN))) (ndK% hp) nl1K% ?_
    (soleK% hp) mstBK% ?_
  · th_lo hp
  · constructor <;> th_cl hp
  · constructor <;> intro hs <;> simp [spec, hum] at hs
  · intro R M e1 e2
    th_rd [hp] at e1 e2
    rw [inUse_set _ _ _ _ (by decide)]
    th_w []
    omega
  · intro hm0
    simp [Store.set_def] at hm0
    omega

theorem st216 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 216) :
    Inv (step prog s k v) := by
  th_facts hp
  have hst : standing (s.cpu k) := st_in (h.loc k) (by omega)
  have hN : holdsN (s.cpu k) := holdsN_lk f_lkNZ (by omega)
  have hn1 : 1 ≤ (s.cpu k).l "n" := by omega
  have hn2 : (s.cpu k).l "n" ≤ NV := by rw [f_nHo]; exact f_hoLe
  have hum := f_umHo f_hoNZ
  have hz : s.g "vcnt" ((s.cpu k).l "n") = 0 := f_zs ⟨f_lkNZ, f_gotZ, f_cZ⟩
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_vcnt h k _ _ (Or.inl hst) (Or.inr (Or.inl hN))) ?_ nl1K% ?_
    (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · constructor <;> intro hs <;> simp [spec, hum] at hs
  · rw [f_nHo] at hz
    th_nd hp ((s.cpu k).l "ho") [f_nHo, f_gotZ, f_hoHv f_hoNZ, f_hoPv f_hoNZ]
  · intro R M e1 e2
    th_rd [hp] at e1 e2
    have iu := inUse_upd s.g ((s.cpu k).l "n") 1 hn1 hn2
    have z0 := nz_spec (s.g "vcnt" ((s.cpu k).l "n"))
    have z1 : nz 1 = 1 := rfl
    have hcn := h.count
    th_w []
    omega

theorem st219 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 219) :
    Inv (step prog s k v) := by
  th_rel hp (f_lLk f_lkNZ) (f_hN f_lkNZ)

theorem st223 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 223) :
    Inv (step prog s k v) := by
  th_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "ocnt" ((s.cpu k).l "n") = (s.cpu k).l "oo"
  · simp only [hc, ite_true]
    rw [f_nHo] at hc
    have g1 := sum_ge s k ownH ((s.cpu k).l "ho")
    th_rd [hp, f_gotNZ] at g1
    by_cases h1 : (s.cpu k).l "oo" = 1
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · th_nd hp ((s.cpu k).l "ho") [f_nHo, hc, h1, f_gotNZ]
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · th_nd hp ((s.cpu k).l "ho") [f_nHo, hc, h1, f_gotNZ]
  · simp only [hc, ite_false]
    th_loc1 hp

theorem st230 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 230) :
    Inv (step prog s k v) := by
  th_facts hp
  have hst : standing (s.cpu k) := st_in (h.loc k) (by omega)
  have hmz := mst_nz h hst
  have g1 := sum_ge s k win ((s.cpu k).l "ho")
  th_rd [hp, f_nHo] at g1
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ (fr_nlive h k _ _ hst) ?_ ?_ (cntK% hp)
    (soleK% hp) mstBK% ?_
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp ((s.cpu k).l "ho") [f_nHo]
  · intro y
    have := h.nl1 y
    th_w []; split <;> omega
  · intro hm0
    simp [Store.set_def] at hm0
    omega

end Files.TmpfsHeld
