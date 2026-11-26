-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_held_step

/-!
# files/tmpfs_held_w6.lean

files/tmpfs_held_inv.lean's invariant across a step of each
instruction of files/tmpfs_held.lean's program that writes a shared
word, pcs 238 to 274: vnode_put, tmpfs_held_release and the put of
a storage reference (PLAN.md, x-tmpfs-held-emit;
files/tmpfs_held_step.lean has the lemma and the tactics):

    238, 241        vnode_put's count down of the vnode
    246, 249, 253   tmpfs_held_release: the unit put, the storage
                    node freed if it was the last
    256, 259        and `held` counted down
    267, 270, 274   a storage reference put, the node freed

A count down that finds one is two cases, by what the role's
condition reads (`ov = 1`, `oo = 1`), since `omega` does not split
an `if`. The put of a vnode by the CPU that has the mount to itself
is of the root's (`alone_pv`), and its `AloneOK` is carried across
the count down by hand (`alone`, `es`).
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false
-- `step_simp` reads the instruction out of a literal of 279.
set_option maxRecDepth 100000

namespace Files.TmpfsHeld
open Model

variable {n : Nat}

theorem st226 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 226) :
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


theorem st246 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 246) :
    Inv (step prog s k v) := by
  th_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "ocnt" ((s.cpu k).l "n") = (s.cpu k).l "oo"
  · simp only [hc, ite_true]
    rw [f_nPv] at hc
    have g1 := sum_ge s k ownH ((s.cpu k).l "pv")
    th_rd [hp] at g1
    by_cases h1 : (s.cpu k).l "oo" = 1
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · th_nd hp ((s.cpu k).l "pv") [f_nPv, hc, h1]
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · th_nd hp ((s.cpu k).l "pv") [f_nPv, hc, h1]
  · simp only [hc, ite_false]
    th_loc1 hp


theorem st249 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 249) :
    Inv (step prog s k v) := by
  th_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "ocnt" ((s.cpu k).l "n") = (s.cpu k).l "oo"
  · simp only [hc, ite_true]
    rw [f_nPv] at hc
    have g1 := sum_ge s k ownH ((s.cpu k).l "pv")
    th_rd [hp] at g1
    by_cases h1 : (s.cpu k).l "oo" = 1
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · th_nd hp ((s.cpu k).l "pv") [f_nPv, hc, h1]
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · th_nd hp ((s.cpu k).l "pv") [f_nPv, hc, h1]
  · simp only [hc, ite_false]
    th_loc1 hp


theorem st267 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 267) :
    Inv (step prog s k v) := by
  th_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "ocnt" ((s.cpu k).l "n") = (s.cpu k).l "oo"
  · simp only [hc, ite_true]
    rw [f_nPo] at hc
    have g1 := sum_ge s k ownH ((s.cpu k).l "po")
    th_rd [hp] at g1
    by_cases h1 : (s.cpu k).l "oo" = 1
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · th_nd hp ((s.cpu k).l "po") [f_nPo, hc, h1]
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · th_nd hp ((s.cpu k).l "po") [f_nPo, hc, h1]
  · simp only [hc, ite_false]
    th_loc1 hp


theorem st270 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 270) :
    Inv (step prog s k v) := by
  th_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "ocnt" ((s.cpu k).l "n") = (s.cpu k).l "oo"
  · simp only [hc, ite_true]
    rw [f_nPo] at hc
    have g1 := sum_ge s k ownH ((s.cpu k).l "po")
    th_rd [hp] at g1
    by_cases h1 : (s.cpu k).l "oo" = 1
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · th_nd hp ((s.cpu k).l "po") [f_nPo, hc, h1]
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · th_nd hp ((s.cpu k).l "po") [f_nPo, hc, h1]
  · simp only [hc, ite_false]
    th_loc1 hp


theorem st274 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 274) :
    Inv (step prog s k v) := by
  th_facts hp
  have hst : standing (s.cpu k) := st_in (h.loc k) (by omega)
  have hmz := mst_nz h hst
  have g1 := sum_ge s k win ((s.cpu k).l "po")
  th_rd [hp, f_nPo] at g1
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ (fr_nlive h k _ _ hst) ?_ ?_ (cntK% hp)
    (soleK% hp) mstBK% ?_
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp ((s.cpu k).l "po") [f_nPo]
  · intro y
    have := h.nl1 y
    th_w []; split <;> omega
  · intro hm0
    simp [Store.set_def] at hm0
    omega

theorem st253 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 253) :
    Inv (step prog s k v) := by
  th_facts hp
  have hst : standing (s.cpu k) := st_rel (by simp [rel, hp])
  have hmz := mst_nz h hst
  have g1 := sum_ge s k win ((s.cpu k).l "pv")
  th_rd [hp, f_nPv] at g1
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ (fr_nlive h k _ _ hst) ?_ ?_ (cntK% hp)
    (soleK% hp) mstBK% ?_
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp ((s.cpu k).l "pv") [f_nPv]
  · intro y
    have := h.nl1 y
    th_w []; split <;> omega
  · intro hm0
    simp [Store.set_def] at hm0
    omega

theorem st238 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 238) :
    Inv (step prog s k v) := by
  th_facts hp
  have hpv1 : 1 ≤ (s.cpu k).l "pv" := by omega
  have hv : 1 ≤ heldV (s.cpu k) ((s.cpu k).l "pv") := by (th_rd [hp]) <;> (try omega)
  have hst : standing (s.cpu k) := Or.inl ⟨_, hpv1, f_pvLe, hv⟩
  have hnz := vn_pos h k hpv1 hv
  have hcn := h.count
  step_simp hp prog_eq
  by_cases hc : s.g "vcnt" ((s.cpu k).l "pv") = (s.cpu k).l "ov"
  · simp only [hc, ite_true]
    have iu := inUse_upd s.g ((s.cpu k).l "pv") ((s.cpu k).l "ov" - 1) hpv1 f_pvLe
    have z0 := nz_spec (s.g "vcnt" ((s.cpu k).l "pv"))
    have z1 := nz_spec ((s.cpu k).l "ov" - 1)
    have alone : ∀ c' : Cpu, spec c' = spec (s.cpu k) → heldV c' 1 + 1 = heldV (s.cpu k) 1 ∨ (s.cpu k).l "pv" ≠ 1 →
        (rel c' = (if (s.cpu k).l "ov" = 1 then 1 else 0) ∧ rel (s.cpu k) = 0 ∧ mid c' = 0 ∧ mid (s.cpu k) = 0) →
        AloneOK (s.g.set "vcnt" ((s.cpu k).l "pv") ((s.cpu k).l "ov" - 1)) c' := by
      intro c' es ev er
      have key : spec c' = 1 → (s.cpu k).l "pv" = 1 ∧ s.g "vcnt" 1 = heldV (s.cpu k) 1 ∧
          (s.g "vcnt" 1 = 0 → s.g "held" 0 = rel (s.cpu k) + mid (s.cpu k)) ∧
          (s.g "vcnt" 1 ≠ 0 → s.g "held" 0 = rel (s.cpu k) + mid (s.cpu k) + 1) := by
        intro hs
        have hsk : spec (s.cpu k) = 1 := by rw [← es]; exact hs
        exact ⟨alone_pv h hsk hpv1 f_pvLe hv, (h.glob k).alV hsk, (h.glob k).alH0 hsk, (h.glob k).alH1 hsk⟩
      refine ⟨fun hs => ?_, fun hs hv0 => ?_, fun hs hv1 => ?_⟩
      · obtain ⟨e1, a1, _, _⟩ := key hs
        rw [e1] at hc ev ⊢
        simp only [Store.set_def, and_self, ite_true]
        omega
      · obtain ⟨e1, a1, a2, a3⟩ := key hs
        rw [e1] at hc hv0
        simp only [Store.set_def, and_self, ite_true] at hv0
        simp only [Store.set_def, String.reduceEq, false_and, ite_false]
        split at er <;> omega
      · obtain ⟨e1, a1, a2, a3⟩ := key hs
        rw [e1] at hc hv1
        simp only [Store.set_def, and_self, ite_true] at hv1
        simp only [Store.set_def, String.reduceEq, false_and, ite_false]
        split at er <;> omega
    by_cases h1 : (s.cpu k).l "ov" = 1
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_vcnt h k _ _ (Or.inl hst) (Or.inl hnz)) ?_ nl1K% ?_
        (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · refine alone _ (by th_rd [hp]) ?_ (by th_rd [hp, hc, h1])
        by_cases e1 : (s.cpu k).l "pv" = 1
        · left; (th_rd [hp, hc, h1, e1]) <;> (try omega)
        · right; exact e1
      · th_nd hp ((s.cpu k).l "pv") [hc, h1]
      · intro R M e1 e2
        th_rd [hp, hc, h1] at e1 e2
        th_w []
        omega
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_vcnt h k _ _ (Or.inl hst) (Or.inl hnz)) ?_ nl1K% ?_
        (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · refine alone _ (by th_rd [hp]) ?_ (by th_rd [hp, hc, h1])
        by_cases e1 : (s.cpu k).l "pv" = 1
        · left; (th_rd [hp, hc, h1, e1]) <;> (try omega)
        · right; exact e1
      · th_nd hp ((s.cpu k).l "pv") [hc, h1]
      · intro R M e1 e2
        th_rd [hp, hc, h1] at e1 e2
        th_w []
        omega
  · simp only [hc, ite_false]
    th_loc1 hp

theorem st241 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 241) :
    Inv (step prog s k v) := by
  th_facts hp
  have hpv1 : 1 ≤ (s.cpu k).l "pv" := by omega
  have hv : 1 ≤ heldV (s.cpu k) ((s.cpu k).l "pv") := by (th_rd [hp]) <;> (try omega)
  have hst : standing (s.cpu k) := Or.inl ⟨_, hpv1, f_pvLe, hv⟩
  have hnz := vn_pos h k hpv1 hv
  have hcn := h.count
  step_simp hp prog_eq
  by_cases hc : s.g "vcnt" ((s.cpu k).l "pv") = (s.cpu k).l "ov"
  · simp only [hc, ite_true]
    have iu := inUse_upd s.g ((s.cpu k).l "pv") ((s.cpu k).l "ov" - 1) hpv1 f_pvLe
    have z0 := nz_spec (s.g "vcnt" ((s.cpu k).l "pv"))
    have z1 := nz_spec ((s.cpu k).l "ov" - 1)
    have alone : ∀ c' : Cpu, spec c' = spec (s.cpu k) → heldV c' 1 + 1 = heldV (s.cpu k) 1 ∨ (s.cpu k).l "pv" ≠ 1 →
        (rel c' = (if (s.cpu k).l "ov" = 1 then 1 else 0) ∧ rel (s.cpu k) = 0 ∧ mid c' = 0 ∧ mid (s.cpu k) = 0) →
        AloneOK (s.g.set "vcnt" ((s.cpu k).l "pv") ((s.cpu k).l "ov" - 1)) c' := by
      intro c' es ev er
      have key : spec c' = 1 → (s.cpu k).l "pv" = 1 ∧ s.g "vcnt" 1 = heldV (s.cpu k) 1 ∧
          (s.g "vcnt" 1 = 0 → s.g "held" 0 = rel (s.cpu k) + mid (s.cpu k)) ∧
          (s.g "vcnt" 1 ≠ 0 → s.g "held" 0 = rel (s.cpu k) + mid (s.cpu k) + 1) := by
        intro hs
        have hsk : spec (s.cpu k) = 1 := by rw [← es]; exact hs
        exact ⟨alone_pv h hsk hpv1 f_pvLe hv, (h.glob k).alV hsk, (h.glob k).alH0 hsk, (h.glob k).alH1 hsk⟩
      refine ⟨fun hs => ?_, fun hs hv0 => ?_, fun hs hv1 => ?_⟩
      · obtain ⟨e1, a1, _, _⟩ := key hs
        rw [e1] at hc ev ⊢
        simp only [Store.set_def, and_self, ite_true]
        omega
      · obtain ⟨e1, a1, a2, a3⟩ := key hs
        rw [e1] at hc hv0
        simp only [Store.set_def, and_self, ite_true] at hv0
        simp only [Store.set_def, String.reduceEq, false_and, ite_false]
        split at er <;> omega
      · obtain ⟨e1, a1, a2, a3⟩ := key hs
        rw [e1] at hc hv1
        simp only [Store.set_def, and_self, ite_true] at hv1
        simp only [Store.set_def, String.reduceEq, false_and, ite_false]
        split at er <;> omega
    by_cases h1 : (s.cpu k).l "ov" = 1
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_vcnt h k _ _ (Or.inl hst) (Or.inl hnz)) ?_ nl1K% ?_
        (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · refine alone _ (by th_rd [hp]) ?_ (by th_rd [hp, hc, h1])
        by_cases e1 : (s.cpu k).l "pv" = 1
        · left; (th_rd [hp, hc, h1, e1]) <;> (try omega)
        · right; exact e1
      · th_nd hp ((s.cpu k).l "pv") [hc, h1]
      · intro R M e1 e2
        th_rd [hp, hc, h1] at e1 e2
        th_w []
        omega
    · refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_vcnt h k _ _ (Or.inl hst) (Or.inl hnz)) ?_ nl1K% ?_
        (soleK% hp) mstBK% noneK%
      · th_lo hp
      · constructor <;> th_cl hp
      · refine alone _ (by th_rd [hp]) ?_ (by th_rd [hp, hc, h1])
        by_cases e1 : (s.cpu k).l "pv" = 1
        · left; (th_rd [hp, hc, h1, e1]) <;> (try omega)
        · right; exact e1
      · th_nd hp ((s.cpu k).l "pv") [hc, h1]
      · intro R M e1 e2
        th_rd [hp, hc, h1] at e1 e2
        th_w []
        omega
  · simp only [hc, ite_false]
    th_loc1 hp

theorem st256 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 256) :
    Inv (step prog s k v) := by
  th_facts hp
  have hrl : rel (s.cpu k) = 1 := by simp [rel, hp]
  have hmd : mid (s.cpu k) = 0 := by simp [mid, hp]
  have hst : standing (s.cpu k) := st_rel (by omega)
  have hmz := mst_nz h hst
  have hcn := h.count
  have gr := cpuSum_ge s.cpu rel k
  step_simp hp prog_eq
  by_cases hc : s.g "held" 0 = (s.cpu k).l "oh"
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_held h k _ hst (Or.inl (by omega))) (ndK% hp) nl1K% ?_
      (soleK% hp) mstBK% ?_
    · th_lo hp
    · constructor <;> th_cl hp
    · have es : ∀ c' : Cpu, spec c' = spec (s.cpu k) → heldV c' 1 = heldV (s.cpu k) 1 → rel c' = 0 → mid c' = 0 →
          AloneOK (s.g.set "held" 0 ((s.cpu k).l "oh" - 1)) c' := by
        intro c' e1 e2 e3 e4
        refine ⟨fun hs => ?_, fun hs hv0 => ?_, fun hs hv1 => ?_⟩
        · rw [e1] at hs
          have := (h.glob k).alV hs
          simp only [Store.set_def, String.reduceEq, false_and, ite_false]
          omega
        · rw [e1] at hs
          simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv0
          have := (h.glob k).alH0 hs hv0
          simp only [Store.set_def, and_self, ite_true]
          omega
        · rw [e1] at hs
          simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv1
          have := (h.glob k).alH1 hs hv1
          simp only [Store.set_def, and_self, ite_true]
          omega
      exact es _ (by th_rd [hp]) (by th_rd [hp]) (by th_rd [hp, hc]) (by th_rd [hp])
    · intro R M e1 e2
      th_rd [hp, hc] at e1 e2
      rw [inUse_set _ _ _ _ (by decide)]
      th_w []
      omega
    · intro hm0
      simp [Store.set_def] at hm0
      omega
  · simp only [hc, ite_false]
    th_loc1 hp

theorem st259 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 259) :
    Inv (step prog s k v) := by
  th_facts hp
  have hrl : rel (s.cpu k) = 1 := by simp [rel, hp]
  have hmd : mid (s.cpu k) = 0 := by simp [mid, hp]
  have hst : standing (s.cpu k) := st_rel (by omega)
  have hmz := mst_nz h hst
  have hcn := h.count
  have gr := cpuSum_ge s.cpu rel k
  step_simp hp prog_eq
  by_cases hc : s.g "held" 0 = (s.cpu k).l "oh"
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_held h k _ hst (Or.inl (by omega))) (ndK% hp) nl1K% ?_
      (soleK% hp) mstBK% ?_
    · th_lo hp
    · constructor <;> th_cl hp
    · have es : ∀ c' : Cpu, spec c' = spec (s.cpu k) → heldV c' 1 = heldV (s.cpu k) 1 → rel c' = 0 → mid c' = 0 →
          AloneOK (s.g.set "held" 0 ((s.cpu k).l "oh" - 1)) c' := by
        intro c' e1 e2 e3 e4
        refine ⟨fun hs => ?_, fun hs hv0 => ?_, fun hs hv1 => ?_⟩
        · rw [e1] at hs
          have := (h.glob k).alV hs
          simp only [Store.set_def, String.reduceEq, false_and, ite_false]
          omega
        · rw [e1] at hs
          simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv0
          have := (h.glob k).alH0 hs hv0
          simp only [Store.set_def, and_self, ite_true]
          omega
        · rw [e1] at hs
          simp only [Store.set_def, String.reduceEq, false_and, ite_false] at hv1
          have := (h.glob k).alH1 hs hv1
          simp only [Store.set_def, and_self, ite_true]
          omega
      exact es _ (by th_rd [hp]) (by th_rd [hp]) (by th_rd [hp, hc]) (by th_rd [hp])
    · intro R M e1 e2
      th_rd [hp, hc] at e1 e2
      rw [inUse_set _ _ _ _ (by decide)]
      th_w []
      omega
    · intro hm0
      simp [Store.set_def] at hm0
      omega
  · simp only [hc, ite_false]
    th_loc1 hp

end Files.TmpfsHeld
