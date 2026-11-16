-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fdg_v1
import files.fdg_v2
import files.fdg_v3
import files.fdg_v4
import files.fdg_v5
import files.fdg_v6
import files.fdg_v7

/-!
# files/fdg_vinv.lean

The physical program is the logical one seen through its tables
(PLAN.md, c26). `vstep`: one step of each, the same CPU and the same
choice, keeps the relation (files/fdg_v1.lean to fdg_v7.lean, pc by
pc). `sim`: so every state the physical program reaches (`progP`:
the slots in the tables' storages, as the C has them; the
specification's lock) stands beside a state the logical program
reaches, with the same CPUs at the same pcs with the same locals,
every word that is not a table's or a storage's the same, and every
table's slot, flag and mark the word of its storage below its size.
A simulation with no stutter and no pc map.

Read off it, of the physical program: `p_storage_out`,
`p_storage_one_table` (a table's storage is out, and is no other
table's), `p_sized` (a table with a share has a size and a storage),
`p_reserved_empty` (a reserved slot of a storage names no file),
and `p_view`, the relation itself for any other theorem of
files/fdg_inv.lean.
-/

set_option warningAsError true

namespace Files.Fdg
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat}

theorem vstep (gp : Store) (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (h2 : Inv2 s) (r : RG gp s) :
    Inv2 (step progA s k v) ∧ Rel (step progP (withG s gp) k v) (step progA s k v) := by
  by_cases c0 : (s.cpu k).pc < 30
  · exact vstep_w0 gp s k v h h2 r c0
  by_cases c1 : (s.cpu k).pc < 60
  · exact vstep_w1 gp s k v h h2 r (by omega) c1
  by_cases c2 : (s.cpu k).pc < 90
  · exact vstep_w2 gp s k v h h2 r (by omega) c2
  by_cases c3 : (s.cpu k).pc < 120
  · exact vstep_w3 gp s k v h h2 r (by omega) c3
  by_cases c4 : (s.cpu k).pc < 150
  · exact vstep_w4 gp s k v h h2 r (by omega) c4
  by_cases c5 : (s.cpu k).pc < 180
  · exact vstep_w5 gp s k v h h2 r (by omega) c5
  by_cases c6 : (s.cpu k).pc < 210
  · exact vstep_w6 gp s k v h h2 r (by omega) c6
  by_cases c7 : (s.cpu k).pc < 240
  · exact vstep_w7 gp s k v h h2 r (by omega) c7
  by_cases c8 : (s.cpu k).pc < 270
  · exact vstep_w8 gp s k v h h2 r (by omega) c8
  by_cases c9 : (s.cpu k).pc < 300
  · exact vstep_w9 gp s k v h h2 r (by omega) c9
  by_cases c10 : (s.cpu k).pc < 330
  · exact vstep_w10 gp s k v h h2 r (by omega) c10
  by_cases c11 : (s.cpu k).pc < 360
  · exact vstep_w11 gp s k v h h2 r (by omega) c11
  by_cases c12 : (s.cpu k).pc < 390
  · exact vstep_w12 gp s k v h h2 r (by omega) c12
  by_cases c13 : (s.cpu k).pc < 420
  · exact vstep_w13 gp s k v h h2 r (by omega) c13
  by_cases c14 : (s.cpu k).pc < 450
  · exact vstep_w14 gp s k v h h2 r (by omega) c14
  by_cases c15 : (s.cpu k).pc < 480
  · exact vstep_w15 gp s k v h h2 r (by omega) c15
  by_cases c16 : (s.cpu k).pc < 510
  · exact vstep_w16 gp s k v h h2 r (by omega) c16
  by_cases c17 : (s.cpu k).pc < 540
  · exact vstep_w17 gp s k v h h2 r (by omega) c17
  by_cases c18 : (s.cpu k).pc < 570
  · exact vstep_w18 gp s k v h h2 r (by omega) c18
  by_cases c19 : (s.cpu k).pc < 600
  · exact vstep_w19 gp s k v h h2 r (by omega) c19
  by_cases c20 : (s.cpu k).pc < 630
  · exact vstep_w20 gp s k v h h2 r (by omega) c20
  by_cases c21 : (s.cpu k).pc < 660
  · exact vstep_w21 gp s k v h h2 r (by omega) c21
  by_cases c22 : (s.cpu k).pc < 690
  · exact vstep_w22 gp s k v h h2 r (by omega) c22
  by_cases c23 : (s.cpu k).pc < 720
  · exact vstep_w23 gp s k v h h2 r (by omega) c23
  by_cases c24 : (s.cpu k).pc < 750
  · exact vstep_w24 gp s k v h h2 r (by omega) c24
  by_cases c25 : (s.cpu k).pc < 780
  · exact vstep_w25 gp s k v h h2 r (by omega) c25
  by_cases c26 : (s.cpu k).pc < 810
  · exact vstep_w26 gp s k v h h2 r (by omega) c26
  by_cases c27 : (s.cpu k).pc < 840
  · exact vstep_w27 gp s k v h h2 r (by omega) c27
  by_cases c28 : (s.cpu k).pc < 870
  · exact vstep_w28 gp s k v h h2 r (by omega) c28
  by_cases c29 : (s.cpu k).pc < 900
  · exact vstep_w29 gp s k v h h2 r (by omega) c29
  by_cases c30 : (s.cpu k).pc < 930
  · exact vstep_w30 gp s k v h h2 r (by omega) c30
  by_cases c31 : (s.cpu k).pc < 960
  · exact vstep_w31 gp s k v h h2 r (by omega) c31
  by_cases c32 : (s.cpu k).pc < 990
  · exact vstep_w32 gp s k v h h2 r (by omega) c32
  by_cases c33 : (s.cpu k).pc < 1020
  · exact vstep_w33 gp s k v h h2 r (by omega) c33
  by_cases c34 : (s.cpu k).pc < 1050
  · exact vstep_w34 gp s k v h h2 r (by omega) c34
  by_cases c35 : (s.cpu k).pc < 1080
  · exact vstep_w35 gp s k v h h2 r (by omega) c35
  by_cases c36 : (s.cpu k).pc < 1110
  · exact vstep_w36 gp s k v h h2 r (by omega) c36
  by_cases c37 : (s.cpu k).pc < 1140
  · exact vstep_w37 gp s k v h h2 r (by omega) c37
  by_cases c38 : (s.cpu k).pc < 1170
  · exact vstep_w38 gp s k v h h2 r (by omega) c38
  by_cases c39 : (s.cpu k).pc < 1200
  · exact vstep_w39 gp s k v h h2 r (by omega) c39
  by_cases c40 : (s.cpu k).pc < 1230
  · exact vstep_w40 gp s k v h h2 r (by omega) c40
  · exact vstep_w41 gp s k v h h2 r (by omega)

/-- **The simulation.** Every state of the physical program stands
beside a state of the logical program. -/
theorem sim {sP : Sys n} (h : Reach progP (init n) sP) :
    ∃ sA, Reach progA (init n) sA ∧ Inv2 sA ∧ Rel sP sA := by
  induction h with
  | refl => exact ⟨init n, Reach.refl, inv2_init, rel_init⟩
  | next k v _ ih =>
    obtain ⟨sA, ra, i2, rel⟩ := ih
    have hv := vstep _ sA k v (inv_reach ra) i2 rel.2.2
    rw [rel.eq]
    exact ⟨step progA sA k v, Reach.next k v ra, hv.1, hv.2⟩

/-- The relation, for any theorem of files/fdg_inv.lean: the logical
state has the invariant, and its tables' words are this memory's
storages' through each table's storage and size. -/
theorem p_view {sP : Sys n} (h : Reach progP (init n) sP) :
    ∃ sA, Inv sA ∧ sP.cpu = sA.cpu ∧
      (∀ w, ¬ isL w → ¬ isP w → ∀ i, sP.g w i = sA.g w i) ∧
      ∀ lw pw, chan lw pw → ∀ t j, j < 1024 → sA.g lw (t * 1024 + j) = viewAt sP.g pw t j := by
  obtain ⟨sA, ra, -, hc, -, r⟩ := sim h
  exact ⟨sA, inv_reach ra, hc, r.oth, r.view⟩

/-- A table's storage is out. -/
theorem p_storage_out {sP : Sys n} (h : Reach progP (init n) sP) (t : Nat) (h0 : sP.g "stor" t ≠ 0) :
    sP.g "slive" (sP.g "stor" t) = 1 := by
  obtain ⟨sA, ra, -, -, -, r⟩ := sim h
  rw [r.stor] at h0 ⊢
  rw [r.oth "slive" (by simp [isL]) (by simp [isP])]
  exact (inv_reach ra).storL t h0

/-- No two tables have one storage. -/
theorem p_storage_one_table {sP : Sys n} (h : Reach progP (init n) sP) {t t' : Nat} (hne : t ≠ t')
    (h0 : sP.g "stor" t ≠ 0) : sP.g "stor" t ≠ sP.g "stor" t' := by
  obtain ⟨sA, ra, -, -, -, r⟩ := sim h
  rw [r.stor] at h0 ⊢; rw [r.stor]
  exact (inv_reach ra).sinj t t' hne h0

/-- A table with a share has one of the two sizes and a storage. -/
theorem p_sized {sP : Sys n} (h : Reach progP (init n) sP) (t : Nat) (ht : 1 ≤ t) (hr : 1 ≤ sP.g "refs" t) :
    (sP.g "cap" t = 64 ∨ sP.g "cap" t = 1024) ∧ sP.g "stor" t ≠ 0 := by
  obtain ⟨sA, ra, -, -, -, r⟩ := sim h
  rw [r.oth "refs" (by simp [isL]) (by simp [isP])] at hr
  rw [r.cap, r.stor]
  exact (inv_reach ra).tinit t ht hr

/-- A reserved slot of a table's storage names no file. -/
theorem p_reserved_empty {sP : Sys n} (h : Reach progP (init n) sP) (t j : Nat) (h0 : sP.g "stor" t ≠ 0)
    (hj : j < sP.g "cap" t) (hj' : j < 1024) (hr : sP.g "prsv" (sP.g "stor" t * 1024 + j) ≠ 0) :
    sP.g "pslot" (sP.g "stor" t * 1024 + j) = 0 := by
  obtain ⟨sA, ra, -, -, -, r⟩ := sim h
  have e1 := r.view "resv" "prsv" (Or.inr (Or.inr ⟨rfl, rfl⟩)) t j hj'
  have e2 := r.view "slot" "pslot" (Or.inl ⟨rfl, rfl⟩) t j hj'
  rw [viewAt, ifp ⟨h0, hj⟩] at e1 e2
  rw [← e2]
  exact (inv_reach ra).rempty _ (by rw [e1]; exact hr)

/-- info: 'Files.Fdg.sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sim
/-- info: 'Files.Fdg.p_reserved_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p_reserved_empty

end Files.Fdg
