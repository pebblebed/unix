-- Copyright 2026 Pebblebed Management Company, LLC.
import files.tmpfs_held_step

/-!
# files/tmpfs_held_w4.lean

files/tmpfs_held_inv.lean's invariant across a step of each
instruction of files/tmpfs_held.lean's program that writes a shared
word, pcs 0 to 166 (PLAN.md, x-tmpfs-held-emit;
files/tmpfs_held_step.lean has the lemma and the tactics):

    0, 1            the CPU's `current` and its thread's state
    16              the teardown's read of a node's `nlive` (no
                    write: it needs that the word is 0 or 1)
    18, 21, 22      the teardown of a node: its names taken off,
                    its count cleared, its record freed
    26              the mount's record freed: no mount
    31              the mount claimed (tmpfs_mount begins)
    33 to 38        the root: allocated, its maker's reference, its
                    parent word's, `held` 1, its vnode's count 1
    41, 44          the record published; refused
    59              a crossing's reference to the root's vnode
    79              an unlink's name taken off
    104             a lookup's reference
    112, 114        a node allocated, with its maker's reference
    128             a duplicate
    160             the record unpublished after a not-busy answer
    52, 72, 97, 136, 147 and 63, 82, 107, 154, 166
                    the locks' compare-and-swaps and releases

Each is the step lemma with the kinds it does not touch kept, the
other CPUs' facts by the lemma of the word written (`fr_names`,
`fr_nlive`, `fr_mst`, `fr_held`, `fr_vcnt`, `fr_owner`), and the node
it writes split off: what this CPU held and holds of it, the old
clauses there, and arithmetic. The CPU that has the mount to itself
gets what the sums cannot say alone from its being alone
(`alone_own`, `alone_win`, `alone_vz`): that is where "the teardown
finds a count that is the node's names" is proved (21).
-/

set_option warningAsError true
-- The step closers carry one broad simp set for every pc (HACKING.md, "Rules that follow").
set_option linter.unusedSimpArgs false
-- `step_simp` reads the instruction out of a literal of 279.
set_option maxRecDepth 100000

namespace Files.TmpfsHeld
open Model

variable {n : Nat}

theorem st0 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 0) :
    Inv (step prog s k v) := by
  th_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ ?_ (ndK% hp) nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · intro c hc
    have hid := id_ne h hc
    exact (h.glob c).frame (by simp [Store.set_def, hid]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])

theorem st1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 1) :
    Inv (step prog s k v) := by
  th_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% (ndK% hp) nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp

theorem st16 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 16) :
    Inv (step prog s k v) := by
  th_facts hp
  have hn1 := h.nl1 ((s.cpu k).l "x")
  step_simp hp prog_eq
  th_loc1 hp

theorem st18 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 18) :
    Inv (step prog s k v) := by
  th_facts hp
  have hsp : spec (s.cpu k) = 1 := by simp [spec, hp, f_umNZ]
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ (fr_names h k _ _ (Or.inr hsp)) ?_ nl1K% (cntK% hp)
    (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp ((s.cpu k).l "x") []

theorem st21 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 21) :
    Inv (step prog s k v) := by
  th_facts hp
  have hsp : spec (s.cpu k) = 1 := by simp [spec, hp, f_umNZ]
  have e0 : ¬ (0 = (s.cpu k).l "x") := by omega
  have vz := alone_vz h hsp (by simp [heldV, hp, f_umTd, f_hvZ, f_pvZ, f_hoZ]) (by simp [rel, hp])
    (by simp [mid, hp]) ((s.cpu k).l "x") f_xTd.1 f_xTd.2
  have ao := alone_own h hsp (y := (s.cpu k).l "x") f_xTd.1
  have aw := alone_win h hsp ((s.cpu k).l "x")
  th_rd [hp, f_hoZ, f_poZ, f_pvZ, f_insZ, e0] at ao aw
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp ((s.cpu k).l "x") [f_hoZ, f_poZ, f_pvZ, f_insZ, e0]

theorem st22 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 22) :
    Inv (step prog s k v) := by
  th_facts hp
  have hsp : spec (s.cpu k) = 1 := by simp [spec, hp, f_umNZ]
  have hm := alone_mst h hsp
  have g1 := sum_ge s k win ((s.cpu k).l "x")
  th_rd [hp] at g1
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ (fr_nlive h k _ _ (st_spec hsp)) ?_ ?_ (cntK% hp)
    (soleK% hp) mstBK% ?_
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp ((s.cpu k).l "x") []
  · intro y
    have := h.nl1 y
    th_w []; split <;> omega
  · intro hm0
    simp [Store.set_def] at hm0
    omega

theorem st26 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 26) :
    Inv (step prog s k v) := by
  th_facts hp
  have hsp : spec (s.cpu k) = 1 := by simp [spec, hp, f_umNZ]
  have hm := alone_mst h hsp
  have a1 := (h.glob k).alV hsp
  have hv0 : heldV (s.cpu k) 1 = 0 := by simp [heldV, hp, f_umTd, f_hvZ, f_pvZ, f_hoZ]
  have a2 := (h.glob k).alH0 hsp (by omega)
  have hr0 : rel (s.cpu k) = 0 := by simp [rel, hp]
  have hm0 : mid (s.cpu k) = 0 := by simp [mid, hp]
  have hs1 := h.sole1 hm
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_mst h k _ (Or.inr (Or.inl hsp))) ?_ nl1K% (cntK% hp)
    ?_ (by simp [Store.set_def]) ?_
  · th_lo hp
  · constructor <;> th_cl hp
  · constructor <;> intro hs <;> simp [spec, f_umNZ] at hs
  · th_nd hp 1 []
  · intro SP e
    th_rd [hp, f_umNZ] at e
    th_w []
    omega
  · intro _
    refine ⟨by th_w []; omega, fun x hx1 hx2 => ?_⟩
    th_w []
    exact f_tdDone x hx1 (by simp only [NV] at hx2; omega)

theorem st31 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 31) :
    Inv (step prog s k v) := by
  th_facts hp
  step_simp hp prog_eq
  by_cases hc : s.g "mst" 0 = 0
  · simp only [hc, ite_true]
    have hz := h.none hc
    have hz1 := hz.1
    have hcn := h.count
    have r1 := inUse_root s.g
    have z1 := nz_spec (s.g "vcnt" 1)
    have hs0 := h.sole0 (Or.inl hc)
    have hv0 : s.g "vcnt" 1 = 0 := by omega
    refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_mst h k _ (Or.inr (Or.inr (by omega)))) ?_ nl1K% (cntK% hp)
      ?_ (by simp [Store.set_def]) ?_
    · th_lo hp
    · constructor <;> (try th_cl hp)
      intro _
      th_w []
      exact hz.2 1 (by decide) (by decide)
    · refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ hv => ?_⟩
      · th_rd [hp, f_hdOut, f_hvHd f_hdOut, f_pvZ, f_hoZ]; exact hv0
      · th_rd [hp]; exact hz1
      · th_w [] at hv; exact absurd hv0 hv
    · th_nd hp 1 []
    · intro SP e
      th_rd [hp, f_umZ] at e
      th_w []
      omega
    · intro hm0
      simp [Store.set_def] at hm0
  · simp only [hc, ite_false]
    th_loc1 hp

theorem st33 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 33) :
    Inv (step prog s k v) := by
  th_facts hp
  have hsp : spec (s.cpu k) = 1 := by simp [spec, hp]
  have hm := alone_mst h hsp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ (fr_nlive h k _ _ (st_spec hsp)) ?_ ?_ (cntK% hp)
    (soleK% hp) mstBK% ?_
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp 1 []
  · intro y
    have := h.nl1 y
    th_w []; split <;> omega
  · intro hm0
    simp [Store.set_def] at hm0
    omega

theorem st34 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 34) :
    Inv (step prog s k v) := by
  th_facts hp
  have g1 := sum_ge s k win 1
  th_rd [hp] at g1
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp 1 []

theorem st35 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 35) :
    Inv (step prog s k v) := by
  th_facts hp
  have g1 := sum_ge s k ownH 1
  th_rd [hp] at g1
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp 1 []

theorem st36 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 36) :
    Inv (step prog s k v) := by
  th_facts hp
  have hsp : spec (s.cpu k) = 1 := by simp [spec, hp]
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ (fr_names h k _ _ (Or.inr hsp)) ?_ nl1K% (cntK% hp)
    (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp 1 []

theorem st37 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 37) :
    Inv (step prog s k v) := by
  th_facts hp
  have hsp : spec (s.cpu k) = 1 := by simp [spec, hp]
  have hm := alone_mst h hsp
  have a1 := (h.glob k).alV hsp
  have hv0 : heldV (s.cpu k) 1 = 0 := by simp [heldV, hp, f_hdOut, f_hvHd f_hdOut, f_pvZ, f_hoZ]
  have a2 := (h.glob k).alH0 hsp (by omega)
  have hr0 : rel (s.cpu k) = 0 := by simp [rel, hp]
  have hm0 : mid (s.cpu k) = 0 := by simp [mid, hp]
  have hcn := h.count
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_held h k _ (st_spec hsp) (Or.inr (Or.inr hsp))) (ndK% hp)
    nl1K% ?_ (soleK% hp) mstBK% ?_
  · th_lo hp
  · constructor <;> th_cl hp
  · refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ hv => ?_⟩
    · th_rd [hp, f_hdOut, f_hvHd f_hdOut, f_pvZ, f_hoZ]; omega
    · th_rd [hp]
    · th_w [] at hv; omega
  · intro R M e1 e2
    th_rd [hp] at e1 e2
    rw [inUse_set _ _ _ _ (by decide)]
    th_w []
    omega
  · intro hm0
    simp [Store.set_def] at hm0
    omega

theorem st38 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 38) :
    Inv (step prog s k v) := by
  th_facts hp
  have hsp : spec (s.cpu k) = 1 := by simp [spec, hp]
  have hm := alone_mst h hsp
  have a1 := (h.glob k).alV hsp
  have hv0 : heldV (s.cpu k) 1 = 0 := by simp [heldV, hp, f_hdOut, f_hvHd f_hdOut, f_pvZ, f_hoZ]
  have a2 := (h.glob k).alH0 hsp (by omega)
  have hr0 : rel (s.cpu k) = 0 := by simp [rel, hp]
  have hm1 : mid (s.cpu k) = 1 := by simp [mid, hp]
  have hcn := h.count
  have hz : s.g "vcnt" 1 = 0 := by omega
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩
    (fr_vcnt h k _ _ (Or.inl (st_spec hsp)) (Or.inr (Or.inr hsp))) ?_ nl1K% ?_ (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · refine ⟨fun _ => ?_, fun _ hv => ?_, fun _ _ => ?_⟩
    · th_rd [hp, f_hdOut, f_hvHd f_hdOut, f_pvZ, f_hoZ]
    · th_w [] at hv
    · th_rd [hp]; omega
  · th_nd hp 1 [f_hdOut, f_hvHd f_hdOut, f_pvZ, f_hoZ]
  · intro R M e1 e2
    th_rd [hp] at e1 e2
    have iu := inUse_upd s.g 1 1 (Nat.le_refl 1) (by decide)
    have z0 := nz_spec (s.g "vcnt" 1)
    have z1 : nz 1 = 1 := rfl
    th_w []
    omega

theorem st41 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 41) :
    Inv (step prog s k v) := by
  th_facts hp
  have hsp : spec (s.cpu k) = 1 := by simp [spec, hp]
  have hm := alone_mst h hsp
  have hs1 := h.sole1 hm
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_mst h k _ (Or.inr (Or.inl hsp))) ?_ nl1K% (cntK% hp)
    ?_ (by simp [Store.set_def]) ?_
  · th_lo hp
  · constructor <;> th_cl hp
  · constructor <;> intro hs <;> simp [spec, f_umZ] at hs
  · th_nd hp 1 [f_hdOut, f_hvHd f_hdOut, f_pvZ, f_hoZ]
  · intro SP e
    th_rd [hp, f_umZ] at e
    th_w []
    omega
  · intro hm0
    simp [Store.set_def] at hm0

theorem st44 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 44) :
    Inv (step prog s k v) := by
  th_facts hp
  have hsp : spec (s.cpu k) = 1 := by simp [spec, hp]
  have hm := alone_mst h hsp
  have hs1 := h.sole1 hm
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ (fr_mst h k _ (Or.inr (Or.inl hsp))) ?_ nl1K% (cntK% hp)
    ?_ (by simp [Store.set_def]) ?_
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp 1 []
  · intro SP e
    th_rd [hp, f_umZ] at e
    th_w []
    omega
  · intro hm0
    simp [Store.set_def] at hm0

theorem st52 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 52) :
    Inv (step prog s k v) := by
  th_acq hp f_lM 1

theorem st59 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 59) :
    Inv (step prog s k v) := by
  th_facts hp
  have hM : holdsM (s.cpu k) := by simp [holdsM, hp]
  have hmst := f_msON f_msOn
  have v1 := (h.nd 1 (Nat.le_refl 1)).vref1 ⟨rfl, hmst⟩
  have hnz : s.g "vcnt" 1 ≠ 0 := by omega
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_vcnt h k _ _ (Or.inr ⟨hM, hmst⟩) (Or.inl hnz)) ?_ nl1K% ?_
    (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · constructor <;> intro hs <;> simp [spec, f_umZ] at hs
  · th_nd hp 1 [f_hdOut, f_hvHd f_hdOut, f_pvZ, f_hoZ]
  · intro R M e1 e2
    th_rd [hp] at e1 e2
    have iu := inUse_upd s.g 1 (s.g "vcnt" 1 + 1) (Nat.le_refl 1) (by decide)
    have z0 := nz_spec (s.g "vcnt" 1)
    have z1 := nz_spec (s.g "vcnt" 1 + 1)
    have hcn := h.count
    th_w []
    omega

theorem st63 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 63) :
    Inv (step prog s k v) := by
  th_rel hp f_lM f_hM

theorem st72 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 72) :
    Inv (step prog s k v) := by
  th_acq hp f_lN 0

theorem st79 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 79) :
    Inv (step prog s k v) := by
  th_facts hp
  have hN : holdsN (s.cpu k) := by simp [holdsN, hp]
  have hst : standing (s.cpu k) := st_in (h.loc k) (by omega)
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ (fr_names h k _ _ (Or.inl ⟨hN, hst⟩)) ?_ nl1K% (cntK% hp)
    (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp ((s.cpu k).l "x") [f_poZ, f_hoZ, f_insZ]

theorem st82 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 82) :
    Inv (step prog s k v) := by
  th_rel hp f_lN f_hN

theorem st97 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 97) :
    Inv (step prog s k v) := by
  th_acq hp f_lN 0

theorem st104 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 104) :
    Inv (step prog s k v) := by
  th_facts hp
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp ((s.cpu k).l "x") [f_hoZ, f_poZ, f_insZ, f_pvZ]

theorem st107 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 107) :
    Inv (step prog s k v) := by
  th_rel hp f_lN f_hN

theorem st112 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 112) :
    Inv (step prog s k v) := by
  th_facts hp
  have hst : standing (s.cpu k) := st_in (h.loc k) (by omega)
  have hmz := mst_nz h hst
  step_simp hp prog_eq
  by_cases hc : s.g "nlive" ((s.cpu k).l "x") = 0
  · simp only [hc, ite_true]
    refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ (fr_nlive h k _ _ hst) ?_ ?_ (cntK% hp)
      (soleK% hp) mstBK% ?_
    · th_lo hp
    · constructor <;> th_cl hp
    · th_nd hp ((s.cpu k).l "x") [hc]
    · intro y
      have := h.nl1 y
      th_w []; split <;> omega
    · intro hm0
      simp [Store.set_def] at hm0
      omega
  · simp only [hc, ite_false]
    th_loc1 hp

theorem st114 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 114) :
    Inv (step prog s k v) := by
  th_facts hp
  have g1 := sum_ge s k win ((s.cpu k).l "x")
  th_rd [hp] at g1
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, alK% hp⟩ frK% ?_ nl1K% (cntK% hp) (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · th_nd hp ((s.cpu k).l "x") [f_hoZ, f_poZ, f_insZ, f_pvZ]

theorem st128 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 128) :
    Inv (step prog s k v) := by
  th_facts hp
  have hst : standing (s.cpu k) := st_in (h.loc k) (by omega)
  have hd1 : 1 ≤ (s.cpu k).l "hd" := by omega
  have hnz : s.g "vcnt" ((s.cpu k).l "hd") ≠ 0 :=
    vn_pos h k hd1 (by th_rd [hp]; omega)
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_vcnt h k _ _ (Or.inl hst) (Or.inl hnz)) ?_ nl1K% ?_
    (soleK% hp) mstBK% noneK%
  · th_lo hp
  · constructor <;> th_cl hp
  · constructor <;> intro hs <;> simp [spec, f_umZ] at hs
  · th_nd hp ((s.cpu k).l "hd") [f_hvZ, f_pvZ, f_hoZ]
  · intro R M e1 e2
    th_rd [hp] at e1 e2
    have iu := inUse_upd s.g ((s.cpu k).l "hd") (s.g "vcnt" ((s.cpu k).l "hd") + 1) hd1 f_hdLe
    have z0 := nz_spec (s.g "vcnt" ((s.cpu k).l "hd"))
    have z1 := nz_spec (s.g "vcnt" ((s.cpu k).l "hd") + 1)
    have hcn := h.count
    th_w []
    omega

theorem st136 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 136) :
    Inv (step prog s k v) := by
  th_acq hp f_lM 1

theorem st147 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 147) :
    Inv (step prog s k v) := by
  th_acq hp f_lN 0

theorem st154 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 154) :
    Inv (step prog s k v) := by
  th_rel hp f_lN f_hN

theorem st160 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 160) :
    Inv (step prog s k v) := by
  th_facts hp
  have hM : holdsM (s.cpu k) := by simp [holdsM, hp]
  have hs0 := h.sole0 (Or.inr f_msON)
  have q := f_qA f_bzB
  step_simp hp prog_eq
  refine Inv.of_step h k _ _ rfl ?_ ⟨?_, ?_⟩ (fr_mst h k _ (Or.inl hM)) ?_ nl1K% (cntK% hp)
    ?_ (by simp [Store.set_def]) ?_
  · th_lo hp
  · constructor <;> th_cl hp
  · refine ⟨fun _ => ?_, fun _ hv => ?_, fun _ _ => ?_⟩
    · th_rd [hp, f_umHd, f_hvZ, f_pvZ, f_hoZ]; omega
    · th_w [] at hv; omega
    · th_rd [hp]; omega
  · th_nd hp 1 [f_umHd, f_hvZ, f_pvZ, f_hoZ, f_msON]
  · intro SP e
    th_rd [hp, f_umZ] at e
    th_w []
    omega
  · intro hm0
    simp [Store.set_def] at hm0

theorem st166 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 166) :
    Inv (step prog s k v) := by
  th_rel hp f_lM f_hM

end Files.TmpfsHeld
