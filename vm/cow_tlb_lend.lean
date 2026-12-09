-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.cow_lend
import vm.cow_ref_tlb

/-!
# vm/cow_tlb_lend.lean

vm/cow_tlb.lean's link to the TLB machine, of the program with the
HAND-OFF acquire and release inlined (vm/cow_lend.lean's `progLend`;
PEB-1099, S4b; at the hand-off bodies since PEB-1144): vm/cow_ref_tlb.lean's `CReachC`, `creachC_sim` and
`share_clean_c`, which are of the previous bodies, stated of the
hand-off ones (`CReachL`, `creachL_sim`, `share_clean_lend`) in the
same statements, with the hand-off contract's map for the previous
one.

This module reaches both pairs of bodies, and is named for it in
tools/sealcheck.allow (kind carry). The hand-off ones it reaches
through vm/cow_lend.lean. The previous ones it reaches only because
the two lemmas `share_clean_lend` stands on, `cached_write_of` and
`share_clean_of`, which are of the program over the lock's
SPECIFICATION (`progA`), are in vm/cow_ref_tlb.lean. Nothing of the
previous bodies is used or stated: no theorem here names `progC`,
`acquire` or `release`, and none is new of them.

Sequential consistency, the cross-call one step as in
vm/cow_tlb.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Cow
open Model Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

theorem phi_zero_lend : lmap.φ 0 = 0 := gate2Contract.phi_zero gate2Contract_ok _

/-- `Abs` reads only kept words, pcs and kept locals. -/
theorem Abs.proj_lend {s : Sys n} {st : St CPage Nat (Fin n)} : Abs (lmap.projS s) st ↔ Abs s st := by
  have hpte : ∀ v, (lmap.projS s).g "pte" v = s.g "pte" v := fun v =>
    RMap.store_kept lmap (w := "pte") (by decide) s.g v
  have hprm : ∀ v, (lmap.projS s).g "prm" v = s.g "prm" v := fun v =>
    RMap.store_kept lmap (w := "prm") (by decide) s.g v
  have hS : ∀ c, ((lmap.projS s).cpu c).l "S" = (s.cpu c).l "S" := fun c => by
    simp [RMap.projS, RMap.proj, RMap.locals, show lmap.keepL "S" = true by decide,
      show lmap.keepL "va" = true by decide]
  have hva : ∀ c, ((lmap.projS s).cpu c).l "va" = (s.cpu c).l "va" := fun c => by
    simp [RMap.projS, RMap.proj, RMap.locals, show lmap.keepL "S" = true by decide,
      show lmap.keepL "va" = true by decide]
  have hpc : ∀ c, ((lmap.projS s).cpu c).pc = (s.cpu c).pc := fun _ => rfl
  have hcr : ∀ c, cr3Of ((lmap.projS s).cpu c) = cr3Of (s.cpu c) := fun c => by simp only [cr3Of, hpc, hS]
  have hdet : ∀ c, inDet ((lmap.projS s).cpu c) ↔ inDet (s.cpu c) := fun c => by simp only [inDet, hpc]
  have hop : ∀ c, inOp ((lmap.projS s).cpu c) ↔ inOp (s.cpu c) := fun c => by simp only [inOp, inDet, hpc]
  constructor
  · intro hA
    exact hA.stutter (fun v => (hpte v).symm) (fun v _ => (hprm v).symm) (fun c => (hcr c).symm)
      (fun c => (hdet c).symm) (fun c => (hop c).symm) (fun c _ => ⟨(hS c).symm, (hva c).symm⟩)
  · intro hA
    exact hA.stutter hpte (fun v _ => hprm v) hcr hdet hop (fun c _ => ⟨hS c, hva c⟩)

/-- The program with the hand-off lock and the machine, each stepping:
vm/cow_tlb.lean's `CReach` with `progLend`. -/
inductive CReachL : Sys n → St CPage Nat (Fin n) → Prop
  | start : CReachL (init n) (absOf (init n) (fun _ _ _ _ => False))
  | soft {s : Sys n} {st st' : St CPage Nat (Fin n)} (k : Fin n) (v : Nat) :
      CReachL s st → VM.Reach st st' → Abs (lmap.absS (step progLend s k v)) st' → CReachL (step progLend s k v) st'
  | fill {s : Sys n} {st : St CPage Nat (Fin n)} (c : Fin n) (p : Path) (x : CPage) (w : Perm) (hd : st.derivable c p x)
      (hw : st.mapsAt x w) (hr : w.r = true) :
      CReachL s st → CReachL s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {s : Sys n} {st : St CPage Nat (Fin n)} (c : Fin n) (p : Path) (x : CPage) (w : Perm) :
      CReachL s st → CReachL s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }

theorem absS_init_lend : lmap.absS (init n) = init n := by
  have hl : lmap.locals (fun _ => 0) = fun _ => 0 := by funext x; simp [RMap.locals]
  apply Sys.ext'
  · funext w i; simp [RMap.absS, RMap.store, init]
  · funext c; simp only [RMap.absS, RMap.abs, init, phi_zero_lend, hl]
  · funext t; simp only [RMap.absS, RMap.absT, init, phi_zero_lend, hl]

/-- Along every combined trace the program with the hand-off lock is
reachable, the
machine's state is its abstraction's, and the machine's invariant
holds. -/
theorem creachL_inv {s : Sys n} {st : St CPage Nat (Fin n)} (h : CReachL s st) :
    Model.Reach progLend (init n) s ∧ Abs (lmap.absS s) st ∧ VM.Inv st := by
  induction h with
  | start =>
    refine ⟨Model.Reach.refl, ?_, abs_init_inv⟩
    rw [absS_init_lend]; exact absOf_abs (fun c => by simp [inOp, inDet, init]) _
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x w hd hw hr _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x w hd hw hr) ih.2.2⟩
  | evict c p x w _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x w) ih.2.2⟩

/-- Every step of the program with the hand-off lock has its run of the
machine. -/
theorem creachL_sim {s : Sys n} {st : St CPage Nat (Fin n)} (h : CReachL s st) (k : Fin n) (v : Nat) :
    ∃ st', CReachL (step progLend s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creachL_inv h
  obtain ⟨s', hr', he⟩ := refines_lend hr
  rcases sim_step lmap sim_lend s k v with h1 | h2
  · exact ⟨st, CReachL.soft k v h VM.Reach.refl (by rw [h1]; exact hA)⟩
  · rw [he] at hA
    obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr') (Abs.proj_lend.1 hA)
    refine ⟨st', CReachL.soft k v h hre ?_⟩
    rw [h2, he, ← projS_step lmap respects_lmap]
    exact Abs.proj_lend.2 hA'

/-- No write through a stale entry once the protect has returned, of
the program with the hand-off lock: when the share is about to count
its new reference (its pc's image under the map is abstract 69, after
the write-protect and its cross-call), no CPU of any space holds a
cached pair for the entry that allows writing. -/
theorem share_clean_lend {st : St CPage Nat (Fin n)} (h : CReachL s st) (k : Fin n) (hp : lmap.φ (s.cpu k).pc = 69)
    (c : Fin n) (p : Path) (w : Perm) (hc : st.cache c p (.leaf ((s.cpu k).l "e")) w) : w.w = false := by
  obtain ⟨hr, hA, hV⟩ := creachL_inv h
  obtain ⟨s', hr', he⟩ := refines_lend hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 69 := by rw [← refines_pc lmap he k]; exact hp
  have hl : (s'.cpu k).l "e" = (s.cpu k).l "e" := (refines_local lmap he k (by decide)).symm
  rw [← hl] at hc
  exact share_clean_of hr' (Abs.proj_lend.1 hA) hV k hpc c p w hc

/-- info: 'VM.Cow.creachL_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms creachL_sim
/-- info: 'VM.Cow.share_clean_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms share_clean_lend

end VM.Cow
