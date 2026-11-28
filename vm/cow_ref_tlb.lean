-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.cow_ref
import vm.cow_tlb

/-!
# vm/cow_ref_tlb.lean

vm/cow_tlb.lean's link to the TLB machine, of the program with the
lock's real bodies (vm/cow_ref.lean's `progC`). A module of its own
beside cow_ref.lean, so that cow_ref.lean and what imports it
(cow_ref_tso.lean) do not see vm/tlb.lean's `VM.Reach` beside
`Model.Reach`.

The link to the TLB machine (vm/cow_tlb.lean) is carried the same
way, as vm/space_sim.lean carries vm/space.lean's: `CReachC` is the
concrete program and the machine stepping together, a concrete step
paired with a run of the machine to a state `Abs` relates to the
step's abstraction; `creachC_inv` gives the program reachable, `Abs`
and the machine's invariant along it, and `creachC_sim` that every
concrete step has its run (`sim_step`: a stutter, or one abstract
step, which vm/cow_tlb.lean's `sim` runs). `share_clean_c` is
vm/cow_tlb.lean's `share_clean` at the concrete pc of abstract 69
(160, read off the pc map); its proof is `share_clean`'s, restated
from the three facts `CReach` gives (`cached_write_of`,
`share_clean_of`), since the abstract state reached is not on a
`CReach` trace of its own.

SC, the lock's real bodies, the cross-call one step as in
vm/cow_tlb.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Cow
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-! ## The TLB machine, of the concrete program -/

/-- `Abs` reads only kept words, pcs and kept locals. -/
theorem Abs.proj {s : Sys n} {st : St CPage Nat (Fin n)} : Abs (rmap.projS s) st ↔ Abs s st := by
  have hpte : ∀ v, (rmap.projS s).g "pte" v = s.g "pte" v := fun v => by simp [RMap.projS, RMap.store, rmap]
  have hprm : ∀ v, (rmap.projS s).g "prm" v = s.g "prm" v := fun v => by simp [RMap.projS, RMap.store, rmap]
  have hS : ∀ c, ((rmap.projS s).cpu c).l "S" = (s.cpu c).l "S" := fun c => by
    simp [RMap.projS, RMap.proj, RMap.locals, rmap]
  have hva : ∀ c, ((rmap.projS s).cpu c).l "va" = (s.cpu c).l "va" := fun c => by
    simp [RMap.projS, RMap.proj, RMap.locals, rmap]
  have hpc : ∀ c, ((rmap.projS s).cpu c).pc = (s.cpu c).pc := fun _ => rfl
  have hcr : ∀ c, cr3Of ((rmap.projS s).cpu c) = cr3Of (s.cpu c) := fun c => by simp only [cr3Of, hpc, hS]
  have hdet : ∀ c, inDet ((rmap.projS s).cpu c) ↔ inDet (s.cpu c) := fun c => by simp only [inDet, hpc]
  have hop : ∀ c, inOp ((rmap.projS s).cpu c) ↔ inOp (s.cpu c) := fun c => by simp only [inOp, inDet, hpc]
  constructor
  · intro hA
    exact hA.stutter (fun v => (hpte v).symm) (fun v _ => (hprm v).symm) (fun c => (hcr c).symm)
      (fun c => (hdet c).symm) (fun c => (hop c).symm) (fun c _ => ⟨(hS c).symm, (hva c).symm⟩)
  · intro hA
    exact hA.stutter hpte (fun v _ => hprm v) hcr hdet hop (fun c _ => ⟨hS c, hva c⟩)

/-- The concrete program and the machine, each stepping: vm/cow_tlb.lean's
`CReach` with the program as the C has it. -/
inductive CReachC : Sys n → St CPage Nat (Fin n) → Prop
  | start : CReachC (init n) (absOf (init n) (fun _ _ _ _ => False))
  | soft {s : Sys n} {st st' : St CPage Nat (Fin n)} (k : Fin n) (v : Nat) :
      CReachC s st → VM.Reach st st' → Abs (rmap.absS (step progC s k v)) st' → CReachC (step progC s k v) st'
  | fill {s : Sys n} {st : St CPage Nat (Fin n)} (c : Fin n) (p : Path) (x : CPage) (w : Perm) (hd : st.derivable c p x)
      (hw : st.mapsAt x w) (hr : w.r = true) :
      CReachC s st → CReachC s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {s : Sys n} {st : St CPage Nat (Fin n)} (c : Fin n) (p : Path) (x : CPage) (w : Perm) :
      CReachC s st → CReachC s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }

theorem absS_init : rmap.absS (init n) = init n := by
  have hl : rmap.locals (fun _ => 0) = fun _ => 0 := by funext x; simp [RMap.locals]
  apply Sys.ext'
  · funext w i; simp [RMap.absS, RMap.store, init]
  · funext c; simp only [RMap.absS, RMap.abs, init, phi_zero, hl]
  · funext t; simp only [RMap.absS, RMap.absT, init, phi_zero, hl]

/-- Along every combined trace the concrete program is reachable, the
machine's state is its abstraction's, and the machine's invariant
holds. -/
theorem creachC_inv {s : Sys n} {st : St CPage Nat (Fin n)} (h : CReachC s st) :
    Model.Reach progC (init n) s ∧ Abs (rmap.absS s) st ∧ VM.Inv st := by
  induction h with
  | start =>
    refine ⟨Model.Reach.refl, ?_, abs_init_inv⟩
    rw [absS_init]; exact absOf_abs (fun c => by simp [inOp, inDet, init]) _
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x w hd hw hr _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x w hd hw hr) ih.2.2⟩
  | evict c p x w _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x w) ih.2.2⟩

/-- Every step of the concrete program has its run of the machine. -/
theorem creachC_sim {s : Sys n} {st : St CPage Nat (Fin n)} (h : CReachC s st) (k : Fin n) (v : Nat) :
    ∃ st', CReachC (step progC s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := refines hr
  rcases sim_step rmap sim_ok s k v with h1 | h2
  · exact ⟨st, CReachC.soft k v h VM.Reach.refl (by rw [h1]; exact hA)⟩
  · rw [he] at hA
    obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr') (Abs.proj.1 hA)
    refine ⟨st', CReachC.soft k v h hre ?_⟩
    rw [h2, he, ← projS_step rmap respects_ok]
    exact Abs.proj.2 hA'

/-- vm/cow_tlb.lean's `cached_write`, from the three facts its trace
gives. -/
theorem cached_write_of {st : St CPage Nat (Fin n)} (hr : Model.Reach progA (init n) s) (hA : Abs s st) (hV : VM.Inv st)
    (c : Fin n) (p : Path) (e : Nat) (w : Perm) (hc : st.cache c p (.leaf e) w) (hw : w.w = true) :
    (s.g "pte" e ≠ 0 ∧ s.g "prm" e = 1) ∨
    ∃ k : Fin n, inOp (s.cpu k) ∧ (s.cpu k).l "S" = cr3Of (s.cpu c) := by
  rcases hV.permOK c p _ w hc with hg | ⟨op, hop, -, -⟩
  · obtain ⟨hpte, hle⟩ := grants_leaf hA e w hg
    have hw' := hle.1 hw
    refine Or.inl ⟨hpte, ?_⟩
    rcases (inv_reach hr).prmC e with h0 | h0 | h0
    · rw [h0] at hw'; simp [VM.Prot.permOfProt] at hw'
    · exact h0
    · rw [h0] at hw'; simp [VM.Prot.permOfProt] at hw'
  · right
    have hown : st.ownerOf (st.cr3 c) p = .kern ∨ st.ownerOf (st.cr3 c) p = .user (st.cr3 c) := by
      cases p with
      | nil => exact Or.inr rfl
      | cons i r => simp only [St.ownerOf]; split <;> simp
    rcases hown with ho | ho
    · rw [ho, hA.opsKern] at hop; cases hop
    · rw [ho] at hop
      refine Classical.byContradiction fun hne => ?_
      have := hA.opsNone (st.cr3 c) (fun k hk hS => hne ⟨k, hk, by rw [hS, hA.cr3]⟩)
      rw [this] at hop; cases hop

/-- vm/cow_tlb.lean's `share_clean`, from the three facts its trace
gives. -/
theorem share_clean_of {st : St CPage Nat (Fin n)} (hr : Model.Reach progA (init n) s) (hA : Abs s st) (hV : VM.Inv st)
    (k : Fin n) (hp : (s.cpu k).pc = 69)
    (c : Fin n) (p : Path) (w : Perm) (hc : st.cache c p (.leaf ((s.cpu k).l "e")) w) : w.w = false := by
  have hI := inv_reach hr
  have hk := hI.cpu k
  have hE := hk.eE (by omega)
  have hsf := hk.shF (by omega)
  have hpr := hk.shProt (by omega)
  have hcd := hk.shCode (by omega) hsf.2
  have hva := hk.vaR (by omega)
  have hS := hk.sR (by omega)
  have hst : st.status (.leaf ((s.cpu k).l "e")) = .reachable := by
    have hne : s.g "pte" ((s.cpu k).l "e") ≠ 0 := by rw [hsf.1]; exact hsf.2
    have hent : entOK ((s.cpu k).l "e") := by unfold entOK; omega
    rw [hA.status]; simp only [statusOf, hent, hne, ne_eq, not_false_eq_true, and_self, ite_true]
  have hwalk := reachable_agrees hV c p _ ⟨w, hc⟩ hst
  have hcr := walk_leaf hA _ _ _ hwalk
  cases hwv : w.w with
  | false => rfl
  | true =>
    exfalso
    rcases cached_write_of hr hA hV c p _ w hc hwv with ⟨_, h1⟩ | ⟨kk, hkk, hS'⟩
    · rw [hpr] at h1; omega
    · have hkl : holdsL (s.cpu k) := by unfold holdsL; omega
      have hcr3 := hA.cr3 c
      have : kk = k := hI.op_excl hkk hkl (by omega)
      subst this
      unfold inOp inDet at hkk; omega

/-- No write through a stale entry once the protect has returned, of
the program as the C has it: when the share is about to count its new
reference (its pc's image under the map is abstract 69, after the write-protect and
its cross-call), no CPU of any space holds a cached pair for the
entry that allows writing. -/
theorem share_clean_c {st : St CPage Nat (Fin n)} (h : CReachC s st) (k : Fin n) (hp : rmap.φ (s.cpu k).pc = 69)
    (c : Fin n) (p : Path) (w : Perm) (hc : st.cache c p (.leaf ((s.cpu k).l "e")) w) : w.w = false := by
  obtain ⟨hr, hA, hV⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := refines hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 69 := by rw [← refines_pc rmap he k]; exact hp
  have hl : (s'.cpu k).l "e" = (s.cpu k).l "e" := (refines_local rmap he k (by decide)).symm
  rw [← hl] at hc
  exact share_clean_of hr' (Abs.proj.1 hA) hV k hpc c p w hc

/-- info: 'VM.Cow.creachC_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms creachC_sim

/-- info: 'VM.Cow.share_clean_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms share_clean_c
end VM.Cow
