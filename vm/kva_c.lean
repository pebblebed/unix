-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.kva
import concurrency.adaptive_call

/-!
# vm/kva_c.lean

The kernel map's operations with the adaptive lock's real bodies
(PLAN.md, "x-seal-lock"): the carry. vm/kva.lean proves the
invariant and the theorems over the lock's abstract bodies and
imports nothing of the real lock; this module has the program with
the real bodies inlined (`progC`), its refinement to the abstract one
by the lock's contract (`sim_ok`) and the theorems read off through
it. Until x-seal-lock these were vm/kva.lean's last section; the
names and statements are as they were. A change of the lock's real
bodies builds this module again and not the invariant.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Kva
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical

variable {n : Nat} {s : Sys n}

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0

/-! ## The same, read off the concrete program

The pc map is constructed from the test's statement (model/Call.lean,
`Contract.phiT`, the constructed map read from its one-pass table):
the client's own instructions go to themselves, moved by the bodies'
sizes, and the lock's bodies by their maps
(concurrency/adaptive_call.lean). No theorem below names a pc of
`progC` by its number: `unmap_clean_c` says where the CPU is by its
pc's image (PLAN.md, "x-seal-lock-2"). -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pte" || w == "opframe" || w == "opn" ||
                      w == "next" || w == "kcpus"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "va" || x == "f" || x == "e" ||
                      x == "x" || x == "word" || x == "members" || x == "op" || x == "held" || x == "run" ||
                      x == "i" || x == "n" || x == "head"
    φ := lockContract.phiT (test absAcquire absRelease) }

theorem respects_ok : respects rmap progA = true := by decide
/-- The test's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (lockContract.rmap (test absAcquire absRelease)) progA = true := by
  decide
/-- The program with the real bodies is the abstract one with each
call of the lock made the call of its real body. -/
theorem test_inline : lockContract.inline (test absAcquire absRelease) = test acquire release := by
  decide
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 195 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC progA = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (test absAcquire absRelease) rmap
    (lockContract.phiT_eq lockContract_ok _ (by decide)) (by decide) respects_lock respects_ok
  rwa [test_inline] at h

/-- `Abs` reads the entries, the record, the pcs, the loop counters and
the ids: what the projection keeps. -/
theorem Abs.congr {s s' : Sys n} {st : St KPage Unit (Fin n)}
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hopn : s'.g "opn" 0 = s.g "opn" 0)
    (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hpc : ∀ c, (s'.cpu c).pc = (s.cpu c).pc) (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hi : ∀ c, (s'.cpu c).l "i" = (s.cpu c).l "i") :
    Abs s' st ↔ Abs s st := by
  have hmem := memOf_same hpte
  have hst := statusOf_same hpte hopn hopf
  have hcl : ∀ c, clearedOf (s'.cpu c) = clearedOf (s.cpu c) := fun c => by simp [clearedOf, hpc, hi]
  have hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c) := fun c => by simp [phaseOf, hpc, hcl]
  have hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c) := fun c => by simp [pathsOf, hcl, hid]
  constructor
  · intro hA
    exact ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem, hA.cr3, hA.joined, hA.cpuset, hA.status.trans hst,
           hA.opsUser, hA.opsKern.same (fun c => (hph c).symm) (fun c => (hpa c).symm), hA.live⟩
  · intro hA
    exact ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem.symm, hA.cr3, hA.joined, hA.cpuset,
           hA.status.trans hst.symm, hA.opsUser, hA.opsKern.same hph hpa, hA.live⟩

theorem Abs.proj {s : Sys n} {st : St KPage Unit (Fin n)} : Abs (rmap.projS s) st ↔ Abs s st :=
  Abs.congr (fun v => by simp [RMap.projS, RMap.store, rmap]) (by simp [RMap.projS, RMap.store, rmap])
    (fun j => by simp [RMap.projS, RMap.store, rmap]) (fun c => rfl) (fun c => rfl)
    (fun c => by simp [RMap.projS, RMap.proj, RMap.locals, rmap])

/-- The combined trace of the concrete program: its steps, each with a
run of the machine, and the hardware's. -/
inductive CReachC : Sys n → St KPage Unit (Fin n) → Prop
  | start : CReachC (init n) (absOf (init n) (fun _ _ _ _ => False))
  | soft {s : Sys n} {st st' : St KPage Unit (Fin n)} (k : Fin n) (v : Nat) :
      CReachC s st → VM.Reach st st' → Abs (rmap.absS (step progC s k v)) st' → CReachC (step progC s k v) st'
  | fill {s : Sys n} {st : St KPage Unit (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) (hd : st.derivable c p x)
      (hw : st.mapsAt x w) (hr : w.r = true) :
      CReachC s st → CReachC s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {s : Sys n} {st : St KPage Unit (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) :
      CReachC s st → CReachC s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }

theorem phi_zero : rmap.φ 0 = 0 := by decide

theorem absS_init : rmap.absS (init n) = init n := by
  have hl : rmap.locals (fun _ => 0) = fun _ => 0 := by funext x; simp [RMap.locals]
  apply Sys.ext'
  · funext w i; simp [RMap.absS, RMap.store, init]
  · funext c; simp only [RMap.absS, RMap.abs, init, phi_zero, hl]
  · funext t; simp only [RMap.absS, RMap.absT, init, phi_zero, hl]

theorem creachC_inv {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReachC s st) :
    Model.Reach progC (init n) s ∧ Abs (rmap.absS s) st ∧ VM.Inv st := by
  induction h with
  | start =>
    refine ⟨Model.Reach.refl, ?_, abs_init_inv⟩
    rw [absS_init]; exact absOf_abs phaseOf_init _
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x w hd hw hr _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x w hd hw hr) ih.2.2⟩
  | evict c p x w _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x w) ih.2.2⟩

/-- Every step of the concrete program, the one the C has, has its run
of the machine. -/
theorem creachC_sim {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReachC s st) (k : Fin n) (v : Nat) :
    ∃ st', CReachC (step progC s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rcases sim_step rmap sim_ok s k v with h1 | h2
  · exact ⟨st, CReachC.soft k v h VM.Reach.refl (by rw [h1]; exact hA)⟩
  · rw [he] at hA
    obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr') (Abs.proj.1 hA)
    refine ⟨st', CReachC.soft k v h hre ?_⟩
    rw [h2, he, ← projS_step rmap respects_ok]
    exact Abs.proj.2 hA'

/-- A kept word reads the same in the concrete state and its abstraction. -/
theorem refines_word {s s' : Sys n} (he : rmap.absS s = rmap.projS s') {w : String} (hw : rmap.keepW w = true) (i : Nat) :
    s.g w i = s'.g w i := by
  have := congrArg (fun t => t.g w i) he
  simpa [RMap.absS, RMap.projS, RMap.store, hw] using this

theorem chainOf_congr {g g' : Store} (hn : ∀ f, g' "next" f = g "next" f) (f : Nat) :
    ∀ m, chainOf g' f m = chainOf g f m := by
  intro m
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [chainOf, hn]; split <;> simp [ih]

/-- The theorem the C has: when `kva_unmap_run` is about to return
`head` (its pc's image is abstract 70: the return, and the real
release's instructions after its exchange), each of the `n` frames of
the run from `va` is in no CPU's TLB and in no table, and the chain
from `head` through `vnext` is those frames, last first. -/
theorem unmap_clean_c {s : Sys n} {st : St KPage Unit (Fin n)} (h : CReachC s st) (k : Fin n)
    (hp : rmap.φ (s.cpu k).pc = 70) :
    (∀ j, j < (s.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "va" + j)))) ∧
    chainOf s.g ((s.cpu k).l "head") ((s.cpu k).l "n") = runDown (s.cpu k).id ((s.cpu k).l "n") := by
  obtain ⟨hr, hA, hI⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 70 := by rw [← refines_pc rmap he k]; exact hp
  have hva : (s'.cpu k).l "va" = (s.cpu k).l "va" := (refines_local rmap he k (by decide)).symm
  have hn : (s'.cpu k).l "n" = (s.cpu k).l "n" := (refines_local rmap he k (by decide)).symm
  have hhead : (s'.cpu k).l "head" = (s.cpu k).l "head" := (refines_local rmap he k (by decide)).symm
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  have hnext : ∀ f, s.g "next" f = s'.g "next" f := fun f => refines_word he (by decide) f
  rw [← hva, ← hn, ← hhead, ← hid, chainOf_congr hnext]
  exact clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

/-- info: 'VM.Kva.unmap_clean' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean

/-- info: 'VM.Kva.unmap_clean_c' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean_c

/-- info: 'VM.Kva.creachC_sim' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms creachC_sim

end VM.Kva
