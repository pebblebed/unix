-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_sim
import concurrency.adaptive_call

/-!
# vm/space_c.lean

A user address space's operations with the adaptive lock's real
bodies (PLAN.md, "x-seal-lock"): the carry. vm/space_sim.lean
proves the link to the TLB machine and the theorems over the lock's
abstract bodies and imports nothing of the real lock; this module
has the program with the real bodies inlined (`progC`), its
refinement to the abstract one by the lock's contract (`sim_ok`) and
the theorems read off through it. Until x-seal-lock these were
vm/space_sim.lean's last section; the names and statements are as
they were. A change of the lock's real bodies builds this module
again and not the simulation.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Space
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec
open Classical
open VM.Prot (permOfProt)

variable {n : Nat} {s : Sys n}

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0

/-! ## The same, read off the concrete program

The pc map is constructed from the test's statement (model/Call.lean,
`Contract.phiT`): the space's own instructions go to themselves, moved
by the bodies' sizes, and the lock's bodies by their maps
(concurrency/adaptive_call.lean). No theorem below names a pc of
`progC` by its number: each says where a CPU is by its pc's image
(PLAN.md, "x-seal-lock-2"). -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "pte" || w == "opframe" || w == "opn" ||
                      w == "next" || w == "cr3" || w == "joined" || w == "prm" || w == "own" || w == "owe"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "va" || x == "f" || x == "e" ||
                      x == "x" || x == "word" || x == "op" || x == "held" || x == "run" ||
                      x == "i" || x == "n" || x == "head" || x == "S" || x == "T" || x == "dead" ||
                      x == "pr" || x == "prot" || x == "pdone" ||
                      x == "tc" || x == "y" || x == "d" || x == "o" || x == "to" || x == "X" || x == "att" ||
                      x == "h" || x == "q" || x == "arg" || x == "cur" ||
                      x == "gone" || x == "k" || x == "j" || x == "tr"
    φ := lockContract.phiT (test absAcquire absRelease) }

theorem respects_ok : respects rmap progA = true := by decide +kernel
/-- The test's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (lockContract.rmap (test absAcquire absRelease)) progA = true := by
  decide +kernel
/-- The program with the real bodies is the abstract one with each
call of the lock made the call of its real body. -/
theorem test_inline : lockContract.inline (test absAcquire absRelease) = test acquire release := by
  decide +kernel
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 534 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC progA = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (test absAcquire absRelease) rmap
    (lockContract.phiT_eq lockContract_ok _ (by decide)) (by decide) respects_lock respects_ok
  rwa [test_inline] at h

/-- `Abs` reads the entries, the records, the switch words, the pcs,
the loop counters, the `dead` flags and the ids: what the projection
keeps. -/
theorem Abs.congr {s s' : Sys n} {st : St KPage Nat (Fin n)}
    (hpte : ∀ v, s'.g "pte" v = s.g "pte" v) (hprm : ∀ v, s'.g "prm" v = s.g "prm" v) (hopn : ∀ S, s'.g "opn" S = s.g "opn" S)
    (hopf : ∀ j, s'.g "opframe" j = s.g "opframe" j)
    (hcr3 : ∀ c, s'.g "cr3" c = s.g "cr3" c) (hjoined : ∀ c, s'.g "joined" c = s.g "joined" c)
    (hpc : ∀ c, (s'.cpu c).pc = (s.cpu c).pc) (hid : ∀ c, (s'.cpu c).id = (s.cpu c).id)
    (hi : ∀ c, (s'.cpu c).l "i" = (s.cpu c).l "i") (hdead : ∀ c, (s'.cpu c).l "dead" = (s.cpu c).l "dead")
    (hgone : ∀ c, (s'.cpu c).l "gone" = (s.cpu c).l "gone") :
    Abs s' st ↔ Abs s st := by
  have hl : Same s s' := same_congr hid (fun c => by rw [hpc]) hdead hgone
  have hmem := memOf_same hpte hl
  have hst := statusOf_same hpte hl hopn hopf
  have hcl : ∀ c, clearedOf (s'.cpu c) = clearedOf (s.cpu c) := fun c => by simp [clearedOf, hpc, hi]
  have hph : ∀ c, phaseOf (s'.cpu c) = phaseOf (s.cpu c) := fun c => by simp [phaseOf, hpc, hcl]
  have hpa : ∀ c, pathsOf (s'.cpu c) = pathsOf (s.cpu c) := fun c => by simp [pathsOf, hcl, hid, hpc]
  have hj : ∀ c : Fin n, joinedSp s' c = joinedSp s c := joinedSp_same hcr3 hjoined
  constructor
  · intro hA
    exact ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem, fun c => (hA.cr3 c).trans (hcr3 c.val),
           fun c => (hA.joined c).trans (hj c), hA.cpuset, hA.status.trans hst, hA.opsKern,
           fun c => by rw [← hid]; exact (hA.opsUser c).same (hph c).symm (hpa c).symm,
           fun S hS => hA.opsOther S (fun c => by rw [hid]; exact hS c),
           fun S => (hA.live S).trans (hl S).1,
           fun v hv => (hA.perm v (by first | (rw [← hpte v]; exact hv) | (rw [hpte v]; exact hv))).trans (by rw [hprm v])⟩
  · intro hA
    exact ⟨hA.split, hA.root, hA.kroot, hA.mem.trans hmem.symm, fun c => (hA.cr3 c).trans (hcr3 c.val).symm,
           fun c => (hA.joined c).trans (hj c).symm, hA.cpuset, hA.status.trans hst.symm, hA.opsKern,
           fun c => by rw [hid]; exact (hA.opsUser c).same (hph c) (hpa c),
           fun S hS => hA.opsOther S (fun c => by rw [← hid]; exact hS c),
           fun S => (hA.live S).trans (hl S).1.symm,
           fun v hv => (hA.perm v (by first | (rw [hpte v]; exact hv) | (rw [← hpte v]; exact hv))).trans (by rw [hprm v])⟩

theorem Abs.proj {s : Sys n} {st : St KPage Nat (Fin n)} : Abs (rmap.projS s) st ↔ Abs s st :=
  Abs.congr (fun v => by simp [RMap.projS, RMap.store, rmap]) (fun v => by simp [RMap.projS, RMap.store, rmap])
    (fun S => by simp [RMap.projS, RMap.store, rmap])
    (fun j => by simp [RMap.projS, RMap.store, rmap]) (fun c => by simp [RMap.projS, RMap.store, rmap])
    (fun c => by simp [RMap.projS, RMap.store, rmap]) (fun c => rfl) (fun c => rfl)
    (fun c => by simp [RMap.projS, RMap.proj, RMap.locals, rmap])
    (fun c => by simp [RMap.projS, RMap.proj, RMap.locals, rmap])
    (fun c => by simp [RMap.projS, RMap.proj, RMap.locals, rmap])

inductive CReachC : Sys n → St KPage Nat (Fin n) → Prop
  | start : CReachC (init n) (absOf (init n) (fun _ _ _ _ => False))
  | soft {s : Sys n} {st st' : St KPage Nat (Fin n)} (k : Fin n) (v : Nat) :
      CReachC s st → VM.Reach st st' → Abs (rmap.absS (step progC s k v)) st' → CReachC (step progC s k v) st'
  | fill {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) (hd : st.derivable c p x)
      (hw : st.mapsAt x w) (hr : w.r = true) :
      CReachC s st → CReachC s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) :
      CReachC s st → CReachC s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }

theorem phi_zero : rmap.φ 0 = 0 := by decide

theorem absS_init : rmap.absS (init n) = init n := by
  have hl : rmap.locals (fun _ => 0) = fun _ => 0 := by funext x; simp [RMap.locals]
  apply Sys.ext'
  · funext w i; simp [RMap.absS, RMap.store, init]
  · funext c; simp only [RMap.absS, RMap.abs, init, phi_zero, hl]
  · funext t; simp only [RMap.absS, RMap.absT, init, phi_zero, hl]

theorem creachC_inv {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) :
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
theorem creachC_sim {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n) (v : Nat) :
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

/-- The theorem the C has: when `space_unmap_run` is about to return
`head` (its pc's image is abstract 72: the return, and the real
release's instructions after its exchange), each of the `n` frames of
the run from `va` is in no CPU's TLB and in no table, and the chain
from `head` through `vnext` is those frames, last first. -/
theorem unmap_clean_c {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n)
    (hp : rmap.φ (s.cpu k).pc = 72) :
    (∀ j, j < (s.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "va" + j)))) ∧
    chainOf s.g ((s.cpu k).l "head") ((s.cpu k).l "n") = runDown (s.cpu k).id ((s.cpu k).l "n") := by
  obtain ⟨hr, hA, hI⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 72 := by rw [← refines_pc rmap he k]; exact hp
  have hva : (s'.cpu k).l "va" = (s.cpu k).l "va" := (refines_local rmap he k (by decide)).symm
  have hn : (s'.cpu k).l "n" = (s.cpu k).l "n" := (refines_local rmap he k (by decide)).symm
  have hhead : (s'.cpu k).l "head" = (s.cpu k).l "head" := (refines_local rmap he k (by decide)).symm
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  have hnext : ∀ f, s.g "next" f = s'.g "next" f := fun f => refines_word he (by decide) f
  rw [← hva, ← hn, ← hhead, ← hid, chainOf_congr hnext]
  exact clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

/-- The theorem the C has for the destroy: when `space_destroy` has
freed the user half (its pc's image is abstract 115, after
`space_half_free`), the
space's root, its table and every frame of its run are in no CPU's
TLB and in no table, and no flush was done. -/
theorem destroy_clean_c {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n)
    (hp : rmap.φ (s.cpu k).pc = 115) :
    ((∀ c p, ¬ st.tlb c p (.uroot ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.uroot ((s.cpu k).id + 1)))) ∧
    ((∀ c p, ¬ st.tlb c p (.utab ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((s.cpu k).id + 1)))) ∧
    ∀ j, j < 4 →
      (∀ c p, ¬ st.tlb c p (.frame (pg (s.cpu k).id j))) ∧ (∀ P i, st.mem P i ≠ some (.frame (pg (s.cpu k).id j))) := by
  obtain ⟨hr, hA, hI⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 115 := by rw [← refines_pc rmap he k]; exact hp
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  rw [← hid]
  exact destroy_clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

set_option maxRecDepth 8000 in
/-- The theorem the C has for the trim: when `space_trim`'s
cross-call has returned (its pc's image is abstract 219, the call of
`space_tables_free` that gives the frame back), the table is in no
CPU's TLB at any path, its own among them (the paging-structure
entry), and no table names it. tlb.lean's `done_clean`, read off the
program through the lock's refinement map. -/
theorem trim_clean_c {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n)
    (hp : rmap.φ (s.cpu k).pc = 219) :
    (∀ c p, ¬ st.tlb c p (.utab ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((s.cpu k).id + 1))) := by
  obtain ⟨hr, hA, hI⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 219 := by rw [← refines_pc rmap he k]; exact hp
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  rw [← hid]
  exact trim_clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

/-- info: 'VM.Space.trim_clean_c' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms trim_clean_c

/-- info: 'VM.Space.trim_gone_uncached' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms trim_gone_uncached

/-- info: 'VM.Space.unmap_clean' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean

/-- info: 'VM.Space.destroy_clean' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms destroy_clean

/-- info: 'VM.Space.destroy_clean_c' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms destroy_clean_c

/-- info: 'VM.Space.unmap_clean_c' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean_c

/-- info: 'VM.Space.creachC_sim' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms creachC_sim

/-- The theorem the C has for the narrowing: when `space_protect` has
narrowed the run's first page and the cross-call has returned and the
operation is done (its pc's image is abstract 182, the assignment of `old` after the
flush), the table holds the page's frame with the narrowed permission,
read-only or none, and no CPU that owns a path through the space's user
half holds a pair for the page with a right that permission lacks; for
none, no pair at all (every cached pair is readable, tlb.lean's
`cacheR`): the old permission is gone from every TLB before the
widening, if any, and before `space_protect` returns. tlb.lean's `narrow_done_clean`, read off the
program through the lock's refinement map. -/
theorem narrow_clean_c {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n)
    (hp : rmap.φ (s.cpu k).pc = 182) :
    st.mem (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = some (.frame (pg (s.cpu k).id 0)) ∧
    (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.ro ∨
     st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.none) ∧
    (∀ c p, st.ownerOf (st.cr3 c) p = .user ((s.cpu k).id + 1) →
      ∀ w, ¬ Perm.le w (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0)) →
        ¬ st.cache c p (.frame (pg (s.cpu k).id 0)) w) ∧
    (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.none →
      ∀ c p, st.ownerOf (st.cr3 c) p = .user ((s.cpu k).id + 1) →
        ∀ w, ¬ st.cache c p (.frame (pg (s.cpu k).id 0)) w) := by
  obtain ⟨hr, hA, hI⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 182 := by rw [← refines_pc rmap he k]; exact hp
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  rw [← hid]
  exact narrow_clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

/-- info: 'VM.Space.narrow_clean_c' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms narrow_clean_c

end VM.Space
