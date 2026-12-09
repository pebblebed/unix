-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_gate2
import vm.space_sim

/-!
# vm/space_lend.lean

vm/space_sim.lean's theorems of a user address space's
operations, of the program with the HAND-OFF acquire and release inlined
(`progLend`; PEB-1099, S4b; at the hand-off bodies since PEB-1144), carried from the program over the
lock's specification by the hand-off bodies' contract
(concurrency/adaptive_gate2.lean, `gate2_client` and
`gate2_frame`), as vm/space_c.lean carries them to the previous
bodies.
One pass over the abstract program (`respects_lend`: it reads
nothing that is the lock's own, the hand-off bodies' names among
them); no instruction of the program with the hand-off bodies is
examined, and no pc of it is named by its number: each theorem says
where a CPU is by its pc's image under the contract's map (`lmap`).

`CReachL` is the combined trace of `progLend` and the TLB machine,
`creachL_sim` that every step of `progLend` has its run of the
machine, and `unmap_clean_lend`, `destroy_clean_lend`,
`trim_clean_lend` and `narrow_clean_lend` the
theorems read off it, in vm/space_c.lean's statements with `lmap` for
its map.

`Abs.congr` and `chainOf_congr` say nothing of either lock; they
are vm/space_sim.lean's, which this module and vm/space_c.lean
both import.

`test_inline_lend`: `progLend` is the test written with the hand-off
bodies as they enter the contract (`gate2Acquire`, `gate2Release`:
concurrency/gatelock2.lean's with their names made the lock's own
(concurrency/adaptive_gate2.lean): the hand-off lock, which
concurrency/gatelock2.c, the kernel's lock since the switch of
PEB-1144, is printed from; the renaming is read, not tied step for
step to that program as lendlock2's was).

This module imports the hand-off leaf and vm/space_sim.lean only: it
reaches nothing of the previous bodies (tools/sealcheck.py) and
changes no statement of vm/space_c.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Space
open Model Concurrency.Adaptive.Spec
open Classical
open VM.Prot (permOfProt)

variable {n : Nat} {s : Sys n}

/-- The program with the hand-off lock's bodies inlined. -/
def progLend : List Instr := compile (gate2Contract.inline (test absAcquire absRelease)) 0

set_option maxRecDepth 100000 in
/-- The program with the hand-off bodies is the abstract one with
each call of the lock made the call of its hand-off body. -/
theorem test_inline_lend : gate2Contract.inline (test absAcquire absRelease) = test gate2Acquire gate2Release := by
  decide +kernel

/-- The hand-off contract's map for this program: every word and local
but the lock's own kept, the pc map constructed from the statement. -/
abbrev lmap : RMap := gate2Contract.rmap (test absAcquire absRelease)

set_option maxRecDepth 100000 in
/-- The test's instructions read nothing that is the lock's own, the
hand-off bodies' names among them: the one pass the hand-off contract
asks (concurrency/adaptive_gate2.lean, `gate2_client`). -/
theorem respects_lend : respects gate2Keep progA = true := by decide +kernel

/-- The same pass, said of the contract's map. -/
theorem respects_lmap : respects lmap progA = true :=
  (respects_gate2Keep (test absAcquire absRelease) _).trans respects_lend

/-- The program with the hand-off bodies refines the one over the
specification, by the contract. -/
theorem sim_lend : simOK lmap progLend progA = true :=
  gate2_client (test absAcquire absRelease) respects_lend

/-- A word the map keeps is the same in a state and its projection. -/
theorem projS_word_lend {w : String} (hw : lmap.keepW w = true) (s : Sys n) (i : Nat) :
    (lmap.projS s).g w i = s.g w i := RMap.store_kept lmap hw s.g i

/-- A local the map keeps is the same in a state and its projection. -/
theorem projS_local_lend {x : String} (hx : lmap.keepL x = true) (s : Sys n) (c : Fin n) :
    ((lmap.projS s).cpu c).l x = (s.cpu c).l x := by
  simp [RMap.projS, RMap.proj, RMap.locals, hx]

theorem Abs.proj_lend {s : Sys n} {st : St KPage Nat (Fin n)} : Abs (lmap.projS s) st ↔ Abs s st :=
  Abs.congr (fun v => projS_word_lend (by decide) s v) (fun v => projS_word_lend (by decide) s v)
    (fun S => projS_word_lend (by decide) s S)
    (fun j => projS_word_lend (by decide) s j) (fun c => projS_word_lend (by decide) s c)
    (fun c => projS_word_lend (by decide) s c) (fun c => rfl) (fun c => rfl)
    (fun c => projS_local_lend (by decide) s c)
    (fun c => projS_local_lend (by decide) s c)
    (fun c => projS_local_lend (by decide) s c)

inductive CReachL : Sys n → St KPage Nat (Fin n) → Prop
  | start : CReachL (init n) (absOf (init n) (fun _ _ _ _ => False))
  | soft {s : Sys n} {st st' : St KPage Nat (Fin n)} (k : Fin n) (v : Nat) :
      CReachL s st → VM.Reach st st' → Abs (lmap.absS (step progLend s k v)) st' → CReachL (step progLend s k v) st'
  | fill {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) (hd : st.derivable c p x)
      (hw : st.mapsAt x w) (hr : w.r = true) :
      CReachL s st → CReachL s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage) (w : Perm) :
      CReachL s st → CReachL s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }

theorem phi_zero_lend : lmap.φ 0 = 0 := gate2Contract.phi_zero gate2Contract_ok _

theorem absS_init_lend : lmap.absS (init n) = init n := by
  have hl : lmap.locals (fun _ => 0) = fun _ => 0 := by funext x; simp [RMap.locals]
  apply Sys.ext'
  · funext w i; simp [RMap.absS, RMap.store, init]
  · funext c; simp only [RMap.absS, RMap.abs, init, phi_zero_lend, hl]
  · funext t; simp only [RMap.absS, RMap.absT, init, phi_zero_lend, hl]

theorem creachL_inv {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachL s st) :
    Model.Reach progLend (init n) s ∧ Abs (lmap.absS s) st ∧ VM.Inv st := by
  induction h with
  | start =>
    refine ⟨Model.Reach.refl, ?_, abs_init_inv⟩
    rw [absS_init_lend]; exact absOf_abs phaseOf_init _
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x w hd hw hr _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x w hd hw hr) ih.2.2⟩
  | evict c p x w _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x w) ih.2.2⟩

/-- Every step of the program with the hand-off lock has its run of the
machine. -/
theorem creachL_sim {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachL s st) (k : Fin n) (v : Nat) :
    ∃ st', CReachL (step progLend s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creachL_inv h
  obtain ⟨s', hr', he⟩ := gate2_frame (test absAcquire absRelease) respects_lend hr
  rcases sim_step lmap sim_lend s k v with h1 | h2
  · exact ⟨st, CReachL.soft k v h VM.Reach.refl (by rw [h1]; exact hA)⟩
  · rw [he] at hA
    obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr') (Abs.proj_lend.1 hA)
    refine ⟨st', CReachL.soft k v h hre ?_⟩
    rw [h2, he, ← projS_step lmap respects_lmap]
    exact Abs.proj_lend.2 hA'

/-- At the hand-off bodies: when `space_unmap_run` is about to return
`head` (its pc's image is abstract 72: the return, and the hand-off
release's instructions that map to it), each of the `n` frames of the
run from `va` is in no CPU's TLB and in no table, and the chain from
`head` through `vnext` is those frames, last first. -/
theorem unmap_clean_lend {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachL s st) (k : Fin n)
    (hp : lmap.φ (s.cpu k).pc = 72) :
    (∀ j, j < (s.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((s.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((s.cpu k).l "va" + j)))) ∧
    chainOf s.g ((s.cpu k).l "head") ((s.cpu k).l "n") = runDown (s.cpu k).id ((s.cpu k).l "n") := by
  obtain ⟨hr, hA, hI⟩ := creachL_inv h
  obtain ⟨s', hr', he⟩ := gate2_frame (test absAcquire absRelease) respects_lend hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 72 := by rw [← refines_pc lmap he k]; exact hp
  have hva : (s'.cpu k).l "va" = (s.cpu k).l "va" := (refines_local lmap he k (by decide)).symm
  have hn : (s'.cpu k).l "n" = (s.cpu k).l "n" := (refines_local lmap he k (by decide)).symm
  have hhead : (s'.cpu k).l "head" = (s.cpu k).l "head" := (refines_local lmap he k (by decide)).symm
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  have hnext : ∀ f, s.g "next" f = s'.g "next" f := fun f => refines_word lmap he (by decide) f
  rw [← hva, ← hn, ← hhead, ← hid, chainOf_congr hnext]
  exact clean_of_abs (inv_reach hr') (Abs.proj_lend.1 hA) hI k hpc

/-- At the hand-off bodies, the destroy: when `space_destroy` has
freed the user half (its pc's image is abstract 115, after
`space_half_free`), the
space's root, its table and every frame of its run are in no CPU's
TLB and in no table, and no flush was done. -/
theorem destroy_clean_lend {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachL s st) (k : Fin n)
    (hp : lmap.φ (s.cpu k).pc = 115) :
    ((∀ c p, ¬ st.tlb c p (.uroot ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.uroot ((s.cpu k).id + 1)))) ∧
    ((∀ c p, ¬ st.tlb c p (.utab ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((s.cpu k).id + 1)))) ∧
    ∀ j, j < 4 →
      (∀ c p, ¬ st.tlb c p (.frame (pg (s.cpu k).id j))) ∧ (∀ P i, st.mem P i ≠ some (.frame (pg (s.cpu k).id j))) := by
  obtain ⟨hr, hA, hI⟩ := creachL_inv h
  obtain ⟨s', hr', he⟩ := gate2_frame (test absAcquire absRelease) respects_lend hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 115 := by rw [← refines_pc lmap he k]; exact hp
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  rw [← hid]
  exact destroy_clean_of_abs (inv_reach hr') (Abs.proj_lend.1 hA) hI k hpc

set_option maxRecDepth 8000 in
/-- At the hand-off bodies, the trim: when `space_trim`'s
cross-call has returned (its pc's image is abstract 219, the call of
`space_tables_free` that gives the frame back), the table is in no
CPU's TLB at any path, its own among them (the paging-structure
entry), and no table names it. tlb.lean's `done_clean`, read off the
program through the hand-off contract's map. -/
theorem trim_clean_lend {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachL s st) (k : Fin n)
    (hp : lmap.φ (s.cpu k).pc = 219) :
    (∀ c p, ¬ st.tlb c p (.utab ((s.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((s.cpu k).id + 1))) := by
  obtain ⟨hr, hA, hI⟩ := creachL_inv h
  obtain ⟨s', hr', he⟩ := gate2_frame (test absAcquire absRelease) respects_lend hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 219 := by rw [← refines_pc lmap he k]; exact hp
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  rw [← hid]
  exact trim_clean_of_abs (inv_reach hr') (Abs.proj_lend.1 hA) hI k hpc

/-- info: 'VM.Space.trim_clean_lend' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms trim_clean_lend

/-- info: 'VM.Space.destroy_clean_lend' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms destroy_clean_lend

/-- info: 'VM.Space.unmap_clean_lend' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean_lend

/-- info: 'VM.Space.creachL_sim' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms creachL_sim

/-- At the hand-off bodies, the narrowing: when `space_protect` has
narrowed the run's first page and the cross-call has returned and the
operation is done (its pc's image is abstract 182, the assignment of
`old` after the flush), the table holds the page's frame with the
narrowed permission, read-only or none, and no CPU that owns a path
through the space's user half holds a pair for the page with a right
that permission lacks; for none, no pair at all (every cached pair is
readable, tlb.lean's `cacheR`): the old permission is gone from every
TLB before the widening, if any, and before `space_protect` returns.
tlb.lean's `narrow_done_clean`, read off the program through the
hand-off contract's map. -/
theorem narrow_clean_lend {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachL s st) (k : Fin n)
    (hp : lmap.φ (s.cpu k).pc = 182) :
    st.mem (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = some (.frame (pg (s.cpu k).id 0)) ∧
    (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.ro ∨
     st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.none) ∧
    (∀ c p, st.ownerOf (st.cr3 c) p = .user ((s.cpu k).id + 1) →
      ∀ w, ¬ Perm.le w (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0)) →
        ¬ st.cache c p (.frame (pg (s.cpu k).id 0)) w) ∧
    (st.perm (.utab ((s.cpu k).id + 1)) (pg (s.cpu k).id 0) = Perm.none →
      ∀ c p, st.ownerOf (st.cr3 c) p = .user ((s.cpu k).id + 1) →
        ∀ w, ¬ st.cache c p (.frame (pg (s.cpu k).id 0)) w) := by
  obtain ⟨hr, hA, hI⟩ := creachL_inv h
  obtain ⟨s', hr', he⟩ := gate2_frame (test absAcquire absRelease) respects_lend hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 182 := by rw [← refines_pc lmap he k]; exact hp
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he; simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  rw [← hid]
  exact narrow_clean_of_abs (inv_reach hr') (Abs.proj_lend.1 hA) hI k hpc

/-- info: 'VM.Space.narrow_clean_lend' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms narrow_clean_lend

end VM.Space
