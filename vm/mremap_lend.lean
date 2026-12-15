-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_gate2
import vm.mremap_sim

/-!
# vm/mremap_lend.lean

Carries `vm/mremap_sim.lean`'s theorems of `space_move_run` to the program with
the kernel's hand-off adaptive lock bodies (`gate2Acquire`, `gate2Release`)
inlined (`progLend`), via `concurrency/adaptive_gate2.lean`'s `gate2_client`
and `gate2_frame`.

One decidable pass over the abstract program (`respects_lend`: `progA` reads
nothing that belongs to the hand-off lock). No instruction of `progLend` is
examined and no pc of `progLend` is named by number: every theorem locates a
CPU by `lmap.φ (s.cpu k).pc`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Mremap
open Model Concurrency.Adaptive.Spec
open Classical

variable {n : Nat} {s : Sys n}

/-- The concurrent `space_move_run` test program with the hand-off lock's
bodies inlined. -/
def progLend : List Instr := compile (gate2Contract.inline (testRun absAcquire absRelease)) 0

set_option maxRecDepth 100000 in
/-- The inlined program is `testRun` instantiated with `gate2Acquire` and
`gate2Release`. -/
theorem testRun_inline_lend :
    gate2Contract.inline (testRun absAcquire absRelease) = testRun gate2Acquire gate2Release := by
  decide +kernel

/-- The hand-off contract's refinement map for `testRun`. -/
abbrev lmap : RMap := gate2Contract.rmap (testRun absAcquire absRelease)

set_option maxRecDepth 100000 in
/-- `progA` reads no word or local owned by the hand-off lock. -/
theorem respects_lend : respects gate2Keep progA = true := by decide +kernel

/-- The same pass stated for `lmap`. -/
theorem respects_lmap : respects lmap progA = true :=
  (respects_gate2Keep (testRun absAcquire absRelease) _).trans respects_lend

/-- `progLend` refines `progA` through `lmap`, by `gate2_client`. -/
theorem sim_lend : simOK lmap progLend progA = true :=
  gate2_client (testRun absAcquire absRelease) respects_lend

theorem projS_word_lend {w : String} (hw : lmap.keepW w = true) (s : Sys n) (i : Nat) :
    (lmap.projS s).g w i = s.g w i := RMap.store_kept lmap hw s.g i

theorem projS_local_lend {x : String} (hx : lmap.keepL x = true) (s : Sys n) (c : Fin n) :
    ((lmap.projS s).cpu c).l x = (s.cpu c).l x := by
  simp [RMap.projS, RMap.proj, RMap.locals, hx]

theorem Abs.proj_lend {s : Sys n} {st : VM.St MPage Nat (Fin n)} :
    Abs (lmap.projS s) st ↔ Abs s st :=
  Abs.congr
    (fun v => projS_word_lend (by decide) s v)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun c => projS_local_lend (by decide) s c)
    (fun c => projS_local_lend (by decide) s c)
    (fun c => projS_local_lend (by decide) s c)
    (fun c => projS_local_lend (by decide) s c)

/-- Combined trace of `progLend` and the generalized `vm/tlb.lean` machine. -/
inductive CReachL : Sys n → VM.St MPage Nat (Fin n) → Prop
  | start : CReachL (init n) (initSt n)
  | soft {s : Sys n} {st st' : VM.St MPage Nat (Fin n)} (k : Fin n) (v : Nat) :
      CReachL s st → VM.Reach st st' → Abs (lmap.absS (step progLend s k v)) st' →
      CReachL (step progLend s k v) st'
  | fill {s : Sys n} {st : VM.St MPage Nat (Fin n)} (c : Fin n) (p : VM.Path) (x : MPage)
      (w : VM.Perm) (hd : st.derivable c p x) (hw : st.mapsAt x w) (hr : w.r = true) :
      CReachL s st →
      CReachL s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {s : Sys n} {st : VM.St MPage Nat (Fin n)} (c : Fin n) (p : VM.Path) (x : MPage)
      (w : VM.Perm) :
      CReachL s st →
      CReachL s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | join {s : Sys n} {st : VM.St MPage Nat (Fin n)} (c : Fin n) (S' : Nat)
      (hj : st.joined c = none) (hl : st.live S') :
      CReachL s st → CReachL s { st with joined := fun c' => @ite _ (c' = c) (Classical.propDecidable _) (some S') (st.joined c'),
                                         cpuset := fun S c' => st.cpuset S c' ∨ (S = S' ∧ c' = c) }
  | load {s : Sys n} {st : VM.St MPage Nat (Fin n)} (c : Fin n) (S' : Nat)
      (hj : st.joined c = some S') :
      CReachL s st → CReachL s { st with cr3 := fun c' => @ite _ (c' = c) (Classical.propDecidable _) S' (st.cr3 c'),
                                         joined := fun c' => @ite _ (c' = c) (Classical.propDecidable _) none (st.joined c'),
                                         cache := fun c' p x w => st.cache c' p x w ∧ (c' = c → st.isGlobal p),
                                         cpuset := fun S c' => st.cpuset S c' ∧ ¬ (c' = c ∧ S = st.cr3 c ∧ S ≠ S') }

theorem phi_zero_lend : lmap.φ 0 = 0 := gate2Contract.phi_zero gate2Contract_ok _

theorem absS_init_lend : lmap.absS (init n) = init n := by
  have hl : lmap.locals (fun _ => 0) = fun _ => 0 := by funext x; simp [RMap.locals]
  apply Sys.ext'
  · funext w i; simp [RMap.absS, RMap.store, init]
  · funext c; simp only [RMap.absS, RMap.abs, init, phi_zero_lend, hl]
  · funext t; simp only [RMap.absS, RMap.absT, init, phi_zero_lend, hl]

theorem creachL_inv {s : Sys n} {st : VM.St MPage Nat (Fin n)} (h : CReachL s st) :
    Model.Reach progLend (init n) s ∧ Abs (lmap.absS s) st ∧ VM.Inv st := by
  induction h with
  | start =>
    refine ⟨Model.Reach.refl, ?_, initSt_inv⟩
    rw [absS_init_lend]; exact initSt_abs
  | soft k v _ hre hA ih => exact ⟨Model.Reach.next k v ih.1, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x w hd hw hr _ ih =>
    exact ⟨ih.1, ih.2.1.step_hw rfl rfl rfl rfl rfl rfl rfl rfl,
           VM.inv_step (VM.Step.fill c p x w hd hw hr) ih.2.2⟩
  | evict c p x w _ ih =>
    exact ⟨ih.1, ih.2.1.step_hw rfl rfl rfl rfl rfl rfl rfl rfl,
           VM.inv_step (VM.Step.evict c p x w) ih.2.2⟩
  | join c S' hj hl _ ih =>
    exact ⟨ih.1, ih.2.1.step_hw rfl rfl rfl rfl rfl rfl rfl rfl,
           VM.inv_step (VM.Step.join c S' hj hl) ih.2.2⟩
  | load c S' hj _ ih =>
    exact ⟨ih.1, ih.2.1.step_hw rfl rfl rfl rfl rfl rfl rfl rfl,
           VM.inv_step (VM.Step.load c S' hj) ih.2.2⟩

/-- Every step of `progLend` (with the hand-off lock inlined) has a matching run
of the generalized `vm/tlb.lean` machine. -/
theorem creachL_sim {s : Sys n} {st : VM.St MPage Nat (Fin n)} (h : CReachL s st)
    (k : Fin n) (v : Nat) :
    ∃ st', CReachL (step progLend s k v) st' := by
  obtain ⟨hr, hA, _⟩ := creachL_inv h
  obtain ⟨s', hr', he⟩ := gate2_frame (testRun absAcquire absRelease) respects_lend hr
  rcases sim_step lmap sim_lend s k v with h1 | h2
  · exact ⟨st, CReachL.soft k v h VM.Reach.refl (by rw [h1]; exact hA)⟩
  · rw [he] at hA
    obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr') (Abs.proj_lend.1 hA)
    refine ⟨st', CReachL.soft k v h hre ?_⟩
    rw [h2, he, ← projS_step lmap respects_lmap]
    exact Abs.proj_lend.2 hA'

/-- At the hand-off lock bodies: when `space_move_run` finishes its fence and
SMP shootdown and enters the publish loop (`lmap.φ (s.cpu k).pc = 92`), every
frame of CPU `k`'s run is in no CPU's TLB at any path and in no page table. -/
theorem move_run_pre_publish_clean_lend {s : Sys n} {st : VM.St MPage Nat (Fin n)}
    (h : CReachL s st) (k : Fin n) (hp : lmap.φ (s.cpu k).pc = 92) :
    ∀ j, j < 2 →
      (∀ c p, ¬ st.tlb c p (.frame (frameOf k.val j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame (frameOf k.val j))) := by
  obtain ⟨hr, hA, hI⟩ := creachL_inv h
  obtain ⟨s', hr', he⟩ := gate2_frame (testRun absAcquire absRelease) respects_lend hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 92 := by rw [← refines_pc lmap he k]; exact hp
  exact pre_publish_clean_of_abs (inv_reach hr') (Abs.proj_lend.1 hA) hI k hpc

/-- At the hand-off lock bodies: when `space_move_run` is about to release
`S->lock` and return (`lmap.φ (s.cpu k).pc = 106`), for every page `j` of the
moved run:
1. the old PTE slot and `S->move_saved[j]` are zero,
2. the new PTE slot holds the exact saved valid word (preserving W^X, COW,
   PROT_NONE, and untouched-lazy tags),
3. **NO CPU** holds any TLB entry for the old virtual path `[0, old_va + j]`,
4. if hardware-present, the page table maps CPU `k`'s frame at `[0, new_va + j]`
   with the exact preserved permission `wordPerm`. -/
theorem move_run_shootdown_clean_lend {s : Sys n} {st : VM.St MPage Nat (Fin n)}
    (h : CReachL s st) (k : Fin n) (hp : lmap.φ (s.cpu k).pc = 106) :
    ∀ j, j < 2 →
      s.g "pte" ((s.cpu k).l "old_va" + j) = 0 ∧
      s.g "move_saved" (((s.cpu k).id + 1) * 16 + j) = 0 ∧
      s.g "pte" ((s.cpu k).l "new_va" + j) = wordOf (s.cpu k) j ∧
      ValidWord (wordOf (s.cpu k) j) ∧
      (∀ c x, ¬ st.tlb c [0, (s.cpu k).l "old_va" + j] x) ∧
      (isPresent (wordOf (s.cpu k) j) →
        st.mem (.utab (k.val + 1)) ((s.cpu k).l "new_va" + j) = some (.frame (frameOf k.val j)) ∧
        st.perm (.utab (k.val + 1)) ((s.cpu k).l "new_va" + j) = wordPerm (wordOf (s.cpu k) j)) := by
  obtain ⟨hr, hA, hI⟩ := creachL_inv h
  obtain ⟨s', hr', he⟩ := gate2_frame (testRun absAcquire absRelease) respects_lend hr
  rw [he] at hA
  have hpc : (s'.cpu k).pc = 106 := by rw [← refines_pc lmap he k]; exact hp
  have hold : (s'.cpu k).l "old_va" = (s.cpu k).l "old_va" := (refines_local lmap he k (by decide)).symm
  have hnew : (s'.cpu k).l "new_va" = (s.cpu k).l "new_va" := (refines_local lmap he k (by decide)).symm
  have hw0 : (s'.cpu k).l "w0" = (s.cpu k).l "w0" := (refines_local lmap he k (by decide)).symm
  have hw1 : (s'.cpu k).l "w1" = (s.cpu k).l "w1" := (refines_local lmap he k (by decide)).symm
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he
    simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  have hpte : ∀ v, s.g "pte" v = s'.g "pte" v := fun v => refines_word lmap he (by decide) v
  have hsav : ∀ v, s.g "move_saved" v = s'.g "move_saved" v := fun v => refines_word lmap he (by decide) v
  have hword : ∀ j, wordOf (s'.cpu k) j = wordOf (s.cpu k) j := fun j => by
    unfold wordOf; rw [hw0, hw1]
  intro j hj
  have hres := move_run_clean_of_abs (inv_reach hr') (Abs.proj_lend.1 hA) hI k hpc j hj
  rw [hold, hnew, hid, hword j] at hres
  rw [hpte, hsav, hpte]
  exact hres

/-- info: 'VM.Mremap.creachL_sim' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms creachL_sim

/-- info: 'VM.Mremap.move_run_pre_publish_clean_lend' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms move_run_pre_publish_clean_lend

/-- info: 'VM.Mremap.move_run_shootdown_clean_lend' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in #print axioms move_run_shootdown_clean_lend

end VM.Mremap
