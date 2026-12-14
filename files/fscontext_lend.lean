-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_gate2
import files.fscontext_reach

/-!
# files/fscontext_lend.lean

files/fscontext_reach.lean's invariant of the filesystem contexts' and
their vnodes' counts, and the theorems read off it, of the program
with the HAND-OFF acquire and release inlined (`progLend`; PEB-1099,
S4b; at the hand-off bodies since PEB-1144), carried from the program over the lock's specification by the
hand-off bodies' contract (concurrency/adaptive_gate2.lean,
`gate2_frame`), as files/fscontext_inv.lean carries them to the
previous bodies. One pass over the abstract program (`respects_lend`:
it reads nothing that is the lock's own, the hand-off bodies' names
among them); no instruction of the program with the hand-off bodies is
examined, and no pc of it is named by its number: a site is said
through the contract's map (`lmap`).

`test_inline_lend`: `progLend` is the test written with the hand-off
bodies as they enter the contract (`gate2Acquire`, `gate2Release`:
concurrency/gatelock2.lean's with their names made the lock's own
(concurrency/adaptive_gate2.lean): the hand-off lock, which
concurrency/gatelock2.c, the kernel's lock since the switch of
PEB-1144, is printed from; the renaming is read, not tied step for
step to that program as lendlock2's was).

This module imports the hand-off leaf and the abstract program only: it
reaches nothing of the previous bodies (tools/sealcheck.py) and changes
no statement of files/fscontext_inv.lean, which is the theorem of
the previous lock. Sequential consistency only: the
x86-TSO theorems are of the previous bodies (PEB-1125, part 2).
-/

set_option warningAsError true

namespace Files.Fsc
open Model Concurrency.Adaptive.Spec
variable {n : Nat}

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
/-- The program's instructions read nothing that is the lock's own,
the hand-off bodies' names among them: the one pass the hand-off
contract asks (concurrency/adaptive_gate2.lean, `gate2_client`). -/
theorem respects_lend : respects gate2Keep progA = true := by decide +kernel

/-- The program with the hand-off bodies refines_lend the one over the
specification, by the contract. -/
theorem sim_lend : simOK lmap progLend progA = true :=
  gate2_client (test absAcquire absRelease) respects_lend


/-! ## The theorems, read off the concrete program

A concrete CPU is read through the pc map (`lmap.abs`): its role, and so
the references it holds, are those of the abstract pc it stands at. -/

/-- The roles read kept locals only, so the projection does not move
them: by computation (a `simp` would rewrite the conditions and not
their instances). -/
theorem heldV_proj_lend (c : Cpu) : heldV (lmap.proj c) = heldV c := rfl
theorem heldC_proj_lend (c : Cpu) : heldC (lmap.proj c) = heldC c := rfl
theorem stake_proj_lend (c : Cpu) (t : Nat) : stake (lmap.proj c) t ↔ stake c t := Iff.rfl
theorem tearing_proj_lend (c : Cpu) : tearing (lmap.proj c) ↔ tearing c := Iff.rfl

/-- Every state the program with the hand-off bodies reaches is,
through the map, one the proof covers. -/
theorem refines_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ s', Inv s' ∧ (∀ w i, lmap.keepW w = true → s.g w i = s'.g w i) ∧
      ∀ c, lmap.abs (s.cpu c) = lmap.proj (s'.cpu c) := by
  obtain ⟨s', hr, he⟩ := gate2_frame (test absAcquire absRelease) respects_lend h
  exact ⟨s', inv_reach hr, fun w i hw => refines_word lmap he hw i,
    fun c => congrArg (fun t => t.cpu c) he⟩

theorem refines_local'_lend {s s' : Sys n} (hc : ∀ c, lmap.abs (s.cpu c) = lmap.proj (s'.cpu c)) (c : Fin n)
    (x : String) (hx : lmap.keepL x = true) : (s.cpu c).l x = (s'.cpu c).l x := by
  have := congrArg (fun q => q.l x) (hc c)
  simpa [RMap.abs, RMap.proj, RMap.locals, hx] using this

theorem slots_eq_lend {s s' : Sys n} (hw : ∀ w i, lmap.keepW w = true → s.g w i = s'.g w i) (x : Nat) :
    countBelow s.g "slot" x SB = countBelow s'.g "slot" x SB :=
  countBelow_congr SB (fun j _ => hw "slot" j rfl)

/-- The vnode count, at the hand-off bodies: a vnode's count is the
number of contexts' root and current-directory words naming it, plus
the references the CPUs hold (in an operation, or the caller's). -/
theorem vnode_count_lend {s : Sys n} (h : Reach progLend (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x = countBelow s.g "slot" x SB + cpuSum s.cpu (fun c => (heldV (lmap.abs c)).count x) := by
  obtain ⟨s', hi, hw, hc⟩ := refines_lend h
  rw [hw "vcnt" x rfl, slots_eq_lend hw x, hi.vcount x hx]
  congr 1
  exact (cpuSum_congr (fun c => by simp only [hc c, heldV_proj_lend])).symm

/-- A vnode is released exactly when the last reference goes: with its
count at zero no slot names it and no CPU holds it. -/
theorem freed_unnamed_lend {s : Sys n} (h : Reach progLend (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "vcnt" x = 0) :
    (∀ j, j < SB → s.g "slot" j ≠ x) ∧ ∀ c, x ∉ heldV (lmap.abs (s.cpu c)) := by
  have e := vnode_count_lend h x hx
  refine ⟨fun j hj hs => ?_, fun c hm => ?_⟩
  · have := countBelow_pos s.g "slot" x SB j hj hs; omega
  · have h1 := cpuSum_ge s.cpu (fun c => (heldV (lmap.abs c)).count x) c
    have h2 : 1 ≤ (heldV (lmap.abs (s.cpu c))).count x := count_pos_of_mem hm
    omega

/-- While a slot names a vnode, the vnode is not released. -/
theorem named_live_lend {s : Sys n} (h : Reach progLend (init n) s) (x : Nat) (hx : 1 ≤ x) (j : Nat) (hj : j < SB)
    (hs : s.g "slot" j = x) : 1 ≤ s.g "vcnt" x := by
  have e := vnode_count_lend h x hx
  have := countBelow_pos s.g "slot" x SB j hj hs; omega

/-- The share count: a context's count is the shares held, and the one
in the test's mailbox. -/
theorem context_count_lend {s : Sys n} (h : Reach progLend (init n) s) (t : Nat) (ht : 1 ≤ t) :
    s.g "refs" t = (if s.g "box" 0 = t then 1 else 0) + cpuSum s.cpu (fun c => (heldC (lmap.abs c)).count t) := by
  obtain ⟨s', hi, hw, hc⟩ := refines_lend h
  rw [hw "refs" t rfl, hw "box" 0 rfl, hi.ccount t ht]
  congr 1
  exact (cpuSum_congr (fun c => by simp only [hc c, heldC_proj_lend])).symm

/-- The last put closes the context alone: while a CPU closes it (with
no lock), no other CPU holds a share of it, has a stake in it (its
lock, a fill of it, its allocation), or can take it from the mailbox.
-/
theorem teardown_alone_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n) (t : Nat)
    (ht : tearing (lmap.abs (s.cpu c))) (et : (s.cpu c).l "fc" = t) :
    s.g "box" 0 ≠ t ∧ ∀ c', c' ≠ c →
      (heldC (lmap.abs (s.cpu c'))).count t = 0 ∧ ¬ stake (lmap.abs (s.cpu c')) t := by
  obtain ⟨s', hi, hw, hc⟩ := refines_lend h
  rw [hc c, tearing_proj_lend] at ht
  have et' : (s'.cpu c).l "fc" = t := by
    rw [← refines_local'_lend hc c "fc" rfl]; exact et
  have h1 : 1 ≤ t := (hi.stake_live c (et' ▸ stake_tear ht)).1
  have r0 := ((hi.glob c).tdTop ht).1
  rw [et'] at r0
  have e := hi.ccount t h1
  refine ⟨fun hb => ?_, fun c' hne => ⟨?_, fun hs => ?_⟩⟩
  · rw [hw "box" 0 rfl] at hb; simp [hb] at e; omega
  · rw [hc c', heldC_proj_lend]
    have := cpuSum_ge s'.cpu (fun c => (heldC c).count t) c'
    omega
  · rw [hc c', stake_proj_lend] at hs
    exact hi.excl c c' t (Ne.symm hne) (et' ▸ stake_tear ht) hs

theorem fillStake_proj_lend (c : Cpu) (t : Nat) : fillStake (lmap.proj c) t ↔ fillStake c t := Iff.rfl
theorem holdsL_proj_lend (c : Cpu) : holdsL (lmap.proj c) ↔ holdsL c := Iff.rfl

/-- An allocated context's root and current directory are never NULL,
but while a CPU is filling it (new, copy) or closing it (the last
put). -/
theorem never_null_lend {s : Sys n} (h : Reach progLend (init n) s) (t : Nat) (h1 : 1 ≤ t) (hb : t ≤ NC)
    (hl : s.g "clive" t = 1) :
    (∃ c, fillStake (lmap.abs (s.cpu c)) t) ∨
    (s.g "slot" (t * 2) ≠ 0 ∧ s.g "slot" (t * 2 + 1) ≠ 0) := by
  obtain ⟨s', hi, hw, hc⟩ := refines_lend h
  rcases hi.nz t h1 hb (by rw [← hw "clive" t rfl]; exact hl) with ⟨c, hf⟩ | hf
  · exact Or.inl ⟨c, by rw [hc c, fillStake_proj_lend]; exact hf⟩
  · exact Or.inr ⟨by rw [hw "slot" _ rfl]; exact hf.1, by rw [hw "slot" _ rfl]; exact hf.2⟩

/-- Under a context's lock both its words name a vnode: what the copy,
the two reads and the set find there. -/
theorem locked_set_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n)
    (hh : holdsL (lmap.abs (s.cpu c))) :
    s.g "slot" ((s.cpu c).l "l" * 2) ≠ 0 ∧ s.g "slot" ((s.cpu c).l "l" * 2 + 1) ≠ 0 := by
  obtain ⟨s', hi, hw, hc⟩ := refines_lend h
  rw [hc c, holdsL_proj_lend] at hh
  have := hi.locked_full c hh
  rw [refines_local'_lend hc c "l" rfl, hw "slot" _ rfl, hw "slot" _ rfl]
  exact this

/-- Every vnode_get is of a vnode not released: new's two are of the
vnode in the caller's hand; the copy's and the two reads' are of the
vnode the word under the lock names, which is one. -/
theorem get_live_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n) :
    (((lmap.abs (s.cpu c)).pc = 18 ∨ (lmap.abs (s.cpu c)).pc = 20) →
      1 ≤ s.g "vcnt" ((s.cpu c).l "root")) ∧
    (((lmap.abs (s.cpu c)).pc = 50 ∨ (lmap.abs (s.cpu c)).pc = 53 ∨ (lmap.abs (s.cpu c)).pc = 110 ∨
        (lmap.abs (s.cpu c)).pc = 128) →
      (s.cpu c).l "f" ≠ 0 ∧ 1 ≤ s.g "vcnt" ((s.cpu c).l "f")) := by
  obtain ⟨s', hi, hw, hc⟩ := refines_lend h
  have hl := hi.loc c
  have hg := hi.glob c
  rw [hc c]
  simp only [RMap.proj]
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have er : (s.cpu c).l "root" = (s'.cpu c).l "root" := refines_local'_lend hc c "root" rfl
    rw [er, hw "vcnt" _ rfl, hl.rootHv (by omega)]
    have hnz := hl.hvNZ (by omega)
    have hm : 1 ≤ (heldV (s'.cpu c)).count ((s'.cpu c).l "hv") := by
      apply count_pos_of_mem
      have hmv : ¬ ((148 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 155) ∨ (s'.cpu c).pc = 160) := by omega
      simp [heldV, hmv]
    have := hi.vnodes_ge (x := (s'.cpu c).l "hv") (by omega) c
    omega
  · have ef : (s.cpu c).l "f" = (s'.cpu c).l "f" := refines_local'_lend hc c "f" rfl
    have hf := hl.fNZ (by omega)
    rw [ef, hw "vcnt" _ rfl]
    refine ⟨hf, ?_⟩
    have e := hi.vcount ((s'.cpu c).l "f") (by omega)
    have key : ∃ j, j < SB ∧ s'.g "slot" j = (s'.cpu c).l "f" := by
      rcases hp with hp | hp | hp | hp
      · exact ⟨_, by have := hl.bSrc; unfold SB; unfold NC at *; omega, hg.cpS0 hp⟩
      · exact ⟨_, by have := hl.bSrc; unfold SB; unfold NC at *; omega, hg.cpS1 hp⟩
      · exact ⟨_, by have := hl.bFc; unfold SB; unfold NC at *; omega, hg.cwF hp⟩
      · exact ⟨_, by have := hl.bFc; unfold SB; unfold NC at *; omega, hg.rtF hp⟩
    obtain ⟨j, hj, hs⟩ := key
    have := countBelow_pos s'.g "slot" _ SB j hj hs; omega

/-- info: 'Files.Fsc.refines_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refines_lend
/-- info: 'Files.Fsc.vnode_count_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vnode_count_lend
/-- info: 'Files.Fsc.freed_unnamed_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed_lend
/-- info: 'Files.Fsc.context_count_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms context_count_lend
/-- info: 'Files.Fsc.teardown_alone_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms teardown_alone_lend
/-- info: 'Files.Fsc.get_live_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_live_lend
/-- info: 'Files.Fsc.never_null_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms never_null_lend
/-- info: 'Files.Fsc.locked_set_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms locked_set_lend

end Files.Fsc
