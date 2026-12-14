-- Copyright 2026 Pebblebed Management Company, LLC.
import files.fscontext_reach
import concurrency.adaptive_call

/-!
# files/fscontext_inv.lean

The step theorem over files/fscontext.lean's invariant, assembled from
its windows (files/fscontext_w1.lean and fscontext_w2.lean), lifted to
every reachable state of the abstract program, carried to the concrete
program (the previous adaptive lock's real bodies inlined, as the C
had them until the lending switch, PEB-1099; fscontext_lend.lean has
the kernel's)
by model/Refine.lean, and the theorems read off it, for any number of
CPUs:

* `vnode_count`: a vnode's count is the contexts' root and
  current-directory words naming it plus the references the CPUs hold
  (in an operation, in the caller's hand, or to drop).
* `freed_unnamed`, `named_live`: at count zero no word names the vnode
  and no CPU holds it; a vnode a word names is not released.
* `never_null`, `locked_set`: an allocated context's root and current
  directory are never NULL but while a CPU is filling or closing it;
  under its lock both are set.
* `get_live`: every vnode_get is of a vnode, not NULL, whose count is
  not zero.
* `context_count`: a context's count is the shares held, and the one
  in the test's box.
* `teardown_alone`: while the last put drops a context's two vnodes
  with no lock, no other CPU holds a share of it or has a stake in it.
-/

set_option warningAsError true

namespace Files.Fsc
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The program as the C has it, the real lock inlined. -/
def progC : List Instr := compile (test acquire release) 0

variable {n : Nat}

/-! ## The concrete program

The pc map is constructed from the program's one statement
(model/Call.lean, `Contract.phiT`): an acquire's or a release's real
body maps by the lock's tables (concurrency/adaptive_call.lean),
everything else one to one. -/

/-- The words and locals the abstract program has: the client's, and
the lock's interface (`owner`, `current`, `me`, `self`, `old`). -/
def rmap : RMap :=
  { keepW := fun w => w == "current" || w == "owner" || w == "slot" || w == "umask" || w == "refs" ||
                      w == "vcnt" || w == "clive" || w == "box"
    keepL := fun x => x == "l" || x == "me" || x == "self" || x == "old" || x == "op" || x == "tab" ||
                      x == "nt" || x == "ok" || x == "src" || x == "f" || x == "e" || x == "bx" ||
                      x == "pt" || x == "fc" || x == "root" || x == "hv" || x == "mv" || x == "nv" ||
                      x == "pv" || x == "ov" || x == "sn" || x == "mask"
    φ := lockContract.phiT (test absAcquire absRelease) }

set_option maxRecDepth 100000 in
theorem respects_ok : respects rmap progA = true := by decide

set_option maxRecDepth 100000 in
/-- The test's instructions read nothing that is the lock's own:
the pass over the abstract program that the lock's contract asks
(concurrency/adaptive_call.lean, `lockContract`). -/
theorem respects_lock : respects (lockContract.rmap (test absAcquire absRelease)) progA = true := by
  decide
set_option maxRecDepth 100000 in
/-- The program with the real bodies is the abstract one with each
call of the lock made the call of its real body. -/
theorem test_inline : lockContract.inline (test absAcquire absRelease) = test acquire release := by
  decide
/-- The program with the real lock refines the one over its
specification: by the lock's contract (model/Call.lean,
`Contract.simOK_inline_of`), with no check of the 452 instructions
that inline the real bodies. -/
theorem sim_ok : simOK rmap progC progA = true := by
  have h := lockContract.simOK_inline_of lockContract_ok (test absAcquire absRelease) rmap
    (lockContract.phiT_eq lockContract_ok _ (by decide)) (by decide) respects_lock respects_ok
  rwa [test_inline] at h

/-! ## The theorems, read off the concrete program

A concrete CPU is read through the pc map (`rmap.abs`): its role, and so
the references it holds, are those of the abstract pc it stands at. -/

/-- The roles read kept locals only, so the projection does not move
them: by computation (a `simp` would rewrite the conditions and not
their instances). -/
theorem heldV_proj (c : Cpu) : heldV (rmap.proj c) = heldV c := rfl
theorem heldC_proj (c : Cpu) : heldC (rmap.proj c) = heldC c := rfl
theorem stake_proj (c : Cpu) (t : Nat) : stake (rmap.proj c) t ↔ stake c t := Iff.rfl
theorem tearing_proj (c : Cpu) : tearing (rmap.proj c) ↔ tearing c := Iff.rfl

/-- Every state the C reaches is, through the map, one the proof covers. -/
theorem refines {s : Sys n} (h : Reach progC (init n) s) :
    ∃ s', Inv s' ∧ (∀ w i, rmap.keepW w = true → s.g w i = s'.g w i) ∧
      ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c) := by
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok (lockContract.phiT_zero lockContract_ok (test absAcquire absRelease) (by decide)) h
  exact ⟨s', inv_reach hr, fun w i hw => refines_word rmap he hw i,
    fun c => congrArg (fun t => t.cpu c) he⟩

theorem refines_local' {s s' : Sys n} (hc : ∀ c, rmap.abs (s.cpu c) = rmap.proj (s'.cpu c)) (c : Fin n)
    (x : String) (hx : rmap.keepL x = true) : (s.cpu c).l x = (s'.cpu c).l x := by
  have := congrArg (fun q => q.l x) (hc c)
  simpa [RMap.abs, RMap.proj, RMap.locals, hx] using this

theorem slots_eq {s s' : Sys n} (hw : ∀ w i, rmap.keepW w = true → s.g w i = s'.g w i) (x : Nat) :
    countBelow s.g "slot" x SB = countBelow s'.g "slot" x SB :=
  countBelow_congr SB (fun j _ => hw "slot" j rfl)

/-- The vnode count, as the C has it: a vnode's count is the number
of contexts' root and current-directory words naming it,
plus the references the CPUs hold (in an operation, or the caller's). -/
theorem vnode_count {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x) :
    s.g "vcnt" x = countBelow s.g "slot" x SB + cpuSum s.cpu (fun c => (heldV (rmap.abs c)).count x) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hw "vcnt" x rfl, slots_eq hw x, hi.vcount x hx]
  congr 1
  exact (cpuSum_congr (fun c => by simp only [hc c, heldV_proj])).symm

/-- A vnode is released exactly when the last reference goes: with its
count at zero no slot names it and no CPU holds it. -/
theorem freed_unnamed {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x)
    (hz : s.g "vcnt" x = 0) :
    (∀ j, j < SB → s.g "slot" j ≠ x) ∧ ∀ c, x ∉ heldV (rmap.abs (s.cpu c)) := by
  have e := vnode_count h x hx
  refine ⟨fun j hj hs => ?_, fun c hm => ?_⟩
  · have := countBelow_pos s.g "slot" x SB j hj hs; omega
  · have h1 := cpuSum_ge s.cpu (fun c => (heldV (rmap.abs c)).count x) c
    have h2 : 1 ≤ (heldV (rmap.abs (s.cpu c))).count x := count_pos_of_mem hm
    omega

/-- While a slot names a vnode, the vnode is not released. -/
theorem named_live {s : Sys n} (h : Reach progC (init n) s) (x : Nat) (hx : 1 ≤ x) (j : Nat) (hj : j < SB)
    (hs : s.g "slot" j = x) : 1 ≤ s.g "vcnt" x := by
  have e := vnode_count h x hx
  have := countBelow_pos s.g "slot" x SB j hj hs; omega

/-- The share count: a context's count is the shares held, and the one in
the test's mailbox. -/
theorem context_count {s : Sys n} (h : Reach progC (init n) s) (t : Nat) (ht : 1 ≤ t) :
    s.g "refs" t = (if s.g "box" 0 = t then 1 else 0) + cpuSum s.cpu (fun c => (heldC (rmap.abs c)).count t) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hw "refs" t rfl, hw "box" 0 rfl, hi.ccount t ht]
  congr 1
  exact (cpuSum_congr (fun c => by simp only [hc c, heldC_proj])).symm

/-- The last put closes the context alone: while a CPU closes it (with no
lock), no other CPU holds a share of it, has a stake in it (its lock, a
fill of it, its allocation), or can take it from the mailbox. -/
theorem teardown_alone {s : Sys n} (h : Reach progC (init n) s) (c : Fin n) (t : Nat)
    (ht : tearing (rmap.abs (s.cpu c))) (et : (s.cpu c).l "fc" = t) :
    s.g "box" 0 ≠ t ∧ ∀ c', c' ≠ c →
      (heldC (rmap.abs (s.cpu c'))).count t = 0 ∧ ¬ stake (rmap.abs (s.cpu c')) t := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hc c, tearing_proj] at ht
  have et' : (s'.cpu c).l "fc" = t := by
    have := congrArg (fun q => q.l "fc") (hc c)
    simp [RMap.abs, RMap.proj, RMap.locals, rmap] at this; rw [← this]; exact et
  have h1 : 1 ≤ t := (hi.stake_live c (et' ▸ stake_tear ht)).1
  have r0 := ((hi.glob c).tdTop ht).1
  rw [et'] at r0
  have e := hi.ccount t h1
  refine ⟨fun hb => ?_, fun c' hne => ⟨?_, fun hs => ?_⟩⟩
  · rw [hw "box" 0 rfl] at hb; simp [hb] at e; omega
  · rw [hc c', heldC_proj]
    have := cpuSum_ge s'.cpu (fun c => (heldC c).count t) c'
    omega
  · rw [hc c', stake_proj] at hs
    exact hi.excl c c' t (Ne.symm hne) (et' ▸ stake_tear ht) hs

theorem fillStake_proj (c : Cpu) (t : Nat) : fillStake (rmap.proj c) t ↔ fillStake c t := Iff.rfl
theorem holdsL_proj (c : Cpu) : holdsL (rmap.proj c) ↔ holdsL c := Iff.rfl

/-- An allocated context's root and current directory are never NULL,
but while a CPU is filling it (new, copy) or closing it (the last
put). -/
theorem never_null {s : Sys n} (h : Reach progC (init n) s) (t : Nat) (h1 : 1 ≤ t) (hb : t ≤ NC)
    (hl : s.g "clive" t = 1) :
    (∃ c, fillStake (rmap.abs (s.cpu c)) t) ∨
    (s.g "slot" (t * 2) ≠ 0 ∧ s.g "slot" (t * 2 + 1) ≠ 0) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rcases hi.nz t h1 hb (by rw [← hw "clive" t rfl]; exact hl) with ⟨c, hf⟩ | hf
  · exact Or.inl ⟨c, by rw [hc c, fillStake_proj]; exact hf⟩
  · exact Or.inr ⟨by rw [hw "slot" _ rfl]; exact hf.1, by rw [hw "slot" _ rfl]; exact hf.2⟩

/-- Under a context's lock both its words name a vnode: what the copy,
the two reads and the set find there. -/
theorem locked_set {s : Sys n} (h : Reach progC (init n) s) (c : Fin n)
    (hh : holdsL (rmap.abs (s.cpu c))) :
    s.g "slot" ((s.cpu c).l "l" * 2) ≠ 0 ∧ s.g "slot" ((s.cpu c).l "l" * 2 + 1) ≠ 0 := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  rw [hc c, holdsL_proj] at hh
  have := hi.locked_full c hh
  rw [refines_local' hc c "l" rfl, hw "slot" _ rfl, hw "slot" _ rfl]
  exact this

/-- Every vnode_get is of a vnode not released: new's two are of the
vnode in the caller's hand; the copy's and the two reads' are of the
vnode the word under the lock names, which is one. -/
theorem get_live {s : Sys n} (h : Reach progC (init n) s) (c : Fin n) :
    (((rmap.abs (s.cpu c)).pc = 18 ∨ (rmap.abs (s.cpu c)).pc = 20) →
      1 ≤ s.g "vcnt" ((s.cpu c).l "root")) ∧
    (((rmap.abs (s.cpu c)).pc = 50 ∨ (rmap.abs (s.cpu c)).pc = 53 ∨ (rmap.abs (s.cpu c)).pc = 110 ∨
        (rmap.abs (s.cpu c)).pc = 128) →
      (s.cpu c).l "f" ≠ 0 ∧ 1 ≤ s.g "vcnt" ((s.cpu c).l "f")) := by
  obtain ⟨s', hi, hw, hc⟩ := refines h
  have hl := hi.loc c
  have hg := hi.glob c
  rw [hc c]
  simp only [RMap.proj]
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have er : (s.cpu c).l "root" = (s'.cpu c).l "root" := refines_local' hc c "root" rfl
    rw [er, hw "vcnt" _ rfl, hl.rootHv (by omega)]
    have hnz := hl.hvNZ (by omega)
    have hm : 1 ≤ (heldV (s'.cpu c)).count ((s'.cpu c).l "hv") := by
      apply count_pos_of_mem
      have hmv : ¬ ((148 ≤ (s'.cpu c).pc ∧ (s'.cpu c).pc ≤ 155) ∨ (s'.cpu c).pc = 160) := by omega
      simp [heldV, hmv]
    have := hi.vnodes_ge (x := (s'.cpu c).l "hv") (by omega) c
    omega
  · have ef : (s.cpu c).l "f" = (s'.cpu c).l "f" := refines_local' hc c "f" rfl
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

/-- info: 'Files.Fsc.refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refines
/-- info: 'Files.Fsc.vnode_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vnode_count
/-- info: 'Files.Fsc.freed_unnamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_unnamed
/-- info: 'Files.Fsc.context_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms context_count
/-- info: 'Files.Fsc.teardown_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms teardown_alone
/-- info: 'Files.Fsc.get_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_live
/-- info: 'Files.Fsc.never_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms never_null
/-- info: 'Files.Fsc.locked_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms locked_set

end Files.Fsc
