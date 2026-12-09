-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_gate2
import vm.cow_thm

/-!
# vm/cow_lend.lean

vm/cow_thm.lean's theorems of the program with the HAND-OFF acquire
and release inlined (`progLend`; PEB-1099, S4b; at the hand-off bodies since PEB-1144), carried from the
program over the lock's specification by the hand-off bodies'
contract (concurrency/adaptive_gate2.lean, `gate2_frame`), as
vm/cow_ref.lean carries them to the previous bodies. One pass over
the abstract program (`respects_lend`: it reads nothing that is the
lock's own, the hand-off bodies' names among them); no instruction
of the program with the hand-off bodies is examined, and no pc of it
is named by its number: a site is said through the contract's map
(`lmap`).

The count, a writable frame's single mapping and a mapped frame's
life (`count_mappings_lend`, `writable_single_lend`,
`mapped_live_lend`, `ref_live_lend`), and `writable_kept_lend` for a
step of `progLend`: the step is a stutter of the map, which keeps
every kept word, or the abstract step at the mapped pc.

`test_inline_lend`: `progLend` is the test written with the hand-off
bodies as they enter the contract (`gate2Acquire`, `gate2Release`:
concurrency/gatelock2.lean's with their names made the lock's own
(concurrency/adaptive_gate2.lean): the hand-off lock, which
concurrency/gatelock2.c, the kernel's lock since the switch of
PEB-1144, is printed from; the renaming is read, not tied step for
step to that program as lendlock2's was).

The link to the TLB machine (vm/cow_ref_tlb.lean's `share_clean_c`)
is carried by vm/cow_tlb_lend.lean, a module of its own because the
two lemmas it stands on, of the abstract program, are in a module
that imports the previous bodies.
Sequential consistency only: the x86-TSO theorems
(vm/cow_ref_tso.lean) are of the previous bodies (PEB-1125, part 2).

This module imports the hand-off leaf and the abstract program only:
it reaches nothing of the previous bodies (tools/sealcheck.py) and
changes no statement of vm/cow_ref.lean.
-/

set_option warningAsError true

namespace VM.Cow
open Model Concurrency.Adaptive.Spec

variable {n : Nat} {s : Sys n}

/-- The test with the hand-off lock's bodies inlined. -/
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

/-- Every state the program with the hand-off bodies reaches has an
abstract state the specification's program reaches, equal on what
the map keeps. -/
theorem refines_lend (h : Reach progLend (init n) s) :
    ∃ s', Reach progA (init n) s' ∧ lmap.absS s = lmap.projS s' :=
  gate2_frame (test absAcquire absRelease) respects_lend h

/-- What a CPU of the program with the hand-off bodies holds in hand:
`H` at its abstract pc. -/
def Hl (x : Nat) (c : Cpu) : Nat := H x (lmap.abs c)

theorem H_proj_lend (x : Nat) (c : Cpu) : H x (lmap.proj c) = H x c := by
  have hn : lmap.keepL "n" = true := by decide
  have hal : lmap.keepL "al" = true := by decide
  have hf : lmap.keepL "f" = true := by decide
  have hg : lmap.keepL "g" = true := by decide
  simp [H, RMap.proj, RMap.locals, hn, hal, hf, hg]

theorem cpuSum_refines_lend {s s' : Sys n} (he : lmap.absS s = lmap.projS s') (x : Nat) :
    cpuSum s.cpu (Hl x) = cpuSum s'.cpu (H x) := by
  have hc : ∀ c, Hl x (s.cpu c) = H x (s'.cpu c) := fun c => by
    have := congrArg (fun t => t.cpu c) he
    simp only [RMap.absS, RMap.projS] at this
    unfold Hl; rw [this, H_proj_lend]
  unfold cpuSum
  exact congrArg List.sum (List.map_congr_left (fun c _ => hc c))

theorem countBelow_refines_lend {s s' : Sys n} (he : lmap.absS s = lmap.projS s') (x m : Nat) :
    countBelow s.g "pte" x m = countBelow s'.g "pte" x m :=
  countBelow_congr m (fun j _ => refines_word lmap he (by decide) j)

theorem B_refines_lend {s s' : Sys n} (he : lmap.absS s = lmap.projS s') (x : Nat) :
    B s.g x = B s'.g x := by
  simp only [B, refines_word lmap he (w := "box") (by decide)]

/-- A frame's count is its mappings and the references in boxes and
hands, of the program with the hand-off lock. -/
theorem count_mappings_lend (h : Reach progLend (init n) s) (x : Nat) (hx : x ≠ 0) :
    s.g "shared" x + s.g "live" x =
      s.g "dropped" x + countBelow s.g "pte" x NE + cpuSum s.cpu (Hl x) + B s.g x := by
  obtain ⟨s', hr, he⟩ := refines_lend h
  have := count_mappings hr x hx
  rw [refines_word lmap he (w := "shared") (by decide), refines_word lmap he (w := "live") (by decide),
    refines_word lmap he (w := "dropped") (by decide), countBelow_refines_lend he, cpuSum_refines_lend he,
    B_refines_lend he]
  exact this

/-- A frame mapped writable has that one mapping and no other
reference. -/
theorem writable_single_lend (h : Reach progLend (init n) s) (e : Nat) (he : s.g "pte" e ≠ 0)
    (hw : s.g "prm" e = 1) :
    countBelow s.g "pte" (s.g "pte" e) NE = 1 ∧ cpuSum s.cpu (Hl (s.g "pte" e)) = 0 ∧
      B s.g (s.g "pte" e) = 0 := by
  obtain ⟨s', hr, hE⟩ := refines_lend h
  have hp := refines_word lmap hE (w := "pte") (by decide) e
  have hm := refines_word lmap hE (w := "prm") (by decide) e
  have := writable_single hr e (by rw [← hp]; exact he) (by rw [← hm]; exact hw)
  rw [countBelow_refines_lend hE, cpuSum_refines_lend hE, B_refines_lend hE, hp]
  exact this

/-- No frame is freed while mapped. -/
theorem mapped_live_lend (h : Reach progLend (init n) s) (e : Nat) (he : s.g "pte" e ≠ 0) :
    s.g "live" (s.g "pte" e) = 1 := by
  obtain ⟨s', hr, hE⟩ := refines_lend h
  have hp := refines_word lmap hE (w := "pte") (by decide) e
  have := mapped_live hr e (by rw [← hp]; exact he)
  rw [refines_word lmap hE (w := "live") (by decide), hp]
  exact this

/-- Nor while a box or a CPU holds a reference to it. -/
theorem ref_live_lend (h : Reach progLend (init n) s) (x : Nat) (hx : x ≠ 0)
    (hr : 1 ≤ countBelow s.g "pte" x NE + cpuSum s.cpu (Hl x) + B s.g x) : s.g "live" x = 1 := by
  obtain ⟨s', hr', hE⟩ := refines_lend h
  rw [countBelow_refines_lend hE, cpuSum_refines_lend hE, B_refines_lend hE] at hr
  rw [refines_word lmap hE (w := "live") (by decide)]
  exact ref_live hr' x hx hr

/-- A kept word is the same across a stutter of the map. -/
theorem absS_word_lend {s s' : Sys n} (h : lmap.absS s' = lmap.absS s) {w : String}
    (hw : lmap.keepW w = true) (i : Nat) : s'.g w i = s.g w i := by
  have := congrArg (fun t => t.g w i) h
  simpa [RMap.absS, RMap.store, hw] using this

/-- An entry mapped writable stays mapped writable, on the same
frame, across a step of the program with the hand-off lock by any CPU
that is not, on this very entry, at the share's write-protect or the
unmap's clear: at a pc whose image under the map is abstract 65 or
181 (the instruction itself, since neither follows a call of the
lock). -/
theorem writable_kept_lend (h : Reach progLend (init n) s) (e : Nat) (he : s.g "pte" e ≠ 0)
    (hw : s.g "prm" e = 1) (k : Fin n) (v : Nat)
    (hk : ¬ ((lmap.φ (s.cpu k).pc = 65 ∨ lmap.φ (s.cpu k).pc = 181) ∧ (s.cpu k).l "e" = e)) :
    (step progLend s k v).g "pte" e = s.g "pte" e ∧ (step progLend s k v).g "prm" e = 1 := by
  rcases sim_step lmap sim_lend s k v with h1 | h2
  · exact ⟨absS_word_lend h1 (by decide) e, by rw [absS_word_lend h1 (w := "prm") (by decide) e]; exact hw⟩
  · obtain ⟨s', hr, hE⟩ := refines_lend h
    have hp := refines_word lmap hE (w := "pte") (by decide) e
    have hm := refines_word lmap hE (w := "prm") (by decide) e
    have hpc := refines_pc lmap hE k
    have hl := refines_local lmap hE k (x := "e") (by decide)
    have hk' : ¬ (((s'.cpu k).pc = 65 ∨ (s'.cpu k).pc = 181) ∧ (s'.cpu k).l "e" = e) := by
      rintro ⟨h65 | h181, hle⟩
      · exact hk ⟨Or.inl (hpc.trans h65), hl.trans hle⟩
      · exact hk ⟨Or.inr (hpc.trans h181), hl.trans hle⟩
    have hA := writable_kept hr e (by rw [← hp]; exact he) (by rw [← hm]; exact hw) k v hk'
    have h3 : lmap.absS (step progLend s k v) = lmap.projS (step progA s' k v) := by
      rw [h2, hE, ← projS_step lmap respects_lmap]
    rw [refines_word lmap h3 (w := "pte") (by decide), refines_word lmap h3 (w := "prm") (by decide), hp]
    exact hA

/-- info: 'VM.Cow.count_mappings_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_mappings_lend
/-- info: 'VM.Cow.writable_single_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms writable_single_lend
/-- info: 'VM.Cow.mapped_live_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mapped_live_lend
/-- info: 'VM.Cow.ref_live_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ref_live_lend
/-- info: 'VM.Cow.writable_kept_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms writable_kept_lend

end VM.Cow
