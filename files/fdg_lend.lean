-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_gate2
import files.fdg_vinv

/-!
# files/fdg_lend.lean

files/fdg_vinv.lean's theorems of the growing descriptor table, of the
program with the HAND-OFF acquire and release inlined (`progLend`;
PEB-1099, S4b; at the hand-off bodies since PEB-1144), carried from the program over the lock's specification
by the hand-off bodies' contract (concurrency/adaptive_gate2.lean,
`gate2_frame`), as files/fdg_cinv.lean carries them to the previous
bodies. One pass over the abstract program (`respects_lend`: it reads
nothing that is the lock's own, the hand-off bodies' names among them);
no instruction of the program with the hand-off bodies is examined, and
no pc of it is named by its number: a site is said through the
contract's map (`lmap`).

One statement differs in form from files/fdg_cinv.lean's. `c_view_lend`
says the words that are the same in the logical program's state are
the kept ones that are neither a table's logical word (`isL`) nor a
storage's (`isP`); fdg_cinv.lean's `c_view` has no `isL` clause
because its map does not keep the three logical words. The hand-off
contract's map keeps every word but the lock's own, so the clause is
written here; what is claimed of the other words is the same.

`test_inline_lend`: `progLend` is the test written with the hand-off
bodies as they enter the contract (`gate2Acquire`, `gate2Release`:
concurrency/gatelock2.lean's with their names made the lock's own
(concurrency/adaptive_gate2.lean): the hand-off lock, which
concurrency/gatelock2.c, the kernel's lock since the switch of
PEB-1144, is printed from; the renaming is read, not tied step for
step to that program as lendlock2's was).

This module imports the hand-off leaf and the abstract program only:
it reaches nothing of the previous bodies (tools/sealcheck.py) and
changes no statement of files/fdg_cinv.lean, which is the theorem
of the previous lock. Sequential consistency only:
the x86-TSO theorems are of the previous bodies (PEB-1125, part 2).
-/

set_option warningAsError true

namespace Files.Fdg
open Model Concurrency.Adaptive.Spec
variable {n : Nat}

/-- The program with the hand-off lock's bodies inlined. -/
def progLend : List Instr := compile (gate2Contract.inline (test true absAcquire absRelease)) 0

set_option maxRecDepth 100000 in
/-- The program with the hand-off bodies is the abstract one with
each call of the lock made the call of its hand-off body. -/
theorem test_inline_lend : gate2Contract.inline (test true absAcquire absRelease) = test true gate2Acquire gate2Release := by
  decide +kernel

/-- The hand-off contract's map for this program: every word and local
but the lock's own kept, the pc map constructed from the statement. -/
abbrev lmap : RMap := gate2Contract.rmap (test true absAcquire absRelease)

set_option maxRecDepth 100000 in
/-- The program's instructions read nothing that is the lock's own,
the hand-off bodies' names among them: the one pass the hand-off
contract asks (concurrency/adaptive_gate2.lean, `gate2_client`). -/
theorem respects_lend : respects gate2Keep progP = true := by decide +kernel

/-- The program with the hand-off bodies refines_lend the one over the
specification, by the contract. -/
theorem sim_lend : simOK lmap progLend progP = true :=
  gate2_client (test true absAcquire absRelease) respects_lend


/-! ## The theorems, read off the concrete program -/

/-- Every state the concrete program reaches is, through the map, one
the program over the lock's specification reaches. -/
theorem refines_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ sP, Reach progP (init n) sP ∧ (∀ w i, lmap.keepW w = true → s.g w i = sP.g w i) ∧
      ∀ c, lmap.abs (s.cpu c) = lmap.proj (sP.cpu c) := by
  obtain ⟨s', hr, he⟩ := gate2_frame (test true absAcquire absRelease) respects_lend h
  exact ⟨s', hr, fun w i hw => refines_word lmap he hw i, fun c => congrArg (fun t => t.cpu c) he⟩

/-- **The concrete program through its tables.** Every state it
reaches stands, through the lock's pc map and then through each
table's storage and size, beside a state of the logical program,
which has the invariant: the kept words that are not a table's
(logical, `isL`, or of a storage, `isP`) are the same, and a table's
slot, flag and mark there is the word of its storage here, below its
size. -/
theorem c_view_lend {s : Sys n} (h : Reach progLend (init n) s) :
    ∃ sA : Sys n, Inv sA ∧
      (∀ w, lmap.keepW w = true → ¬ isL w → ¬ isP w → ∀ i, s.g w i = sA.g w i) ∧
      ∀ lw pw, chan lw pw → ∀ t j, j < 1024 → sA.g lw (t * 1024 + j) = viewAt s.g pw t j := by
  obtain ⟨sP, hr, hw, -⟩ := refines_lend h
  obtain ⟨sA, hi, -, ho, hv⟩ := p_view hr
  refine ⟨sA, hi, fun w hk hl hp i => ?_, fun lw pw hc t j hj => ?_⟩
  · rw [hw w i hk]
    exact ho w hl hp i
  · rw [hv lw pw hc t j hj]
    have e1 : lmap.keepW pw = true := by
      rcases hc with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> (rw [e]; decide)
    unfold viewAt
    rw [hw "stor" _ (by decide), hw "cap" _ (by decide), hw pw _ e1]

/-- A table's storage is out. -/
theorem c_storage_out_lend {s : Sys n} (h : Reach progLend (init n) s) (t : Nat) (h0 : s.g "stor" t ≠ 0) :
    s.g "slive" (s.g "stor" t) = 1 := by
  obtain ⟨sP, hr, hw, -⟩ := refines_lend h
  rw [hw "stor" _ (by decide)] at h0 ⊢
  rw [hw "slive" _ (by decide)]
  exact p_storage_out hr t h0

/-- No two tables have one storage. -/
theorem c_storage_one_table_lend {s : Sys n} (h : Reach progLend (init n) s) {t t' : Nat} (hne : t ≠ t')
    (h0 : s.g "stor" t ≠ 0) : s.g "stor" t ≠ s.g "stor" t' := by
  obtain ⟨sP, hr, hw, -⟩ := refines_lend h
  rw [hw "stor" _ (by decide)] at h0 ⊢
  rw [hw "stor" _ (by decide)]
  exact p_storage_one_table hr hne h0

/-- A table with a share has one of the two sizes and a storage. -/
theorem c_sized_lend {s : Sys n} (h : Reach progLend (init n) s) (t : Nat) (ht : 1 ≤ t) (hr : 1 ≤ s.g "refs" t) :
    (s.g "cap" t = 64 ∨ s.g "cap" t = 1024) ∧ s.g "stor" t ≠ 0 := by
  obtain ⟨sP, hrp, hw, -⟩ := refines_lend h
  rw [hw "refs" _ (by decide)] at hr
  rw [hw "cap" _ (by decide), hw "stor" _ (by decide)]
  exact p_sized hrp t ht hr

/-- A reserved slot of a table's storage names no file. -/
theorem c_reserved_empty_lend {s : Sys n} (h : Reach progLend (init n) s) (t j : Nat) (h0 : s.g "stor" t ≠ 0)
    (hj : j < s.g "cap" t) (hj' : j < 1024) (hr : s.g "prsv" (s.g "stor" t * 1024 + j) ≠ 0) :
    s.g "pslot" (s.g "stor" t * 1024 + j) = 0 := by
  obtain ⟨sP, hrp, hw, -⟩ := refines_lend h
  rw [hw "stor" _ (by decide)] at h0 hr ⊢
  rw [hw "cap" _ (by decide)] at hj
  rw [hw "prsv" _ (by decide)] at hr
  rw [hw "pslot" _ (by decide)]
  exact p_reserved_empty hrp t j h0 hj hj' hr

/-- info: 'Files.Fdg.refines_lend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refines_lend
/-- info: 'Files.Fdg.c_view_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c_view_lend
/-- info: 'Files.Fdg.c_reserved_empty_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c_reserved_empty_lend

end Files.Fdg
