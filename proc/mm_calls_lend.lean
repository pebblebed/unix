-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_lending
import proc.mm_calls

/-!
# proc/mm_calls_lend.lean

proc/mm_calls.lean's two theorems of the memory calls under one mm
lock, of the program with the LENDING acquire and release inlined
(`progLend`; PEB-1099, S4b), carried from the program over the lock's
specification by the lending bodies' contract
(concurrency/adaptive_lending.lean, `lending_frame`), as
proc/mm_calls_c.lean carries them to the previous bodies: with one mm
lock a space no call reaches a panic (`one_lock_never_bad_lend`) and
none runs an emitted call on an untouched entry
(`one_lock_never_untouched_lend`). One pass over the abstract program
(`respects_lend`); no instruction of the program with the lending
bodies is examined, and no pc of it is named by its number.

`client_inline_lend`: `progLend` is the client written with the lending
bodies as they enter the contract (`lendAcquire`, `lendRelease`:
concurrency/lendlock2.lean's with their names made the lock's own,
which concurrency/lendlock2_equiv.lean ties step for step to the
program concurrency/lendlock2.c, the kernel's lock since the switch
of PEB-1099, is printed from).

This module imports the lending leaf and the abstract program only:
it reaches nothing of the previous bodies (tools/sealcheck.py) and
changes no statement of proc/mm_calls_c.lean. Sequential consistency
only (PEB-1125, part 2, for x86-TSO).
-/

set_option warningAsError true

namespace Proc.MmCalls
open Model Concurrency.Adaptive.Spec

/-- The program with the lending lock's bodies inlined. -/
def progLend : List Instr := compile (lendContract.inline (client absAcquire absRelease MM)) 0

set_option maxRecDepth 100000 in
/-- The program with the lending bodies is the abstract one with
each call of the lock made the call of its lending body. -/
theorem client_inline_lend : lendContract.inline (client absAcquire absRelease MM) = client lendAcquire lendRelease MM := by
  decide +kernel

variable {n : Nat}

set_option maxRecDepth 100000 in
/-- The client's instructions read nothing that is the lock's own,
the lending bodies' names among them. -/
theorem respects_lend : respects lendKeep prog = true := by decide +kernel

/-- The program with the lending bodies refines the one over the
specification, by the contract. -/
theorem sim_lend :
    simOK (lendContract.rmap (client absAcquire absRelease MM)) progLend prog = true :=
  lending_client (client absAcquire absRelease MM) respects_lend

/-- A CPU of the program with the lending lock is at one of the three
panics: its pc's image under the map is one of the abstract
program's three labels (`atBad`). -/
def atBadL (c : Cpu) : Prop := atBad ((lendContract.rmap (client absAcquire absRelease MM)).abs c)
/-- And where an emitted call is run on an untouched entry. -/
def atUntouchedL (c : Cpu) : Prop :=
  atUntouched ((lendContract.rmap (client absAcquire absRelease MM)).abs c)

/-- With one mm lock a space, the lending bodies inlined, no call of
any CPU reaches a panic. -/
theorem one_lock_never_bad_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n) :
    ¬ atBadL (s.cpu c) := by
  obtain ⟨s', hr, he⟩ := lending_frame (client absAcquire absRelease MM) respects_lend h
  intro hb
  have hpc := refines_pc (lendContract.rmap (client absAcquire absRelease MM)) he c
  have : atBad (s'.cpu c) := by
    simp only [atBadL, atBad, RMap.abs] at hb ⊢
    rwa [hpc] at hb
  exact one_lock_never_bad hr c this

/-- And none runs an emitted call on an untouched entry. -/
theorem one_lock_never_untouched_lend {s : Sys n} (h : Reach progLend (init n) s) (c : Fin n) :
    ¬ atUntouchedL (s.cpu c) := by
  obtain ⟨s', hr, he⟩ := lending_frame (client absAcquire absRelease MM) respects_lend h
  intro hb
  have hpc := refines_pc (lendContract.rmap (client absAcquire absRelease MM)) he c
  have : atUntouched (s'.cpu c) := by
    simp only [atUntouchedL, atUntouched, RMap.abs] at hb ⊢
    rwa [hpc] at hb
  exact one_lock_never_untouched hr c this

/-- info: 'Proc.MmCalls.one_lock_never_bad_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_lock_never_bad_lend
/-- info: 'Proc.MmCalls.one_lock_never_untouched_lend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_lock_never_untouched_lend

end Proc.MmCalls
