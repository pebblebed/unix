-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock
import concurrency.lendlock2_apart
import concurrency.adaptive_contract

/-!
# concurrency/adaptive_gate.lean

The gate-word lock's bodies stand behind the adaptive lock's contract
(Linear PEB-1144, piece one): `gate_behind`, which is `Behind` of
concurrency/adaptive_contract.lean for concurrency/gatelock.lean's
acquire and release renamed apart (`gateAcquire`, `gateRelease`). A
leaf beside adaptive_present.lean, which has the same of
concurrency/adaptive.lean's bodies (the previous lock's), and
adaptive_lending.lean, which has it of lendlock2's (the kernel's
since the lending switch, PEB-1099). No client of the tree and no
emitted C is of the bodies here. NO PINNED STATEMENT CHANGES:
concurrency/adaptive_contract.pin is as it was, and this module only
reads the contract.

What is proved.

* `gateContract_ok`: the gate lock's acquire and release, each as a
  program of its own (244 and 131 instructions), refine the SAME
  abstract bodies every client is proved against (`absAcquire`, a
  compare-and-swap loop on the owner word; `absRelease`, one
  exchange of it). The owner word is written at two instructions and
  no other: the acquire's one compare-and-swap, standing at the
  abstract one, and the release's exchange, its first instruction.
  The gate, its hand-off, the turnstile, the chain and the walk are
  stutters over the lock's own names: every instruction of the
  acquire before its compare-and-swap of the owner word stands AT
  the abstract compare-and-swap, which is how a thread waits for the
  gate without the abstract loop turning. One evaluation in the
  kernel of the two bodies; no client is in it.
* `gate_behind`: `Behind` of them, whole: the check; the present
  private names still private; every instruction of the acquire at
  one of the abstract acquire's eight (`acq_in`) and every
  instruction of the release after its exchange at the pc that
  follows (`rel_tail`), which is what the lifetime hypothesis reads
  (concurrency/adaptive_outlive.lean); and neither body writes the
  interrupt flag (`unmasked`).
* `gate_client`, `gate_frame`: so every client's refinement with
  the gate lock's bodies inlined follows from one pass over its
  ABSTRACT program, for the names these bodies add (`respects
  gateKeep`). `counter_gate` and `mutual_exclusion_gate` are the
  first client carried so: adaptive_spec.lean's counter with the
  gate lock inlined, of whose instructions none is examined.
* `gate_names`: the renamed bodies assign and touch nothing but the
  names shared with the abstract bodies and the lock's own.

What is NOT proved here, and is owed by the family's later pieces.
Nothing of gatelock.lean's reachable states: that the owner word's
compare-and-swap never fails (so that a thread with the gate takes
the lock in one more step of its own), mutual exclusion on the gate,
the wake, the bounds. `Behind` is refinement, and refinement carries
safety of a client's kept words only: a body that never returned
would pass it. And the tie between these renamed bodies and
gatelock.lean's program, which the family's theorems will be of
(as concurrency/lendlock2_equiv.lean is for lendlock2).

THE BODIES ENTER RENAMED APART by concurrency/lendlock2_apart.lean's
functions: every local but `l`, `me`, `self`, `old` and the present
private ones becomes `ll_<name>`, every word but the owner word,
`current` and the present private ones likewise, and the turnstile's
own `self` (the block's and the wake's first read) is a local of the
turnstile's, since `self` is kept by the contract and the abstract
bodies have no instruction where those stand.
-/

set_option warningAsError true
/- The checks below evaluate two bodies of 244 and 131 instructions. -/
set_option maxRecDepth 100000

namespace Concurrency.Adaptive.Spec
open Model Model.Call
open Concurrency.LendLock2.Apart (rnS ownL ownW selfApart assigned touched)

/-! ## The contract's data for the gate lock's bodies -/

/-- `turnstile_block(l, b)` with its `self` its own. -/
def gateBlock : Stmt := rnS selfApart id Concurrency.GateLock.block
/-- `more = turnstile_wakeone(l)` with its `self` its own. -/
def gateWakeone : Stmt := rnS selfApart id Concurrency.GateLock.wakeone

/-- The gate lock's `adaptive_acquire(l)`, as it enters the contract. -/
def gateAcquire : Stmt := rnS ownL ownW (Concurrency.GateLock.acquireWith gateBlock)
/-- The gate lock's `adaptive_release(l)`, as it enters the contract. -/
def gateRelease : Stmt := rnS ownL ownW (Concurrency.GateLock.releaseWith gateWakeone)

theorem gate_lengths :
    (compile gateAcquire 0).length = 244 ∧ (compile gateRelease 0).length = 131 ∧
    (compile Concurrency.GateLock.acquire 0).length = 244 ∧
    (compile Concurrency.GateLock.release 0).length = 131 := by decide +kernel

/-- The pc map of the gate lock's acquire onto `absAcquire`'s eight
instructions. `me` and `self` at themselves; the two locals set
before the loop, and the loop's head, at the abstract head, 2; the
whole wait for the gate, 234 instructions with the spin, the chain,
the block and the walk, at the abstract compare-and-swap, 3, where
the compare-and-swap of the owner word then stands; its test at 4,
the return at 5, and the two jumps that are never taken at the
loop's back jump, 7. -/
def gateAcquireMap : List Nat :=
  [0, 1, 2, 2, 2] ++ List.replicate 234 3 ++ [3, 4, 5, 7, 7]

/-- The pc map of the gate lock's release: the exchange, then 130
stutters at the abstract body's end. -/
def gateReleaseMap : List Nat := 0 :: List.replicate 130 1

/-- The locals the gate lock's bodies add to lendlock2's. -/
def gateAddedLocals : List String := ["lo", "sp", "go", "gt", "hg", "ro"]
/-- The words the gate lock's bodies add to lendlock2's. -/
def gateAddedWords : List String := ["gate", "lost"]

/-- The lock's own locals with the gate lock's bodies: the present
ones, lendlock2's 28 and the turnstile's `self`, and the six added. -/
def gateLocals : List String :=
  privateLocals ++ Concurrency.LendLock2.Apart.addedLocals.map ownL ++ ["ll_tself"] ++
    gateAddedLocals.map ownL

/-- The lock's own words with the gate lock's bodies: the present
ones, lendlock2's 18, and the gate and a thread's `lost`. -/
def gateWords : List String :=
  privateWords ++ Concurrency.LendLock2.Apart.addedWords.map ownW ++ gateAddedWords.map ownW

/-- **The renamed bodies name nothing a client may**: every local
they assign is shared with the abstract bodies or the lock's own,
and every word they read or write is the owner word, `current`, or
the lock's own. -/
theorem gate_names :
    (assigned (compile gateAcquire 0 ++ compile gateRelease 0)).all
      (fun x => Concurrency.LendLock2.Apart.sharedLocals.contains x || gateLocals.contains x) = true ∧
    (touched (compile gateAcquire 0 ++ compile gateRelease 0)).all
      (fun w => Concurrency.LendLock2.Apart.sharedWords.contains w || gateWords.contains w) = true := by
  decide +kernel

/-- The contract with the gate lock's bodies behind it: the same two
calls with the same abstract bodies. -/
def gateContract : Contract :=
  contractWith gateAcquire gateRelease gateAcquireMap gateReleaseMap gateWords gateLocals

/-! ## The one check, and `Behind` -/

/-- **The gate lock's bodies refine the abstract ones**, of the lock
alone: each, as a program of its own, stutter-refines its abstract
body by its map. -/
theorem gateContract_ok : gateContract.ok = true := by decide +kernel

/-- The gate lock's bodies meet the lock's side. -/
theorem gate_callee : Callee gateContract where
  calls := rfl
  bodies := gateContract_ok
  words := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  locals := fun _ h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

/-- **The gate lock's acquire and release stand behind the adaptive
lock's contract.** -/
theorem gate_behind :
    Behind gateAcquire gateRelease gateAcquireMap gateReleaseMap gateWords gateLocals where
  callee := gate_callee
  acq_in := by decide +kernel
  rel_tail := by decide +kernel
  unmasked := by decide +kernel

/-- Neither body writes the interrupt flag: entered unmasked,
unmasked at every instruction, the walk and the block included. -/
theorem gate_acquire_unmasked : Files.Unmasked.Unmasked (compile gateAcquire 0) :=
  Files.Unmasked.unmasked_of_free gate_behind.unmasked.1

theorem gate_release_unmasked : Files.Unmasked.Unmasked (compile gateRelease 0) :=
  Files.Unmasked.unmasked_of_free gate_behind.unmasked.2

/-- **The owner word is written where the contract says and nowhere
else**: in the acquire at one instruction, the compare-and-swap of
the abstract acquire, the last but four; in the release at its
first, the abstract exchange. -/
theorem gate_owner_writes :
    ((List.range 244).filter fun p =>
      match (compile gateAcquire 0)[p]? with
      | some (Instr.cas _ r _ _) | some (Instr.xchg _ r _) | some (Instr.store r _)
      | some (Instr.fetchAdd _ r _) =>
        r.name == "owner"
      | _ => false) = [239] ∧
    (compile gateAcquire 0)[239]? = some acqCas ∧
    ((List.range 131).filter fun p =>
      match (compile gateRelease 0)[p]? with
      | some (Instr.cas _ r _ _) | some (Instr.xchg _ r _) | some (Instr.store r _)
      | some (Instr.fetchAdd _ r _) =>
        r.name == "owner"
      | _ => false) = [0] ∧
    (compile gateRelease 0)[0]? = some relXchg := by decide +kernel

/-! ## What a client owes, and has -/

/-- What a client's projection keeps under the gate lock's bodies:
every word and local but the lock's own. -/
def gateKeep : RMap :=
  { keepW := fun w => !gateWords.contains w
    keepL := fun x => !gateLocals.contains x
    φ := id }

/-- The pass the gate lock's contract asks of a client is a pass
over its abstract program with the lock's names alone. -/
theorem respects_gateKeep (sA : Stmt) (P : List Instr) :
    respects (gateContract.rmap sA) P = respects gateKeep P := by
  unfold respects
  exact congrArg _ (funext fun ins => Call.readsKept_phi gateKeep (gateContract.phi sA) ins)

/-- **Every client, by one pass.** A client whose abstract program
reads nothing that is the lock's own, these bodies' names among
them, refines itself with the gate lock's bodies inlined; no
instruction of that program is examined. -/
theorem gate_client (sA : Stmt) (hr : respects gateKeep (compile sA 0) = true) :
    simOK (gateContract.rmap sA) (compile (gateContract.inline sA) 0) (compile sA 0) = true :=
  gate_behind.client sA ((respects_gateKeep sA _).trans hr)

/-- The frame at the gate lock's bodies: every state a client
reaches with them projects to a state it reaches with the abstract
ones. -/
theorem gate_frame (sA : Stmt) (hr : respects gateKeep (compile sA 0) = true) {n : Nat}
    {s : Sys n} (hreach : Reach (compile (gateContract.inline sA) 0) (init n) s) :
    ∃ s', Reach (compile sA 0) (init n) s' ∧
      (gateContract.rmap sA).absS s = (gateContract.rmap sA).projS s' :=
  gate_callee.frame sA ((respects_gateKeep sA _).trans hr) hreach

/-! ## The first client: the counter under the gate lock -/

/-- The counter's one pass, for the gate lock's names. -/
theorem counter_respects_gate : respects gateKeep progA = true := by decide

/-- The counter with the gate lock's bodies inlined. -/
def progG : List Instr := compile (gateContract.inline counterA) 0

theorem progG_length : progG.length = 384 := by decide +kernel

/-- The counter with the gate lock's bodies refines the counter over
the specification, by the contract. -/
theorem counter_gate : simOK (gateContract.rmap counterA) progG progA = true :=
  gate_client counterA counter_respects_gate

/-- No two CPUs are in the counter's critical section of one lock,
in the program that inlines the GATE LOCK'S acquire and release: the
abstract counter's theorem, carried by the contract. The section is
said through the map. -/
theorem mutual_exclusion_gate {n : Nat} {s : Sys n} (h : Reach progG (init n) s) (c c' : Fin n)
    (hc : 13 ≤ (gateContract.rmap counterA).φ (s.cpu c).pc ∧
      (gateContract.rmap counterA).φ (s.cpu c).pc ≤ 15)
    (hc' : 13 ≤ (gateContract.rmap counterA).φ (s.cpu c').pc ∧
      (gateContract.rmap counterA).φ (s.cpu c').pc ≤ 15)
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  obtain ⟨s', hr, he⟩ := gate_frame counterA counter_respects_gate h
  have hi := inv_reach hr
  have hpc := refines_pc (gateContract.rmap counterA) he c
  have hpc' := refines_pc (gateContract.rmap counterA) he c'
  have hl1 := refines_local (gateContract.rmap counterA) he c (x := "l") (by decide)
  have hl2 := refines_local (gateContract.rmap counterA) he c' (x := "l") (by decide)
  refine mutex_abs hi c c' ?_ ?_ (by rw [← hl1, ← hl2]; exact hl)
  · rw [hpc] at hc; exact Or.inr (Or.inr ⟨hc.1, by omega⟩)
  · rw [hpc'] at hc'; exact Or.inr (Or.inr ⟨hc'.1, by omega⟩)

/-- info: 'Concurrency.Adaptive.Spec.gate_behind' depends on axioms: [propext] -/
#guard_msgs in #print axioms gate_behind

/-- info: 'Concurrency.Adaptive.Spec.mutual_exclusion_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion_gate

end Concurrency.Adaptive.Spec
