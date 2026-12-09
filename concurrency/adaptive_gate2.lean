-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2
import concurrency.lendlock2_apart
import concurrency.adaptive_contract

/-!
# concurrency/adaptive_gate2.lean

The changed gate-word lock's bodies stand behind the adaptive lock's
contract (Linear PEB-1144): `gate2_behind`, which is `Behind` of
concurrency/adaptive_contract.lean for concurrency/gatelock2.lean's
acquire and release renamed apart (`gate2Acquire`, `gate2Release`).
It was written as adaptive_gate.lean (the first gate lock's, deleted
at the hand-off switch) for the release whose wake retakes the gate
and, losing the retake, walks. SINCE THE HAND-OFF SWITCH (PEB-1144,
2026-12-09) these are the kernel's bodies: every `*_lend.lean`
client carries its theorems to them through `gate2_client` and
`gate2_frame`, and gatelock2.c is printed from the same program. NO
PINNED STATEMENT CHANGES: concurrency/adaptive_contract.pin is as it
was, and this module only reads the contract.

What is proved, as there: `gate2Contract_ok` (the two bodies, 244
and 286 instructions, refine `absAcquire` and `absRelease` by maps
of the same shape: the release is its exchange and then 285
stutters, the second walk among them); `gate2_behind`;
`gate2_client`, `gate2_frame`, `counter_gate2`,
`mutual_exclusion_gate2`; `gate2_names`; `gate2_owner_writes`.

What is NOT proved here: anything of gatelock2.lean's reachable
states, and the tie between these renamed bodies and that program.
`Behind` is refinement: a body that never returned would pass it.

The bodies enter renamed apart by concurrency/lendlock2_apart.lean's
functions; the one name added to the first gate lock's is the
losing release's local `tw`.
-/

set_option warningAsError true
/- The checks below evaluate two bodies of 244 and 286 instructions. -/
set_option maxRecDepth 100000

namespace Concurrency.Adaptive.Spec
open Model Model.Call
open Concurrency.LendLock2.Apart (rnS ownL ownW selfApart assigned touched)

/-! ## The contract's data for the gate lock's bodies -/

/-- `turnstile_block(l, b)` with its `self` its own. -/
def gate2Block : Stmt := rnS selfApart id Concurrency.GateLock2.block
/-- `more = turnstile_wakeone(l)` with its `self` its own. -/
def gate2Wakeone : Stmt := rnS selfApart id Concurrency.GateLock2.wakeone

/-- The gate lock's `adaptive_acquire(l)`, as it enters the contract. -/
def gate2Acquire : Stmt := rnS ownL ownW (Concurrency.GateLock2.acquireWith gate2Block)
/-- The gate lock's `adaptive_release(l)`, as it enters the contract. -/
def gate2Release : Stmt := rnS ownL ownW (Concurrency.GateLock2.releaseWith gate2Wakeone)

theorem gate2_lengths :
    (compile gate2Acquire 0).length = 244 ∧ (compile gate2Release 0).length = 286 ∧
    (compile Concurrency.GateLock2.acquire 0).length = 244 ∧
    (compile Concurrency.GateLock2.release 0).length = 286 := by decide +kernel

/-- The pc map of the gate lock's acquire onto `absAcquire`'s eight
instructions. `me` and `self` at themselves; the two locals set
before the loop, and the loop's head, at the abstract head, 2; the
whole wait for the gate, 234 instructions with the spin, the chain,
the block and the walk, at the abstract compare-and-swap, 3, where
the compare-and-swap of the owner word then stands; its test at 4,
the return at 5, and the two jumps that are never taken at the
loop's back jump, 7. -/
def gate2AcquireMap : List Nat :=
  [0, 1, 2, 2, 2] ++ List.replicate 234 3 ++ [3, 4, 5, 7, 7]

/-- The pc map of the gate lock's release: the exchange, then 285
stutters at the abstract body's end. -/
def gate2ReleaseMap : List Nat := 0 :: List.replicate 285 1

/-- The locals these bodies add to lendlock2's: the first gate
lock's six and `tw`. -/
def gate2AddedLocals : List String := ["lo", "sp", "go", "gt", "hg", "ro", "tw"]
/-- The words the gate lock's bodies add to lendlock2's. -/
def gate2AddedWords : List String := ["gate", "lost"]

/-- The lock's own locals with the gate lock's bodies: the present
ones, lendlock2's 28 and the turnstile's `self`, and the seven added. -/
def gate2Locals : List String :=
  privateLocals ++ Concurrency.LendLock2.Apart.addedLocals.map ownL ++ ["ll_tself"] ++
    gate2AddedLocals.map ownL

/-- The lock's own words with the gate lock's bodies: the present
ones, lendlock2's 18, and the gate and a thread's `lost`. -/
def gate2Words : List String :=
  privateWords ++ Concurrency.LendLock2.Apart.addedWords.map ownW ++ gate2AddedWords.map ownW

/-- **The renamed bodies name nothing a client may**: every local
they assign is shared with the abstract bodies or the lock's own,
and every word they read or write is the owner word, `current`, or
the lock's own. -/
theorem gate2_names :
    (assigned (compile gate2Acquire 0 ++ compile gate2Release 0)).all
      (fun x => Concurrency.LendLock2.Apart.sharedLocals.contains x || gate2Locals.contains x) = true ∧
    (touched (compile gate2Acquire 0 ++ compile gate2Release 0)).all
      (fun w => Concurrency.LendLock2.Apart.sharedWords.contains w || gate2Words.contains w) = true := by
  decide +kernel

/-- The contract with the gate lock's bodies behind it: the same two
calls with the same abstract bodies. -/
def gate2Contract : Contract :=
  contractWith gate2Acquire gate2Release gate2AcquireMap gate2ReleaseMap gate2Words gate2Locals

/-! ## The one check, and `Behind` -/

/-- **The gate lock's bodies refine the abstract ones**, of the lock
alone: each, as a program of its own, stutter-refines its abstract
body by its map. -/
theorem gate2Contract_ok : gate2Contract.ok = true := by decide +kernel

/-- The gate lock's bodies meet the lock's side. -/
theorem gate2_callee : Callee gate2Contract where
  calls := rfl
  bodies := gate2Contract_ok
  words := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  locals := fun _ h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

/-- **The gate lock's acquire and release stand behind the adaptive
lock's contract.** -/
theorem gate2_behind :
    Behind gate2Acquire gate2Release gate2AcquireMap gate2ReleaseMap gate2Words gate2Locals where
  callee := gate2_callee
  acq_in := by decide +kernel
  rel_tail := by decide +kernel
  unmasked := by decide +kernel

/-- Neither body writes the interrupt flag: entered unmasked,
unmasked at every instruction, the walk and the block included. -/
theorem gate2_acquire_unmasked : Files.Unmasked.Unmasked (compile gate2Acquire 0) :=
  Files.Unmasked.unmasked_of_free gate2_behind.unmasked.1

theorem gate2_release_unmasked : Files.Unmasked.Unmasked (compile gate2Release 0) :=
  Files.Unmasked.unmasked_of_free gate2_behind.unmasked.2

/-- **The owner word is written where the contract says and nowhere
else**: in the acquire at one instruction, the compare-and-swap of
the abstract acquire, the last but four; in the release at its
first, the abstract exchange. -/
theorem gate2_owner_writes :
    ((List.range 244).filter fun p =>
      match (compile gate2Acquire 0)[p]? with
      | some (Instr.cas _ r _ _) | some (Instr.xchg _ r _) | some (Instr.store r _)
      | some (Instr.fetchAdd _ r _) =>
        r.name == "owner"
      | _ => false) = [239] ∧
    (compile gate2Acquire 0)[239]? = some acqCas ∧
    ((List.range 286).filter fun p =>
      match (compile gate2Release 0)[p]? with
      | some (Instr.cas _ r _ _) | some (Instr.xchg _ r _) | some (Instr.store r _)
      | some (Instr.fetchAdd _ r _) =>
        r.name == "owner"
      | _ => false) = [0] ∧
    (compile gate2Release 0)[0]? = some relXchg := by decide +kernel

/-! ## What a client owes, and has -/

/-- What a client's projection keeps under the gate lock's bodies:
every word and local but the lock's own. -/
def gate2Keep : RMap :=
  { keepW := fun w => !gate2Words.contains w
    keepL := fun x => !gate2Locals.contains x
    φ := id }

/-- The pass the gate lock's contract asks of a client is a pass
over its abstract program with the lock's names alone. -/
theorem respects_gate2Keep (sA : Stmt) (P : List Instr) :
    respects (gate2Contract.rmap sA) P = respects gate2Keep P := by
  unfold respects
  exact congrArg _ (funext fun ins => Call.readsKept_phi gate2Keep (gate2Contract.phi sA) ins)

/-- **Every client, by one pass.** A client whose abstract program
reads nothing that is the lock's own, these bodies' names among
them, refines itself with the gate lock's bodies inlined; no
instruction of that program is examined. -/
theorem gate2_client (sA : Stmt) (hr : respects gate2Keep (compile sA 0) = true) :
    simOK (gate2Contract.rmap sA) (compile (gate2Contract.inline sA) 0) (compile sA 0) = true :=
  gate2_behind.client sA ((respects_gate2Keep sA _).trans hr)

/-- The frame at the gate lock's bodies: every state a client
reaches with them projects to a state it reaches with the abstract
ones. -/
theorem gate2_frame (sA : Stmt) (hr : respects gate2Keep (compile sA 0) = true) {n : Nat}
    {s : Sys n} (hreach : Reach (compile (gate2Contract.inline sA) 0) (init n) s) :
    ∃ s', Reach (compile sA 0) (init n) s' ∧
      (gate2Contract.rmap sA).absS s = (gate2Contract.rmap sA).projS s' :=
  gate2_callee.frame sA ((respects_gate2Keep sA _).trans hr) hreach

/-! ## The first client: the counter under the gate lock -/

/-- The counter's one pass, for the gate lock's names. -/
theorem counter_respects_gate2 : respects gate2Keep progA = true := by decide

/-- The counter with the gate lock's bodies inlined. -/
def progG2 : List Instr := compile (gate2Contract.inline counterA) 0

theorem progG2_length : progG2.length = 539 := by decide +kernel

/-- The counter with the gate lock's bodies refines the counter over
the specification, by the contract. -/
theorem counter_gate2 : simOK (gate2Contract.rmap counterA) progG2 progA = true :=
  gate2_client counterA counter_respects_gate2

/-- No two CPUs are in the counter's critical section of one lock,
in the program that inlines the GATE LOCK'S acquire and release: the
abstract counter's theorem, carried by the contract. The section is
said through the map. -/
theorem mutual_exclusion_gate2 {n : Nat} {s : Sys n} (h : Reach progG2 (init n) s) (c c' : Fin n)
    (hc : 13 ≤ (gate2Contract.rmap counterA).φ (s.cpu c).pc ∧
      (gate2Contract.rmap counterA).φ (s.cpu c).pc ≤ 15)
    (hc' : 13 ≤ (gate2Contract.rmap counterA).φ (s.cpu c').pc ∧
      (gate2Contract.rmap counterA).φ (s.cpu c').pc ≤ 15)
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  obtain ⟨s', hr, he⟩ := gate2_frame counterA counter_respects_gate2 h
  have hi := inv_reach hr
  have hpc := refines_pc (gate2Contract.rmap counterA) he c
  have hpc' := refines_pc (gate2Contract.rmap counterA) he c'
  have hl1 := refines_local (gate2Contract.rmap counterA) he c (x := "l") (by decide)
  have hl2 := refines_local (gate2Contract.rmap counterA) he c' (x := "l") (by decide)
  refine mutex_abs hi c c' ?_ ?_ (by rw [← hl1, ← hl2]; exact hl)
  · rw [hpc] at hc; exact Or.inr (Or.inr ⟨hc.1, by omega⟩)
  · rw [hpc'] at hc'; exact Or.inr (Or.inr ⟨hc'.1, by omega⟩)

/-- info: 'Concurrency.Adaptive.Spec.gate2_behind' depends on axioms: [propext] -/
#guard_msgs in #print axioms gate2_behind

/-- info: 'Concurrency.Adaptive.Spec.mutual_exclusion_gate2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion_gate2

end Concurrency.Adaptive.Spec
