-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2_apart
import concurrency.adaptive_contract

/-!
# concurrency/adaptive_lending.lean

The lending bodies stand behind the adaptive lock's contract
(Linear PEB-1098, stage one): `lending_behind`,
which is `LendingOwes.behind` of concurrency/adaptive_contract.lean
for concurrency/lendlock2.lean's acquire and release. A leaf beside
adaptive_present.lean, which has the same of the present bodies.
STAGE ONE OF THREE: `taken` (a wanted lock is taken within the
present bound) and `lent` (the holder's bound) are not here, and
priority lending is OFF in the kernel. `lockContract`, every client
of the tree and adaptive.c are of the present bodies, as they were.

What is proved.

* `lendContract_ok`: the lending acquire and release, each as a
  program of its own (229 and 115 instructions), refine the SAME
  abstract bodies every client is proved against (`absAcquire`, a
  compare-and-swap loop on the owner word; `absRelease`, one
  exchange of it), by maps of the present shape. The owner word is
  written at three instructions and no other: the acquire's two
  compare-and-swaps, each standing at the abstract one, and the
  release's exchange. The turnstile, the chain and its lock, the
  thread record's enrolment count and level, the loans and the walk
  are stutters over the lock's own names. One evaluation in the
  kernel of the two bodies; no client is in it.
* `lending_behind`: `Behind` of them, whole. Beside the check: the
  present private names are still private; every instruction of the
  lending acquire stands at one of the abstract acquire's eight
  (`acq_in`) and every instruction of the lending release after its
  exchange at the pc that follows (`rel_tail`), which is what the
  lifetime hypothesis reads (concurrency/adaptive_outlive.lean); and
  neither body writes the interrupt flag (`unmasked`).
* `lending_client`: so every client's refinement with the lending
  bodies inlined follows from one pass over its ABSTRACT program,
  for the names the lending bodies add (`respects lendKeep`); no
  check of the program with the lending bodies is run.
  `counter_lending` and `mutual_exclusion_lending` are the first
  client carried so: the counter of adaptive_spec.lean with the
  lending bodies, 353 instructions of which none is examined.

THE BODIES ENTER RENAMED APART (concurrency/lendlock2_apart.lean):
their 28 locals and 18 words beyond the present private ones are
`ll_<name>`, so that no client's name is among them, and the
turnstile's own `self` is a local of the turnstile's.

WHAT WAS FOUND, as a theorem: `as_they_stand`. lendlock2's bodies
with no name changed, every name they add taken as private, fail the
check at exactly one instruction each: the first of
`turnstile_block` (the acquire's instruction 31) and of
`turnstile_wakeone` (the release's 18), `self = current[cpu]`, a
write of the kept local `self` where the abstract body has none.
Nothing else in either body is other than the abstract instruction
or a stutter. lendlock2_apart.lean's `selfApart` is the mend, on the
bodies' side; no statement of the contract changed.

What this does NOT say. (1) Nothing of liveness: a lending acquire
that slept for ever would pass. That is `taken`. (2) Nothing of the
priority lent: `lent`. (3) Nothing ties these bodies to the program
lendlock2's family proves its theorems of (lendlock2's `prog`, with
the bodies as they stand): `Lending` holds the bodies and the
program as two fields and asks no relation of them. The stage that
proves `taken` owes it (Linear PEB-1098, stage one, LEFT).
-/

set_option warningAsError true
/- The checks below evaluate two bodies of 229 and 115 instructions. -/
set_option maxRecDepth 100000

namespace Concurrency.Adaptive.Spec
open Model Model.Call

/-! ## The contract's data for the lending bodies -/

/-- The lending acquire and release, renamed apart. -/
abbrev lendAcquire : Stmt := Concurrency.LendLock2.Apart.acquire
abbrev lendRelease : Stmt := Concurrency.LendLock2.Apart.release

/-- The pc map of the lending acquire onto `absAcquire`'s eight
instructions, in the present map's shape: the fast path's six
instructions at themselves; the spin and the chain's function (six
instructions where the present one is one) at the loop's back jump,
7; the chain lock's acquire through the loop's head, 2, to the
compare-and-swap, 3, where the second compare-and-swap stands; its
test at 4; the chain's release and the return at 5; and the block,
199 instructions with the walk, at 7. -/
def lendAcquireMap : List Nat :=
  [0, 1, 2, 3, 4, 5] ++ List.replicate 11 7 ++ [2] ++ List.replicate 8 3 ++ [4, 5, 5, 5] ++
    List.replicate 199 7

/-- The pc map of the lending release: the exchange, then 114
stutters at the abstract body's end. -/
def lendReleaseMap : List Nat := 0 :: List.replicate 114 1

/-- The lock's own locals with the lending bodies: the present ones
and the lending bodies' 29. -/
def lendLocals : List String :=
  privateLocals ++ Concurrency.LendLock2.Apart.addedLocals.map Concurrency.LendLock2.Apart.ownL ++
    ["ll_tself"]

/-- The lock's own words with the lending bodies: the present ones
and the lending bodies' 18. -/
def lendWords : List String :=
  privateWords ++ Concurrency.LendLock2.Apart.addedWords.map Concurrency.LendLock2.Apart.ownW

theorem lendLocals_eq : lendLocals =
    ["st", "b", "tk", "sv", "st2", "w", "more", "cnt", "t", "m", "wo", "_",
     "ll_cs", "ll_kc", "ll_oc", "ll_ts", "ll_i", "ll_e", "ll_q", "ll_bk", "ll_ln", "ll_r", "ll_p",
     "ll_tq", "ll_tl", "ll_c", "ll_x", "ll_ch", "ll_o", "ll_h", "ll_ok", "ll_e0", "ll_l2", "ll_sc",
     "ll_mc", "ll_ml", "ll_e1", "ll_n", "ll_pv", "ll_wk", "ll_tself"] := by decide

theorem lendWords_eq : lendWords =
    ["waiters", "state", "onts", "nwait", "blk", "lk_next", "lk_owner",
     "ll_ep", "ll_cls", "ll_tchain", "ll_on", "ll_inh", "ll_tepri", "ll_back", "ll_base", "ll_lent",
     "ll_lts", "ll_ts", "ll_sobj", "ll_tnext", "ll_tail", "ll_tprev", "ll_head", "ll_tpri",
     "ll_cnt"] := by decide

/-- The contract with the lending bodies behind it: the same two
calls with the same abstract bodies. -/
def lendContract : Contract :=
  contractWith lendAcquire lendRelease lendAcquireMap lendReleaseMap lendWords lendLocals

/-! ## The one check, and `Behind` -/

/-- **The lending bodies refine the abstract ones**, of the lock
alone: each, as a program of its own, stutter-refines its abstract
body by its map. -/
theorem lendContract_ok : lendContract.ok = true := by decide +kernel

/-- The lending bodies meet the lock's side. -/
theorem lending_callee : Callee lendContract where
  calls := rfl
  bodies := lendContract_ok
  words := fun _ h => List.mem_append_left _ h
  locals := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)

/-- **The lending acquire and release stand behind the adaptive
lock's contract**: `LendingOwes.behind`. -/
theorem lending_behind :
    Behind lendAcquire lendRelease lendAcquireMap lendReleaseMap lendWords lendLocals where
  callee := lending_callee
  acq_in := by decide +kernel
  rel_tail := by decide +kernel
  unmasked := by decide +kernel

/-- Neither lending body writes the interrupt flag: entered
unmasked, unmasked at every instruction, the walk and the block
included. Where the block sleeps the scheduler's entry masks and
restores, inside a primitive, as under the present bodies. -/
theorem lending_acquire_unmasked : Files.Unmasked.Unmasked (compile lendAcquire 0) :=
  Files.Unmasked.unmasked_of_free lending_behind.unmasked.1

theorem lending_release_unmasked : Files.Unmasked.Unmasked (compile lendRelease 0) :=
  Files.Unmasked.unmasked_of_free lending_behind.unmasked.2

/-! ## What a client owes, and has -/

/-- What a client's projection keeps under the lending bodies: every
word and local but the lock's own, the lending bodies' among them. -/
def lendKeep : RMap :=
  { keepW := fun w => !lendWords.contains w
    keepL := fun x => !lendLocals.contains x
    φ := id }

/-- The pass the lending contract asks of a client is a pass over
its abstract program with the lock's names alone. -/
theorem respects_lendKeep (sA : Stmt) (P : List Instr) :
    respects (lendContract.rmap sA) P = respects lendKeep P := by
  unfold respects
  exact congrArg _ (funext fun ins => Call.readsKept_phi lendKeep (lendContract.phi sA) ins)

/-- **Every client, by one pass.** A client whose abstract program
reads nothing that is the lock's own, the lending bodies' names
among them, refines itself with the lending bodies inlined; no
instruction of that program is examined. -/
theorem lending_client (sA : Stmt) (hr : respects lendKeep (compile sA 0) = true) :
    simOK (lendContract.rmap sA) (compile (lendContract.inline sA) 0) (compile sA 0) = true :=
  lending_behind.client sA ((respects_lendKeep sA _).trans hr)

/-- The frame at the lending bodies: every state a client reaches
with them projects to a state it reaches with the abstract ones. -/
theorem lending_frame (sA : Stmt) (hr : respects lendKeep (compile sA 0) = true) {n : Nat}
    {s : Sys n} (hreach : Reach (compile (lendContract.inline sA) 0) (init n) s) :
    ∃ s', Reach (compile sA 0) (init n) s' ∧
      (lendContract.rmap sA).absS s = (lendContract.rmap sA).projS s' :=
  lending_callee.frame sA ((respects_lendKeep sA _).trans hr) hreach

/-! ## The first client: the counter under the lending lock -/

/-- The counter's one pass, for the lending bodies' names. -/
theorem counter_respects_lending : respects lendKeep progA = true := by decide

/-- The counter with the lending bodies inlined. -/
def progL : List Instr := compile (lendContract.inline counterA) 0

theorem progL_length : progL.length = 353 := by decide +kernel

/-- The counter with the lending bodies refines the counter over the
specification, by the contract. -/
theorem counter_lending : simOK (lendContract.rmap counterA) progL progA = true :=
  lending_client counterA counter_respects_lending

/-- No two CPUs are in the counter's critical section of one lock,
in the program that inlines the LENDING acquire and release: the
abstract counter's theorem, carried by the contract. The section is
said through the map, as adaptive_call.lean's `critC` is. -/
theorem mutual_exclusion_lending {n : Nat} {s : Sys n} (h : Reach progL (init n) s) (c c' : Fin n)
    (hc : 13 ≤ (lendContract.rmap counterA).φ (s.cpu c).pc ∧
      (lendContract.rmap counterA).φ (s.cpu c).pc ≤ 15)
    (hc' : 13 ≤ (lendContract.rmap counterA).φ (s.cpu c').pc ∧
      (lendContract.rmap counterA).φ (s.cpu c').pc ≤ 15)
    (hl : (s.cpu c).l "l" = (s.cpu c').l "l") : c = c' := by
  obtain ⟨s', hr, he⟩ := lending_frame counterA counter_respects_lending h
  have hi := inv_reach hr
  have hpc := refines_pc (lendContract.rmap counterA) he c
  have hpc' := refines_pc (lendContract.rmap counterA) he c'
  have hl1 := refines_local (lendContract.rmap counterA) he c (x := "l") (by decide)
  have hl2 := refines_local (lendContract.rmap counterA) he c' (x := "l") (by decide)
  refine mutex_abs hi c c' ?_ ?_ (by rw [← hl1, ← hl2]; exact hl)
  · rw [hpc] at hc; exact Or.inr (Or.inr ⟨hc.1, by omega⟩)
  · rw [hpc'] at hc'; exact Or.inr (Or.inr ⟨hc'.1, by omega⟩)

/-! ## The bodies as they stand in lendlock2.lean do not fit -/

/-- The instructions of a callee's real body that neither stutter
nor match, under a contract's names and the callee's map. -/
def misfits (K : Contract) (sp : Spec) : List Nat :=
  (List.range (compile sp.conc 0).length).filter fun p =>
    match (compile sp.conc 0)[p]? with
    | some ins =>
      !(stutterOK (K.rmapOf sp.phi0) p ins || matchOK (K.rmapOf sp.phi0) (compile sp.abs 0) p ins)
    | none => false

/-- lendlock2's bodies with no name changed, every name they add
private. -/
def rawContract : Contract :=
  contractWith Concurrency.LendLock2.acquire Concurrency.LendLock2.release lendAcquireMap
    lendReleaseMap (privateWords ++ Concurrency.LendLock2.Apart.addedWords)
    (privateLocals ++ Concurrency.LendLock2.Apart.addedLocals)

/-- **The finding.** As they stand, lendlock2's bodies fail the
contract's check at one instruction each, the turnstile's read of
the current thread into the kept local `self`, and at no other. -/
theorem as_they_stand :
    misfits rawContract ⟨absAcquire, Concurrency.LendLock2.acquire, lendAcquireMap⟩ = [31] ∧
    misfits rawContract ⟨absRelease, Concurrency.LendLock2.release, lendReleaseMap⟩ = [18] ∧
    (compile Concurrency.LendLock2.acquire 0)[31]? =
      some (.load "self" (Concurrency.LendLock2.curOf .cpu)) ∧
    (compile Concurrency.LendLock2.release 0)[18]? =
      some (.load "self" (Concurrency.LendLock2.curOf .cpu)) ∧
    rawContract.ok = false := by decide +kernel

/-- Renamed apart, none. -/
theorem apart_fits :
    misfits lendContract ⟨absAcquire, lendAcquire, lendAcquireMap⟩ = [] ∧
    misfits lendContract ⟨absRelease, lendRelease, lendReleaseMap⟩ = [] := by decide +kernel

/-- info: 'Concurrency.Adaptive.Spec.lending_behind' depends on axioms: [propext] -/
#guard_msgs in #print axioms lending_behind

/-- info: 'Concurrency.Adaptive.Spec.mutual_exclusion_lending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion_lending

end Concurrency.Adaptive.Spec
