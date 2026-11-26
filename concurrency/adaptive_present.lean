-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.adaptive_call
import concurrency.adaptive_contract
import concurrency.adaptive_progress

/-!
# concurrency/adaptive_present.lean

The present bodies meet the contract (PLAN.md, "x-seal-lock"): the
second leaf. concurrency/adaptive_contract.lean states the two
sides and what bodies owe to stand behind the contract, and imports
nothing of the real lock; here each of those statements is proved of
the bodies concurrency/adaptive.lean has.

* `callee`: the lock's side, `Callee lockContract`.
* `acquireMap_in`, `releaseMap_tail`: what
  concurrency/adaptive_outlive.lean's lifetime hypothesis reads of
  the maps, so that `LockOutlives` at a client's sites covers every
  instruction of the real bodies.
* `present_behind`: `Behind` of the present bodies, as evidence that
  it can be met.
* `Caller.frame`: a caller that holds its side has the frame at the
  present bodies (its pass over its abstract program, stated with
  the lock's own names alone, is the one `lockContract` asks:
  adaptive_call.lean's `respects_keep`).
* `adaptive_acquire_unmasked`, `adaptive_release_unmasked`: neither
  body writes the interrupt flag (`Behind.unmasked`; until
  x-seal-lock these were files/unmasked.lean's, of the real bodies
  named there).
* `present_live`: the liveness side, concurrency/
  adaptive_progress.lean's `acquire_bounded_from` in the contract's
  words.

A change of the real bodies is checked here and in
adaptive_call.lean; the statements they are checked against do not
move with it (tools/contractpin.py).
-/

set_option warningAsError true

namespace Concurrency.Adaptive.Spec
open Model Model.Call Model.Wait

theorem lockContract_eq :
    lockContract = contractWith acquire release acquireMap releaseMap privateWords privateLocals := rfl

/-- The present bodies meet the lock's side. -/
theorem callee : Callee lockContract where
  calls := rfl
  bodies := lockContract_ok
  words := fun _ h => h
  locals := fun _ h => h

/-- With the lock's side, the caller has the frame. -/
theorem Caller.frame {sA : Stmt} {S : Sites} {live : Store → Nat → Prop} (h : Caller sA S live)
    {n : Nat} {s : Sys n} (hreach : Reach (compile (lockContract.inline sA) 0) (init n) s) :
    ∃ s', Reach (compile sA 0) (init n) s' ∧
      (lockContract.rmap sA).absS s = (lockContract.rmap sA).projS s' :=
  callee.frame sA (by rw [respects_keep]; exact h.own) hreach

/-- Every instruction of the real acquire stands at one of
`absAcquire`'s. -/
theorem acquireMap_in : ∀ i ∈ acquireMap, i < acqLen := by decide

/-- The real release's exchange stands at `absRelease`'s, and every
instruction after it at the pc that follows. -/
theorem releaseMap_tail : releaseMap.head? = some 0 ∧ ∀ i ∈ releaseMap.tail, i = 1 := by decide

/-- The present bodies stand behind the contract. -/
theorem present_behind : Behind acquire release acquireMap releaseMap privateWords privateLocals where
  callee := callee
  acq_in := acquireMap_in
  rel_tail := releaseMap_tail
  unmasked := by decide +kernel

/-- `adaptive_acquire`'s own body, slow path and block included,
writes no flag (files/unmasked.lean has the page): where it blocks,
the scheduler's entry masks and restores (arch/x86_64/hal/
masked_ends.lean, `yield`), inside a primitive. It is what `Behind`
asks of any bodies, here of the present ones. -/
theorem adaptive_acquire_unmasked : Files.Unmasked.Unmasked (compile acquire 0) :=
  Files.Unmasked.unmasked_of_free present_behind.unmasked.1

theorem adaptive_release_unmasked : Files.Unmasked.Unmasked (compile release 0) :=
  Files.Unmasked.unmasked_of_free present_behind.unmasked.2

/-- The present bodies' clause: ACQ_MAX = S + D + 38 + n * CHAIN
(concurrency/adaptive_progress.lean, `acquire_bounded_from`). `D` is
assumed of the scheduler there, not proved. -/
theorem present_live {n : Nat} :
    Live (n := n) prog Concurrency.Adaptive.Sound Concurrency.Adaptive.Want
      Concurrency.Adaptive.AAw (ACQ_MAX n) :=
  fun h0 hS hD l _ _ hr ha => acquire_bounded_from h0 hS hD l hr ha

/-- info: 'Concurrency.Adaptive.Spec.callee' depends on axioms: [propext] -/
#guard_msgs in #print axioms callee

end Concurrency.Adaptive.Spec
