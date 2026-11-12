-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk_inv

/-!
# concurrency/lend_walk_step.lean

The walk's invariant, proved as far as it goes. A CHECKPOINT
(HACKING.md): `inv_init`, the invariant of lend_walk_inv.lean at the
initial state, and nothing more yet. Owed: `inv_step` (187
instructions) and, from it, LockOrder, TwoChains and HopBound of
every reachable state.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk
open Model

variable {n : Nat} {s : Sys n}

theorem not_holds_init (c : Fin n) (b : Nat) : ¬ Holds ((init n).cpu c) b := by
  simp [Holds, outer, rel, hopNew, hopOld, init]

theorem inv_init (hn : n ≤ NTHREADS) : Inv (init n) where
  ids := fun _ => rfl
  small := hn
  cpu := fun c => by
    constructor <;> simp [init, pushing, blocking]
  chains := {
    le := fun _ => Nat.le_refl _
    one := fun c _ b h => absurd h (not_holds_init c b)
    held := fun c b h => absurd h (not_holds_init c b)
    tk := fun c h => by simp [waiting, init] at h
    tkU := fun c _ _ h => by simp [waiting, init] at h
    tkNot := fun c _ b h => absurd h (not_holds_init c b)
    sv := fun c h => by simp [freshSv, init] at h }
  pinned := fun c h => by simp [pinning, init] at h
  onDead := fun _ _ => rfl
  ownerRange := fun _ => Nat.zero_le _

end Concurrency.LendWalk
