-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue3_lent_step

/-!
# scheduler/whole4_ln.lean

runqueue3's invariant WITH ITS LENT LAYER, as one fact of a state
(Linear PEB-1176): `InvL S` is `RunQueue3.Inv S` and
`RunQueue3.LL S` (scheduler/runqueue3_lent.lean: a thread whose
list level is not its lent level has a CPU pending on it).

Why one name. The loop with lenders beside it is related to a state
of runqueue3's own program that HAS that program's invariant and is
not claimed reachable in it (scheduler/whole4_lr.lean). The lent
layer's theorems are stated of reachable states, so they do not
apply to the related state; but the layer's step theorem
(scheduler/runqueue3_lent_step.lean, `lent_step`) is of any state
with the invariant and the layer. So the relation carries both, and
every lemma that kept the invariant along a step keeps the pair
(`invl_step`, `invl_stepsK` in scheduler/whole4_ll.lean, and the
two seat adjustments in scheduler/whole4_lx.lean).

`InvL` extends `Inv`: a proof of it gives every clause of `Inv` by
the same name, and stands where a proof of `Inv` is asked.
-/

set_option warningAsError true
set_option autoImplicit false

namespace Scheduler.RunQueue3
open Model

variable {N : Nat}

/-- runqueue3's invariant and its lent layer. -/
structure InvL (S : Sys N) : Prop extends Inv S where
  ll : LL S

instance {S : Sys N} : Coe (InvL S) (Inv S) := ⟨InvL.toInv⟩

/-- Every step of runqueue3's program keeps both, from any state
that has both. -/
theorem invl_step (S : Sys N) (c : Fin N) (v : Nat) (h : InvL S) : InvL (step prog S c v) :=
  { toInv := inv_step S c v h.toInv, ll := lent_step S c v h.toInv h.ll }

end Scheduler.RunQueue3
