-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.wakebatch
import threads.threads_max

/-!
# scheduler/wakebatch_cap.lean

The batched wake list's twin of scheduler/wakelist_cap.lean (PLAN.md,
X12b): that module's statements and proofs over scheduler/
wakebatch.lean's program, whose drain is in batches, in
`Scheduler.WakeBatch`. The push's pcs are that module's; the drain is
18 to 36 here, its link reads at 25 and 27. What follows is that
module's account with the names and the pcs this program's; what the
drain does is scheduler/wakebatch.lean's to say.

What the cap on threads bounds in the wake list's own program
(PLAN.md, X11c; scheduler/wakebatch.lean, the program wakelist.c is
emitted from): for any number of CPUs, in every reachable state a
CPU's wake list holds at most THREADS_MAX threads
(`wake_list_capped`), and so does the chain a drainer walks
(`drain_chain_capped`). The drain's loop makes one trip a thread of
that chain.

The instance's size. The program's threads are 1 to NTHREADS = 64
(`ListsOK.memB`), the cap's stand-in: `nthreads_capped` compares the
two by `decide`, and no other line reads either number.
scheduler/whole2_cap.lean is the same of the scheduler's whole loop.
-/

set_option warningAsError true

namespace Scheduler.WakeBatch
open Model

variable {n : Nat} {s : Sys n}

/-- The instance's threads are within the cap. -/
theorem nthreads_capped : NTHREADS ≤ Threads.THREADS_MAX := by decide

/-- **A CPU's wake list holds at most THREADS_MAX threads.** -/
theorem wake_list_capped (h : Reach prog (init n) s) (d : Nat) (M : List Nat)
    (hc : Chain (Succ s) (s.g "head" d) M) : M.length ≤ Threads.THREADS_MAX := by
  have hi := inv_reach h
  obtain ⟨L, hL⟩ := hi.lists
  have e : M = L.LH d := Scheduler.WakeBatch.Chain.unique_of_inv hi hc (hL.chH d)
  subst e
  exact Threads.nodup_capped nthreads_capped (hL.sep.nodH d) fun τ hτ =>
    ⟨Model.Chain.mem_ne_zero hc hτ, hL.memB τ (Or.inl ⟨d, hτ⟩)⟩

/-- **The chain a drainer walks holds at most THREADS_MAX threads.** -/
theorem drain_chain_capped (h : Reach prog (init n) s) (k : Fin n) (M : List Nat)
    (hc : Chain (Succ s) (droot (s.cpu k)) M) : M.length ≤ Threads.THREADS_MAX := by
  have hi := inv_reach h
  obtain ⟨L, hL⟩ := hi.lists
  have e : M = L.LD k := Scheduler.WakeBatch.Chain.unique_of_inv hi hc (hL.chD k)
  subst e
  exact Threads.nodup_capped nthreads_capped (hL.sep.nodD k) fun τ hτ =>
    ⟨Model.Chain.mem_ne_zero hc hτ, hL.memB τ (Or.inr ⟨k, hτ⟩)⟩

/-- info: 'Scheduler.WakeBatch.wake_list_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_list_capped

/-- info: 'Scheduler.WakeBatch.drain_chain_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drain_chain_capped

end Scheduler.WakeBatch
