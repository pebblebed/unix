-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_thm
import threads.threads_max

/-!
# scheduler/whole3_cap.lean

What the cap on threads bounds in the pass's wake lists, over the
third family's program (scheduler/whole3.lean, the drain in batches;
PLAN.md, X11c and X12b; scheduler/whole2_cap.lean is the second
family's): in every reachable state a CPU's wake list holds at most
THREADS_MAX threads, and so does the remainder its last pass left,
which is a list at a head word of its own (`wake_list_capped`, of
every head word); and so does the chain a drainer has taken and is
walking (`drain_chain_capped`).

What the cap no longer bounds. In the second family the drain made a
trip a thread of the list its exchange took, so these were the pass's
trips and the cap was in `SCHED_MAX n`. Here a pass makes at most
DRAIN_BATCH trips whatever the lists hold (scheduler/whole3_live.lean,
`schedule_bounded`), and what the lists' lengths bound is the number
of passes a listed thread waits through: a remainder of at most
THREADS_MAX - 1 others ahead of it, then a list of at most
THREADS_MAX, a batch a pass (scheduler/whole3_sim.py, `PASSES_MAX`;
the theorem is owed, PLAN.md, X12b).

No discipline is assumed of the run, as whole3_thm.lean assumes none;
`n` is at most NCPU, as there.

The instance's twelve. The program has NCPU + NWORK = 12 thread
records (scheduler/loop.lean), and the invariant says a listed
thread is at most 12 (whole3_w.lean, `JW.bnd`). The twelve is the
cap's stand-in: a list without repeats of threads numbered 1 to 12
has at most 12, and 12 is within THREADS_MAX (`twelve_capped`, a
`decide`: the one place the number is read).
-/

set_option warningAsError true

namespace Scheduler.Whole3
open Model

variable {n : Nat} {c : Sys n}

/-- The instance's thread records are within the cap. -/
theorem twelve_capped : 12 ≤ Threads.THREADS_MAX := by decide

/-- **A CPU's wake list holds at most THREADS_MAX threads.** -/
theorem wake_list_capped (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (d : Nat)
    (M : List Nat) (hc : Chain (WSucc c) (c.g "whead" d) M) : M.length ≤ Threads.THREADS_MAX := by
  obtain ⟨a, -, -, -, Q, L, -, hW, -⟩ := rel_reach hn h
  have e : M = L.LH d :=
    Chain.unique (R := WSucc c) (fun _ _ _ h1 h2 => hW.succ_fun h1 h2) hc (hW.chH d)
  subst e
  exact Threads.nodup_capped twelve_capped (hW.nodH d) fun τ hτ =>
    ⟨Chain.mem_ne_zero hc hτ, hW.bnd τ (Or.inl ⟨d, hτ⟩)⟩

/-- **The chain a drainer walks holds at most THREADS_MAX threads.** -/
theorem drain_chain_capped (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (M : List Nat) (hc : Chain (WSucc c) (droot (c.cpu k)) M) :
    M.length ≤ Threads.THREADS_MAX := by
  obtain ⟨a, -, -, -, Q, L, -, hW, -⟩ := rel_reach hn h
  have e : M = L.LD k :=
    Chain.unique (R := WSucc c) (fun _ _ _ h1 h2 => hW.succ_fun h1 h2) hc (hW.chD k)
  subst e
  exact Threads.nodup_capped twelve_capped (hW.nodD k) fun τ hτ =>
    ⟨Chain.mem_ne_zero hc hτ, hW.bnd τ (Or.inr ⟨k, hτ⟩)⟩

/-- info: 'Scheduler.Whole3.wake_list_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_list_capped

/-- info: 'Scheduler.Whole3.drain_chain_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drain_chain_capped

end Scheduler.Whole3
