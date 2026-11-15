-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole2_thm
import threads.threads_max

/-!
# scheduler/whole2_cap.lean

What the cap on threads bounds in the pass's drain (PLAN.md, X11c;
scheduler/INVARIANTS.md, "What the cap on threads bounds"): of
scheduler/whole2.lean's program, the scheduler's real loop with the
real wake lists, in every reachable state a CPU's wake list holds at
most THREADS_MAX threads (`wake_list_capped`), and so does the chain
a drainer has taken and is walking (`drain_chain_capped`). The drain
makes one trip a thread of the list its exchange took
(whole2_live.lean, `drain_takes`), so these are the trips.

No discipline is assumed of the run, as whole2_thm.lean assumes none;
`n` is at most NCPU, as there.

The instance's twelve. The program has NCPU + NWORK = 12 thread
records (scheduler/loop.lean), and the invariant says a listed
thread is at most 12 (whole2_w.lean, `JW.bnd`). The twelve is the
cap's stand-in: a list without repeats of threads numbered 1 to 12
has at most 12, and 12 is within THREADS_MAX
(`twelve_capped`, a `decide`: the one place the number is read; a
THREADS_MAX below twelve fails there, and the instance is then the
thing to shrink). The statements here are in the cap. What is not:
whole2_live.lean's `SCHED_MAX n` and `DRAIN_MAX n` hold the twelve as
a literal factor (`12 * TB n`); to make them `THREADS_MAX * TB n` the
ranking `rest` and `LH_len` take the list's bound as a parameter,
which rebuilds whole2_live and the modules over it (PLAN.md, X11d).
-/

set_option warningAsError true

namespace Scheduler.Whole2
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

/-- info: 'Scheduler.Whole2.wake_list_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_list_capped

/-- info: 'Scheduler.Whole2.drain_chain_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drain_chain_capped

end Scheduler.Whole2
