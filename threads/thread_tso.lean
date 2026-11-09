-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.thread
import model.Lag

/-!
# threads/thread_tso.lean

The thread state machine under x86-TSO (PLAN.md, "Memory model", the
second kind of module: plain stores that remote CPUs read through
read-modify-writes). threads/thread.lean proves its theorems under
the sequentially consistent semantics. The state word is stored
plainly by the CPU that owns the thread (the switch-out's RUNNABLE or
BLOCKED, the drain's RUNNABLE) and compare-and-swapped by any CPU (the
claim, the wake), so a swap can read the old value with the store
still in its owner's buffer: a race, by design, which the
data-race-freedom theorem (model/DRF.lean) excludes and
model/Lag.lean's theorem covers.

The windows `W` are every pc but the two that follow a
compare-and-swap (6 and 19): a CPU with a store pending is at one of
them. No instruction of the program is a plain load, so nothing need
be stable (`Stable.none`) and both hypotheses are `decide` on the
program text.

What is proved, for every TSO-reachable state `T` of any number of
CPUs:

* `thread_tso`: `T.view`, the state with every store buffer drained,
  is reachable under SC. So `running_unique` and `waking_unique`,
  which speak of pcs and locals, hold of `T` itself
  (`running_unique_tso`, `waking_unique_tso`), and `current_running`
  holds of the drained memory (`current_running_tso`).
* `thread_mem_tso`: memory itself, with the buffers as they are, is
  the memory of an SC-reachable state in which a CPU with nothing
  pending is as in `T`; so a thread whose state word reads RUNNING in
  memory is run by exactly one CPU of that state, and one that reads
  WAKING has exactly one waker (`state_owner_tso`). A CPU with stores
  pending is there at its oldest pending store: it may have left the
  thread in `T` while memory still says RUNNING, which is what the
  buffer means.
* `thread_buffers_tso`: a CPU just past a compare-and-swap has an empty
  buffer.

What it does not cover: the C11 orders the emitted code uses and the
weaker architectures (PLAN.md, "Memory model", (d)); one thread per
CPU; and the scheduler's use of these transitions around a `switch`
(scheduler/loop.lean), which is outside model/Lag.lean's theorem.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads
open Model

variable {n : Nat}

/-- The windows: every pc but the two just after a compare-and-swap. -/
def Wt (pc : Nat) : Bool := decide (pc ≠ 6 ∧ pc ≠ 19)

theorem windows : windowsCheck prog Wt = true := by decide
theorem noLoad : noLoadCheck prog Wt = true := by decide

section tso
variable {T : SysT n}

/-- Every TSO-reachable state has an SC-reachable drained view. -/
theorem thread_tso (h : ReachT prog (initT n) T) : Reach prog (init n) T.view :=
  lag_view_noload windows noLoad h

/-- No two CPUs run the same thread, under TSO. -/
theorem running_unique_tso (h : ReachT prog (initT n) T) (c c' : Fin n) (τ : Nat)
    (hc : owns (T.cpu c) τ) (hc' : owns (T.cpu c') τ) : c = c' :=
  running_unique (thread_tso h) c c' τ hc hc'

/-- A WAKING thread has exactly one waker, under TSO. -/
theorem waking_unique_tso (h : ReachT prog (initT n) T) (c c' : Fin n) (τ : Nat)
    (hc : wakes (T.cpu c) τ) (hc' : wakes (T.cpu c') τ) : c = c' :=
  waking_unique (thread_tso h) c c' τ hc hc'

/-- A CPU whose `current`, with the buffers drained, names a thread is
running it, and the drained state word says so. -/
theorem current_running_tso (h : ReachT prog (initT n) T) (c : Fin n)
    (hne : T.view.g "current" c.val ≠ 0) :
    T.view.g "state" (T.view.g "current" c.val) = RUNNING ∧
      owns (T.cpu c) (T.view.g "current" c.val) :=
  current_running (thread_tso h) c hne

/-- Memory under TSO is the memory of an SC-reachable state, in which
a CPU with nothing pending is as in `T`. -/
theorem thread_mem_tso (h : ReachT prog (initT n) T) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = T.g ∧ ∀ j, T.buf j = [] → s.cpu j = T.cpu j := by
  obtain ⟨s, hr, hg, -, hc⟩ := lag_tso_mem (Windows.of_check windows) (Stable.none noLoad) h
  exact ⟨s, hr, hg, hc⟩

/-- A thread whose state word reads RUNNING in memory is run by exactly
one CPU, and one that reads WAKING is being woken by exactly one, of
an SC-reachable state with that memory in which the CPUs with nothing
pending are `T`'s. -/
theorem state_owner_tso (h : ReachT prog (initT n) T) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = T.g ∧ (∀ j, T.buf j = [] → s.cpu j = T.cpu j) ∧
      (∀ τ, T.g "state" τ = RUNNING → ∃ c, owns (s.cpu c) τ ∧ ∀ c', owns (s.cpu c') τ → c' = c) ∧
      (∀ τ, T.g "state" τ = WAKING → ∃ c, wakes (s.cpu c) τ ∧ ∀ c', wakes (s.cpu c') τ → c' = c) := by
  obtain ⟨s, hr, hg, hc⟩ := thread_mem_tso h
  have j := j_reach hr
  refine ⟨s, hr, hg, hc, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · obtain ⟨c, ho⟩ := j.runO τ (by rw [hg]; exact hτ)
    exact ⟨c, ho, fun c' ho' => j.ownU c' c τ ho' ho⟩
  · obtain ⟨c, hw⟩ := j.wakO τ (by rw [hg]; exact hτ)
    exact ⟨c, hw, fun c' hw' => j.wakU c' c τ hw' hw⟩

/-- A CPU just past a compare-and-swap has nothing pending. -/
theorem thread_buffers_tso (h : ReachT prog (initT n) T) (j : Fin n)
    (hj : (T.cpu j).pc = 6 ∨ (T.cpu j).pc = 19) : T.buf j = [] :=
  lag_tso_empty (Windows.of_check windows) (Stable.none noLoad) h j (by
    rcases hj with e | e <;> rw [e] <;> decide)

end tso

/-- info: 'Threads.thread_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms thread_tso

/-- info: 'Threads.state_owner_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms state_owner_tso

end Threads
