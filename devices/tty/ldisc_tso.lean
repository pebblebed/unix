-- Copyright 2026 Pebblebed Management Company, LLC.
import model.DRF
import devices.tty.ldisc_real

/-!
# devices/tty/ldisc_tso.lean

The line discipline under the terminal's lock, under x86-TSO (PLAN.md,
"Memory model"; model/DRF.lean). ldisc_real.lean proves its theorems
under the sequentially consistent semantics; the terminal's words (the
ring, the line queue, the settings, the results) are plain stores
under the one lock. This module applies `drf_tso` to `progC`, the
program with the lock's real bodies, which write the lock's words by
exchanges and compare-and-swaps only.

The pc set `H` is the section through the release's exchange, said
through the pc map as ldisc_real.lean's `inSC` is (the pcs whose
image is abstract 37 to 383); the protected words are every word but the lock's (`DWC`). Both
are checked by `decide` on the program text (`discipline`): every
access to a protected word is at a pc of `H`; every plain store is to
one; `H` holds no `switch`; and `H` is left only by the release's
exchange, which drains the buffer. `Exclusive` is ldisc_real.lean's
mutual exclusion.

What is proved, for every TSO-reachable state `T` of any number of
CPUs:

* `ldisc_tso`: `T.view`, the state with every store buffer drained,
  is reachable under SC, so every theorem of ldisc_real.lean about a
  reachable state holds of it; the pcs and locals are `T`'s own.
  Every buffer holds only stores to the terminal's words.
* `mutex_tso`: no two CPUs of `T` are in the section.
* `buffers_tso`: a CPU outside the section has nothing pending: what
  a call of the discipline did is in memory when its release has
  returned, for the next taker and for a reader woken after it.
* `free_good_tso`, `enter_good_tso`, `section_run_tso`: the terminal
  is well formed when the lock is free and when a CPU has just taken
  it, and the holder's run alone reaches the release within the
  bound, of the drained memory; with no CPU in the section the
  drained memory is the memory (`quiet_mem`).

What it does not cover. `section_spec`'s second half, that the run is
what happens between two states, is stated of SC runs: each view is
SC-reachable, and that the view of a later TSO state is SC-reachable
from the view of an earlier one is model/DRF.lean's induction but not
its statement. The section bound is a count of SC steps; a TSO run's
flushes are not counted. A CPU of the model is a thread with a store
buffer of its own, and the terminal's lock is adaptive: its holder
can be interrupted and preempted inside the section. Argued, not
proved: a stub reads and writes no word of the terminal's, and before
another CPU can resume a thread taken off its CPU the switch has made
a locked instruction there (the run queue's lock), which drains that
CPU's buffer, the thread's stores with it; both are flushes this
machine already makes at any time (model/TSOIrq.lean and
model/Switch.lean are the proved forms, for the modules whose loads
need them). And the C compiler, which may reorder the plain
assignments within a section: no other CPU sees that, by data-race
freedom, but it is a C argument. Only x86-TSO.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.Real
open Model Model.Seq Devices.Tty

variable {n : Nat}

/-- The section, through the release's exchange: the pcs whose image
under the map is the abstract section's or the abstract release
(abstract 37 to 383). -/
def H (pc : Nat) : Bool := decide (37 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 383)
/-- The terminal's words: every word but the lock's. -/
def prot (x : String) : Bool := !DWC x

theorem discipline : Discipline progC (fun pc => H pc = true) (fun x => prot x = true) :=
  Discipline.of_check (by decide +kernel)

theorem H_reg {p : Nat} (h : H p = true) : inSC p = true ∨ p = exitC := by
  simp only [H, decide_eq_true_eq] at h
  by_cases hx : rmap.φ p = 383
  · exact Or.inr (phi_exit_only hx)
  · left; simp only [inSC, decide_eq_true_eq]; omega

/-- No two CPUs of an SC-reachable state are at pcs of `H`. -/
theorem exclusive : Exclusive progC (fun pc => H pc = true) n := by
  intro s hs i j hij hi hj
  exact hij (exclC (reach_invC hs) (H_reg hi) (H_reg hj))

/-- Every TSO-reachable state has an SC-reachable view; no store is
buffered outside the section, and none to a word of the lock's. -/
theorem ldisc_tso {T : SysT n} (h : ReachT progC (initT n) T) :
    Reach progC (init n) T.view ∧ BufOK (fun pc => H pc = true) (fun x => prot x = true) T :=
  drf_tso discipline exclusive h

/-- No two CPUs are in the section, under TSO. -/
theorem mutex_tso {T : SysT n} (h : ReachT progC (initT n) T) {i j : Fin n}
    (hi : H (T.cpu i).pc = true) (hj : H (T.cpu j).pc = true) : i = j :=
  exclC (reach_invC (ldisc_tso h).1) (H_reg hi) (H_reg hj)

/-- A CPU outside the section has nothing pending. -/
theorem buffers_tso {T : SysT n} (h : ReachT progC (initT n) T) (j : Fin n)
    (hj : H (T.cpu j).pc = false) : T.buf j = [] :=
  (ldisc_tso h).2.empty j (by simp [hj])

/-- Whenever the lock is free the terminal is well formed, under TSO. -/
theorem free_good_tso {T : SysT n} (h : ReachT progC (initT n) T)
    (hf : T.view.g "owner" 1 = 0) : Good T.view.g :=
  free_good (ldisc_tso h).1 hf

/-- The terminal is well formed when a CPU has just taken the lock,
under TSO. -/
theorem enter_good_tso {T : SysT n} (h : ReachT progC (initT n) T) (k : Fin n)
    (hp : rmap.φ (T.cpu k).pc = 37) : Good T.view.g :=
  enter_good (ldisc_tso h).1 k hp

/-- The holder's run, of the drained memory. -/
theorem section_run_tso {T : SysT n} (h : ReachT progC (initT n) T) (k : Fin n)
    (hS : inSC (T.cpu k).pc = true) :
    ∃ m g' c', m ≤ Lock.SECT + 2 ∧
      frun bounds progC m T.view.g (T.cpu k) = some (g', c') ∧ c'.pc = exitC ∧ Good g' :=
  section_run (ldisc_tso h).1 k hS

/-- With no CPU in the section nothing is pending anywhere, and the
drained memory is the memory. -/
theorem quiet_mem {T : SysT n} (h : ReachT progC (initT n) T)
    (hq : ∀ k, H (T.cpu k).pc = false) : T.view = T.toSC :=
  view_eq_toSC fun j => buffers_tso h j (hq j)

/-- info: 'Devices.Tty.Real.ldisc_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ldisc_tso

end Devices.Tty.Real
