-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.proc_table_step
import model.DRF

/-!
# proc/proc_table_tso.lean

The group table's program under x86-TSO (PLAN.md, "Memory model";
model/DRF.lean; vm/kva_region_tso.lean is the pattern).
proc/proc_table_step.lean proves its theorems under the sequentially
consistent semantics; the table's head, the counter and a group's pid
and link are plain stores under proc_lock. This module applies
`drf_tso` to the program. The lock here is the adaptive lock's
specification, a compare-and-swap of the owner word and an exchange
back, and the allocator's word is compare-and-swapped and exchanged
too, so the only plain stores are the table's.

The pc set `H` is the four sections, each from its first instruction
to the release's exchange, inclusive: enter's (19 to 26), remove's
(40 to 54), find's (69 to 79) and next_id's (90 to 93). The protected
words are the four the sections touch: `all`, `npid`, `pid` and
`nall`. Both are checked by `decide` on the program text
(`discipline`): every access to a protected word is at a pc of `H`;
every plain store is to one; `H` holds no `switch`; and a
non-draining instruction at a pc of `H` falls or jumps only to a pc
of `H`, so `H` is left only by a release's exchange, which drains the
buffer. `Exclusive` is `lock_exclusive`.

What is proved, for every TSO-reachable state `T` of any number of
CPUs:

* `table_tso`: `T.view`, the state with every store buffer drained,
  is reachable under SC, so every theorem of proc_table_step.lean
  transfers to it; the pcs and locals are `T`'s own. Every buffer
  holds only stores to the four words.
* `lock_exclusive_tso`, `table_buffers_tso`: no two CPUs of `T` are
  inside a section, and a CPU outside every section has nothing
  pending: a group proc_table_enter has returned for is on the table
  in memory, and one proc_table_remove has returned for is off it.
* `table_ok_tso`, `find_correct_tso`, `remove_dead_tso`: the theorems
  of the drained state; with no CPU inside a section the drained
  memory is the memory (`table_mem`).

What it does not cover. The section bound is a count of SC steps. One
thread per CPU and no preemption inside a section are the model's;
the callers' proc_lock is an adaptive lock, whose holder may be
preempted and resumed on another CPU: the switch is a locked
instruction's worth of draining (scheduler/, the loop's TSO form,
owed) and is not modelled here. The C compiler may reorder the plain
assignments within a section: no other CPU sees that, by data-race
freedom, but it is a C argument. Only x86-TSO.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Table
open Model

variable {n : Nat}

/-- The four sections, each through its release. -/
def H (pc : Nat) : Bool :=
  decide ((19 ≤ pc ∧ pc ≤ 26) ∨ (40 ≤ pc ∧ pc ≤ 54) ∨ (69 ≤ pc ∧ pc ≤ 79) ∨ (90 ≤ pc ∧ pc ≤ 93))

set_option maxRecDepth 100000 in
theorem discipline : Discipline prog (fun pc => H pc = true) (fun x => regName x = true) :=
  Discipline.of_check (by rw [prog_eq]; decide +kernel)

/-- No two CPUs of an SC-reachable state are at pcs of `H`. -/
theorem exclusive : Exclusive prog (fun pc => H pc = true) n := by
  intro s hs i j hij hi hj
  simp only [H, decide_eq_true_eq] at hi hj
  exact lock_exclusive hs hij ⟨hi, hj⟩

/-- Every TSO-reachable state has an SC-reachable view; no store is
buffered outside a section, and none to any other word. -/
theorem table_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.view ∧ BufOK (fun pc => H pc = true) (fun x => regName x = true) T :=
  drf_tso discipline exclusive h

/-- The lock's mutual exclusion under TSO. -/
theorem lock_exclusive_tso {T : SysT n} (h : ReachT prog (initT n) T) {i j : Fin n} (hij : i ≠ j) :
    ¬ (inCrit (T.cpu i).pc ∧ inCrit (T.cpu j).pc) :=
  lock_exclusive (table_tso h).1 hij

/-- A CPU outside every section has nothing pending. -/
theorem table_buffers_tso {T : SysT n} (h : ReachT prog (initT n) T) (j : Fin n)
    (hj : ¬ inCrit (T.cpu j).pc) : T.buf j = [] :=
  (table_tso h).2.empty j (by simpa [H, inCrit] using hj)

/-- The table of the drained memory is in order, under TSO. -/
theorem table_ok_tso {T : SysT n} (h : ReachT prog (initT n) T)
    (hq : ∀ k, ¬ critBody (T.cpu k).pc) : Stable T.view.g (views T.view) :=
  table_ok (table_tso h).1 hq

/-- A lookup's result is right, under TSO. -/
theorem find_correct_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n)
    (hp : (T.cpu k).pc = 79) : FindOK T.view.g (T.view.cpu k) :=
  find_correct (table_tso h).1 k hp

/-- The bad path is dead under TSO. -/
theorem remove_dead_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) :
    ¬ deadPc (T.cpu k).pc :=
  remove_dead (table_tso h).1 k

/-- With no CPU inside a section nothing is pending anywhere, and the
drained memory is the memory. -/
theorem table_mem {T : SysT n} (h : ReachT prog (initT n) T)
    (hq : ∀ k, ¬ inCrit (T.cpu k).pc) : T.view = T.toSC :=
  view_eq_toSC fun j => table_buffers_tso h j (hq j)

/-- info: 'Proc.Table.table_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table_tso

/-- info: 'Proc.Table.table_ok_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table_ok_tso

end Proc.Table
