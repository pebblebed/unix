-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.proc_tree_thm
import model.DRF

/-!
# proc/proc_tree_tso.lean

The parentage tree's program under x86-TSO (PLAN.md, "Memory model";
model/DRF.lean; proc/proc_table_tso.lean is the pattern).
proc/proc_tree_thm.lean proves its theorems under the sequentially
consistent semantics. The words under proc_lock (`lockWord`: the
table's four, a group's state, thread count and thread list head, a
thread's link, the parent, children and sibling words, and `initp`)
are plain stores inside the sections. Every other shared write of the
program is a locked instruction: the lock's compare-and-swap and
exchange, the allocators' marks, a thread record's group and its
runnable mark. This module applies `drf_tso`.

The pc set `H` is the nine sections, each from its first instruction
to the release's exchange, inclusive (`secPc`). Checked by `decide`
on the program text (`discipline`): every access to a word under the
lock is at a pc of `H`; every plain store is to one; `H` holds no
`switch`; and a non-draining instruction at a pc of `H` falls or
jumps only to a pc of `H`. `Exclusive` is `lock_exclusive`.

What is proved, for every TSO-reachable state `T` of any number of
CPUs:

* `tree_tso`: `T.view`, the state with every store buffer drained, is
  reachable under SC, so every theorem of proc_tree_thm.lean
  transfers to it; the pcs and locals are `T`'s own. Every buffer
  holds only stores to the words under the lock.
* `lock_exclusive_tso`, `tree_buffers_tso`: no two CPUs of `T` are
  inside a section, and a CPU outside every section has nothing
  pending.
* `tree_ok_tso`, `parentage_tso`, `group_threads_tso`,
  `hand_exclusive_tso`: the theorems of the drained state; with no
  CPU inside a section the drained memory is the memory (`tree_mem`).

What it does not cover: as proc/proc_table_tso.lean's. One thread per
CPU and no preemption inside a section are the model's; the callers'
proc_lock is an adaptive lock, whose holder may be preempted and
resumed on another CPU, a switch not modelled here. The read of a
thread record's group outside the lock (the take-up) is of a word
written by a locked instruction, so it reads memory, not a buffer.
Only x86-TSO.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Tree
open Model

variable {n : Nat}

/-- The nine sections, each through its release. -/
def H (pc : Nat) : Bool := decide (secPc pc)

set_option maxRecDepth 100000 in
theorem discipline : Discipline prog (fun pc => H pc = true) (fun x => lockWord x = true) :=
  Discipline.of_check (by rw [prog_eq]; decide +kernel)

/-- No two CPUs of an SC-reachable state are at pcs of `H`. -/
theorem exclusive : Exclusive prog (fun pc => H pc = true) n := by
  intro s hs i j hij hi hj
  simp only [H, decide_eq_true_eq] at hi hj
  exact lock_exclusive hs hij hi hj

/-- Every TSO-reachable state has an SC-reachable view; no store is
buffered outside a section, and none to any other word. -/
theorem tree_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.view ∧ BufOK (fun pc => H pc = true) (fun x => lockWord x = true) T :=
  drf_tso discipline exclusive h

/-- The lock's mutual exclusion under TSO. -/
theorem lock_exclusive_tso {T : SysT n} (h : ReachT prog (initT n) T) {i j : Fin n} (hij : i ≠ j)
    (hi : secPc (T.cpu i).pc) (hj : secPc (T.cpu j).pc) : False :=
  lock_exclusive (tree_tso h).1 hij hi hj

/-- A CPU outside every section has nothing pending. -/
theorem tree_buffers_tso {T : SysT n} (h : ReachT prog (initT n) T) (j : Fin n)
    (hj : ¬ secPc (T.cpu j).pc) : T.buf j = [] :=
  (tree_tso h).2.empty j (by simpa [H] using hj)

/-- The tree of the drained memory is in order, under TSO. -/
theorem tree_ok_tso {T : SysT n} (h : ReachT prog (initT n) T)
    (hq : ∀ k, ¬ secPc (T.cpu k).pc) : Stable T.view.g (views T.view) :=
  tree_ok (tree_tso h).1 hq

theorem parentage_tso {T : SysT n} (h : ReachT prog (initT n) T)
    (hq : ∀ k, ¬ secPc (T.cpu k).pc) :
    ∃ L, Chain (Table.Nal T.view.g) (T.view.g "all" 0) L ∧
      (∀ c, c ∈ L → T.view.g "par" c ≠ 0 → T.view.g "par" c ∈ L ∧
        T.view.g "st" (T.view.g "par" c) = 1 ∧
        T.view.g "pid" (T.view.g "par" c) < T.view.g "pid" c) ∧
      (∀ z, z ∈ L → T.view.g "st" z = 2 → T.view.g "par" z ≠ 0) ∧
      (∀ p, p ∈ L → ∃ K, Chain (Lnk T.view.g "sib") (T.view.g "kids" p) K ∧ K.Nodup ∧
        ∀ c, c ∈ K ↔ (c ∈ L ∧ T.view.g "par" c = p)) :=
  parentage (tree_tso h).1 hq

theorem group_threads_tso {T : SysT n} (h : ReachT prog (initT n) T)
    (hq : ∀ k, ¬ secPc (T.cpu k).pc) :
    ∃ L, Chain (Table.Nal T.view.g) (T.view.g "all" 0) L ∧
      ∀ p, p ∈ L →
        (∃ M, Chain (Lnk T.view.g "gnext") (T.view.g "thr" p) M ∧ M.Nodup ∧
          (∀ m, m ∈ M ↔ (Alive T.view.g (views T.view) m ∧ T.view.g "tgrp" m = p)) ∧
          T.view.g "nthr" p = M.length + owing (views T.view) p) ∧
        (T.view.g "st" p = 1 ↔ T.view.g "nthr" p ≠ 0) :=
  group_threads (tree_tso h).1 hq

theorem hand_exclusive_tso {T : SysT n} (h : ReachT prog (initT n) T)
    (hq : ∀ k, ¬ secPc (T.cpu k).pc) :
    ∃ L, Chain (Table.Nal T.view.g) (T.view.g "all" 0) L ∧
      (∀ c, (view (T.view.cpu c)).hand ≠ 0 →
        (view (T.view.cpu c)).hand ∉ L ∧ T.view.g "used" (view (T.view.cpu c)).hand = 1) ∧
      ∀ c c', (view (T.view.cpu c)).hand = (view (T.view.cpu c')).hand →
        (view (T.view.cpu c)).hand ≠ 0 → c = c' :=
  hand_exclusive (tree_tso h).1 hq

/-- With no CPU inside a section nothing is pending anywhere, and the
drained memory is the memory. -/
theorem tree_mem {T : SysT n} (h : ReachT prog (initT n) T)
    (hq : ∀ k, ¬ secPc (T.cpu k).pc) : T.view = T.toSC :=
  view_eq_toSC fun j => tree_buffers_tso h j (hq j)

/-- info: 'Proc.Tree.tree_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tree_tso

/-- info: 'Proc.Tree.tree_ok_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tree_ok_tso

end Proc.Tree
