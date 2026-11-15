-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.kva_region_step
import model.DRF

/-!
# vm/kva_region_tso.lean

The region allocator's program under x86-TSO (PLAN.md, "Memory
model"; model/DRF.lean). vm/kva_region_step.lean proves its theorems
under the sequentially consistent semantics; the lists' heads, the
records' three words and the count are plain stores under the core
lock. This module applies `drf_tso` to the program, which is the one
the C has: the lock is concurrency/corelock.lean's body inlined, its
two words written by fetch-adds only.

The pc set `H` is the three sections, each from the first instruction
after the acquire's spin to the release's fetch-add, inclusive:
donate's (12 to 15), alloc's (37 to 67) and free's (88 to 148). The
protected words are the six the sections touch: `head`, `pool`,
`nfree`, `next`, `base` and `np`. Both are checked by `decide` on the
program text (`discipline`): every access to a protected word is at a
pc of `H`; every plain store is to one; `H` holds no `switch`; and a
non-draining instruction at a pc of `H` falls or jumps only to a pc
of `H`, so `H` is left only by a release's fetch-add, which drains
the buffer. `Exclusive` is `lock_exclusive`.

What is proved, for every TSO-reachable state `T` of any number of
CPUs:

* `region_tso`: `T.view`, the state with every store buffer drained,
  is reachable under SC, so every theorem of vm/kva_region_step.lean
  transfers to it; the pcs and locals are `T`'s own. Every buffer
  holds only stores to the six words.
* `lock_exclusive_tso`, `region_buffers_tso`: no two CPUs of `T` are
  inside a section, and a CPU outside every section has nothing
  pending: a run `kva_alloc` has returned is in memory as taken, and
  a run `kva_free` has returned from is in memory as free.
* `runs_disjoint_tso`, `run_in_area_tso`, `bad_dead_tso`: the
  theorems about pcs and locals, of `T` itself.
* `extents_merged_tso`: the free list of the drained memory. With no
  CPU inside a section every buffer is empty, so the drained memory
  is `T`'s memory (`extents_merged_mem`).

What it does not cover. The section bound is a count of SC steps; a
TSO run's flushes are not counted. One thread per CPU, no interrupt
or preemption inside a section (the lock disables preemption; a stub
takes no lock), and the C compiler, which may reorder the plain
assignments within a section: no other CPU sees that, by data-race
freedom, but it is a C argument. Only x86-TSO.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.KvaRegion
open Model

variable {n : Nat}

/-- The three sections, each through its release. -/
def H (pc : Nat) : Bool :=
  decide ((12 ≤ pc ∧ pc ≤ 15) ∨ (37 ≤ pc ∧ pc ≤ 67) ∨ (88 ≤ pc ∧ pc ≤ 148))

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
theorem region_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    Reach prog (init n) T.view ∧ BufOK (fun pc => H pc = true) (fun x => regName x = true) T :=
  drf_tso discipline exclusive h

/-- The lock's mutual exclusion under TSO. -/
theorem lock_exclusive_tso {T : SysT n} (h : ReachT prog (initT n) T) {i j : Fin n} (hij : i ≠ j) :
    ¬ (inCrit (T.cpu i).pc ∧ inCrit (T.cpu j).pc) :=
  lock_exclusive (region_tso h).1 hij

/-- A CPU outside every section has nothing pending. -/
theorem region_buffers_tso {T : SysT n} (h : ReachT prog (initT n) T) (j : Fin n)
    (hj : ¬ inCrit (T.cpu j).pc) : T.buf j = [] :=
  (region_tso h).2.empty j (by simpa [H, inCrit] using hj)

/-- No two outstanding runs overlap, under TSO. -/
theorem runs_disjoint_tso {T : SysT n} (h : ReachT prog (initT n) T) {c c' : Fin n} (hcc : c ≠ c')
    {r r' : Nat × Nat} (hr : Outstanding T.view c r) (hr' : Outstanding T.view c' r') : Dj r r' :=
  runs_disjoint (region_tso h).1 hcc hr hr'

/-- An outstanding run is a run of the area, under TSO. -/
theorem run_in_area_tso {T : SysT n} (h : ReachT prog (initT n) T) {c : Fin n} {r : Nat × Nat}
    (hr : Outstanding T.view c r) : RunOK r :=
  run_in_area (region_tso h).1 hr

/-- The four bad paths are dead under TSO. -/
theorem bad_dead_tso {T : SysT n} (h : ReachT prog (initT n) T) (k : Fin n) :
    (T.cpu k).pc ≠ 28 ∧ (T.cpu k).pc ≠ 72 ∧ (T.cpu k).pc ≠ 78 ∧ (T.cpu k).pc ≠ 106 ∧
    (T.cpu k).pc ≠ 113 :=
  bad_dead (region_tso h).1 k

/-- The free extents of the drained memory are sorted runs of the
area, no two adjacent, and meet no outstanding run. -/
theorem extents_merged_tso {T : SysT n} (h : ReachT prog (initT n) T)
    (hq : ∀ k, ¬ critBody (T.cpu k).pc) :
    ∃ L, Chain (Nxt T.view.g) (T.view.g "head" 0) L ∧ L.length ≤ 2098 ∧
      (∀ e, e ∈ L → RunOK (ivOf T.view.g e)) ∧ (imap T.view.g L).Pairwise Below ∧
      ∀ c r, Outstanding T.view c r → ∀ e, e ∈ L → Dj r (ivOf T.view.g e) :=
  extents_merged (region_tso h).1 hq

/-- With no CPU inside a section nothing is pending anywhere, and the
drained memory is the memory. -/
theorem extents_merged_mem {T : SysT n} (h : ReachT prog (initT n) T)
    (hq : ∀ k, ¬ inCrit (T.cpu k).pc) : T.view = T.toSC :=
  view_eq_toSC fun j => region_buffers_tso h j (hq j)

/-- info: 'VM.KvaRegion.region_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms region_tso

/-- info: 'VM.KvaRegion.runs_disjoint_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runs_disjoint_tso

/-- info: 'VM.KvaRegion.extents_merged_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extents_merged_tso

end VM.KvaRegion
