-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.slot_arena_step
import model.DRF

/-!
# vm/slot_arena_tso.lean

The slot arena's program under x86-TSO (PLAN.md, "Memory model";
model/DRF.lean), vm/kva_region_tso.lean's shape. vm/slot_arena_step.lean
proves its theorems under the sequentially consistent semantics; the
list's head, its links and its marks are plain stores under the core
lock. This module applies `drf_tso` to the program, which is the one
the C has: the lock is concurrency/corelock.lean's body inlined, its
two words written by fetch-adds only.

The pc set `H` is the three sections, each from the first instruction
after the acquire's spin to the release's fetch-add, inclusive: the
fill's free (20 to 31), the alloc (42 to 48) and the user's free (61
to 72). The protected words are the three the sections touch:
`sa_head`, `sa_next` and `sa_in`. Both are checked on the program
text (`discipline`): every access to a protected word is at a pc of
`H`; every plain store is to one; `H` holds no `switch`; and a
non-draining instruction at a pc of `H` falls or jumps only to a pc
of `H`, so `H` is left only by a release's fetch-add, which drains
the buffer. The fill's `given` is a ghost written by a
compare-and-swap, not protected. The check reads the instructions'
words and targets and none of the instance's values, so it holds of
every instance; it is `rfl`, `decide` refusing a statement with the
instance free. `Exclusive` is `lock_exclusive`.

What is proved, for every TSO-reachable state `T` of any number of
CPUs and every instance:

* `arena_tso`: `T.view`, the state with every store buffer drained,
  is reachable under SC, so every theorem of vm/slot_arena_step.lean
  transfers to it; the pcs and locals are `T`'s own. Every buffer
  holds only stores to the three words.
* `lock_exclusive_tso`, `arena_buffers_tso`: no two CPUs of `T` are
  inside a section, and a CPU outside every section has nothing
  pending: a slot slot_arena_alloc has returned is in memory as
  taken, and one slot_arena_free has returned from is in memory as
  free.
* `slot_once_tso`, `bad_dead_tso`, `va_apart_tso`: the theorems about
  pcs and locals, of `T` itself.
* `arena_ok_tso`: the list of the drained memory; with no CPU inside
  a section it is `T`'s memory (`arena_mem`).

What it does not cover. The section bound is a count of SC steps; a
TSO run's flushes are not counted. One thread per CPU, no interrupt
or preemption inside a section (the lock disables preemption; a stub
takes no lock), and the C compiler, which may reorder the plain
assignments within a section: no other CPU sees that, by data-race
freedom, but it is a C argument. Only x86-TSO.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.SlotArena
open Model

variable {n : Nat} {A : Arena}

/-- The three sections, each through its release. -/
def H (pc : Nat) : Bool :=
  decide ((20 ≤ pc ∧ pc ≤ 31) ∨ (42 ≤ pc ∧ pc ≤ 48) ∨ (61 ≤ pc ∧ pc ≤ 72))

theorem discipline_check (A : Arena) : disciplineCheck (prog A) H regName = true := by
  rw [prog_eq]; rfl

theorem discipline (A : Arena) :
    Discipline (prog A) (fun pc => H pc = true) (fun x => regName x = true) :=
  Discipline.of_check (discipline_check A)

/-- No two CPUs of an SC-reachable state are at pcs of `H`. -/
theorem exclusive : Exclusive (prog A) (fun pc => H pc = true) n := by
  intro s hs i j hij hi hj
  simp only [H, decide_eq_true_eq] at hi hj
  exact lock_exclusive hs hij ⟨hi, hj⟩

/-- Every TSO-reachable state has an SC-reachable view; no store is
buffered outside a section, and none to any other word. -/
theorem arena_tso {T : SysT n} (h : ReachT (prog A) (initT n) T) :
    Reach (prog A) (init n) T.view ∧ BufOK (fun pc => H pc = true) (fun x => regName x = true) T :=
  drf_tso (discipline A) exclusive h

/-- The lock's mutual exclusion under TSO. -/
theorem lock_exclusive_tso {T : SysT n} (h : ReachT (prog A) (initT n) T) {i j : Fin n}
    (hij : i ≠ j) : ¬ (inCrit (T.cpu i).pc ∧ inCrit (T.cpu j).pc) :=
  lock_exclusive (arena_tso h).1 hij

/-- A CPU outside every section has nothing pending. -/
theorem arena_buffers_tso {T : SysT n} (h : ReachT (prog A) (initT n) T) (j : Fin n)
    (hj : ¬ inCrit (T.cpu j).pc) : T.buf j = [] :=
  (arena_tso h).2.empty j (by simpa [H, inCrit] using hj)

/-- A slot is out at most once, under TSO. -/
theorem slot_once_tso {T : SysT n} (h : ReachT (prog A) (initT n) T) {c c' : Fin n}
    (hcc : c ≠ c') {i i' : Nat} (ht : Handed (T.cpu c) i) (ht' : Handed (T.cpu c') i') : i ≠ i' :=
  slot_once (s := T.view) (arena_tso h).1 hcc ht ht'

/-- The bad path is dead under TSO. -/
theorem bad_dead_tso {T : SysT n} (h : ReachT (prog A) (initT n) T) (k : Fin n) :
    ¬ badPc (T.cpu k).pc :=
  bad_dead (s := T.view) (arena_tso h).1 k

/-- Two holders' stretches do not meet, under TSO. -/
theorem va_apart_tso {T : SysT n} (h : ReachT (prog A) (initT n) T) {c c' : Fin n}
    (hcc : c ≠ c') (hp : 53 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 60)
    (hp' : 53 ≤ (T.cpu c').pc ∧ (T.cpu c').pc ≤ 60) :
    (T.cpu c).l "va" + A.size ≤ (T.cpu c').l "va" ∨
      (T.cpu c').l "va" + A.size ≤ (T.cpu c).l "va" :=
  (va_apart (s := T.view) (arena_tso h).1 hcc hp hp').2.2

/-- The list of the drained memory holds exactly the free slots. -/
theorem arena_ok_tso {T : SysT n} (h : ReachT (prog A) (initT n) T)
    (hq : ∀ k, ¬ critBody (T.cpu k).pc) :
    ∃ L : List Nat, Chain (Nxt T.view.g) (T.view.g "sa_head" 0) L ∧ L.Nodup ∧
      (∀ i, i ∈ L → 1 ≤ i ∧ i ≤ A.count) ∧
      (∀ i, 1 ≤ i → i ≤ A.count →
        (T.view.g "sa_in" i = 1 ↔ i ∈ L) ∧ (T.view.g "sa_in" i = 0 ↔ i ∉ L)) ∧
      (∀ c i, Handed (T.cpu c) i → i ∉ L) ∧
      (∀ i, 1 ≤ i → i ≤ A.count → T.view.g "given" i = 1 → i ∉ L → ∃ c, Handed (T.cpu c) i) :=
  arena_ok (s := T.view) (arena_tso h).1 hq

/-- With no CPU inside a section nothing is pending anywhere, and the
drained memory is the memory. -/
theorem arena_mem {T : SysT n} (h : ReachT (prog A) (initT n) T)
    (hq : ∀ k, ¬ inCrit (T.cpu k).pc) : T.view = T.toSC :=
  view_eq_toSC fun j => arena_buffers_tso h j (hq j)

/-- info: 'VM.SlotArena.arena_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arena_tso

/-- info: 'VM.SlotArena.slot_once_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slot_once_tso

/-- info: 'VM.SlotArena.arena_ok_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arena_ok_tso

end VM.SlotArena
