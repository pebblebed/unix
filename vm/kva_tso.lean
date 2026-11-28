-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.kva_c
import model.DRF

/-!
# vm/kva_tso.lean

The kernel virtual area's program under x86-TSO (PLAN.md, "Memory
model"; model/DRF.lean). vm/kva.lean proves its theorems under the
sequentially consistent semantics; its entries, record and links are
plain stores under the area's lock. This module applies `drf_tso`
to the concrete program `progC`, the one the C has (the adaptive
lock's real body inlined), so that what is proved under SC of the
program holds of every state the program reaches under TSO, up to the
store buffers.

The pc set `H` is the lock's critical section as the pc map `rmap.φ`
of vm/kva.lean sees it: the concrete pcs that map to the abstract
pcs 21 to 28 (the map's entry, store and release) and 49 to 69 (the
batch, through the release), which is every pc from the first
instruction after the acquire's success to the release's
read-modify-write, inclusive. The protected words are the ones the
module stores plainly: `pte`, `opframe`, `opn` and `next`. Both are
checked by `decide` on the program text (`discipline`), which says:
every access to a protected word is at a pc of `H`; every plain store
is to one; `H` holds no `switch`; and a non-draining instruction at a
pc of `H` falls or jumps only to a pc of `H`, so `H` is left only by
the release's read-modify-write, which drains the buffer.

`Exclusive` is the area lock's mutual exclusion, read off the SC
invariant of the program with the lock's specification inlined
(`Inv.mutex`) through the refinement of model/Refine.lean: a concrete
CPU at a pc of `H` is, in the abstract state it projects to, at an
abstract pc of the section, where the lock's owner word names it.

What is proved, for every TSO-reachable state `T` of any number of
CPUs (`kva_tso`, `kva_mutex_tso`, `kva_buffers_tso`, `unmap_clean_tso`):

* `T.view`, the state with every store buffer drained, is reachable
  under SC, so every theorem of vm/kva.lean about pcs, locals and
  memory transfers to it; the pcs and locals are `T`'s own.
* No two CPUs of `T` are at pcs of `H`; every buffer is empty at a CPU
  outside `H`, so a CPU that has released the lock has nothing pending,
  and every buffered store is to one of the four words.
* `unmap_clean_c` holds of `T.view`: a CPU about to return from
  `kva_unmap_run` finds each frame of its run in no TLB and in no table
  of the machine of vm/tlb.lean that `T.view` abstracts to, and the
  chain is the run.

What it does not cover, and why it stays owed.

* The page walker. `pte` is read by the hardware, not by the program:
  the walker reads `T.g`, memory with the buffers undrained, and the
  `Abs` of vm/kva.lean reads `T.view`. The two differ by the stores a
  CPU in the section has not yet drained, and the theorem says nothing
  of what a fill from `T.g` can see in that window. The one ordering
  the protocol needs of it, every clear of the batch before the
  cross-call's flush, is the `fence` at pc 156 of `progC` (abstract
  65), which `drf_tso` sees as a draining instruction and the machine
  of vm/tlb.lean models as the join and `snapshot`; to make the walker
  a participant of the TSO machine, reading `T.g` and filling the
  cache from it, is the TLB-side TSO form PLAN.md owes. (What the
  theorem does give is that `T.g` and `T.view` differ only at the four
  words, and only by the stores of CPUs inside `H`.)
* `next`. The model writes a frame's link only in the batch, under the
  lock; the frame allocator's own use of `vnext` is outside this
  program, and a write to it outside the lock would fail the
  discipline's `access`.
* One lock, one pc set, no unlocked read: a read of a protected word
  outside `H` (an optimistic lookup of `pte`) is excluded.
* The compiler: the C is emitted with plain assignments for these
  words and may reorder them within the section; no other CPU sees
  that, by data-race freedom, but it is a C argument.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Kva
open Model

variable {n : Nat}

/-- The critical section of `progC`: the pcs whose abstract image is the
map's section (abstract pcs 21 to 28) or the batch's (49 to 69). -/
def Hc (pc : Nat) : Bool :=
  decide ((21 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 28) ∨ (49 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 69))

/-- The words the module stores plainly. -/
def protW (x : String) : Bool :=
  x == "pte" || x == "opframe" || x == "opn" || x == "next"

set_option maxRecDepth 100000 in
theorem discipline : Discipline progC (fun pc => Hc pc = true) (fun x => protW x = true) :=
  Discipline.of_check (by decide)

/-- No two CPUs of a reachable state are at pcs of `Hc`: the lock's
mutual exclusion, through the refinement. -/
theorem exclusive : Exclusive progC (fun pc => Hc pc = true) n := by
  intro s hr i j hij hi hj
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  have hI := inv_reach hr'
  have hh : ∀ c : Fin n, Hc (s.cpu c).pc = true → holdsL (s'.cpu c) := by
    intro c hc
    have hpc := refines_pc rmap he c
    simp only [Hc, decide_eq_true_eq] at hc
    unfold holdsL
    rw [← hpc]
    omega
  exact hij (hI.mutex i j (hh i hi) (hh j hj))

/-- Every TSO-reachable state has an SC-reachable view; no store is
buffered outside the section, and none to any other word. -/
theorem kva_tso {T : SysT n} (h : ReachT progC (initT n) T) :
    Model.Reach progC (init n) T.view ∧ BufOK (fun pc => Hc pc = true) (fun x => protW x = true) T :=
  drf_tso discipline exclusive h

/-- The area lock's mutual exclusion under TSO. -/
theorem kva_mutex_tso {T : SysT n} (h : ReachT progC (initT n) T) (i j : Fin n) (hij : i ≠ j) :
    ¬ (Hc (T.cpu i).pc = true ∧ Hc (T.cpu j).pc = true) := by
  have := exclusive T.view (kva_tso h).1 i j hij
  exact fun ⟨h1, h2⟩ => this h1 h2

/-- A CPU outside the section has nothing pending: after the release,
and before the acquire, a CPU's stores are in memory. -/
theorem kva_buffers_tso {T : SysT n} (h : ReachT progC (initT n) T) (j : Fin n)
    (hj : Hc (T.cpu j).pc = false) : T.buf j = [] :=
  (kva_tso h).2.empty j (by simpa using hj)

/-- Every SC-reachable state of `progC` has a trace of the TLB machine
alongside. -/
theorem reach_creachC {s : Sys n} (h : Model.Reach progC (init n) s) : ∃ st, CReachC s st := by
  induction h with
  | refl => exact ⟨_, CReachC.start⟩
  | next k v _ ih =>
    obtain ⟨st, hst⟩ := ih
    exact creachC_sim hst k v

/-- `unmap_clean_c` under TSO, of the drained state: a CPU about to
return from `kva_unmap_run` (its pc's image is abstract 70) finds each frame of its run in no TLB and
in no table of the machine the drained memory abstracts to, and the
chain from `head` through the links is the run. -/
theorem unmap_clean_tso {T : SysT n} (h : ReachT progC (initT n) T) (k : Fin n)
    (hp : rmap.φ (T.cpu k).pc = 70) :
    ∃ st : VM.St KPage Unit (Fin n), CReachC T.view st ∧
      (∀ j, j < (T.cpu k).l "n" →
        (∀ c p, ¬ st.tlb c p (.frame ((T.cpu k).l "va" + j))) ∧
        (∀ P i, st.mem P i ≠ some (.frame ((T.cpu k).l "va" + j)))) ∧
      chainOf T.view.g ((T.cpu k).l "head") ((T.cpu k).l "n") = runDown (T.cpu k).id ((T.cpu k).l "n") := by
  obtain ⟨st, hst⟩ := reach_creachC (kva_tso h).1
  exact ⟨st, hst, unmap_clean_c hst k hp⟩

/-- info: 'VM.Kva.kva_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kva_tso

/-- info: 'VM.Kva.unmap_clean_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean_tso

end VM.Kva
