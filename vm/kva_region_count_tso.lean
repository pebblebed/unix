-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.kva_region_count
import vm.kva_region_tso

/-!
# vm/kva_region_count_tso.lean

The region allocator's count of free pages under x86-TSO.

vm/kva_region_count.lean proves the count over `CReach`, the model's
runs in which no CPU steps from the pool-empty primitive (pc 135,
which does not return in the C). vm/kva_region_tso.lean gives a TSO
state's drained view as `Reach`-able, by `drf_tso`, which forgets the
run. The run is not lost, though: under the lock's discipline a TSO
step is the SC step of the view (model/DRF.lean, `stepT_view`) and a
flush leaves the view where it was (`flushT_view`), and the view has
the TSO state's own pcs. So a TSO run in which no CPU steps from pc
135 (`CReachT`) has a view that is `CReach`-able (`creach_view`): the
same steps by the same CPUs, the flushes dropped.

What is proved, of every `CReachT` state `T`, for any number of CPUs:

* `count_is_sum_tso`: with no CPU inside a section's body, `nfree` in
  the drained memory is the sum of the free extents' pages;
  `count_is_sum_mem`: with no CPU inside a section at all, the same of
  memory itself, every buffer being empty.
* `count_in_section_tso`: a CPU inside a body, run alone on the
  drained memory, reaches its release with the count right, or stops
  at pc 135.
* `count_no_wrap_tso`: at alloc's subtraction `npages <= fp`, of `T`'s
  own locals.

`count_in_section` is left in its form, a run to the release, and not
restated as a difference by pc. The run form is what crosses to TSO
for nothing here: it speaks of memory and one CPU, and the drained
view supplies both. A difference by pc would be a table over the
three sections' pcs of what the view's `nfree` is short or over by,
which the SC proof was arranged to avoid, and no client reads the
count from inside a section.

Assumptions: those of vm/kva_region_tso.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.KvaRegion
open Model

variable {n : Nat}

/-- The TSO runs of the C: no CPU steps from the pool-empty
primitive. -/
inductive CReachT : SysT n → Prop
  | refl : CReachT (initT n)
  | exec {T : SysT n} (i : Fin n) (v : Nat) :
      CReachT T → (T.cpu i).pc ≠ BAD_POOL → CReachT (stepT prog T i v)
  | flush {T : SysT n} (i : Fin n) : CReachT T → CReachT (flushT T i)

theorem CReachT.reachT {T : SysT n} (h : CReachT T) : ReachT prog (initT n) T := by
  induction h with
  | refl => exact .refl
  | exec i v _ _ ih => exact .exec i v ih
  | flush i _ ih => exact .flush i ih

/-- The drained view of a TSO run of the C is a run of the C: each
instruction is the SC step of the view, each flush none. -/
theorem creach_view {T : SysT n} (h : CReachT T) :
    CReach T.view ∧ BufOK (fun pc => H pc = true) (fun x => regName x = true) T := by
  induction h with
  | refl =>
    refine ⟨?_, ⟨fun _ _ => rfl, fun _ _ he => by cases he⟩⟩
    have : (initT n).view = init n := by
      simp only [SysT.view, initT, init]
      rw [drainAll_nil _ _ (fun _ => rfl)]
    rw [this]; exact CReach.refl
  | @exec T' i v _ hne ih =>
    obtain ⟨hr, hb⟩ := ih
    have hx' : H (T'.cpu i).pc = true → ∀ j, j ≠ i → ¬ H (T'.cpu j).pc = true :=
      fun hH j hj => exclusive _ hr.reach i j (Ne.symm hj) hH
    obtain ⟨he, hb'⟩ := stepT_view discipline T' i v hb hx'
    exact ⟨by rw [he]; exact CReach.next i v hr hne, hb'⟩
  | @flush T' i _ ih =>
    obtain ⟨hr, hb⟩ := ih
    have hx' : H (T'.cpu i).pc = true → ∀ j, j ≠ i → ¬ H (T'.cpu j).pc = true :=
      fun hH j hj => exclusive _ hr.reach i j (Ne.symm hj) hH
    obtain ⟨he, hb'⟩ := flushT_view hb hx'
    exact ⟨by rw [he]; exact hr, hb'⟩

/-- With no CPU inside a section's body, `nfree` in the drained memory
is the sum of the pages of the free extents. -/
theorem count_is_sum_tso {T : SysT n} (h : CReachT T) (hq : ∀ k, ¬ critBody (T.cpu k).pc) :
    ∃ L, Chain (Nxt T.view.g) (T.view.g "head" 0) L ∧ T.view.g "nfree" 0 = npSum T.view.g L ∧
      ∀ L', Chain (Nxt T.view.g) (T.view.g "head" 0) L' → L' = L :=
  count_is_sum (creach_view h).1 hq

/-- With no CPU inside a section, every buffer is empty and the count
in memory itself is the sum of the pages of the free extents. -/
theorem count_is_sum_mem {T : SysT n} (h : CReachT T) (hq : ∀ k, ¬ inCrit (T.cpu k).pc)
    (hb : ∀ k, ¬ critBody (T.cpu k).pc) :
    ∃ L, Chain (Nxt T.toSC.g) (T.g "head" 0) L ∧ T.g "nfree" 0 = npSum T.g L := by
  have he : T.view = T.toSC :=
    view_eq_toSC (fun j => region_buffers_tso h.reachT j (hq j))
  obtain ⟨L, hL, hc, -⟩ := count_is_sum_tso h hb
  rw [he] at hL hc
  exact ⟨L, hL, hc⟩

/-- Inside a section's body: run alone on the drained memory, the CPU
reaches its release with the count right, or stops at the pool-empty
primitive. -/
theorem count_in_section_tso {T : SysT n} (h : CReachT T) {k : Fin n}
    (hb : critBody (T.cpu k).pc) : ∃ m, WpA NW m T.view.g (T.cpu k) Done :=
  count_in_section (creach_view h).1 hb

/-- At alloc's subtraction `npages ≤ fp`, of the TSO state's own
locals: the C's 64-bit subtraction does not wrap. -/
theorem count_no_wrap_tso {T : SysT n} (h : CReachT T) {k : Fin n} (hp : (T.cpu k).pc = 65) :
    (T.cpu k).l "npages" ≤ (T.cpu k).l "fp" :=
  (count_no_wrap (creach_view h).1 (k := k) hp).2

/-- info: 'VM.KvaRegion.count_is_sum_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_is_sum_tso

/-- info: 'VM.KvaRegion.count_no_wrap_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_no_wrap_tso

end VM.KvaRegion
