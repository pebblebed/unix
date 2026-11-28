-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.kva_tso
import model.Switch

/-!
# vm/kva_walk_tso.lean

The page walker as a participant of x86-TSO, for the kernel virtual
area (PLAN.md, item 9 and the proof backlog: "the walker's reads of
the entry as a TSO participant").

vm/kva_tso.lean gives every state the program reaches under x86-TSO
an SC-reachable *drained* view, and says of itself what that leaves
owed: the hardware reads `pte` from memory, with the buffers as they
are, not from the view, and nothing was said of what a fill sees
while a CPU in the section has stores pending.

The answer is the other state the tree's theorems give: the lagging
one (model/Lag.lean, `lag_tso`; here model/Switch.lean's, which is the
same for a program with no context switch and says how the lagging
state moves). Its memory is the machine's memory itself, and a CPU
with stores pending has not, in it, executed the oldest. vm/kva.lean
proves every SC step of the program a run of vm/tlb.lean's machine.
So:

* a table write is the machine's `map` or `unmap` when its store
  leaves the buffer, not when the instruction executes;
* a fill that reads memory reads the machine's tables, and is the
  machine's `fill`;
* the fence before the cross-call (abstract pc 65) is what puts every clear of
  the batch in memory, and so in the machine, before the snapshot and
  the flushes, which the program executes with nothing pending
  (`sync`): they act on the machine in the step that executes them.

## What is proved

`TReach T s st`: the program on x86-TSO (`T`: model/TSO.lean's
`stepT` and `flushT`), its lagging SC state `s`, and vm/tlb.lean's
machine `st`, with the hardware's fills and evictions interleaved at
any time. A fill is of what is derivable in `st`, whose tables are
memory itself:

* `treach_inv`: along every such trace the machine's invariant holds,
  and `walk_mem`: its table is `T.g`, the buffers undrained.
* `treach_step`, `treach_flush`: the trace is never stuck: every
  instruction and every flush has its run of the machine.
* `sync`: a CPU outside the windows (`Ww`) is not lagging; the
  snapshot and the cross-call's flushes (abstract 66, 67) are outside
  them.
* `unmap_clean_walk`: when `kva_unmap_run` is about to return (its
  pc's image is abstract 70), each frame of the run is in no TLB and in no table, the table
  being memory itself; and the chain is the run. This is
  `unmap_clean_c` with the walker reading what the hardware reads.

## What is assumed of the hardware

Listed in arch/x86_64/INVARIANTS.md, "Page walks and the store
buffer", each marked as checked or not:

* a walk reads entries from memory or from its CPU's caches, never
  from another CPU's store buffer;
* a walk does not read its own CPU's store buffer either. The model
  fills from memory alone. For a clear this is the adverse case (the
  walker sees the entry longer); for a new mapping it means the
  mapping CPU's own walk may miss it until the store drains, which is
  a spurious fault, not a stale translation. A processor whose walker
  did forward from the buffer could cache a mapping before its store
  is in memory, which this trace has no step for;
* the walker writes nothing the model reads: its accessed and dirty
  updates do not change an entry's frame or presence, and are not made
  to an entry that a concurrent clear has emptied. The model's entry
  word is the frame alone (vm/kva.lean, `memOf`), so there is no
  place in these theorems for that to appear as a hypothesis: it is
  the absence of a hardware step that writes `pte`.

## What it does not cover

* The address-space program (vm/space.lean): vm/space_walk_tso.lean
  has it in the same form.
* The map's own CPU, as above.
* What vm/kva_tso.lean lists: one lock, the frame allocator's use of
  `next`, the compiler.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Kva
open Model

variable {n : Nat}

/-! ## The windows -/

/-- The windows: from a plain store to the next draining instruction.
Said through the pc map, as vm/kva_tso.lean's `Hc` is: the pcs whose
image is the map's store to its release (abstract 27, 28); the
batch's stores round its loop to the fence (51 to 65); the record's
clear to the release (68, 69). The snapshot and the cross-call (66,
67) are outside. -/
def Ww (pc : Nat) : Bool :=
  decide ((27 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 28) ∨ (51 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 65) ∨ rmap.φ pc = 68 ∨
    rmap.φ pc = 69)

set_option maxRecDepth 100000 in
theorem windows_check : Switch.windowsCheck progC Ww = true := by decide

theorem windows : Switch.Windows progC (fun pc => Ww pc = true) :=
  Switch.Windows.of_check windows_check

set_option maxRecDepth 100000 in
theorem no_ctx_check : Switch.noCtxCheck progC = true := by decide

theorem no_ctx : Switch.noCtx progC := Switch.noCtx.of_check no_ctx_check

/-- A window is inside the lock's section. -/
theorem ww_hc {pc : Nat} (h : Ww pc = true) : Hc pc = true := by
  simp only [Ww, Hc, decide_eq_true_eq] at h ⊢
  omega

/-- Every plain load in a window is of a protected word. -/
def loadCheck : Bool :=
  (List.range progC.length).all fun pc =>
    match progC[pc]? with
    | some (.load _ r) => !Ww pc || protW r.name
    | _ => true

set_option maxRecDepth 100000 in
theorem load_check : loadCheck = true := by decide

/-- What a CPU in the section may plainly load: the protected words. -/
def Stab (s : Sys n) (j : Fin n) (w : String) (_ : Nat) : Prop :=
  Hc (s.cpu j).pc = true ∧ protW w = true

theorem stable : Switch.Stable (n := n) progC (fun pc => Ww pc = true) Stab (fun _ _ _ => False) :=
  Switch.Stable.of_noCtx no_ctx
    (by
      intro s _ k x r hins hW
      refine ⟨ww_hc hW, ?_⟩
      have hlt : (s.cpu k).pc < progC.length := (List.getElem?_eq_some_iff.1 hins).1
      have := List.all_eq_true.1 load_check _ (List.mem_range.2 hlt)
      simpa [hins, hW] using this)
    (by
      intro s _ k v ins _ hW _ w x hst
      exact ⟨ww_hc hW, hst.2⟩)
    (by
      intro s _ k j v hjk w x hst
      unfold Stab at hst ⊢
      rw [step_cpu_ne (prog := progC) s k j v hjk]
      exact hst)
    (by
      intro s hr i j hij ins r hins hrf hst
      have hi : Hc (s.cpu i).pc = true :=
        discipline.access _ ins r hins (Instr.wref_ref hrf) hst.2
      exact exclusive s hr i j hij hi hst.1)

/-! ## The program, the hardware and the machine -/

/-- The trace: the program on x86-TSO, its lagging SC state, and the
TLB machine. An instruction or a flush moves the lagging state by SC
steps of its CPU and the machine by their runs; the hardware fills
from the machine's tables, which are memory, and evicts. -/
inductive TReach : SysT n → Sys n → St KPage Unit (Fin n) → Prop
  | start : TReach (initT n) (init n) (absOf (init n) (fun _ _ _ _ => False))
  | soft {T : SysT n} {s s' : Sys n} {st st' : St KPage Unit (Fin n)} (k : Fin n) (v : Nat) :
      TReach T s st →
      Switch.LagInv progC (fun pc => Ww pc = true) (Switch.ofT (stepT progC T k v)) s' →
      Switch.StepsBy progC k s s' → VM.Reach st st' → Abs (rmap.absS s') st' →
      TReach (stepT progC T k v) s' st'
  | flush {T : SysT n} {s s' : Sys n} {st st' : St KPage Unit (Fin n)} (k : Fin n) :
      TReach T s st →
      Switch.LagInv progC (fun pc => Ww pc = true) (Switch.ofT (flushT T k)) s' →
      Switch.StepsBy progC k s s' → VM.Reach st st' → Abs (rmap.absS s') st' →
      TReach (flushT T k) s' st'
  | fill {T : SysT n} {s : Sys n} {st : St KPage Unit (Fin n)} (c : Fin n) (p : Path) (x : KPage)
      (w : Perm) (hd : st.derivable c p x) (hw : st.mapsAt x w) (hr : w.r = true) :
      TReach T s st →
      TReach T s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {T : SysT n} {s : Sys n} {st : St KPage Unit (Fin n)} (c : Fin n) (p : Path) (x : KPage)
      (w : Perm) :
      TReach T s st →
      TReach T s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }

/-- Along every trace: `s` is the lagging state of `T`, the machine's
state is `s`'s, and the machine's invariant holds. -/
theorem treach_inv {T : SysT n} {s : Sys n} {st : St KPage Unit (Fin n)} (h : TReach T s st) :
    Switch.LagInv progC (fun pc => Ww pc = true) (Switch.ofT T) s ∧ Abs (rmap.absS s) st ∧
    VM.Inv st := by
  induction h with
  | start =>
    refine ⟨⟨Model.Reach.refl, rfl, rfl, fun _ => Or.inl ⟨rfl, rfl⟩⟩, ?_, abs_init_inv⟩
    rw [absS_init]; exact absOf_abs phaseOf_init _
  | soft k v _ hL _ hre hA ih => exact ⟨hL, hA, VM.inv_reach hre ih.2.2⟩
  | flush k _ hL _ hre hA ih => exact ⟨hL, hA, VM.inv_reach hre ih.2.2⟩
  | fill c p x w hd hw hr _ ih =>
    exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.fill c p x w hd hw hr) ih.2.2⟩
  | evict c p x w _ ih => exact ⟨ih.1, ih.2.1.tlb _, VM.inv_step (VM.Step.evict c p x w) ih.2.2⟩

/-- SC steps of the program have their runs of the machine. -/
theorem run_along {k : Fin n} {s s' : Sys n} (hsb : Switch.StepsBy progC k s s') :
    ∀ {st : St KPage Unit (Fin n)}, Model.Reach progC (init n) s → Abs (rmap.absS s) st →
      ∃ st', VM.Reach st st' ∧ Abs (rmap.absS s') st' := by
  induction hsb with
  | refl s => intro st _ hA; exact ⟨st, VM.Reach.refl, hA⟩
  | @cons s s' v _ ih =>
    intro st hr hA
    obtain ⟨a, hra, he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
    rcases sim_step rmap sim_ok s k v with h1 | h2
    · exact ih (Model.Reach.next k v hr) (by rw [h1]; exact hA)
    · rw [he] at hA
      obtain ⟨st1, hre, hA1⟩ := sim k v (inv_reach hra) (Abs.proj.1 hA)
      have hA1' : Abs (rmap.absS (step progC s k v)) st1 := by
        rw [h2, he, ← projS_step rmap respects_ok]
        exact Abs.proj.2 hA1
      obtain ⟨st', hre', hA'⟩ := ih (Model.Reach.next k v hr) hA1'
      exact ⟨st', reach_trans hre hre', hA'⟩

/-- Every instruction has its run: the trace is never stuck. -/
theorem treach_step {T : SysT n} {s : Sys n} {st : St KPage Unit (Fin n)} (h : TReach T s st)
    (k : Fin n) (v : Nat) : ∃ s' st', TReach (stepT progC T k v) s' st' := by
  obtain ⟨hL, hA, -⟩ := treach_inv h
  obtain ⟨s', hL', hsb⟩ := hL.exec windows stable k v
  rw [Switch.stepF_ofT no_ctx] at hL'
  obtain ⟨st', hre, hA'⟩ := run_along hsb hL.reach hA
  exact ⟨s', st', TReach.soft k v h hL' hsb hre hA'⟩

/-- Every flush has its run. -/
theorem treach_flush {T : SysT n} {s : Sys n} {st : St KPage Unit (Fin n)} (h : TReach T s st)
    (k : Fin n) : ∃ s' st', TReach (flushT T k) s' st' := by
  obtain ⟨hL, hA, -⟩ := treach_inv h
  obtain ⟨s', hL', hsb⟩ := hL.flush stable k
  rw [Switch.flushF_ofT] at hL'
  obtain ⟨st', hre, hA'⟩ := run_along hsb hL.reach hA
  exact ⟨s', st', TReach.flush k h hL' hsb hre hA'⟩

/-- A CPU outside the windows is not lagging: what it executes there,
the snapshot and the cross-call's flushes among it, acts on the machine
in the step that executes it. -/
theorem sync {T : SysT n} {s : Sys n} {st : St KPage Unit (Fin n)} (h : TReach T s st) (k : Fin n)
    (hk : Ww (T.cpu k).pc = false) : s.cpu k = T.cpu k ∧ T.buf k = [] := by
  obtain ⟨hL, -, -⟩ := treach_inv h
  rcases hL.cpu k with ⟨hb, hc⟩ | ⟨-, -, -, hW⟩
  · refine ⟨hc, ?_⟩
    have : Switch.ofBuf (T.buf k) = [] := hb
    cases hbk : T.buf k with
    | nil => rfl
    | cons e t => rw [hbk] at this; simp [Switch.ofBuf] at this
  · have : Ww (T.cpu k).pc = true := hW
    rw [hk] at this; cases this

/-- The snapshot, the cross-call and the return are outside the
windows: a pc whose image is abstract 66, 67 or 70. -/
theorem sync_pcs {pc : Nat} (h : rmap.φ pc = 66 ∨ rmap.φ pc = 67 ∨ rmap.φ pc = 70) : Ww pc = false := by
  simp only [Ww, decide_eq_false_iff_not]
  omega

/-- The machine's table is memory itself, the buffers undrained. -/
theorem walk_mem {T : SysT n} {s : Sys n} {st : St KPage Unit (Fin n)} (h : TReach T s st) (v : Nat) :
    st.mem .ktab v = if T.g "pte" v = 0 then none else some (.frame (T.g "pte" v)) := by
  obtain ⟨hL, hA, -⟩ := treach_inv h
  have hg : (rmap.absS s).g "pte" v = T.g "pte" v := by
    have : s.g = T.g := hL.g
    simp [RMap.absS, RMap.store, rmap, this]
  rw [hA.mem]
  simp only [memOf, hg]

/-- `unmap_clean_c` with the walker reading memory: when
`kva_unmap_run` is about to return (its pc's image is abstract 70),
each frame of its run is
in no CPU's TLB and in no table, along every trace in which the
hardware fills from memory with the buffers as they are; and the chain
in memory is the run. -/
theorem unmap_clean_walk {T : SysT n} {s : Sys n} {st : St KPage Unit (Fin n)} (h : TReach T s st)
    (k : Fin n) (hp : rmap.φ (T.cpu k).pc = 70) :
    (∀ j, j < (T.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((T.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((T.cpu k).l "va" + j)))) ∧
    chainOf T.g ((T.cpu k).l "head") ((T.cpu k).l "n") = runDown (T.cpu k).id ((T.cpu k).l "n") := by
  obtain ⟨hL, hA, hI⟩ := treach_inv h
  obtain ⟨hc, -⟩ := sync h k (sync_pcs (Or.inr (Or.inr hp)))
  have hgT : s.g = T.g := hL.g
  have hr := hL.reach
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rw [he] at hA
  rw [← hc] at hp ⊢
  have hpc : (s'.cpu k).pc = 70 := by rw [← refines_pc rmap he k]; exact hp
  have hva : (s'.cpu k).l "va" = (s.cpu k).l "va" := (refines_local rmap he k (by decide)).symm
  have hn : (s'.cpu k).l "n" = (s.cpu k).l "n" := (refines_local rmap he k (by decide)).symm
  have hhead : (s'.cpu k).l "head" = (s.cpu k).l "head" := (refines_local rmap he k (by decide)).symm
  have hid : (s'.cpu k).id = (s.cpu k).id := by
    have := congrArg (fun t => (t.cpu k).id) he
    simpa [RMap.absS, RMap.projS, RMap.abs, RMap.proj] using this.symm
  have hnext : ∀ f, s.g "next" f = s'.g "next" f := fun f => refines_word he (by decide) f
  rw [← hgT, ← hva, ← hn, ← hhead, ← hid, chainOf_congr hnext]
  exact clean_of_abs (inv_reach hr') (Abs.proj.1 hA) hI k hpc

/-- info: 'VM.Kva.treach_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms treach_step

/-- info: 'VM.Kva.unmap_clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean_walk

end VM.Kva
