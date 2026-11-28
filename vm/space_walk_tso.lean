-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.space_tso
import model.Switch

/-!
# vm/space_walk_tso.lean

The page walker as a participant of x86-TSO, for the address-space
program (vm/space.lean): vm/kva_walk_tso.lean's theorems in the same
form, which that file lists as owed.

vm/space_tso.lean gives every state the program reaches under x86-TSO
an SC-reachable *drained* view, by the footprint theorem
(model/DRF.lean): no CPU reads a word another has pending. The
hardware does: a fill reads an entry from memory with the buffers as
they are. So, as for the kernel virtual area, the walker is given the
other state, the lagging one (model/Switch.lean; the program has no
context switch, so it is model/Lag.lean's with how it moves), whose
memory is the machine's own and in which a CPU with stores pending
has not executed the oldest; vm/space_sim.lean proves every SC step
of the program a run of vm/tlb.lean's machine (`CReachC`). A table
write is then the machine's when its store leaves the buffer, and a
fill reads the machine's tables.

What the lag theorem asks and the footprint theorem did not: a plain
load made with stores pending is of a word no other CPU writes, by
any instruction. One load is inside the windows `Ww`: the batch's,
of an entry of the CPU's own pages, under its lock (`acc_own`). The
check also admits a load of `current[me]`, the adaptive lock's read
of the running thread, the CPU's own word, written once, at pc 0, by
its own CPU; four were in the windows while the switch's ghost words
were plain stores, and none is since they are exchanges (PLAN.md,
v7c2).

## What is proved

`TReach T s st`: the program on x86-TSO, its lagging SC state `s`
and the machine `st`, with the hardware's fills and evictions at any
time.

* `treach_c`: `CReachC s st`, so everything vm/space_sim.lean proves
  of a trace of the machine holds of this one; `walk_mem`: the
  machine's tables are `memOf` of a state whose memory is `T.g`, the
  buffers undrained.
* `treach_step`, `treach_flush`: the trace is never stuck.
* `sync`: a CPU outside the windows a run can be in (`Wd`) is not
  lagging. (The static windows `Ww` could hold more, a `br tt` falls
  through and the closure the lag theorem wants counts its other
  target; with the switch's words exchanged the two sets are the
  same.)
* `unmap_clean_walk` (at a pc whose image is abstract 72),
  `destroy_clean_walk` (115), `narrow_clean_walk` (182),
  `trim_clean_walk` (219):
  vm/space_sim.lean's four theorems with the walker reading what the
  hardware reads. (The trim stores no word plainly, its detach being
  the trusted primitive's and its record the primitive's: it adds no
  window.)

## What is assumed of the hardware

arch/x86_64/INVARIANTS.md, "Page walks and the store buffer", the
three lines vm/kva_walk_tso.lean lists, each marked as checked or
not. The switch's `cr3` is an exchange in the model, which drains
the buffer as the processor's MOV to CR3 does: in this trace the
machine changes space at the instruction.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace VM.Space
open Model

variable {n : Nat}

/-! ## The windows -/

/-- The windows: closed under every successor of a non-draining
instruction, from the plain stores. Said through the pc map, as
vm/space_tso.lean's `Hc` is: the pcs whose image is one of the
abstract program's window pcs. -/
def Ww (pc : Nat) : Bool :=
  decide ((28 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 30) ∨ (54 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 68) ∨ rmap.φ pc = 70 ∨
          rmap.φ pc = 71 ∨ rmap.φ pc = 178 ∨ rmap.φ pc = 179 ∨ (186 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 188))

/-- The pcs a run from a plain store can be at before it drains: the
same closure with a `br tt` falling through. -/
def Wd (pc : Nat) : Bool :=
  decide ((28 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 30) ∨ (54 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 68) ∨ rmap.φ pc = 70 ∨
          rmap.φ pc = 71 ∨ rmap.φ pc = 178 ∨ rmap.φ pc = 179 ∨ (186 ≤ rmap.φ pc ∧ rmap.φ pc ≤ 188))

set_option maxRecDepth 100000 in
theorem windows_check : Switch.windowsCheck progC Ww = true := by decide +kernel

theorem windows : Switch.Windows progC (fun pc => Ww pc = true) :=
  Switch.Windows.of_check windows_check

set_option maxRecDepth 100000 in
theorem no_ctx_check : Switch.noCtxCheck progC = true := by decide +kernel

theorem no_ctx : Switch.noCtx progC := Switch.noCtx.of_check no_ctx_check

/-- Where an instruction can go: its successors, but a `br tt` falls
through. -/
def dynNext (ins : Instr) (pc : Nat) : List Nat :=
  match ins with
  | .br .tt _ => [pc + 1]
  | _ => ins.nextPcs pc

/-- Where `me` is the CPU's index (vm/space.lean, `CpuOK.me`), by
abstract pc. -/
def meB (p : Nat) : Bool :=
  decide ((15 ≤ p ∧ p ≤ 32) ∨ (45 ≤ p ∧ p ≤ 73) ∨ (106 ≤ p ∧ p ≤ 117) ∨ (162 ≤ p ∧ p ≤ 189))

/-- Per instruction: a plain load in a window is of a protected word
or of `current[me]` where `me` is the CPU's index; the one write of
`current` is of the CPU's own; a plain store is in `Wd`, and `Wd` is
closed under where a non-draining instruction can go. -/
def walkCheck (pc : Nat) (ins : Instr) : Bool :=
  (match ins with
   | .load _ r => !Ww pc || protW r.name || (r == Ref.at "current" (.var "me") && meB (rmap.φ pc))
   | _ => true) &&
  (match ins.wref? with
   | some r => !(r.name == "current") || r == Ref.at "current" .cpu
   | none => true) &&
  (match ins with | .store .. => Wd pc | _ => true) &&
  (!Wd pc || ins.drains || (dynNext ins pc).all Wd)

def progWalkCheck : Bool :=
  (List.range progC.length).all fun pc =>
    match progC[pc]? with
    | none => true
    | some ins => walkCheck pc ins

set_option maxRecDepth 100000 in
theorem prog_walk_check : progWalkCheck = true := by decide +kernel

theorem wkey (pc : Nat) (ins : Instr) (hins : progC[pc]? = some ins) : walkCheck pc ins = true := by
  have hlt : pc < progC.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 prog_walk_check pc (List.mem_range.2 hlt)
  simpa [hins] using this

/-! ## The stable set -/

/-- What a CPU may plainly load before it drains: its own lock words
and its own `current`. -/
def Stab (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  ownW (s.cpu j).id w x ∨ (w = "current" ∧ x = (s.cpu j).id)

theorem stable : Switch.Stable (n := n) progC (fun pc => Ww pc = true) Stab (fun _ _ _ => False) :=
  Switch.Stable.of_noCtx no_ctx
    (by
      intro s hr k x r hins hW
      have h := wkey _ _ hins
      simp only [walkCheck, hW, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq] at h
      rcases h.1.1.1 with hp | ⟨rfl, hme⟩
      · exact Or.inl (acc_own hr k hins rfl hp)
      · refine Or.inr ⟨rfl, ?_⟩
        obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
        have hk := (inv_reach hr').cpu k
        have hl : (s.cpu k).l "me" = (s'.cpu k).l "me" := refines_local rmap he k (by decide)
        have hpc := refines_pc rmap he k
        show (s.cpu k).l "me" = (s.cpu k).id
        rw [hl, refines_id he k]
        apply hk.me
        simp only [meB, decide_eq_true_eq] at hme
        rw [← hpc]; omega)
    (by
      intro s _ k v ins _ _ _ w x hst
      unfold Stab at hst ⊢
      rwa [step_id] at hst)
    (by
      intro s _ k j v hjk w x hst
      unfold Stab at hst ⊢
      rw [step_cpu_ne (prog := progC) s k j v hjk]
      exact hst)
    (by
      intro s hr i j hij ins r hins hrf hst
      have hne := ids_ne hr hij
      rcases hst with hj | ⟨hw, hx⟩
      · have hp : protW r.name = true := by simp [protW, ownW_lock hj]
        exact hne (ownW_inj (acc_own hr i hins (Instr.wref_ref hrf) hp) hj)
      · have h := wkey _ _ hins
        simp only [walkCheck, hrf, hw, beq_self_eq_true, Bool.not_true, Bool.false_or,
          Bool.and_eq_true, beq_iff_eq] at h
        have hr' : r = Ref.at "current" .cpu := h.1.1.2
        subst hr'
        exact hne hx)

/-! ## Where a run can be -/

theorem exec_dyn (g : Store) (c : Cpu) (v : Nat) {ins : Instr} (hl : ins.isLocal = true) :
    (execInstr g c v ins).2.pc ∈ dynNext ins c.pc := by
  cases ins with
  | br cnd t =>
    cases cnd with
    | tt => simp [execInstr, dynNext, Cond.eval]
    | _ => exact Switch.exec_pc_mem g c v _
  | _ => first | exact Switch.exec_pc_mem g c v _ | simp [Instr.isLocal] at hl

/-- A run that starts in `Wd` ends in it. -/
theorem run_dyn {g : Store} {x : Nat → Ctxt} {c c' : Cpu} {b : Switch.BufF}
    (h : Switch.Run progC (fun pc => Ww pc = true) g x c b c') : Wd c.pc = true → Wd c'.pc = true := by
  induction h with
  | done => exact id
  | loc v ins _ hins hl _ ih =>
    intro hd
    apply ih
    have hk := wkey _ _ hins
    simp only [walkCheck, hd, Instr.isLocal_drains hl, Bool.not_true, Bool.false_or,
      Bool.and_eq_true] at hk
    exact List.all_eq_true.1 hk.2 _ (exec_dyn _ _ v hl)
  | st r e _ hins _ ih =>
    intro hd
    apply ih
    have hk := wkey _ _ hins
    simp only [walkCheck, hd, Instr.drains, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk
    exact List.all_eq_true.1 hk.2 _ (by simp [dynNext, Instr.nextPcs])
  | sw sa ld _ hins => exact absurd rfl ((no_ctx _ _ hins).1 _ _)
  | ci t p _ hins => exact absurd rfl ((no_ctx _ _ hins).2 _ _)

/-! ## The program, the hardware and the machine -/

/-- One SC step of the program is a run of the machine from where the
machine stands. -/
theorem creachC_step {s : Sys n} {st : St KPage Nat (Fin n)} (h : CReachC s st) (k : Fin n) (v : Nat) :
    ∃ st', VM.Reach st st' ∧ CReachC (step progC s k v) st' := by
  obtain ⟨hr, hA, -⟩ := creachC_inv h
  obtain ⟨s', hr', he⟩ := Reach_refines rmap respects_ok sim_ok phi_zero hr
  rcases sim_step rmap sim_ok s k v with h1 | h2
  · exact ⟨st, VM.Reach.refl, CReachC.soft k v h VM.Reach.refl (by rw [h1]; exact hA)⟩
  · rw [he] at hA
    obtain ⟨st', hre, hA'⟩ := sim k v (inv_reach hr') (Abs.proj.1 hA)
    refine ⟨st', hre, CReachC.soft k v h hre ?_⟩
    rw [h2, he, ← projS_step rmap respects_ok]
    exact Abs.proj.2 hA'

/-- SC steps of one CPU have their runs of the machine. -/
theorem run_along {k : Fin n} {s s' : Sys n} (hsb : Switch.StepsBy progC k s s') :
    ∀ {st : St KPage Nat (Fin n)}, CReachC s st → ∃ st', VM.Reach st st' ∧ CReachC s' st' := by
  induction hsb with
  | refl s => intro st hC; exact ⟨st, VM.Reach.refl, hC⟩
  | @cons s s' v _ ih =>
    intro st hC
    obtain ⟨st1, hre, hC1⟩ := creachC_step hC k v
    obtain ⟨st', hre', hC'⟩ := ih hC1
    exact ⟨st', reach_trans hre hre', hC'⟩

/-- The trace: the program on x86-TSO, its lagging SC state, and the
TLB machine. An instruction or a flush moves the lagging state by SC
steps of its CPU and the machine by their runs; the hardware fills
from the machine's tables, which are memory's, and evicts. -/
inductive TReach : SysT n → Sys n → St KPage Nat (Fin n) → Prop
  | start : TReach (initT n) (init n) (absOf (init n) (fun _ _ _ _ => False))
  | soft {T : SysT n} {s s' : Sys n} {st st' : St KPage Nat (Fin n)} (k : Fin n) (v : Nat) :
      TReach T s st →
      Switch.LagInv progC (fun pc => Ww pc = true) (Switch.ofT (stepT progC T k v)) s' →
      Switch.StepsBy progC k s s' → VM.Reach st st' → CReachC s' st' →
      TReach (stepT progC T k v) s' st'
  | flush {T : SysT n} {s s' : Sys n} {st st' : St KPage Nat (Fin n)} (k : Fin n) :
      TReach T s st →
      Switch.LagInv progC (fun pc => Ww pc = true) (Switch.ofT (flushT T k)) s' →
      Switch.StepsBy progC k s s' → VM.Reach st st' → CReachC s' st' →
      TReach (flushT T k) s' st'
  | fill {T : SysT n} {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage)
      (w : Perm) (hd : st.derivable c p x) (hw : st.mapsAt x w) (hr : w.r = true) :
      TReach T s st →
      TReach T s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∨ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }
  | evict {T : SysT n} {s : Sys n} {st : St KPage Nat (Fin n)} (c : Fin n) (p : Path) (x : KPage)
      (w : Perm) :
      TReach T s st →
      TReach T s { st with cache := fun c' p' x' w' => st.cache c' p' x' w' ∧ ¬ (c' = c ∧ p' = p ∧ x' = x ∧ w' = w) }

/-- Along every trace `s` is the lagging state of `T`, and `st` is a
state of the machine beside `s` as vm/space_sim.lean has it. -/
theorem treach_inv {T : SysT n} {s : Sys n} {st : St KPage Nat (Fin n)} (h : TReach T s st) :
    Switch.LagInv progC (fun pc => Ww pc = true) (Switch.ofT T) s ∧ CReachC s st := by
  induction h with
  | start => exact ⟨⟨Model.Reach.refl, rfl, rfl, fun _ => Or.inl ⟨rfl, rfl⟩⟩, CReachC.start⟩
  | soft k v _ hL _ _ hC _ => exact ⟨hL, hC⟩
  | flush k _ hL _ _ hC _ => exact ⟨hL, hC⟩
  | fill c p x w hd hw hr _ ih => exact ⟨ih.1, CReachC.fill c p x w hd hw hr ih.2⟩
  | evict c p x w _ ih => exact ⟨ih.1, CReachC.evict c p x w ih.2⟩

theorem treach_c {T : SysT n} {s : Sys n} {st : St KPage Nat (Fin n)} (h : TReach T s st) :
    CReachC s st := (treach_inv h).2

/-- Every instruction has its run: the trace is never stuck. -/
theorem treach_step {T : SysT n} {s : Sys n} {st : St KPage Nat (Fin n)} (h : TReach T s st)
    (k : Fin n) (v : Nat) : ∃ s' st', TReach (stepT progC T k v) s' st' := by
  obtain ⟨hL, hC⟩ := treach_inv h
  obtain ⟨s', hL', hsb⟩ := hL.exec windows stable k v
  rw [Switch.stepF_ofT no_ctx] at hL'
  obtain ⟨st', hre, hC'⟩ := run_along hsb hC
  exact ⟨s', st', TReach.soft k v h hL' hsb hre hC'⟩

/-- Every flush has its run. -/
theorem treach_flush {T : SysT n} {s : Sys n} {st : St KPage Nat (Fin n)} (h : TReach T s st)
    (k : Fin n) : ∃ s' st', TReach (flushT T k) s' st' := by
  obtain ⟨hL, hC⟩ := treach_inv h
  obtain ⟨s', hL', hsb⟩ := hL.flush stable k
  rw [Switch.flushF_ofT] at hL'
  obtain ⟨st', hre, hC'⟩ := run_along hsb hC
  exact ⟨s', st', TReach.flush k h hL' hsb hre hC'⟩

/-- A CPU outside the pcs a run can be at is not lagging: what it
executes there acts on the machine in the step that executes it. -/
theorem sync {T : SysT n} {s : Sys n} {st : St KPage Nat (Fin n)} (h : TReach T s st) (k : Fin n)
    (hk : Wd (T.cpu k).pc = false) : s.cpu k = T.cpu k ∧ T.buf k = [] := by
  obtain ⟨hL, -⟩ := treach_inv h
  rcases hL.cpu k with ⟨hb, hc⟩ | ⟨-, hrun, ⟨ins, hins, hen⟩, -⟩
  · refine ⟨hc, ?_⟩
    have : Switch.ofBuf (T.buf k) = [] := hb
    cases hbk : T.buf k with
    | nil => rfl
    | cons e t => rw [hbk] at this; simp [Switch.ofBuf] at this
  · exfalso
    have hd0 : Wd (s.cpu k).pc = true := by
      have hkk := wkey _ _ hins
      cases ins with
      | store r e =>
        simp only [walkCheck, Bool.and_eq_true] at hkk
        exact hkk.1.2
      | switch a b => exact absurd rfl ((no_ctx _ _ hins).1 _ _)
      | ctxinit t p => exact absurd rfl ((no_ctx _ _ hins).2 _ _)
      | _ => simp [Switch.enters] at hen
    have : Wd (T.cpu k).pc = true := run_dyn hrun hd0
    rw [hk] at this; cases this

/-- The four headline pcs are outside: a pc whose image is abstract
72, 115, 182 or 219. -/
theorem sync_pcs {pc : Nat} (h : rmap.φ pc = 72 ∨ rmap.φ pc = 115 ∨ rmap.φ pc = 182 ∨ rmap.φ pc = 219) :
    Wd pc = false := by
  simp only [Wd, decide_eq_false_iff_not]
  omega

/-- The machine's tables are memory's, the buffers undrained: they are
`memOf` of the lagging state, whose memory is `T.g`. -/
theorem walk_mem {T : SysT n} {s : Sys n} {st : St KPage Nat (Fin n)} (h : TReach T s st) :
    s.g = T.g ∧ st.mem = memOf (rmap.absS s) := by
  obtain ⟨hL, hC⟩ := treach_inv h
  exact ⟨hL.g, (creachC_inv hC).2.1.mem⟩

/-- `unmap_clean_c` with the walker reading memory: when
`space_unmap_run` is about to return (its pc's image is abstract
72), each frame of its run
is in no CPU's TLB and in no table, along every trace in which the
hardware fills from memory with the buffers as they are; and the
chain in memory is the run. -/
theorem unmap_clean_walk {T : SysT n} {s : Sys n} {st : St KPage Nat (Fin n)} (h : TReach T s st)
    (k : Fin n) (hp : rmap.φ (T.cpu k).pc = 72) :
    (∀ j, j < (T.cpu k).l "n" →
      (∀ c p, ¬ st.tlb c p (.frame ((T.cpu k).l "va" + j))) ∧
      (∀ P i, st.mem P i ≠ some (.frame ((T.cpu k).l "va" + j)))) ∧
    chainOf T.g ((T.cpu k).l "head") ((T.cpu k).l "n") = runDown (T.cpu k).id ((T.cpu k).l "n") := by
  obtain ⟨hL, hC⟩ := treach_inv h
  obtain ⟨hc, -⟩ := sync h k (sync_pcs (Or.inl hp))
  have hg : s.g = T.g := hL.g
  rw [← hc] at hp ⊢
  rw [← hg]
  exact unmap_clean_c hC k hp

/-- `destroy_clean_c` with the walker reading memory: when the destroy
has freed its space's user half (its pc's image is abstract 115), the root, the table and
every frame of the run are in no TLB and in no table. -/
theorem destroy_clean_walk {T : SysT n} {s : Sys n} {st : St KPage Nat (Fin n)} (h : TReach T s st)
    (k : Fin n) (hp : rmap.φ (T.cpu k).pc = 115) :
    ((∀ c p, ¬ st.tlb c p (.uroot ((T.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.uroot ((T.cpu k).id + 1)))) ∧
    ((∀ c p, ¬ st.tlb c p (.utab ((T.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((T.cpu k).id + 1)))) ∧
    ∀ j, j < 4 →
      (∀ c p, ¬ st.tlb c p (.frame (pg (T.cpu k).id j))) ∧ (∀ P i, st.mem P i ≠ some (.frame (pg (T.cpu k).id j))) := by
  obtain ⟨-, hC⟩ := treach_inv h
  obtain ⟨hc, -⟩ := sync h k (sync_pcs (Or.inr (Or.inl hp)))
  rw [← hc] at hp ⊢
  exact destroy_clean_c hC k hp

/-- `narrow_clean_c` with the walker reading memory: when the
narrowing is done (its pc's image is abstract 182), the table holds the page's frame with the
narrowed permission, and no CPU that owns a path through the space
holds a pair for the page with a right that permission lacks. -/
theorem narrow_clean_walk {T : SysT n} {s : Sys n} {st : St KPage Nat (Fin n)} (h : TReach T s st)
    (k : Fin n) (hp : rmap.φ (T.cpu k).pc = 182) :
    st.mem (.utab ((T.cpu k).id + 1)) (pg (T.cpu k).id 0) = some (.frame (pg (T.cpu k).id 0)) ∧
    (st.perm (.utab ((T.cpu k).id + 1)) (pg (T.cpu k).id 0) = Perm.ro ∨
     st.perm (.utab ((T.cpu k).id + 1)) (pg (T.cpu k).id 0) = Perm.none) ∧
    (∀ c p, st.ownerOf (st.cr3 c) p = .user ((T.cpu k).id + 1) →
      ∀ w, ¬ Perm.le w (st.perm (.utab ((T.cpu k).id + 1)) (pg (T.cpu k).id 0)) →
        ¬ st.cache c p (.frame (pg (T.cpu k).id 0)) w) ∧
    (st.perm (.utab ((T.cpu k).id + 1)) (pg (T.cpu k).id 0) = Perm.none →
      ∀ c p, st.ownerOf (st.cr3 c) p = .user ((T.cpu k).id + 1) →
        ∀ w, ¬ st.cache c p (.frame (pg (T.cpu k).id 0)) w) := by
  obtain ⟨-, hC⟩ := treach_inv h
  obtain ⟨hc, -⟩ := sync h k (sync_pcs (Or.inr (Or.inr (Or.inl hp))))
  rw [← hc] at hp ⊢
  exact narrow_clean_c hC k hp

/-- `trim_clean_c` with the walker reading memory: when the trim's
cross-call has returned (its pc's image is abstract 219), the table is in no CPU's TLB at any
path and in no table. -/
theorem trim_clean_walk {T : SysT n} {s : Sys n} {st : St KPage Nat (Fin n)} (h : TReach T s st)
    (k : Fin n) (hp : rmap.φ (T.cpu k).pc = 219) :
    (∀ c p, ¬ st.tlb c p (.utab ((T.cpu k).id + 1))) ∧ (∀ P i, st.mem P i ≠ some (.utab ((T.cpu k).id + 1))) := by
  obtain ⟨-, hC⟩ := treach_inv h
  obtain ⟨hc, -⟩ := sync h k (sync_pcs (Or.inr (Or.inr (Or.inr hp))))
  rw [← hc] at hp ⊢
  exact trim_clean_c hC k hp

/-- info: 'VM.Space.trim_clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trim_clean_walk

/-- info: 'VM.Space.treach_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms treach_step

/-- info: 'VM.Space.unmap_clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unmap_clean_walk

/-- info: 'VM.Space.destroy_clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms destroy_clean_walk

/-- info: 'VM.Space.narrow_clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms narrow_clean_walk

end VM.Space
