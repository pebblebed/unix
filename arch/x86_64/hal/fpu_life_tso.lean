-- Copyright 2026 Pebblebed Management Company, LLC.
import arch.x86_64.hal.fpu_life
import threads.life2_tso

/-!
# arch/x86_64/hal/fpu_life_tso.lean

arch/x86_64/hal/fpu_life.lean's theorems under x86-TSO: the
floating-point state in the program where threads are made, exit and
are recycled (threads/life2.lean), with every store buffer as it is.
PLAN.md, S4's grain (6), by the bridge threads/life2_tso.lean built:
the drained view of every state model/Switch.lean's machine reaches
on life2.lean's program is a state threads/life2_tso_prog.lean's
comparison program reaches under sequential consistency.

## What is here

`P2`: fpu_life.lean's invariant `FInv` of the comparison program,
sequentially consistent. Its instructions are life2.lean's but three,
none of which touches a word or a pc the invariant names: at 30 and
37 the step is life2.lean's own (threads/life2_tso_prog.lean's
`step_30`, `step_37`), and the read of any value at 154 keeps the
invariant as any quiet instruction does (`step154`). The facts the
invariant takes from the lifetime proofs (`facts`) are those proofs'
of this program (threads/life2_tso_thm.lean). The theorems that
follow are fpu_life.lean's, statement and proof, of this program.

Then, of life2.lean's own program under x86-TSO, of the drained
view: `user_registers_life_tso`, `area_is_state_life_tso`,
`off_cpu_saved_life_tso`, `skip_sound_life_tso`, `fork_state_tso`,
`fork_ghost_tso`, `start_block_tso`.

## What is not

`val_step_life` is a theorem about one step of the program, and is
not carried: a machine's step and a buffer's flush each change the
drained view, and which thread's ghost a flush changes is a statement
about buffers this module does not make. The invariant it serves is
carried whole (`finv_tso`).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.FpuLife.P2
open Model
open Threads (BLOCKED RUNNING)
open Threads.Life2 (Sched inWork firm)
open Arch.FpuLoop (set_off set_ne set_eq)

/-- threads/life2_tso_prog.lean's comparison program. -/
abbrev prog : List Instr := Threads.Life2.P2.prog

variable {n : Nat}

/-! ## The facts and the invariant, of the comparison program -/

theorem facts (hn : n ≤ Scheduler.Loop.NCPU) {s : Sys n} (h : Reach prog (init n) s) :
    Facts s := by
  obtain ⟨-, hT, -⟩ := Threads.Life2.P2.inv_reach hn h
  have hctrz : ∀ k : Fin n, inReset (s.cpu k).pc → (s.cpu k).l "ct" = (s.cpu k).l "rz" :=
    fun k hp => by
      unfold inReset at hp
      have := (hT.cpu k).ctrz (by simp [Threads.Life2.keyG, Threads.Life2.tcls]; omega)
      simpa [Threads.Life2.keyG, Threads.Life2.tL] using this
  have hcw : ∀ k : Fin n, inFork (s.cpu k).pc → Scheduler.Loop.isWorker ((s.cpu k).l "ct") :=
    fun k hp => by
      unfold inFork at hp
      have h1 := (hT.cpu k).ctW (by simp [Threads.Life2.keyG, Threads.Life2.tcls]; omega)
      have h2 := (hT.cpu k).ctN (by simp [Threads.Life2.keyG, Threads.Life2.tcls]; omega)
      simp [Threads.Life2.keyG, Threads.Life2.tL] at h1 h2
      rw [Threads.Life2.isWorker_iff]
      omega
  have hcf : ∀ k : Fin n, inFork (s.cpu k).pc → firm (s.cpu k) ((s.cpu k).l "ct") :=
    fun k hp => Or.inl ⟨Or.inr (by unfold inFork at hp; omega), rfl⟩
  refine ⟨Threads.Life2.P2.sched hn h, fun k hp => ?_, fun j k hj hk => ?_, fun j k hk hj => ?_,
    fun k hp => ?_, fun j k hj hk he => ?_⟩
  · rw [hctrz k hp]
    exact (Threads.Life2.P2.recycle_published hn h k (by unfold inReset at hp; omega)).2.2.1
  · exact (Threads.Life2.P2.recycle_published hn h k (by unfold inReset at hk; omega)).2.2.2.2.2.2 j
      (by unfold inReset at hj; omega)
  · intro e
    have := ((Threads.Life2.P2.recycle_published hn h k
      (by unfold inReset at hk; omega)).2.2.2.2.2.1 j).1
    rw [← hctrz k hk, ← e] at this
    exact this (hcf j hj)
  · exact (Threads.Life2.P2.firm_blocked hn h (hcw k hp) (hcf k hp)).2.1
  · exact Threads.Life2.P2.hand_exclusive hn h (hcw k hk) (Or.inl (he ▸ hcf j hj))
      (Or.inl (hcf k hk))

/-- The read of any value at 154 keeps the invariant: it writes no
word, and 154 and 155 are pcs no clause names. -/
theorem step154 {c : Sys n} (hF : FInv c) (k : Fin n) (v : Nat) (hp : (c.cpu k).pc = 154) :
    FInv (step prog c k v) := by
  have hins : prog[(c.cpu k).pc]? = some (.choose "xold" (.lit 13)) := by
    rw [hp]; exact Threads.Life2.P2.at_154
  have hs : ∀ a b, Instr.choose "xold" (.lit 13) ≠ Instr.switch a b := fun a b e => by cases e
  have hci : ∀ t p, Instr.choose "xold" (.lit 13) ≠ Instr.ctxinit t p := fun t p e => by cases e
  have h1 := step_pc_mem (prog := prog) c k v hins hs
  simp only [Instr.nextPcs, hp, List.mem_singleton] at h1
  refine hF.quiet k ?_ ?_ ?_ ?_ ?_
  · intro w _ i
    exact step_g_frame prog c k v hins (fun r hr => by simp [Instr.wref?] at hr)
  · intro j hjk; exact step_cpu_ne (prog := prog) c k j v hjk
  · rw [hp]; unfold quiet; omega
  · rw [h1]; unfold quiet; omega
  · intro τ
    rw [Model.step_exec prog c k v hins hs hci]; exact hF.ctx τ

/-- The invariant is kept by every step of the comparison program,
given the facts and, for the two exchanges, the lifetime invariant
and the token. -/
theorem FInv_step {c : Sys n} (hL : Threads.Life2.L2 c) (hT : Threads.Life2.T c) (hX : Facts c)
    (hF : FInv c) (k : Fin n) (v : Nat) : FInv (step prog c k v) := by
  by_cases h30 : (c.cpu k).pc = 30
  · rw [show step prog c k v = step Threads.Life2.prog c k v from
      Threads.Life2.P2.step_30 h30 (Threads.Life2.P2.fact_30 hL hT h30)]
    exact Arch.FpuLife.FInv_step hX hF k v
  by_cases h37 : (c.cpu k).pc = 37
  · rw [show step prog c k v = step Threads.Life2.prog c k v from
      Threads.Life2.P2.step_37 h37 (Threads.Life2.P2.fact_37 hL h37)]
    exact Arch.FpuLife.FInv_step hX hF k v
  by_cases h154 : (c.cpu k).pc = 154
  · exact step154 hF k v h154
  rw [show step prog c k v = step Threads.Life2.prog c k v from
    Threads.Life2.P2.step_same h30 h37 h154]
  exact Arch.FpuLife.FInv_step hX hF k v

/-- The facts, and the invariant, of every state the comparison
program reaches. -/
theorem finv (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    Facts c ∧ FInv c := by
  induction h with
  | refl => exact ⟨facts hn Reach.refl, FInv_init n⟩
  | next k v hr ih =>
    obtain ⟨hL, hT, -⟩ := Threads.Life2.P2.inv_reach hn hr
    exact ⟨facts hn (Reach.next k v hr), FInv_step hL hT ih.1 ih.2 k v⟩

/-! ## fpu_life.lean's theorems, of the comparison program -/

section theorems
variable {c : Sys n}

/-- **In ring 3 a thread has its own registers**, in the program
where threads are made from recycled records: the record's last
thread's registers, mark and area are not the new one's. -/
theorem user_registers_life (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (k : Fin n) (hp : ring3 (c.cpu k).pc) :
    c.g "reg" k.val = c.g "val" (c.g "current" k.val) := by
  obtain ⟨hX, hF⟩ := finv hn h
  unfold ring3 at hp
  rw [hX.sch.cur k (by unfold inWork; omega), ← hX.sch.ids k]
  exact (hF.cpu k).r3 hp

/-- **A thread's area is its state**, but of the thread a CPU names
as current inside its two windows (the kernel's write of its own area
before the ghost follows, of exec or of its first act; ring 3 from
its write of the registers to the save), and of the record a
thread_free has zeroed the area of and not yet the ghost. -/
theorem area_is_state_life (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (τ : Nat) :
    c.g "area" τ = c.g "val" τ ∨
      (∃ k : Fin n, bdirty (c.cpu k).pc ∧ c.g "current" k.val = τ) ∨
      (∃ k : Fin n, (c.cpu k).pc = 41 ∧ (c.cpu k).l "ct" = τ) := by
  obtain ⟨hX, hF⟩ := finv hn h
  rcases hF.area τ with h | ⟨k, ⟨hb, hs⟩ | h41⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨k, hb, by
      rw [hX.sch.cur k (by unfold bdirty at hb; unfold inWork; omega)]; exact hs⟩)
  · exact Or.inr (Or.inr ⟨k, h41⟩)

/-- So the area of a thread that is not RUNNING is its state: what the
CPU that next resumes it will load; but of a record thread_free is
resetting, between its area's zeroing and its ghost's. -/
theorem off_cpu_saved_life (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (τ : Nat)
    (hs : c.g "state" τ ≠ RUNNING) :
    c.g "area" τ = c.g "val" τ ∨ ∃ k : Fin n, (c.cpu k).pc = 41 ∧ (c.cpu k).l "ct" = τ := by
  obtain ⟨hX, hF⟩ := finv hn h
  rcases hF.area τ with h | ⟨k, ⟨hb, he⟩ | h41⟩
  · exact Or.inl h
  · exact absurd (he ▸ hX.sch.running k (by unfold bdirty at hb; unfold inWork; omega)) hs
  · exact Or.inr ⟨k, h41⟩

/-- The skipped load is sound. -/
theorem skip_sound_life (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (k : Fin n) (hp : 135 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 137) :
    c.g "reg" k.val = c.g "val" (c.g "current" k.val) := by
  obtain ⟨hX, hF⟩ := finv hn h
  have hw : inWork (c.cpu k).pc := by unfold inWork; omega
  have hm := (hF.cpu k).marked (Or.inl hp)
  rw [hX.sch.ids k] at hm
  rw [hX.sch.cur k hw]
  rcases hF.V k _ hm.1 hm.2 with h | ⟨hv, _⟩
  · exact h.trans (hF.area_self hX k hw (by unfold bdirty; omega))
  · exact absurd hv (by unfold vdirty; omega)

/-- **A new thread begins with its maker's state.** After its first
act (18) the thread's register file is the one its maker had at the
fork (`want`, the ghost the maker stored with the start block). -/
theorem fork_state (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : (c.cpu k).pc = 18) :
    c.g "val" (c.g "current" k.val) = c.g "want" (c.g "current" k.val) := by
  obtain ⟨hX, hF⟩ := finv hn h
  rw [hX.sch.cur k (by unfold inWork; omega)]
  exact (hF.cpu k).fv hp

/-- What the maker stores as `want` is its own register file. -/
theorem fork_ghost (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : (c.cpu k).pc = 105) : (c.cpu k).l "gv" = c.g "val" (c.g "current" k.val) := by
  obtain ⟨hX, hF⟩ := finv hn h
  rw [hX.sch.cur k (by unfold inWork; omega)]
  exact (hF.cpu k).c105 hp

/-- **A start block holds its maker's state**: a record whose start
flag is set has in its start block the image of its maker's state at
the fork, but while its maker is between the two stores. -/
theorem start_block (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (τ : Nat)
    (hs : c.g "start" τ = 1) :
    c.g "sblk" τ = c.g "want" τ ∨
      ∃ k : Fin n, ((c.cpu k).pc = 104 ∨ (c.cpu k).pc = 105) ∧ (c.cpu k).l "ct" = τ :=
  (finv hn h).2.fork τ hs

end theorems

end Arch.FpuLife.P2

/-! ## The theorems, of life2.lean's own program under x86-TSO -/

namespace Arch.FpuLife
open Model Model.Switch
open Threads (BLOCKED RUNNING)
open Threads.Life2 (life_tso)

variable {n : Nat} {F : SysF n}

/-- **fpu_life.lean's invariant holds of the drained view of every
state life2.lean's program reaches under x86-TSO.** -/
theorem finv_tso (hn : n ≤ Scheduler.Loop.NCPU)
    (h : ReachF Threads.Life2.prog (initF n) F) : FInv F.view :=
  (P2.finv hn (life_tso hn h)).2

/-- **In ring 3 a thread has its own registers**, with every store
buffer as it is: the registers and the ghost are the CPU's own
pending or drained values. -/
theorem user_registers_life_tso (hn : n ≤ Scheduler.Loop.NCPU)
    (h : ReachF Threads.Life2.prog (initF n) F)
    (k : Fin n) (hp : ring3 (F.cpu k).pc) :
    F.view.g "reg" k.val = F.view.g "val" (F.view.g "current" k.val) :=
  P2.user_registers_life hn (life_tso hn h) k hp

/-- A thread's area is its state, of the drained view, but inside
the windows fpu_life.lean names. -/
theorem area_is_state_life_tso (hn : n ≤ Scheduler.Loop.NCPU)
    (h : ReachF Threads.Life2.prog (initF n) F)
    (τ : Nat) :
    F.view.g "area" τ = F.view.g "val" τ ∨
      (∃ k : Fin n, bdirty (F.cpu k).pc ∧ F.view.g "current" k.val = τ) ∨
      (∃ k : Fin n, (F.cpu k).pc = 41 ∧ (F.cpu k).l "ct" = τ) :=
  P2.area_is_state_life hn (life_tso hn h) τ

/-- The area of a thread that is not RUNNING is its state, of the
drained view, but of the record a thread_free is resetting. -/
theorem off_cpu_saved_life_tso (hn : n ≤ Scheduler.Loop.NCPU)
    (h : ReachF Threads.Life2.prog (initF n) F)
    (τ : Nat) (hs : F.view.g "state" τ ≠ RUNNING) :
    F.view.g "area" τ = F.view.g "val" τ ∨
      ∃ k : Fin n, (F.cpu k).pc = 41 ∧ (F.cpu k).l "ct" = τ :=
  P2.off_cpu_saved_life hn (life_tso hn h) τ hs

/-- The skipped load is sound under x86-TSO. -/
theorem skip_sound_life_tso (hn : n ≤ Scheduler.Loop.NCPU)
    (h : ReachF Threads.Life2.prog (initF n) F)
    (k : Fin n) (hp : 135 ≤ (F.cpu k).pc ∧ (F.cpu k).pc ≤ 137) :
    F.view.g "reg" k.val = F.view.g "val" (F.view.g "current" k.val) :=
  P2.skip_sound_life hn (life_tso hn h) k hp

/-- **A new thread begins with its maker's state**, under x86-TSO. -/
theorem fork_state_tso (hn : n ≤ Scheduler.Loop.NCPU)
    (h : ReachF Threads.Life2.prog (initF n) F) (k : Fin n)
    (hp : (F.cpu k).pc = 18) :
    F.view.g "val" (F.view.g "current" k.val) = F.view.g "want" (F.view.g "current" k.val) :=
  P2.fork_state hn (life_tso hn h) k hp

/-- What the maker stores as `want` is its own register file. -/
theorem fork_ghost_tso (hn : n ≤ Scheduler.Loop.NCPU)
    (h : ReachF Threads.Life2.prog (initF n) F) (k : Fin n)
    (hp : (F.cpu k).pc = 105) :
    (F.cpu k).l "gv" = F.view.g "val" (F.view.g "current" k.val) :=
  P2.fork_ghost hn (life_tso hn h) k hp

/-- **A start block holds its maker's state**, of the drained view,
but while its maker is between the two stores. -/
theorem start_block_tso (hn : n ≤ Scheduler.Loop.NCPU)
    (h : ReachF Threads.Life2.prog (initF n) F) (τ : Nat)
    (hs : F.view.g "start" τ = 1) :
    F.view.g "sblk" τ = F.view.g "want" τ ∨
      ∃ k : Fin n, ((F.cpu k).pc = 104 ∨ (F.cpu k).pc = 105) ∧ (F.cpu k).l "ct" = τ :=
  P2.start_block hn (life_tso hn h) τ hs

/-- info: 'Arch.FpuLife.finv_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finv_tso

/-- info: 'Arch.FpuLife.user_registers_life_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms user_registers_life_tso

/-- info: 'Arch.FpuLife.area_is_state_life_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms area_is_state_life_tso

/-- info: 'Arch.FpuLife.off_cpu_saved_life_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms off_cpu_saved_life_tso

/-- info: 'Arch.FpuLife.skip_sound_life_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skip_sound_life_tso

/-- info: 'Arch.FpuLife.fork_state_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fork_state_tso

/-- info: 'Arch.FpuLife.start_block_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms start_block_tso

end Arch.FpuLife
