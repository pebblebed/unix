-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_thm
import threads.life2_at

/-!
# arch/x86_64/hal/fpu_life.lean

hal/fpu_loop.lean's invariant of the floating-point state, `FInv`,
of threads/life2.lean's program: scheduler/whole2.lean's loop with a
thread's making and its end in it (thread_alloc from the cache, a new
thread's first act, thread_exit, the reaper's pass with thread_free,
a waker). PLAN.md, the composition's grain (5). Every theorem is of
`Reach prog (init n)`, as threads/life2_thm.lean's are, with no
discipline assumed of the run.

## The program's floating-point code

life2.lean's `work` has fpu_loop.lean's statements at fpu_loop.lean's
pc + 113: exec's write of the thread's own area at 125..128 (the
choice, the mark cleared, the area, the ghost), the return to ring 3
at 131..142 (the test of the owner and the mark at 132..134, the skip
at 135..137, the load at 138..141), ring 3 at 142..146 and the save at
147, 148. And three windows fpu_loop.lean's program does not have:

* a new thread's first act (user_thread_start), 12..18: the start
  flag read (12, 13), the mark cleared (14), the start block's image
  read (15) and written into its own area (16) with the ghost (17),
  the flag cleared (18);
* thread_free's reset of the record `ct` (thread_unit_reset), 39..41:
  its mark (39), its area (40) and its ghost (41) zeroed;
* the fork, in thread_create: the maker's area read (102) into the
  new record's start block (103), the ghost `want` of the maker's
  state (104, 105), the start flag set (106).

## What is proved

`FInv` is fpu_loop.lean's invariant with these windows: `CpuF`, what
the registers, the owner, the mark, the start block and the locals
are at each pc that a clause names; `area`, a thread's area is its
state outside three windows (the kernel's write of its own area
before the ghost follows, of exec or of the first act; ring 3 from
its write of the registers to the save; and thread_free's reset
between the area and the ghost, of `ct`); `V`, hal/fpu_lazy.lean's
clause; `fork`, a start block whose flag is set holds the maker's
state at the fork, `want` (outside the creator's two stores); and
where saved contexts resume. Its clauses name pcs of the work only, so
the loop's instructions and the work's others keep it by one argument
(`gen_tbl`, `step_gen`: none writes one of the eight words or steps
into a clause's pcs); the rest are argued one by one, each store with
the facts that make its cell no other CPU's (`Facts`):

* a running thread is on one CPU (life2.lean's `Sched.uniq`), and it
  is RUNNING (`Sched.running`);
* the record thread_free resets is BLOCKED, in no CPU's hand, and one
  CPU is at the reset (life2_thm.lean's `recycle_published`, of `rz`,
  which is `ct` there by the token's `ctrz`): so no CPU runs it and no
  creator holds it;
* the creator's record is a worker firmly in its hand, so BLOCKED
  (`firm_blocked`) and in no other CPU's hand (`hand_exclusive`).

The theorems, with the thread named by the CPU's control block:

* `user_registers_life`: a CPU in ring 3 has in its registers the
  state of the thread its `current` names.
* `area_is_state_life`: a thread's area is its state, but inside the
  three windows; `off_cpu_saved_life`: a thread that is not RUNNING
  has its area for its state, unless it is the record a thread_free
  is resetting (between the area's zeroing and the ghost's).
* `skip_sound_life`: where the return loads nothing the registers
  are the thread's state already.
* `val_step_life`: a step changes `val[t]` only if it is the ghost of
  the running thread's own write (exec's or the first act's, 128 and
  17), of its ring 3 (145), or of thread_free's reset of a record no
  CPU runs (41).
* `fork_state`: a new thread's state after its first act (18) is the
  state its maker had at the fork; `start_block`: a start block whose
  flag is set holds that state, outside its creator's two stores.

## What changed from the statement asked for

PLAN.md's item states the fork's clause as `start[t] = 1 → sblk[t] =
want[t]`, with no window. It holds on every execution
hal/fpu_life_sim.py runs, and it is not what is proved: between the
creator's store of the image (103) and of the ghost (105) the clause
holds of the record only if its flag is clear, which is true (the
record's last thread ran its first act before it exited, or the
record was never made) and is not a clause of any invariant here or
of the token's: it would need the start flag of every cached, unborn
and held record, the cache's chain with it. So the clause is proved
with the creator's window (`forking`), which serves its use: at the
first act the window is of no CPU, the record being RUNNING and a
creator's record BLOCKED (`fork_state`).

## What is not here

* Sequential consistency; x86-TSO for this program is PLAN.md's grain
  (6).
* The harness is read as fpu_loop.lean reads it; the start block's
  copy (clone's fpu_area_copy) is one load of the maker's area, the
  maker's forced save before it being hal/fpu_defer.lean's.

hal/fpu_life_sim.py checks every clause of `CpuF` and `FInv` on
executions (threads/life2_sim.py's machine), and three wrong programs
fail there.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Arch.FpuLife
open Model
open Threads (BLOCKED RUNNING)
open Threads.Life2 (prog progL prog_eq prog_length prog_none Sched inWork firm)
open Arch.FpuLoop (set_off set_ne set_eq)

/-- `fstep hp N`: the step of a CPU at pc `N`, by threads/
life2_at.lean's lemma for that pc. -/
syntax "fstep " ident num : tactic
macro_rules
  | `(tactic| fstep $hp:ident $n:num) => do
    let nm := Lean.mkIdent (`Threads.Life2 ++ Lean.Name.mkSimple ("at_" ++ toString n.getNat))
    `(tactic| simp only [step, $hp:ident, $nm:ident, execInstr, Expr.eval, Cond.eval,
        Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar, Ref.scalar_name, Ref.eval_at, Ref.at_name])

variable {n : Nat}

/-! ## The facts the invariant takes from the lifetime proofs -/

/-- The pcs of thread_free's reset with `ct` in hand. -/
def inReset (pc : Nat) : Prop := 39 ≤ pc ∧ pc ≤ 41
/-- The pcs of thread_create's start block with `ct` in hand. -/
def inFork (pc : Nat) : Prop := 102 ≤ pc ∧ pc ≤ 106

structure Facts (s : Sys n) : Prop where
  sch : Sched s
  /-- thread_free's record is BLOCKED, and one CPU resets. -/
  rB : ∀ k : Fin n, inReset (s.cpu k).pc → s.g "state" ((s.cpu k).l "ct") = BLOCKED
  rU : ∀ j k : Fin n, inReset (s.cpu j).pc → inReset (s.cpu k).pc → j = k
  /-- and it is no creator's record. -/
  rC : ∀ j k : Fin n, inReset (s.cpu k).pc → inFork (s.cpu j).pc →
    (s.cpu j).l "ct" ≠ (s.cpu k).l "ct"
  /-- The creator's record is BLOCKED, and in one hand. -/
  cB : ∀ k : Fin n, inFork (s.cpu k).pc → s.g "state" ((s.cpu k).l "ct") = BLOCKED
  cU : ∀ j k : Fin n, inFork (s.cpu j).pc → inFork (s.cpu k).pc →
    (s.cpu j).l "ct" = (s.cpu k).l "ct" → j = k

theorem facts (hn : n ≤ Scheduler.Loop.NCPU) {s : Sys n} (h : Reach prog (init n) s) :
    Facts s := by
  obtain ⟨-, hT, -⟩ := Threads.Life2.inv_reach hn h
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
  refine ⟨Threads.Life2.sched hn h, fun k hp => ?_, fun j k hj hk => ?_, fun j k hk hj => ?_,
    fun k hp => ?_, fun j k hj hk he => ?_⟩
  · rw [hctrz k hp]
    exact (Threads.Life2.recycle_published hn h k (by unfold inReset at hp; omega)).2.2.1
  · exact (Threads.Life2.recycle_published hn h k (by unfold inReset at hk; omega)).2.2.2.2.2.2 j
      (by unfold inReset at hj; omega)
  · intro e
    have := ((Threads.Life2.recycle_published hn h k
      (by unfold inReset at hk; omega)).2.2.2.2.2.1 j).1
    rw [← hctrz k hk, ← e] at this
    exact this (hcf j hj)
  · exact (Threads.Life2.firm_blocked hn h (hcw k hp) (hcf k hp)).2.1
  · exact Threads.Life2.hand_exclusive hn h (hcw k hk) (Or.inl (he ▸ hcf j hj))
      (Or.inl (hcf k hk))

theorem run_ne_blk {s : Sys n} {a b : Nat} (ha : s.g "state" a = RUNNING)
    (hb : s.g "state" b = BLOCKED) : a ≠ b := by
  intro e; subst e; rw [ha] at hb; simp [RUNNING, BLOCKED] at hb

/-! ## The invariant -/

/-- Where a thread's area is not its state, by the thread the CPU
runs: between the kernel's write of the area and the ghost's (the
first act, 17; exec, 128), and from ring 3's first write of the
registers to the save (146..148). -/
abbrev bdirty (pc : Nat) : Prop := pc = 17 ∨ pc = 128 ∨ (146 ≤ pc ∧ pc ≤ 148)
/-- The thread whose area a CPU has made not its state: its own in
`bdirty`, and the record thread_free zeroes between the area and the
ghost (41). -/
abbrev dirty (c : Cpu) (τ : Nat) : Prop := (bdirty c.pc ∧ c.l "self" = τ) ∨ (c.pc = 41 ∧ c.l "ct" = τ)
/-- Where a CPU's registers are not the area of the thread its owner
and that thread's mark name: inside the load, and from ring 3's write
to the save. -/
abbrev vdirty (pc : Nat) : Prop := pc = 139 ∨ pc = 140 ∨ (145 ≤ pc ∧ pc ≤ 148)
abbrev vd (c : Cpu) (τ : Nat) : Prop := vdirty c.pc ∧ c.l "self" = τ
/-- The creator between the start block's image and its ghost. -/
abbrev forking (c : Cpu) (τ : Nat) : Prop := (c.pc = 104 ∨ c.pc = 105) ∧ c.l "ct" = τ

/-- The per-CPU clauses. -/
structure CpuF (g : Store) (c : Cpu) : Prop where
  /-- The first act: the flag read, the start block the maker's. -/
  sb13 : c.pc = 13 → c.l "sb" = g "start" (c.l "self")
  fs : (c.pc = 14 ∨ c.pc = 15) → g "sblk" (c.l "self") = g "want" (c.l "self")
  fclr : (c.pc = 15 ∨ c.pc = 16) → g "fcpu" (c.l "self") = 0
  fim : (c.pc = 16 ∨ c.pc = 17) → c.l "im" = g "want" (c.l "self")
  fa17 : c.pc = 17 → g "area" (c.l "self") = c.l "im"
  fv : c.pc = 18 → g "val" (c.l "self") = g "want" (c.l "self")
  /-- The reset: the mark first. -/
  rclr : c.pc = 40 → g "fcpu" (c.l "ct") = 0
  r41 : c.pc = 41 → g "area" (c.l "ct") = 0
  /-- The fork: the maker's state into the start block and the ghost. -/
  c103 : c.pc = 103 → c.l "im" = g "val" (c.l "self")
  c104 : (c.pc = 104 ∨ c.pc = 105) → g "sblk" (c.l "ct") = g "val" (c.l "self")
  c105 : c.pc = 105 → c.l "gv" = g "val" (c.l "self")
  c106 : c.pc = 106 → g "sblk" (c.l "ct") = g "want" (c.l "ct")
  /-- hal/fpu_loop.lean's, 113 on. -/
  r3 : ((142 ≤ c.pc ∧ c.pc ≤ 144) ∨ (146 ≤ c.pc ∧ c.pc ≤ 148)) →
    g "reg" c.id = g "val" (c.l "self")
  r32 : c.pc = 145 → g "reg" c.id = c.l "v"
  r35 : c.pc = 148 → c.l "r" = g "reg" c.id
  marked : ((135 ≤ c.pc ∧ c.pc ≤ 137) ∨ (142 ≤ c.pc ∧ c.pc ≤ 148)) →
    g "owner" c.id = c.l "self" ∧ g "fcpu" (c.l "self") = c.id + 1
  clr : (c.pc = 127 ∨ c.pc = 128) → g "fcpu" (c.l "self") = 0
  a15 : c.pc = 128 → g "area" (c.l "self") = c.l "v"
  oLoc : (c.pc = 133 ∨ c.pc = 134) → c.l "o" = g "owner" c.id
  fLoc : c.pc = 134 → c.l "f" = g "fcpu" (c.l "self")
  own : (139 ≤ c.pc ∧ c.pc ≤ 141) → g "owner" c.id = c.l "self"
  a27 : c.pc = 140 → c.l "a" = g "area" (c.l "self")
  r28 : c.pc = 141 → g "reg" c.id = g "area" (c.l "self")

structure FInv (s : Sys n) : Prop where
  cpu : ∀ k, CpuF s.g (s.cpu k)
  /-- A thread's area is its state, outside the three windows. -/
  area : ∀ τ, s.g "area" τ = s.g "val" τ ∨ ∃ k : Fin n, dirty (s.cpu k) τ
  /-- hal/fpu_lazy.lean's `V`. -/
  V : ∀ (k : Fin n) (τ : Nat), s.g "owner" k.val = τ → s.g "fcpu" τ = k.val + 1 →
    s.g "reg" k.val = s.g "area" τ ∨ vd (s.cpu k) τ
  /-- A start block whose flag is set holds the maker's state at the
  fork, outside the creator's two stores. -/
  fork : ∀ τ, s.g "start" τ = 1 → s.g "sblk" τ = s.g "want" τ ∨ ∃ k : Fin n, forking (s.cpu k) τ
  /-- A saved context resumes after the switch (or is the unused
  initial one). -/
  ctx : ∀ τ, (s.ctx τ).pc = 344 ∨ (s.ctx τ).pc = 0

/-- The words the clauses read of a thread. -/
def fw (w : String) : Bool :=
  w == "val" || w == "area" || w == "fcpu" || w == "start" || w == "sblk" || w == "want"

/-- The pcs at which the clauses read the CPU's `self`, and its `ct`. -/
def selfR (pc : Nat) : Prop := 13 ≤ pc ∧ pc ≤ 148
def ctR (pc : Nat) : Prop := pc = 40 ∨ pc = 41 ∨ (104 ≤ pc ∧ pc ≤ 106)

theorem CpuF.congr {g g' : Store} {c : Cpu} (h : CpuF g c)
    (hr : g' "reg" c.id = g "reg" c.id) (ho : g' "owner" c.id = g "owner" c.id)
    (hs : selfR c.pc → ∀ w, fw w = true → g' w (c.l "self") = g w (c.l "self"))
    (hc : ctR c.pc → ∀ w, fw w = true → g' w (c.l "ct") = g w (c.l "ct")) : CpuF g' c where
  sb13 := fun hp => by
    rw [hs (by unfold selfR; omega) "start" rfl]; exact h.sb13 hp
  fs := fun hp => by
    rw [hs (by unfold selfR; omega) "sblk" rfl, hs (by unfold selfR; omega) "want" rfl]
    exact h.fs hp
  fclr := fun hp => by rw [hs (by unfold selfR; omega) "fcpu" rfl]; exact h.fclr hp
  fim := fun hp => by rw [hs (by unfold selfR; omega) "want" rfl]; exact h.fim hp
  fa17 := fun hp => by rw [hs (by unfold selfR; omega) "area" rfl]; exact h.fa17 hp
  fv := fun hp => by
    rw [hs (by unfold selfR; omega) "val" rfl, hs (by unfold selfR; omega) "want" rfl]
    exact h.fv hp
  rclr := fun hp => by rw [hc (by unfold ctR; omega) "fcpu" rfl]; exact h.rclr hp
  r41 := fun hp => by rw [hc (by unfold ctR; omega) "area" rfl]; exact h.r41 hp
  c103 := fun hp => by rw [hs (by unfold selfR; omega) "val" rfl]; exact h.c103 hp
  c104 := fun hp => by
    rw [hc (by unfold ctR; omega) "sblk" rfl, hs (by unfold selfR; omega) "val" rfl]
    exact h.c104 hp
  c105 := fun hp => by rw [hs (by unfold selfR; omega) "val" rfl]; exact h.c105 hp
  c106 := fun hp => by
    rw [hc (by unfold ctR; omega) "sblk" rfl, hc (by unfold ctR; omega) "want" rfl]
    exact h.c106 hp
  r3 := fun hp => by rw [hr, hs (by unfold selfR; omega) "val" rfl]; exact h.r3 hp
  r32 := fun hp => by rw [hr]; exact h.r32 hp
  r35 := fun hp => by rw [hr]; exact h.r35 hp
  marked := fun hp => by
    rw [ho, hs (by unfold selfR; omega) "fcpu" rfl]; exact h.marked hp
  clr := fun hp => by rw [hs (by unfold selfR; omega) "fcpu" rfl]; exact h.clr hp
  a15 := fun hp => by rw [hs (by unfold selfR; omega) "area" rfl]; exact h.a15 hp
  oLoc := fun hp => by rw [ho]; exact h.oLoc hp
  fLoc := fun hp => by rw [hs (by unfold selfR; omega) "fcpu" rfl]; exact h.fLoc hp
  own := fun hp => by rw [ho]; exact h.own hp
  a27 := fun hp => by rw [hs (by unfold selfR; omega) "area" rfl]; exact h.a27 hp
  r28 := fun hp => by rw [hr, hs (by unfold selfR; omega) "area" rfl]; exact h.r28 hp

/-- The pcs at which no clause speaks of the CPU. -/
def quiet (pc : Nat) : Prop :=
  pc ≤ 12 ∨ (19 ≤ pc ∧ pc ≤ 39) ∨ (42 ≤ pc ∧ pc ≤ 102) ∨ (107 ≤ pc ∧ pc ≤ 126) ∨
    (129 ≤ pc ∧ pc ≤ 132) ∨ pc = 138 ∨ 149 ≤ pc

instance : DecidablePred quiet := fun pc =>
  inferInstanceAs (Decidable (pc ≤ 12 ∨ (19 ≤ pc ∧ pc ≤ 39) ∨ (42 ≤ pc ∧ pc ≤ 102) ∨
    (107 ≤ pc ∧ pc ≤ 126) ∨ (129 ≤ pc ∧ pc ≤ 132) ∨ pc = 138 ∨ 149 ≤ pc))

theorem CpuF.quiet {g : Store} {c : Cpu} (hq : quiet c.pc) : CpuF g c := by
  unfold FpuLife.quiet at hq
  constructor <;> (intro hh; omega)

/-- The eight words of the floating-point state and the fork. -/
def fpuW (w : String) : Bool := w == "reg" || w == "owner" || fw w

theorem fpuW_of_fw {w : String} (h : fw w = true) : fpuW w = true := by
  unfold fpuW; rw [h]; simp

/-- A step that writes none of the eight words and neither starts nor
ends at a pc a clause names. -/
theorem FInv.quiet {s s' : Sys n} (hF : FInv s) (k : Fin n)
    (hg : ∀ w, fpuW w = true → ∀ i, s'.g w i = s.g w i)
    (ho : ∀ j, j ≠ k → s'.cpu j = s.cpu j)
    (hq : quiet (s.cpu k).pc) (hq' : quiet (s'.cpu k).pc)
    (hctx : ∀ τ, (s'.ctx τ).pc = 344 ∨ (s'.ctx τ).pc = 0) : FInv s' where
  cpu := fun j => by
    by_cases hjk : j = k
    · subst hjk; exact CpuF.quiet hq'
    · rw [ho j hjk]
      exact (hF.cpu j).congr (hg "reg" rfl _) (hg "owner" rfl _)
        (fun _ w hw => hg w (fpuW_of_fw hw) _) (fun _ w hw => hg w (fpuW_of_fw hw) _)
  area := fun τ => by
    rw [hg "area" rfl, hg "val" rfl]
    rcases hF.area τ with h | ⟨j, hd⟩
    · exact Or.inl h
    · have hjk : j ≠ k := fun e => by
        subst e; unfold dirty bdirty at hd; unfold FpuLife.quiet at hq; omega
      exact Or.inr ⟨j, by rw [ho j hjk]; exact hd⟩
  V := fun j τ h1 h2 => by
    rw [hg "owner" rfl] at h1; rw [hg "fcpu" rfl] at h2
    rw [hg "reg" rfl, hg "area" rfl]
    rcases hF.V j τ h1 h2 with h | hv
    · exact Or.inl h
    · have hjk : j ≠ k := fun e => by
        subst e; unfold vd vdirty at hv; unfold FpuLife.quiet at hq; omega
      exact Or.inr (by rw [ho j hjk]; exact hv)
  fork := fun τ h1 => by
    rw [hg "start" rfl] at h1
    rw [hg "sblk" rfl, hg "want" rfl]
    rcases hF.fork τ h1 with h | ⟨j, hf⟩
    · exact Or.inl h
    · have hjk : j ≠ k := fun e => by
        subst e; unfold forking at hf; unfold FpuLife.quiet at hq; omega
      exact Or.inr ⟨j, by rw [ho j hjk]; exact hf⟩
  ctx := hctx

/-- A step of CPU `k` to memory `g'` and record `c'`, the context
store unchanged: the invariant, from each clause's three ways. -/
theorem FInv.next {s : Sys n} (k : Fin n) (g' : Store) (c' : Cpu)
    (hcpu : ∀ j, j ≠ k → CpuF g' (s.cpu j)) (hk : CpuF g' c')
    (harea : ∀ τ, g' "area" τ = g' "val" τ ∨ dirty c' τ ∨ ∃ j, j ≠ k ∧ dirty (s.cpu j) τ)
    (hV : ∀ (j : Fin n) (τ : Nat), g' "owner" j.val = τ → g' "fcpu" τ = j.val + 1 →
      g' "reg" j.val = g' "area" τ ∨ (j = k ∧ vd c' τ) ∨ (j ≠ k ∧ vd (s.cpu j) τ))
    (hfork : ∀ τ, g' "start" τ = 1 →
      g' "sblk" τ = g' "want" τ ∨ forking c' τ ∨ ∃ j, j ≠ k ∧ forking (s.cpu j) τ)
    (hctx : ∀ τ, (s.ctx τ).pc = 344 ∨ (s.ctx τ).pc = 0) :
    FInv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } where
  cpu := fun j => by
    show CpuF g' (upd s.cpu k c' j)
    by_cases hjk : j = k
    · subst hjk; rw [upd_same]; exact hk
    · rw [upd_ne _ _ _ _ hjk]; exact hcpu j hjk
  area := fun τ => by
    rcases harea τ with h | h | ⟨j, hjk, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, by show dirty (upd s.cpu k c' k) τ; rw [upd_same]; exact h⟩
    · exact Or.inr ⟨j, by show dirty (upd s.cpu k c' j) τ; rw [upd_ne _ _ _ _ hjk]; exact h⟩
  V := fun j τ h1 h2 => by
    rcases hV j τ h1 h2 with h | ⟨rfl, h⟩ | ⟨hjk, h⟩
    · exact Or.inl h
    · exact Or.inr (by show vd (upd s.cpu j c' j) τ; rw [upd_same]; exact h)
    · exact Or.inr (by show vd (upd s.cpu k c' j) τ; rw [upd_ne _ _ _ _ hjk]; exact h)
  fork := fun τ h1 => by
    rcases hfork τ h1 with h | h | ⟨j, hjk, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, by show forking (upd s.cpu k c' k) τ; rw [upd_same]; exact h⟩
    · exact Or.inr ⟨j, by show forking (upd s.cpu k c' j) τ; rw [upd_ne _ _ _ _ hjk]; exact h⟩
  ctx := hctx

/-! ### The global clauses across a step that keeps their words -/

theorem FInv.area_keep {s : Sys n} (hF : FInv s) (k : Fin n) {g' : Store} {c' : Cpu}
    (ha : ∀ τ, g' "area" τ = s.g "area" τ) (hv : ∀ τ, g' "val" τ = s.g "val" τ)
    (hd : ∀ τ, dirty (s.cpu k) τ → dirty c' τ) :
    ∀ τ, g' "area" τ = g' "val" τ ∨ dirty c' τ ∨ ∃ j, j ≠ k ∧ dirty (s.cpu j) τ := by
  intro τ
  rw [ha, hv]
  rcases hF.area τ with h | ⟨j, hj⟩
  · exact Or.inl h
  · by_cases e : j = k
    · subst e; exact Or.inr (Or.inl (hd τ hj))
    · exact Or.inr (Or.inr ⟨j, e, hj⟩)

theorem FInv.V_keep {s : Sys n} (hF : FInv s) (k : Fin n) {g' : Store} {c' : Cpu}
    (ho : ∀ i, g' "owner" i = s.g "owner" i) (hf : ∀ τ, g' "fcpu" τ = s.g "fcpu" τ)
    (hr : ∀ i, g' "reg" i = s.g "reg" i) (ha : ∀ τ, g' "area" τ = s.g "area" τ)
    (hv : ∀ τ, vd (s.cpu k) τ → vd c' τ) :
    ∀ (j : Fin n) (τ : Nat), g' "owner" j.val = τ → g' "fcpu" τ = j.val + 1 →
      g' "reg" j.val = g' "area" τ ∨ (j = k ∧ vd c' τ) ∨ (j ≠ k ∧ vd (s.cpu j) τ) := by
  intro j τ h1 h2
  rw [ho] at h1; rw [hf] at h2; rw [hr, ha]
  rcases hF.V j τ h1 h2 with h | h
  · exact Or.inl h
  · by_cases e : j = k
    · subst e; exact Or.inr (Or.inl ⟨rfl, hv τ h⟩)
    · exact Or.inr (Or.inr ⟨e, h⟩)

theorem FInv.fork_keep {s : Sys n} (hF : FInv s) (k : Fin n) {g' : Store} {c' : Cpu}
    (h1 : ∀ τ, g' "start" τ = s.g "start" τ) (h2 : ∀ τ, g' "sblk" τ = s.g "sblk" τ)
    (h3 : ∀ τ, g' "want" τ = s.g "want" τ) (hf : ∀ τ, forking (s.cpu k) τ → forking c' τ) :
    ∀ τ, g' "start" τ = 1 →
      g' "sblk" τ = g' "want" τ ∨ forking c' τ ∨ ∃ j, j ≠ k ∧ forking (s.cpu j) τ := by
  intro τ hs
  rw [h1] at hs; rw [h2, h3]
  rcases hF.fork τ hs with h | ⟨j, hj⟩
  · exact Or.inl h
  · by_cases e : j = k
    · subst e; exact Or.inr (Or.inl (hf τ hj))
    · exact Or.inr (Or.inr ⟨j, e, hj⟩)

theorem FInv.area3 {s : Sys n} (hF : FInv s) (k : Fin n) (τ : Nat) :
    s.g "area" τ = s.g "val" τ ∨ dirty (s.cpu k) τ ∨ ∃ j, j ≠ k ∧ dirty (s.cpu j) τ := by
  rcases hF.area τ with h | ⟨j, hj⟩
  · exact Or.inl h
  · by_cases e : j = k
    · subst e; exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr ⟨j, e, hj⟩)

theorem FInv.V3 {s : Sys n} (hF : FInv s) (k j : Fin n) (τ : Nat)
    (h1 : s.g "owner" j.val = τ) (h2 : s.g "fcpu" τ = j.val + 1) :
    s.g "reg" j.val = s.g "area" τ ∨ (j = k ∧ vd (s.cpu k) τ) ∨ (j ≠ k ∧ vd (s.cpu j) τ) := by
  rcases hF.V j τ h1 h2 with h | h
  · exact Or.inl h
  · by_cases e : j = k
    · subst e; exact Or.inr (Or.inl ⟨rfl, h⟩)
    · exact Or.inr (Or.inr ⟨e, h⟩)

theorem FInv.fork3 {s : Sys n} (hF : FInv s) (k : Fin n) (τ : Nat) (hs : s.g "start" τ = 1) :
    s.g "sblk" τ = s.g "want" τ ∨ forking (s.cpu k) τ ∨ ∃ j, j ≠ k ∧ forking (s.cpu j) τ := by
  rcases hF.fork τ hs with h | ⟨j, hj⟩
  · exact Or.inl h
  · by_cases e : j = k
    · subst e; exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr ⟨j, e, hj⟩)

/-! ### Whose cells a store writes -/

theorem selfR_work {pc : Nat} (h : selfR pc) : inWork pc := by
  unfold selfR at h; unfold inWork; omega

/-- A store to the running thread's word: no other CPU's clause reads
it, the thread being on one CPU, RUNNING, and no thread_free's or
creator's record. -/
theorem others_self {s : Sys n} (hX : Facts s) (hF : FInv s) (k : Fin n)
    (hwk : inWork (s.cpu k).pc) (w : String) (hw : fw w = true) (x : Nat) :
    ∀ j, j ≠ k → CpuF (s.g.set w ((s.cpu k).l "self") x) (s.cpu j) := by
  intro j hjk
  have hrun := hX.sch.running k hwk
  have hnr : w ≠ "reg" := fun e => by subst e; revert hw; decide
  have hno : w ≠ "owner" := fun e => by subst e; revert hw; decide
  refine (hF.cpu j).congr (set_off _ (Ne.symm hnr) _ _ _) (set_off _ (Ne.symm hno) _ _ _)
    (fun hp w' _ => ?_) (fun hp w' _ => ?_)
  · have hne : (s.cpu j).l "self" ≠ (s.cpu k).l "self" := fun e =>
      hjk (hX.sch.uniq j k (selfR_work hp) hwk e)
    simp [Store.set_def, hne]
  · have hne : (s.cpu j).l "ct" ≠ (s.cpu k).l "self" := by
      unfold ctR at hp
      have hb : s.g "state" ((s.cpu j).l "ct") = BLOCKED := by
        rcases hp with hp | hp | hp
        · exact hX.rB j (by unfold inReset; omega)
        · exact hX.rB j (by unfold inReset; omega)
        · exact hX.cB j (by unfold inFork; omega)
      exact (run_ne_blk hrun hb).symm
    simp [Store.set_def, hne]

/-- A store to the CPU's own registers or owner. -/
theorem others_me {s : Sys n} (hX : Facts s) (hF : FInv s) (k : Fin n) (w : String)
    (hw : w = "reg" ∨ w = "owner") (x : Nat) :
    ∀ j, j ≠ k → CpuF (s.g.set w k.val x) (s.cpu j) := by
  intro j hjk
  have hid : (s.cpu j).id ≠ k.val := fun e => hjk (Fin.ext ((hX.sch.ids j).symm.trans e))
  refine (hF.cpu j).congr ?_ ?_ (fun _ w' hw' => ?_) (fun _ w' hw' => ?_)
  · simp [Store.set_def, hid]
  · simp [Store.set_def, hid]
  · have : w' ≠ w := by rcases hw with rfl | rfl <;> (intro e; subst e; revert hw'; decide)
    simp [Store.set_def, this]
  · have : w' ≠ w := by rcases hw with rfl | rfl <;> (intro e; subst e; revert hw'; decide)
    simp [Store.set_def, this]

/-- A store to the record in hand at thread_free's reset or at the
start block: no other CPU's clause reads it. -/
theorem others_ct {s : Sys n} (hX : Facts s) (hF : FInv s) (k : Fin n)
    (hk : inReset (s.cpu k).pc ∨ inFork (s.cpu k).pc) (w : String) (hw : fw w = true) (x : Nat) :
    ∀ j, j ≠ k → CpuF (s.g.set w ((s.cpu k).l "ct") x) (s.cpu j) := by
  intro j hjk
  have hbk : s.g "state" ((s.cpu k).l "ct") = BLOCKED := by
    rcases hk with hk | hk
    · exact hX.rB k hk
    · exact hX.cB k hk
  have hnr : w ≠ "reg" := fun e => by subst e; revert hw; decide
  have hno : w ≠ "owner" := fun e => by subst e; revert hw; decide
  refine (hF.cpu j).congr (set_off _ (Ne.symm hnr) _ _ _) (set_off _ (Ne.symm hno) _ _ _)
    (fun hp w' _ => ?_) (fun hp w' _ => ?_)
  · have hne : (s.cpu j).l "self" ≠ (s.cpu k).l "ct" :=
      run_ne_blk (hX.sch.running j (selfR_work hp)) hbk
    simp [Store.set_def, hne]
  · have hne : (s.cpu j).l "ct" ≠ (s.cpu k).l "ct" := by
      unfold ctR at hp
      have hj : inReset (s.cpu j).pc ∨ inFork (s.cpu j).pc := by
        unfold inReset inFork; omega
      rcases hk with hk | hk <;> rcases hj with hj | hj
      · exact fun _ => hjk (hX.rU j k hj hk)
      · exact hX.rC j k hk hj
      · exact fun e => hX.rC k j hj hk e.symm
      · exact fun e => hjk (hX.cU j k hj hk e)
    simp [Store.set_def, hne]

/-! ### What the invariant says of the running thread -/

/-- The area of the thread the CPU runs, outside its own windows. -/
theorem FInv.area_self {s : Sys n} (hX : Facts s) (hF : FInv s) (k : Fin n)
    (hwk : inWork (s.cpu k).pc) (hnb : ¬ bdirty (s.cpu k).pc) :
    s.g "area" ((s.cpu k).l "self") = s.g "val" ((s.cpu k).l "self") := by
  rcases hF.area ((s.cpu k).l "self") with h | ⟨j, hd⟩
  · exact h
  · rcases hd with ⟨hb, hs⟩ | ⟨hp, hc⟩
    · have : j = k := hX.sch.uniq j k (by unfold bdirty at hb; unfold inWork; omega) hwk hs
      subst this; exact absurd hb hnb
    · exact absurd hc.symm
        (run_ne_blk (hX.sch.running k hwk) (hX.rB j (by unfold inReset; omega)))

/-- Another thread's area, with the witness of its window not `k`. -/
theorem FInv.area_other {s : Sys n} (hF : FInv s) (k : Fin n) {τ : Nat}
    (hne : τ ≠ (s.cpu k).l "self") (h41 : (s.cpu k).pc ≠ 41) :
    s.g "area" τ = s.g "val" τ ∨ ∃ j, j ≠ k ∧ dirty (s.cpu j) τ := by
  rcases hF.area3 k τ with h | h | h
  · exact Or.inl h
  · rcases h with ⟨_, hs⟩ | ⟨hp, _⟩
    · exact absurd hs.symm hne
    · exact absurd hp h41
  · exact Or.inr h

theorem dirty_of {c : Cpu} {τ : Nat} (h : dirty c τ) (hb : ¬ bdirty c.pc) (h41 : c.pc ≠ 41) :
    False := by
  rcases h with ⟨hb', _⟩ | ⟨hp, _⟩
  · exact hb hb'
  · exact h41 hp

/-- After `constructor` on `CpuF`: the clauses whose pcs exclude the
new pc. -/
macro "cf_vac" : tactic => `(tactic| all_goals try (intro hh; dsimp only at hh; exfalso; omega))

/-! ### The loop's instructions and the others no clause names -/

/-- An instruction that writes none of the eight words, is no context
operation, and steps from and to no pc a clause names. -/
def genOK (p : Nat) : Bool :=
  match progL[p]? with
  | some ins =>
    decide (quiet p) &&
    (match ins.wref? with | some r => !fpuW r.name | none => true) &&
    (ins.nextPcs p).all (fun q => decide (quiet q)) &&
    (match ins with | .switch .. => false | .ctxinit .. => false | _ => true)
  | none => false

/-- The instructions argued one by one. -/
def handPc (p : Nat) : Prop :=
  (12 ≤ p ∧ p ≤ 18) ∨ (39 ≤ p ∧ p ≤ 41) ∨ (102 ≤ p ∧ p ≤ 106) ∨ (126 ≤ p ∧ p ≤ 128) ∨
    (132 ≤ p ∧ p ≤ 148)

instance : DecidablePred handPc := fun p =>
  inferInstanceAs (Decidable ((12 ≤ p ∧ p ≤ 18) ∨ (39 ≤ p ∧ p ≤ 41) ∨ (102 ≤ p ∧ p ≤ 106) ∨
    (126 ≤ p ∧ p ≤ 128) ∨ (132 ≤ p ∧ p ≤ 148)))

set_option maxRecDepth 100000 in
/-- Every instruction is one of those, or argued by hand, or the
prepared context, or the switch. -/
theorem gen_tbl : ∀ p, p < 400 → (genOK p || decide (handPc p) || p == 189 || p == 343) = true := by
  decide +kernel

theorem step_gen {c : Sys n} (hF : FInv c) (k : Fin n) (v : Nat)
    (h : genOK (c.cpu k).pc = true) : FInv (step prog c k v) := by
  unfold genOK at h
  cases hins : progL[(c.cpu k).pc]? with
  | none => rw [hins] at h; cases h
  | some ins =>
    rw [hins] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hq, hw⟩, hnx⟩, hnc⟩ := h
    have hins' : prog[(c.cpu k).pc]? = some ins := by rw [prog_eq]; exact hins
    have hs : ∀ a b, ins ≠ Instr.switch a b := by
      intro a b e; subst e; simp at hnc
    have hci : ∀ t p, ins ≠ Instr.ctxinit t p := by
      intro t p e; subst e; simp at hnc
    refine hF.quiet k ?_ ?_ hq ?_ ?_
    · intro w hfw i
      refine step_g_frame prog c k v hins' (fun r hr => ?_)
      rw [hr] at hw
      rintro ⟨e, -⟩
      subst e
      simp [hfw] at hw
    · intro j hjk; exact step_cpu_ne (prog := prog) c k j v hjk
    · have h1 := step_pc_mem (prog := prog) c k v hins' hs
      have h2 := List.all_eq_true.1 hnx _ h1
      simpa using h2
    · intro τ
      rw [step_exec prog c k v hins' hs hci]; exact hF.ctx τ

/-- The switch: the saved context resumes after it, and the resumed
one does. -/
theorem step_sw {c : Sys n} (hF : FInv c) (k : Fin n) (v : Nat)
    (hp : (c.cpu k).pc = 343) : FInv (step prog c k v) := by
  have hins : prog[(c.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hp]; exact Threads.Life2.at_343
  have hctx : ∀ τ, (upd c.ctx ((c.cpu k).l "cur") ⟨(c.cpu k).pc + 1, (c.cpu k).l⟩ τ).pc = 344 ∨
      (upd c.ctx ((c.cpu k).l "cur") ⟨(c.cpu k).pc + 1, (c.cpu k).l⟩ τ).pc = 0 := by
    intro τ
    by_cases e : τ = (c.cpu k).l "cur"
    · subst e; rw [upd_same]; left; show (c.cpu k).pc + 1 = 344; omega
    · rw [upd_ne _ _ _ _ e]; exact hF.ctx τ
  rw [Model.Switch.step_switch c k v hins]
  refine hF.quiet k (fun _ _ _ => rfl) (fun j hjk => upd_ne _ _ _ _ hjk)
    (by unfold FpuLife.quiet; omega) ?_ hctx
  show FpuLife.quiet (upd c.cpu k (Model.Switch.swTo c.ctx (c.cpu k) (.var "cur") (.var "next")) k).pc
  rw [upd_same]
  show FpuLife.quiet (upd c.ctx ((c.cpu k).l "cur") ⟨(c.cpu k).pc + 1, (c.cpu k).l⟩
    ((c.cpu k).l "next")).pc
  unfold FpuLife.quiet
  rcases hctx ((c.cpu k).l "next") with h | h <;> omega

/-- The prepared context begins after the switch. -/
theorem step_ci {c : Sys n} (hF : FInv c) (k : Fin n) (v : Nat)
    (hp : (c.cpu k).pc = 189) : FInv (step prog c k v) := by
  have hins : prog[(c.cpu k).pc]? = some (.ctxinit (.var "t") 344) := by
    rw [hp]; exact Threads.Life2.at_189
  rw [Model.Switch.step_ctxinit c k v hins]
  refine hF.quiet k (fun _ _ _ => rfl) (fun j hjk => upd_ne _ _ _ _ hjk)
    (by unfold FpuLife.quiet; omega) ?_ ?_
  · show FpuLife.quiet (upd c.cpu k { c.cpu k with pc := (c.cpu k).pc + 1 } k).pc
    rw [upd_same]; unfold FpuLife.quiet; show _ ≤ 12 ∨ _; simp only []; omega
  · intro τ
    show (upd c.ctx ((c.cpu k).l "t") ⟨344, (c.cpu k).l⟩ τ).pc = 344 ∨
      (upd c.ctx ((c.cpu k).l "t") ⟨344, (c.cpu k).l⟩ τ).pc = 0
    by_cases e : τ = (c.cpu k).l "t"
    · subst e; rw [upd_same]; exact Or.inl rfl
    · rw [upd_ne _ _ _ _ e]; exact hF.ctx τ

/-! ### The instructions a clause names -/

/-- A global clause whose words the step keeps, the CPU in none of
its windows before the step. -/
macro "vac" : tactic =>
  `(tactic| (intro τ hd; exfalso; simp only [dirty, vd, forking, bdirty, vdirty] at hd; omega))
/-- A word the step keeps. -/
macro "kept" : tactic =>
  `(tactic| first | exact fun _ => rfl | exact fun _ => set_off _ (by decide) _ _ _)

set_option hygiene false in
/-- A step that changes CPU `k`'s pc and locals only, from a pc in no
window: what is left is the CPU's own clauses. -/
macro "lstep" : tactic => `(tactic|
  refine FInv.next k _ _ (by exact fun j _ => hF.cpu j) ?_
    (by exact hF.area_keep k (by kept) (by kept) (by vac))
    (by exact hF.V_keep k (by kept) (by kept) (by kept) (by kept) (by vac))
    (by exact hF.fork_keep k (by kept) (by kept) (by kept) (by vac)) hF.ctx)

set_option hygiene false in
/-- The area clause across a step that keeps it, the CPU in no
window. -/
macro "akeep" : tactic => `(tactic| exact hF.area_keep k (by kept) (by kept) (by vac))
set_option hygiene false in
macro "vkeep" : tactic =>
  `(tactic| exact hF.V_keep k (by kept) (by kept) (by kept) (by kept) (by vac))
set_option hygiene false in
macro "fkeep" : tactic => `(tactic| exact hF.fork_keep k (by kept) (by kept) (by kept) (by vac))

/-- A new thread's first act. -/
theorem step_first {c : Sys n} (hX : Facts c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : 12 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 18) : FInv (step prog c k v) := by
  have hS := hX.sch
  have hc := hF.cpu k
  have hw : inWork (c.cpu k).pc := by unfold inWork; omega
  have hrun := hS.running k hw
  pc_cases (c.cpu k).pc : 12 .. 19 with hp
  · omega
  · fstep hp 12                                               -- 12 the flag read
    lstep
    constructor
    cf_vac
    · intro _; simp [upd_apply]
  · have hsb := hc.sb13 hp                                    -- 13 new?
    by_cases hb : (c.cpu k).l "sb" = 1
    · have hst : c.g "start" ((c.cpu k).l "self") = 1 := by rw [← hsb]; exact hb
      have hfs : c.g "sblk" ((c.cpu k).l "self") = c.g "want" ((c.cpu k).l "self") := by
        rcases hF.fork _ hst with h | ⟨j, hj⟩
        · exact h
        · exact absurd hj.2.symm
            (run_ne_blk hrun (hX.cB j (by unfold forking at hj; unfold inFork; omega)))
      have hcb : ((c.cpu k).l "sb" == 1) = true := by simp [hb]
      fstep hp 13
      simp only [hcb, ↓reduceIte]
      lstep
      constructor
      cf_vac
      · intro _; exact hfs
    · have hcb : ((c.cpu k).l "sb" == 1) = false := by simp [hb]
      fstep hp 13
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      lstep
      exact CpuF.quiet (by unfold FpuLife.quiet; (try dsimp only); omega)
  · have hfs := hc.fs (Or.inl hp)                             -- 14 the mark cleared
    fstep hp 14
    refine FInv.next k _ _ (others_self hX hF k hw "fcpu" rfl _) ?_ (by akeep) ?_ (by fkeep) hF.ctx
    · constructor
      cf_vac
      · intro _; rw [set_off _ (by decide), set_off _ (by decide)]; exact hfs
      · intro _; exact set_eq _ _ _ _
    · intro j τ h1 h2
      rw [set_off _ (by decide)] at h1
      rw [set_off _ (by decide), set_off _ (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e; simp [Store.set_def] at h2
      · rw [set_ne _ _ e] at h2
        rcases hF.V3 k j τ h1 h2 with h | ⟨_, hv⟩ | h
        · exact Or.inl h
        · exact absurd hv.1 (by unfold vdirty; omega)
        · exact Or.inr (Or.inr h)
  · have hfs := hc.fs (Or.inr hp)                             -- 15 the start block read
    have hcl := hc.fclr (Or.inl hp)
    fstep hp 15
    lstep
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hcl
    · intro _; simpa [upd_apply] using hfs
  · have hcl := hc.fclr (Or.inr hp)                           -- 16 into the area
    have him := hc.fim (Or.inl hp)
    fstep hp 16
    refine FInv.next k _ _ (others_self hX hF k hw "area" rfl _) ?_ ?_ ?_ (by fkeep) hF.ctx
    · constructor
      cf_vac
      · intro _; rw [set_off _ (by decide)]; exact him
      · intro _; exact set_eq _ _ _ _
    · intro τ
      by_cases e : τ = (c.cpu k).l "self"
      · exact Or.inr (Or.inl (Or.inl ⟨Or.inl rfl, e.symm⟩))
      · rw [set_ne _ _ e, set_off _ (w' := "val") (by decide)]
        rcases hF.area_other k e (by omega) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "reg") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e; omega
      · rw [set_ne _ _ e]
        rcases hF.V3 k j τ h1 h2 with h | ⟨_, hv⟩ | h
        · exact Or.inl h
        · exact absurd hv.1 (by unfold vdirty; omega)
        · exact Or.inr (Or.inr h)
  · have him := hc.fim (Or.inr hp)                            -- 17 the ghost follows
    have ha := hc.fa17 hp
    fstep hp 17
    refine FInv.next k _ _ (others_self hX hF k hw "val" rfl _) ?_ ?_ (by vkeep) (by fkeep) hF.ctx
    · constructor
      cf_vac
      · intro _; rw [set_off _ (w' := "want") (by decide), set_eq]; exact him
    · intro τ
      rw [set_off _ (w' := "area") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e; rw [set_eq]; exact Or.inl ha
      · rw [set_ne _ _ e]
        rcases hF.area_other k e (by omega) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  · fstep hp 18                                               -- 18 the flag cleared
    refine FInv.next k _ _ (others_self hX hF k hw "start" rfl _)
      (CpuF.quiet (by unfold FpuLife.quiet; (try dsimp only); omega)) (by akeep) (by vkeep) ?_ hF.ctx
    intro τ h1
    rw [set_off _ (w' := "sblk") (by decide), set_off _ (w' := "want") (by decide)]
    by_cases e : τ = (c.cpu k).l "self"
    · subst e; rw [set_eq] at h1; omega
    · rw [set_ne _ _ e] at h1
      rcases hF.fork3 k τ h1 with h | h | h
      · exact Or.inl h
      · exact absurd h.1 (by omega)
      · exact Or.inr (Or.inr h)
  · omega

/-- thread_free's reset of the record in hand. -/
theorem step_reset {c : Sys n} (hX : Facts c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : 39 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 41) : FInv (step prog c k v) := by
  have hc := hF.cpu k
  have hr : inReset (c.cpu k).pc := hh
  pc_cases (c.cpu k).pc : 39 .. 42 with hp
  · omega
  · fstep hp 39                                               -- 39 its mark
    refine FInv.next k _ _ (others_ct hX hF k (Or.inl hr) "fcpu" rfl _) ?_ (by akeep) ?_
      (by fkeep) hF.ctx
    · constructor
      cf_vac
      · intro _; exact set_eq _ _ _ _
    · intro j τ h1 h2
      rw [set_off _ (by decide)] at h1
      rw [set_off _ (by decide), set_off _ (by decide)]
      by_cases e : τ = (c.cpu k).l "ct"
      · subst e; simp [Store.set_def] at h2
      · rw [set_ne _ _ e] at h2
        rcases hF.V3 k j τ h1 h2 with h | ⟨_, hv⟩ | h
        · exact Or.inl h
        · exact absurd hv.1 (by unfold vdirty; omega)
        · exact Or.inr (Or.inr h)
  · have hcl := hc.rclr hp                                    -- 40 its area
    fstep hp 40
    refine FInv.next k _ _ (others_ct hX hF k (Or.inl hr) "area" rfl _) ?_ ?_ ?_ (by fkeep)
      hF.ctx
    · constructor
      cf_vac
      · intro _; exact set_eq _ _ _ _
    · intro τ
      by_cases e : τ = (c.cpu k).l "ct"
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, e.symm⟩))
      · rw [set_ne _ _ e, set_off _ (w' := "val") (by decide)]
        rcases hF.area3 k τ with h | h | h
        · exact Or.inl h
        · exact absurd h (fun h' => by unfold dirty bdirty at h'; omega)
        · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "reg") (by decide)]
      by_cases e : τ = (c.cpu k).l "ct"
      · subst e; omega
      · rw [set_ne _ _ e]
        rcases hF.V3 k j τ h1 h2 with h | ⟨_, hv⟩ | h
        · exact Or.inl h
        · exact absurd hv.1 (by unfold vdirty; omega)
        · exact Or.inr (Or.inr h)
  · have ha := hc.r41 hp                                      -- 41 its ghost
    fstep hp 41
    refine FInv.next k _ _ (others_ct hX hF k (Or.inl hr) "val" rfl _)
      (CpuF.quiet (by unfold FpuLife.quiet; (try dsimp only); omega)) ?_ (by vkeep) (by fkeep) hF.ctx
    intro τ
    rw [set_off _ (w' := "area") (by decide)]
    by_cases e : τ = (c.cpu k).l "ct"
    · subst e; rw [set_eq]; exact Or.inl ha
    · rw [set_ne _ _ e]
      rcases hF.area3 k τ with h | h | h
      · exact Or.inl h
      · rcases h with ⟨hb, _⟩ | ⟨_, h'⟩
        · exact absurd hb (by unfold bdirty; omega)
        · exact absurd h'.symm e
      · exact Or.inr (Or.inr h)
  · omega

/-- The start block: the maker's state, and its ghost. -/
theorem step_fork {c : Sys n} (hX : Facts c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : 102 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 106) : FInv (step prog c k v) := by
  have hc := hF.cpu k
  have hw : inWork (c.cpu k).pc := by unfold inWork; omega
  have hf : inFork (c.cpu k).pc := hh
  pc_cases (c.cpu k).pc : 102 .. 107 with hp
  · omega
  · have ha := hF.area_self hX k hw (by unfold bdirty; omega)   -- 102 the maker's area
    fstep hp 102
    lstep
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using ha
  · have him := hc.c103 hp                                    -- 103 into the start block
    fstep hp 103
    refine FInv.next k _ _ (others_ct hX hF k (Or.inr hf) "sblk" rfl _) ?_ (by akeep) (by vkeep) ?_
      hF.ctx
    · constructor
      cf_vac
      · intro _; rw [set_eq, set_off _ (by decide)]; exact him
    · intro τ h1
      rw [set_off _ (w' := "start") (by decide)] at h1
      rw [set_off _ (w' := "want") (by decide)]
      by_cases e : τ = (c.cpu k).l "ct"
      · exact Or.inr (Or.inl ⟨Or.inl rfl, e.symm⟩)
      · rw [set_ne _ _ e]
        rcases hF.fork3 k τ h1 with h | h | h
        · exact Or.inl h
        · exact absurd h.1 (by omega)
        · exact Or.inr (Or.inr h)
  · have hsb := hc.c104 (Or.inl hp)                           -- 104 the maker's ghost
    fstep hp 104
    refine FInv.next k _ _ (by exact fun j _ => hF.cpu j) ?_ (by akeep) (by vkeep)
      (by exact hF.fork_keep k (by kept) (by kept) (by kept)
            (fun τ h => ⟨Or.inr rfl, by simpa [upd_apply] using h.2⟩)) hF.ctx
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hsb
    · intro _; simp [upd_apply]
  · have hsb := hc.c104 (Or.inr hp)                           -- 105 into `want`
    have hgv := hc.c105 hp
    fstep hp 105
    refine FInv.next k _ _ (others_ct hX hF k (Or.inr hf) "want" rfl _) ?_ (by akeep) (by vkeep) ?_
      hF.ctx
    · constructor
      cf_vac
      · intro _; rw [set_off _ (w' := "sblk") (by decide), set_eq]; exact hsb.trans hgv.symm
    · intro τ h1
      rw [set_off _ (w' := "start") (by decide)] at h1
      rw [set_off _ (w' := "sblk") (by decide)]
      by_cases e : τ = (c.cpu k).l "ct"
      · subst e; rw [set_eq]; exact Or.inl (hsb.trans hgv.symm)
      · rw [set_ne _ _ e]
        rcases hF.fork3 k τ h1 with h | h | h
        · exact Or.inl h
        · exact absurd h.2.symm e
        · exact Or.inr (Or.inr h)
  · have h6 := hc.c106 hp                                     -- 106 the flag set
    fstep hp 106
    refine FInv.next k _ _ (others_ct hX hF k (Or.inr hf) "start" rfl _)
      (CpuF.quiet (by unfold FpuLife.quiet; (try dsimp only); omega)) (by akeep) (by vkeep) ?_ hF.ctx
    intro τ h1
    rw [set_off _ (w' := "sblk") (by decide), set_off _ (w' := "want") (by decide)]
    by_cases e : τ = (c.cpu k).l "ct"
    · subst e; exact Or.inl h6
    · rw [set_ne _ _ e] at h1
      rcases hF.fork3 k τ h1 with h | h | h
      · exact Or.inl h
      · exact absurd h.1 (by omega)
      · exact Or.inr (Or.inr h)
  · omega

/-- exec's write of the thread's own area: hal/fpu_loop.lean's
13..15. -/
theorem step_exec {c : Sys n} (hX : Facts c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : 126 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 128) : FInv (step prog c k v) := by
  have hc := hF.cpu k
  have hw : inWork (c.cpu k).pc := by unfold inWork; omega
  pc_cases (c.cpu k).pc : 126 .. 129 with hp
  · omega
  · fstep hp 126                                              -- 126 the writer clears its mark
    refine FInv.next k _ _ (others_self hX hF k hw "fcpu" rfl _) ?_ (by akeep) ?_ (by fkeep) hF.ctx
    · constructor
      cf_vac
      · intro _; exact set_eq _ _ _ _
    · intro j τ h1 h2
      rw [set_off _ (by decide)] at h1
      rw [set_off _ (by decide), set_off _ (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e; simp [Store.set_def] at h2
      · rw [set_ne _ _ e] at h2
        rcases hF.V3 k j τ h1 h2 with h | ⟨_, hv⟩ | h
        · exact Or.inl h
        · exact absurd hv.1 (by unfold vdirty; omega)
        · exact Or.inr (Or.inr h)
  · have hclr := hc.clr (Or.inl hp)                           -- 127 the image into the area
    fstep hp 127
    refine FInv.next k _ _ (others_self hX hF k hw "area" rfl _) ?_ ?_ ?_ (by fkeep) hF.ctx
    · constructor
      cf_vac
      · intro _; rw [set_off _ (by decide)]; exact hclr
      · intro _; exact set_eq _ _ _ _
    · intro τ
      by_cases e : τ = (c.cpu k).l "self"
      · exact Or.inr (Or.inl (Or.inl ⟨Or.inr (Or.inl rfl), e.symm⟩))
      · rw [set_ne _ _ e, set_off _ (w' := "val") (by decide)]
        rcases hF.area_other k e (by omega) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "reg") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e; omega
      · rw [set_ne _ _ e]
        rcases hF.V3 k j τ h1 h2 with h | ⟨_, hv⟩ | h
        · exact Or.inl h
        · exact absurd hv.1 (by unfold vdirty; omega)
        · exact Or.inr (Or.inr h)
  · have ha := hc.a15 hp                                      -- 128 the ghost follows
    fstep hp 128
    refine FInv.next k _ _ (others_self hX hF k hw "val" rfl _)
      (CpuF.quiet (by unfold FpuLife.quiet; (try dsimp only); omega)) ?_ (by vkeep) (by fkeep) hF.ctx
    intro τ
    rw [set_off _ (w' := "area") (by decide)]
    by_cases e : τ = (c.cpu k).l "self"
    · subst e; rw [set_eq]; exact Or.inl ha
    · rw [set_ne _ _ e]
      rcases hF.area_other k e (by omega) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · omega

/-- The return to ring 3, ring 3 and the save: hal/fpu_loop.lean's
19..35. -/
theorem step_load {c : Sys n} (hX : Facts c) (hF : FInv c) (k : Fin n) (v : Nat)
    (hh : 132 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 148) : FInv (step prog c k v) := by
  have hS := hX.sch
  have hid := hS.ids k
  have hc := hF.cpu k
  have hw : inWork (c.cpu k).pc := by unfold inWork; omega
  have hme := hS.me k hw
  pc_cases (c.cpu k).pc : 132 .. 149 with hp
  · omega
  · fstep hp 132                                              -- 132 the owner read
    lstep
    constructor
    cf_vac
    · intro _; simp [upd_apply]
  · have ho := hc.oLoc (Or.inl hp)                            -- 133 the mark read
    fstep hp 133
    lstep
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using ho
    · intro _; simp [upd_apply]
  · have ho := hc.oLoc (Or.inr hp)                            -- 134 the test
    have hf := hc.fLoc hp
    by_cases hcnd : (c.cpu k).l "o" = (c.cpu k).l "self" ∧ (c.cpu k).l "f" = (c.cpu k).id + 1
    · have hcb : ((c.cpu k).l "o" == (c.cpu k).l "self" &&
          (c.cpu k).l "f" == (c.cpu k).id + 1) = true := by simpa using hcnd
      fstep hp 134; simp only [hcb, ↓reduceIte]
      lstep
      constructor
      cf_vac
      · intro _
        exact ⟨by rw [← ho]; exact hcnd.1, by rw [← hf]; exact hcnd.2⟩
    · have hcb : ((c.cpu k).l "o" == (c.cpu k).l "self" &&
          (c.cpu k).l "f" == (c.cpu k).id + 1) = false :=
        Bool.eq_false_iff.2 (fun h => hcnd (by simpa using h))
      fstep hp 134; simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      lstep
      exact CpuF.quiet (by unfold FpuLife.quiet; (try dsimp only); omega)
  · have hm := hc.marked (Or.inl ⟨by omega, by omega⟩)        -- 135 the skip
    fstep hp 135
    lstep
    constructor
    cf_vac
    · intro _; exact hm
  · have hm := hc.marked (Or.inl ⟨by omega, by omega⟩)        -- 136
    fstep hp 136
    lstep
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hm
  · have hm := hc.marked (Or.inl ⟨by omega, by omega⟩)        -- 137 skipped: the registers are the thread's
    have hreg : c.g "reg" (c.cpu k).id = c.g "val" ((c.cpu k).l "self") := by
      have h1 := hm.1; have h2 := hm.2
      rw [hid] at h1 h2 ⊢
      rcases hF.V k _ h1 h2 with h | ⟨hv, _⟩
      · exact h.trans (hF.area_self hX k hw (by unfold bdirty; omega))
      · exact absurd hv (by unfold vdirty; omega)
    fstep hp 137
    lstep
    constructor
    cf_vac
    · intro _; exact hreg
    · intro _; exact hm
  · fstep hp 138                                              -- 138 the owner set
    simp only [hid]
    refine FInv.next k _ _ (others_me hX hF k "owner" (Or.inr rfl) _) ?_ (by akeep) ?_ (by fkeep)
      hF.ctx
    · constructor
      cf_vac
      · intro _; exact set_eq _ _ _ _
    · intro j τ h1 h2
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "reg") (by decide), set_off _ (w' := "area") (by decide)]
      by_cases e : j = k
      · subst e
        rw [set_eq] at h1
        exact Or.inr (Or.inl ⟨rfl, Or.inl rfl, h1⟩)
      · have e' : j.val ≠ k.val := fun h => e (Fin.ext h)
        rw [set_ne _ _ e'] at h1
        rcases hF.V3 k j τ h1 h2 with h | ⟨hjk, _⟩ | h
        · exact Or.inl h
        · exact absurd hjk e
        · exact Or.inr (Or.inr h)
  · have ho := hc.own ⟨by omega, by omega⟩                    -- 139 the area read
    fstep hp 139
    refine FInv.next k _ _ (by exact fun j _ => hF.cpu j) ?_ (by akeep)
      (by exact hF.V_keep k (by kept) (by kept) (by kept) (by kept)
            (fun τ h => ⟨Or.inr (Or.inl rfl), by simpa [upd_apply] using h.2⟩))
      (by fkeep) hF.ctx
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using ho
    · intro _; simp [upd_apply]
  · have ho := hc.own ⟨by omega, by omega⟩                    -- 140 the registers loaded
    have ha := hc.a27 hp
    rw [hid] at ho
    fstep hp 140
    simp only [hid, hme]
    refine FInv.next k _ _ (others_me hX hF k "reg" (Or.inl rfl) _) ?_ (by akeep) ?_ (by fkeep)
      hF.ctx
    · constructor
      cf_vac
      · intro _; rw [set_off _ (by decide)]; exact ho
      · intro _; rw [set_eq, set_off _ (by decide)]; exact ha
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "area") (by decide)]
      by_cases e : j = k
      · subst e
        left; rw [set_eq, ← h1, ho]; exact ha
      · have e' : j.val ≠ k.val := fun h => e (Fin.ext h)
        rw [set_ne _ _ e']
        rcases hF.V3 k j τ h1 h2 with h | ⟨hjk, _⟩ | h
        · exact Or.inl h
        · exact absurd hjk e
        · exact Or.inr (Or.inr h)
  · have ho := hc.own ⟨by omega, by omega⟩                    -- 141 the mark set
    have hr := hc.r28 hp
    have hav := hF.area_self hX k hw (by unfold bdirty; omega)
    fstep hp 141
    refine FInv.next k _ _ (others_self hX hF k hw "fcpu" rfl _) ?_ (by akeep) ?_ (by fkeep) hF.ctx
    · constructor
      cf_vac
      · intro _
        rw [set_off _ (w' := "reg") (by decide), set_off _ (w' := "val") (by decide)]
        exact hr.trans hav
      · intro _
        exact ⟨by rw [set_off _ (by decide)]; exact ho, set_eq _ _ _ _⟩
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "reg") (by decide), set_off _ (w' := "area") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e
        rw [set_eq, hid] at h2
        have hjk : j = k := Fin.ext (by omega)
        subst hjk
        left; rw [← hid]; exact hr
      · rw [set_ne _ _ e] at h2
        rcases hF.V3 k j τ h1 h2 with h | ⟨_, hv⟩ | h
        · exact Or.inl h
        · exact absurd hv.1 (by unfold vdirty; omega)
        · exact Or.inr (Or.inr h)
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 142 SYSRETQ, IRETQ
    have hr := hc.r3 (Or.inl ⟨by omega, by omega⟩)
    fstep hp 142
    lstep
    constructor
    cf_vac
    · intro _; exact hr
    · intro _; exact hm
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 143 ring 3 computes
    have hr := hc.r3 (Or.inl ⟨by omega, by omega⟩)
    fstep hp 143
    lstep
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hr
    · intro _; simpa [upd_apply] using hm
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 144 and writes its registers
    rw [hid] at hm
    fstep hp 144
    simp only [hid, hme]
    refine FInv.next k _ _ (others_me hX hF k "reg" (Or.inl rfl) _) ?_ (by akeep) ?_ (by fkeep)
      hF.ctx
    · constructor
      cf_vac
      · intro _; exact set_eq _ _ _ _
      · intro _
        rw [set_off _ (w' := "owner") (by decide), set_off _ (w' := "fcpu") (by decide)]
        exact hm
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "area") (by decide)]
      by_cases e : j = k
      · subst e
        exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨by simp, by simp⟩), hm.1.symm.trans h1⟩)
      · have e' : j.val ≠ k.val := fun h => e (Fin.ext h)
        rw [set_ne _ _ e']
        rcases hF.V3 k j τ h1 h2 with h | ⟨hjk, _⟩ | h
        · exact Or.inl h
        · exact absurd hjk e
        · exact Or.inr (Or.inr h)
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 145 the ghost follows
    have hr := hc.r32 hp
    fstep hp 145
    refine FInv.next k _ _ (others_self hX hF k hw "val" rfl _) ?_ ?_ ?_ (by fkeep) hF.ctx
    · constructor
      cf_vac
      · intro _; rw [set_off _ (w' := "reg") (by decide), set_eq]; exact hr
      · intro _
        rw [set_off _ (w' := "owner") (by decide), set_off _ (w' := "fcpu") (by decide)]
        exact hm
    · intro τ
      rw [set_off _ (w' := "area") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · exact Or.inr (Or.inl (Or.inl ⟨Or.inr (Or.inr ⟨by simp, by simp⟩), e.symm⟩))
      · rw [set_ne _ _ e]
        rcases hF.area_other k e (by omega) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "reg") (by decide), set_off _ (w' := "area") (by decide)]
      rcases hF.V3 k j τ h1 h2 with h | ⟨hjk, _, hs⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hjk, Or.inr (Or.inr ⟨by simp, by simp⟩), hs⟩)
      · exact Or.inr (Or.inr h)
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 146 SYSCALL, an interrupt
    have hr := hc.r3 (Or.inr ⟨by omega, by omega⟩)
    fstep hp 146
    refine FInv.next k _ _ (by exact fun j _ => hF.cpu j) ?_
      (by exact hF.area_keep k (by kept) (by kept)
            (fun τ h => Or.inl ⟨Or.inr (Or.inr ⟨by simp, by simp⟩), by
              rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · omega⟩))
      (by exact hF.V_keep k (by kept) (by kept) (by kept) (by kept)
            (fun τ h => ⟨Or.inr (Or.inr ⟨by simp, by simp⟩), h.2⟩))
      (by fkeep) hF.ctx
    constructor
    cf_vac
    · intro _; exact hr
    · intro _; exact hm
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 147 the registers read
    have hr := hc.r3 (Or.inr ⟨by omega, by omega⟩)
    fstep hp 147
    refine FInv.next k _ _ (by exact fun j _ => hF.cpu j) ?_
      (by exact hF.area_keep k (by kept) (by kept)
            (fun τ h => Or.inl ⟨Or.inr (Or.inr ⟨by simp, by simp⟩), by
              rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · simpa [upd_apply] using h
              · omega⟩))
      (by exact hF.V_keep k (by kept) (by kept) (by kept) (by kept)
            (fun τ h => ⟨Or.inr (Or.inr ⟨by simp, by simp⟩),
              by simpa [upd_apply] using h.2⟩))
      (by fkeep) hF.ctx
    constructor
    cf_vac
    · intro _; simpa [upd_apply] using hr
    · intro _; simp [upd_apply, hme, hid]
    · intro _; simpa [upd_apply] using hm
  · have hm := hc.marked (Or.inr ⟨by omega, by omega⟩)        -- 148 saved
    have hr := hc.r3 (Or.inr ⟨by omega, by omega⟩)
    have hr35 := hc.r35 hp
    rw [hid] at hm hr hr35
    fstep hp 148
    refine FInv.next k _ _ (others_self hX hF k hw "area" rfl _)
      (CpuF.quiet (by unfold FpuLife.quiet; (try dsimp only); omega)) ?_ ?_ (by fkeep) hF.ctx
    · intro τ
      rw [set_off _ (w' := "val") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e; rw [set_eq]; exact Or.inl (hr35.trans hr)
      · rw [set_ne _ _ e]
        rcases hF.area_other k e (by omega) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · intro j τ h1 h2
      rw [set_off _ (w' := "owner") (by decide)] at h1
      rw [set_off _ (w' := "fcpu") (by decide)] at h2
      rw [set_off _ (w' := "reg") (by decide)]
      by_cases e : τ = (c.cpu k).l "self"
      · subst e
        have hjk : j = k := Fin.ext (by have := hm.2; omega)
        subst hjk
        left; rw [set_eq]; exact hr35.symm
      · rw [set_ne _ _ e]
        rcases hF.V3 k j τ h1 h2 with h | ⟨_, _, hs⟩ | h
        · exact Or.inl h
        · exact absurd hs.symm e
        · exact Or.inr (Or.inr h)
  · omega

/-- The invariant is kept by every step, given the facts. -/
theorem FInv_step {c : Sys n} (hX : Facts c) (hF : FInv c) (k : Fin n) (v : Nat) :
    FInv (step prog c k v) := by
  by_cases hlt : (c.cpu k).pc < 400
  · have htbl := gen_tbl _ hlt
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at htbl
    rcases htbl with ((hgen | hhand) | hp) | hp
    · exact step_gen hF k v hgen
    · unfold handPc at hhand
      rcases hhand with h | h | h | h | h
      · exact step_first hX hF k v h
      · exact step_reset hX hF k v h
      · exact step_fork hX hF k v h
      · exact step_exec hX hF k v h
      · exact step_load hX hF k v h
    · exact step_ci hF k v hp
    · exact step_sw hF k v hp
  · have hnone := prog_none (p := (c.cpu k).pc) (by omega)
    simp only [step, hnone]; exact hF

theorem FInv_init (n : Nat) : FInv (init n) where
  cpu := fun _ => CpuF.quiet (Or.inl (Nat.zero_le _))
  area := fun _ => Or.inl rfl
  V := fun k τ _ h2 => by
    have : (0 : Nat) = k.val + 1 := h2
    omega
  fork := fun τ h => by
    have : (0 : Nat) = 1 := h
    omega
  ctx := fun _ => Or.inr rfl

/-- The facts, and the invariant, of every state the program reaches. -/
theorem finv (hn : n ≤ Scheduler.Loop.NCPU) {c : Sys n} (h : Reach prog (init n) c) :
    Facts c ∧ FInv c := by
  induction h with
  | refl => exact ⟨facts hn Reach.refl, FInv_init n⟩
  | next k v hr ih => exact ⟨facts hn (Reach.next k v hr), FInv_step ih.1 ih.2 k v⟩

/-! ## The theorems

hal/fpu.lean's specification of the program in which threads are
made, exit and are recycled, the scheduler being scheduler/
whole2.lean's loop and the thread a CPU runs the one its control
block names. -/

section theorems
variable {c : Sys n}

/-- Ring 3: from the return (142) through the computation (143, 144)
and the crossing (146) to the save (147, 148). -/
def ring3 (pc : Nat) : Prop := (142 ≤ pc ∧ pc ≤ 144) ∨ (146 ≤ pc ∧ pc ≤ 148)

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

/-- No instruction but the four ghost stores writes `val`. -/
def valFree (p : Nat) : Bool :=
  match progL[p]? with
  | some ins => (match ins.wref? with | some r => r.name != "val" | none => true)
  | none => true

set_option maxRecDepth 100000 in
theorem val_tbl : ∀ p, p < 400 → (valFree p || p == 17 || p == 41 || p == 128 || p == 145) = true := by
  decide +kernel

/-- **A thread's register file is its own.** A step changes `val[τ]`
only if it is the ghost of the running thread's own write of its area
(its first act, 17; exec's reset, the reset at a signal's delivery,
rt_sigreturn's image, 128) or of ring 3's write of its registers
(145), by the CPU whose control block names `τ`; or the ghost of
thread_free's reset (41) of a record that is BLOCKED and that no CPU
runs. -/
theorem val_step_life (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (k : Fin n) (v : Nat) (τ : Nat) :
    (step prog c k v).g "val" τ = c.g "val" τ ∨
      (((c.cpu k).pc = 17 ∨ (c.cpu k).pc = 128 ∨ (c.cpu k).pc = 145) ∧
        c.g "current" k.val = τ) ∨
      ((c.cpu k).pc = 41 ∧ (c.cpu k).l "ct" = τ ∧ c.g "state" τ = BLOCKED) := by
  have hX := facts hn h
  by_cases hlt : (c.cpu k).pc < 400
  · have ht := val_tbl _ hlt
    simp only [Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with (((hfree | hp) | hp) | hp) | hp
    · left
      unfold valFree at hfree
      cases hins : progL[(c.cpu k).pc]? with
      | none =>
        have : prog[(c.cpu k).pc]? = none := by rw [prog_eq]; exact hins
        simp only [step, this]
      | some ins =>
        rw [hins] at hfree
        have hins' : prog[(c.cpu k).pc]? = some ins := by rw [prog_eq]; exact hins
        refine step_g_frame prog c k v hins' (fun r hr => ?_)
        simp only [hr] at hfree
        rintro ⟨e, -⟩
        simp [← e] at hfree
    · by_cases e : τ = (c.cpu k).l "self"
      · exact Or.inr (Or.inl ⟨Or.inl hp,
          by rw [hX.sch.cur k (by unfold inWork; omega)]; exact e.symm⟩)
      · left; fstep hp 17; exact set_ne _ _ e _
    · by_cases e : τ = (c.cpu k).l "ct"
      · exact Or.inr (Or.inr ⟨hp, e.symm, by rw [e]; exact hX.rB k (by unfold inReset; omega)⟩)
      · left; fstep hp 41; exact set_ne _ _ e _
    · by_cases e : τ = (c.cpu k).l "self"
      · exact Or.inr (Or.inl ⟨Or.inr (Or.inl hp),
          by rw [hX.sch.cur k (by unfold inWork; omega)]; exact e.symm⟩)
      · left; fstep hp 128; exact set_ne _ _ e _
    · by_cases e : τ = (c.cpu k).l "self"
      · exact Or.inr (Or.inl ⟨Or.inr (Or.inr hp),
          by rw [hX.sch.cur k (by unfold inWork; omega)]; exact e.symm⟩)
      · left; fstep hp 145; exact set_ne _ _ e _
  · left
    have hnone := prog_none (p := (c.cpu k).pc) (by omega)
    simp only [step, hnone]

end theorems

/-! No `sorry` and no axiom of this tree beneath the theorems. -/

/-- info: 'Arch.FpuLife.finv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finv

/-- info: 'Arch.FpuLife.user_registers_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms user_registers_life

/-- info: 'Arch.FpuLife.area_is_state_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms area_is_state_life

/-- info: 'Arch.FpuLife.off_cpu_saved_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms off_cpu_saved_life

/-- info: 'Arch.FpuLife.skip_sound_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skip_sound_life

/-- info: 'Arch.FpuLife.fork_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fork_state

/-- info: 'Arch.FpuLife.start_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms start_block

/-- info: 'Arch.FpuLife.val_step_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms val_step_life

end Arch.FpuLife
