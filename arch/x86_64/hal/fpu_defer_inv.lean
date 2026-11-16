-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics
import model.Sim
import arch.x86_64.hal.fpu_defer

/-!
# arch/x86_64/hal/fpu_defer_inv.lean

The FPU save deferred to the switch: the invariant of the
floating-point words in hal/fpu_defer.lean's program, and the
theorems. PLAN.md, item 12 and row S4, grain (8).

## What kind of refinement this is

hal/fpu_lazy.lean's program refines hal/fpu_entry.lean's by a
projection: the same registers, areas and ghosts, the load skipped
where it changes nothing. The deferred save is not a projection of
either: a thread's area is stale from its first instruction in ring 3
to the next forced save, which is the point of it. What takes the
area's place in the specification is the *state function*: a thread's
state is the registers of the CPU that holds it (its owner word and
the thread's mark name each other), else its area. `FInv` says the
state function is the ghost `val`:

* `V`: a CPU that holds a thread has the thread's state in its
  registers, outside two windows of that thread's own (the load,
  between the owner's store and the registers'; ring 3, between its
  write of the registers and the ghost's).
* `area`: a thread's area is its state unless the CPU that runs it
  holds it, or is between a whole write of the area and the ghost's.
  So a stale area is of a thread that is running, on the CPU whose
  registers have it: nobody else can need it.

and `CpuF` what each instruction of the work and of the hook needs:
after `sync` the area is the state (`syn`: at the mark's clear, at the
read, at the switch); in ring 3 the registers are the thread's own
and the CPU holds no other thread's (`r3`, `marked`). The invariant is
proved of the program directly, as hal/fpu_loop.lean's is: the loop's
instructions keep it by one argument (`gen_tbl`, `step_gen`: none
writes one of the five words, names a pc of a clause, or changes
which thread the CPU runs), the switch because the outgoing thread
was just synced (`step_sw`), and the work's and the hook's
instructions one by one.

## The theorems

hal/fpu.lean's specification, with the real scheduler and no save at
the entry:

* `user_registers_defer`: a CPU in ring 3 has in its registers the
  state of the thread its `current` names; and
  `no_other_in_ring3`: its owner word and that thread's mark name
  each other, so the registers are no other thread's.
* `state_is_val`: the state function, of every thread.
* `read_is_state`: what a kernel read of the calling thread's area
  copies out (a signal frame, clone's start block) is its state.
* `switch_saved`, `off_cpu_saved`: at the switch the outgoing thread's
  area is its state, and so is the area of every thread that is not
  RUNNING: what the CPU that next resumes it will load.
* `skip_sound_defer`: where the return loads nothing the registers
  are the thread's state already.
* `val_step_defer`: a step changes `val[t]` only if it is the ghost
  of ring 3's write (61) or of the kernel's whole write of the running
  thread's own area (21, 33), by the CPU whose `current` is `t`.

Under x86-TSO: hal/fpu_defer_tso.lean. hal/fpu_defer_sim.py runs the
program on executions and checks every clause of `CpuF`, `FInv` and
`Sched` after every step; a forced save dropped or misplaced breaks
`read_is_state` there.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Arch.FpuDefer
open Model

variable {n : Nat}

/-! ## The invariant -/

/-- The pcs at which no clause speaks of the CPU. -/
def quiet (pc : Nat) : Prop :=
  pc ≤ 13 ∨ (22 ≤ pc ∧ pc ≤ 25) ∨ (34 ≤ pc ∧ pc ≤ 36) ∨ (45 ≤ pc ∧ pc ≤ 48) ∨
    (64 ≤ pc ∧ pc ≤ 249) ∨ pc = 256 ∨ 258 ≤ pc
/-- Between a whole write of the area and the ghost's. -/
def bdirty (pc : Nat) : Prop := pc = 21 ∨ pc = 33
/-- Where a CPU that holds a thread does not have its state in its
registers: inside the load, and between ring 3's write and the
ghost's. -/
def vdirty (pc : Nat) : Prop := pc = 55 ∨ pc = 56 ∨ pc = 61

/-- The per-CPU clauses. A `sync` is six instructions from 13, 25, 36
(of `self`) and 249 (of `cur`, which is `self` there). -/
structure CpuF (g : Store) (c : Cpu) : Prop where
  soLoc : ((14 ≤ c.pc ∧ c.pc ≤ 15) ∨ (26 ≤ c.pc ∧ c.pc ≤ 27) ∨ (37 ≤ c.pc ∧ c.pc ≤ 38) ∨
    (250 ≤ c.pc ∧ c.pc ≤ 251)) → c.l "so" = g "owner" c.id
  sfLoc : (c.pc = 15 ∨ c.pc = 27 ∨ c.pc = 38 ∨ c.pc = 251) → c.l "sf" = g "fcpu" (c.l "self")
  /-- The test passed: this CPU holds the thread. -/
  sv : ((16 ≤ c.pc ∧ c.pc ≤ 17) ∨ (28 ≤ c.pc ∧ c.pc ≤ 29) ∨ (39 ≤ c.pc ∧ c.pc ≤ 40) ∨
    (252 ≤ c.pc ∧ c.pc ≤ 253)) → g "owner" c.id = c.l "self" ∧ g "fcpu" (c.l "self") = c.id + 1
  srLoc : (c.pc = 17 ∨ c.pc = 29 ∨ c.pc = 40 ∨ c.pc = 253) → c.l "sr" = g "reg" c.id
  /-- After `sync`: the area is the state, to the mark's clear, the
  read, the switch. -/
  syn : ((18 ≤ c.pc ∧ c.pc ≤ 19) ∨ (30 ≤ c.pc ∧ c.pc ≤ 31) ∨ (41 ≤ c.pc ∧ c.pc ≤ 43) ∨
    (254 ≤ c.pc ∧ c.pc ≤ 255)) → g "area" (c.l "self") = g "val" (c.l "self")
  clr : ((20 ≤ c.pc ∧ c.pc ≤ 21) ∨ (32 ≤ c.pc ∧ c.pc ≤ 33)) → g "fcpu" (c.l "self") = 0
  a21 : (c.pc = 21 ∨ c.pc = 33) → g "area" (c.l "self") = c.l "v"
  /-- What the read copies out is the thread's state. -/
  cp : c.pc = 44 → c.l "cp" = g "val" (c.l "self")
  oLoc : (c.pc = 49 ∨ c.pc = 50) → c.l "o" = g "owner" c.id
  fLoc : c.pc = 50 → c.l "f" = g "fcpu" (c.l "self")
  /-- The owner and the mark name each other from the test's success
  or the load's end, through ring 3, to the crossing back. -/
  marked : ((51 ≤ c.pc ∧ c.pc ≤ 53) ∨ (58 ≤ c.pc ∧ c.pc ≤ 63)) →
    g "owner" c.id = c.l "self" ∧ g "fcpu" (c.l "self") = c.id + 1
  /-- Ring 3: the registers are the thread's own. -/
  r3 : ((58 ≤ c.pc ∧ c.pc ≤ 60) ∨ (62 ≤ c.pc ∧ c.pc ≤ 63)) → g "reg" c.id = g "val" (c.l "self")
  r61 : c.pc = 61 → g "reg" c.id = c.l "v"
  /-- The test failed: the area is the state, and is what is loaded. -/
  fresh : (54 ≤ c.pc ∧ c.pc ≤ 57) → g "area" (c.l "self") = g "val" (c.l "self")
  own : (55 ≤ c.pc ∧ c.pc ≤ 57) → g "owner" c.id = c.l "self"
  a56 : c.pc = 56 → c.l "a" = g "val" (c.l "self")
  r57 : c.pc = 57 → g "reg" c.id = g "val" (c.l "self")
  /-- A fresh context about to name itself. -/
  f257 : c.pc = 257 → c.l "fresh" = 1

structure FInv (s : Sys n) : Prop where
  cpu : ∀ k, CpuF s.g (s.cpu k)
  /-- A thread's area is its state, unless the CPU that runs it holds
  it or is between a whole write and its ghost. -/
  area : ∀ τ, s.g "area" τ = s.g "val" τ ∨
    ∃ k : Fin n, 4 ≤ (s.cpu k).pc ∧ runC (s.cpu k) = τ ∧
      ((s.g "owner" k.val = τ ∧ s.g "fcpu" τ = k.val + 1) ∨ bdirty (s.cpu k).pc)
  /-- A CPU that holds a thread has its state in its registers. -/
  V : ∀ (k : Fin n) (τ : Nat), s.g "owner" k.val = τ → s.g "fcpu" τ = k.val + 1 →
    s.g "reg" k.val = s.g "val" τ ∨ (vdirty (s.cpu k).pc ∧ runC (s.cpu k) = τ)
  /-- A saved context resumes after the switch (or is the unused
  initial one). -/
  ctx : ∀ τ, (s.ctx τ).pc = 256 ∨ (s.ctx τ).pc = 0

theorem CpuF.congr {g g' : Store} {c : Cpu} (h : CpuF g c)
    (hr : g' "reg" c.id = g "reg" c.id) (ho : g' "owner" c.id = g "owner" c.id)
    (hs : ((14 ≤ c.pc ∧ c.pc ≤ 63) ∨ (250 ≤ c.pc ∧ c.pc ≤ 255)) → ∀ w,
      (w = "val" ∨ w = "area" ∨ w = "fcpu") → g' w (c.l "self") = g w (c.l "self")) :
    CpuF g' c where
  soLoc := fun hp => by rw [ho]; exact h.soLoc hp
  sfLoc := fun hp => by rw [hs (by omega) "fcpu" (Or.inr (Or.inr rfl))]; exact h.sfLoc hp
  sv := fun hp => by rw [ho, hs (by omega) "fcpu" (Or.inr (Or.inr rfl))]; exact h.sv hp
  srLoc := fun hp => by rw [hr]; exact h.srLoc hp
  syn := fun hp => by
    rw [hs (by omega) "area" (Or.inr (Or.inl rfl)), hs (by omega) "val" (Or.inl rfl)]
    exact h.syn hp
  clr := fun hp => by rw [hs (by omega) "fcpu" (Or.inr (Or.inr rfl))]; exact h.clr hp
  a21 := fun hp => by rw [hs (by omega) "area" (Or.inr (Or.inl rfl))]; exact h.a21 hp
  cp := fun hp => by rw [hs (by omega) "val" (Or.inl rfl)]; exact h.cp hp
  oLoc := fun hp => by rw [ho]; exact h.oLoc hp
  fLoc := fun hp => by rw [hs (by omega) "fcpu" (Or.inr (Or.inr rfl))]; exact h.fLoc hp
  marked := fun hp => by
    rw [ho, hs (by omega) "fcpu" (Or.inr (Or.inr rfl))]; exact h.marked hp
  r3 := fun hp => by rw [hr, hs (by omega) "val" (Or.inl rfl)]; exact h.r3 hp
  r61 := fun hp => by rw [hr]; exact h.r61 hp
  fresh := fun hp => by
    rw [hs (by omega) "area" (Or.inr (Or.inl rfl)), hs (by omega) "val" (Or.inl rfl)]
    exact h.fresh hp
  own := fun hp => by rw [ho]; exact h.own hp
  a56 := fun hp => by rw [hs (by omega) "val" (Or.inl rfl)]; exact h.a56 hp
  r57 := fun hp => by rw [hr, hs (by omega) "val" (Or.inl rfl)]; exact h.r57 hp
  f257 := h.f257

theorem CpuF.quiet {g : Store} {c : Cpu} (hq : quiet c.pc) : CpuF g c := by
  unfold FpuDefer.quiet at hq
  constructor <;> (intro hh; omega)

/-- The five words, by name. -/
theorem five_cases {w : String} (h : fiveW w = true) :
    w = "reg" ∨ w = "area" ∨ w = "val" ∨ w = "owner" ∨ w = "fcpu" := by
  simp only [fiveW, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h | h) | h) | h) | h <;> simp [h]

/-- A step of CPU `k` that writes none of the five words, with what it
does to the two windows and to the thread the CPU runs. -/
theorem FInv.local {s : Sys n} (hF : FInv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hg : ∀ w, fiveW w = true → ∀ i, g' w i = s.g w i)
    (hk : CpuF g' c')
    (hrun : 4 ≤ (s.cpu k).pc → 4 ≤ c'.pc ∧ runC c' = runC (s.cpu k))
    (hb : bdirty (s.cpu k).pc → bdirty c'.pc)
    (hv : vdirty (s.cpu k).pc → vdirty c'.pc) :
    FInv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } where
  cpu := fun j => by
    show CpuF g' (upd s.cpu k c' j)
    by_cases hjk : j = k
    · subst hjk; rw [upd_same]; exact hk
    · rw [upd_ne _ _ _ _ hjk]
      exact (hF.cpu j).congr (hg "reg" rfl _) (hg "owner" rfl _)
        (fun _ w hw => by rcases hw with rfl | rfl | rfl <;> exact hg _ rfl _)
  area := fun τ => by
    show g' "area" τ = g' "val" τ ∨ ∃ j : Fin n, 4 ≤ (upd s.cpu k c' j).pc ∧
      runC (upd s.cpu k c' j) = τ ∧
      ((g' "owner" j.val = τ ∧ g' "fcpu" τ = j.val + 1) ∨ bdirty (upd s.cpu k c' j).pc)
    rw [hg "area" rfl, hg "val" rfl]
    rcases hF.area τ with h | ⟨j, h4, hr, hm⟩
    · exact Or.inl h
    · refine Or.inr ⟨j, ?_⟩
      rw [hg "owner" rfl, hg "fcpu" rfl]
      by_cases hjk : j = k
      · subst hjk; rw [upd_same]
        exact ⟨(hrun h4).1, (hrun h4).2.trans hr, hm.imp id hb⟩
      · rw [upd_ne _ _ _ _ hjk]; exact ⟨h4, hr, hm⟩
  V := fun j τ h1 h2 => by
    show g' "reg" j.val = g' "val" τ ∨
      (vdirty (upd s.cpu k c' j).pc ∧ runC (upd s.cpu k c' j) = τ)
    replace h1 : g' "owner" j.val = τ := h1
    replace h2 : g' "fcpu" τ = j.val + 1 := h2
    rw [hg "owner" rfl] at h1; rw [hg "fcpu" rfl] at h2
    rw [hg "reg" rfl, hg "val" rfl]
    rcases hF.V j τ h1 h2 with h | ⟨hvj, hr⟩
    · exact Or.inl h
    · refine Or.inr ?_
      by_cases hjk : j = k
      · subst hjk; rw [upd_same]
        exact ⟨hv hvj, (hrun (by unfold vdirty at hvj; omega)).2.trans hr⟩
      · rw [upd_ne _ _ _ _ hjk]; exact ⟨hvj, hr⟩
  ctx := hF.ctx

/-- A step that writes none of the five words and neither starts nor
ends at a pc a clause names. -/
theorem FInv.quiet {s s' : Sys n} (hF : FInv s) (k : Fin n)
    (hg : ∀ w, fiveW w = true → ∀ i, s'.g w i = s.g w i)
    (ho : ∀ j, j ≠ k → s'.cpu j = s.cpu j)
    (hq : quiet (s.cpu k).pc) (hq' : quiet (s'.cpu k).pc)
    (hrun : 4 ≤ (s.cpu k).pc → 4 ≤ (s'.cpu k).pc ∧ runC (s'.cpu k) = runC (s.cpu k))
    (hctx : ∀ τ, (s'.ctx τ).pc = 256 ∨ (s'.ctx τ).pc = 0) : FInv s' where
  cpu := fun j => by
    by_cases hjk : j = k
    · subst hjk; exact CpuF.quiet hq'
    · rw [ho j hjk]
      exact (hF.cpu j).congr (hg "reg" rfl _) (hg "owner" rfl _)
        (fun _ w hw => by rcases hw with rfl | rfl | rfl <;> exact hg _ rfl _)
  area := fun τ => by
    rw [hg "area" rfl, hg "val" rfl]
    rcases hF.area τ with h | ⟨j, h4, hr, hm⟩
    · exact Or.inl h
    · refine Or.inr ⟨j, ?_⟩
      rw [hg "owner" rfl, hg "fcpu" rfl]
      by_cases hjk : j = k
      · subst hjk
        refine ⟨(hrun h4).1, (hrun h4).2.trans hr, hm.imp id (fun hb => ?_)⟩
        unfold bdirty at hb; unfold FpuDefer.quiet at hq; omega
      · rw [ho j hjk]; exact ⟨h4, hr, hm⟩
  V := fun j τ h1 h2 => by
    rw [hg "owner" rfl] at h1; rw [hg "fcpu" rfl] at h2
    rw [hg "reg" rfl, hg "val" rfl]
    rcases hF.V j τ h1 h2 with h | ⟨hv, hr⟩
    · exact Or.inl h
    · have hjk : j ≠ k := fun e => by
        subst e; unfold vdirty at hv; unfold FpuDefer.quiet at hq; omega
      exact Or.inr (by rw [ho j hjk]; exact ⟨hv, hr⟩)
  ctx := hctx

/-- A write to word `w` leaves every other word alone. -/
theorem set_off (g : Store) {w w' : String} (h : w' ≠ w) (i x i' : Nat) :
    (g.set w i x) w' i' = g w' i' := by
  simp [Store.set_def, h]

/-- A write leaves the word's other indices alone. -/
theorem set_ne (g : Store) (w : String) {i i' : Nat} (h : i' ≠ i) (x : Nat) :
    (g.set w i x) w i' = g w i' := by
  simp [Store.set_def, h]

theorem set_eq (g : Store) (w : String) (i x : Nat) : (g.set w i x) w i = x := by
  simp [Store.set_def]

/-- A read of `w'[i']` across a write of `w[i]`, a different cell. -/
theorem set_other (g : Store) (w w' : String) (i i' x : Nat) (h : w' ≠ w ∨ i' ≠ i) :
    (g.set w i x) w' i' = g w' i' := by
  rcases h with h | h
  · exact set_off g h i x i'
  · by_cases hw : w' = w
    · subst hw; exact set_ne g _ h x
    · exact set_off g hw i x i'

/-- A store by CPU `k` to its own registers or owner, or to the area,
mark or ghost of the thread it runs. The other CPUs' clauses read none
of it (`Sched.uniq`), nor do the clauses of other threads; what is
said of the thread itself and of this CPU's pairs is the caller's. -/
theorem FInv.store {s : Sys n} (hS : Sched s) (hF : FInv s) (k : Fin n) (c' : Cpu)
    (w : String) (i x : Nat) (hpc : 4 ≤ (s.cpu k).pc)
    (hw : ((w = "reg" ∨ w = "owner") ∧ i = k.val) ∨
          ((w = "area" ∨ w = "fcpu" ∨ w = "val") ∧ i = runC (s.cpu k)))
    (hrun : 4 ≤ c'.pc ∧ runC c' = runC (s.cpu k))
    (hk : CpuF (s.g.set w i x) c')
    (harea : (s.g.set w i x) "area" (runC (s.cpu k)) = (s.g.set w i x) "val" (runC (s.cpu k)) ∨
      ((s.g.set w i x) "owner" k.val = runC (s.cpu k) ∧
        (s.g.set w i x) "fcpu" (runC (s.cpu k)) = k.val + 1) ∨ bdirty c'.pc)
    (hV : ∀ (j : Fin n) (τ : Nat), (τ = runC (s.cpu k) ∨ ((w = "reg" ∨ w = "owner") ∧ j = k)) →
      (s.g.set w i x) "owner" j.val = τ → (s.g.set w i x) "fcpu" τ = j.val + 1 →
      (s.g.set w i x) "reg" j.val = (s.g.set w i x) "val" τ ∨
        (j = k ∧ vdirty c'.pc ∧ τ = runC (s.cpu k))) :
    FInv { g := s.g.set w i x, cpu := upd s.cpu k c', ctx := s.ctx } := by
  -- what the write leaves alone
  have Hcpu : ∀ (w' : String) (j : Fin n), (w' = "reg" ∨ w' = "owner") → j ≠ k →
      (s.g.set w i x) w' j.val = s.g w' j.val := by
    intro w' j hw' hjk
    refine set_other _ _ _ _ _ _ ?_
    rcases hw with ⟨_, rfl⟩ | ⟨h, _⟩
    · exact Or.inr (fun e => hjk (Fin.ext e))
    · left; rcases h with rfl | rfl | rfl <;> rcases hw' with rfl | rfl <;> decide
  have Hth : ∀ (w' : String) (τ : Nat), (w' = "val" ∨ w' = "area" ∨ w' = "fcpu") →
      τ ≠ runC (s.cpu k) → (s.g.set w i x) w' τ = s.g w' τ := by
    intro w' τ hw' hτ
    refine set_other _ _ _ _ _ _ ?_
    rcases hw with ⟨h, _⟩ | ⟨_, rfl⟩
    · left; rcases h with rfl | rfl <;> rcases hw' with rfl | rfl | rfl <;> decide
    · exact Or.inr hτ
  refine ⟨fun j => ?_, fun τ => ?_, fun j τ h1 h2 => ?_, hF.ctx⟩
  · show CpuF (s.g.set w i x) (upd s.cpu k c' j)
    by_cases hjk : j = k
    · subst hjk; rw [upd_same]; exact hk
    · rw [upd_ne _ _ _ _ hjk]
      have hidj := hS.ids j
      refine (hF.cpu j).congr ?_ ?_ ?_
      · rw [hidj]; exact Hcpu "reg" j (Or.inl rfl) hjk
      · rw [hidj]; exact Hcpu "owner" j (Or.inr rfl) hjk
      · intro hp w' hw'
        refine Hth w' _ hw' (fun e => hjk (hS.uniq j k (by omega) ?_))
        rw [runC_self (c := s.cpu j) (by omega)]; exact e
  · show (s.g.set w i x) "area" τ = (s.g.set w i x) "val" τ ∨ ∃ j : Fin n,
      4 ≤ (upd s.cpu k c' j).pc ∧ runC (upd s.cpu k c' j) = τ ∧
      (((s.g.set w i x) "owner" j.val = τ ∧ (s.g.set w i x) "fcpu" τ = j.val + 1) ∨
        bdirty (upd s.cpu k c' j).pc)
    by_cases hτ : τ = runC (s.cpu k)
    · subst hτ
      rcases harea with h | h
      · exact Or.inl h
      · exact Or.inr ⟨k, by rw [upd_same]; exact ⟨hrun.1, hrun.2, h⟩⟩
    · rw [Hth "area" τ (Or.inr (Or.inl rfl)) hτ, Hth "val" τ (Or.inl rfl) hτ]
      rcases hF.area τ with h | ⟨j, h4, hr, hm⟩
      · exact Or.inl h
      · have hjk : j ≠ k := fun e => hτ (by subst e; exact hr.symm)
        refine Or.inr ⟨j, ?_⟩
        rw [upd_ne _ _ _ _ hjk, Hcpu "owner" j (Or.inr rfl) hjk,
          Hth "fcpu" τ (Or.inr (Or.inr rfl)) hτ]
        exact ⟨h4, hr, hm⟩
  · show (s.g.set w i x) "reg" j.val = (s.g.set w i x) "val" τ ∨
      (vdirty (upd s.cpu k c' j).pc ∧ runC (upd s.cpu k c' j) = τ)
    replace h1 : (s.g.set w i x) "owner" j.val = τ := h1
    replace h2 : (s.g.set w i x) "fcpu" τ = j.val + 1 := h2
    by_cases hc : τ = runC (s.cpu k) ∨ ((w = "reg" ∨ w = "owner") ∧ j = k)
    · rcases hV j τ hc h1 h2 with h | ⟨rfl, hv, hτ⟩
      · exact Or.inl h
      · exact Or.inr (by rw [upd_same]; exact ⟨hv, hrun.2.trans hτ.symm⟩)
    · have hτ : τ ≠ runC (s.cpu k) := fun e => hc (Or.inl e)
      have hjw : (w = "reg" ∨ w = "owner") → j ≠ k := fun hh e => hc (Or.inr ⟨hh, e⟩)
      have Hj : ∀ w' : String, (w' = "reg" ∨ w' = "owner") →
          (s.g.set w i x) w' j.val = s.g w' j.val := by
        intro w' hw'
        by_cases hjk : j = k
        · refine set_other _ _ _ _ _ _ (Or.inl ?_)
          rcases hw with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd hjk (hjw h)
          · rcases h with rfl | rfl | rfl <;> rcases hw' with rfl | rfl <;> decide
        · exact Hcpu w' j hw' hjk
      rw [Hj "owner" (Or.inr rfl)] at h1
      rw [Hth "fcpu" τ (Or.inr (Or.inr rfl)) hτ] at h2
      rw [Hj "reg" (Or.inl rfl), Hth "val" τ (Or.inl rfl) hτ]
      rcases hF.V j τ h1 h2 with h | ⟨hv, hr⟩
      · exact Or.inl h
      · have hjk : j ≠ k := fun e => hτ (by subst e; exact hr.symm)
        exact Or.inr (by rw [upd_ne _ _ _ _ hjk]; exact ⟨hv, hr⟩)

/-! ### What the invariant says of the running thread -/

/-- The area of the thread a CPU runs: its state, unless the CPU
holds the thread or is inside a whole write. -/
theorem FInv.area_self {s : Sys n} (hS : Sched s) (hF : FInv s) (k : Fin n) :
    s.g "area" (runC (s.cpu k)) = s.g "val" (runC (s.cpu k)) ∨
      (s.g "owner" k.val = runC (s.cpu k) ∧ s.g "fcpu" (runC (s.cpu k)) = k.val + 1) ∨
      bdirty (s.cpu k).pc := by
  rcases hF.area (runC (s.cpu k)) with h | ⟨j, h4, hr, hm⟩
  · exact Or.inl h
  · have : j = k := hS.uniq j k h4 hr
    subst this; exact Or.inr hm

/-- The CPUs that hold the thread CPU `k` runs: `k` alone can be in a
window. -/
theorem FInv.V_self {s : Sys n} (hS : Sched s) (hF : FInv s) (k j : Fin n)
    (h1 : s.g "owner" j.val = runC (s.cpu k)) (h2 : s.g "fcpu" (runC (s.cpu k)) = j.val + 1) :
    s.g "reg" j.val = s.g "val" (runC (s.cpu k)) ∨ (j = k ∧ vdirty (s.cpu k).pc) := by
  rcases hF.V j _ h1 h2 with h | ⟨hv, hr⟩
  · exact Or.inl h
  · have : j = k := hS.uniq j k (by unfold vdirty at hv; omega) hr
    subst this; exact Or.inr ⟨rfl, hv⟩

/-! ### The loop's instructions -/

/-- An instruction of the loop: it writes none of the five words, is
no context operation, steps to no pc a clause names, and leaves the
thread the CPU runs as it is. -/
def genOK (p : Nat) : Bool :=
  match progL[p]? with
  | some ins =>
    decide (p ≤ 13 ∨ (22 ≤ p ∧ p ≤ 25) ∨ (34 ≤ p ∧ p ≤ 36) ∨ (45 ≤ p ∧ p ≤ 48) ∨
      (64 ≤ p ∧ p ≤ 249) ∨ p = 256 ∨ 258 ≤ p) &&
    (match ins.wref? with | some r => !fiveW r.name | none => true) &&
    (ins.nextPcs p).all (fun q => decide (q ≤ 13 ∨ (22 ≤ q ∧ q ≤ 25) ∨ (34 ≤ q ∧ q ≤ 36) ∨
      (45 ≤ q ∧ q ≤ 48) ∨ (64 ≤ q ∧ q ≤ 249) ∨ q = 256 ∨ 258 ≤ q)) &&
    (match ins with | .switch .. => false | .ctxinit .. => false | _ => true) &&
    (decide (p < 4) ||
      (ins.def? != some "self" && decide (p ≠ 256) &&
        (ins.nextPcs p).all (fun q => decide (q ≠ 256 ∧ 4 ≤ q))))
  | none => false

set_option maxRecDepth 100000 in
/-- Every instruction is one of those, but the read of `current`, the
work's and the hook's that a clause names, the prepared context, the
switch and a context's first two. -/
theorem gen_tbl : ∀ p, p < 312 →
    (genOK p || decide (p = 7 ∨ (13 ≤ p ∧ p ≤ 21) ∨ (25 ≤ p ∧ p ≤ 33) ∨ (36 ≤ p ∧ p ≤ 44) ∨
      (48 ≤ p ∧ p ≤ 63) ∨ (249 ≤ p ∧ p ≤ 254) ∨ p = 256 ∨ p = 257) || p == 85 || p == 255)
      = true := by
  decide +kernel

theorem step_gen {c : Sys n} (hF : FInv c) (k : Fin n) (v : Nat)
    (h : genOK (c.cpu k).pc = true) : FInv (step prog c k v) := by
  unfold genOK at h
  cases hins : progL[(c.cpu k).pc]? with
  | none => rw [hins] at h; cases h
  | some ins =>
    rw [hins] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hq, hw⟩, hnx⟩, hnc⟩, hrun⟩ := h
    replace hq : quiet (c.cpu k).pc := by simpa [FpuDefer.quiet] using hq
    have hins' : prog[(c.cpu k).pc]? = some ins := by rw [prog_eq]; exact hins
    have hs : ∀ a b, ins ≠ Instr.switch a b := by
      intro a b e; subst e; simp at hnc
    have hci : ∀ t p, ins ≠ Instr.ctxinit t p := by
      intro t p e; subst e; simp at hnc
    have hmem := step_pc_mem (prog := prog) c k v hins' hs
    refine hF.quiet k ?_ ?_ hq ?_ ?_ ?_
    · intro w hfw i
      refine step_g_frame prog c k v hins' (fun r hr => ?_)
      rw [hr] at hw
      rintro ⟨e, -⟩
      subst e
      simp [hfw] at hw
    · intro j hjk; exact step_cpu_ne (prog := prog) c k j v hjk
    · have h2 := List.all_eq_true.1 hnx _ hmem
      simpa [FpuDefer.quiet] using h2
    · intro h4
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hrun
      rcases hrun with hlt | ⟨⟨hdef, hp⟩, hall⟩
      · omega
      · have h2 := List.all_eq_true.1 hall _ hmem
        simp only [decide_eq_true_eq] at h2
        have hq2 := List.all_eq_true.1 hnx _ hmem
        simp only [decide_eq_true_eq] at hq2
        refine ⟨h2.2, ?_⟩
        have hq1 := hq; unfold FpuDefer.quiet at hq1
        rw [runC_self (by omega), runC_self (by omega)]
        exact step_keeps_local prog c k v hins' hs hdef
    · intro τ
      rw [step_exec prog c k v hins' hs hci]; exact hF.ctx τ

/-- The switch: the outgoing thread was just synced, so its area is
its state; the saved context resumes after the switch, and the
resumed one does. -/
theorem step_sw {c : Sys n} (hF : FInv c) (k : Fin n) (v : Nat)
    (hp : (c.cpu k).pc = 255) : FInv (step prog c k v) := by
  have hins : prog[(c.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hp, prog_eq]; rfl
  have hsyn := (hF.cpu k).syn (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  have hrc : runC (c.cpu k) = (c.cpu k).l "self" := runC_self (by omega)
  have hctx : ∀ τ, (upd c.ctx ((c.cpu k).l "cur") ⟨(c.cpu k).pc + 1, (c.cpu k).l⟩ τ).pc = 256 ∨
      (upd c.ctx ((c.cpu k).l "cur") ⟨(c.cpu k).pc + 1, (c.cpu k).l⟩ τ).pc = 0 := by
    intro τ
    by_cases e : τ = (c.cpu k).l "cur"
    · subst e; rw [upd_same]; left; show (c.cpu k).pc + 1 = 256; omega
    · rw [upd_ne _ _ _ _ e]; exact hF.ctx τ
  have hland : FpuDefer.quiet (Model.Switch.swTo c.ctx (c.cpu k) (.var "cur") (.var "next")).pc := by
    show FpuDefer.quiet (upd c.ctx ((c.cpu k).l "cur") ⟨(c.cpu k).pc + 1, (c.cpu k).l⟩
      ((c.cpu k).l "next")).pc
    unfold FpuDefer.quiet
    rcases hctx ((c.cpu k).l "next") with h | h <;> omega
  rw [Model.Switch.step_switch c k v hins]
  refine ⟨fun j => ?_, fun τ => ?_, fun j τ h1 h2 => ?_, hctx⟩
  · show CpuF c.g (upd c.cpu k _ j)
    by_cases hjk : j = k
    · subst hjk; rw [upd_same]; exact CpuF.quiet hland
    · rw [upd_ne _ _ _ _ hjk]; exact hF.cpu j
  · show c.g "area" τ = c.g "val" τ ∨ ∃ j : Fin n, 4 ≤ (upd c.cpu k _ j).pc ∧
      runC (upd c.cpu k _ j) = τ ∧
      ((c.g "owner" j.val = τ ∧ c.g "fcpu" τ = j.val + 1) ∨ bdirty (upd c.cpu k _ j).pc)
    rcases hF.area τ with h | ⟨j, h4, hr, hm⟩
    · exact Or.inl h
    · by_cases hjk : j = k
      · subst hjk; left; rw [← hr, hrc]; exact hsyn
      · exact Or.inr ⟨j, by rw [upd_ne _ _ _ _ hjk]; exact ⟨h4, hr, hm⟩⟩
  · show c.g "reg" j.val = c.g "val" τ ∨
      (vdirty (upd c.cpu k _ j).pc ∧ runC (upd c.cpu k _ j) = τ)
    rcases hF.V j τ h1 h2 with h | ⟨hv, hr⟩
    · exact Or.inl h
    · have hjk : j ≠ k := fun e => by subst e; unfold vdirty at hv; omega
      exact Or.inr (by rw [upd_ne _ _ _ _ hjk]; exact ⟨hv, hr⟩)

/-- The prepared context begins after the switch. -/
theorem step_ci {c : Sys n} (hF : FInv c) (k : Fin n) (v : Nat)
    (hp : (c.cpu k).pc = 85) : FInv (step prog c k v) := by
  have hins : prog[(c.cpu k).pc]? = some (.ctxinit (.var "t") 256) := by
    rw [hp, prog_eq]; rfl
  rw [Model.Switch.step_ctxinit c k v hins]
  refine hF.quiet k (fun _ _ _ => rfl) (fun j hjk => upd_ne _ _ _ _ hjk)
    (by unfold FpuDefer.quiet; omega) ?_ ?_ ?_
  · show FpuDefer.quiet (upd c.cpu k { c.cpu k with pc := (c.cpu k).pc + 1 } k).pc
    rw [upd_same]; unfold FpuDefer.quiet; show _ ≤ 13 ∨ _; simp only []; omega
  · intro _
    show 4 ≤ (upd c.cpu k { c.cpu k with pc := (c.cpu k).pc + 1 } k).pc ∧
      runC (upd c.cpu k { c.cpu k with pc := (c.cpu k).pc + 1 } k) = runC (c.cpu k)
    rw [upd_same]
    refine ⟨by show 4 ≤ (c.cpu k).pc + 1; omega, ?_⟩
    rw [runC_self (by show (c.cpu k).pc + 1 ≠ 256 ∧ (c.cpu k).pc + 1 ≠ 257; omega),
      runC_self (by omega)]
  · intro τ
    show (upd c.ctx ((c.cpu k).l "t") ⟨256, (c.cpu k).l⟩ τ).pc = 256 ∨
      (upd c.ctx ((c.cpu k).l "t") ⟨256, (c.cpu k).l⟩ τ).pc = 0
    by_cases e : τ = (c.cpu k).l "t"
    · subst e; rw [upd_same]; exact Or.inl rfl
    · rw [upd_ne _ _ _ _ e]; exact hF.ctx τ

end Arch.FpuDefer
