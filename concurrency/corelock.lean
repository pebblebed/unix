-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO

/-!
# concurrency/corelock.lean

The core lock: a ticket spin lock with preemption disabled while held
(concurrency/INVARIANTS.md, "Core lock"). Written in the shared
language of `model/Lang.lean`, proved against `model/Sem.lean`, and
printed to `corelock.c`.

What is proved: mutual exclusion. In a system of any number of CPUs
each looping forever over acquire, critical section, release, no two
CPUs are in the critical section at the same time, under every
interleaving.

What is assumed beyond the model, stated once here:

* Tickets are natural numbers; in C they are uint64_t. The proof does
  not consider wrap. The emitted code compares tickets for equality
  only, so it is correct under wrap as long as fewer than 2^64
  acquisitions are outstanding, which is every machine.
* The proof is against the sequentially consistent semantics, and
  also holds under x86 total store order: the program has no plain
  store (every write is a fetch-add), so model/TSO.lean's
  `ReachT_storeFree` reduces TSO reachability to SC reachability and
  `mutual_exclusion_tso` follows. For aarch64 and riscv see those
  arch INVARIANTS files. The C
  uses acquire on the loads, release on the owner increment and
  acq_rel on the ticket fetch. For a ticket lock this is the standard
  and sufficient choice: the holder's critical-section writes are
  ordered before its release increment, and a waiter's acquire load
  that observes that increment orders them before the waiter's
  critical section.
* One thread per CPU. Preemption while holding is excluded by
  `preempt_disable`, which the model treats as a primitive with no
  effect because the model has nothing to preempt. That the primitive
  actually disables preemption is a Rely on the scheduler.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.CoreLock
open Model

/-! ## The program -/

/-- `corelock_acquire(l)`: take a ticket, spin until it is served.
Parametrised over the lock's two words and the two locals so that a
module which inlines the lock (scheduler/runqueue.lean) can name the
instance and keep its own locals apart. -/
def acquire (next owner : Ref) (tk cur : String) : Stmt :=
  .seq (.prim "preempt_disable")
  (.seq (.fetchAdd tk next (.lit 1))
  (.seq (.load cur owner)
        (.«while» (.ne (.var cur) (.var tk))
           (.seq (.prim "pause") (.load cur owner)))))

/-- `corelock_serve(l)`: the release's lock half. Serve the next
ticket and keep the preemption reference. Only the holder writes
`owner`, so a fetch-add by one is the same as a store of `t + 1` and
needs no local. On its own it is for the one lock that is released by
a different thread than took it: the sleep-queue lock a blocker holds
across the switch, served by the thread switched to, whose preemption
reference is the scheduler's (PLAN.md, "Blocking across CPUs"). -/
def serve (owner : Ref) : Stmt := .fetchAdd "_" owner (.lit 1)

/-- `corelock_release(l)`: serve the next ticket, then re-enable
preemption. -/
def release (owner : Ref) : Stmt :=
  .seq (serve owner) (.prim "preempt_enable")

/-- The instance this file proves and prints: one lock, scalar words. -/
def acquire1 : Stmt := acquire (Ref.scalar "next") (Ref.scalar "owner") "t" "cur"
def serve1 : Stmt := serve (Ref.scalar "owner")
def release1 : Stmt := release (Ref.scalar "owner")

/-- What every CPU in the proof runs, forever. -/
def test : Stmt := .«while» .tt (.seq acquire1 (.seq (.label "crit") release1))

def prog : List Instr := compile test 0

/-- The flat form, so pcs can be named in the invariant. -/
theorem prog_eq : prog =
    [ .br .tt 12,                               -- 0
      .prim "preempt_disable",                  -- 1
      .fetchAdd "t" (Ref.scalar "next") (.lit 1),   -- 2
      .load "cur" (Ref.scalar "owner"),             -- 3
      .br (.ne (.var "cur") (.var "t")) 8,      -- 4
      .prim "pause",                            -- 5
      .load "cur" (Ref.scalar "owner"),             -- 6
      .jmp 4,                                   -- 7
      .label "crit",                            -- 8
      .fetchAdd "_" (Ref.scalar "owner") (.lit 1),  -- 9
      .prim "preempt_enable",                   -- 10
      .jmp 0 ] := by                            -- 11
  decide

/-! ## The invariant -/

/-- Holding a ticket: from the fetch-add until the release. -/
def holding (pc : Nat) : Prop := 3 ≤ pc ∧ pc ≤ 9
/-- `cur` was read from `owner` and nothing of this CPU's ran since. -/
def freshCur (pc : Nat) : Prop := pc = 4 ∨ pc = 7
/-- In the critical section. -/
def inCrit (pc : Nat) : Prop := pc = 8 ∨ pc = 9

/-- What one CPU's state satisfies, given the globals. -/
def InvCpu (owner next : Nat) (c : Cpu) : Prop :=
  (holding c.pc → owner ≤ c.l "t" ∧ c.l "t" < next) ∧
  (freshCur c.pc → c.l "cur" ≤ owner) ∧
  (inCrit c.pc → c.l "t" = owner)

def Inv (s : Sys n) : Prop :=
  s.g "owner" 0 ≤ s.g "next" 0 ∧
  (∀ i, InvCpu (s.g "owner" 0) (s.g "next" 0) (s.cpu i)) ∧
  (∀ i j, i ≠ j → holding (s.cpu i).pc → holding (s.cpu j).pc →
     (s.cpu i).l "t" ≠ (s.cpu j).l "t")

/-- Mutual exclusion is a consequence of the invariant: two CPUs in
the critical section would hold the same ticket, `owner`. -/
theorem Inv.mutex {s : Sys n} (h : Inv s) (i j : Fin n) (hij : i ≠ j) :
    ¬ (inCrit (s.cpu i).pc ∧ inCrit (s.cpu j).pc) := by
  obtain ⟨-, h2, h3⟩ := h
  intro ⟨hi, hj⟩
  have hhi : holding (s.cpu i).pc := by unfold holding inCrit at *; omega
  have hhj : holding (s.cpu j).pc := by unfold holding inCrit at *; omega
  have := h3 i j hij hhi hhj
  have := (h2 i).2.2 hi
  have := (h2 j).2.2 hj
  omega

/-! ## Preservation -/

-- Name inequalities simp needs to see through `upd`.
@[simp] theorem cur_ne_t : ("cur" = "t") = False := by decide
@[simp] theorem t_ne_cur : ("t" = "cur") = False := by decide
@[simp] theorem t_ne_us : ("t" = "_") = False := by decide
@[simp] theorem cur_ne_us : ("cur" = "_") = False := by decide
@[simp] theorem owner_ne_next : ("owner" = "next") = False := by decide
@[simp] theorem next_ne_owner : ("next" = "owner") = False := by decide

theorem inv_init (n : Nat) : Inv (init n) := by
  refine ⟨Nat.le_refl _, fun i => ?_, fun i j _ hi _ => ?_⟩
  · simp [InvCpu, init, holding, freshCur, inCrit]
  · simp [init, holding] at hi

/-- Another CPU's view survives a ticket being taken. -/
theorem InvCpu.next_succ {c : Cpu} (h : InvCpu owner next c) :
    InvCpu owner (next + 1) c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, hF, hC⟩
  have := hH hh; omega

/-- Another CPU's view survives a release, given its ticket is not the
one being served. -/
theorem InvCpu.owner_succ {c : Cpu} (h : InvCpu owner next c)
    (hne : holding c.pc → c.l "t" ≠ owner) :
    InvCpu (owner + 1) next c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, fun hf => ?_, fun hc => ?_⟩
  · have := hH hh; have := hne hh; omega
  · have := hF hf; omega
  · have hh : holding c.pc := by unfold holding inCrit at *; omega
    have := hC hc; have := hne hh; omega

/-- A step that changes only CPU `k`, to `c'`, and leaves the globals
alone, preserves the invariant if `c'` satisfies its own clause and
keeps (or drops) `k`'s ticket. -/
theorem Inv.local {s : Sys n} (k : Fin n) (c' : Cpu) (h : Inv s)
    (hk' : InvCpu (s.g "owner" 0) (s.g "next" 0) c')
    (hold : holding c'.pc → holding (s.cpu k).pc ∧ c'.l "t" = (s.cpu k).l "t") :
    Inv { s with cpu := upd s.cpu k c' } := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i => ?_, fun i j hij hi hj => ?_⟩
  · by_cases hik : i = k
    · subst hik; simpa [upd_apply] using hk'
    · simpa [upd_apply, hik] using h2 i
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hik.trans hjk.symm) hij
    · subst hik
      simp [upd_apply, hjk] at hi hj ⊢
      obtain ⟨hh, ht⟩ := hold hi
      rw [ht]; exact h3 _ j hij hh hj
    · subst hjk
      simp [upd_apply, hik] at hi hj ⊢
      obtain ⟨hh, ht⟩ := hold hj
      rw [ht]; exact h3 i _ hij hi hh
    · simp [upd_apply, hik, hjk] at hi hj ⊢
      exact h3 i j hij hi hj

/-- Taking a ticket (pc 2): `k` gets `next`, which no holder has. -/
theorem Inv.take {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 2) :
    Inv { s with g := s.g.set "next" 0 (s.g "next" 0 + 1),
                 cpu := upd s.cpu k { s.cpu k with pc := 3, l := upd (s.cpu k).l "t" (s.g "next" 0) } } := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun i => ?_, fun i j hij hi hj => ?_⟩
  · simp [upd_apply, Store.set_def]; omega
  · by_cases hik : i = k
    · subst hik
      simp [upd_apply, Store.set_def, InvCpu, holding, freshCur, inCrit]
      omega
    · simpa [upd_apply, Store.set_def, hik] using (h2 i).next_succ
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hik.trans hjk.symm) hij
    · subst hik
      simp [upd_apply, hjk] at hi hj ⊢
      have := ((h2 j).1 hj).2; omega
    · subst hjk
      simp [upd_apply, hik] at hi hj ⊢
      have := ((h2 i).1 hi).2; omega
    · simp [upd_apply, hik, hjk] at hi hj ⊢
      exact h3 i j hij hi hj

/-- Serving the next ticket (pc 9): `k` held `owner`; every other
holder's ticket is above it. -/
theorem Inv.serve {s : Sys n} (k : Fin n) (h : Inv s) (hp : (s.cpu k).pc = 9) :
    Inv { s with g := s.g.set "owner" 0 (s.g "owner" 0 + 1),
                 cpu := upd s.cpu k { s.cpu k with pc := 10, l := upd (s.cpu k).l "_" (s.g "owner" 0) } } := by
  obtain ⟨h1, h2, h3⟩ := h
  have hkh : holding (s.cpu k).pc := by unfold holding; omega
  have hkc : (s.cpu k).l "t" = s.g "owner" 0 := (h2 k).2.2 (by unfold inCrit; omega)
  have hkn : (s.cpu k).l "t" < s.g "next" 0 := ((h2 k).1 hkh).2
  refine ⟨?_, fun i => ?_, fun i j hij hi hj => ?_⟩
  · simp [upd_apply, Store.set_def]; omega
  · by_cases hik : i = k
    · subst hik
      simp [upd_apply, Store.set_def, InvCpu, holding, freshCur, inCrit]
    · simp [upd_apply, Store.set_def, hik]
      apply (h2 i).owner_succ
      intro hh heq
      exact h3 i k hik hh hkh (heq.trans hkc.symm)
  · by_cases hik : i = k <;> by_cases hjk : j = k
    · exact absurd (hik.trans hjk.symm) hij
    · subst hik; simp [upd_apply, holding] at hi
    · subst hjk; simp [upd_apply, holding] at hj
    · simp [upd_apply, hik, hjk] at hi hj ⊢
      exact h3 i j hij hi hj

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  obtain ⟨hkH, hkF, hkC⟩ := h.2.1 k
  rcases (by omega : (s.cpu k).pc = 0 ∨ (s.cpu k).pc = 1 ∨ (s.cpu k).pc = 2 ∨
      (s.cpu k).pc = 3 ∨ (s.cpu k).pc = 4 ∨ (s.cpu k).pc = 5 ∨ (s.cpu k).pc = 6 ∨
      (s.cpu k).pc = 7 ∨ (s.cpu k).pc = 8 ∨ (s.cpu k).pc = 9 ∨ (s.cpu k).pc = 10 ∨
      (s.cpu k).pc = 11 ∨ 12 ≤ (s.cpu k).pc) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · -- 0: br tt 12 (always falls through)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 1 } } := by
      simp [step, prog_eq, hp, execInstr, Cond.eval, Ref.eval, Ref.scalar]
    rw [e]; refine Inv.local k _ h ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit]
    · simp [holding]
  · -- 1: preempt_disable
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 2 } } := by
      simp [step, prog_eq, hp, execInstr, Ref.eval, Ref.scalar]
    rw [e]; refine Inv.local k _ h ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit]
    · simp [holding]
  · -- 2: take a ticket
    have e : step prog s k v = { s with g := s.g.set "next" 0 (s.g "next" 0 + 1), cpu := upd s.cpu k { s.cpu k with pc := 3, l := upd (s.cpu k).l "t" (s.g "next" 0) } } := by
      simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.scalar]
    rw [e]; exact Inv.take k h hp
  · -- 3: cur = owner
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 4, l := upd (s.cpu k).l "cur" (s.g "owner" 0) } } := by
      simp [step, prog_eq, hp, execInstr, Ref.eval, Ref.scalar]
    have hH := hkH (by unfold holding; omega)
    rw [e]; refine Inv.local k _ h ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit, upd_apply]; omega
    · simp [holding, upd_apply] <;> omega
  · -- 4: branch on cur != t
    have hH := hkH (by unfold holding; omega)
    have hF := hkF (by unfold freshCur; omega)
    by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "t"
    · -- served: into the critical section
      have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 8 } } := by
        simp [step, prog_eq, hp, execInstr, Cond.eval, Expr.eval, Ref.eval, Ref.scalar, hc]
      rw [e]; refine Inv.local k _ h ?_ ?_
      · simp [InvCpu, holding, freshCur, inCrit]; omega
      · simp [holding] <;> omega
    · -- keep spinning
      have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 5 } } := by
        simp [step, prog_eq, hp, execInstr, Cond.eval, Expr.eval, Ref.eval, Ref.scalar, hc]
      rw [e]; refine Inv.local k _ h ?_ ?_
      · simp [InvCpu, holding, freshCur, inCrit]; omega
      · simp [holding] <;> omega
  · -- 5: pause
    have hH := hkH (by unfold holding; omega)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 6 } } := by
      simp [step, prog_eq, hp, execInstr, Ref.eval, Ref.scalar]
    rw [e]; refine Inv.local k _ h ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit]; omega
    · simp [holding] <;> omega
  · -- 6: cur = owner, again
    have hH := hkH (by unfold holding; omega)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 7, l := upd (s.cpu k).l "cur" (s.g "owner" 0) } } := by
      simp [step, prog_eq, hp, execInstr, Ref.eval, Ref.scalar]
    rw [e]; refine Inv.local k _ h ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit, upd_apply]; omega
    · simp [holding, upd_apply] <;> omega
  · -- 7: back to the branch
    have hH := hkH (by unfold holding; omega)
    have hF := hkF (by unfold freshCur; omega)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 4 } } := by
      simp [step, prog_eq, hp, execInstr, Ref.eval, Ref.scalar]
    rw [e]; refine Inv.local k _ h ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit]; omega
    · simp [holding] <;> omega
  · -- 8: the critical section label
    have hH := hkH (by unfold holding; omega)
    have hC := hkC (by unfold inCrit; omega)
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 9 } } := by
      simp [step, prog_eq, hp, execInstr, Ref.eval, Ref.scalar]
    rw [e]; refine Inv.local k _ h ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit]; omega
    · simp [holding] <;> omega
  · -- 9: serve the next ticket
    have e : step prog s k v = { s with g := s.g.set "owner" 0 (s.g "owner" 0 + 1), cpu := upd s.cpu k { s.cpu k with pc := 10, l := upd (s.cpu k).l "_" (s.g "owner" 0) } } := by
      simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.scalar]
    rw [e]; exact Inv.serve k h hp
  · -- 10: preempt_enable
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 11 } } := by
      simp [step, prog_eq, hp, execInstr, Ref.eval, Ref.scalar]
    rw [e]; refine Inv.local k _ h ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit]
    · simp [holding]
  · -- 11: loop
    have e : step prog s k v = { s with cpu := upd s.cpu k { s.cpu k with pc := 0 } } := by
      simp [step, prog_eq, hp, execInstr, Ref.eval, Ref.scalar]
    rw [e]; refine Inv.local k _ h ?_ ?_
    · simp [InvCpu, holding, freshCur, inCrit]
    · simp [holding]
  · -- off the end: halted, nothing changes
    have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [step, hnone]; exact h

/-! ## The theorem -/

/-- In every reachable state of any number of CPUs, no two are in the
critical section. -/
theorem mutual_exclusion (n : Nat) {s : Sys n} (h : Reach prog (init n) s)
    (i j : Fin n) (hij : i ≠ j) :
    ¬ (inCrit (s.cpu i).pc ∧ inCrit (s.cpu j).pc) :=
  (Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h).mutex i j hij

/-- info: 'Concurrency.CoreLock.mutual_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion

/-- Every write in the lock is a read-modify-write. -/
theorem prog_storeFree : storeFree prog = true := by decide

/-- Mutual exclusion under x86 total store order, by reduction. -/
theorem mutual_exclusion_tso (n : Nat) {s : SysT n} (h : ReachT prog (initT n) s)
    (i j : Fin n) (hij : i ≠ j) :
    ¬ (inCrit (s.cpu i).pc ∧ inCrit (s.cpu j).pc) :=
  mutual_exclusion n (ReachT_storeFree prog_storeFree h).1 i j hij

/-- info: 'Concurrency.CoreLock.mutual_exclusion_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion_tso

/-! ## Emitting C -/

def ctx : Ctx where
  global := fun g => s!"l->{g}"
  prim   := fun p => s!"{p}()"

def acquireFn : Fn := { name := "corelock_acquire", params := "struct corelock *l", body := acquire1 }
def serveFn : Fn := { name := "corelock_serve", params := "struct corelock *l", body := serve1 }
def releaseFn : Fn := { name := "corelock_release", params := "struct corelock *l", body := release1 }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/corelock.lean by `lake build corelock_gen`.
 * Do not edit. The Lean file holds the model, the mutual-exclusion
 * proof, and the printer that produced this text.
 */
#include <stdint.h>
#include \"concurrency/corelock.h\"
#include \"concurrency/corelock_prims.h\"
"

end Concurrency.CoreLock
