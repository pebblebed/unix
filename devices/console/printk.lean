-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.corelock

/-!
# devices/console/printk.lean

The console's write, emitted: `console_write(s, n)`, the console
device's write (files/consdev.c) and the terminal's output
(devices/tty/tty.c, `tty_out`), which was devices/console/printk.c's
text. printk_gen.lean prints it as devices/console/console_io.c.

`consoleWrite` is the function: the console lock taken (class
console, concurrency/LOCKORDER; the core lock's own body,
concurrency/corelock.lean's `acquire1`), each of the `n` bytes in
turn handed to `console_emit`, which writes it to every registered
console in registration order, then `console_flush` to flush every
registered console that has a flush callback (both devices/console/
printk.c, trusted; to the model each is a step with no effect), the
lock released. The loop has no early return. The test: every CPU,
forever, is handed a count and calls it.

What is proved, of every state reached from zeroed memory, for any
number of CPUs:

* `mutex`: at most one CPU is between the acquire's return and the
  release's serve (pcs 9 to 15: the loop over the bytes and the flush),
  so the bytes and flushes of two writes, or of a write and a printk,
  which takes the same lock for the whole of its message (printk.c),
  do not interleave; `mutex_tso`, the same under x86-TSO, the program
  having no plain store (`prog_storeFree`).
* `emit_index`: a CPU is at the call of `console_emit(s[i])` only with
  `i < n`: every byte handed on is inside the caller's buffer.

How. Mutual exclusion comes by refinement onto the core lock's own
program (concurrency/corelock.lean, `prog`, whose critical section is
pcs 8 and 9; `sim_ok`): to the lock, the count's choice and the loop
are stutters and the loop's first assignment stands for the critical
section's label. The index is a fact of each CPU's own locals, which
only its own steps change (`Loc`).

What it does not say. That the bytes reach the devices: `console_emit`
and the drivers' putc behind it are trusted (printk.c; arch/x86_64/
INVARIANTS.md). That the caller's buffer holds `n` readable bytes is
the caller's (consdev.c copies the user's bytes into the kernel's
first; tty.c's `tty_out` passes its own). printk and printk_nolock
stay trusted C (the format's walk over varargs). Tickets do not wrap
(corelock.lean). One thread per CPU; preemption off while the lock is
held is the scheduler's Rely, as for every core lock.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Console
open Model Concurrency.CoreLock

/-- `console_write(s, n)`. -/
def consoleWrite : Stmt :=
  .seq (.call "corelock_acquire(&console_lock)" acquire1)
  (.seq (.assign "i" (.lit 0))
  (.seq (.«while» (.lt (.var "i") (.var "n"))
          (.seq (.prim "console_emit") (.assign "i" (.add (.var "i") (.lit 1)))))
  (.seq (.prim "console_flush")
        (.call "corelock_release(&console_lock)" release1))))

/-- Every CPU, forever: a write of `n` bytes. -/
def clientW : Stmt := .«while» .tt (.seq (.choose "n" (.lit (2 ^ 64))) consoleWrite)

def progW : List Instr := compile clientW 0

theorem progW_eq : progW =
    [ .br .tt 18,                                      -- 0
      .choose "n" (.lit 18446744073709551616),         -- 1
      .prim "preempt_disable",                         -- 2
      .fetchAdd "t" (Ref.scalar "next") (.lit 1),      -- 3
      .load "cur" (Ref.scalar "owner"),                -- 4
      .br (.ne (.var "cur") (.var "t")) 9,             -- 5
      .prim "pause",                                   -- 6
      .load "cur" (Ref.scalar "owner"),                -- 7
      .jmp 5,                                          -- 8
      .assign "i" (.lit 0),                            -- 9
      .br (.lt (.var "i") (.var "n")) 14,              -- 10
      .prim "console_emit",                            -- 11
      .assign "i" (.add (.var "i") (.lit 1)),          -- 12
      .jmp 10,                                         -- 13
      .prim "console_flush",                           -- 14
      .fetchAdd "_" (Ref.scalar "owner") (.lit 1),     -- 15
      .prim "preempt_enable",                          -- 16
      .jmp 0 ] := by                                   -- 17
  decide +kernel

/-! ## The lock: by refinement onto the core lock's own program -/

/-- The pc map onto concurrency/corelock.lean's `prog`: the count's
choice is before the acquire, the loop's first assignment is the
critical section's label, the loop, its exit and the flush are the lock
held before the serve. -/
def phi (p : Nat) : Nat :=
  if p ≤ 1 then p else if p ≤ 8 then p - 1 else if p = 9 then 8 else if p ≤ 15 then 9
  else if p ≤ 17 then p - 6 else 12

def rmap : RMap :=
  { keepW := fun w => w == "next" || w == "owner"
    keepL := fun x => x == "t" || x == "cur"
    φ := phi }

theorem respects_ok : respects rmap prog = true := by decide +kernel
theorem sim_ok : simOK rmap progW prog = true := by decide +kernel

/-- Writing the bytes and flushing: from the loop's first assignment to
the release's serve. -/
def writing (pc : Nat) : Prop := 9 ≤ pc ∧ pc ≤ 15

theorem phi_crit {p : Nat} (h : writing p) : inCrit (phi p) := by
  unfold writing at h; unfold inCrit phi
  rcases h with ⟨h1, h2⟩
  by_cases h9 : p = 9
  · subst h9; simp
  · right; simp only [show ¬ p ≤ 1 by omega, show ¬ p ≤ 8 by omega, h9, h2, ite_false,
      ite_true]

variable {n : Nat}

/-- At most one CPU is writing bytes. -/
theorem mutex {s : Sys n} (h : Reach progW (init n) s) (i j : Fin n) (hij : i ≠ j) :
    ¬ (writing (s.cpu i).pc ∧ writing (s.cpu j).pc) := by
  intro ⟨hi, hj⟩
  obtain ⟨s', hr, he⟩ := Reach_refines rmap respects_ok sim_ok rfl h
  have ei := refines_pc rmap he i
  have ej := refines_pc rmap he j
  have ci := phi_crit hi
  have cj := phi_crit hj
  simp only [rmap] at ei ej
  rw [ei] at ci; rw [ej] at cj
  exact mutual_exclusion n hr i j hij ⟨ci, cj⟩

/-- info: 'Devices.Console.mutex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutex

/-- Every write in the program is a read-modify-write. -/
theorem prog_storeFree : storeFree progW = true := by decide +kernel

/-- At most one CPU is writing bytes, under x86 total store order. -/
theorem mutex_tso {s : SysT n} (h : ReachT progW (initT n) s) (i j : Fin n) (hij : i ≠ j) :
    ¬ (writing (s.cpu i).pc ∧ writing (s.cpu j).pc) :=
  mutex (ReachT_storeFree prog_storeFree h).1 i j hij

/-- info: 'Devices.Console.mutex_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutex_tso

/-! ## The index -/

/-- What a CPU's own locals say: in the loop's body, the byte's index
is inside the count. -/
def Loc (c : Cpu) : Prop := (c.pc = 11 ∨ c.pc = 12) → c.l "i" < c.l "n"

@[simp] theorem i_ne_n : ("i" = "n") = False := by decide

theorem loc_step (s : Sys n) (k : Fin n) (v : Nat) (h : ∀ j, Loc (s.cpu j)) :
    ∀ j, Loc ((step progW s k v).cpu j) := by
  intro j
  by_cases hj : j = k
  · subst hj
    have hk := h j
    unfold Loc at hk ⊢
    pc_cases (s.cpu j).pc : 18 with hp
    all_goals try (step_simp hp progW_eq; simp [upd_apply, hp]; done)
    all_goals try (step_simp hp progW_eq; simp only [upd_apply, ite_true]; split <;> simp; done)
    · -- 10: the loop's test
      step_simp hp progW_eq
      by_cases hc : (s.cpu j).l "i" < (s.cpu j).l "n"
      · simp [upd_apply, hc]
      · simp [upd_apply, hc]
    · -- 11: the call
      step_simp hp progW_eq; simp only [upd_apply, ite_true]; intro _; exact hk (Or.inl hp)
    · step_halted progW progW_eq hk (s.cpu j).pc
  · have hst : (step progW s k v).cpu j = s.cpu j := by
      unfold step
      split
      · rfl
      · simp [upd_apply, hj]
      · simp [upd_apply, hj]
      · simp [upd_apply, hj]
    rw [hst]; exact h j

theorem reach_loc {s : Sys n} (h : Reach progW (init n) s) : ∀ j, Loc (s.cpu j) :=
  Reach.inv (P := fun s => ∀ j, Loc (s.cpu j)) (fun j => by simp [Loc, init])
    (fun s k v hs => loc_step s k v hs) h

/-- A CPU calls `console_emit(s[i])` only with `i < n`. -/
theorem emit_index {s : Sys n} (h : Reach progW (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 11) : (s.cpu k).l "i" < (s.cpu k).l "n" :=
  reach_loc h k (Or.inl hp)

/-- info: 'Devices.Console.emit_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms emit_index

end Devices.Console
