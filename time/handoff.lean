-- Copyright 2026 Pebblebed Management Company, LLC.
/-!
# time/handoff.lean

Proof 4: the stub-to-thread handoff, "no lost interrupts"
(concurrency/INVARIANTS.md). Modelled, proved, and emitted as
time/handoff.c.

The protocol. A stub sets the pending flag and calls the stub wake.
The interrupt thread exchanges the flag with 0 and handles while it
read 1; to block it masks interrupts, re-reads the flag, and blocks
only if it is still 0; the thread switched to publishes the block
before unmasking (scheduler/sched.c, sched_finish, runs masked).

What makes it work is that the thread is pinned to the stub's CPU
(scheduler/INVARIANTS.md, "Pinned threads"): the stub runs on that
CPU, so while the thread runs masked the stub cannot run, and while
the thread is not running the stub finds it blocked or runnable. This
file is that argument, over one CPU.

The model. One interrupt thread with a program counter into the flat
form of `program`, its two locals, the flag, the CPU's mask while the
thread runs, and the thread's scheduling state as the stub sees it:
running, runnable (preempted, or woken and not yet picked, which
covers WAKING, RUNNABLE and picked-not-yet-switched of the thread
machine), or blocked. Steps: the thread executes an instruction when
running; the stub, when the thread is not running or the mask is
off, sets the flag and makes a blocked thread runnable in one atomic
step (a stub runs masked to completion, so its two stores are not
interleaved with the thread's); the scheduler resumes a runnable
thread, or preempts a running one when the mask is off.

What is proved.

* `blocked_clean`: the thread is never blocked with the flag set. A
  post therefore either finds the thread not blocked, or wakes it.
* `block_clean`: the thread blocks only with the flag clear, and the
  re-read that decided it was under the mask (`masked_before_block`),
  so no post falls between the re-read and the block.
* `flag_cleared_by_exchange`: the only step that clears the flag is
  the thread's exchange, which then handles (`exchange_then_handle`).

Together: every post sets the flag; the flag stays set until the
thread's exchange, which is followed by a handling pass; meanwhile
the thread is not blocked and cannot block, so under the scheduler's
liveness guarantee it runs. That is "every stub execution is followed
by a handling pass that begins after the stub's store".

Assumptions beyond the model: the thread is pinned and the stub is
its CPU's (checked by construction in time/callout.c); the switched-to
thread publishes the block before unmasking (sched_finish, masked);
the stub wake's effect on the thread is as `thread_wake` says
(threads/thread.lean). Memory orders: the stub's flag store is a
release and the thread's exchange and re-read are acquires, so the
work the stub recorded before posting is visible to the handling
pass; on x86 the mask already orders the same-CPU pair.
-/

set_option warningAsError true

namespace Time.Handoff

/-! ## The machine -/

/-- The thread's scheduling state as the stub sees it. -/
inductive TState where
  | running | runnable | blocked
  deriving DecidableEq, Repr

/-- One CPU: the thread's position and locals, the flag it shares with
its stub, the mask while it runs, its scheduling state, and two
counters for the theorems to speak about. -/
structure M where
  pc      : Nat
  x       : Bool     -- what the exchange returned
  y       : Bool     -- what the masked re-read returned
  flag    : Bool
  masked  : Bool
  st      : TState
  posts   : Nat      -- stub executions
  handles : Nat      -- handling passes begun

/-! ## The thread's program -/

/-- The thread side, structured, as the printer sees it. -/
inductive Stmt where
  | xchgFlag                 -- x = xchg(flag, 0)
  | handle                   -- handle(arg)
  | mask                     -- intr_disable()
  | loadFlag                 -- y = load(flag)
  | block                    -- schedule(SCHED_BLOCK)
  | unmask                   -- intr_set(1)
  | seq (a b : Stmt)
  | loop (body : Stmt)       -- while (1)
  | whileX (body : Stmt)     -- while (x)
  | ifNotY (body : Stmt)     -- if (!y)

/-- The flat form the semantics runs. -/
inductive Ins where
  | xchgFlag | handle | mask | loadFlag | block | unmask
  | brNotX (t : Nat)         -- if (!x) goto t
  | brY (t : Nat)            -- if (y) goto t
  | jmp (t : Nat)
  deriving DecidableEq, Repr

def compile : Stmt → Nat → List Ins
  | .xchgFlag, _ => [.xchgFlag]
  | .handle, _   => [.handle]
  | .mask, _     => [.mask]
  | .loadFlag, _ => [.loadFlag]
  | .block, _    => [.block]
  | .unmask, _   => [.unmask]
  | .seq a b, base =>
      let ca := compile a base
      ca ++ compile b (base + ca.length)
  | .loop body, base => compile body base ++ [.jmp base]
  | .whileX body, base =>
      let cb := compile body (base + 1)
      [.brNotX (base + 1 + cb.length + 1)] ++ cb ++ [.jmp base]
  | .ifNotY body, base =>
      let cb := compile body (base + 1)
      [.brY (base + 1 + cb.length)] ++ cb

/-- `handoff_loop`: handle while posted; to block, mask, re-read, and
block only if still clear. -/
def program : Stmt :=
  .loop (.seq .xchgFlag
        (.seq (.whileX (.seq .handle .xchgFlag))
        (.seq .mask
        (.seq .loadFlag
        (.seq (.ifNotY .block)
              .unmask)))))

def prog : List Ins := compile program 0

theorem prog_eq : prog =
    [ .xchgFlag,      -- 0
      .brNotX 5,      -- 1
      .handle,        -- 2
      .xchgFlag,      -- 3
      .jmp 1,         -- 4
      .mask,          -- 5
      .loadFlag,      -- 6
      .brY 9,         -- 7
      .block,         -- 8
      .unmask,        -- 9
      .jmp 0 ] := by  -- 10
  decide

/-! ## Semantics -/

def exec (m : M) : Ins → M
  | .xchgFlag => { m with pc := m.pc + 1, x := m.flag, flag := false }
  | .handle   => { m with pc := m.pc + 1, handles := m.handles + 1 }
  | .mask     => { m with pc := m.pc + 1, masked := true }
  | .loadFlag => { m with pc := m.pc + 1, y := m.flag }
  | .block    => { m with pc := m.pc + 1, st := .blocked }
  | .unmask   => { m with pc := m.pc + 1, masked := false }
  | .brNotX t => { m with pc := if m.x then m.pc + 1 else t }
  | .brY t    => { m with pc := if m.y then t else m.pc + 1 }
  | .jmp t    => { m with pc := t }

/-- The stub, atomically: post, and wake the thread if it is blocked. -/
def post (m : M) : M :=
  { m with flag := true, posts := m.posts + 1,
           st := if m.st = .blocked then .runnable else m.st }

inductive Step : M → M → Prop
  | thread (m : M) (i : Ins) (hr : m.st = .running) (hi : prog[m.pc]? = some i) :
      Step m (exec m i)
  | stub (m : M) (hen : m.st ≠ .running ∨ m.masked = false) :
      Step m (post m)
  | resume (m : M) (h : m.st = .runnable) :
      Step m { m with st := .running }
  | preempt (m : M) (h : m.st = .running) (hm : m.masked = false) :
      Step m { m with st := .runnable }

/-- The thread has just been started: unmasked, nothing posted. -/
def init : M :=
  { pc := 0, x := false, y := false, flag := false, masked := false,
    st := .running, posts := 0, handles := 0 }

inductive Reach : M → Prop
  | init : Reach init
  | step {m m'} : Reach m → Step m m' → Reach m'

/-! ## The invariant -/

structure Inv (m : M) : Prop where
  pcMax      : m.pc ≤ 10
  maskedIn   : 6 ≤ m.pc → m.pc ≤ 9 → m.masked = true
  flagY      : m.pc = 7 → m.flag = m.y
  clean8     : m.pc = 8 → m.flag = false
  blocked    : m.st = .blocked → m.flag = false ∧ m.pc = 9
  notRunning : m.st ≠ .running → m.masked = true → m.pc = 9

theorem inv_init : Inv init := by
  constructor <;> simp [init]

theorem inv_step {m m' : M} (h : Inv m) (hs : Step m m') : Inv m' := by
  obtain ⟨pcMax, maskedIn, flagY, clean8, blocked, notRunning⟩ := h
  cases hs with
  | thread i hr hi =>
    rw [prog_eq] at hi
    have hpc : m.pc = 0 ∨ m.pc = 1 ∨ m.pc = 2 ∨ m.pc = 3 ∨ m.pc = 4 ∨ m.pc = 5 ∨ m.pc = 6 ∨
               m.pc = 7 ∨ m.pc = 8 ∨ m.pc = 9 ∨ m.pc = 10 := by omega
    rcases hpc with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp <;> simp [hp] at hi <;> subst hi <;>
      constructor <;> simp [exec, hp] <;> (try split) <;> simp_all <;> omega
  | stub hen =>
    have hnot7 : m.pc ≠ 7 := fun e => by
      rcases hen with hnr | hm
      · have := notRunning hnr (maskedIn (by omega) (by omega)); omega
      · have := maskedIn (by omega) (by omega); simp [hm] at this
    have hnot8 : m.pc ≠ 8 := fun e => by
      rcases hen with hnr | hm
      · have := notRunning hnr (maskedIn (by omega) (by omega)); omega
      · have := maskedIn (by omega) (by omega); simp [hm] at this
    refine ⟨pcMax, maskedIn, fun e => absurd e hnot7, fun e => absurd e hnot8, ?_, ?_⟩
    · intro hb; exfalso; simp only [post] at hb
      by_cases hbm : m.st = .blocked
      · simp [hbm] at hb
      · simp [hbm] at hb <;> exact hbm hb
    · intro hn hm; simp only [post] at hn hm
      by_cases hbm : m.st = .blocked
      · exact (blocked hbm).2
      · simp only [hbm, ite_false] at hn; exact notRunning hn hm
  | resume h =>
    exact ⟨pcMax, maskedIn, flagY, clean8, by simp, by simp⟩
  | preempt h hm =>
    exact ⟨pcMax, maskedIn, flagY, clean8, by simp, fun _ hm' => by simp at hm'; rw [hm'] at hm; cases hm⟩

theorem inv_reach {m : M} (h : Reach m) : Inv m := by
  induction h with
  | init => exact inv_init
  | step _ hs ih => exact inv_step ih hs

/-- The pcs of a flat program this small, by hand. -/
theorem pc_cases {m : M} (h : m.pc ≤ 10) :
    m.pc = 0 ∨ m.pc = 1 ∨ m.pc = 2 ∨ m.pc = 3 ∨ m.pc = 4 ∨ m.pc = 5 ∨ m.pc = 6 ∨
    m.pc = 7 ∨ m.pc = 8 ∨ m.pc = 9 ∨ m.pc = 10 := by omega

/-! ## The theorems -/

/-- The thread is never blocked with a post pending: a post finds it
not blocked, or wakes it. -/
theorem blocked_clean {m : M} (h : Reach m) (hb : m.st = .blocked) : m.flag = false :=
  ((inv_reach h).blocked hb).1

/-- The thread blocks only with the flag clear ... -/
theorem block_clean {m : M} (h : Reach m) (hi : prog[m.pc]? = some .block) : m.flag = false := by
  have hinv := inv_reach h
  rw [prog_eq] at hi
  rcases pc_cases hinv.pcMax with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp <;> simp [hp] at hi <;>
    exact hinv.clean8 hp

/-- ... and under the mask that was on since before the re-read, so
no post can have fallen between the two. -/
theorem masked_before_block {m : M} (h : Reach m) (hi : prog[m.pc]? = some .block) :
    m.masked = true := by
  have hinv := inv_reach h
  rw [prog_eq] at hi
  rcases pc_cases hinv.pcMax with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp <;> simp [hp] at hi <;>
    exact hinv.maskedIn (by omega) (by omega)

/-- A post leaves the thread not blocked. -/
theorem post_not_blocked (m : M) : (post m).st ≠ .blocked := by
  unfold post; split <;> simp_all

/-- Only the thread's exchange clears the flag, and it records what it
took. -/
theorem flag_cleared_by_exchange {m m' : M} (hs : Step m m') (hf : m.flag = true)
    (hf' : m'.flag = false) : m.st = .running ∧ prog[m.pc]? = some .xchgFlag ∧ m'.x = true := by
  cases hs with
  | thread i hr hi =>
    cases i <;> simp [exec, hf] at hf' <;> exact ⟨hr, hi, by simp [exec, hf]⟩
  | stub _ => simp [post] at hf'
  | resume _ => simp [hf] at hf'
  | preempt _ _ => simp [hf] at hf'

/-- After an exchange that took 1, the next instructions lead to
`handle`: from pc 0 the branch at 1 falls through to 2; from pc 3 the
jump at 4 goes to the same branch. -/
theorem exchange_then_handle {m : M} (h : Reach m) (hi : prog[m.pc]? = some .xchgFlag) :
    (exec m .xchgFlag).pc = 1 ∨ (exec m .xchgFlag).pc = 4 := by
  have hinv := inv_reach h
  rw [prog_eq] at hi
  rcases pc_cases hinv.pcMax with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp <;> simp [hp] at hi <;>
    simp [exec, hp]

theorem branch_handles (m : M) (hx : m.x = true) (hp : m.pc = 1) :
    (exec m (.brNotX 5)).pc = 2 ∧ prog[2]? = some .handle := by
  simp [exec, hx, hp, prog_eq]

theorem jump_to_branch (m : M) :
    (exec m (.jmp 1)).pc = 1 ∧ prog[1]? = some (.brNotX 5) := by
  simp [exec, prog_eq]

/-- info: 'Time.Handoff.blocked_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms blocked_clean

/-- info: 'Time.Handoff.block_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms block_clean

/-- info: 'Time.Handoff.masked_before_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms masked_before_block

/-- info: 'Time.Handoff.flag_cleared_by_exchange' depends on axioms: [propext] -/
#guard_msgs in #print axioms flag_cleared_by_exchange

/-- info: 'Time.Handoff.exchange_then_handle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exchange_then_handle

/-! ## Emitting C

The thread side is printed from `program`, the same term the theorems
are about. The stub side is `post`: its two effects in order, the
flag store and the stub wake. -/

def indent (n : Nat) : String := "".pushn ' ' (2 * n)

def Stmt.toC (cx : Nat) : Stmt → List String
  | .xchgFlag => [indent cx ++ "x = __atomic_exchange_n(flag, 0, __ATOMIC_ACQ_REL);"]
  | .handle   => [indent cx ++ "handle(arg);"]
  | .mask     => [indent cx ++ "intr_disable();"]
  | .loadFlag => [indent cx ++ "y = __atomic_load_n(flag, __ATOMIC_ACQUIRE);"]
  | .block    => [indent cx ++ "schedule(SCHED_BLOCK);"]
  | .unmask   => [indent cx ++ "intr_set(1);"]
  | .seq a b  => a.toC cx ++ b.toC cx
  | .loop b   => [indent cx ++ "while (1) {"] ++ b.toC (cx + 1) ++ [indent cx ++ "}"]
  | .whileX b => [indent cx ++ "while (x) {"] ++ b.toC (cx + 1) ++ [indent cx ++ "}"]
  | .ifNotY b => [indent cx ++ "if (!y) {"] ++ b.toC (cx + 1) ++ [indent cx ++ "}"]

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from time/handoff.lean by `lake build handoff_gen`. Do not
 * edit. The Lean file holds the model, the proof that the thread is
 * never blocked with a post pending and blocks only under the mask
 * with the flag clear, and the printer that produced this text.
 */
#include <stdint.h>
#include \"time/handoff.h\"
#include \"time/handoff_prims.h\"
"

def postC : String :=
"void handoff_post(uint64_t *flag, struct thread *t)
{
  __atomic_store_n(flag, 1, __ATOMIC_RELEASE);
  (void)sched_stub_wake(t, this_ccb());
}
"

def loopC : String :=
  "void handoff_loop(uint64_t *flag, void (*handle)(void *), void *arg)\n{\n" ++
  "  uint64_t x;\n  uint64_t y;\n" ++
  "\n".intercalate (program.toC 1) ++ "\n}\n"

def emit : String := header ++ "\n" ++ postC ++ "\n" ++ loopC

end Time.Handoff

def main : IO Unit := IO.print Time.Handoff.emit
