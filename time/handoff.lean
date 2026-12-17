-- Copyright 2026 Pebblebed Management Company, LLC.
/-!
# time/handoff.lean

Proof 4: the stub-to-thread handoff, "no lost interrupts"
(concurrency/INVARIANTS.md). Modelled, proved, and emitted as
time/handoff.c.

The protocol. A stub sets the pending flag and, if the thread is
waiting in its loop, calls the stub wake. The interrupt thread
exchanges the flag with 0 and handles while it read 1; to block it
masks interrupts, re-reads the flag, and only if it is still 0 marks
itself waiting, blocks, and clears the mark when it runs again; the
thread switched to publishes the block before unmasking
(scheduler/loop.c, sched_finish, runs masked).

The mark is there because a handler may block (2026-11-12; PLAN.md,
the terminal's entry, "FOUND there"): the terminal's input handler
takes an adaptive lock and sleeps on its turnstile when the holder is
off its CPU. A stub that woke whatever was BLOCKED woke that sleeper
out of the lock's wait while it was still on the lock's queue, which
the lock's proofs assume no one does. The stub now wakes only a thread
that blocked in `handoff_loop`; a post that finds the thread blocked
in its handler leaves the flag for the exchange that follows the
handler's return. time/handoff_sim.py explores every state of this
machine, and of the one before, where it finds the fault.

What makes it work is that the thread is pinned to the stub's CPU
(scheduler/INVARIANTS.md, "Pinned thread"): the stub runs on that
CPU, so while the thread runs masked the stub cannot run, and while
the thread is not running the stub finds it blocked or runnable. This
file is that argument, over one CPU.

The model. One interrupt thread with a program counter into the flat
form of `program`, its two locals, the flag, the CPU's mask while the
thread runs, and the thread's scheduling state as the stub sees it:
running, runnable (preempted, or woken and not yet picked, which
covers WAKING, RUNNABLE and picked-not-yet-switched of the thread
machine), or blocked, and whether it is blocked inside its handler.
Steps: the thread executes an instruction when running; at `handle`
it may instead block inside the handler, and is then made runnable by
whoever it waits for (a lock's release), not by the stub; the stub,
when the thread is not running or the mask is off, sets the flag and
makes a waiting blocked thread runnable in one atomic step (a stub
runs masked to completion, so its actions are not interleaved with
the thread's); the scheduler resumes a runnable thread, or preempts a
running one when the mask is off. In the C the flag and the mark are
two bits of one word: the stub's fetch-or sets the first and reads
the second.

What is proved.

* `blocked_clean`: the thread is never blocked in its loop with the
  flag set, and `post_wakes_waiter`: a post that finds it blocked
  there wakes it.
* `post_spares_handler`: a post never wakes a thread blocked inside
  its handler; the flag it sets is taken by the exchange after the
  handler returns (`handler_then_exchange`).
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
routed to that CPU. Even a handler blocked on a lock resumes
there. The wake CAS winner uses the immutable pinned_cpu before
pushing, and the drain checks it before enqueue (scheduler/sched.c).
The switched-to thread publishes the block before unmasking
(sched_finish). The stub wake acts as `thread_wake` specifies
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
  waiting : Bool     -- blocked, or about to, in the loop's own wait
  masked  : Bool
  st      : TState
  inH     : Bool     -- blocked inside the handler (ghost)
  posts   : Nat      -- stub executions
  handles : Nat      -- handling passes begun

/-! ## The thread's program -/

/-- The thread side, structured, as the printer sees it. -/
inductive Stmt where
  | xchgFlag                 -- x = xchg(flag, 0)
  | handle                   -- handle(arg)
  | mask                     -- intr_disable()
  | loadFlag                 -- y = load(flag)
  | setWait                  -- flag word = WAITING
  | block                    -- schedule(SCHED_BLOCK)
  | clearWait                -- flag word &= ~WAITING
  | unmask                   -- intr_set(1)
  | seq (a b : Stmt)
  | loop (body : Stmt)       -- while (1)
  | whileX (body : Stmt)     -- while (x)
  | ifNotY (body : Stmt)     -- if (!y)

/-- The flat form the semantics runs. -/
inductive Ins where
  | xchgFlag | handle | mask | loadFlag | setWait | block | clearWait | unmask
  | brNotX (t : Nat)         -- if (!x) goto t
  | brY (t : Nat)            -- if (y) goto t
  | jmp (t : Nat)
  deriving DecidableEq, Repr

def compile : Stmt → Nat → List Ins
  | .xchgFlag, _ => [.xchgFlag]
  | .handle, _   => [.handle]
  | .mask, _     => [.mask]
  | .loadFlag, _ => [.loadFlag]
  | .setWait, _  => [.setWait]
  | .block, _    => [.block]
  | .clearWait, _ => [.clearWait]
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
only if still clear mark itself waiting, block, and clear the mark. -/
def program : Stmt :=
  .loop (.seq .xchgFlag
        (.seq (.whileX (.seq .handle .xchgFlag))
        (.seq .mask
        (.seq .loadFlag
        (.seq (.ifNotY (.seq .setWait (.seq .block .clearWait)))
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
      .brY 11,        -- 7
      .setWait,       -- 8
      .block,         -- 9
      .clearWait,     -- 10
      .unmask,        -- 11
      .jmp 0 ] := by  -- 12
  decide

/-! ## Semantics -/

def exec (m : M) : Ins → M
  | .xchgFlag => { m with pc := m.pc + 1, x := m.flag, flag := false }
  | .handle   => { m with pc := m.pc + 1, handles := m.handles + 1 }
  | .mask     => { m with pc := m.pc + 1, masked := true }
  | .loadFlag => { m with pc := m.pc + 1, y := m.flag }
  | .setWait  => { m with pc := m.pc + 1, waiting := true }
  | .block    => { m with pc := m.pc + 1, st := .blocked }
  | .clearWait => { m with pc := m.pc + 1, waiting := false }
  | .unmask   => { m with pc := m.pc + 1, masked := false }
  | .brNotX t => { m with pc := if m.x then m.pc + 1 else t }
  | .brY t    => { m with pc := if m.y then t else m.pc + 1 }
  | .jmp t    => { m with pc := t }

/-- The stub, atomically: post, and wake the thread if it is waiting
in its loop and blocked. -/
def post (m : M) : M :=
  { m with flag := true, posts := m.posts + 1,
           st := if m.st = .blocked ∧ m.waiting = true then .runnable else m.st }

inductive Step : M → M → Prop
  | thread (m : M) (i : Ins) (hr : m.st = .running) (hi : prog[m.pc]? = some i) :
      Step m (exec m i)
  | hblock (m : M) (hr : m.st = .running) (hi : prog[m.pc]? = some .handle) :
      Step m { m with st := .blocked, inH := true }
  | hwake (m : M) (hb : m.st = .blocked) (hh : m.inH = true) :
      Step m { m with st := .runnable, inH := false }
  | stub (m : M) (hen : m.st ≠ .running ∨ m.masked = false) :
      Step m (post m)
  | resume (m : M) (h : m.st = .runnable) :
      Step m { m with st := .running }
  | preempt (m : M) (h : m.st = .running) (hm : m.masked = false) :
      Step m { m with st := .runnable }

/-- The thread has just been started: unmasked, nothing posted. -/
def init : M :=
  { pc := 0, x := false, y := false, flag := false, waiting := false, masked := false,
    st := .running, inH := false, posts := 0, handles := 0 }

inductive Reach : M → Prop
  | init : Reach init
  | step {m m'} : Reach m → Step m m' → Reach m'

/-! ## The invariant -/

structure Inv (m : M) : Prop where
  pcMax      : m.pc ≤ 12
  maskedIn   : 6 ≤ m.pc → m.pc ≤ 11 → m.masked = true
  flagY      : m.pc = 7 → m.flag = m.y
  clean      : m.pc = 8 ∨ m.pc = 9 → m.flag = false
  waitIn     : m.waiting = true ↔ (m.pc = 9 ∨ m.pc = 10)
  maskedOnly : m.masked = true → 6 ≤ m.pc ∧ m.pc ≤ 11
  inHIn      : m.inH = true → m.pc = 2 ∧ m.st = .blocked
  blocked    : m.st = .blocked → m.inH = true ∨ (m.flag = false ∧ m.pc = 10)
  notRunning : m.st ≠ .running → m.masked = true → m.pc = 10

theorem inv_init : Inv init := by
  constructor <;> simp [init]

theorem pc_cases {m : M} (h : m.pc ≤ 12) :
    m.pc = 0 ∨ m.pc = 1 ∨ m.pc = 2 ∨ m.pc = 3 ∨ m.pc = 4 ∨ m.pc = 5 ∨ m.pc = 6 ∨
    m.pc = 7 ∨ m.pc = 8 ∨ m.pc = 9 ∨ m.pc = 10 ∨ m.pc = 11 ∨ m.pc = 12 := by omega

theorem inv_step {m m' : M} (h : Inv m) (hs : Step m m') : Inv m' := by
  obtain ⟨pcMax, maskedIn, flagY, clean, waitIn, maskedOnly, inHIn, blocked, notRunning⟩ := h
  cases hs with
  | thread i hr hi =>
    rw [prog_eq] at hi
    have hnh : m.inH = false := by
      cases hh : m.inH with
      | false => rfl
      | true => have := (inHIn hh).2; rw [hr] at this; cases this
    rcases pc_cases pcMax with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp <;> simp [hp] at hi <;>
      subst hi <;> constructor <;> simp [exec, hp, hnh] <;> (try split) <;> simp_all <;> omega
  | hblock hr hi =>
    rw [prog_eq] at hi
    have hp : m.pc = 2 := by
      rcases pc_cases pcMax with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp <;> simp [hp] at hi <;>
        exact hp
    refine ⟨pcMax, maskedIn, flagY, clean, waitIn, maskedOnly, fun _ => ⟨hp, rfl⟩,
      fun _ => Or.inl rfl, ?_⟩
    intro _ hm
    have := maskedOnly hm; omega
  | hwake hb hh =>
    have hp := (inHIn hh).1
    refine ⟨pcMax, maskedIn, flagY, clean, waitIn, maskedOnly, by simp, by simp, ?_⟩
    intro _ hm
    have := maskedOnly hm; omega
  | stub hen =>
    have hnot : ∀ p, 7 ≤ p → p ≤ 9 → m.pc ≠ p := fun p h1 h2 e => by
      rcases hen with hnr | hm
      · have := notRunning hnr (maskedIn (by omega) (by omega)); omega
      · have := maskedIn (by omega) (by omega); simp [hm] at this
    refine ⟨pcMax, maskedIn, fun e => absurd e (hnot 7 (by omega) (by omega)),
      fun e => by rcases e with e | e
                  · exact absurd e (hnot 8 (by omega) (by omega))
                  · exact absurd e (hnot 9 (by omega) (by omega)),
      waitIn, maskedOnly, ?_, ?_, ?_⟩
    · intro hh
      have hh' : m.inH = true := hh
      obtain ⟨hp, hb⟩ := inHIn hh'
      refine ⟨hp, ?_⟩
      have hw : m.waiting = false := by
        cases hw : m.waiting with
        | false => rfl
        | true => have := waitIn.1 hw; omega
      simp [post, hb, hw]
    · intro hb
      simp only [post] at hb
      by_cases hbm : m.st = .blocked ∧ m.waiting = true
      · simp [hbm] at hb
      · simp only [hbm, ite_false] at hb
        rcases blocked hb with h1 | ⟨_, h2⟩
        · exact Or.inl h1
        · exact absurd ⟨hb, waitIn.2 (Or.inr h2)⟩ hbm
    · intro hn hm; simp only [post] at hn hm
      by_cases hbm : m.st = .blocked ∧ m.waiting = true
      · have := waitIn.1 hbm.2
        rcases blocked hbm.1 with h1 | ⟨_, h2⟩
        · have := (inHIn h1).1; omega
        · exact h2
      · simp only [hbm, ite_false] at hn; exact notRunning hn hm
  | resume h =>
    refine ⟨pcMax, maskedIn, flagY, clean, waitIn, maskedOnly, ?_, by simp, by simp⟩
    intro hh
    have := (inHIn hh).2; rw [h] at this; cases this
  | preempt h hm =>
    refine ⟨pcMax, maskedIn, flagY, clean, waitIn, maskedOnly, ?_, by simp,
      fun _ hm' => by simp at hm'; rw [hm'] at hm; cases hm⟩
    intro hh
    have := (inHIn hh).2; rw [h] at this; cases this

theorem inv_reach {m : M} (h : Reach m) : Inv m := by
  induction h with
  | init => exact inv_init
  | step _ hs ih => exact inv_step ih hs

/-! ## The theorems -/

/-- The thread is never blocked in its loop with a post pending. -/
theorem blocked_clean {m : M} (h : Reach m) (hb : m.st = .blocked) (hh : m.inH = false) :
    m.flag = false := by
  rcases (inv_reach h).blocked hb with h1 | h1
  · rw [hh] at h1; cases h1
  · exact h1.1

/-- A post that finds the thread blocked in its loop wakes it. -/
theorem post_wakes_waiter {m : M} (h : Reach m) (hb : m.st = .blocked) (hh : m.inH = false) :
    (post m).st = .runnable := by
  have hinv := inv_reach h
  rcases hinv.blocked hb with h1 | h1
  · rw [hh] at h1; cases h1
  · simp [post, hb, hinv.waitIn.2 (Or.inr h1.2)]

/-- A post never wakes a thread blocked inside its handler: whatever
the handler waits for is alone in waking it. -/
theorem post_spares_handler {m : M} (h : Reach m) (hh : m.inH = true) :
    (post m).st = .blocked ∧ (post m).inH = true ∧ (post m).flag = true := by
  have hinv := inv_reach h
  obtain ⟨hp, hb⟩ := hinv.inHIn hh
  have hw : m.waiting = false := by
    cases hw : m.waiting with
    | false => rfl
    | true => have := hinv.waitIn.1 hw; omega
  simp [post, hb, hw, hh]

/-- The handler is followed by an exchange: a post made while the
thread was blocked inside it is taken there. -/
theorem handler_then_exchange : prog[2]? = some .handle ∧ prog[3]? = some .xchgFlag := by
  simp [prog_eq]

/-- The thread blocks only with the flag clear ... -/
theorem block_clean {m : M} (h : Reach m) (hi : prog[m.pc]? = some .block) : m.flag = false := by
  have hinv := inv_reach h
  rw [prog_eq] at hi
  rcases pc_cases hinv.pcMax with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp <;> simp [hp] at hi <;>
    exact hinv.clean (Or.inr hp)

/-- ... and under the mask that was on since before the re-read, so
no post can have fallen between the two; and marked waiting, so the
next post wakes it. -/
theorem masked_before_block {m : M} (h : Reach m) (hi : prog[m.pc]? = some .block) :
    m.masked = true ∧ m.waiting = true := by
  have hinv := inv_reach h
  rw [prog_eq] at hi
  rcases pc_cases hinv.pcMax with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp <;> simp [hp] at hi <;>
    exact ⟨hinv.maskedIn (by omega) (by omega), hinv.waitIn.2 (Or.inl hp)⟩

/-- Only the thread's exchange clears the flag, and it records what it
took. -/
theorem flag_cleared_by_exchange {m m' : M} (hs : Step m m') (hf : m.flag = true)
    (hf' : m'.flag = false) : m.st = .running ∧ prog[m.pc]? = some .xchgFlag ∧ m'.x = true := by
  cases hs with
  | thread i hr hi =>
    cases i <;> simp [exec, hf] at hf' <;> exact ⟨hr, hi, by simp [exec, hf]⟩
  | hblock _ _ => simp [hf] at hf'
  | hwake _ _ => simp [hf] at hf'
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
  rcases pc_cases hinv.pcMax with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp <;> simp [hp] at hi <;>
    simp [exec, hp]

theorem branch_handles (m : M) (hx : m.x = true) (hp : m.pc = 1) :
    (exec m (.brNotX 5)).pc = 2 ∧ prog[2]? = some .handle := by
  simp [exec, hx, hp, prog_eq]

theorem jump_to_branch (m : M) :
    (exec m (.jmp 1)).pc = 1 ∧ prog[1]? = some (.brNotX 5) := by
  simp [exec, prog_eq]

/-- info: 'Time.Handoff.blocked_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms blocked_clean

/-- info: 'Time.Handoff.post_spares_handler' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms post_spares_handler

/-- info: 'Time.Handoff.post_wakes_waiter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms post_wakes_waiter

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
flag's bit set and, if the waiting bit was set, the stub wake (which
wakes a BLOCKED thread and nothing else: `post`'s condition). -/

def indent (n : Nat) : String := "".pushn ' ' (2 * n)

def Stmt.toC (cx : Nat) : Stmt → List String
  | .xchgFlag => [indent cx ++ "x = __atomic_exchange_n(flag, 0, __ATOMIC_ACQ_REL);"]
  | .handle   => [indent cx ++ "handle(arg);"]
  | .mask     => [indent cx ++ "intr_disable();"]
  | .loadFlag => [indent cx ++ "y = __atomic_load_n(flag, __ATOMIC_ACQUIRE);"]
  | .setWait  => [indent cx ++ "__atomic_store_n(flag, HANDOFF_WAITING, __ATOMIC_RELEASE);"]
  | .block    => [indent cx ++ "schedule(SCHED_BLOCK);"]
  | .clearWait => [indent cx ++ "(void)__atomic_fetch_and(flag, ~HANDOFF_WAITING, __ATOMIC_ACQ_REL);"]
  | .unmask   => [indent cx ++ "intr_set(1);"]
  | .seq a b  => a.toC cx ++ b.toC cx
  | .loop b   => [indent cx ++ "while (1) {"] ++ b.toC (cx + 1) ++ [indent cx ++ "}"]
  | .whileX b => [indent cx ++ "while (x) {"] ++ b.toC (cx + 1) ++ [indent cx ++ "}"]
  | .ifNotY b => [indent cx ++ "if (!y) {"] ++ b.toC (cx + 1) ++ [indent cx ++ "}"]

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from time/handoff.lean by `lake build handoff_gen`. Do not
 * edit. The Lean file holds the model, the proof that the thread is
 * never blocked in its loop with a post pending, blocks only under
 * the mask with the flag clear, and is woken by a post only out of
 * that block, never out of one inside its handler; and the printer
 * that produced this text. The flag word has two bits: a post is
 * pending (1), and the thread is waiting in handoff_loop
 * (HANDOFF_WAITING), set and cleared by the thread under its mask.
 */
#include <stdint.h>
#include \"time/handoff.h\"
#include \"time/handoff_prims.h\"

#define HANDOFF_WAITING 2ul
"

def postC : String :=
"void handoff_post(uint64_t *flag, struct thread *t)
{
  uint64_t old = __atomic_fetch_or(flag, 1, __ATOMIC_ACQ_REL);
  if (old & HANDOFF_WAITING)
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
