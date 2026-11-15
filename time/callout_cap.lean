-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_tso
import model.Frame
import threads.threads_max

/-!
# time/callout_cap.lean

What the cap on threads bounds among the callouts (PLAN.md, X9c;
time/INVARIANTS.md, "Who arms"): of time/callout.lean's program, for
any number of CPUs, in every reachable state a CPU's callout list
holds at most CALLOUTS_MAX = 2 * THREADS_MAX callouts
(`armed_capped`; under x86-TSO of the drained state,
`armed_capped_tso`). Since PLAN.md's X12c no masked section walks
that list (time/callout_bound.lean), so the cap bounds no section
any more: it bounds the sections of one pass of the timer thread,
which are unmasked between (time/callout_sim.py counts them: a pass
over a list of L callouts, D of them due, is at most
L / CALLOUT_BATCH + D + 1 sections).

Who may arm, and how many. In the program a callout is armed by the
CPU that holds its claim word (`cown`), one owner at a time
(callout.lean), and the callouts are the instance's, 1 to NCO. In
the kernel there are two kinds of callout and no other (by reading;
`callout_set` has two callers): a thread's `sq_timer`, a field of
its record, armed by the thread itself in `sleepq_wait_any`
(scheduler/sleepq.c) and cancelled by it before the wait returns;
and `sleep_ticks`' (time/callout_glue.c), on the sleeping thread's
own stack, armed and blocked on under one mask. So a callout
belongs to one thread, a thread has two, and at most
THREADS_MAX threads are alive (threads/thread_alloc_cap.lean): the
callouts that exist are at most CALLOUTS_MAX, the idle threads
arming none. (At most one of a thread's two is armed at a time, a
thread in `sleep_ticks` being in no wait; the bound does not use
that.) Nothing arms without limit, and nothing arms a callout for
an event rather than for a thread.

The instance's size. NCO = 4 is the stand-in for CALLOUTS_MAX,
compared with it in `nco_capped` and read nowhere else. The step it
needed: that a listed callout is one of the instance's was not among
callout_thm.lean's theorems, so `Ranged` (an armed callout is at
most NCO) is proved here of every reachable state: the one store of
1 to an `armed` word is `callout_set`'s, of its own `co`
(`CpuOK.co`); every other instruction but two stores of 0 writes no
`armed` word, which is a check of the program's text.

What this is not: a count of the kernel's callouts by a theorem. The
two-a-thread is trusted reading of two call sites; enforcing it
would be a count like `thread_live`'s.
-/

set_option warningAsError true
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-- The instance's callouts are within the cap. -/
theorem nco_capped : NCO ≤ Threads.CALLOUTS_MAX := by decide

/-- An armed callout is one of the instance's. -/
def Ranged (s : Sys n) : Prop := ∀ x, s.g "armed" x ≠ 0 → x ≤ NCO

/-- Every instruction but the three stores at 60, 117 and 158 writes
no `armed` word. -/
theorem armed_tbl : ((List.range 172).all fun p => p == 60 || p == 117 || p == 158 ||
    match progL[p]? with
    | some i => i.keepsW "armed"
    | none => true) = true := by decide +kernel

theorem armed_kept {p : Nat} (hp : p ≠ 60 ∧ p ≠ 117 ∧ p ≠ 158) (ins : Instr)
    (hi : prog[p]? = some ins) : ins.keepsW "armed" = true := by
  rw [prog_eq] at hi
  have hlt : p < 172 := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    rwa [progL_length] at this
  have := List.all_eq_true.1 armed_tbl p (List.mem_range.2 hlt)
  simp only [hi, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with ((h | h) | h) | h
  · exact absurd h hp.1
  · exact absurd h hp.2.1
  · exact absurd h hp.2.2
  · exact h

/-- A plain store's step. -/
theorem store_g {k : Fin n} {v : Nat} {r : Ref} {e : Expr}
    (hi : prog[(s.cpu k).pc]? = some (.store r e)) :
    (step prog s k v).g = s.g.set r.name (r.eval (s.cpu k)) (e.eval (s.cpu k)) := by
  simp [step, hi, execInstr]

theorem ranged_step {Q : Nat → List Nat} (hI : Inv s Q) (h : Ranged s) (k : Fin n) (v : Nat) :
    Ranged (step prog s k v) := by
  intro x hx
  by_cases hp : (s.cpu k).pc = 60 ∨ (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 158
  · rcases hp with hp | hp | hp
    · have hi : prog[(s.cpu k).pc]? = some (.store (Ref.at "armed" (.var "rc")) (.lit 0)) := by
        rw [hp, prog_eq]; rfl
      rw [store_g hi] at hx
      by_cases e : x = (s.cpu k).l "rc"
      · simp [Store.set_def, e, Ref.at, Ref.eval, Expr.eval] at hx
      · exact h x (by simpa [Store.set_def, e, Ref.at, Ref.eval, Expr.eval] using hx)
    · have hi : prog[(s.cpu k).pc]? = some (.store (Ref.at "armed" (.var "co")) (.lit 1)) := by
        rw [hp, prog_eq]; rfl
      rw [store_g hi] at hx
      by_cases e : x = (s.cpu k).l "co"
      · rw [e]; exact ((hI.cpu k).co (by omega)).2
      · exact h x (by simpa [Store.set_def, e, Ref.at, Ref.eval, Expr.eval] using hx)
    · have hi : prog[(s.cpu k).pc]? = some (.store (Ref.at "armed" (.var "co")) (.lit 0)) := by
        rw [hp, prog_eq]; rfl
      rw [store_g hi] at hx
      by_cases e : x = (s.cpu k).l "co"
      · simp [Store.set_def, e, Ref.at, Ref.eval, Expr.eval] at hx
      · exact h x (by simpa [Store.set_def, e, Ref.at, Ref.eval, Expr.eval] using hx)
  · rw [step_keepsW (w := "armed") (fun ins hi => armed_kept (by omega) ins hi) x] at hx
    exact h x hx

/-- An armed callout is one of the instance's, in every reachable
state. -/
theorem ranged_reach (hr : Reach prog (init n) s) : Ranged s := by
  induction hr with
  | refl => intro x hx; exact absurd rfl hx
  | next i v hr' ih =>
    obtain ⟨Q, hQ⟩ := inv_reach hr'
    exact ranged_step hQ ih i v

/-- **A CPU's callout list holds at most CALLOUTS_MAX callouts.** -/
theorem armed_capped (hr : Reach prog (init n) s) (c : Nat) (M : List Nat)
    (hM : Chain (Nxt s.g) (s.g "chead" c) M) : M.length ≤ Threads.CALLOUTS_MAX := by
  obtain ⟨hnd, hmem⟩ := listed hr c M hM
  have hR := ranged_reach hr
  exact Threads.nodup_capped nco_capped hnd fun x hx =>
    ⟨Chain.mem_ne_zero hM hx, hR x (by rw [(hmem x hx).1]; decide)⟩

/-- The same under x86-TSO, of the state with the buffers drained. -/
theorem armed_capped_tso {T : SysT n} (h : ReachT prog (initT n) T) (c : Nat) (M : List Nat)
    (hM : Chain (Nxt T.view.g) (T.view.g "chead" c) M) : M.length ≤ Threads.CALLOUTS_MAX :=
  armed_capped (callout_tso h) c M hM

/-- info: 'Time.Callout.armed_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms armed_capped

/-- info: 'Time.Callout.armed_capped_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms armed_capped_tso

end Time.Callout
