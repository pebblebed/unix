-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.sleepq_inv

/-!
# scheduler/sleepq_wakers.lean

The sleep queues' share of the wakers' discipline
(threads/thread_wakers.lean): what scheduler/sleepq.lean's invariant
says of the thread a wake holds at its compare-and-swap, in the form
the lifetime theorem's join takes it. Nothing is proved again: these
are clauses of `Cross` (`member`, `pendSt`, `offNot`, `pendU`) read
at the four instructions that wake: the wake's `sched_wake` (pc
141), the requeue's two (218, its wake share; 276, where it ends
the wait of a thread whose mark is set, since X12a (ii)) and the
kick's (pc 352).

* `wake_takes_one`: the thread in a waker's hand is some CPU's
  thread asleep in its wait (phase 4: it linked itself under the
  lock, held the lock across its switch and was published BLOCKED
  before the lock was served), it is BLOCKED, it is on no list, and
  no other waker has it. That is "an arrival names an enrolled
  thread, and takes it": the token of threads/thread_wakers.lean is
  on a list or in one hand.
* `listed_in_wait`: a thread on a list is in its own wait, linked by
  itself or moved by a requeue; a thread that is not in
  sleepq_wait, the caller of thread_exit among them, is on none.

The timer's kick and the signal's are the same `sleepq_kick`, the
fourth instruction: whatever thread a kick was handed, the thread it
wakes is one it found on a list under that list's lock.
-/

set_option warningAsError true

namespace Scheduler.Sleepq
open Model

variable {n : Nat}

/-- At a wake's compare-and-swap. -/
def atWake (c : Cpu) : Prop := c.pc = 141 ∨ c.pc = 218 ∨ c.pc = 276 ∨ c.pc = 352

/-- The thread in a CPU's hand there. -/
def waking (c : Cpu) : Nat := if c.pc = 352 then c.l "kt" else c.l "dt"

theorem hand_off {s : Sys n} (hi : Inv s) (c : Fin n) (hp : atWake (s.cpu c)) :
    (view (s.cpu c)).off = waking (s.cpu c) ∧ waking (s.cpu c) ≠ 0 := by
  have hl := hi.loc c
  rcases hp with hp | hp | hp | hp
  · have hw : waking (s.cpu c) = (s.cpu c).l "dt" := by simp [waking, hp]
    rw [hw]
    refine ⟨?_, ?_⟩
    · rw [view_off_of (by unfold pending; omega), hl.uD1b (by omega), hl.dD1b (by omega)]
    · rw [hl.dD1b (by omega)]; exact hl.ncNZ (by omega)
  · have hw : waking (s.cpu c) = (s.cpu c).l "dt" := by simp [waking, hp]
    rw [hw]
    refine ⟨?_, ?_⟩
    · rw [view_off_of (by unfold pending; omega), hl.uD2b (by omega), hl.dD2b (by omega)]
    · rw [hl.dD2b (by omega)]; exact hl.ncNZ (by omega)
  · have hw : waking (s.cpu c) = (s.cpu c).l "dt" := by simp [waking, hp]
    rw [hw]
    refine ⟨?_, ?_⟩
    · rw [view_off_of (by unfold pending; omega), hl.uD3b (by omega), hl.dD3b (by omega)]
    · rw [hl.dD3b (by omega)]; exact hl.ncNZ (by omega)
  · have hw : waking (s.cpu c) = (s.cpu c).l "kt" := by simp [waking, hp]
    rw [hw]
    refine ⟨?_, ?_⟩
    · rw [view_off_of (by unfold pending; omega), hl.uKb (by omega)]
    · have := hl.kT (by omega); omega

/-- The thread a wake holds at its compare-and-swap is a sleeper, is
BLOCKED, is on no list and is in no other waker's hand. -/
theorem wake_takes_one {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) (c : Fin n)
    (hp : atWake (s.cpu c)) :
    (∃ w : Fin n, w.val + 1 = waking (s.cpu c) ∧ (view (s.cpu w)).ph = 4) ∧
    s.g "state" (waking (s.cpu c)) = BLOCKED ∧
    (∀ q l, 1 ≤ q → q ≤ NQ → Chain (Nxt s.g) (s.g "head" q) l → waking (s.cpu c) ∉ l) ∧
    (∀ c', atWake (s.cpu c') → waking (s.cpu c') = waking (s.cpu c) → c' = c) := by
  have hi := inv_reach hn h
  obtain ⟨L, hc, _⟩ := hi.lists
  obtain ⟨e, h0⟩ := hand_off hi c hp
  have h0' : (view (s.cpu c)).off ≠ 0 := by rw [e]; exact h0
  obtain ⟨w, e1, e2, e3⟩ := hc.th.pendSt c h0'
  rw [e] at e1 e3
  refine ⟨⟨w, e1, e2⟩, e3, ?_, ?_⟩
  · intro q l h1 h2 hl hm
    have eq : l = L q :=
      Chain.unique (fun _ _ _ a b => a.symm.trans b) hl (hc.ls.chain q h1 h2)
    rw [eq, ← e] at hm
    exact hc.th.offNot c q h0' hm
  · intro c' hp' ee
    apply Classical.byContradiction
    intro hne
    obtain ⟨e', h1⟩ := hand_off hi c' hp'
    exact hc.th.pendU c' c hne (by rw [e']; exact h1) (by rw [e', e, ee])

/-- A thread on a list is some CPU's thread in its wait: linked and
the lock held (2), published BLOCKED and the lock held (3), or
asleep (4). -/
theorem listed_in_wait {s : Sys n} (hn : n ≤ NTH) (h : Reach prog (init n) s) {q τ : Nat}
    {l : List Nat} (hq : 1 ≤ q ∧ q ≤ NQ) (hl : Chain (Nxt s.g) (s.g "head" q) l) (hτ : τ ∈ l) :
    ∃ w : Fin n, w.val + 1 = τ ∧ 2 ≤ (view (s.cpu w)).ph ∧ (view (s.cpu w)).ph ≤ 4 := by
  obtain ⟨L, hc, _⟩ := (inv_reach hn h).lists
  have eq : l = L q :=
    Chain.unique (fun _ _ _ a b => a.symm.trans b) hl (hc.ls.chain q hq.1 hq.2)
  rw [eq] at hτ
  obtain ⟨w, e1, e2, e3, -⟩ := hc.th.member q τ hτ
  exact ⟨w, e1, e2, e3⟩

/-- info: 'Scheduler.Sleepq.wake_takes_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_takes_one
/-- info: 'Scheduler.Sleepq.listed_in_wait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms listed_in_wait

end Scheduler.Sleepq
