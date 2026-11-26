-- Copyright 2026 Pebblebed Management Company, LLC.
import memory_management.page_alloc.frame
import concurrency.adaptive_contract

/-!
# memory_management/page_alloc/frame_call.lean

The frame allocator's mutual exclusion as a corollary of the adaptive
lock's (concurrency/adaptive_contract.lean, `Sections.mutex`; PLAN.md,
"x-calls-by-contract").

frame.lean proves `Inv.mutex`, two holders of the allocator's lock
are one CPU, from a clause of its own invariant (`holds`: a holder's
thread is the owner word's value), which its step theorem carries
through each of the 57 instructions of the program over the lock's
specification: the two compare-and-swaps, the three releases, and a
frame lemma at every other pc. That proof stays where it is. Here the
same statement, of the states the program reaches, comes from the
lock's contract instead: the allocator declares its two sections
(`freeSec`, 15 and 18 to 28, and `allocSec`, 40, 43 to 45 and 47 to
53: `holdsL`'s pcs and 47, a jump no CPU reaches, after the early
return's, which stands between the release at 45 and the rest), each
with the lock's name, the constant `&frame_lock`; a check of the
program's text says they are its shape (`secs_ok`: entered only by
an acquire's return, left only by a release, no owner word written
but by the two calls), and of the allocator's own invariant
two facts about its locals are used: at a compare-and-swap `self` is
the CPU's thread, and at a compare-and-swap and at a release `l` is
the allocator's lock.
The owner word's part is the lock's theorem.
-/

set_option warningAsError true

namespace MemoryManagement.Frame
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The free's section: its acquire at 10, its release at 28. -/
def freeSec : Section :=
  { acq := 10
    rel := [28]
    held := fun pc => pc == 15 || (decide (18 ≤ pc) && decide (pc ≤ 28))
    lock := lockSym }

/-- The alloc's: its acquire at 35, its releases at 45 (the empty
list's) and 53. -/
def allocSec : Section :=
  { acq := 35
    rel := [45, 53]
    held := fun pc => pc == 40 || (decide (43 ≤ pc) && decide (pc ≤ 45)) ||
      (decide (47 ≤ pc) && decide (pc ≤ 53))
    lock := lockSym }

/-- The allocator's calls of the lock and its sections. -/
def secs : Sections := { sites := ⟨[10, 35], [28, 45, 53]⟩, secs := [freeSec, allocSec] }

/-- The sections are the program's shape. -/
theorem secs_ok : secs.ok progA = true := by decide

theorem holdsL_inSec (c : Cpu) (h : holdsL c) : freeSec.inSec c ∨ allocSec.inSec c := by
  simp only [holdsL, Section.inSec, freeSec, allocSec, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h ⊢
  omega

/-- frame.lean's `Inv.mutex`, of the states the allocator reaches,
from the lock's exclusion. -/
theorem mutex_call {n : Nat} {s : Sys n} (hr : Reach progA (init n) s) (c c' : Fin n)
    (hc : holdsL (s.cpu c)) (hc' : holdsL (s.cpu c')) : c = c' := by
  have hT : ∀ {n : Nat} {s : Sys n}, Reach progA (init n) s → ∀ k : Fin n, ∀ b ∈ secs.secs,
      (s.cpu k).pc = b.acq + 3 →
        (s.cpu k).l "self" = k.val + 1 ∧ (s.cpu k).l "l" = b.lock.eval (s.cpu k) := by
    intro n s hr k b hb hk
    have hi := inv_reach hr
    have hpc : (s.cpu k).pc = 13 ∨ (s.cpu k).pc = 38 := by
      simp only [secs, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> simp only [freeSec, allocSec] at hk <;> omega
    have hlock : b.lock = lockSym := by
      simp only [secs, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> rfl
    rw [(hi.cpu k).self (by omega), hi.ids, (hi.cpu k).lOne (by omega), hlock]
    exact ⟨rfl, rfl⟩
  have hR : ∀ {n : Nat} {s : Sys n}, Reach progA (init n) s → ∀ k : Fin n, ∀ b ∈ secs.secs,
      (s.cpu k).pc ∈ b.rel → (s.cpu k).l "l" = b.lock.eval (s.cpu k) := by
    intro n s hr k b hb hk
    have hi := inv_reach hr
    simp only [secs, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp only [freeSec, allocSec, List.mem_cons, List.not_mem_nil,
      or_false] at hk <;> rw [(hi.cpu k).lOne (by omega)] <;> rfl
  rcases holdsL_inSec _ hc with h1 | h1 <;> rcases holdsL_inSec _ hc' with h2 | h2
  · exact Sections.mutex secs_ok hT hR hr c c' (b := freeSec) (b' := freeSec) (by simp [secs])
      (by simp [secs]) h1 h2 rfl
  · exact Sections.mutex secs_ok hT hR hr c c' (b := freeSec) (b' := allocSec) (by simp [secs])
      (by simp [secs]) h1 h2 rfl
  · exact Sections.mutex secs_ok hT hR hr c c' (b := allocSec) (b' := freeSec) (by simp [secs])
      (by simp [secs]) h1 h2 rfl
  · exact Sections.mutex secs_ok hT hR hr c c' (b := allocSec) (b' := allocSec) (by simp [secs])
      (by simp [secs]) h1 h2 rfl

/-- info: 'MemoryManagement.Frame.mutex_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutex_call

end MemoryManagement.Frame
