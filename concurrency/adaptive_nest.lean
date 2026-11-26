-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.mm_calls
import concurrency.adaptive_contract

/-!
# concurrency/adaptive_nest.lean

Two locks held at once, by the lock's contract: the nesting client
for concurrency/adaptive_contract.lean's `Sections.mutex` (PLAN.md,
"x-calls-by-contract").

proc/mm_calls.lean is the callers' discipline of the mm: a memory
call takes the mm's lock, and inside it the space's lock for each
section of the vm call it makes, eight sections in all, one of them
with no mm lock around it. Its program has one local `l` for the
lock a call names, assigned before every acquire and every release,
so inside the mm's section `l` is the space's lock most of the time.
It proves `mutex_mm` and `mutex_sp` from two clauses of its own
invariant (`hmm`, `hsp`), carried through each of its 159
instructions; that proof is not touched and this module only reads
proc/mm_calls.lean.

Here the same two statements, of the states the program reaches, are
corollaries of the lock's exclusion. The client declares nine
sections: the mm's (`mmSec`: acquire at 7, release at 142, held at 12
and from 15 to 142, the lock's name the constant MM) and one for
each acquire of the space's lock (`spSec a r`: held at `a + 5` and
from `a + 8` to its release `r`, the lock's name the constant
SPACE). `secs_ok` is the check of the text. Of the client's
invariant three clauses about its locals are used (`self`, `lmm`,
`lsp`): at a compare-and-swap `self` is the CPU's thread, and at a
compare-and-swap and at a release `l` is the lock the section names.

What it gives for the two locks at once is `both`: a CPU inside a
space section inside the mm's holds both, each by its own section's
clause. Nothing is said of the order: that the mm's lock is taken
first is LOCKORDER's (class mm before class space) and the
checker's.

Why this client. vm/kva.lean and vm/space_sim.lean take one lock at
a time in their models. files/pipe2.lean nests (the pipe's call
mutex around its lock) but takes the call mutex only when a flag is
set and takes it again inside a loop after sleeping, so the pcs at
which it is held are not a set of pcs: that client is outside a
check of the text, and keeps its own invariant (PLAN.md has this as
a finding).
-/

set_option warningAsError true

namespace Proc.MmCalls
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The mm's section. -/
def mmSec : Section :=
  { acq := 7
    rel := [142]
    held := fun pc => pc == 12 || (decide (15 ≤ pc) && decide (pc ≤ 142))
    lock := MM }

/-- A section of the space's lock: its acquire's first pc and its
release. -/
def spSec (a r : Nat) : Section :=
  { acq := a
    rel := [r]
    held := fun pc => pc == a + 5 || (decide (a + 8 ≤ pc) && decide (pc ≤ r))
    lock := SP }

/-- The space's sections: seven inside the mm's, the last alone. -/
def spAt : List (Nat × Nat) :=
  [(16, 25), (29, 42), (49, 61), (64, 80), (86, 98), (101, 117), (124, 138), (145, 157)]

/-- The program's calls of the lock and its sections. -/
def secs : Sections :=
  { sites := ⟨[7, 16, 29, 49, 64, 86, 101, 124, 145], [25, 42, 61, 80, 98, 117, 138, 142, 157]⟩
    secs := mmSec :: spAt.map (fun p => spSec p.1 p.2) }

set_option maxRecDepth 100000 in
/-- The sections are the program's shape. -/
theorem secs_ok : secs.ok prog = true := by decide +kernel

theorem mem_secs {b : Section} (hb : b ∈ secs.secs) :
    b = mmSec ∨ ∃ p ∈ spAt, b = spSec p.1 p.2 := by
  simp only [secs, List.mem_cons, List.mem_map] at hb
  rcases hb with h | ⟨p, hp, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, hp, rfl⟩

theorem spAt_cases {p : Nat × Nat} (hp : p ∈ spAt) :
    p = (16, 25) ∨ p = (29, 42) ∨ p = (49, 61) ∨ p = (64, 80) ∨ p = (86, 98) ∨ p = (101, 117) ∨
    p = (124, 138) ∨ p = (145, 157) := by
  simpa [spAt] using hp

theorem hT {n : Nat} {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (b : Section)
    (hb : b ∈ secs.secs) (hk : (s.cpu k).pc = b.acq + 3) :
    (s.cpu k).l "self" = k.val + 1 ∧ (s.cpu k).l "l" = b.lock.eval (s.cpu k) := by
  have hi := inv_reach hr
  rcases mem_secs hb with rfl | ⟨p, hp, rfl⟩
  · simp only [mmSec] at hk
    exact ⟨by rw [(hi.cpu k).self (by omega), hi.ids], (hi.cpu k).lmm (by omega)⟩
  · rcases spAt_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [spSec] at hk ⊢ <;>
      exact ⟨by rw [(hi.cpu k).self (by omega), hi.ids], (hi.cpu k).lsp (by unfold inSP; omega)⟩

theorem hR {n : Nat} {s : Sys n} (hr : Reach prog (init n) s) (k : Fin n) (b : Section)
    (hb : b ∈ secs.secs) (hk : (s.cpu k).pc ∈ b.rel) :
    (s.cpu k).l "l" = b.lock.eval (s.cpu k) := by
  have hi := inv_reach hr
  rcases mem_secs hb with rfl | ⟨p, hp, rfl⟩
  · simp only [mmSec, List.mem_cons, List.not_mem_nil, or_false] at hk
    exact (hi.cpu k).lmm (by omega)
  · rcases spAt_cases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [spSec, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢ <;>
      exact (hi.cpu k).lsp (by unfold inSP; omega)

theorem holdsMM_inSec (c : Cpu) (h : holdsMM c) : mmSec.inSec c := by
  simp only [holdsMM, Section.inSec, mmSec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h ⊢
  omega

theorem holdsSP_inSec (c : Cpu) (h : holdsSP c) : ∃ p ∈ spAt, (spSec p.1 p.2).inSec c := by
  have key : ∀ a r, (a, r) ∈ spAt →
      ((c.pc = a + 4 ∧ c.l "old" = 0) ∨ c.pc = a + 5 ∨ (a + 8 ≤ c.pc ∧ c.pc ≤ r)) →
      ∃ p ∈ spAt, (spSec p.1 p.2).inSec c := by
    intro a r hm hc
    refine ⟨(a, r), hm, ?_⟩
    simp only [Section.inSec, spSec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    omega
  unfold holdsSP at h
  by_cases h1 : c.pc ≤ 25
  · exact key 16 25 (by simp [spAt]) (by omega)
  by_cases h2 : c.pc ≤ 42
  · exact key 29 42 (by simp [spAt]) (by omega)
  by_cases h3 : c.pc ≤ 61
  · exact key 49 61 (by simp [spAt]) (by omega)
  by_cases h4 : c.pc ≤ 80
  · exact key 64 80 (by simp [spAt]) (by omega)
  by_cases h5 : c.pc ≤ 98
  · exact key 86 98 (by simp [spAt]) (by omega)
  by_cases h6 : c.pc ≤ 117
  · exact key 101 117 (by simp [spAt]) (by omega)
  by_cases h7 : c.pc ≤ 138
  · exact key 124 138 (by simp [spAt]) (by omega)
  · exact key 145 157 (by simp [spAt]) (by omega)

theorem mmSec_mem : mmSec ∈ secs.secs := by simp [secs]
theorem spSec_mem {p : Nat × Nat} (hp : p ∈ spAt) : spSec p.1 p.2 ∈ secs.secs := by
  simp only [secs, List.mem_cons, List.mem_map]
  exact Or.inr ⟨p, hp, rfl⟩

/-- proc/mm_calls.lean's `mutex_mm`, of the states the program
reaches, from the lock's exclusion. -/
theorem mutex_mm_call {n : Nat} {s : Sys n} (hr : Reach prog (init n) s) {c k : Fin n}
    (hc : holdsMM (s.cpu c)) (hk : holdsMM (s.cpu k)) : c = k :=
  Sections.mutex secs_ok hT hR hr c k mmSec_mem mmSec_mem (holdsMM_inSec _ hc)
    (holdsMM_inSec _ hk) rfl

/-- Its `mutex_sp`, the same way: two CPUs in sections of the space's
lock, whichever of the eight, are one CPU. -/
theorem mutex_sp_call {n : Nat} {s : Sys n} (hr : Reach prog (init n) s) {c k : Fin n}
    (hc : holdsSP (s.cpu c)) (hk : holdsSP (s.cpu k)) : c = k := by
  obtain ⟨p, hp, hpc⟩ := holdsSP_inSec _ hc
  obtain ⟨q, hq, hqk⟩ := holdsSP_inSec _ hk
  exact Sections.mutex secs_ok hT hR hr c k (spSec_mem hp) (spSec_mem hq) hpc hqk rfl

/-- **Two locks at once.** A CPU in a section of the space's lock
inside the mm's section owns both: each owner word is its thread, by
its own section's clause. -/
theorem both {n : Nat} {s : Sys n} (hr : Reach prog (init n) s) (c : Fin n)
    (hm : holdsMM (s.cpu c)) (hs : holdsSP (s.cpu c)) :
    s.g "owner" 2 = c.val + 1 ∧ s.g "owner" 1 = c.val + 1 := by
  have ho := Sections.owns secs_ok hT hR hr
  obtain ⟨p, hp, hpc⟩ := holdsSP_inSec _ hs
  exact ⟨ho.own c mmSec mmSec_mem (holdsMM_inSec _ hm), ho.own c _ (spSec_mem hp) hpc⟩

/-- info: 'Proc.MmCalls.mutex_mm_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutex_mm_call

/-- info: 'Proc.MmCalls.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms both

end Proc.MmCalls
