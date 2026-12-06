-- Copyright 2026 Pebblebed Management Company, LLC.
import Init

/-! # Work inside the default core-lock wrappers

The lock-order checker keeps a private array of held locks for each CPU.
It reads or updates the array masked. A successful `core_drop` searches
backwards for the lock, then shifts each newer entry once, copying both
its lock and its class. Model the actual indices: `n` is the array length,
and the backwards search compares slot `i - 1` before decrementing `i`.

The counts here are comparisons and entry moves. Fixed instructions,
the arithmetic and branches in each loop, and the time spent awaiting other
tickets belong to the scheduler's enclosing bound.
-/
set_option warningAsError true

namespace Concurrency.LockOrder

/-- Capacity of the core_held arrays in concurrency/lockorder.c. -/
def CORE_DEPTH : Nat := 16

/-- Changes to one CPU's record of held locks. Acquire tests for
equality with CORE_DEPTH before incrementing. Drop finds a live
entry before decrementing. Both updates run with interrupts masked. -/
inductive DepthReach : Nat → Prop where
  | initial : DepthReach 0
  | append {n} : DepthReach n → n ≠ CORE_DEPTH → DepthReach (n + 1)
  | drop {n} : DepthReach (n + 1) → DepthReach n

theorem depth_bounded {n : Nat} (h : DepthReach n) : n ≤ CORE_DEPTH := by
  induction h with
  | initial => exact Nat.zero_le _
  | append _ room ih => omega
  | drop _ ih => omega

/-- Result of the backwards search. The one-based position is also
the value of the C loop variable at entry to the copy loop. -/
structure Found where
  pos : Nat
  probes : Nat
  deriving DecidableEq, Repr

def findHeld (held : Nat → Nat) (lock : Nat) : Nat → Option Found
  | 0 => none
  | i + 1 =>
    if held i = lock then some ⟨i + 1, 1⟩
    else (findHeld held lock i).map fun r => { r with probes := r.probes + 1 }

/-- The forward loop shared by core_check and core_drop. A trip reads
a held class in the check, or moves a lock and its class in the drop. -/
inductive Forward (n : Nat) : Nat → Nat → Prop where
  | done {i} : n ≤ i → Forward n i 0
  | next {i moves} : i < n → Forward n (i + 1) moves → Forward n i (moves + 1)

theorem findHeld_count {held lock n r} (found : findHeld held lock n = some r) :
    0 < r.pos ∧ r.pos ≤ n ∧ r.probes + r.pos = n + 1 := by
  induction n generalizing r with
  | zero => simp [findHeld] at found
  | succ i ih =>
    simp only [findHeld] at found
    split at found
    · cases found; simp [Nat.add_comm]
    · cases prev : findHeld held lock i with
      | none => simp [prev] at found
      | some old =>
        simp only [prev, Option.map_some, Option.some.injEq] at found
        subst r
        obtain ⟨lo, hi, count⟩ := ih prev
        exact ⟨lo, Nat.le.step hi, by dsimp; omega⟩

theorem forward_count {n i moves : Nat} (h : Forward n i moves) : moves = n - i := by
  induction h with
  | done hi => omega
  | next hi _ ih => omega

/-- core_class locates a run-queue lock in constant time by its byte
offset within ccb[]: regular matches the first offset test (1 test),
pinned matches the second (2 tests). Independent of MAX_CPUS (PEB-1129). -/
inductive QueueLookup (rqOff pinOff off : Nat) : Nat → Prop where
  | regular : off = rqOff → QueueLookup rqOff pinOff off 1
  | pinned : off ≠ rqOff → off = pinOff → QueueLookup rqOff pinOff off 2

theorem queue_lookup_bounded {rqOff pinOff off tests}
    (h : QueueLookup rqOff pinOff off tests) : tests ≤ 2 := by
  cases h <;> omega

theorem queue_lookup_exists {rqOff pinOff off} (present : off = rqOff ∨ off = pinOff) :
    ∃ tests, QueueLookup rqOff pinOff off tests := by
  by_cases regular : off = rqOff
  · exact ⟨1, .regular regular⟩
  · exact ⟨2, .pinned regular (present.resolve_left regular)⟩

/-- The constant-time lookup and the order check before the real acquire
on a queue-class lock. The mixed adaptive-class check returns immediately
for this class. -/
theorem before_queue_ticket {rqOff pinOff off tests n checks}
    (lookup : QueueLookup rqOff pinOff off tests) (depth : DepthReach n)
    (check : Forward n 0 checks) :
    tests ≤ 2 ∧ checks ≤ CORE_DEPTH :=
  ⟨queue_lookup_bounded lookup, by simpa [forward_count check] using depth_bounded depth⟩

/-- Of all returning executions, moving the oldest lock out of a full
array attains both maxima. The search also reads the matching entry. -/
theorem drop_bounded {held lock n r moves} (depth : n ≤ CORE_DEPTH)
    (found : findHeld held lock n = some r) (copy : Forward n r.pos moves) :
    r.probes = moves + 1 ∧ r.probes ≤ CORE_DEPTH ∧ moves < CORE_DEPTH := by
  obtain ⟨lo, hi, count⟩ := findHeld_count found
  have := forward_count copy
  omega

/-- Charge the search, both field copies per move, and the fixed work
in the units of the enclosing path. The successful comparison occurs
even when the most recent lock is released without copying an entry. -/
theorem drop_cost_le {held lock n r moves} (depth : n ≤ CORE_DEPTH)
    (found : findHeld held lock n = some r) (copy : Forward n r.pos moves)
    (fixed perProbe perMove : Nat) :
    fixed + r.probes * perProbe + moves * perMove ≤
      fixed + CORE_DEPTH * perProbe + (CORE_DEPTH - 1) * perMove := by
  obtain ⟨_, hp, hm⟩ := drop_bounded depth found copy
  exact Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _)
    (Nat.mul_le_mul_right _ (by omega))

theorem reachable_drop_bounded {held lock n r moves} (depth : DepthReach n)
    (found : findHeld held lock n = some r) (copy : Forward n r.pos moves) :
    r.probes ≤ CORE_DEPTH ∧ moves < CORE_DEPTH :=
  (drop_bounded (depth_bounded depth) found copy).2

/-- The checked acquire appended this lock, and no younger entry is
present when core_drop runs. The search succeeds at once. -/
theorem drop_newest (held : Nat → Nat) (n : Nat) :
    findHeld held (held n) (n + 1) = some ⟨n + 1, 1⟩ ∧ Forward (n + 1) (n + 1) 0 :=
  ⟨by simp [findHeld], .done (Nat.le_refl _)⟩

private theorem forward_exists (n i : Nat) : Forward n i (n - i) := by
  if h : i < n then
    have tail := forward_exists n (i + 1)
    have e : n - (i + 1) + 1 = n - i := by omega
    exact e ▸ Forward.next h tail
  else
    simpa [Nat.sub_eq_zero_of_le (by omega : n ≤ i)] using
      (Forward.done (by omega : n ≤ i) : Forward n i 0)
termination_by n - i

theorem drop_max_attained :
    findHeld id 0 CORE_DEPTH = some ⟨1, 16⟩ ∧ Forward CORE_DEPTH 1 15 :=
  ⟨by decide, forward_exists CORE_DEPTH 1⟩

end Concurrency.LockOrder
