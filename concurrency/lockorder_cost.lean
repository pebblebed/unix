-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lockorder_held

/-! # Successful checked run-queue paths in source-model steps

As in arch/x86_64/hal/masked_ends.lean, one load, store, local assignment,
primitive, conditional branch or loop back edge is one step. Address
arithmetic and comparisons in an expression are part of its instruction.
Calls inline their bodies. These words describe the successful C paths
in lockorder.c and corelock_prims.h. A short-circuited range test may
use fewer steps than lookupStart. Reading these words against C is the
same trusted source-to-model correspondence as for the other masked ends.
No instruction timing or compiler optimization enters this count.
-/
set_option warningAsError true
namespace Concurrency.LockOrder

private abbrev Path := List String
private def mask : Path := ["read IF", "cli", "return IF"]
private def restore : Path := ["test saved IF", "sti or cli"]
private def mine : Path := ["cpu_id", "check CPU index", "return CPU record"]
private def disablePreempt : Path :=
  mask ++ ["cpu_id", "load preempt_count", "store incremented count"] ++ restore

/-- The wrapper and then the real acquire each take a preemption reference.
Releasing only the wrapper's reference short-circuits the reschedule test. -/
theorem record_keeps_preempt_off (previous : Nat) : 0 < (previous + 1 + 1) - 1 := by omega

private def enableWhileHeld : Path :=
  mask ++ ["cpu_id", "load preempt_count", "store decremented count", "test count zero"] ++ restore

/-- Through the queue address lookup. A failed CPU slot tests both addresses,
increments i and jumps back. The matching slot returns immediately. -/
private def lookupStart : Path :=
  ["read caller", "sleepq lower", "sleepq upper", "callout lower", "callout upper", "i = 0"]
private def lookupMiss : Path := ["loop guard", "regular", "pinned", "increment i", "back edge"]

def lookupCost (tests : Nat) : Nat :=
  let misses := (tests - 1) / 2
  lookupStart.length + misses * lookupMiss.length + 1 + (tests - 2 * misses) + 1

private def checkStart : Path :=
  ["load key for mixed_check", "scheduler leaf returns"] ++ disablePreempt ++ mask ++ mine ++ ["i = 0"]
private def checkGuard : Path := ["load held count", "test loop guard"]
/-- On a returning queue-class check d < CORE_RQ. Equality would panic.
The second leaf lookup is short-circuited unless the held class is a leaf. -/
private def checkTrip (leaf : Bool) : Path :=
  checkGuard ++ ["load held class", "test d > rq", "test equality", "load held class key", "test leaf"] ++
  (if leaf then ["load rq key", "test leaf"] else []) ++
  ["test bad", "increment i", "back edge"]

private def takeTicket : Path := checkGuard ++ restore ++ disablePreempt ++ ["fetch ticket"]
def admissionCost (tests : Nat) (leaves : List Bool) : Nat :=
  lookupCost tests + checkStart.length + (leaves.map (fun b => (checkTrip b).length)).sum +
    takeTicket.length

def ADMISSION_MAX (slots : Nat) : Nat :=
  lookupCost (2 * slots) + checkStart.length + CORE_DEPTH * (checkTrip true).length + takeTicket.length

private theorem checks_le (bs : List Bool) :
    (bs.map (fun b => (checkTrip b).length)).sum ≤ bs.length * (checkTrip true).length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    cases b <;> simp [checkTrip, checkGuard] at * <;> omega

theorem admission_le {rq pin key slots tests depth} {leaves : List Bool}
    (lookup : QueueLookup rq pin key slots 0 tests) (h : DepthReach depth)
    (check : Forward depth 0 leaves.length) : admissionCost tests leaves ≤ ADMISSION_MAX slots := by
  obtain ⟨nt, nc⟩ := before_queue_ticket lookup h check
  have trips := checks_le leaves
  unfold admissionCost ADMISSION_MAX lookupCost
  simp [lookupMiss, checkTrip, checkGuard, CORE_DEPTH] at *
  omega

/-- The admission of a CPU that holds at most `depth` core locks: the
order check makes a trip a held lock. `ADMISSION_MAX` is this at the
record's size. -/
def ADMISSION_AT (slots depth : Nat) : Nat :=
  lookupCost (2 * slots) + checkStart.length + depth * (checkTrip true).length + takeTicket.length

theorem admission_at_full (slots : Nat) : ADMISSION_AT slots CORE_DEPTH = ADMISSION_MAX slots := rfl

theorem admission_le_at {rq pin key slots tests depth D} {leaves : List Bool}
    (lookup : QueueLookup rq pin key slots 0 tests) (check : Forward depth 0 leaves.length)
    (hd : depth ≤ D) : admissionCost tests leaves ≤ ADMISSION_AT slots D := by
  have nt : tests ≤ 2 * slots := by simpa using queue_lookup_bounded lookup
  have nc : leaves.length = depth := by simpa using forward_count check
  have trips := checks_le leaves
  have hm := Nat.mul_le_mul_right (checkTrip true).length (nc ▸ hd : leaves.length ≤ D)
  unfold admissionCost ADMISSION_AT lookupCost
  simp [lookupMiss, checkTrip, checkGuard] at *
  omega

/-- After polling succeeds, through the wrapper's return to the queue body.
Each source-level use of h->n in an address is charged a load. -/
def recordPath : List String :=
  mask ++ ["load n", "test full", "load n", "store lock", "load n", "store class",
           "load n", "store incremented n"] ++ restore ++ enableWhileHeld

private def dropStart : Path := ["read caller"] ++ mask ++ mine ++ ["load n into i"]
private def probe : Path := ["test i positive", "load held lock", "compare lock"]
private def missed : Path := ["decrement i", "back edge"]
private def moveGuard : Path := ["load n", "test i < n"]
private def moveEntry : Path :=
  moveGuard ++ ["load lock", "store lock", "load class", "store class", "increment i", "back edge"]
private def dropEnd : Path :=
  moveGuard ++ ["load n", "store decremented n"] ++ restore

/-- The successful search compares the matching lock too. The release
fetch-add is already counted by Whole4. Its later preempt_enable lies
after the operation's endpoint. -/
def dropCost (probes moves : Nat) : Nat :=
  dropStart.length + probes * probe.length + (probes - 1) * missed.length + 1 +
    moves * moveEntry.length + dropEnd.length  -- the one is the lost-lock test

/-- Work up to a point in a returning core_drop of a run-queue lock,
witnessed by the CPU's reachable record and the full search and copy.
A trace may stop inside the drop, so the counts may be a prefix. -/
structure QueueDropPrefix (probes moves : Nat) : Prop where
  counted : ∃ (cls : Nat → CoreClass) (h : List Nat) (l : Nat) (r : Found) (total : Nat),
    HeldReach cls h ∧ cls l = .rq ∧ findHeld (fun i => h.getD i 0) l h.length = some r ∧
    Forward h.length r.pos total ∧ probes ≤ r.probes ∧ moves ≤ total

/-- The queue lock is the newest entry (lockorder_held.lean, rq_drop). -/
def QUEUE_DROP_MAX : Nat := dropCost 1 0

theorem queue_drop_le {probes moves : Nat} (d : QueueDropPrefix probes moves) :
    dropCost probes moves ≤ QUEUE_DROP_MAX := by
  obtain ⟨cls, h, l, r, total, reach, queue, found, copy, hp, hm⟩ := d.counted
  obtain ⟨one, none⟩ := rq_drop reach queue found copy
  have : moves = 0 := by omega
  subst this
  unfold QUEUE_DROP_MAX dropCost
  simp [probe, missed]
  omega

/-- The drop's cost grows with its search and with its copy. -/
theorem dropCost_mono {p p' m m' : Nat} (hp : p ≤ p') (hm : m ≤ m') :
    dropCost p m ≤ dropCost p' m' := by
  unfold dropCost
  have h1 := Nat.mul_le_mul_right probe.length hp
  have h2 := Nat.mul_le_mul_right missed.length (Nat.sub_le_sub_right hp 1)
  have h3 := Nat.mul_le_mul_right moveEntry.length hm
  omega

/-- A drop of any lock a CPU holds: the oldest entry of a full record
(lockorder_bound.lean, reachable_drop_bounded). What a drop is charged
where no theorem says the lock is the newest held. -/
def DROP_MAX : Nat := dropCost CORE_DEPTH (CORE_DEPTH - 1)

theorem drop_max_is : DROP_MAX = 213 := by decide

end Concurrency.LockOrder
