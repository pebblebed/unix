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

/-- core_check's first test, of a run-queue-class lock: at most
RQ_UNDER held, or a panic (lockorder_held.lean, `RQ_UNDER`). -/
def rqGate : List String := ["test class rq", "load held count", "test at most RQ_UNDER"]

private def takeTicket : Path := checkGuard ++ restore ++ disablePreempt ++ ["fetch ticket"]
def admissionCost (tests : Nat) (leaves : List Bool) : Nat :=
  lookupCost tests + checkStart.length + rqGate.length +
    (leaves.map (fun b => (checkTrip b).length)).sum + takeTicket.length

def ADMISSION_MAX (slots : Nat) : Nat :=
  lookupCost (2 * slots) + checkStart.length + CORE_DEPTH * (checkTrip true).length + takeTicket.length

private theorem checks_le (bs : List Bool) :
    (bs.map (fun b => (checkTrip b).length)).sum ≤ bs.length * (checkTrip true).length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    cases b <;> simp [checkTrip, checkGuard] at * <;> omega

/-- The returning admission passed core_check's first test (`gate`), so
its order check made at most RQ_UNDER trips: within the older bound,
which counted a trip for every entry of a full record. -/
theorem admission_le {rq pin key slots tests depth} {leaves : List Bool}
    (lookup : QueueLookup rq pin key slots 0 tests) (h : DepthReach depth)
    (check : Forward depth 0 leaves.length) (gate : depth ≤ RQ_UNDER) :
    admissionCost tests leaves ≤ ADMISSION_MAX slots := by
  obtain ⟨nt, -⟩ := before_queue_ticket lookup h check
  have nc : leaves.length = depth := by simpa using forward_count check
  have trips := checks_le leaves
  have hm := Nat.mul_le_mul_right (checkTrip true).length (nc ▸ gate : leaves.length ≤ RQ_UNDER)
  unfold admissionCost ADMISSION_MAX lookupCost
  simp [lookupMiss, checkTrip, checkGuard, CORE_DEPTH, RQ_UNDER, rqGate] at *
  omega

/-- The order check's part of an admission over `depth` held core
locks, without core_check's first test: a trip a held lock.
`ADMISSION_MAX` is this at the record's size. -/
def ADMISSION_AT (slots depth : Nat) : Nat :=
  lookupCost (2 * slots) + checkStart.length + depth * (checkTrip true).length + takeTicket.length

theorem admission_at_full (slots : Nat) : ADMISSION_AT slots CORE_DEPTH = ADMISSION_MAX slots := rfl

/-- **A run-queue-class lock's admission**: the class lookup over
every CPU slot, core_check's first test, at most RQ_UNDER trips of
its order check, and the way to the ticket. -/
def ADMISSION_RQ (slots : Nat) : Nat := ADMISSION_AT slots RQ_UNDER + rqGate.length

theorem admission_le_rq {rq pin key slots tests depth} {leaves : List Bool}
    (lookup : QueueLookup rq pin key slots 0 tests) (check : Forward depth 0 leaves.length)
    (gate : depth ≤ RQ_UNDER) : admissionCost tests leaves ≤ ADMISSION_RQ slots := by
  have nt : tests ≤ 2 * slots := by simpa using queue_lookup_bounded lookup
  have nc : leaves.length = depth := by simpa using forward_count check
  have trips := checks_le leaves
  have hm := Nat.mul_le_mul_right (checkTrip true).length (nc ▸ gate : leaves.length ≤ RQ_UNDER)
  unfold admissionCost ADMISSION_RQ ADMISSION_AT lookupCost
  simp [lookupMiss, checkTrip, checkGuard, rqGate] at *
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

/-- __wrap_corelock_serve to the real serve: the lock served is the
one core lock the CPU holds, or a panic; the record is emptied. No
search and no copy. -/
def servePath : List String :=
  mask ++ mine ++
    ["load n", "test one held", "load the entry", "compare lock", "store n zero"] ++ restore

theorem serve_path_is : servePath.length = 13 := by decide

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

/-! ## A callout lock's checked paths (PLAN.md, G8p, Part 2, L2a)

time/callout.c takes callout_lock[] inside its segment's mask, so the
wrapper's whole admission is masked work of the segment. Unlike a
run-queue lock's: the class is found by the two range tests, with no
scan; mixed_check does not return at once (the class is no leaf) but
reads the thread and, in the thread's own context, makes a trip an
adaptive class the thread holds; and core_check's order check makes a
trip a core lock the CPU holds, at most CALLOUT_UNDER of them
(lockorder_held.lean, `callout_under`). The record is the same path;
the drop is `dropCost 1 0` where the lock is the newest held, which
it is at a segment's release because the segment is masked and takes
no other lock (by reading time/callout.c; not a theorem of the
checker's model). -/

private def threadSelf : Path := mask ++ ["cpu_id", "load current"] ++ restore
private def calloutLookup : Path :=
  ["read caller", "sleepq lower", "sleepq upper", "callout lower", "callout upper", "return class"]
/-- mixed_check to its loop in a thread's own context. In a stub it
returns after `test entries` and a read and a test of the flag, as
many steps with no trip. -/
private def mixedStart : Path :=
  ["load key for mixed_check", "test leaf"] ++ threadSelf ++
    ["test no thread", "load lock_entries", "test entries", "load lock_classes", "test empty"]
private def mixedTrip : Path :=
  ["count trailing zeros", "load core key", "load class key", "test order", "clear lowest bit",
   "test empty", "back edge"]
private def calloutCheckStart : Path :=
  disablePreempt ++ mask ++ mine ++ ["test class rq", "i = 0"]

/-- concurrency/adaptive.h's ADAPTIVE_NCLASS: the adaptive classes a
thread can hold, a trip of mixed_check each. -/
def ADAPTIVE_NCLASS : Nat := 16

/-- A returning admission of a callout lock, wrapper entry to the
ticket's fetch: `mixed` adaptive classes held by the thread, `held`
core locks held by the CPU, none of them a leaf. -/
def calloutAdmissionCost (mixed held : Nat) : Nat :=
  calloutLookup.length + mixedStart.length + mixed * mixedTrip.length +
    calloutCheckStart.length + held * (checkTrip false).length + takeTicket.length

/-- **A callout lock's admission.** -/
def ADMISSION_CALLOUT : Nat := calloutAdmissionCost ADAPTIVE_NCLASS CALLOUT_UNDER

theorem callout_admission_le {mixed held : Nat} (hm : mixed ≤ ADAPTIVE_NCLASS)
    (hh : held ≤ CALLOUT_UNDER) : calloutAdmissionCost mixed held ≤ ADMISSION_CALLOUT := by
  unfold ADMISSION_CALLOUT calloutAdmissionCost
  have h1 := Nat.mul_le_mul_right mixedTrip.length hm
  have h2 := Nat.mul_le_mul_right (checkTrip false).length hh
  omega

theorem admission_callout_is : ADMISSION_CALLOUT = 201 := by decide

/-- The witness of a returning callout admission by the checker's
model: the record reached, the lock's class, the order check passed. -/
theorem callout_admission_bounded {cls : Nat → CoreClass} {h : List Nat} {l mixed : Nat}
    (reach : HeldReach cls h) (callout : cls l = .callout)
    (ok : ∀ e ∈ h, refuses cls e l = false) (hm : mixed ≤ ADAPTIVE_NCLASS) :
    calloutAdmissionCost mixed h.length ≤ ADMISSION_CALLOUT :=
  callout_admission_le hm (callout_under reach callout ok)

/-! ## The wrappers' masked parts, for a caller that is not masked

Each core wrapper masks around its reads and writes of the CPU's
record. For a caller that is itself unmasked these are masked
stretches of their own (arch/x86_64/hal/intr_off_max.lean's
`LOCKORDER_MAX`). -/

/-- core_check under its mask, over `depth` held entries. -/
def checkMasked (depth : Nat) : Nat :=
  mask.length + mine.length + rqGate.length + 1 + depth * (checkTrip true).length +
    checkGuard.length + restore.length

/-- The record under its mask. -/
def recordMasked : Nat := mask.length + 8 + restore.length

/-- The longest masked part of a core wrapper: the check over a full
record, the record, or the drop of the oldest entry of a full record. -/
def WRAPPER_MASKED_MAX : Nat := max (checkMasked CORE_DEPTH) (max recordMasked DROP_MAX)

theorem wrapper_masked_is : WRAPPER_MASKED_MAX = 213 := by decide
theorem check_masked_is : checkMasked CORE_DEPTH = 206 := by decide

/-! ## The two wrappers around an entry

`__wrap_intr_dispatch` counts the entry on the thread it interrupts
before the call and uncounts it after; `__wrap_user_return_prepare`
tests the thread's set of classes after the call. Both run masked,
inside the gate, and the counts by reading of the functions they wrap
(arch/x86_64/hal/intr_off_max.lean, DISPATCH_MAX and USER_RETURN_MAX)
have none of this. -/

/-- `__wrap_intr_dispatch` to its call of the real dispatch. -/
def dispatchWrapIn : List String :=
  threadSelf ++ ["test no thread", "load lock_entries", "store incremented"]
/-- And after it. -/
def dispatchWrapBack : List String := ["test no thread", "load lock_entries", "store decremented"]
/-- `none_held` after the real `user_return_prepare`. -/
def userReturnWrap : List String := threadSelf ++ ["test no thread", "load lock_classes", "test empty"]

theorem entry_wraps_are :
    dispatchWrapIn.length = 10 ∧ dispatchWrapBack.length = 3 ∧ userReturnWrap.length = 10 := by
  decide

end Concurrency.LockOrder
