-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lockorder_bound

/-! # What a CPU holds with a run-queue lock

concurrency/lockorder.c records each CPU's core locks in the order taken.
core_check compares a new lock with every held entry and panics on a
refusal. core_drop removes the newest entry for the lock it releases.
Over the executions in which both return, nothing is ever recorded
above a run-queue lock: under one, core_check refuses every class.
The drop of a run-queue lock therefore compares once and moves nothing.

core_check also panics when a run-queue-class lock is taken with more
than RQ_UNDER core locks held (the assertion of 2026-11-28; PLAN.md,
G8p), but by a LENDER (Linear PEB-1099: a CPU inside the lender's
bracket, scheduler/lender_prims.h) with at most RQ_UNDER_LENT, every
one a sleep-queue
lock. So the returning acquire of one found at most RQ_UNDER_LENT
entries, at most RQ_UNDER unless they were all sleep-queue locks
(the acquire's last premise), and a record with a run-queue lock in
it has at most RQ_UNDER_LENT + 1 entries (`rq_shallow`). The model
has no interrupt flag and no lender word: that the deeper acquire is
a lender's, and masked, is the C's two tests, walked by
test/lockorder/held.py; a pass's own acquires keep RQ_UNDER, which the scheduler's checked pass
takes as its admissions' `gate`.

A lock is its address and its class is core_class's, a function of the
address. The model takes the check and the append as one step. Between
them only interrupt stubs run on the CPU (preemption is off), and a stub
holds nothing when it returns (concurrency/INVARIANTS.md, "Who holds
what"), so the array a stub leaves is the one the check read.
test/lockorder/held.py walks the C at random against these statements.
-/
set_option warningAsError true

namespace Concurrency.LockOrder

/-- enum core_class, in its order. -/
inductive CoreClass where
  | kvaregion | kstack | slotarena | tcache | callout | sleepq | rq
  | console | random | pcicfg | virtq
  deriving DecidableEq, Repr

/-- The enum's value. -/
def CoreClass.rank : CoreClass → Nat
  | kvaregion => 0 | kstack => 1 | slotarena => 2 | tcache => 3 | callout => 4
  | sleepq => 5 | rq => 6 | console => 7 | random => 8 | pcicfg => 9 | virtq => 10

/-- core_leaf: the scheduler layer's classes. -/
def CoreClass.leaf : CoreClass → Bool
  | sleepq | rq => true
  | _ => false

/-- core_check's `bad` for a held lock `held` and a lock `l` being taken. -/
def refuses (cls : Nat → CoreClass) (held l : Nat) : Bool :=
  decide ((cls l).rank < (cls held).rank) ||
    (cls held == cls l && (cls l != .sleepq || decide (l ≤ held))) ||
    ((cls held).leaf && !(cls l).leaf)

/-- lockorder.c's RQ_UNDER: what a run-queue-class lock may be taken
under, the sleep-queue lock a blocker holds across its pass. -/
def RQ_UNDER : Nat := 1

/-- lockorder.c's RQ_UNDER_LENT: what a lender may take one under,
its own lock's chain and the chain of the hop its walk stands at,
both sleep-queue locks. -/
def RQ_UNDER_LENT : Nat := 2

/-- One CPU's core_held, oldest first, over returning acquires and drops.
The acquire's capacity test is the panic before the append; its last
premise is core_check's first test, of a run-queue-class lock. -/
inductive HeldReach (cls : Nat → CoreClass) : List Nat → Prop where
  | initial : HeldReach cls []
  | acquire {h l} : HeldReach cls h → (∀ e ∈ h, refuses cls e l = false) →
      h.length ≠ CORE_DEPTH →
      (cls l = .rq → h.length ≤ RQ_UNDER ∨
        (h.length ≤ RQ_UNDER_LENT ∧ ∀ e ∈ h, cls e = .sleepq)) → HeldReach cls (h ++ [l])
  | drop {pre post l} : HeldReach cls (pre ++ l :: post) → l ∉ post →
      HeldReach cls (pre ++ post)

theorem held_depth {cls : Nat → CoreClass} {h : List Nat} (r : HeldReach cls h) :
    DepthReach h.length := by
  induction r with
  | initial => exact .initial
  | acquire _ _ room _ ih => simpa using DepthReach.append ih room
  | drop _ _ ih =>
    apply DepthReach.drop
    simp only [List.length_append, List.length_cons] at ih ⊢
    rwa [Nat.add_assoc]

/-- Every older entry admits every newer one. -/
theorem held_ordered {cls : Nat → CoreClass} {h : List Nat} (r : HeldReach cls h) :
    h.Pairwise (fun a b => refuses cls a b = false) := by
  induction r with
  | initial => exact .nil
  | acquire _ ok _ _ ih =>
    exact List.pairwise_append.2 ⟨ih, List.pairwise_singleton _ _,
      fun a ha b hb => by simp at hb; subst hb; exact ok a ha⟩
  | drop _ _ ih =>
    exact ih.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)

/-- core_check refuses every class under a run-queue lock. -/
theorem rq_refuses_all (cls : Nat → CoreClass) {held : Nat} (queue : cls held = .rq) (l : Nat) :
    refuses cls held l = true := by
  cases c : cls l <;> simp [refuses, queue, c, CoreClass.rank, CoreClass.leaf]

/-- No entry is newer than a run-queue lock. -/
theorem rq_newest {cls : Nat → CoreClass} {h pre post : List Nat} {l : Nat}
    (r : HeldReach cls h) (split : h = pre ++ l :: post) (queue : cls l = .rq) : post = [] := by
  cases post with
  | nil => rfl
  | cons b rest =>
    have ord := held_ordered r
    rw [split] at ord
    have after := (List.pairwise_cons.1 (List.pairwise_append.1 ord).2.1).1 b (by simp)
    rw [rq_refuses_all cls queue b] at after
    contradiction

/-- A run-queue lock taken is admitted only over classes before it. -/
theorem rq_below {cls : Nat → CoreClass} {h : List Nat} {l : Nat} (queue : cls l = .rq)
    (ok : ∀ e ∈ h, refuses cls e l = false) : ∀ e ∈ h, (cls e).rank < CoreClass.rq.rank := by
  intro e he
  have := ok e he
  cases c : cls e <;> simp_all [refuses, CoreClass.rank, CoreClass.leaf]

/-- A record with a run-queue lock in it is short: the lock is the
newest (`rq_newest`) and was taken over at most RQ_UNDER_LENT. -/
theorem rq_shallow {cls : Nat → CoreClass} {h : List Nat} (r : HeldReach cls h) :
    ∀ l ∈ h, cls l = .rq → h.length ≤ RQ_UNDER_LENT + 1 := by
  induction r with
  | initial => intro l hl; simp at hl
  | @acquire h l' _ ok _ gate _ =>
    intro l hl queue
    rcases List.mem_append.1 hl with hin | hin
    · have := ok l hin
      rw [rq_refuses_all cls queue l'] at this
      contradiction
    · simp only [List.mem_singleton] at hin
      subst hin
      have := gate queue
      simp only [List.length_append, List.length_cons, List.length_nil, RQ_UNDER,
        RQ_UNDER_LENT] at this ⊢
      omega
  | @drop pre post l' _ _ ih =>
    intro l hl queue
    have hin : l ∈ pre ++ l' :: post := by
      rcases List.mem_append.1 hl with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have := ih l hin queue
    simp only [List.length_append, List.length_cons] at this ⊢
    omega

/-- A list of numbers below `B`, each larger than those before it, has
at most `B` of them. -/
private theorem ascending_short : ∀ (l : List Nat) (lo B : Nat), l.Pairwise (· < ·) →
    (∀ x ∈ l, lo ≤ x ∧ x < B) → l.length ≤ B - lo
  | [], _, _, _, _ => Nat.zero_le _
  | a :: l, lo, B, hp, hb => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    have ha := hb a List.mem_cons_self
    have := ascending_short l (a + 1) B h2 (fun x hx =>
      ⟨h1 x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩)
    simp only [List.length_cons]
    omega

/-- lockorder.c's classes before callout in LOCKORDER: what a callout
lock may be taken under. -/
def CALLOUT_UNDER : Nat := 4

/-- A returning acquire of a callout lock found at most CALLOUT_UNDER
entries: the classes before it, none a leaf, each once, so its order
check made at most that many trips (PLAN.md, G8p, L2a). The order
allows the lock under a core lock of an earlier class and no rule
binds whoever arms a timeout to hold none, so "none", true of today's
callers, is not so by the design and is not asserted. -/
theorem callout_under {cls : Nat → CoreClass} {h : List Nat} {l : Nat} (r : HeldReach cls h)
    (callout : cls l = .callout) (ok : ∀ e ∈ h, refuses cls e l = false) :
    h.length ≤ CALLOUT_UNDER := by
  have below : ∀ e ∈ h, (cls e).rank < 4 := by
    intro e he
    have := ok e he
    cases c : cls e <;> simp_all [refuses, CoreClass.rank, CoreClass.leaf]
  have asc : (h.map (fun e => (cls e).rank)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (held_ordered r).imp_of_mem (fun {a b} ha hb hab => ?_)
    have h1 := below a ha
    have h2 := below b hb
    cases ca : cls a <;> cases cb : cls b <;>
      simp_all [refuses, CoreClass.rank, CoreClass.leaf]
  have := ascending_short _ 0 4 asc (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact ⟨Nat.zero_le _, below e he⟩)
  simpa [CALLOUT_UNDER] using this

theorem findHeld_hit {held : Nat → Nat} {lock n : Nat} {r : Found}
    (found : findHeld held lock n = some r) : held (r.pos - 1) = lock := by
  induction n generalizing r with
  | zero => simp [findHeld] at found
  | succ i ih =>
    simp only [findHeld] at found
    split at found
    · cases found; simpa
    · cases prev : findHeld held lock i with
      | none => simp [prev] at found
      | some old =>
        simp only [prev, Option.map_some, Option.some.injEq] at found
        subst r
        exact ih (r := old) prev

/-- A returning core_drop of a run-queue lock finds it at the top of the
array: one comparison and no entry moved. -/
theorem rq_drop {cls : Nat → CoreClass} {h : List Nat} {l : Nat} {r : Found} {moves : Nat}
    (reach : HeldReach cls h) (queue : cls l = .rq)
    (found : findHeld (fun i => h.getD i 0) l h.length = some r)
    (copy : Forward h.length r.pos moves) : r.probes = 1 ∧ moves = 0 := by
  obtain ⟨lo, hi, _⟩ := findHeld_count found
  have hit := findHeld_hit found
  have inside : r.pos - 1 < h.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some] at hit
  obtain ⟨pre, post, split⟩ := List.append_of_mem (hit ▸ List.getElem_mem inside)
  obtain rfl := rq_newest reach split queue
  subst split
  have top : findHeld (fun i => (pre ++ [l]).getD i 0) l (pre ++ [l]).length =
      some ⟨pre.length + 1, 1⟩ := by
    simp [findHeld]
  rw [top] at found
  cases found
  have := forward_count copy
  simp at this
  exact ⟨rfl, this⟩

end Concurrency.LockOrder
