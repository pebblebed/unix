-- Copyright 2026 Pebblebed Management Company, LLC.
import proc.sigfatal
import proc.sigmask
import proc.exitmark

set_option warningAsError true

-- PEB-1230. Time is relative to the fatal post (or later phase entry).
namespace Proc.Sigkill
open Model

inductive WaitKind where
  | pause | sigsuspend | nanosleep | clockNanosleep | futex | futexBitset
  | wait4 | poll | ppoll | select | pselect6 | epollWait | epollPwait
  | pipePeek | pipeRead | pipeWrite | pipeWriteFault | fifoOpen
  | eventfdRead | eventfdWrite | flock | setlkw
  | unixStream | unixControl | recordWrite | recRead | dgramWrite
  | connectName | unixAccept | ptyInput | ptySpace | ttyRead
  | netRx | netTx | fuseTake | sockWait | skWait | skReserve
  | vfork | stopped
  | fusePause | fuseWaitSlot | fusefsReady | posBegin | ioBegin
  | fusefsSync | exitWriteback | fusewbHandoff
  | execSoleThread | cacheWait | cacheEnter | reserveBuilders
  | beginChange | cacheSweep | faultAttempt | request | diskLock
  | initGone | nsGate | adaptiveAcquire | turnstileBlock
  | sleepTicks | calloutCancel | coreSpin | crossCall | devicePoll

inductive Rule where
  | kick | channel | poll (grace interval : Nat) | owner | disk

def rule : WaitKind → Rule
  | .pause | .sigsuspend | .nanosleep | .clockNanosleep | .futex | .futexBitset
  | .wait4 | .poll | .ppoll | .select | .pselect6 | .epollWait | .epollPwait
  | .pipePeek | .pipeRead | .pipeWrite | .pipeWriteFault | .fifoOpen
  | .eventfdRead | .eventfdWrite | .flock | .setlkw
  | .unixStream | .unixControl | .recordWrite | .recRead | .dgramWrite
  | .connectName | .unixAccept | .ptyInput | .ptySpace | .ttyRead
  | .netRx | .netTx | .fuseTake | .sockWait | .skWait | .skReserve => .kick
  | .vfork | .stopped => .channel
  | .fusePause | .fuseWaitSlot => .poll 0 1
  | .fusefsReady | .posBegin | .ioBegin | .fusefsSync => .poll 0 10
  | .exitWriteback => .poll 10 1
  | .request => .disk
  | .execSoleThread | .cacheWait | .cacheEnter | .reserveBuilders
  | .beginChange | .cacheSweep | .faultAttempt | .diskLock
  | .initGone | .nsGate | .adaptiveAcquire | .turnstileBlock
  | .sleepTicks | .calloutCancel | .coreSpin | .crossCall | .devicePoll
  | .fusewbHandoff => .owner

abbrev Event := Nat → Prop
def By (e : Event) (b : Nat) := ∃ t, t ≤ b ∧ e t

-- The projection may stutter between steps. Group identity remains
-- fixed until departure. Extend a finite projection by stuttering.
structure Post where
  n : Nat
  group : Nat
  state : Nat → Sys n
  live : (state 0).g "pf" group ≠ 0
  reachable : ∀ t, Reach Sigfatal.prog (init n) (state t)
  advance : ∀ t, state (t+1) = state t ∨
    ∃ c v, state (t+1) = step Sigfatal.prog (state t) c v

theorem persistent (p : Post) (t : Nat) : (p.state t).g "pf" p.group ≠ 0 := by
  induction t with
  | zero => exact p.live
  | succ t ih =>
    rcases p.advance t with same | ⟨c, v, h⟩
    · rwa [same]
    · rwa [h, Sigfatal.fatal_stays (p.reachable t) c v p.group ih]

-- Initially clear (also the unconditional group test), or the
-- value at a modeled mask store. Inheritance preserves the value.
inductive Mask : Nat → Prop where
  | clear : Mask 0
  | put {n} {st : Sys n} (h : Reach Sigmask.prog (init n) st)
      (c : Fin n) (site : Sigmask.PutSite (st.cpu c).pc) :
      Mask ((st.cpu c).l "m")

theorem unmasked {m} (h : Mask m) : Sigmask.bit m 8 = 0 := by
  cases h with
  | clear => rfl
  | put hr c site => exact (Sigmask.put_clean _ hr c site).1

-- Logical order includes enrollment before time zero. A changed
-- sequence, an ordinary wake and a kick all lead to the retry test.
structure Race (out : Event) (service : Nat) where
  publish : Nat
  check : Nat
  store : Nat
  kick : Nat
  publishFirst : publish ≤ check
  storeFirst : store ≤ kick
  post : Post
  mask : Nat
  clean : Mask mask
  retry : Event
  reject : store ≤ check → (post.state (check - store)).g "pf" post.group ≠ 0 →
    Sigmask.bit mask 8 = 0 → By retry service
  enrolled : Prop
  visible : publish ≤ kick → enrolled ∨ By retry service
  wake : enrolled → By retry service
  unwind : ∀ t, retry t → (post.state t).g "pf" post.group ≠ 0 → By out (t + service)

theorem interruptible {out s} (r : Race out s) : By out (s + s) := by
  have next : By r.retry s := by
    by_cases h : r.store ≤ r.check
    · exact r.reject h (persistent _ _) (unmasked r.clean)
    · have seen := r.visible (Nat.le_trans r.publishFirst
        (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge h)) r.storeFirst))
      exact seen.elim r.wake id
  obtain ⟨t, ht, hr⟩ := next
  obtain ⟨u, hu, he⟩ := r.unwind t hr (persistent _ _)
  exact ⟨u, by omega, he⟩

structure Poll (out : Event) (grace interval s : Nat) where
  sample : Event
  next : By out (grace + interval + s) ∨
    ∃ t, grace ≤ t ∧ t ≤ grace + interval ∧ sample t
  fatal : Event
  expiry : ∀ t, grace ≤ t → fatal t
  reclaim : ∀ t, sample t → fatal t → By out (t + s)

theorem polling {out g i s} (p : Poll out g i s) : By out (g + i + s) := by
  rcases p.next with early | ⟨t, hlo, hhi, ht⟩
  · exact early
  obtain ⟨u, hu, he⟩ := p.reclaim t ht (p.expiry t hlo)
  exact ⟨u, by omega, he⟩

-- An owner may need several sequential services. Charge the remaining
-- phases to a decreasing natural rank too. All children of one phase
-- run from the same origin, with scheduling interference in s.
structure Job where
  kind : WaitKind
  rank : Nat
  done : Event

def localCost (s : Nat) : Rule → Nat
  | .kick | .channel => s + s
  | .poll g i => g + i + s
  | .disk => 10000 + s
  | .owner => s

-- Reverse a bounded increasing LOCKORDER index. Non-lock edges
-- require a separate ranking argument, including serial work.
inductive Below (j k : Job) : Prop where
  | lock (limit outer inner : Nat) (up : outer < inner) (valid : inner ≤ limit)
      (a : j.rank = limit - outer) (b : k.rank = limit - inner)
  | other (lt : k.rank < j.rank)

theorem decreases {j k} (h : Below j k) : k.rank < j.rank := by
  cases h <;> omega

-- A wake that finds the queue empty uses the remaining time.
-- Even a long sequence of such wakes cannot reset the deadline.
structure Request (out : Event) (s : Nat) where
  pending : Event
  start : pending 0
  -- Collapse repeated wakes within one tick. Charge final dispatch
  -- latency to s, and use time relative to the outstanding request.
  next : ∀ t, pending t → t < 10000 →
    By out (t + 1 + s) ∨ ∃ u, t < u ∧ u ≤ 10000 ∧ pending u
  timeout : pending 10000 → By out (10000 + s)

theorem request_bounded {out s} (r : Request out s) : By out (10000 + s) := by
  suffices ∀ n t, t + n = 10000 → r.pending t → By out (10000 + s) from
    this 10000 0 rfl r.start
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t eq hp
    by_cases h : t = 10000
    · subst t
      exact r.timeout hp
    rcases r.next t hp (by omega) with done | ⟨u, lt, le, hu⟩
    · obtain ⟨v, hv, outV⟩ := done
      exact ⟨v, by omega, outV⟩
    · exact ih (10000 - u) (by omega) u (by omega) hu

structure Progress (active : Job → Prop) (s : Nat) where
  kick : ∀ j, active j → rule j.kind = .kick → Race j.done s
  channel : ∀ j, active j → rule j.kind = .channel → Race j.done s
  poll : ∀ j g i, active j → rule j.kind = .poll g i → Poll j.done g i s
  disk : ∀ j, active j → rule j.kind = .disk → Request j.done s
  needs : Job → Job → Prop
  lower : ∀ j k, active j → needs j k → active k ∧ Below j k
  finish : ∀ j, active j → rule j.kind = .owner →
    ∀ b, (∀ k, needs j k → By k.done b) → By j.done (b + s)

def bound (s rank : Nat) := 10000 + s + s + rank * s

theorem all_waits_bounded {active s} (p : Progress active s) :
    ∀ w : WaitKind, ∀ j, active j → j.kind = w → By j.done (bound s j.rank) := by
  intro w j hj hw
  subst w
  induction j using WellFounded.induction (measure Job.rank).wf with
  | h j ih =>
    have leaf (h : By j.done (localCost s (rule j.kind)))
        (le : localCost s (rule j.kind) ≤ bound s j.rank) : By j.done (bound s j.rank) := by
      obtain ⟨t, ht, he⟩ := h
      exact ⟨t, Nat.le_trans ht le, he⟩
    cases e : rule j.kind with
    | kick =>
      apply leaf <;> rw [e]
      · exact interruptible (p.kick j hj e)
      · unfold bound; simp only [localCost]; omega
    | channel =>
      apply leaf <;> rw [e]
      · exact interruptible (p.channel j hj e)
      · unfold bound; simp only [localCost]; omega
    | disk =>
      apply leaf <;> rw [e]
      · exact request_bounded (p.disk j hj e)
      · unfold bound; simp only [localCost]; omega
    | poll g i =>
      apply leaf <;> rw [e]
      · exact polling (p.poll j g i hj e)
      · have small : g + i ≤ 11 := by
          cases h : j.kind <;> simp [h, rule] at e <;> omega
        unfold bound; simp only [localCost]; omega
    | owner =>
      cases hr : j.rank with
      | zero =>
        obtain ⟨t, ht, he⟩ := p.finish j hj e 0 (by
          intro k hk
          have := decreases (p.lower j k hj hk).2
          omega)
        exact ⟨t, by unfold bound; omega, he⟩
      | succ n =>
        rw [bound, Nat.succ_mul, ← Nat.add_assoc]
        apply p.finish j hj e
        intro k hk
        obtain ⟨ha, edge⟩ := p.lower j k hj hk
        have lt := decreases edge
        obtain ⟨t, ht, he⟩ := ih k lt ha
        have := Nat.mul_le_mul_right s (show k.rank ≤ n by omega)
        unfold bound at ht
        exact ⟨t, by omega, he⟩

-- A phase either runs locally or waits once, with bounded local
-- work on either side. A job's own clock starts at its invocation.
def Phase (active : Job → Prop) (s r : Nat) (a b : Event) :=
  ∀ t, a t → By b (t + s) ∨
    ∃ j, active j ∧ j.rank ≤ r ∧
      ∀ d, j.done d → By b (t + s + d + s)

def budget (s r n : Nat) := n * (s + bound s r + s)

theorem phases {active s r} (p : Progress active s) (path : Nat → Event)
    (n start : Nat) (initial : path 0 start)
    (steps : ∀ i, i < n → Phase active s r (path i) (path (i+1))) :
    By (path n) (start + budget s r n) := by
  induction n with
  | zero => exact ⟨start, Nat.le_add_right _ _, initial⟩
  | succ n ih =>
    obtain ⟨t, ht, atT⟩ := ih (fun i hi => steps i (by omega))
    unfold budget at *
    rw [Nat.succ_mul]
    rcases steps n (by omega) t atT with localStep | wait
    · obtain ⟨u, hu, reached⟩ := localStep
      exact ⟨u, by omega, reached⟩
    · obtain ⟨j, ha, hr, resume⟩ := wait
      obtain ⟨d, hd, done⟩ := all_waits_bounded p _ j ha rfl
      obtain ⟨u, hu, reached⟩ := resume d done
      have := Nat.mul_le_mul_right s hr
      unfold bound at *
      exact ⟨u, by omega, reached⟩

-- Pad shorter paths with idle steps. The last member publishes
-- ZOMBIE. Cleanup ends at released, not at a scheduled parent.
theorem group_exit {active s r m n k} (p : Progress active s)
    (member : Fin m → Nat → Event) (cleanup : Nat → Event)
    (posted : ∀ i, member i 0 0)
    (leave : ∀ i x, x < n → Phase active s r (member i x) (member i (x+1)))
    (last : ∀ b, (∀ i, By (member i n) b) → By (cleanup 0) (b + s))
    (release : ∀ x, x < k → Phase active s r (cleanup x) (cleanup (x+1))) :
    By (cleanup 0) (budget s r n + s) ∧
    By (cleanup k) (budget s r n + s + budget s r k) := by
  have zombie := last (budget s r n) fun i => by
    simpa using phases p (member i) n 0 (posted i) (leave i)
  refine ⟨zombie, ?_⟩
  obtain ⟨t, ht, hz⟩ := zombie
  obtain ⟨u, hu, he⟩ := phases p cleanup k t hz release
  exact ⟨u, by omega, he⟩

-- For a release path projected to Exitmark, all puts are visible
-- by the earlier of the proved deadline and any collection time.
theorem exit_and_collection {n} (st : Nat → Sys n) (i b c : Nat)
    (reachable : ∀ t, Reach Exitmark.prog (init n) (st t))
    (finish : By (fun t => (st t).g "rel" i ≠ 0) b)
    (col : (st c).g "col" i ≠ 0) :
    By (fun t => (st t).g "rel" i ≠ 0 ∧ (st t).g "mmput" i = 1 ∧
      (st t).g "fdput" i = 1 ∧ (st t).g "fsput" i = 1) (min b c) := by
  rcases Nat.le_total c b with le | le
  · exact ⟨c, by omega, Exitmark.collect_follows_release (reachable c) i col⟩
  · obtain ⟨t, ht, rel⟩ := finish
    exact ⟨t, by omega, rel, (Exitmark.mark_inv (reachable t)).rel i rel⟩

end Proc.Sigkill
