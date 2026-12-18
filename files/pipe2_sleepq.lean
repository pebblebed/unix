-- Copyright 2026 Pebblebed Management Company, LLC.
import files.pipe2_wakeup
import scheduler.sleepq_cap
import scheduler.sleepq_same

/-!
# The pipe wait as a sleep-queue wait [pipe.g5]

One bucket at its lock boundaries. The pipe snapshot is taken before
releasing the pipe lock. The kernel-word comparison through publication
of BLOCKED is one queue section, as is the increment through the last
dequeue (pipe_prims.h). Scheduler.Sleepq.lock_excl supplies exclusion
in the scheduler model. We model the list operations at that granularity,
without inlining the scheduler into the pipe program. Sequence words
are naturals as in pipe2.lean (no wrap during a wait).
-/

set_option warningAsError true
namespace Files.Pipe2.Sleepq
open Model Model.Run

inductive Side where
  | reader
  | writer

def Side.tag : Side → Nat
  | .reader => 1
  | .writer => 2

def Side.word : Side → String
  | .reader => "rseq"
  | .writer => "wseq"

/-- One lock's FIFO. 'words' projects the pipe store, 'g' the scheduler
channel fields. List order represents the links in Scheduler.Sleepq.CL. -/
structure Bucket where
  words : Store
  g : Store
  fifo : List Nat

set_option maxRecDepth 4096 in
/-- The actual kernel-word path of Scheduler.Sleepq.wait, from just
after acquisition. A mismatch goes through unlock and return (92),
skipping even channel publication (45). Ticks are zero for pipes. -/
theorem wait_code (b : Bucket) (p : Nat) (d : Side) (g : Store)
    (id : Nat) (l : String → Nat)
    (hw : l "word" ≠ 0) (ht : l "ticks" = 0)
    (aliasWord : g "kw" (l "word") = b.words d.word p) :
    let kv := b.words d.word p
    let read := upd (upd l "r" 0) "kv" kv
    if kv = l "expected" then
      runN Scheduler.Sleepq.prog 6 (g, ⟨25, id, l⟩) = some (g, ⟨45, id, read⟩)
    else
      runN Scheduler.Sleepq.prog 13 (g, ⟨25, id, l⟩) =
        some (g.set "lk_owner" (l "i") (g "lk_owner" (l "i") + 1),
          ⟨92, id, upd (upd read "r" 4) "_" (g "lk_owner" (l "i"))⟩) := by
  rw [Scheduler.Sleepq.prog_eq, ← aliasWord]
  intro kv read
  have start : runN Scheduler.Sleepq.progL 3 (g, ⟨25, id, l⟩) =
      some (g, ⟨28, id, read⟩) := by
    change runN Scheduler.Sleepq.progL 1
      (g, ⟨if (l "word" != 0) then 27 else 32, id, upd l "r" 0⟩) = _
    rw [ite_eq_left (by simpa using hw)]
    rfl
  split
  next h =>
    apply runN_trans start (k := 3)
    change runN Scheduler.Sleepq.progL 2
      (g, ⟨if (kv != l "expected") then 29 else 31, id, read⟩) = _
    rw [ite_eq_right (by simp [h])]
    rfl
  next h =>
    apply runN_trans start (k := 10)
    change runN Scheduler.Sleepq.progL 9
      (g, ⟨if (kv != l "expected") then 29 else 31, id, read⟩) = _
    rw [ite_eq_left (by simpa using h)]
    change runN Scheduler.Sleepq.progL 1
      (_, ⟨if decide (0 < l "ticks") then 65 else 67, id, _⟩) = _
    rw [ht]
    rfl

def onChannel (b : Bucket) (p : Nat) (d : Side) :=
  Scheduler.Sleepq.matchesChannel b.g p d.tag

inductive Result where
  | returned (reason : Nat)
  | blocked

/-- 'mark' and 'sig' are the scheduler's samples under the lock.
Only the last arm reaches callEnqueue and schedBlock. -/
def pipeWait (b : Bucket) (p : Nat) (d : Side) (t seq mark sig : Nat) : Result × Bucket :=
  if b.words d.word p ≠ seq then (.returned 4, b)
  else if mark ≠ 0 then (.returned mark, b)
  else if sig ≠ 0 then (.returned 3, b)
  else (.blocked, ⟨b.words, (b.g.set "wca" t p).set "wcb" t d.tag, b.fifo ++ [t]⟩)

variable {b : Bucket} {p t seq mark sig : Nat} {d : Side}

/-- SLEEPQ_AGAIN takes precedence over the interrupt checks. -/
theorem stale_wait (h : b.words d.word p ≠ seq) :
    pipeWait b p d t seq mark sig = (.returned 4, b) := by
  simp [pipeWait, h]

theorem blocks_iff :
    (pipeWait b p d t seq mark sig).1 = .blocked ↔
      b.words d.word p = seq ∧ mark = 0 ∧ sig = 0 := by
  unfold pipeWait
  by_cases h : b.words d.word p = seq <;> by_cases m : mark = 0 <;> simp [h, m] <;> grind

/-- nextOn followed by unlink. A miss at the head keeps that entry
in place, including when both ends hash to the same bucket. -/
def dequeue (f : Nat → Bool) : List Nat → Option (Nat × List Nat)
  | [] => none
  | x :: xs =>
    if f x then some (x, xs)
    else (dequeue f xs).map fun (t, rest) => (t, x :: rest)

/-- Pipe wakes pass mask zero. The eligibility test at 114 therefore
always answers one. Specialize that choice for Run.runN, which does
not execute choose instructions. -/
def pipeScan := Scheduler.Sleepq.prog.set 114 (.assign "eligible" (.lit 1))

set_option maxRecDepth 4096 in
theorem pipe_choice (g : Store) (c : Cpu) :
    Scheduler.Sleepq.prog[114]?.map (execInstr g c 1) =
      pipeScan[114]?.map (execInstr g c 0) := by
  rw [pipeScan, Scheduler.Sleepq.prog_eq]
  rfl

set_option maxRecDepth 4096 in
/-- The compiled nextOn loop returns exactly the thread selected by
dequeue, or THREAD_NONE. No restriction on the channel or list size. -/
theorem scan_code (g : Store) (id : Nat) (l : String → Nat) {head : Nat} {xs : List Nat}
    (chain : Chain (Scheduler.Sleepq.Nxt g) head xs)
    (cursor : l "nc" = head) :
    ∃ steps out, runN pipeScan steps (g, ⟨111, id, l⟩) = some (g, ⟨121, id, out⟩) ∧
      out "nc" = ((dequeue (Scheduler.Sleepq.matchesChannel g (l "c.a") (l "c.b")) xs).map
        Prod.fst).getD 0 := by
  induction chain generalizing l with
  | nil =>
    refine ⟨2, l, ?_, cursor⟩
    change runN pipeScan 1 (g, ⟨if (l "nc" != 0) then 112 else 120, id, l⟩) = _
    rw [cursor]
    rfl
  | @cons x next xs nz link _ ih =>
    let reads := upd (upd (upd l "wa" (g "wca" x)) "wb" (g "wcb" x)) "eligible" 1
    let f := Scheduler.Sleepq.matchesChannel g (l "c.a") (l "c.b")
    have test : runN pipeScan 5 (g, ⟨111, id, l⟩) =
        some (g, ⟨if f x then 116 else 118, id, reads⟩) := by
      change runN pipeScan 4
        (g, ⟨if (l "nc" != 0) then 112 else 120, id, l⟩) = _
      rw [ite_eq_left (by simp [cursor, nz])]
      change some (α := Store × Cpu) (g,
        ⟨if (g "wca" (l "nc") == l "c.a" && (g "wcb" (l "nc") == l "c.b" && true))
          then 116 else 118, id,
          upd (upd (upd l "wa" (g "wca" (l "nc"))) "wb" (g "wcb" (l "nc"))) "eligible" 1⟩) = _
      rw [cursor, Bool.and_true]
      rfl
    cases hx : f x with
    | true =>
      rw [hx] at test
      refine ⟨5 + 2, reads, runN_trans test ?_, ?_⟩
      · rfl
      · change l "nc" = ((dequeue f (x :: xs)).map Prod.fst).getD 0
        simp [dequeue, hx, cursor]
    | false =>
      rw [hx] at test
      let advance := upd reads "nc" (g "nxt" (l "nc"))
      have atNext : advance "nc" = next := by
        change g "nxt" (l "nc") = next
        rw [cursor]; exact link
      obtain ⟨k, out, run, result⟩ := ih advance atNext
      refine ⟨5 + (2 + k), out, runN_trans test (runN_trans (m := 2) ?_ run), ?_⟩
      · rfl
      · change out "nc" = ((dequeue f xs).map Prod.fst).getD 0 at result
        change out "nc" = ((dequeue f (x :: xs)).map Prod.fst).getD 0
        rw [result, dequeue, ite_eq_right (by simp [hx])]
        cases dequeue f xs <;> rfl

/-- wakeLocked with the number of dequeues still allowed. -/
def drain (f : Nat → Bool) (xs : List Nat) : Nat → List Nat × List Nat
  | 0 => ([], xs)
  | k + 1 =>
    match dequeue f xs with
    | none => ([], xs)
    | some (t, rest) =>
      let out := drain f rest k
      (t :: out.1, out.2)

private theorem dequeue_spec (f : Nat → Bool) (xs : List Nat) :
    match dequeue f xs with
    | none => xs.filter f = [] ∧ xs.filter (fun x => !f x) = xs
    | some (t, rest) => xs.length = rest.length + 1 ∧
        xs.filter f = t :: rest.filter f ∧
        xs.filter (fun x => !f x) = rest.filter (fun x => !f x) := by
  induction xs with
  | nil => simp [dequeue]
  | cons x xs ih =>
    cases hx : f x with
    | true => simp [dequeue, hx]
    | false =>
      cases h : dequeue f xs with
      | none => simp [dequeue, hx, h] at ih ⊢; exact ih
      | some pair =>
        obtain ⟨t, rest⟩ := pair
        simp [dequeue, hx, h] at ih ⊢
        exact ih

private theorem drain_full (f : Nat → Bool) (xs : List Nat) (k : Nat) (h : xs.length ≤ k) :
    drain f xs k = (xs.filter f, xs.filter (fun x => !f x)) := by
  induction k generalizing xs with
  | zero => simp at h; simp [h, drain]
  | succ k ih =>
    have spec := dequeue_spec f xs
    cases hd : dequeue f xs with
    | none =>
      simp only [hd] at spec
      simp [drain, hd, spec]
    | some pair =>
      obtain ⟨t, rest⟩ := pair
      simp only [hd] at spec
      simp [drain, hd, ih rest (by omega), spec]

/-- The increment and wake_locked(~UINT64_C(0)) share the bucket
lock. The first list records the dequeueWake calls with reason WOKEN. -/
def pipeWake (b : Bucket) (p : Nat) (d : Side) : List Nat × Bucket :=
  let words := b.words.set d.word p (b.words d.word p + 1)
  let out := drain (onChannel b p d) b.fifo (2^64 - 1)
  (out.1, ⟨words, b.g, out.2⟩)

theorem wake_all (cap : b.fifo.length < 2^64) :
    (pipeWake b p d).2.words d.word p = b.words d.word p + 1 ∧
    (pipeWake b p d).1 = b.fifo.filter (onChannel b p d) ∧
    (pipeWake b p d).2.fifo = b.fifo.filter (fun x => !onChannel b p d x) := by
  simp [pipeWake, drain_full _ _ _ (show b.fifo.length ≤ 2^64 - 1 by omega)]

/-- Instantiate the wake count on an actual scheduler bucket chain.
Other channels can have the same hash, including the opposite end. -/
theorem every_sleeper (words : Store) {n : Nat} {s : Sys n} (hn : n ≤ Scheduler.Sleepq.NTH)
    (hr : Reach Scheduler.Sleepq.prog (init n) s) {xs : List Nat}
    (chain : Chain (Scheduler.Sleepq.Nxt s.g)
      (s.g "head" (p % Scheduler.Sleepq.NQ + 1)) xs)
    (mem : t ∈ xs) (ha : s.g "wca" t = p) (hb : s.g "wcb" t = d.tag) :
    t ∈ (pipeWake ⟨words, s.g, xs⟩ p d).1 ∧ t ∉ (pipeWake ⟨words, s.g, xs⟩ p d).2.fifo := by
  have cap := Scheduler.Sleepq.queue_capped hn hr
    (q := p % Scheduler.Sleepq.NQ + 1) (by unfold Scheduler.Sleepq.NQ; omega) chain
  have bound : xs.length < 2^64 := Nat.lt_of_le_of_lt cap (by decide)
  obtain ⟨-, hit, left⟩ := wake_all (b := ⟨words, s.g, xs⟩) (p := p) (d := d) bound
  rw [hit, left]
  simp [onChannel, Scheduler.Sleepq.matchesChannel, mem, ha, hb]

/-- Both orders of the queue sections, for a snapshot taken before
either. If the waiter wins, its publication is visible to the wake. -/
theorem no_lost_wakeup (snapshot : b.words d.word p = seq)
    (room : b.fifo.length < Threads.THREADS_MAX) :
    pipeWait (pipeWake b p d).2 p d t seq mark sig =
      (.returned 4, (pipeWake b p d).2) ∧
    ((pipeWait b p d t seq mark sig).1 = .blocked →
      t ∈ (pipeWake (pipeWait b p d t seq mark sig).2 p d).1) := by
  constructor
  · apply stale_wait
    simp [pipeWake, snapshot]
  · intro h
    obtain ⟨_, rfl, rfl⟩ := blocks_iff.mp h
    let a := (pipeWait b p d t seq 0 0).2
    have bound : a.fifo.length < 2^64 := by
      simp [a, pipeWait, snapshot]
      unfold Threads.THREADS_MAX at room
      omega
    rw [(wake_all (d := d) (p := p) bound).2.1]
    simp [a, pipeWait, snapshot, onChannel, Scheduler.Sleepq.matchesChannel]

/-- The three wait sites with work to do, including both reader paths. -/
def due (g : Store) (c : Cpu) : Side → Prop
  | .reader => slpR c.pc = true ∧ (g "rcnt" (c.l "p") ≠ 0 ∨ g "writers" (c.l "p") = 0)
  | .writer => (slpW c.pc = true ∧ ¬ WB (Wc g c) (c.l "need") (c.l "n")) ∨
               (slpF c.pc = true ∧ ¬ FB (Wc g c) (c.l "n"))

def owes (c : Cpu) (p : Nat) : Side → Prop
  | .reader => oweR c p
  | .writer => oweW c p

variable {n : Nat} {s : Sys n} {queue : Store}

/-- The locked check supplies the equality required by the pipe
invariant, even for the faulted write. -/
theorem blocked_due (hr : Reach prog (init n) s) (c : Fin n)
    (hd : due s.g (s.cpu c) d) (xs : List Nat)
    (h : (pipeWait ⟨s.g, queue, xs⟩ ((s.cpu c).l "p") d t ((s.cpu c).l "sq") mark sig).1 =
      .blocked) :
    ∃ x, owes (s.cpu x) ((s.cpu c).l "p") d := by
  have eq := (blocks_iff.mp h).1
  cases d with
  | reader => exact no_lost_wakeup_reader hr c hd.1 eq hd.2
  | writer =>
    rcases hd with ⟨pc, ready⟩ | ⟨pc, ready⟩
    · exact no_lost_wakeup_writer hr c pc eq ready
    · exact no_lost_wakeup_fault hr c pc eq ready

/-- When the debtor's step discharges the debt, its new sequence
word is exactly the one published by the wake reaching this sleeper. -/
theorem paid_reaches (hr : Reach prog (init n) s) (x : Fin n) (v : Nat)
    (ho : owes (s.cpu x) p d) (xs : List Nat) (cap : xs.length < 2^64)
    (mem : t ∈ xs) (key : onChannel ⟨s.g, queue, xs⟩ p d t = true) :
    owes ((step prog s x v).cpu x) p d ∨
      ((step prog s x v).g d.word p = (pipeWake ⟨s.g, queue, xs⟩ p d).2.words d.word p ∧
       t ∈ (pipeWake ⟨s.g, queue, xs⟩ p d).1) := by
  obtain ⟨inc, hit, -⟩ := wake_all (b := ⟨s.g, queue, xs⟩) (p := p) (d := d) cap
  rw [inc, hit, List.mem_filter]
  suffices owes ((step prog s x v).cpu x) p d ∨
      (step prog s x v).g d.word p = s.g d.word p + 1 from
    this.imp_right fun e => ⟨e, mem, key⟩
  cases d with
  | reader => exact oweR_paid hr x p v ho
  | writer => exact oweW_paid hr x p v ho

/-- info: 'Files.Pipe2.Sleepq.wait_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wait_code

/-- info: 'Files.Pipe2.Sleepq.stale_wait' depends on axioms: [propext] -/
#guard_msgs in #print axioms stale_wait

/-- info: 'Files.Pipe2.Sleepq.blocks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blocks_iff

/-- info: 'Files.Pipe2.Sleepq.scan_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scan_code

/-- info: 'Files.Pipe2.Sleepq.wake_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_all

/-- info: 'Files.Pipe2.Sleepq.every_sleeper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms every_sleeper

/-- info: 'Files.Pipe2.Sleepq.no_lost_wakeup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_wakeup

/-- info: 'Files.Pipe2.Sleepq.blocked_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blocked_due

/-- info: 'Files.Pipe2.Sleepq.paid_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms paid_reaches

end Files.Pipe2.Sleepq
