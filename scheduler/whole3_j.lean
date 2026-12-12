-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3
import model.Cut
import scheduler.fifo
import model.Tactics
import model.Refine

/-!
# scheduler/whole3_j.lean

The third family's twin of scheduler/whole2_j.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

scheduler/whole_j.lean over the second family's program
(scheduler/whole3.lean: the scheduler loop with runqueue2.lean's
`sched_enqueue` and `sched_pick` and the wake list in its calls): what
the queue words say in every state of it, as an invariant `JQ` kept by
every step.

What is stated is whole_j.lean's, of the three words that one reads:
each FIFO is the chain from `qhead` through `qnext`, the FIFOs are
duplicate-free and disjoint, `qtail` is the last thread. The sixteen
instructions this program has more (the stores of `qprev`, `qlv` and
`qof`, and the branch around the pick's) write none of the three, so
they are steps that leave the structure alone, and each clause that
held between two of whole.lean's instructions holds at the new one
between them. What the new words themselves say (`qprev` the mirror
of the chain, `qof` and `qlv` naming the list: scheduler/
runqueue2_inv.lean's `mirror`, `memOf`, `ofMem`) is not stated here:
it is stated and proved of this program in scheduler/whole3_d.lean
(`JD`, `jd_reach`: of every reachable state, at this file's witness).

`JQ` is the structure the queue code maintains by itself: the FIFOs
(scheduler/fifo.lean's `QS`), the core lock's tickets, and what each
CPU's locals say inside an enqueue or a pick. It is not the whole of
the first runqueue.lean's invariant. That module's test owns its
threads, so its invariant can say a thread being enqueued is on no
queue; here the thread comes from the scheduler loop, and that it is
on no queue is the loop's theorem (one owner per thread), not the
queue's. So `JQ_step` takes it as a hypothesis, `Fresh`, and
scheduler/whole3_r.lean discharges it from the loop's invariant across
the simulation. That is the contract: the queue keeps its structure
given callers that enqueue only what is on no queue.

The enqueue is in the program three times (an arrival's, at 32; the
drain's, at 81; the yielder's, at 207), so every clause about it
names the three sites; the pick is at 129.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- The listing is 249 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model Scheduler.Fifo

variable {n : Nat} {s : Sys n}

/-! ## Where a CPU is -/

/-- The pcs at which a clause of `JQ` speaks of the CPU there. -/
def jreg (p : Nat) : Prop :=
  (33 ≤ p ∧ p ≤ 61) ∨ (82 ≤ p ∧ p ≤ 110) ∨ (131 ≤ p ∧ p ≤ 158) ∨ (208 ≤ p ∧ p ≤ 236)

/-- The lock a CPU is at, its ticket and its last read of the owner
word: the pick's locals inside the pick, the enqueue's elsewhere. -/
def lq (c : Cpu) : Nat := if 129 ≤ c.pc ∧ c.pc ≤ 160 then c.l "q" else c.l "eq"
def ltk (c : Cpu) : Nat := if 129 ≤ c.pc ∧ c.pc ≤ 160 then c.l "pk" else c.l "ek"
def lsv (c : Cpu) : Nat := if 129 ≤ c.pc ∧ c.pc ≤ 160 then c.l "ps" else c.l "es"

/-- Holds a ticket: from the fetch-add to the release. -/
def holding (c : Cpu) : Prop :=
  (41 ≤ c.pc ∧ c.pc ≤ 60) ∨ (90 ≤ c.pc ∧ c.pc ≤ 109) ∨ (131 ≤ c.pc ∧ c.pc ≤ 158) ∨
  (216 ≤ c.pc ∧ c.pc ≤ 235)
/-- The owner word was just read. -/
def freshSv (c : Cpu) : Prop :=
  c.pc = 42 ∨ c.pc = 45 ∨ c.pc = 91 ∨ c.pc = 94 ∨ c.pc = 132 ∨ c.pc = 135 ∨ c.pc = 217 ∨ c.pc = 220
/-- Inside the lock section. -/
def inCrit (c : Cpu) : Prop :=
  (46 ≤ c.pc ∧ c.pc ≤ 60) ∨ (95 ≤ c.pc ∧ c.pc ≤ 109) ∨ (136 ≤ c.pc ∧ c.pc ≤ 158) ∨
  (221 ≤ c.pc ∧ c.pc ≤ 235)

/-- Inside the lock section of the queue FIFO `i` belongs to. -/
def crIdx (c : Cpu) (i : Nat) : Prop := inCrit c ∧ ∃ j, j < 4 ∧ i = lq c * 4 + j

/-- FIFO `i`'s tail word is behind its chain: this CPU linked into it
and its tail store is next. -/
def stale (c : Cpu) (i : Nat) : Prop :=
  c.l "ei" = i ∧ (c.pc = 52 ∨ c.pc = 56 ∨ c.pc = 101 ∨ c.pc = 105 ∨ c.pc = 227 ∨ c.pc = 231)

/-- Popped `τ` from a FIFO, not yet claimed. -/
def popped (c : Cpu) (τ : Nat) : Prop :=
  c.l "next" = τ ∧ τ ≠ 0 ∧ (150 ≤ c.pc ∧ c.pc ≤ 156)

/-- The enqueue's thread is not yet linked: from the argument's
assignment to the link store. -/
def siteWin (c : Cpu) : Prop :=
  (33 ≤ c.pc ∧ c.pc ≤ 51) ∨ c.pc = 53 ∨ c.pc = 54 ∨ c.pc = 55 ∨
  (82 ≤ c.pc ∧ c.pc ≤ 100) ∨ c.pc = 102 ∨ c.pc = 103 ∨ c.pc = 104 ∨
  (208 ≤ c.pc ∧ c.pc ≤ 226) ∨ c.pc = 228 ∨ c.pc = 229 ∨ c.pc = 230

/-- The scan has found `next` at the head of FIFO `pi`. -/
def found (g : Store) (c : Cpu) : Prop :=
  c.l "next" ≠ 0 ∧ c.l "pp" = 4 ∧ c.l "lvl" < 4 ∧ c.l "pi" = c.l "q" * 4 + c.l "lvl" ∧
  g "qhead" (c.l "pi") = c.l "next"

/-! ## The invariant -/

/-- One CPU's locals inside an enqueue or a pick, against the queue
words and the FIFO witness. -/
structure QC (g : Store) (Q : Nat → List Nat) (c : Cpu) : Prop where
  etA : (33 ≤ c.pc ∧ c.pc ≤ 61) → c.l "et" = c.l "t"
  etB : (82 ≤ c.pc ∧ c.pc ≤ 110) → c.l "et" = c.l "wc"
  etC : (208 ≤ c.pc ∧ c.pc ≤ 236) → c.l "et" = c.l "p"
  ep  : ((34 ≤ c.pc ∧ c.pc ≤ 61) ∨ (83 ≤ c.pc ∧ c.pc ≤ 110) ∨ (209 ≤ c.pc ∧ c.pc ≤ 236)) →
          c.l "ep" < 4
  ei  : ((47 ≤ c.pc ∧ c.pc ≤ 61) ∨ (96 ≤ c.pc ∧ c.pc ≤ 110) ∨ (222 ≤ c.pc ∧ c.pc ≤ 236)) →
          c.l "ei" = c.l "eq" * 4 + c.l "ep"
  nx0 : ((48 ≤ c.pc ∧ c.pc ≤ 51) ∨ (53 ≤ c.pc ∧ c.pc ≤ 55) ∨
         (97 ≤ c.pc ∧ c.pc ≤ 100) ∨ (102 ≤ c.pc ∧ c.pc ≤ 104) ∨
         (223 ≤ c.pc ∧ c.pc ≤ 226) ∨ (228 ≤ c.pc ∧ c.pc ≤ 230)) → g "qnext" (c.l "et") = 0
  eh  : (c.pc = 49 ∨ c.pc = 98 ∨ c.pc = 224) → c.l "eh" = g "qhead" (c.l "ei")
  hd0 : (c.pc = 50 ∨ c.pc = 51 ∨ c.pc = 99 ∨ c.pc = 100 ∨ c.pc = 225 ∨ c.pc = 226) → g "qhead" (c.l "ei") = 0
  hdN : ((53 ≤ c.pc ∧ c.pc ≤ 55) ∨ (102 ≤ c.pc ∧ c.pc ≤ 104) ∨ (228 ≤ c.pc ∧ c.pc ≤ 230)) →
          g "qhead" (c.l "ei") ≠ 0
  el  : (c.pc = 54 ∨ c.pc = 55 ∨ c.pc = 103 ∨ c.pc = 104 ∨ c.pc = 229 ∨ c.pc = 230) → c.l "el" = g "qtail" (c.l "ei")
  last : (c.pc = 52 ∨ (56 ≤ c.pc ∧ c.pc ≤ 59) ∨ c.pc = 101 ∨ (105 ≤ c.pc ∧ c.pc ≤ 108) ∨
          c.pc = 227 ∨ (231 ≤ c.pc ∧ c.pc ≤ 234)) →
           (Q (c.l "ei")).getLast? = some (c.l "et")
  /-- Since Linear PEB-726 the instruction before the scan chooses the
  pick's limit and no longer clears `next`: at the scan's first test
  `next` may be what the pass left in it, and the scan, which always
  looks at level 0, loads it before anything reads it. -/
  scan : (c.pc = 137 ∨ c.pc = 138 ∨ c.pc = 146 ∨ c.pc = 147) →
           (c.l "next" = 0 ∨ found g c) ∨ ((c.pc = 137 ∨ c.pc = 138) ∧ c.l "pp" = 0)
  ppLt : (c.pc = 139 ∨ c.pc = 140 ∨ c.pc = 141 ∨ c.pc = 142 ∨ c.pc = 143) → c.l "pp" < 4
  piEq : (c.pc = 140 ∨ c.pc = 141 ∨ c.pc = 142 ∨ c.pc = 143) → c.l "pi" = c.l "q" * 4 + c.l "pp"
  hdEq : (c.pc = 141 ∨ c.pc = 142 ∨ c.pc = 143) → g "qhead" (c.l "pi") = c.l "next"
  nz   : (c.pc = 142 ∨ c.pc = 143 ∨ c.pc = 144 ∨ (148 ≤ c.pc ∧ c.pc ≤ 154) ∨ c.pc = 156) →
           c.l "next" ≠ 0
  z    : c.pc = 145 → c.l "next" = 0
  lv   : c.pc = 143 → c.l "lvl" = c.l "pp"
  fpp  : (c.pc = 144 ∨ c.pc = 148 ∨ c.pc = 149) → c.l "pp" = 4
  flv  : (c.pc = 144 ∨ c.pc = 148 ∨ c.pc = 149) → c.l "lvl" < 4
  fpi  : (c.pc = 144 ∨ c.pc = 148 ∨ c.pc = 149) → c.l "pi" = c.l "q" * 4 + c.l "lvl"
  fhd  : (c.pc = 144 ∨ c.pc = 148 ∨ c.pc = 149) → g "qhead" (c.l "pi") = c.l "next"
  nx   : c.pc = 149 → c.l "nx" = g "qnext" (c.l "next")

/-- One CPU's ticket, against its lock's two words. -/
def LockCpu (owner next : Nat) (c : Cpu) : Prop :=
  (holding c → owner ≤ ltk c ∧ ltk c < next) ∧
  (freshSv c → lsv c ≤ owner) ∧
  (inCrit c → ltk c = owner)

def LockInv (s : Sys n) : Prop :=
  (∀ q, s.g "lk_owner" q ≤ s.g "lk_next" q) ∧
  (∀ c, LockCpu (s.g "lk_owner" (lq (s.cpu c))) (s.g "lk_next" (lq (s.cpu c))) (s.cpu c)) ∧
  (∀ c c', c ≠ c' → holding (s.cpu c) → holding (s.cpu c') →
     lq (s.cpu c) = lq (s.cpu c') → ltk (s.cpu c) ≠ ltk (s.cpu c'))

/-- The queue words of every reachable state, against a witness. -/
structure JQ (s : Sys n) (Q : Nat → List Nat) : Prop where
  lock : LockInv s
  qs   : QS s.g Q (fun i => ∃ c, stale (s.cpu c) i)
  cpu  : ∀ c, QC s.g Q (s.cpu c)
  /-- A popped thread is on no FIFO, and popped once. -/
  off  : ∀ c τ, popped (s.cpu c) τ → ∀ i, τ ∉ Q i
  one  : ∀ c c' τ, popped (s.cpu c) τ → popped (s.cpu c') τ → c = c'
  /-- No saved context is inside an enqueue or a pick. -/
  ctx  : ∀ t, ¬ jreg (s.ctx t).pc

/-- What the queue needs of its callers: a thread being enqueued, up
to its link store, is not 0, on no FIFO, and not popped. -/
def Fresh (s : Sys n) (Q : Nat → List Nat) : Prop :=
  ∀ k, siteWin (s.cpu k) →
    (s.cpu k).l "et" ≠ 0 ∧ (∀ i, (s.cpu k).l "et" ∉ Q i) ∧ ∀ c, ¬ popped (s.cpu c) ((s.cpu k).l "et")

/-! ## Basic facts -/

theorem idx_inj {q p q' p' : Nat} (hp : p < 4) (hp' : p' < 4)
    (h : q * 4 + p = q' * 4 + p') : q = q' ∧ p = p' := by omega

theorem holding_of_inCrit {c : Cpu} (h : inCrit c) : holding c := by
  unfold inCrit holding at *; omega

theorem holding_of_freshSv {c : Cpu} (h : freshSv c) : holding c := by
  unfold freshSv holding at *; omega

theorem jreg_of_holding {c : Cpu} (h : holding c) : jreg c.pc := by
  unfold holding jreg at *; omega

theorem jreg_of_stale {c : Cpu} {i : Nat} (h : stale c i) : jreg c.pc := by
  unfold stale jreg at *; omega

theorem jreg_of_popped {c : Cpu} {τ : Nat} (h : popped c τ) : jreg c.pc := by
  unfold popped jreg at *; omega

theorem inCrit_of_stale {c : Cpu} {i : Nat} (h : stale c i) : inCrit c := by
  unfold stale inCrit at *; omega

/-- Mutual exclusion per queue, from the lock invariant. -/
theorem LockInv.mutex (h : LockInv s) (c c' : Fin n)
    (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c'))
    (hq : lq (s.cpu c) = lq (s.cpu c')) : c = c' := by
  by_cases hne : c = c'
  · exact hne
  · have h1 := (h.2.1 c).2.2 hc
    have h2 := (h.2.1 c').2.2 hc'
    have := h.2.2 c c' hne (holding_of_inCrit hc) (holding_of_inCrit hc') hq
    rw [hq] at h1
    exact absurd (h1.trans h2.symm) this

/-- Two CPUs inside lock sections are at different FIFOs. -/
theorem JQ.cr_ne {Q : Nat → List Nat} (h : JQ s Q) {c k : Fin n} (hck : c ≠ k) {i i' : Nat}
    (hc : crIdx (s.cpu c) i) (hk : crIdx (s.cpu k) i') : i ≠ i' := by
  obtain ⟨hci, j, hj, rfl⟩ := hc
  obtain ⟨hki, j', hj', rfl⟩ := hk
  intro e
  exact hck (h.lock.mutex c k hci hki (idx_inj hj hj' e).1)

/-- The enqueue's FIFO, inside its lock section. -/
theorem QC.cr_ei {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : QC g Q c)
    (hp : (47 ≤ c.pc ∧ c.pc ≤ 60) ∨ (96 ≤ c.pc ∧ c.pc ≤ 109) ∨ (222 ≤ c.pc ∧ c.pc ≤ 235)) :
    crIdx c (c.l "ei") := by
  refine ⟨by unfold inCrit; omega, c.l "ep", h.ep (by omega), ?_⟩
  have e : lq c = c.l "eq" := by unfold lq; split <;> first | rfl | omega
  rw [e]; exact h.ei (by omega)

/-- The pick's FIFO, once found. -/
theorem found.cr {g : Store} {c : Cpu} (h : found g c) (hp : 136 ≤ c.pc ∧ c.pc ≤ 158) :
    crIdx c (c.l "pi") := by
  refine ⟨by unfold inCrit; omega, c.l "lvl", h.2.2.1, ?_⟩
  have e : lq c = c.l "q" := by unfold lq; split <;> first | rfl | omega
  rw [e]; exact h.2.2.2.1

/-- The pick's FIFO, during the scan of a level. -/
theorem QC.cr_pi {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : QC g Q c)
    (hp : c.pc = 140 ∨ c.pc = 141 ∨ c.pc = 142 ∨ c.pc = 143) : crIdx c (c.l "pi") := by
  have e : lq c = c.l "q" := by unfold lq; split <;> first | rfl | omega
  exact ⟨by unfold inCrit; omega, c.l "pp", h.ppLt (by omega), by rw [e]; exact h.piEq hp⟩

/-- The pick's found head, from its clauses. -/
theorem QC.fnd {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : QC g Q c)
    (hp : c.pc = 144 ∨ c.pc = 148 ∨ c.pc = 149) : found g c :=
  ⟨h.nz (by omega), h.fpp hp, h.flv hp, h.fpi hp, h.fhd hp⟩

/-- Nothing is asked of a CPU outside the enqueues and the pick. -/
theorem QC.of_out {g : Store} {Q : Nat → List Nat} {c : Cpu} (h : ¬ jreg c.pc) : QC g Q c := by
  unfold jreg at h
  constructor <;> intro hh <;> omega

theorem LockCpu.of_out {owner next : Nat} {c : Cpu} (h : ¬ jreg c.pc) : LockCpu owner next c :=
  ⟨fun hh => absurd (jreg_of_holding hh) h, fun hh => absurd (jreg_of_holding (holding_of_freshSv hh)) h,
   fun hh => absurd (jreg_of_holding (holding_of_inCrit hh)) h⟩

/-- `QC` reads the queue words at this CPU's own FIFO, the link of its
own thread, and the witness at its own FIFO. -/
theorem QC.congr {g g' : Store} {Q Q' : Nat → List Nat} {c : Cpu} (h : QC g Q c)
    (hh : ∀ i, crIdx c i → g' "qhead" i = g "qhead" i)
    (ht : ∀ i, crIdx c i → g' "qtail" i = g "qtail" i)
    (hQ : ∀ i, crIdx c i → Q' i = Q i)
    (hn0 : ((48 ≤ c.pc ∧ c.pc ≤ 51) ∨ (53 ≤ c.pc ∧ c.pc ≤ 55) ∨
            (97 ≤ c.pc ∧ c.pc ≤ 100) ∨ (102 ≤ c.pc ∧ c.pc ≤ 104) ∨
            (223 ≤ c.pc ∧ c.pc ≤ 226) ∨ (228 ≤ c.pc ∧ c.pc ≤ 230)) →
           g' "qnext" (c.l "et") = 0)
    (hnx : c.pc = 149 → g' "qnext" (c.l "next") = g "qnext" (c.l "next")) : QC g' Q' c := by
  have hfnd : (136 ≤ c.pc ∧ c.pc ≤ 158) → found g c → found g' c := fun hp hf =>
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, by rw [hh _ (hf.cr hp)]; exact hf.2.2.2.2⟩
  refine ⟨h.etA, h.etB, h.etC, h.ep, h.ei, hn0, ?_, ?_, ?_, ?_, ?_, ?_, h.ppLt, h.piEq, ?_, h.nz, h.z, h.lv,
    h.fpp, h.flv, h.fpi, ?_, ?_⟩
  · intro hp; rw [hh _ (h.cr_ei (by omega))]; exact h.eh hp
  · intro hp; rw [hh _ (h.cr_ei (by omega))]; exact h.hd0 hp
  · intro hp; rw [hh _ (h.cr_ei (by omega))]; exact h.hdN hp
  · intro hp; rw [ht _ (h.cr_ei (by omega))]; exact h.el hp
  · intro hp; rw [hQ _ (h.cr_ei (by omega))]; exact h.last hp
  · intro hp
    rcases h.scan hp with (h0 | hf) | hz
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (hfnd (by omega) hf))
    · exact Or.inr hz
  · intro hp; rw [hh _ (h.cr_pi (by omega))]; exact h.hdEq hp
  · intro hp; rw [hh _ ((h.fnd hp).cr (by omega))]; exact h.fhd hp
  · intro hp; rw [hnx hp]; exact h.nx hp

/-! ## The lock -/

/-- Another CPU's view survives a ticket being taken on its lock. -/
theorem LockCpu.next_succ {owner next : Nat} {c : Cpu} (h : LockCpu owner next c) :
    LockCpu owner (next + 1) c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, hF, hC⟩
  have := hH hh; omega

/-- Another CPU's view survives its lock being served, given its ticket
is not the one being served. -/
theorem LockCpu.owner_succ {owner next : Nat} {c : Cpu} (h : LockCpu owner next c)
    (hne : holding c → ltk c ≠ owner) : LockCpu (owner + 1) next c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, fun hf => ?_, fun hc => ?_⟩
  · have := hH hh; have := hne hh; omega
  · have := hF hf; omega
  · have := hC hc; have := hne (holding_of_inCrit hc); omega

/-- The lock invariant survives a step that leaves the lock words alone
and keeps `k`'s ticket, if any. -/
theorem LockInv.local (h : LockInv s) (k : Fin n) (c' : Cpu) (g' : Store) (ctx' : Nat → Ctxt)
    (ho : ∀ q, g' "lk_owner" q = s.g "lk_owner" q) (hn : ∀ q, g' "lk_next" q = s.g "lk_next" q)
    (hlk : LockCpu (s.g "lk_owner" (lq c')) (s.g "lk_next" (lq c')) c')
    (hhold : holding c' → holding (s.cpu k) ∧ ltk c' = ltk (s.cpu k) ∧ lq c' = lq (s.cpu k)) :
    LockInv ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc hc'' hq => ?_⟩
  · show g' "lk_owner" q ≤ g' "lk_next" q
    rw [ho, hn]; exact h1 q
  · show LockCpu (g' "lk_owner" _) (g' "lk_next" _) _
    rw [ho, hn]
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hlk
    · simp only [upd_ne _ _ _ _ hck]; exact h2 c
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      obtain ⟨hk, htk, hqq⟩ := hhold hc
      rw [htk]; exact h3 _ c'' hne hk hc'' (hqq ▸ hq)
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hq ⊢
      obtain ⟨hk, htk, hqq⟩ := hhold hc''
      rw [htk]; exact h3 c _ hne hc hk (hqq ▸ hq)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      exact h3 c c'' hne hc hc'' hq

/-- Taking a ticket: `k` gets `lk_next[q]`, which no holder of `q` has. -/
theorem LockInv.take (h : LockInv s) (k : Fin n) (c' : Cpu) (ctx' : Nat → Ctxt) (q : Nat)
    (hq' : lq c' = q) (hnf : ¬ freshSv c') (hnc : ¬ inCrit c') (htk : ltk c' = s.g "lk_next" q) :
    LockInv ({ g := s.g.set "lk_next" q (s.g "lk_next" q + 1),
               cpu := upd s.cpu k c', ctx := ctx' } : Sys n) := by
  subst hq'
  obtain ⟨l1, l2, l3⟩ := h
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc hc'' hq => ?_⟩
  · simp only [Store.set_def]
    by_cases hq : q = lq c'
    · subst hq; simp; have := l1 (lq c'); omega
    · simp [hq]; exact l1 q
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have := l1 (lq c')
      refine ⟨fun _ => ?_, fun hf => absurd hf hnf, fun hc => absurd hc hnc⟩
      simp [Store.set_def, htk]; omega
    · simp only [upd_ne _ _ _ _ hck]
      have := l2 c
      by_cases hq : lq (s.cpu c) = lq c'
      · simp [Store.set_def, hq]; rw [hq] at this; exact this.next_succ
      · simp [Store.set_def, hq]; exact this
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      have := ((l2 c'').1 hc'').2; rw [← hq] at this; rw [htk]; omega
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hq ⊢
      have := ((l2 c).1 hc).2; rw [hq] at this; rw [htk]; omega
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      exact l3 c c'' hne hc hc'' hq

/-- Serving the next ticket: `k` held `lk_owner[q]`; every other
holder's ticket is above it. -/
theorem LockInv.serve (h : LockInv s) (k : Fin n) (c' : Cpu) (ctx' : Nat → Ctxt) (q : Nat)
    (hq' : lq (s.cpu k) = q) (hc : inCrit (s.cpu k)) (hnh : ¬ holding c') :
    LockInv ({ g := s.g.set "lk_owner" q (s.g "lk_owner" q + 1),
               cpu := upd s.cpu k c', ctx := ctx' } : Sys n) := by
  subst hq'
  obtain ⟨l1, l2, l3⟩ := h
  have hkh := holding_of_inCrit hc
  have hkc : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k)) := (l2 k).2.2 hc
  have hkn : ltk (s.cpu k) < s.g "lk_next" (lq (s.cpu k)) := ((l2 k).1 hkh).2
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc1 hc2 hq => ?_⟩
  · simp only [Store.set_def]
    by_cases hq : q = lq (s.cpu k)
    · subst hq; simp; omega
    · simp [hq]; exact l1 q
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      exact ⟨fun hh => absurd hh hnh, fun hf => absurd (holding_of_freshSv hf) hnh,
        fun hc => absurd (holding_of_inCrit hc) hnh⟩
    · simp only [upd_ne _ _ _ _ hck]
      have := l2 c
      by_cases hq : lq (s.cpu c) = lq (s.cpu k)
      · simp [Store.set_def, hq]; rw [hq] at this
        apply this.owner_succ
        intro hh heq
        exact l3 c k hck hh hkh hq (heq.trans hkc.symm)
      · simp [Store.set_def, hq]; exact this
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same] at hc1; exact absurd hc1 hnh
    · subst hck'; simp only [upd_same] at hc2; exact absurd hc2 hnh
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc1 hc2 hq ⊢
      exact l3 c c'' hne hc1 hc2 hq

/-! ## Steps that leave the queue words alone -/

/-- The words `JQ` reads are unchanged. -/
structure Jsame (g g' : Store) : Prop where
  head : ∀ i, g' "qhead" i = g "qhead" i
  next : ∀ a, g' "qnext" a = g "qnext" a
  tail : ∀ i, g' "qtail" i = g "qtail" i
  own  : ∀ q, g' "lk_owner" q = g "lk_owner" q
  nxt  : ∀ q, g' "lk_next" q = g "lk_next" q

theorem Jsame.same {g : Store} : Jsame g g :=
  ⟨fun _ => Eq.refl _, fun _ => Eq.refl _, fun _ => Eq.refl _, fun _ => Eq.refl _, fun _ => Eq.refl _⟩

/-- A step of CPU `k` alone that writes no queue word and keeps `k`'s
ticket, staleness and FIFO witness. -/
theorem JQ.local {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (c' : Cpu) (g' : Store)
    (ctx' : Nat → Ctxt) (hg : Jsame s.g g') (hctx : ∀ t, ¬ jreg (ctx' t).pc)
    (hlk : LockCpu (s.g "lk_owner" (lq c')) (s.g "lk_next" (lq c')) c')
    (hhold : holding c' → holding (s.cpu k) ∧ ltk c' = ltk (s.cpu k) ∧ lq c' = lq (s.cpu k))
    (hstale : ∀ i, stale (s.cpu k) i → stale c' i)
    (hpop : ∀ τ, popped c' τ → popped (s.cpu k) τ)
    (hcpu : QC g' Q c') :
    JQ ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) Q where
  lock := h.lock.local k c' g' ctx' hg.own hg.nxt hlk hhold
  qs := h.qs.congr hg.head hg.next hg.tail (fun i ⟨c, hc⟩ => by
    by_cases hck : c = k
    · subst hck; exact ⟨c, by simp only [upd_same]; exact hstale i hc⟩
    · exact ⟨c, by simp only [upd_ne _ _ _ _ hck]; exact hc⟩)
  cpu := fun c => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hcpu
    · simp only [upd_ne _ _ _ _ hck]
      exact (h.cpu c).congr (fun i _ => hg.head i) (fun i _ => hg.tail i) (fun _ _ => rfl)
        (fun hp => by rw [hg.next]; exact (h.cpu c).nx0 hp) (fun _ => hg.next _)
  off := fun c τ hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact h.off c τ (hpop τ hc)
    · simp only [upd_ne _ _ _ _ hck] at hc; exact h.off c τ hc
  one := fun c c'' τ h1 h2 => by
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      exact h.one _ _ τ (hpop τ h1) h2
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      exact h.one _ _ τ h1 (hpop τ h2)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.one _ _ τ h1 h2
  ctx := hctx

/-- A step from outside the enqueues and the pick to outside them. -/
theorem JQ.frame {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (c' : Cpu) (g' : Store)
    (ctx' : Nat → Ctxt) (hg : Jsame s.g g') (hctx : ∀ t, ¬ jreg (ctx' t).pc)
    (hk : ¬ jreg (s.cpu k).pc) (hk' : ¬ jreg c'.pc) :
    JQ ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) Q :=
  h.local k c' g' ctx' hg hctx (LockCpu.of_out hk') (fun hh => absurd (jreg_of_holding hh) hk')
    (fun _ hs => absurd (jreg_of_stale hs) hk) (fun _ hp => absurd (jreg_of_popped hp) hk')
    (QC.of_out hk')

/-! ## How a step changes the witness -/

/-- On some FIFO. -/
def onQ (Q : Nat → List Nat) (τ : Nat) : Prop := ∃ i, τ ∈ Q i

/-- The witness after a step of CPU `k`: a link store adds the
enqueue's thread, the pop removes the pick's, nothing else changes
it. -/
def Qrel (s : Sys n) (k : Fin n) (Q Q' : Nat → List Nat) : Prop :=
  if (s.cpu k).pc = 51 ∨ (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 104 ∨
     (s.cpu k).pc = 226 ∨ (s.cpu k).pc = 230 then
    ∀ τ, onQ Q' τ ↔ (onQ Q τ ∨ τ = (s.cpu k).l "et")
  else if (s.cpu k).pc = 149 then ∀ τ, onQ Q' τ ↔ (onQ Q τ ∧ τ ≠ (s.cpu k).l "next")
  else Q' = Q

/-! ## The enqueue's and the pick's own steps -/

set_option hygiene false in
/-- `k`'s lock clauses after a step that keeps its ticket. -/
macro "lk2_k " hp:ident : tactic =>
  `(tactic| (have hl0 := h.lock.2.1 k
             simp only [LockCpu, holding, freshSv, inCrit, lq, ltk, lsv, $hp:ident, upd_apply] at hl0 ⊢
             simp_all <;> omega))

set_option hygiene false in
/-- `k`'s own clauses after a step, from its clauses before, cut
once to those in force at the pc (model/Cut.lean). -/
macro "qc2_k " hp:ident : tactic =>
  `(tactic| (have hq := h.cpu k
             cases hq
             cut_clauses [$hp:ident, upd_apply, Store.set_def, found] <;>
               simp_all <;> (try split) <;> omega))

set_option hygiene false in
/-- After the step is computed: the witness is unchanged and the
step is local to `k`. -/
macro "j2_rest " hp:ident : tactic =>
  `(tactic| (refine ⟨Q, ?_, by simp [Qrel, $hp:ident]⟩
             refine JQ.local h k _ _ _ ?_ h.ctx ?_ ?_ ?_ ?_ ?_
             · first
               | exact Jsame.same
               | (constructor <;> intro _ <;> simp [Store.set_def]; done)
               | (constructor <;> intro _ <;> split <;> simp [Store.set_def])
             · lk2_k $hp
             · simp [holding, lq, ltk, $hp:ident, upd_apply]
             · intro i; simp [stale, $hp:ident, upd_apply]
             · intro τ; simp [popped, $hp:ident, upd_apply] <;> omega
             · qc2_k $hp))

set_option hygiene false in
/-- A step inside an enqueue or the pick that writes no queue word. -/
macro "j2_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             j2_rest $hp))

set_option hygiene false in
/-- A branch, one way: `hc` decides its condition. -/
macro "j2_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true]
             j2_rest $hp))

set_option hygiene false in
/-- A branch on a conjunction, one way: `hc` and `hw` decide its two
conditions (the scan's test, since Linear PEB-726). -/
macro "j2_branch2 " hp:ident hc:ident hw:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             simp only [$hc:ident, $hw:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true,
                        Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, and_true, and_false,
                        true_and, false_and]
             j2_rest $hp))

/-! ## The steps that write a queue word -/

theorem getLast?_of_ne_nil {L : List Nat} (h : L ≠ []) : ∃ a, L.getLast? = some a := by
  cases hl : L.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hl) h
  | some a => exact ⟨a, rfl⟩

/-- The constructor, with CPU `k` apart from the others. -/
theorem JQ.mk2 {Q Q' : Nat → List Nat} (h : JQ s Q) (k : Fin n) (c' : Cpu) (g' : Store)
    (hlock : LockInv ({ g := g', cpu := upd s.cpu k c', ctx := s.ctx } : Sys n))
    (hqs : QS g' Q' (fun i => ∃ c, stale (upd s.cpu k c' c) i))
    (hoth : ∀ c, c ≠ k → QC g' Q' (s.cpu c))
    (hk : QC g' Q' c')
    (hoff : ∀ c τ, c ≠ k → popped (s.cpu c) τ → ∀ i, τ ∉ Q' i)
    (hpk : ∀ τ, popped c' τ → (∀ i, τ ∉ Q' i) ∧ ∀ c, c ≠ k → ¬ popped (s.cpu c) τ) :
    JQ ({ g := g', cpu := upd s.cpu k c', ctx := s.ctx } : Sys n) Q' where
  lock := hlock
  qs := hqs
  cpu := fun c => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hk
    · simp only [upd_ne _ _ _ _ hck]; exact hoth c hck
  off := fun c τ hc => by
    by_cases hck : c = k
    · subst hck; simp only [upd_same] at hc; exact (hpk τ hc).1
    · simp only [upd_ne _ _ _ _ hck] at hc; exact hoff c τ hck hc
  one := fun c c'' τ h1 h2 => by
    by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact hck.trans hck'.symm
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at h1 h2
      exact absurd h2 ((hpk τ h1).2 c'' hck')
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at h1 h2
      exact absurd h1 ((hpk τ h2).2 c hck)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at h1 h2; exact h.one _ _ τ h1 h2
  ctx := h.ctx

/-- Staleness of the others is theirs. -/
theorem stale_upd {k : Fin n} {c' : Cpu} (hk : ∀ i, stale (s.cpu k) i → stale c' i) (i : Nat) :
    (∃ c, stale (s.cpu c) i) → ∃ c, stale (upd s.cpu k c' c) i := by
  rintro ⟨c, hc⟩
  by_cases hck : c = k
  · subst hck; exact ⟨c, by simp only [upd_same]; exact hk i hc⟩
  · exact ⟨c, by simp only [upd_ne _ _ _ _ hck]; exact hc⟩

/-- A found head is on its FIFO. -/
theorem JQ.found_mem {Q : Nat → List Nat} (h : JQ s Q) {c : Fin n} (hf : found s.g (s.cpu c)) :
    (s.cpu c).l "next" ∈ Q ((s.cpu c).l "pi") := by
  obtain ⟨L, hL⟩ := h.qs.head_ne (i := (s.cpu c).l "pi") (by rw [hf.2.2.2.2]; exact hf.1)
  rw [hL, hf.2.2.2.2]; exact List.mem_cons_self

/-- Another CPU's clauses survive a write to the lock words. -/
theorem QC.lockw {g g' : Store} {Q : Nat → List Nat} {c : Cpu} (h : QC g Q c)
    (hh : ∀ i, g' "qhead" i = g "qhead" i) (hn : ∀ a, g' "qnext" a = g "qnext" a)
    (ht : ∀ i, g' "qtail" i = g "qtail" i) : QC g' Q c :=
  h.congr (fun i _ => hh i) (fun i _ => ht i) (fun _ _ => rfl)
    (fun hp => by rw [hn]; exact h.nx0 hp) (fun _ => hn _)

set_option hygiene false in
/-- The lock clause of a step that leaves the lock words alone. -/
macro "lk2_same " hp:ident : tactic =>
  `(tactic| (refine h.lock.local k _ _ _ (fun q => by simp [Store.set_def]) (fun q => by simp [Store.set_def]) ?_ ?_
             · lk2_k $hp
             · simp [holding, lq, ltk, $hp:ident, upd_apply]))

/-- Taking a ticket: the fetch-add on `lk_next`. -/
theorem JQ.takeStep {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 215 ∨ (s.cpu k).pc = 130) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  rcases hp with hp | hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine ⟨Q, JQ.mk2 h k _ _ ?_ ?_ ?_ ?_ (fun c τ _ hc => h.off c τ hc) ?_, by simp [Qrel, hp]⟩
    · exact h.lock.take k _ s.ctx _ (by simp [lq, upd_apply]) (by simp [freshSv]) (by simp [inCrit])
        (by simp [ltk, upd_apply])
    · exact h.qs.congr (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (stale_upd (fun i hs => by simp [stale, hp] at hs))
    · exact fun c _ => (h.cpu c).lockw (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    · qc2_k hp
    · intro τ hc; simp [popped] at hc )

/-- Serving the next ticket: the fetch-add on `lk_owner`. -/
theorem JQ.serveStep {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 60 ∨ (s.cpu k).pc = 109 ∨ (s.cpu k).pc = 235 ∨ (s.cpu k).pc = 158) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  rcases hp with hp | hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine ⟨Q, JQ.mk2 h k _ _ ?_ ?_ ?_ ?_ (fun c τ _ hc => h.off c τ hc) ?_, by simp [Qrel, hp]⟩
    · exact h.lock.serve k _ s.ctx _ (by simp [lq, hp]) (by simp [inCrit, hp]) (by simp [holding])
    · exact h.qs.congr (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (stale_upd (fun i hs => by simp [stale, hp] at hs))
    · exact fun c _ => (h.cpu c).lockw (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    · qc2_k hp
    · intro τ hc; simp [popped] at hc )

/-- `qnext[et] = THREAD_NONE`: the insert's first store. -/
theorem JQ.link0Step {Q : Nat → List Nat} (h : JQ s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 96 ∨ (s.cpu k).pc = 222) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  have hfk := hf k (by unfold siteWin; omega)
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine ⟨Q, JQ.mk2 h k _ _ ?_ ?_ ?_ ?_ (fun c τ _ hc => h.off c τ hc) ?_, by simp [Qrel, hp]⟩
    · lk2_same hp
    · exact (h.qs.link0 hfk.2.1).congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (stale_upd (fun i hs => by simp [stale, hp] at hs))
    · intro c hck
      refine (h.cpu c).congr (fun _ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
        (fun _ _ => rfl) (fun hp' => ?_) (fun hp' => ?_)
      · have := (h.cpu c).nx0 hp'
        by_cases e : (s.cpu c).l "et" = (s.cpu k).l "et" <;> simp [Store.set_def, e, this]
      · have hm := h.found_mem ((h.cpu c).fnd (Or.inr (Or.inr hp')))
        have hne : (s.cpu c).l "next" ≠ (s.cpu k).l "et" := fun e => hfk.2.1 _ (e ▸ hm)
        simp [Store.set_def, hne]
    · qc2_k hp
    · intro τ hc; simp [popped] at hc )

/-- `qhead[ei] = et`: the insert into an empty FIFO. -/
theorem JQ.headStep {Q : Nat → List Nat} (h : JQ s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 51 ∨ (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 226) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  have hfk := hf k (by unfold siteWin; omega)
  have hq := h.cpu k
  have hcr := hq.cr_ei (by omega)
  have hd0 := hq.hd0 (by omega)
  have hn0 := hq.nx0 (by omega)
  have hQe : Q ((s.cpu k).l "ei") = [] := h.qs.head_zero hd0
  have hrel : ∀ τ, onQ (upd Q ((s.cpu k).l "ei") [(s.cpu k).l "et"]) τ ↔
      (onQ Q τ ∨ τ = (s.cpu k).l "et") := by
    intro τ; constructor
    · rintro ⟨i, hi⟩
      by_cases e : i = (s.cpu k).l "ei"
      · subst e; rw [upd_same] at hi; exact Or.inr (by simpa using hi)
      · rw [upd_ne _ _ _ _ e] at hi; exact Or.inl ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | e)
      · have hne : i ≠ (s.cpu k).l "ei" := fun e => by rw [e, hQe] at hi; simp at hi
        exact ⟨i, by rw [upd_ne _ _ _ _ hne]; exact hi⟩
      · exact ⟨(s.cpu k).l "ei", by rw [upd_same, e]; simp⟩
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine ⟨upd Q ((s.cpu k).l "ei") [(s.cpu k).l "et"], JQ.mk2 h k _ _ ?_ ?_ ?_ ?_ ?_ ?_,
      by simp [Qrel, hp]; exact hrel⟩
    · lk2_same hp
    · refine (h.qs.headStore hn0 hfk.1 hfk.2.1).congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
      rintro i (⟨c, hc⟩ | rfl)
      · exact stale_upd (fun i hs => by simp [stale, hp] at hs) i ⟨c, hc⟩
      · exact ⟨k, by simp [stale, upd_same]⟩
    · intro c hck
      refine (h.cpu c).congr (fun i hi => ?_) (fun _ _ => by simp [Store.set_def])
        (fun i hi => upd_ne _ _ _ _ (h.cr_ne hck hi hcr))
        (fun hp' => by simpa [Store.set_def] using (h.cpu c).nx0 hp') (fun _ => by simp [Store.set_def])
      have := h.cr_ne hck hi hcr
      simp [Store.set_def, this]
    · qc2_k hp
    · intro c τ hck hc i
      by_cases e : i = (s.cpu k).l "ei"
      · subst e; rw [upd_same]
        intro hm
        have e2 : τ = (s.cpu k).l "et" := by simpa using hm
        exact hfk.2.2 c (e2 ▸ hc)
      · rw [upd_ne _ _ _ _ e]; exact h.off c τ hc i
    · intro τ hc; simp [popped] at hc )

/-- `qnext[el] = et`: the insert at the tail of a non-empty FIFO. -/
theorem JQ.tailLinkStep {Q : Nat → List Nat} (h : JQ s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 230) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  have hfk := hf k (by unfold siteWin; omega)
  have hq := h.cpu k
  have hcr := hq.cr_ei (by omega)
  have hdN := hq.hdN (by omega)
  have hn0 := hq.nx0 (by omega)
  obtain ⟨L, hL⟩ := h.qs.head_ne hdN
  obtain ⟨a, ha⟩ := getLast?_of_ne_nil (L := Q ((s.cpu k).l "ei")) (by rw [hL]; simp)
  have hns : ¬ ∃ c, stale (s.cpu c) ((s.cpu k).l "ei") := by
    rintro ⟨c, hc⟩
    by_cases hck : c = k
    · subst hck; unfold stale at hc; omega
    · have hcc := (h.cpu c).cr_ei (by unfold stale at hc; omega)
      rw [hc.1] at hcc
      exact h.cr_ne hck hcc hcr rfl
  have hel : (s.cpu k).l "el" = a := by rw [hq.el (by omega)]; exact h.qs.tail _ a ha hns
  have ham : a ∈ Q ((s.cpu k).l "ei") := mem_of_getLast? ha
  have hrel : ∀ τ, onQ (upd Q ((s.cpu k).l "ei") (Q ((s.cpu k).l "ei") ++ [(s.cpu k).l "et"])) τ ↔
      (onQ Q τ ∨ τ = (s.cpu k).l "et") := by
    intro τ; constructor
    · rintro ⟨i, hi⟩
      by_cases e : i = (s.cpu k).l "ei"
      · subst e; rw [upd_same] at hi
        rcases List.mem_append.1 hi with hi | hi
        · exact Or.inl ⟨_, hi⟩
        · exact Or.inr (by simpa using hi)
      · rw [upd_ne _ _ _ _ e] at hi; exact Or.inl ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | e)
      · by_cases e : i = (s.cpu k).l "ei"
        · subst e; exact ⟨_, by rw [upd_same]; exact List.mem_append.2 (Or.inl hi)⟩
        · exact ⟨i, by rw [upd_ne _ _ _ _ e]; exact hi⟩
      · exact ⟨(s.cpu k).l "ei", by rw [upd_same, e]; simp⟩
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    rw [hel]
    refine ⟨upd Q ((s.cpu k).l "ei") (Q ((s.cpu k).l "ei") ++ [(s.cpu k).l "et"]),
      JQ.mk2 h k _ _ ?_ ?_ ?_ ?_ ?_ ?_, by simp [Qrel, hp]; exact hrel⟩
    · lk2_same hp
    · refine (h.qs.tailLink ha hn0 hfk.1 hfk.2.1).congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
      rintro i (⟨c, hc⟩ | rfl)
      · exact stale_upd (fun i hs => by simp [stale, hp] at hs) i ⟨c, hc⟩
      · exact ⟨k, by simp [stale, upd_same]⟩
    · intro c hck
      refine (h.cpu c).congr (fun _ _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
        (fun i hi => upd_ne _ _ _ _ (h.cr_ne hck hi hcr)) (fun hp' => ?_) (fun hp' => ?_)
      · have hne : (s.cpu c).l "et" ≠ a := fun e =>
          (hf c (by unfold siteWin; omega)).2.1 _ (e ▸ ham)
        simpa [Store.set_def, hne] using (h.cpu c).nx0 hp'
      · have hfc := (h.cpu c).fnd (Or.inr (Or.inr hp'))
        have hm := h.found_mem hfc
        have hne : (s.cpu c).l "next" ≠ a := fun e =>
          h.cr_ne hck (hfc.cr (by omega)) hcr (h.qs.disj _ _ _ hm (e ▸ ham))
        simp [Store.set_def, hne]
    · clear hrel hel hns ham ha hL hn0 hdN hcr hfk hf hq
      qc2_k hp
    · intro c τ hck hc i
      by_cases e : i = (s.cpu k).l "ei"
      · subst e; rw [upd_same]
        intro hm
        rcases List.mem_append.1 hm with hm | hm
        · exact h.off c τ hc _ hm
        · have e2 : τ = (s.cpu k).l "et" := by simpa using hm
          exact hfk.2.2 c (e2 ▸ hc)
      · rw [upd_ne _ _ _ _ e]; exact h.off c τ hc i
    · intro τ hc; simp [popped] at hc )

/-- `qtail[ei] = et`: the insert's last store. -/
theorem JQ.tailStep {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 105 ∨ (s.cpu k).pc = 231) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  have hq := h.cpu k
  have hcr := hq.cr_ei (by omega)
  have hlast := hq.last (by omega)
  rcases hp with hp | hp | hp <;>
  ( step_simp hp prog_eq with [progL]
    refine ⟨Q, JQ.mk2 h k _ _ ?_ ?_ ?_ ?_ (fun c τ _ hc => h.off c τ hc) ?_, by simp [Qrel, hp]⟩
    · lk2_same hp
    · refine h.qs.tailStore hlast ?_
      rintro j hj ⟨c, hc⟩
      by_cases hck : c = k
      · subst hck; exact absurd hc.1 (Ne.symm hj)
      · exact ⟨c, by simp only [upd_ne _ _ _ _ hck]; exact hc⟩
    · intro c hck
      refine (h.cpu c).congr (fun _ _ => by simp [Store.set_def]) (fun i hi => ?_)
        (fun _ _ => rfl) (fun hp' => by simpa [Store.set_def] using (h.cpu c).nx0 hp')
        (fun _ => by simp [Store.set_def])
      have := h.cr_ne hck hi hcr
      simp [Store.set_def, this]
    · qc2_k hp
    · intro τ hc; simp [popped] at hc )

/-- `qhead[pi] = nx`: the pop. -/
theorem JQ.popStep {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 149) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  have hq := h.cpu k
  have hfn := hq.fnd (Or.inr (Or.inr hp))
  have hcr := hfn.cr (by omega)
  have hnx := hq.nx hp
  have hm := h.found_mem hfn
  obtain ⟨L, hL⟩ := h.qs.head_ne (i := (s.cpu k).l "pi") (by rw [hfn.2.2.2.2]; exact hfn.1)
  rw [hfn.2.2.2.2] at hL
  have hnd := h.qs.nodup ((s.cpu k).l "pi")
  rw [hL] at hnd
  have hnL : (s.cpu k).l "next" ∉ L := (List.nodup_cons.1 hnd).1
  have hrel : ∀ τ, onQ (upd Q ((s.cpu k).l "pi") (Q ((s.cpu k).l "pi")).tail) τ ↔
      (onQ Q τ ∧ τ ≠ (s.cpu k).l "next") := by
    intro τ; constructor
    · rintro ⟨i, hi⟩
      by_cases e : i = (s.cpu k).l "pi"
      · subst e; rw [upd_same, hL] at hi
        exact ⟨⟨_, by rw [hL]; exact List.mem_cons_of_mem _ hi⟩, fun e => hnL (e ▸ hi)⟩
      · rw [upd_ne _ _ _ _ e] at hi
        exact ⟨⟨i, hi⟩, fun e2 => e (h.qs.disj _ _ _ hi (e2 ▸ hm))⟩
    · rintro ⟨⟨i, hi⟩, hne⟩
      by_cases e : i = (s.cpu k).l "pi"
      · subst e; rw [hL] at hi
        rcases List.mem_cons.1 hi with e2 | hi
        · exact absurd e2 hne
        · exact ⟨_, by rw [upd_same, hL]; exact hi⟩
      · exact ⟨i, by rw [upd_ne _ _ _ _ e]; exact hi⟩
  step_simp hp prog_eq with [progL]
  rw [hnx]
  refine ⟨upd Q ((s.cpu k).l "pi") (Q ((s.cpu k).l "pi")).tail, JQ.mk2 h k _ _ ?_ ?_ ?_ ?_ ?_ ?_,
    by simp [Qrel, hp]; exact hrel⟩
  · lk2_same hp
  · exact (h.qs.pop hfn.2.2.2.2 hfn.1).congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (stale_upd (fun i hs => by simp [stale, hp] at hs))
  · intro c hck
    refine (h.cpu c).congr (fun i hi => ?_) (fun _ _ => by simp [Store.set_def])
      (fun i hi => upd_ne _ _ _ _ (h.cr_ne hck hi hcr))
      (fun hp' => by simpa [Store.set_def] using (h.cpu c).nx0 hp') (fun _ => by simp [Store.set_def])
    have := h.cr_ne hck hi hcr
    simp [Store.set_def, this]
  · qc2_k hp
  · intro c τ hck hc i
    by_cases e : i = (s.cpu k).l "pi"
    · subst e; rw [upd_same]; exact fun hmt => h.off c τ hc _ (List.mem_of_mem_tail hmt)
    · rw [upd_ne _ _ _ _ e]; exact h.off c τ hc i
  · intro τ hc
    have e : τ = (s.cpu k).l "next" := by simp [popped] at hc; exact hc.1.symm
    subst e
    refine ⟨fun i => ?_, fun c hck hpc => h.off c _ hpc _ hm⟩
    by_cases e : i = (s.cpu k).l "pi"
    · subst e; rw [upd_same, hL]; exact hnL
    · rw [upd_ne _ _ _ _ e]; exact fun hi => e (h.qs.disj _ _ _ hi hm)

/-! ## The loop's own steps -/

/-- The switch: the saved context resumes after it, outside the
enqueues and the pick, and so does the one switched to. -/
theorem JQ.switchStep {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 192) : ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  step_simp hp prog_eq with [progL]
  have hc' : ∀ t, ¬ jreg (upd s.ctx ((s.cpu k).l "cur") { pc := 192 + 1, l := (s.cpu k).l } t).pc := by
    intro t
    by_cases e : t = (s.cpu k).l "cur"
    · rw [e]; simp [jreg]
    · simp only [upd_ne _ _ _ _ e]; exact h.ctx t
  refine ⟨Q, ?_, by simp [Qrel, hp]⟩
  exact JQ.frame h k _ _ _ Jsame.same hc' (by simp [jreg, hp]) (hc' _)

/-- A context prepared at ENTRY. -/
theorem JQ.ctxinitStep {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 28) : ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  step_simp hp prog_eq with [progL]
  have hc' : ∀ t, ¬ jreg (upd s.ctx ((s.cpu k).l "t") { pc := 193, l := (s.cpu k).l } t).pc := by
    intro t
    by_cases e : t = (s.cpu k).l "t"
    · rw [e]; simp [jreg]
    · simp only [upd_ne _ _ _ _ e]; exact h.ctx t
  refine ⟨Q, ?_, by simp [Qrel, hp]⟩
  exact JQ.frame h k _ _ _ Jsame.same hc' (by simp [jreg, hp]) (by simp [jreg])

set_option hygiene false in
/-- After a step outside the enqueues and the pick is computed. -/
macro "j2_out_rest " hp:ident : tactic =>
  `(tactic| (refine ⟨Q, ?_, by simp [Qrel, $hp:ident]⟩
             refine JQ.frame h k _ _ _ ?_ h.ctx (by simp [jreg, $hp:ident]) (by simp [jreg])
             first
             | exact Jsame.same
             | (constructor <;> intro _ <;> simp [Store.set_def]; done)
             | (constructor <;> intro _ <;> split <;> simp [Store.set_def])))

set_option hygiene false in
macro "j2_out " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             j2_out_rest $hp))

set_option hygiene false in
macro "j2_outb " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true]
             j2_out_rest $hp))

set_option hygiene false in
/-- The same for a test of two facts (the drain's loop test, and its
test for another pass). -/
macro "j2_outb2 " hp:ident hc:ident hb:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             simp only [$hc:ident, $hb:ident, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true,
                        Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
                        Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
                        true_or, or_true, false_or, or_false, true_and, and_true]
             j2_out_rest $hp))

/-! ## The step theorem, by window -/

set_option maxHeartbeats 4000000 in
/-- The arrival's enqueue. -/
theorem JQ_step_A {Q : Nat → List Nat} (h : JQ s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hr : 32 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 61) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 32 .. 62 with hp
  · omega
  · j2_local hp   -- 32
  · by_cases hc : v < 4   -- 33
    · j2_branch hp hc
    · j2_branch hp hc
  · by_cases hc : v < 2   -- 34
    · j2_branch hp hc
    · j2_branch hp hc
  · by_cases hc : (s.cpu k).l "pin" = 1   -- 35
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 36
  · j2_local hp   -- 37
  · j2_local hp   -- 38
  · j2_local hp   -- 39
  · exact h.takeStep k v (Or.inl hp)   -- 40
  · j2_local hp   -- 41
  · by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"   -- 42
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 43
  · j2_local hp   -- 44
  · j2_local hp   -- 45
  · j2_local hp   -- 46
  · exact h.link0Step hf k v (Or.inl hp)   -- 47
  · j2_local hp   -- 48
  · by_cases hc : (s.cpu k).l "eh" = 0   -- 49
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 50
  · exact h.headStep hf k v (Or.inl hp)   -- 51
  · j2_local hp   -- 52
  · j2_local hp   -- 53
  · j2_local hp   -- 54
  · exact h.tailLinkStep hf k v (Or.inl hp)   -- 55
  · exact h.tailStep k v (Or.inl hp)   -- 56
  · j2_local hp   -- 57
  · j2_local hp   -- 58
  · j2_local hp   -- 59
  · exact h.serveStep k v (Or.inl hp)   -- 60
  · j2_local hp   -- 61
  · omega

set_option maxHeartbeats 4000000 in
/-- The drain's enqueue. -/
theorem JQ_step_B {Q : Nat → List Nat} (h : JQ s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hr : 81 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 110) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 81 .. 111 with hp
  · omega
  · j2_local hp   -- 81
  · by_cases hc : v < 4   -- 82
    · j2_branch hp hc
    · j2_branch hp hc
  · by_cases hc : v < 2   -- 83
    · j2_branch hp hc
    · j2_branch hp hc
  · by_cases hc : (s.cpu k).l "pin" = 1   -- 84
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 85
  · j2_local hp   -- 86
  · j2_local hp   -- 87
  · j2_local hp   -- 88
  · exact h.takeStep k v (Or.inr (Or.inl hp))   -- 89
  · j2_local hp   -- 90
  · by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"   -- 91
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 92
  · j2_local hp   -- 93
  · j2_local hp   -- 94
  · j2_local hp   -- 95
  · exact h.link0Step hf k v (Or.inr (Or.inl hp))   -- 96
  · j2_local hp   -- 97
  · by_cases hc : (s.cpu k).l "eh" = 0   -- 98
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 99
  · exact h.headStep hf k v (Or.inr (Or.inl hp))   -- 100
  · j2_local hp   -- 101
  · j2_local hp   -- 102
  · j2_local hp   -- 103
  · exact h.tailLinkStep hf k v (Or.inr (Or.inl hp))   -- 104
  · exact h.tailStep k v (Or.inr (Or.inl hp))   -- 105
  · j2_local hp   -- 106
  · j2_local hp   -- 107
  · j2_local hp   -- 108
  · exact h.serveStep k v (Or.inr (Or.inl hp))   -- 109
  · j2_local hp   -- 110
  · omega

set_option maxHeartbeats 4000000 in
/-- The pick. -/
theorem JQ_step_P {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (v : Nat)
    (hr : 130 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 158) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 130 .. 159 with hp
  · omega
  · exact h.takeStep k v (Or.inr (Or.inr (Or.inr (hp))))   -- 130
  · j2_local hp   -- 131
  · by_cases hc : (s.cpu k).l "ps" = (s.cpu k).l "pk"   -- 132
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 133
  · j2_local hp   -- 134
  · j2_local hp   -- 135
  · j2_local hp   -- 136
  · j2_local hp   -- 137
  · by_cases hc : (s.cpu k).l "pp" < 4   -- 138
    · by_cases hw : (s.cpu k).l "pp" < (s.cpu k).l "lw" + 1
      · j2_branch2 hp hc hw
      · j2_branch2 hp hc hw
    · j2_branch hp hc
  · j2_local hp   -- 139
  · j2_local hp   -- 140
  · by_cases hc : (s.cpu k).l "next" = 0   -- 141
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 142
  · j2_local hp   -- 143
  · j2_local hp   -- 144
  · j2_local hp   -- 145
  · j2_local hp   -- 146
  · by_cases hc : (s.cpu k).l "next" = 0   -- 147
    · j2_branch hp hc
    · obtain ⟨_, hf2, hf3, hf4, hf5⟩ :=
        (((h.cpu k).scan (by omega)).resolve_right (fun hz => by have := hz.1; omega)).resolve_left hc
      j2_branch hp hc
  · j2_local hp   -- 148
  · exact h.popStep k v hp   -- 149
  · by_cases hc : (s.cpu k).l "nx" = 0   -- 150
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 151
  · j2_local hp   -- 152
  · j2_local hp   -- 153
  · j2_local hp   -- 154
  · by_cases hc : (s.cpu k).l "next" = 0   -- 155
    · j2_branch hp hc
    · j2_branch hp hc
  · by_cases hc : s.g "state" ((s.cpu k).l "next") = 2   -- 156
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 157
  · exact h.serveStep k v (Or.inr (Or.inr (Or.inr (hp))))   -- 158
  · omega

set_option maxHeartbeats 4000000 in
/-- The yielder's enqueue. -/
theorem JQ_step_C {Q : Nat → List Nat} (h : JQ s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat)
    (hr : 207 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 236) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 207 .. 237 with hp
  · omega
  · j2_local hp   -- 207
  · by_cases hc : v < 4   -- 208
    · j2_branch hp hc
    · j2_branch hp hc
  · by_cases hc : v < 2   -- 209
    · j2_branch hp hc
    · j2_branch hp hc
  · by_cases hc : (s.cpu k).l "pin" = 1   -- 210
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 211
  · j2_local hp   -- 212
  · j2_local hp   -- 213
  · j2_local hp   -- 214
  · exact h.takeStep k v (Or.inr (Or.inr (Or.inl hp)))   -- 215
  · j2_local hp   -- 216
  · by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"   -- 217
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 218
  · j2_local hp   -- 219
  · j2_local hp   -- 220
  · j2_local hp   -- 221
  · exact h.link0Step hf k v (Or.inr (Or.inr (hp)))   -- 222
  · j2_local hp   -- 223
  · by_cases hc : (s.cpu k).l "eh" = 0   -- 224
    · j2_branch hp hc
    · j2_branch hp hc
  · j2_local hp   -- 225
  · exact h.headStep hf k v (Or.inr (Or.inr (hp)))   -- 226
  · j2_local hp   -- 227
  · j2_local hp   -- 228
  · j2_local hp   -- 229
  · exact h.tailLinkStep hf k v (Or.inr (Or.inr (hp)))   -- 230
  · exact h.tailStep k v (Or.inr (Or.inr (hp)))   -- 231
  · j2_local hp   -- 232
  · j2_local hp   -- 233
  · j2_local hp   -- 234
  · exact h.serveStep k v (Or.inr (Or.inr (Or.inl hp)))   -- 235
  · j2_local hp   -- 236
  · omega

set_option maxHeartbeats 4000000 in
/-- Outside the enqueues and the pick: the loop's own code and the wake list's. -/
theorem JQ_step_o1 {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (v : Nat)
    (hr : 0 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 31) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 0 .. 32 with hp
  · omega
  · j2_out hp   -- 0
  · j2_out hp   -- 1
  · j2_out hp   -- 2
  · j2_out hp   -- 3
  · j2_out hp   -- 4
  · j2_out hp   -- 5
  · j2_out hp   -- 6
  · j2_out hp   -- 7
  · j2_out hp   -- 8
  · by_cases hc : (s.cpu k).l "op" = 1   -- 9
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 10
  · by_cases hc : (s.cpu k).l "self" = (s.cpu k).l "idl"   -- 11
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 12
  · j2_out hp   -- 13
  · j2_out hp   -- 14
  · j2_out hp   -- 15
  · j2_out hp   -- 16
  · j2_out hp   -- 17
  · j2_out hp   -- 18
  · j2_out hp   -- 19
  · j2_out hp   -- 20
  · j2_out hp   -- 21
  · by_cases hc : (s.cpu k).l "more" = 1   -- 22
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 23
  · j2_out hp   -- 24
  · by_cases hc : s.g "state" ((s.cpu k).l "t") = 0   -- 25
    · j2_outb hp hc
    · j2_outb hp hc
  · by_cases hc : (s.cpu k).l "old" = 0   -- 26
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 27
  · exact h.ctxinitStep k v hp   -- 28
  · j2_out hp   -- 29
  · j2_out hp   -- 30
  · by_cases hc : (s.cpu k).l "kind" = 0   -- 31
    · j2_outb hp hc
    · j2_outb hp hc
  · omega

set_option maxHeartbeats 4000000 in
theorem JQ_step_o2 {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (v : Nat)
    (hr : 62 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 80) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 62 .. 81 with hp
  · omega
  · j2_out hp   -- 62
  · j2_out hp   -- 63
  · j2_out hp   -- 64
  · j2_out hp   -- 65
  · j2_out hp   -- 66
  · j2_out hp   -- 67
  · j2_out hp   -- 68
  · j2_out hp   -- 69
  · j2_out hp   -- 70
  · by_cases hc : (s.cpu k).l "wr" = 0   -- 71
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 72
  · j2_out hp   -- 73
  · j2_out hp   -- 74
  · j2_out hp   -- 75
  · by_cases hc : (s.cpu k).l "wc" = 0   -- 76
    · j2_outb hp hc
    · by_cases hb : (s.cpu k).l "wi" < 2
      · j2_outb2 hp hc hb
      · j2_outb2 hp hc hb
  · j2_out hp   -- 77
  · by_cases hc : (s.cpu k).l "wn" = 65   -- 78
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 79
  · j2_out hp   -- 80
  · omega

set_option maxHeartbeats 4000000 in
theorem JQ_step_o3 {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (v : Nat)
    (hr : 111 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 129) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 111 .. 130 with hp
  · omega
  · j2_out hp   -- 111
  · j2_out hp   -- 112
  · j2_out hp   -- 113
  · j2_out hp   -- 114
  · by_cases hc : (s.cpu k).l "wc" = 0   -- 115
    · by_cases hb : (s.cpu k).l "wr" = 0
      · j2_outb2 hp hc hb
      · j2_outb2 hp hc hb
    · by_cases hb : (s.cpu k).l "wr" = 0
      · j2_outb2 hp hc hb
      · j2_outb2 hp hc hb
  · j2_out hp   -- 116
  · j2_out hp   -- 117
  · j2_out hp   -- 118
  · j2_out hp   -- 119
  · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- 120
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 121
  · j2_out hp   -- 122
  · j2_out hp   -- 123
  · j2_out hp   -- 124
  · j2_out hp   -- 125
  · j2_out hp   -- 126
  · by_cases hc : (s.cpu k).l "rnd" < (s.cpu k).l "lim"   -- 127
    · j2_outb hp hc
    · j2_outb hp hc
  · by_cases hc : (s.cpu k).l "next" = 0   -- 128
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 129
  · omega

set_option maxHeartbeats 4000000 in
theorem JQ_step_o4 {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (v : Nat)
    (hr : 159 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 206) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 159 .. 207 with hp
  · omega
  · j2_out hp   -- 159
  · j2_out hp   -- 160
  · j2_out hp   -- 161
  · by_cases hc : (s.cpu k).l "rnd" = 1   -- 162
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 163
  · j2_out hp   -- 164
  · j2_out hp   -- 165
  · j2_out hp   -- 166
  · j2_out hp   -- 167
  · by_cases hc : (s.cpu k).l "next" = 0   -- 168
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 169
  · by_cases hc : (s.cpu k).l "cur" = (s.cpu k).l "idl"   -- 170
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 171
  · j2_out hp   -- 172
  · by_cases hc : (s.cpu k).l "st" = 1   -- 173
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 174
  · j2_out hp   -- 175
  · by_cases hc : (s.cpu k).l "keep" = 1   -- 176
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 177
  · j2_out hp   -- 178
  · j2_out hp   -- 179
  · j2_out hp   -- 180
  · j2_out hp   -- 181
  · j2_out hp   -- 182
  · j2_out hp   -- 183
  · j2_out hp   -- 184
  · j2_out hp   -- 185
  · by_cases hc : (s.cpu k).l "dosw" = 1   -- 186
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 187
  · j2_out hp   -- 188
  · j2_out hp   -- 189
  · j2_out hp   -- 190
  · j2_out hp   -- 191
  · exact h.switchStep k v hp   -- 192
  · by_cases hc : (s.cpu k).l "fresh" = 1   -- 193
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 194
  · j2_out hp   -- 195
  · j2_out hp   -- 196
  · j2_out hp   -- 197
  · j2_out hp   -- 198
  · j2_out hp   -- 199
  · j2_out hp   -- 200
  · j2_out hp   -- 201
  · by_cases hc : (s.cpu k).l "p" = (s.cpu k).l "idl"   -- 202
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 203
  · j2_out hp   -- 204
  · by_cases hc : (s.cpu k).l "pst" = 1   -- 205
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 206
  · omega

set_option maxHeartbeats 4000000 in
theorem JQ_step_o5 {Q : Nat → List Nat} (h : JQ s Q) (k : Fin n) (v : Nat)
    (hr : 237 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 248) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  pc_cases (s.cpu k).pc : 237 .. 249 with hp
  · omega
  · j2_out hp   -- 237
  · j2_out hp   -- 238
  · j2_out hp   -- 239
  · j2_out hp   -- 240
  · j2_out hp   -- 241
  · by_cases hc : (s.cpu k).l "lk" = 0   -- 242
    · j2_outb hp hc
    · j2_outb hp hc
  · j2_out hp   -- 243
  · j2_out hp   -- 244
  · j2_out hp   -- 245
  · j2_out hp   -- 246
  · j2_out hp   -- 247
  · j2_out hp   -- 248
  · omega

/-- Every step keeps the queue invariant, given callers that enqueue
only what is on no queue; `Qrel` says what the step did to the
witness. -/
theorem JQ_step {Q : Nat → List Nat} (h : JQ s Q) (hf : Fresh s Q) (k : Fin n) (v : Nat) :
    ∃ Q', JQ (step prog s k v) Q' ∧ Qrel s k Q Q' := by
  by_cases h1 : (s.cpu k).pc ≤ 31
  · exact JQ_step_o1 h k v ⟨Nat.zero_le _, h1⟩
  by_cases h2 : (s.cpu k).pc ≤ 61
  · exact JQ_step_A h hf k v ⟨by omega, h2⟩
  by_cases h3 : (s.cpu k).pc ≤ 80
  · exact JQ_step_o2 h k v ⟨by omega, h3⟩
  by_cases h4 : (s.cpu k).pc ≤ 110
  · exact JQ_step_B h hf k v ⟨by omega, h4⟩
  by_cases h5 : (s.cpu k).pc ≤ 129
  · exact JQ_step_o3 h k v ⟨by omega, h5⟩
  by_cases h6 : (s.cpu k).pc ≤ 158
  · exact JQ_step_P h k v ⟨by omega, h6⟩
  by_cases h7 : (s.cpu k).pc ≤ 206
  · exact JQ_step_o4 h k v ⟨by omega, h7⟩
  by_cases h8 : (s.cpu k).pc ≤ 236
  · exact JQ_step_C h hf k v ⟨by omega, h8⟩
  by_cases h9 : (s.cpu k).pc ≤ 248
  · exact JQ_step_o5 h k v ⟨by omega, h9⟩
  have hnone : prog[(s.cpu k).pc]? = none := by
    apply List.getElem?_eq_none; rw [prog_length]; omega
  refine ⟨Q, by simp only [step, hnone]; exact h, ?_⟩
  unfold Qrel
  split
  · omega
  · split
    · omega
    · rfl

/-- The invariant holds initially, of the empty FIFOs. -/
theorem JQ_init : JQ (init n) (fun _ => []) where
  lock := ⟨fun _ => Nat.le_refl _, fun c => LockCpu.of_out (by simp [init, jreg]),
    fun c c' _ hc => by simp [init, holding] at hc⟩
  qs := ⟨fun _ => .nil, fun _ => List.nodup_nil, fun _ _ _ hm => by simp at hm,
    fun _ _ hl => by simp at hl⟩
  cpu := fun c => QC.of_out (by simp [init, jreg])
  off := fun _ _ _ _ => by simp
  one := fun c c' τ hc => by simp [init, popped] at hc
  ctx := fun t => by simp [init, jreg]

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole3.JQ_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms JQ_step
/-- info: 'Scheduler.Whole3.JQ_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms JQ_init

end Scheduler.Whole3
