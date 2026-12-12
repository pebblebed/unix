-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_r
import scheduler.whole4_tickets
import scheduler.whole3_thm

/-!
# scheduler/whole4_thm.lean

Where a thread is, of the loop the kernel runs (PLAN.md, G8p, Part
2): scheduler/whole3_thm.lean's statements for scheduler/whole4.lean's
program, each read across scheduler/whole4_r.lean's refinement. The
roles are named at this program's pcs, `phi`'s preimages of Whole3's
(`phi_roles`, a table); the queue's, the wake list's and the per-CPU
words are the same words on both sides, so the chains are the same
chains.

* The loop's five: `context_running`, `owner_unique`,
  `current_running`, `preempt_one_at_switch`, `idle_honest`.
* One statement per state a worker that is not BLOCKED or RUNNING can
  be in: `runnable_queued` and `queued_runnable`; `waking_held` and
  `listed_waking`.
* `queues_separate`, `lists_separate`; and `lock_exclusive`, which is
  of this program's own ticket invariant (scheduler/
  whole4_tickets.lean) and has no hypothesis on the number of CPUs.

With scheduler/runqueue3_thm.lean's statements of the queue itself
(a thread is on one level of one queue, at the level its base and
loans give) these are "Threads are conserved" of the running text:
a thread is RUNNING on one CPU, RUNNABLE on one FIFO, WAKING in one
hand or on one list, or BLOCKED.

Nothing here is proved again: every theorem is its Whole3 twin
applied to the abstract state `refines` gives.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

namespace Scheduler.Whole4
open Model Scheduler.Fifo
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat} {c : Sys n}

/-! ## The roles, at this program's pcs -/

/-- The thread whose context a CPU runs. -/
def runQ (c : Cpu) : Nat :=
  if (c.pc = 232 ∨ c.pc = 233) ∧ c.l "fresh" = 1 then c.l "t" else c.l "self"

/-- Chose `τ` and has not yet switched to it. -/
def pickedQ (c : Cpu) (τ : Nat) : Prop :=
  c.l "next" = τ ∧ ((163 ≤ c.pc ∧ c.pc ≤ 176) ∨ (196 ≤ c.pc ∧ c.pc ≤ 231))

/-- Switched away from `τ` and has not yet published it. -/
def switchedQ (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  g "prev" c.id = τ ∧ 232 ≤ c.pc ∧ c.pc ≤ 289 ∧ ¬ (285 ≤ c.pc ∧ c.pc ≤ 287)

/-- The three ways a CPU can own a RUNNING worker. -/
def ownsQ (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  runQ c = τ ∨ pickedQ c τ ∨ switchedQ g c τ

/-- An enqueue has linked `τ` and not yet stored its state. -/
def linked (c : Cpu) (τ : Nat) : Prop :=
  c.l "et" = τ ∧ (c.pc = 66 ∨ (70 ≤ c.pc ∧ c.pc ≤ 72) ∨ c.pc = 126 ∨ (130 ≤ c.pc ∧ c.pc ≤ 132) ∨
                  c.pc = 278 ∨ (282 ≤ c.pc ∧ c.pc ≤ 284))

/-- Won the wake's compare-and-swap for `τ` and has not yet stored
its state or exchanged it onto a list. -/
def wakingQ (c : Cpu) (τ : Nat) : Prop :=
  c.l "t" = τ ∧ ((c.pc = 26 ∧ c.l "old" = 0) ∨ (27 ≤ c.pc ∧ c.pc ≤ 72) ∨ (76 ≤ c.pc ∧ c.pc ≤ 78))

/-- Popped `τ` from a FIFO, not yet claimed. -/
def popped (c : Cpu) (τ : Nat) : Prop :=
  c.l "next" = τ ∧ τ ≠ 0 ∧ (189 ≤ c.pc ∧ c.pc ≤ 195)

/-- About to link `τ` to `b` on a wake list. -/
def linkTo (c : Cpu) (τ b : Nat) : Prop := (c.l "t" = τ ∧ c.pc = 79) ∧ c.l "wp" = b

/-- The root of a drainer's private chain. -/
def droot (c : Cpu) : Nat :=
  if c.pc = 84 ∨ c.pc = 87 then c.l "wr"
  else if c.pc = 86 ∨ (88 ≤ c.pc ∧ c.pc ≤ 132) ∨ (136 ≤ c.pc ∧ c.pc ≤ 138) then c.l "wc"
  else if 133 ≤ c.pc ∧ c.pc ≤ 135 then c.l "wn" else 0

/-- The successor on a wake chain: the link word, or, while it reads
PENDING, what its pusher is about to store. -/
def WSucc (s : Sys n) (a b : Nat) : Prop :=
  (s.g "wnext" a ≠ 65 ∧ s.g "wnext" a = b) ∨
  (s.g "wnext" a = 65 ∧ ∃ c, linkTo (s.cpu c) a b)

/-! ## The map at the roles' pcs -/

/-- Whole3's roles' pcs and this program's, through `phi`. -/
def PhiRoles (p : Nat) : Prop :=
    (phi p = 193 ↔ p = 232) ∧ (phi p = 194 ↔ p = 233) ∧ (phi p = 192 ↔ p = 231) ∧
    (phi p = 66 ↔ p = 79) ∧ (phi p = 26 ↔ p = 26) ∧
    (((124 ≤ phi p ∧ phi p ≤ 137) ∨ (157 ≤ phi p ∧ phi p ≤ 192)) ↔
      ((163 ≤ p ∧ p ≤ 176) ∨ (196 ≤ p ∧ p ≤ 231))) ∧
    ((193 ≤ phi p ∧ phi p ≤ 239 ∧ ¬ (235 ≤ phi p ∧ phi p ≤ 237)) ↔
      (232 ≤ p ∧ p ≤ 289 ∧ ¬ (285 ≤ p ∧ p ≤ 287))) ∧
    ((4 ≤ phi p ↔ 4 ≤ p) ∧ (6 ≤ phi p ↔ 6 ≤ p)) ∧
    ((150 ≤ phi p ∧ phi p ≤ 156) ↔ (189 ≤ p ∧ p ≤ 195)) ∧
    ((phi p = 52 ∨ (56 ≤ phi p ∧ phi p ≤ 59) ∨ phi p = 101 ∨ (105 ≤ phi p ∧ phi p ≤ 108) ∨
        phi p = 227 ∨ (231 ≤ phi p ∧ phi p ≤ 234)) ↔
      (p = 66 ∨ (70 ≤ p ∧ p ≤ 72) ∨ p = 126 ∨ (130 ≤ p ∧ p ≤ 132) ∨ p = 278 ∨
        (282 ≤ p ∧ p ≤ 284))) ∧
    (((27 ≤ phi p ∧ phi p ≤ 59) ∨ (63 ≤ phi p ∧ phi p ≤ 65)) ↔
      ((27 ≤ p ∧ p ≤ 72) ∨ (76 ≤ p ∧ p ≤ 78))) ∧
    ((phi p = 71 ∨ phi p = 74) ↔ (p = 84 ∨ p = 87)) ∧
    ((phi p = 73 ∨ (75 ≤ phi p ∧ phi p ≤ 108) ∨ (112 ≤ phi p ∧ phi p ≤ 114)) ↔
      (p = 86 ∨ (88 ≤ p ∧ p ≤ 132) ∨ (136 ≤ p ∧ p ≤ 138))) ∧
    ((109 ≤ phi p ∧ phi p ≤ 111) ↔ (133 ≤ p ∧ p ≤ 135))

set_option synthInstance.maxSize 4096 in
instance (p : Nat) : Decidable (PhiRoles p) := by unfold PhiRoles; infer_instance

set_option maxRecDepth 100000 in
private theorem phi_roles_tbl : ∀ p : Fin 299, PhiRoles p.val := by decide +kernel

theorem phi_roles (p : Nat) : PhiRoles p := by
  by_cases h : p < 299
  · exact phi_roles_tbl ⟨p, h⟩
  · have e : phi p = p - 50 := phi_big (by omega)
    unfold PhiRoles; rw [e]; omega

variable {a : Sys n}

theorem runQ_eq (he : rm.absS c = rm.projS a) (k : Fin n) :
    Whole3.runQ (a.cpu k) = runQ (c.cpu k) := by
  have hr := phi_roles (c.cpu k).pc
  unfold Whole3.runQ runQ
  rw [pc_eq he k, local_eq he k "fresh" (by decide), local_eq he k "t" (by decide),
    local_eq he k "self" (by decide)]
  simp only [hr.1, hr.2.1]

theorem owns_of (he : rm.absS c = rm.projS a) (k : Fin n) {τ : Nat}
    (h : ownsQ c.g (c.cpu k) τ) : Whole3.ownsQ a.g (a.cpu k) τ := by
  have hr := phi_roles (c.cpu k).pc
  rcases h with h | ⟨hn, hp⟩ | ⟨hv, hp⟩
  · exact Or.inl ((runQ_eq he k).trans h)
  · refine Or.inr (Or.inl ⟨by rw [local_eq he k "next" (by decide)]; exact hn, ?_⟩)
    rw [pc_eq he k]; exact hr.2.2.2.2.2.1.2 hp
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rw [word_eq he "prev" (by decide), rel_id rm he k]; exact hv
    · rw [pc_eq he k]; exact hr.2.2.2.2.2.2.1.2 hp

theorem linkTo_iff (he : rm.absS c = rm.projS a) (k : Fin n) (τ b : Nat) :
    Whole3.linkTo (a.cpu k) τ b ↔ linkTo (c.cpu k) τ b := by
  have hr := phi_roles (c.cpu k).pc
  unfold Whole3.linkTo Whole3.linking linkTo
  rw [pc_eq he k, local_eq he k "t" (by decide), local_eq he k "wp" (by decide)]
  simp only [hr.2.2.2.1]

theorem WSucc_eq (he : rm.absS c = rm.projS a) : Whole3.WSucc a = WSucc c := by
  funext x y
  unfold Whole3.WSucc WSucc
  rw [word_eq he "wnext" (by decide)]
  simp only [Whole3.PENDING, linkTo_iff he]

theorem droot_eq (he : rm.absS c = rm.projS a) (k : Fin n) :
    Whole3.droot (a.cpu k) = droot (c.cpu k) := by
  have hr := phi_roles (c.cpu k).pc
  unfold Whole3.droot droot
  rw [pc_eq he k, local_eq he k "wr" (by decide), local_eq he k "wc" (by decide),
    local_eq he k "wn" (by decide)]
  simp only [hr.2.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.2.2.2.2.2.2]

theorem Nx_eq (he : rm.absS c = rm.projS a) : Nx a.g = Nx c.g := by
  funext x y; unfold Nx; rw [word_eq he "qnext" (by decide)]

/-! ## The loop's theorems, of the running text -/

/-- A thread whose context is on a CPU (past init) is RUNNING. -/
theorem context_running (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hpc : 4 ≤ (c.cpu k).pc) : c.g "state" (runQ (c.cpu k)) = RUNNING := by
  obtain ⟨a, ha, he⟩ := refines h
  have := Whole3.context_running hn ha k (by
    rw [pc_eq he k]; exact (phi_roles _).2.2.2.2.2.2.2.1.1.2 hpc)
  rwa [runQ_eq he k, word_eq he "state" (by decide)] at this

/-- A RUNNING worker is owned by exactly one CPU. -/
theorem owner_unique (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k k' : Fin n)
    (τ : Nat) (hw : Scheduler.Loop.isWorker τ) (h1 : ownsQ c.g (c.cpu k) τ)
    (h2 : ownsQ c.g (c.cpu k') τ) : k = k' := by
  obtain ⟨a, ha, he⟩ := refines h
  exact Whole3.owner_unique hn ha k k' τ hw (owns_of he k h1) (owns_of he k' h2)

/-- A CPU whose `current` names a thread has that thread RUNNING. -/
theorem current_running (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hne : c.g "current" k.val ≠ 0) : c.g "state" (c.g "current" k.val) = RUNNING := by
  obtain ⟨a, ha, he⟩ := refines h
  have := Whole3.current_running hn ha k (by rw [word_eq he "current" (by decide)]; exact hne)
  rwa [word_eq he "current" (by decide), word_eq he "state" (by decide)] at this

/-- Preemption is off (count exactly 1) at the switch. -/
theorem preempt_one_at_switch (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c)
    (k : Fin n) (hpc : (c.cpu k).pc = 231) : c.g "pcount" k.val = 1 := by
  obtain ⟨a, ha, he⟩ := refines h
  have := Whole3.preempt_one_at_switch hn ha k (by rw [pc_eq he k, hpc]; rfl)
  rwa [word_eq he "pcount" (by decide)] at this

/-- A CPU's idle thread is RUNNING, on no FIFO and on no wake list. -/
theorem idle_honest (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hpc : 6 ≤ (c.cpu k).pc) :
    c.g "state" (k.val + 1) = RUNNING ∧
    (∀ i M, Chain (Nx c.g) (c.g "qhead" i) M → k.val + 1 ∉ M) ∧
    (∀ d M, Chain (WSucc c) (c.g "whead" d) M → k.val + 1 ∉ M) := by
  obtain ⟨a, ha, he⟩ := refines h
  have := Whole3.idle_honest hn ha k (by
    rw [pc_eq he k]; exact (phi_roles _).2.2.2.2.2.2.2.1.2.2 hpc)
  rwa [word_eq he "state" (by decide), Nx_eq he, word_eq he "qhead" (by decide), WSucc_eq he,
    word_eq he "whead" (by decide)] at this

/-! ## One statement per state -/

/-- A RUNNABLE worker is on a FIFO, or popped by a pick about to claim
it. -/
theorem runnable_queued (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (τ : Nat)
    (hw : Scheduler.Loop.isWorker τ) (hs : c.g "state" τ = RUNNABLE) :
    (∃ i M, Chain (Nx c.g) (c.g "qhead" i) M ∧ τ ∈ M) ∨ ∃ k, popped (c.cpu k) τ := by
  obtain ⟨a, ha, he⟩ := refines h
  have := Whole3.runnable_queued hn ha τ hw (by rw [word_eq he "state" (by decide)]; exact hs)
  rw [Nx_eq he, word_eq he "qhead" (by decide)] at this
  rcases this with hq | ⟨k, hn', hz, hp⟩
  · exact Or.inl hq
  · refine Or.inr ⟨k, by rw [← local_eq he k "next" (by decide)]; exact hn', hz, ?_⟩
    rw [pc_eq he k] at hp
    exact (phi_roles _).2.2.2.2.2.2.2.2.1.1 hp

/-- A thread on a FIFO is a worker, and RUNNABLE unless its enqueue
has linked it and not yet stored its state. -/
theorem queued_runnable (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (i τ : Nat)
    (M : List Nat) (hc : Chain (Nx c.g) (c.g "qhead" i) M) (hm : τ ∈ M) :
    Scheduler.Loop.isWorker τ ∧ (c.g "state" τ = RUNNABLE ∨ ∃ k, linked (c.cpu k) τ) := by
  obtain ⟨a, ha, he⟩ := refines h
  have := Whole3.queued_runnable hn ha i τ M (by
    rw [Nx_eq he, word_eq he "qhead" (by decide)]; exact hc) hm
  rw [word_eq he "state" (by decide)] at this
  refine ⟨this.1, ?_⟩
  rcases this.2 with hr | ⟨k, het, hp⟩
  · exact Or.inl hr
  · refine Or.inr ⟨k, by rw [← local_eq he k "et" (by decide)]; exact het, ?_⟩
    rw [pc_eq he k] at hp
    exact (phi_roles _).2.2.2.2.2.2.2.2.2.1.1 hp

/-- A WAKING worker is held by the CPU that won its compare-and-swap
and has not yet enqueued or pushed it, or is on a wake list or a
drainer's chain. -/
theorem waking_held (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (τ : Nat)
    (hw : Scheduler.Loop.isWorker τ) (hs : c.g "state" τ = WAKING) :
    (∃ k, wakingQ (c.cpu k) τ) ∨ (∃ d M, Chain (WSucc c) (c.g "whead" d) M ∧ τ ∈ M) ∨
    (∃ k M, Chain (WSucc c) (droot (c.cpu k)) M ∧ τ ∈ M) := by
  obtain ⟨a, ha, he⟩ := refines h
  have := Whole3.waking_held hn ha τ hw (by rw [word_eq he "state" (by decide)]; exact hs)
  rw [WSucc_eq he, word_eq he "whead" (by decide)] at this
  rcases this with ⟨k, ht, hp⟩ | hl | ⟨k, M, hc, hm⟩
  · refine Or.inl ⟨k, by rw [← local_eq he k "t" (by decide)]; exact ht, ?_⟩
    rw [pc_eq he k, local_eq he k "old" (by decide)] at hp
    rcases hp with ⟨h26, ho⟩ | hp
    · exact Or.inl ⟨(phi_roles _).2.2.2.2.1.1 h26, ho⟩
    · exact Or.inr ((phi_roles _).2.2.2.2.2.2.2.2.2.2.1.1 hp)
  · exact Or.inr (Or.inl hl)
  · exact Or.inr (Or.inr ⟨k, M, by rw [← droot_eq he k]; exact hc, hm⟩)

/-- A thread on a wake list or a drainer's chain is a WAKING worker. -/
theorem listed_waking (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (τ : Nat)
    (hl : (∃ d M, Chain (WSucc c) (c.g "whead" d) M ∧ τ ∈ M) ∨
          (∃ k M, Chain (WSucc c) (droot (c.cpu k)) M ∧ τ ∈ M)) :
    Scheduler.Loop.isWorker τ ∧ c.g "state" τ = WAKING := by
  obtain ⟨a, ha, he⟩ := refines h
  have := Whole3.listed_waking hn ha τ (by
    rw [WSucc_eq he, word_eq he "whead" (by decide)]
    rcases hl with hl | ⟨k, M, hc, hm⟩
    · exact Or.inl hl
    · exact Or.inr ⟨k, M, by rw [droot_eq he k]; exact hc, hm⟩)
  rwa [word_eq he "state" (by decide)] at this

/-- The FIFOs hold no thread twice. -/
theorem queues_separate (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (i i' : Nat)
    (M M' : List Nat) (hc : Chain (Nx c.g) (c.g "qhead" i) M)
    (hc' : Chain (Nx c.g) (c.g "qhead" i') M') :
    M.Nodup ∧ ∀ τ, τ ∈ M → τ ∈ M' → i = i' := by
  obtain ⟨a, ha, he⟩ := refines h
  exact Whole3.queues_separate hn ha i i' M M'
    (by rw [Nx_eq he, word_eq he "qhead" (by decide)]; exact hc)
    (by rw [Nx_eq he, word_eq he "qhead" (by decide)]; exact hc')

/-- The wake lists and the drainers' chains hold no thread twice. -/
theorem lists_separate (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (d d' : Nat)
    (k : Fin n) (M M' D : List Nat) (hc : Chain (WSucc c) (c.g "whead" d) M)
    (hc' : Chain (WSucc c) (c.g "whead" d') M') (hD : Chain (WSucc c) (droot (c.cpu k)) D) :
    M.Nodup ∧ (∀ τ, τ ∈ M → τ ∈ M' → d = d') ∧ ∀ τ, τ ∈ M → τ ∉ D := by
  obtain ⟨a, ha, he⟩ := refines h
  exact Whole3.lists_separate hn ha d d' k M M' D
    (by rw [WSucc_eq he, word_eq he "whead" (by decide)]; exact hc)
    (by rw [WSucc_eq he, word_eq he "whead" (by decide)]; exact hc')
    (by rw [WSucc_eq he, droot_eq he k]; exact hD)

/-- The queue's lock sections exclude each other: this program's own
ticket invariant, for any number of CPUs. -/
theorem lock_exclusive (h : Reach prog (init n) c) (k k' : Fin n)
    (hk : inSec (c.cpu k).pc) (hk' : inSec (c.cpu k').pc)
    (hq : lq (c.cpu k) = lq (c.cpu k')) : k = k' := by
  have t1 : inTenure (c.cpu k).pc := by unfold inSec at hk; unfold inTenure; omega
  have t2 : inTenure (c.cpu k').pc := by unfold inSec at hk'; unfold inTenure; omega
  have s1 := section_served h k hk
  have s2 := section_served h k' hk'
  exact holders_distinct h (holds_tenure.2 ⟨t1, rfl, rfl⟩)
    (holds_tenure.2 ⟨t2, hq.symm, by rw [s2, ← hq, ← s1]⟩)

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole4.owner_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_unique

end Scheduler.Whole4
