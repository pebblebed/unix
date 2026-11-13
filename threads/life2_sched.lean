-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_inv

/-!
# threads/life2_sched.lean

What the scheduler's invariants say of threads/life2.lean's program,
at this program's own pcs: the facts the token (threads/
life2_tok.lean) and the lifetime invariant's step theorem (threads/
life2_step*.lean) take from beneath.

threads/thread_life_inv.lean's `Sched` is this for thread_life.lean's
program, read off scheduler/loop.lean's invariant across one
abstraction. Here there are two: life2.lean's `rel_reach` onto
scheduler/whole2.lean's program, and scheduler/whole2_r.lean's
`rel_reach` from there onto loop.lean's. `Sch2` is the clauses, with
the roles (`run2`, `pk2`, `sw2`, `own2`) written at this program's
pcs, and `sch2` reads them of every reachable state. Three clauses
are of whole2.lean's own invariants and not loop.lean's: the thread
an enqueue is about to store RUNNABLE is WAKING at the arrival's and
the drain's store (`st220`, `st264`: the drain's thread is on its
drainer's chain) and RUNNING at the yield's (`st385`: it is the
thread switched from), so none of the three stores is to a BLOCKED
thread.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life2
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)

variable {n : Nat}

/-! ## The roles, at this program's pcs -/

/-- The thread whose context a CPU runs (loop.lean's `run`). -/
def run2 (c : Cpu) : Nat :=
  if (c.pc = 344 ∨ c.pc = 345) ∧ c.l "fresh" = 1 then c.l "t" else c.l "self"

/-- loop.lean's `picked`: chose `τ` and has not yet switched to it. -/
def pk2 (c : Cpu) (τ : Nat) : Prop :=
  c.l "next" = τ ∧ ((275 ≤ c.pc ∧ c.pc ≤ 288) ∨ (308 ≤ c.pc ∧ c.pc ≤ 343))

/-- loop.lean's `switched`: switched from `τ`, not yet published. -/
def sw2 (g : Store) (c : Cpu) (τ : Nat) : Prop :=
  g "prev" c.id = τ ∧ 344 ≤ c.pc ∧ c.pc ≤ 390 ∧ ¬ (386 ≤ c.pc ∧ c.pc ≤ 388)

/-- loop.lean's `owns`. -/
def own2 (g : Store) (c : Cpu) (τ : Nat) : Prop := run2 c = τ ∨ pk2 c τ ∨ sw2 g c τ

/-- The scheduler's facts, of a state of this program. -/
structure Sch2 (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  small : n ≤ NCPU
  pcLt : ∀ c, (s.cpu c).pc < 400
  me : ∀ c, ((1 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 343) ∨ 349 ≤ (s.cpu c).pc) →
    (s.cpu c).l "me" = (s.cpu c).id
  initSelf : ∀ c, (2 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 5) → (s.cpu c).l "self" = (s.cpu c).id + 1
  runState : ∀ c, 4 ≤ (s.cpu c).pc → s.g "state" (run2 (s.cpu c)) = RUNNING
  runKind : ∀ c, 2 ≤ (s.cpu c).pc →
    (run2 (s.cpu c) = (s.cpu c).id + 1 ∨ isWorker (run2 (s.cpu c)))
  curRun : ∀ c, (5 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 343) →
    s.g "current" (s.cpu c).id = run2 (s.cpu c)
  idleSlot : ∀ c, 6 ≤ (s.cpu c).pc → s.g "idle" (s.cpu c).id = (s.cpu c).id + 1
  prevSlot : ∀ c, (339 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 343) →
    s.g "prev" (s.cpu c).id = (s.cpu c).l "cur"
  curLocal : ∀ c, (181 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 343) →
    (s.cpu c).l "cur" = run2 (s.cpu c)
  idlA : ∀ c, (182 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 343) →
    (s.cpu c).l "idl" = s.g "idle" (s.cpu c).id
  pLoc : ∀ c, (350 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 398) →
    (s.cpu c).l "p" = s.g "prev" (s.cpu c).id
  pstLoc : ∀ c, (351 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 398) →
    (s.cpu c).l "pst" = s.g "prevst" (s.cpu c).id
  idlB : ∀ c, (353 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 398) →
    (s.cpu c).l "idl" = s.g "idle" (s.cpu c).id
  prevWorker : ∀ c, (356 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 396) →
    isWorker (s.g "prev" (s.cpu c).id)
  ownS : ∀ c τ, isWorker τ → own2 s.g (s.cpu c) τ → s.g "state" τ = RUNNING
  ownU : ∀ c c' τ, isWorker τ → own2 s.g (s.cpu c) τ → own2 s.g (s.cpu c') τ → c = c'
  /-- The arrival's RUNNABLE store is to a WAKING thread. -/
  st220 : ∀ c, (s.cpu c).pc = 220 → s.g "state" ((s.cpu c).l "et") = WAKING
  /-- The drain's, too: its thread is on the drainer's chain. -/
  st264 : ∀ c, (s.cpu c).pc = 264 → s.g "state" ((s.cpu c).l "et") = WAKING
  /-- The yield's is to the thread switched from, RUNNING. -/
  st385 : ∀ c, (s.cpu c).pc = 385 → s.g "state" ((s.cpu c).l "et") = RUNNING
  /-- The context a switch resumes begins at the entry. -/
  swEntry : ∀ c, (s.cpu c).pc = 343 →
    (s.cpu c).l "next" ≠ (s.cpu c).l "cur" ∧ (s.ctx ((s.cpu c).l "next")).pc = 344

/-! ## The pc map, by evaluation -/

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2048 in
theorem lpc_a : ∀ p, p < 400 →
    (2 ≤ p → 2 ≤ lpc p) ∧ (4 ≤ p → 4 ≤ lpc p) ∧ (6 ≤ p → 6 ≤ lpc p) ∧
    ((lpc p = 91 ∨ lpc p = 92) ↔ (p = 344 ∨ p = 345)) ∧
    (((1 ≤ p ∧ p ≤ 343) ∨ 349 ≤ p) → (1 ≤ lpc p ∧ lpc p ≤ 90) ∨ 96 ≤ lpc p) ∧
    ((2 ≤ p ∧ p ≤ 5) → 2 ≤ lpc p ∧ lpc p ≤ 5) ∧
    ((5 ≤ p ∧ p ≤ 343) → 5 ≤ lpc p ∧ lpc p ≤ 90) ∧
    ((181 ≤ p ∧ p ≤ 343) → 20 ≤ lpc p ∧ lpc p ≤ 90) ∧
    ((182 ≤ p ∧ p ≤ 343) → 21 ≤ lpc p ∧ lpc p ≤ 90) ∧
    ((339 ≤ p ∧ p ≤ 343) → 86 ≤ lpc p ∧ lpc p ≤ 90) := by decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2048 in
theorem lpc_b : ∀ p, p < 400 →
    ((350 ≤ p ∧ p ≤ 398) → 97 ≤ lpc p ∧ lpc p ≤ 117) ∧
    ((351 ≤ p ∧ p ≤ 398) → 98 ≤ lpc p ∧ lpc p ≤ 117) ∧
    ((353 ≤ p ∧ p ≤ 398) → 100 ≤ lpc p ∧ lpc p ≤ 117) ∧
    ((356 ≤ p ∧ p ≤ 396) → 103 ≤ lpc p ∧ lpc p ≤ 115) ∧
    (((275 ≤ p ∧ p ≤ 288) ∨ (308 ≤ p ∧ p ≤ 343)) →
      41 ≤ lpc p ∧ lpc p ≤ 90 ∧ ¬ Scheduler.Whole2.inScan (phi p)) ∧
    ((344 ≤ p ∧ p ≤ 390 ∧ ¬ (386 ≤ p ∧ p ≤ 388)) → 91 ≤ lpc p ∧ lpc p ≤ 109 ∧ lpc p ≠ 107) ∧
    (p = 220 → lpc p = 31) ∧ (p = 343 → lpc p = 90) := by decide +kernel

theorem lpc_big {p : Nat} (h : 400 ≤ p) : 118 < lpc p := by
  have h1 : phi p = p - 161 := by
    unfold phi; split
    · omega
    · split <;> omega
  unfold lpc
  rw [h1, Scheduler.Whole2.phi_big (by omega)]
  omega

/-! ## Reading the two relations -/

/-- A state of this program against the state of loop.lean's program
beneath it. -/
structure Br (c b : Sys n) : Prop where
  pc : ∀ k, (b.cpu k).pc = lpc (c.cpu k).pc
  id : ∀ k, (b.cpu k).id = (c.cpu k).id
  loc : ∀ k x, Scheduler.Whole2.rm.keepL x = true → rm.keepL x = true → x ≠ "next" →
    (b.cpu k).l x = (c.cpu k).l x
  nxt : ∀ k, ¬ Scheduler.Whole2.inScan (phi (c.cpu k).pc) →
    (b.cpu k).l "next" = (c.cpu k).l "next"
  word : ∀ w i, Scheduler.Whole2.rm.keepW w = true → rm.keepW w = true → b.g w i = c.g w i
  st : ∀ τ x, b.g "state" τ = x → x ≠ RUNNABLE → c.g "state" τ = x

theorem br_of {c a b : Sys n} {L : Scheduler.Whole2.Lists n} (he : rm.absS c = rm.projS a)
    (hE : Scheduler.Whole2.E a b) (hS : Scheduler.Whole2.S a b L) : Br c b where
  pc := fun k => by rw [hE.pc k, rel_pc rm he k]; rfl
  id := fun k => by rw [hE.id k, rel_id rm he k]
  loc := fun k x h1 h2 hne => by rw [hE.locNe k h1 hne, rel_local rm he k h2]
  nxt := fun k hs => by
    have hs' : ¬ Scheduler.Whole2.inScan (a.cpu k).pc := by rw [rel_pc rm he k]; exact hs
    rw [hE.locOut k hs' (by decide), rel_local rm he k (by decide)]
  word := fun w i h1 h2 => by rw [hE.word h1 i, rel_word rm he h2 i]
  st := fun τ x h hx => by
    rw [← rel_word rm he (w := "state") (by decide) τ]
    exact Scheduler.Whole2.state_of_abs hS h hx

theorem run2_br {c b : Sys n} (hB : Br c b) (k : Fin n) (hlt : (c.cpu k).pc < 400) :
    Scheduler.Loop.run (b.cpu k) = run2 (c.cpu k) := by
  have hpc := (lpc_a _ hlt).2.2.2.1
  rw [← hB.pc k] at hpc
  unfold Scheduler.Loop.run run2
  simp only [hpc, hB.loc k "fresh" (by decide) (by decide) (by decide),
    hB.loc k "t" (by decide) (by decide) (by decide),
    hB.loc k "self" (by decide) (by decide) (by decide)]

theorem own2_br {c b : Sys n} (hB : Br c b) (k : Fin n) (hlt : (c.cpu k).pc < 400) {τ : Nat}
    (h : own2 c.g (c.cpu k) τ) : Scheduler.Loop.owns b.g (b.cpu k) τ := by
  rcases h with h | ⟨hn, hp⟩ | ⟨hv, hp⟩
  · exact Or.inl ((run2_br hB k hlt).trans h)
  · obtain ⟨h1, h2, h3⟩ := (lpc_b _ hlt).2.2.2.2.1 hp
    exact Or.inr (Or.inl (Or.inr ⟨(hB.nxt k h3).trans hn, by rw [hB.pc k]; exact h1,
      by rw [hB.pc k]; exact h2⟩))
  · obtain ⟨h1, h2, h3⟩ := (lpc_b _ hlt).2.2.2.2.2.1 hp
    refine Or.inr (Or.inr ⟨?_, by rw [hB.pc k]; exact h1, by rw [hB.pc k]; exact h2,
      by rw [hB.pc k]; exact h3⟩)
    rw [hB.id k, hB.word "prev" _ (by decide) (by decide)]; exact hv

/-! ## The facts -/

/-- **The scheduler beneath, at this program's pcs.** -/
theorem sch2 (hn : n ≤ NCPU) {c : Sys n} (h : Reach prog (init n) c) : Sch2 c := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  obtain ⟨b, hb, hE, -, Q, L, hJ, hW, hS, -, -⟩ := Scheduler.Whole2.rel_reach hn ha
  have hI := (Scheduler.Loop.bound_reach hn hb).1
  have hB : Br c b := br_of he hE hS
  have hlt : ∀ k, (c.cpu k).pc < 400 := fun k => by
    apply Classical.byContradiction
    intro hge
    have h1 := lpc_big (p := (c.cpu k).pc) (by omega)
    have h2 := (hI.cpu k).pcMax
    rw [hB.pc k] at h2
    omega
  have hrun : ∀ k, Scheduler.Loop.run (b.cpu k) = run2 (c.cpu k) := fun k => run2_br hB k (hlt k)
  have hid : ∀ k : Fin n, (c.cpu k).id = k.val := fun k => by rw [← hB.id k]; exact hI.ids k
  have hpa : ∀ k, (a.cpu k).pc = phi (c.cpu k).pc := fun k => rel_pc rm he k
  -- the thread switched from, at sched_finish's stores
  have hpLoc : ∀ k, (350 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 398) →
      (c.cpu k).l "p" = c.g "prev" (c.cpu k).id := fun k hp => by
    have := (hI.cpu k).pLoc (by rw [hB.pc k]; exact (lpc_b _ (hlt k)).1 hp)
    rwa [hB.loc k "p" (by decide) (by decide) (by decide), hB.id k,
      hB.word "prev" _ (by decide) (by decide)] at this
  have hownS : ∀ k τ, isWorker τ → own2 c.g (c.cpu k) τ → c.g "state" τ = RUNNING :=
    fun k τ hw ho => hB.st τ _ (hI.ownS k τ hw (own2_br hB k (hlt k) ho)) (by decide)
  refine
    { ids := hid, small := hn, pcLt := hlt, me := fun k hp => ?_, initSelf := fun k hp => ?_,
      runState := fun k hp => ?_, runKind := fun k hp => ?_, curRun := fun k hp => ?_,
      idleSlot := fun k hp => ?_, prevSlot := fun k hp => ?_, curLocal := fun k hp => ?_,
      idlA := fun k hp => ?_, pLoc := hpLoc, pstLoc := fun k hp => ?_, idlB := fun k hp => ?_,
      prevWorker := fun k hp => ?_, ownS := hownS, ownU := fun k k' τ hw h1 h2 => ?_,
      st220 := fun k hp => ?_, st264 := fun k hp => ?_, st385 := fun k hp => ?_,
      swEntry := fun k hp => ?_ }
  · have := (hI.cpu k).me (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.2.2.1 hp)
    rwa [hB.loc k "me" (by decide) (by decide) (by decide), hB.id k] at this
  · have := (hI.cpu k).initSelf (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.2.2.2.1 hp)
    rwa [hB.loc k "self" (by decide) (by decide) (by decide), hB.id k] at this
  · have := (hI.cpu k).runState (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.1 hp)
    rw [hrun k] at this
    exact hB.st _ _ this (by decide)
  · have := (hI.cpu k).runKind (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).1 hp)
    rwa [hrun k, hB.id k] at this
  · have := (hI.cpu k).curRun
      (Or.inl (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.2.2.2.2.1 hp))
    rwa [hrun k, hB.id k, hB.word "current" _ (by decide) (by decide)] at this
  · have := (hI.cpu k).idleSlot (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.1 hp)
    rwa [hB.id k, hB.word "idle" _ (by decide) (by decide)] at this
  · have := (hI.cpu k).prevSlot (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.2.2.2.2.2.2.2 hp)
    rwa [hB.loc k "cur" (by decide) (by decide) (by decide), hB.id k,
      hB.word "prev" _ (by decide) (by decide)] at this
  · have := (hI.cpu k).curLocal (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.2.2.2.2.2.1 hp)
    rwa [hB.loc k "cur" (by decide) (by decide) (by decide), hrun k] at this
  · have := (hI.cpu k).idlLoc2 (by rw [hB.pc k]; exact (lpc_a _ (hlt k)).2.2.2.2.2.2.2.2.1 hp)
    rwa [hB.loc k "idl" (by decide) (by decide) (by decide), hB.id k,
      hB.word "idle" _ (by decide) (by decide)] at this
  · have := (hI.cpu k).pstLoc (by rw [hB.pc k]; exact (lpc_b _ (hlt k)).2.1 hp)
    rwa [hB.loc k "pst" (by decide) (by decide) (by decide), hB.id k,
      hB.word "prevst" _ (by decide) (by decide)] at this
  · have := (hI.cpu k).idlLoc (by rw [hB.pc k]; exact (lpc_b _ (hlt k)).2.2.1 hp)
    rwa [hB.loc k "idl" (by decide) (by decide) (by decide), hB.id k,
      hB.word "idle" _ (by decide) (by decide)] at this
  · have := (hI.cpu k).prevWorker (by rw [hB.pc k]; exact (lpc_b _ (hlt k)).2.2.2.1 hp)
    rwa [hB.id k, hB.word "prev" _ (by decide) (by decide)] at this
  · exact hI.ownU k k' τ hw (own2_br hB k (hlt k) h1) (own2_br hB k' (hlt k') h2)
  · -- the arrival: its thread is `t`, WAKING since the compare-and-swap
    have hap : (a.cpu k).pc = 59 := by rw [hpa k, hp]; rfl
    have het : (a.cpu k).l "et" = (a.cpu k).l "t" := (hJ.cpu k).etA (by omega)
    rw [rel_local rm he k (by decide), rel_local rm he k (by decide)] at het
    have hcr : Scheduler.Loop.creating (b.cpu k) ((c.cpu k).l "t") :=
      ⟨hB.loc k "t" (by decide) (by decide) (by decide),
        Or.inr (by rw [hB.pc k, (lpc_b _ (hlt k)).2.2.2.2.2.2.1 hp]; omega)⟩
    rw [het]
    exact hB.st _ _ (hI.crS k _ hcr) (by decide)
  · -- the drain: its thread heads the drainer's chain
    have hap : (a.cpu k).pc = 103 := by rw [hpa k, hp]; rfl
    have het : (a.cpu k).l "et" = (a.cpu k).l "wc" := (hJ.cpu k).etB (by omega)
    have hnz : (a.cpu k).l "wc" ≠ 0 := (hW.cpu k).wcNZ (by omega)
    have hch := hW.chD k
    have hroot : Scheduler.Whole2.droot (a.cpu k) = (a.cpu k).l "wc" := by
      unfold Scheduler.Whole2.droot; simp [hap]
    rw [hroot] at hch
    have hm : L.mem ((a.cpu k).l "wc") := Or.inr ⟨k, hch.head_mem hnz⟩
    have hst := ((hS _).1 hm).1
    rw [← het, rel_local rm he k (by decide), rel_word rm he (by decide)] at hst
    exact hst
  · -- the yield: its thread is the one switched from
    have hap : (a.cpu k).pc = 224 := by rw [hpa k, hp]; rfl
    have het : (a.cpu k).l "et" = (a.cpu k).l "p" := (hJ.cpu k).etC (by omega)
    rw [rel_local rm he k (by decide), rel_local rm he k (by decide)] at het
    have hpl := hpLoc k (by omega)
    have hpw : isWorker (c.g "prev" (c.cpu k).id) := by
      have := (hI.cpu k).prevWorker (by rw [hB.pc k]; exact (lpc_b _ (hlt k)).2.2.2.1 (by omega))
      rwa [hB.id k, hB.word "prev" _ (by decide) (by decide)] at this
    rw [het, hpl]
    exact hownS k _ hpw (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩))
  · have hap : (a.cpu k).pc = 182 := by rw [hpa k, hp]; rfl
    have h1 := Scheduler.Whole2.resume_pc hn ha k hap
    rw [rel_local rm he k (by decide)] at h1
    have h2 : phi (c.ctx ((c.cpu k).l "next")).pc = (a.ctx ((c.cpu k).l "next")).pc :=
      congrArg Ctxt.pc (rel_ctx rm he _)
    have h3 : phi (c.ctx ((c.cpu k).l "next")).pc = 183 := h2.trans h1
    have hl90 : (b.cpu k).pc = 90 := by rw [hB.pc k]; exact (lpc_b _ (hlt k)).2.2.2.2.2.2.2 hp
    have hnz := (hI.cpu k).nextNZ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have hne := (hI.cpu k).nextNeCur ⟨by omega, by omega⟩
    have hns : ¬ Scheduler.Whole2.inScan (phi (c.cpu k).pc) := by
      rw [hp]; unfold Scheduler.Whole2.inScan; decide
    rw [hB.nxt k hns] at hnz hne
    rw [hB.loc k "cur" (by decide) (by decide) (by decide)] at hne
    refine ⟨fun e => ?_, ?_⟩
    · rcases hne with e0 | e1
      · exact hnz e0
      · exact e1 e
    · revert h3
      unfold phi
      split
      · intro h3; omega
      · split <;> intro h3 <;> omega

/-- info: 'Threads.Life2.sch2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sch2

end Threads.Life2
