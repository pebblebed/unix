-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_tso_prog

/-!
# threads/life2_tso_thm.lean

threads/life2_thm.lean's and threads/life2_queue.lean's theorems, of
threads/life2_tso_prog.lean's program: life2.lean's with the two
stores of `reaping` made at once and thread_exit's first read of
`zombies` a read of any value. Sequential consistency; they are what
threads/life2_tso.lean reads of the drained view of an x86-TSO run
of life2.lean's own program.

The statements are life2_thm.lean's word for word, with `prog` this
namespace's, and so are the proofs: each is a reading of the three
invariants (`inv_reach`) and of the scheduler beneath (`sch2`,
`rel_reach`), which threads/life2_tso_prog.lean proves of this
program. The text below the header is copied from those two modules
(PLAN.md, S4's grain (6), says how); a change to a statement there
is to be made here.

* The lifetime theorems: `recycle_published`, `recycle_unlisted`,
  `zombie_states`, `exit_marks_running`, `wake_not_zombie`,
  `arrival_holds`.
* The token's: `hand_exclusive`, `firm_blocked`, `unborn_blocked`,
  `cache_ok`, `enrolled_parked`, `exit_in_no_hand`, `exit_armed`.
* The queues': `queued_not_blocked`, `recycle_unqueued`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life2.P2
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)
open Threads.Life (readW readL gR holdK detK seenK nx)

variable {n : Nat} {s : Sys n}

/-! ## The token's theorems and the lifetime theorems -/

/-- **A worker is in at most one CPU's hand.** -/
theorem hand_exclusive (hn : n ≤ NCPU) (h : Reach prog (init n) s) {τ : Nat} (hw : isWorker τ)
    {c c' : Fin n} (hc : firm (s.cpu c) τ ∨ tent (s.cpu c) τ)
    (hc' : firm (s.cpu c') τ ∨ tent (s.cpu c') τ) : c = c' := by
  obtain ⟨-, hT, -⟩ := inv_reach hn h
  obtain ⟨Lc, hTT⟩ := hT.glob
  exact (hTT.th τ hw).handU c c' (hc.imp (firm_key _ _).1 (tent_key _ _).1)
    (hc'.imp (firm_key _ _).1 (tent_key _ _).1)

/-- **A worker firmly in a CPU's hand is born, BLOCKED, not exited
and not enrolled**: nothing but its holder can move it. -/
theorem firm_blocked (hn : n ≤ NCPU) (h : Reach prog (init n) s) {τ : Nat} (hw : isWorker τ)
    {c : Fin n} (hc : firm (s.cpu c) τ) :
    s.g "born" τ ≠ 0 ∧ s.g "state" τ = BLOCKED ∧ s.g "dead" τ = 0 ∧ s.g "enr" τ = 0 := by
  obtain ⟨-, hT, -⟩ := inv_reach hn h
  obtain ⟨Lc, hTT⟩ := hT.glob
  have := (hTT.th τ hw).firmQ c ((firm_key _ _).1 hc)
  simp [quiet, gM, tW] at this
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩

/-- **A record never made is BLOCKED, not exited and not enrolled.** -/
theorem unborn_blocked (hn : n ≤ NCPU) (h : Reach prog (init n) s) {τ : Nat} (hw : isWorker τ)
    (hb : s.g "born" τ = 0) :
    s.g "state" τ = BLOCKED ∧ s.g "dead" τ = 0 ∧ s.g "enr" τ = 0 := by
  obtain ⟨-, hT, -⟩ := inv_reach hn h
  obtain ⟨Lc, hTT⟩ := hT.glob
  have := (hTT.th τ hw).unborn (by simpa [gM, tW] using hb)
  simp [quiet, gM, tW] at this
  exact ⟨this.1, this.2.1, this.2.2.1⟩

/-- **The thread cache.** The chain from its head has no repeat, and
each record on it is a worker's, born, BLOCKED, not exited, not
enrolled and in no CPU's hand. -/
theorem cache_ok (hn : n ≤ NCPU) (h : Reach prog (init n) s) {Lx : List Nat}
    (hc : Chain (nx s.g) (s.g "chead" 0) Lx) :
    Lx.Nodup ∧ ∀ τ, τ ∈ Lx → isWorker τ ∧ s.g "born" τ ≠ 0 ∧ s.g "state" τ = BLOCKED ∧
      s.g "dead" τ = 0 ∧ s.g "enr" τ = 0 ∧ ∀ c : Fin n, ¬ firm (s.cpu c) τ ∧ ¬ tent (s.cpu c) τ := by
  obtain ⟨-, hT, -⟩ := inv_reach hn h
  obtain ⟨Lc, hTT⟩ := hT.glob
  have e : nx (gM tW s.g) = nx s.g := by funext a b; simp [nx, gM, tW]
  have hch := hTT.chain
  rw [e] at hch
  simp only [gM, tW, beq_self_eq_true, Bool.or_true, Bool.true_or, ite_true] at hch
  have hf : ∀ a b b', nx s.g a b → nx s.g a b' → b = b' := fun a b b' h1 h2 => h1.symm.trans h2
  have hLx : Lc = Lx := Chain.unique hf hch hc
  subst hLx
  refine ⟨hTT.nodup, fun τ hτ => ?_⟩
  have hw := hTT.mem τ hτ
  have hx := hTT.th τ hw
  have hcd := hx.cached hτ
  simp [gM, tW] at hcd
  refine ⟨hw, hcd.1, hcd.2.1, hcd.2.2.1, hcd.2.2.2, fun c => ⟨fun hf' => ?_, fun ht => ?_⟩⟩
  · exact (hx.firmQ c ((firm_key _ _).1 hf')).2.2.2.2 hτ
  · exact (hx.park (Or.inr ⟨c, (tent_key _ _).1 ht⟩)).2.2.1 hτ

/-- **An enrolled worker has not exited and is BLOCKED or on its way
to be**: the thread of a CPU armed for a switch with SCHED_BLOCK
recorded, or switched from so and being published. The same of a
worker a waker holds tentatively. -/
theorem enrolled_parked (hn : n ≤ NCPU) (h : Reach prog (init n) s) {τ : Nat} (hw : isWorker τ)
    (he : s.g "enr" τ = 1 ∨ ∃ c : Fin n, tent (s.cpu c) τ) :
    s.g "born" τ ≠ 0 ∧ s.g "dead" τ = 0 ∧
      (s.g "state" τ = BLOCKED ∨ ∃ c : Fin n, onWay s.g (s.cpu c) τ ∨ publishing s.g (s.cpu c) τ) := by
  obtain ⟨-, hT, -⟩ := inv_reach hn h
  obtain ⟨Lc, hTT⟩ := hT.glob
  have hante : gM tW s.g "enr" τ = 1 ∨ ∃ c : Fin n, tentK (tkey (s.cpu c)) τ := by
    rcases he with he | ⟨c, hc⟩
    · exact Or.inl (by simpa [gM, tW] using he)
    · exact Or.inr ⟨c, (tent_key _ _).1 hc⟩
  obtain ⟨a, b, -, d⟩ := (hTT.th τ hw).park hante
  simp [gM, tW] at a b
  refine ⟨a, b, ?_⟩
  rcases d with d | d
  · exact Or.inl (by simpa [gM, tW, BLOCKED] using d)
  · exact Or.inr d

/-- **An exiting thread's CPU is armed**, from the loop's choice to
the switch: it takes the block arm and it switches. -/
theorem exit_armed (hn : n ≤ NCPU) (h : Reach prog (init n) s) (k : Fin n)
    (hp : 207 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 392) (hr : (s.cpu k).l "role" = 6)
    (hs : (s.cpu k).l "self" ≠ (s.cpu k).id + 1) : armed s.g (s.cpu k) := by
  obtain ⟨-, hT, -⟩ := inv_reach hn h
  refine (hT.cpu k).arm ?_ ⟨by simpa [keyG, tL] using hr, by simpa [keyG, tL] using hs⟩
  have hlt : (s.cpu k).pc < 449 := by omega
  show awOf (s.cpu k).pc ≠ 0
  unfold awOf
  repeat' split
  all_goals omega

/-- **The lifetime theorem.** A record is recycled only after the
thread's final switch-out is published, when it is enrolled on no
queue, owned by no CPU and in no CPU's hand, and by one CPU. -/
theorem recycle_published (hn : n ≤ NCPU) (h : Reach prog (init n) s) (k : Fin n)
    (hp : 38 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 42) :
    isWorker ((s.cpu k).l "rz") ∧
    s.g "dead" ((s.cpu k).l "rz") = 1 ∧
    s.g "state" ((s.cpu k).l "rz") = BLOCKED ∧
    s.g "enr" ((s.cpu k).l "rz") = 0 ∧
    (∀ c, ¬ own2 s.g (s.cpu c) ((s.cpu k).l "rz")) ∧
    (∀ c : Fin n, ¬ firm (s.cpu c) ((s.cpu k).l "rz") ∧ ¬ tent (s.cpu c) ((s.cpu k).l "rz")) ∧
    (∀ c : Fin n, (38 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 42) → c = k) := by
  obtain ⟨hL, hT, -⟩ := inv_reach hn h
  have hF := sch2 hn h
  unfold L2 at hL
  have hrp : ∀ c : Fin n, (38 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 42) → (key2 (s.cpu c)).k.rp = 25 := by
    intro c hc
    simpa [key2, kpc2, pcc] using rp2_free hc
  have hk := hL.priv k
  have hd := hk.detDead (hrp k hp)
  have hs := hk.seenB (Or.inr (by rw [hrp k hp]; omega))
  simp [key2, readL, gR, readW] at hd hs
  have hw := (hL.dead ((s.cpu k).l "rz") (by simpa [gR, readW] using hd)).1
  obtain ⟨Lc, hTT⟩ := hT.glob
  have hx := hTT.th _ hw
  have hen : s.g "enr" ((s.cpu k).l "rz") = 0 := by
    have h01 := hTT.enr01 ((s.cpu k).l "rz")
    simp [gM, tW] at h01
    have hne : s.g "enr" ((s.cpu k).l "rz") ≠ 1 := fun e => by
      have := (hx.park (Or.inl (by simpa [gM, tW] using e))).2.1
      simp [gM, tW] at this
      omega
    omega
  refine ⟨hw, hd, by simpa [BLOCKED] using hs, hen, fun c ho => ?_, fun c => ⟨fun hf => ?_, fun ht => ?_⟩,
    fun c hc => ?_⟩
  · have := hF.ownS c _ hw ho
    rw [hs] at this; simp [RUNNING] at this
  · have := (hx.firmQ c ((firm_key _ _).1 hf)).2.2.1
    simp [gM, tW] at this
    omega
  · have := (hx.park (Or.inr ⟨c, (tent_key _ _).1 ht⟩)).2.1
    simp [gM, tW] at this
    omega
  · exact hL.holdU c k (Or.inr (by rw [hrp c hc]; omega)) (Or.inr (by rw [hrp k hp]; omega))

/-- The record at thread_free is on neither zombie list and not on
the cache: whatever list the zombie head, `reaping` or the cache's
head begins, it is not on it. -/
theorem recycle_unlisted (hn : n ≤ NCPU) (h : Reach prog (init n) s) (k : Fin n)
    (hp : 38 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 42) {Lx : List Nat}
    (hc : Chain (nx s.g) (s.g "zombies" 0) Lx ∨ Chain (nx s.g) (s.g "reaping" 0) Lx ∨
      Chain (nx s.g) (s.g "chead" 0) Lx) :
    (s.cpu k).l "rz" ∉ Lx := by
  obtain ⟨hL, -, -⟩ := inv_reach hn h
  have hrec := recycle_published hn h k hp
  unfold L2 at hL
  obtain ⟨Lz, Lp, Lq, hl⟩ := hL.lists
  have hrpk : (key2 (s.cpu k)).k.rp = 25 := by
    simpa [key2, kpc2, pcc] using rp2_free hp
  have hdet := hl.det k hrpk
  have hrz : (key2 (s.cpu k)).l "rz" = (s.cpu k).l "rz" := by simp [key2, readL]
  rw [hrz] at hdet
  have e : nx (gR s.g) = nx s.g := by funext a b; simp [nx, gR, readW]
  have hf : ∀ a b b', nx s.g a b → nx s.g a b' → b = b' := fun a b b' h1 h2 => h1.symm.trans h2
  have hcz := hl.cz
  have hcp := hl.cp
  rw [e] at hcz hcp
  simp only [gR, readW, Bool.or_true, Bool.true_or, ite_true, beq_self_eq_true] at hcz hcp
  intro hm
  rcases hc with hc | hc | hc
  · have := Chain.unique hf hcz hc
    exact hdet (by rw [this]; simp [hm])
  · have := Chain.unique hf hcp hc
    exact hdet (by rw [this]; simp [hm])
  · have := ((cache_ok hn h hc).2 _ hm).2.2.2.1
    rw [hrec.2.1] at this
    cases this

/-- An exited thread, until it is recycled, is RUNNING and owned by a
CPU, or BLOCKED. -/
theorem zombie_states (hn : n ≤ NCPU) (h : Reach prog (init n) s) (τ : Nat)
    (hd : s.g "dead" τ = 1) :
    isWorker τ ∧
    ((s.g "state" τ = RUNNING ∧ ∃ c, own2 s.g (s.cpu c) τ) ∨ s.g "state" τ = BLOCKED) := by
  obtain ⟨hL, -, -⟩ := inv_reach hn h
  have hF := sch2 hn h
  unfold L2 at hL
  obtain ⟨hw, hcase⟩ := hL.dead τ (by simpa [gR, readW] using hd)
  refine ⟨hw, ?_⟩
  rcases hcase with ⟨c, hc, hs⟩ | ⟨c, hc, hp, -⟩ | hst
  · have hpc : 193 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 392 := by
      simp [key2, kpc2, pcc] at hc
      omega
    have hs' : (s.cpu c).l "self" = τ := by simpa [key2, readL] using hs
    have ho : own2 s.g (s.cpu c) τ := by
      refine Or.inl ?_
      have hne : ¬ (((s.cpu c).pc = 393 ∨ (s.cpu c).pc = 394) ∧ (s.cpu c).l "fresh" = 1) := by
        omega
      simp only [run2, hne, ite_false]
      exact hs'
    exact Or.inl ⟨hF.ownS c τ hw ho, c, ho⟩
  · have hpc := pub_pcs _ (hF.pcLt c) hc
    have ho : own2 s.g (s.cpu c) τ :=
      Or.inr (Or.inr ⟨by simpa [key2, gR, readW] using hp, by omega, by omega, by omega⟩)
    exact Or.inl ⟨hF.ownS c τ hw ho, c, ho⟩
  · exact Or.inr (by simpa [gR, readW, BLOCKED] using hst)

/-- thread_exit marks and pushes the thread that is running: from the
load of `current` to the end of the push, `xt` is the thread whose
context this CPU runs. -/
theorem exit_marks_running (hn : n ≤ NCPU) (h : Reach prog (init n) s) (k : Fin n)
    (hp : 192 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 200) : (s.cpu k).l "xt" = run2 (s.cpu k) := by
  obtain ⟨hL, -, -⟩ := inv_reach hn h
  unfold L2 at hL
  have hrp : rp2 (s.cpu k).pc = (s.cpu k).pc - 146 := rp2_push (by omega)
  have hx := (hL.priv k).xtSelf (by simp only [key2, kpc2, pcc, hrp]; omega)
  simp [key2, readL] at hx
  have hne : ¬ (((s.cpu k).pc = 393 ∨ (s.cpu k).pc = 394) ∧ (s.cpu k).l "fresh" = 1) := by omega
  simp only [run2, hne, ite_false]
  exact hx

/-- **The arrival is of the target in hand.** At the arrival's
compare-and-swap the thread is the target the work named, BLOCKED,
not exited and not enrolled: the compare-and-swap does not fail, and
no other instruction moves the thread before it. -/
theorem arrival_holds (hn : n ≤ NCPU) (h : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 225) :
    (s.cpu k).l "t" = (s.cpu k).l "tg" ∧ isWorker ((s.cpu k).l "t") ∧
      s.g "state" ((s.cpu k).l "t") = BLOCKED ∧ s.g "dead" ((s.cpu k).l "t") = 0 ∧
      s.g "enr" ((s.cpu k).l "t") = 0 := by
  obtain ⟨-, hT, -⟩ := inv_reach hn h
  have ht := (hT.cpu k).t225 (by simp [keyG, tcls, hp])
  have hv := (hT.cpu k).hv1 (by simp [keyG, tcls, hp])
  have hw := (hT.cpu k).tgW (Or.inr (Or.inr (by simp [keyG, tcls, hp]))) hv
  simp [keyG, tL] at ht hv hw
  have hwk : isWorker ((s.cpu k).l "t") := by rw [isWorker_iff, ht]; omega
  have hf : firm (s.cpu k) ((s.cpu k).l "t") :=
    Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (by omega)), hv, ht.symm⟩))
  have := firm_blocked hn h hwk hf
  exact ⟨ht, hwk, this.2.1, this.2.2.1, this.2.2.2⟩

/-- No arrival's compare-and-swap is aimed at an exited thread. -/
theorem wake_not_zombie (hn : n ≤ NCPU) (h : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 225) : s.g "dead" ((s.cpu k).l "t") = 0 :=
  (arrival_holds hn h k hp).2.2.2.1

/-- **The thread that begins its exit is in no hand**: no arrival is
aimed at it, no waker has it. -/
theorem exit_in_no_hand (hn : n ≤ NCPU) (h : Reach prog (init n) s) (k : Fin n)
    (hp : (s.cpu k).pc = 192) (c : Fin n) :
    ¬ firm (s.cpu c) ((s.cpu k).l "xt") ∧ ¬ tent (s.cpu c) ((s.cpu k).l "xt") := by
  obtain ⟨hL, hT, -⟩ := inv_reach hn h
  have hF := sch2 hn h
  have hpr := hL.priv k
  have hxs := hpr.xtSelf
  have hni := hpr.xNotIdle
  simp [key2, kpc2, pcc, rp2, readL, hp] at hxs hni
  obtain ⟨hrun, hown, hkind⟩ := self_run hF (k := k) (by omega) (by omega)
  have hwk : isWorker ((s.cpu k).l "xt") := by rw [hxs]; exact hkind.resolve_left hni
  rw [← hxs] at hrun hown
  obtain ⟨Lc, hTT⟩ := hT.glob
  have hx := hTT.th _ hwk
  have hs : gM tW s.g "state" ((s.cpu k).l "xt") ≠ 0 := by simp [gM, tW, hrun, RUNNING]
  have hnw : ∀ c : Fin n, ¬ (wayK (gM tW s.g) (tkey (s.cpu c)) ((s.cpu k).l "xt") ∨
      pubK (gM tW s.g) (tkey (s.cpu c)) ((s.cpu k).l "xt")) := by
    intro c hwp
    have hck := no_wp hF hwk hown c hwp
    rw [hck] at hwp
    simp [wayK, pubK, armedK, keyG, tcls, awOf, hp] at hwp
  have hU := (hx.awake hs hnw).1 c
  exact ⟨fun hf => hU (Or.inl ((firm_key _ _).1 hf)), fun ht => hU (Or.inr ((tent_key _ _).1 ht))⟩

/-! ## The queues -/

/-- **A thread on a run queue is not BLOCKED.** -/
theorem queued_not_blocked (hn : n ≤ NCPU) (h : Reach prog (init n) s) {i τ : Nat}
    {M : List Nat} (hc : Chain (Scheduler.Fifo.Nx s.g) (s.g "qhead" i) M) (hm : τ ∈ M) :
    isWorker τ ∧ s.g "state" τ ≠ BLOCKED := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  obtain ⟨b, hb, hE, -, Q, L, hJ, hW, hS, -, -⟩ := Scheduler.Whole3.rel_reach hn ha
  have hI := (Scheduler.Loop.bound_reach hn hb).1
  have hst : ∀ x, a.g "state" x = s.g "state" x := fun x => rel_word rm he (by decide) x
  have hca : Chain (Scheduler.Fifo.Nx a.g) (a.g "qhead" i) M := by
    have e : Scheduler.Fifo.Nx a.g = Scheduler.Fifo.Nx s.g := by
      funext x y
      simp only [Scheduler.Fifo.Nx, rel_word rm he (w := "qnext") (by decide) x]
    rw [e, rel_word rm he (w := "qhead") (by decide) i]
    exact hc
  obtain ⟨hw, hq⟩ := Scheduler.Whole3.queued_runnable hn ha i τ M hca hm
  refine ⟨hw, ?_⟩
  rcases hq with hr | ⟨k, het, hpc⟩
  · rw [← hst, hr]; decide
  · have hlt : (a.cpu k).pc < 249 := by omega
    have hphi := linked_phi _ hlt
    rw [← hst]
    rcases hpc with h1 | h1 | h1 | h1 | h1 | h1
    all_goals first
      | -- an arrival's enqueue: its thread is `t`, WAKING
        (have hb31 : (b.cpu k).pc = 31 := by rw [hE.pc k]; exact hphi.1 (by omega)
         have het' : (a.cpu k).l "et" = (a.cpu k).l "t" := (hJ.cpu k).etA (by omega)
         have hcr : Scheduler.Loop.creating (b.cpu k) τ :=
           ⟨by rw [hE.locNe k (by decide) (by decide), ← het', het], Or.inr (by omega)⟩
         rw [Scheduler.Whole3.state_of_abs hS (hI.crS k _ hcr) (by decide)]
         decide)
      | -- a drain's: its thread heads the drainer's chain, WAKING
        (have het' : (a.cpu k).l "et" = (a.cpu k).l "wc" := (hJ.cpu k).etB (by omega)
         have hnz : (a.cpu k).l "wc" ≠ 0 := (hW.cpu k).wcNZ (by omega)
         have hch := hW.chD k
         have hrg : (76 ≤ (a.cpu k).pc ∧ (a.cpu k).pc ≤ 108) ∨ (a.cpu k).pc = 113 := by omega
         have hroot : Scheduler.Whole3.droot (a.cpu k) = (a.cpu k).l "wc" := by
           have hr1 : ¬ ((a.cpu k).pc = 71 ∨ (a.cpu k).pc = 74) := by omega
           have hr2 : (a.cpu k).pc = 73 ∨ (75 ≤ (a.cpu k).pc ∧ (a.cpu k).pc ≤ 108) ∨
               (112 ≤ (a.cpu k).pc ∧ (a.cpu k).pc ≤ 114) := by omega
           simp only [Scheduler.Whole3.droot, hr1, hr2, ite_true, ite_false]
         rw [hroot] at hch
         have hmL : L.mem ((a.cpu k).l "wc") := Or.inr ⟨k, hch.head_mem hnz⟩
         have hwk := ((hS _).1 hmL).1
         rw [← het', het] at hwk
         rw [hwk]
         decide)
      | -- a yield's: its thread is the one switched from, RUNNING
        (have hb106 : (b.cpu k).pc = 106 := by rw [hE.pc k]; exact hphi.2 (by omega)
         have het' : (a.cpu k).l "et" = (a.cpu k).l "p" := (hJ.cpu k).etC (by omega)
         have hpl := (hI.cpu k).pLoc (by omega)
         have hpw := (hI.cpu k).prevWorker (by omega)
         rw [hE.locNe k (by decide) (by decide), ← het', het] at hpl
         rw [← hpl] at hpw
         have hown : Scheduler.Loop.owns b.g (b.cpu k) τ :=
           Or.inr (Or.inr ⟨hpl.symm, by omega, by omega, by omega⟩)
         rw [Scheduler.Whole3.state_of_abs hS (hI.ownS k τ hpw hown) (by decide)]
         decide)

/-- **The record thread_free resets is on no run queue.** -/
theorem recycle_unqueued (hn : n ≤ NCPU) (h : Reach prog (init n) s) (k : Fin n)
    (hp : 38 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 42) {i : Nat} {M : List Nat}
    (hc : Chain (Scheduler.Fifo.Nx s.g) (s.g "qhead" i) M) : (s.cpu k).l "rz" ∉ M := fun hm =>
  (queued_not_blocked hn h hc hm).2 (recycle_published hn h k hp).2.2.1

/-- info: 'Threads.Life2.P2.hand_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hand_exclusive
/-- info: 'Threads.Life2.P2.firm_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firm_blocked
/-- info: 'Threads.Life2.P2.unborn_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unborn_blocked
/-- info: 'Threads.Life2.P2.cache_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cache_ok
/-- info: 'Threads.Life2.P2.enrolled_parked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enrolled_parked
/-- info: 'Threads.Life2.P2.exit_armed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit_armed
/-- info: 'Threads.Life2.P2.recycle_published' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_published
/-- info: 'Threads.Life2.P2.recycle_unlisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_unlisted
/-- info: 'Threads.Life2.P2.zombie_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zombie_states
/-- info: 'Threads.Life2.P2.exit_marks_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit_marks_running
/-- info: 'Threads.Life2.P2.arrival_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arrival_holds
/-- info: 'Threads.Life2.P2.wake_not_zombie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_not_zombie
/-- info: 'Threads.Life2.P2.exit_in_no_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit_in_no_hand
/-- info: 'Threads.Life2.P2.queued_not_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queued_not_blocked
/-- info: 'Threads.Life2.P2.recycle_unqueued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_unqueued

end Threads.Life2.P2
