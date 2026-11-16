-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2_step

/-!
# threads/life2_thm.lean

The thread lifetime theorems of threads/life2.lean's program: the
scheduler's real program with a thread's making and its end in it.
They are threads/thread_life_thm.lean's five, of `Reach prog (init
n)`: no discipline is assumed of the run. thread_life_thm.lean's are
of the runs that keep `Allowed` (an arrival names no exited thread;
no thread begins its exit while an arrival is aimed at it), which
that program cannot keep by itself, its arrivals being free choices.
Here an arrival is of the target the work named, and the token
(threads/life2_tok.lean) says what a target is.

Three invariants are proved together (`inv_reach`): the lifetime
invariant `L2` (threads/life2_inv.lean; its step theorem threads/
life2_step.lean), the token `T` (threads/life2_tok.lean, threads/
life2_tok_step.lean) and the cache's lock `CL` (threads/
life2_cache.lean), with the scheduler's facts of each state from
beneath (threads/life2_sched.lean).

The lifetime theorems:

* `recycle_published`: at thread_free's reset (38..42) the record in
  hand has exited, its final switch-out is published (its state is
  BLOCKED), it is enrolled on no queue, no CPU owns it (runs its
  context, has claimed it, or switched from it and not yet published
  it), it is in no CPU's hand, so no arrival is or will be aimed at
  it, and this CPU is the only one at a thread_free.
* `recycle_unlisted`: it is on neither zombie list, nor on the cache,
  so no later pass frees it again.
* `zombie_states`: from its mark to its recycling an exited thread is
  RUNNING and owned, or BLOCKED: never RUNNABLE, never WAKING.
* `exit_marks_running`: the thread thread_exit marks and pushes is
  the thread running on the CPU.
* `wake_not_zombie`: the thread an arrival's compare-and-swap is aimed
  at has not exited; `arrival_holds`: it is the target the work named,
  BLOCKED, so the compare-and-swap does not fail.

The token's:

* `hand_exclusive`, `firm_blocked`, `unborn_blocked`, `cache_ok`,
  `enrolled_parked`: a worker in a hand is in one CPU's; firmly held,
  unborn or cached it is BLOCKED, not exited and not enrolled, and
  the cache's chain has no repeat and none of its records is in a
  hand; enrolled, it has not exited and is BLOCKED or on its way to
  be.
* `exit_in_no_hand`: the thread that begins its exit is in no hand.
* `exit_armed`: an exiting thread's CPU, from the loop's choice to
  the switch, is armed for a switch with SCHED_BLOCK recorded: it
  does not return to the work.

thread_life_thm.lean's `recycle_published` says also that the record
is on no run queue, of scheduler/loop.lean's membership word, which
this program does not have; of this program's real queues it is
threads/life2_queue.lean's `recycle_unqueued`.

What is not here. The enrolment `enr` stands for the queues a waker
pops (threads/life2.lean's docstring); the token is of that stand-in.
Sequential consistency; the x86-TSO forms, of the drained view, are
threads/life2_tso.lean's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Life2
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)
open Threads.Life (readW readL gR holdK detK seenK nx)

variable {n : Nat} {s : Sys n}

/-! ## The invariants, of every reachable state -/

/-- **The lifetime invariant, the token and the cache's lock hold of
every state the program reaches.** -/
theorem inv_reach (hn : n ≤ NCPU) (h : Reach prog (init n) s) : L2 s ∧ T s ∧ CL s := by
  induction h with
  | refl => exact ⟨L2_init, T_init, CL_init⟩
  | next k v hr ih =>
    obtain ⟨hL, hT, hC⟩ := ih
    have hF := sch2 hn hr
    exact ⟨L2_step hF hT hL, T_step hF hL hC hT, CL_step hF hC⟩

/-! ## The hands, of a CPU -/

/-- `τ` is firmly in the CPU's hand: the reaper's record from the
reset to the push's store of the head; thread_alloc's from the pop's
store of the head, or from the exchange that made it, to the target's
naming (not at 137, the answer at the cap, where `ct` is stale until
it is cleared); the arrival's target to its compare-and-swap; the
waker's thread once read BLOCKED. -/
def firm (c : Cpu) (τ : Nat) : Prop :=
  (((43 ≤ c.pc ∧ c.pc ≤ 52) ∨ (105 ≤ c.pc ∧ c.pc ≤ 136) ∨ (138 ≤ c.pc ∧ c.pc ≤ 147)) ∧
    c.l "ct" = τ) ∨
  (((c.pc = 118 ∧ c.l "ub" = 0) ∨ c.pc = 119) ∧ c.l "u" = τ) ∨
  (((148 ≤ c.pc ∧ c.pc ≤ 221) ∨ (c.pc = 222 ∧ c.l "more" = 1) ∨ (223 ≤ c.pc ∧ c.pc ≤ 225)) ∧
    c.l "hv" = 1 ∧ c.l "tg" = τ) ∨
  (((c.pc = 156 ∧ c.l "ws" = 0) ∨ c.pc = 157 ∨ c.pc = 158) ∧ c.l "wx" = τ)

/-- The waker has `τ`'s enrolment and has not read it BLOCKED. -/
def tent (c : Cpu) (τ : Nat) : Prop :=
  ((c.pc = 154 ∧ c.l "wo" = 1) ∨ c.pc = 155 ∨ (c.pc = 156 ∧ c.l "ws" ≠ 0) ∨ c.pc = 160) ∧
    c.l "wx" = τ

theorem firm_key (c : Cpu) (τ : Nat) : firm c τ ↔ firmK (tkey c) τ := by
  simp [firm, firmK, keyG, tcls, tL]

theorem tent_key (c : Cpu) (τ : Nat) : tent c τ ↔ tentK (tkey c) τ := by
  simp [tent, tentK, keyG, tcls, tL]

/-- The CPU runs `τ`, past its enrolment and armed for a switch with
SCHED_BLOCK recorded. -/
def onWay (g : Store) (c : Cpu) (τ : Nat) : Prop := wayK (gM tW g) (tkey c) τ

/-- The CPU switched from `τ` with SCHED_BLOCK recorded and has not
yet published it BLOCKED. -/
def publishing (g : Store) (c : Cpu) (τ : Nat) : Prop := pubK (gM tW g) (tkey c) τ

/-- The CPU is armed for a switch with SCHED_BLOCK recorded. -/
def armed (g : Store) (c : Cpu) : Prop := armedK (gM tW g) (tkey c)

theorem gM_tok (g : Store) :
    gM tW g "state" = g "state" ∧ gM tW g "born" = g "born" ∧ gM tW g "dead" = g "dead" ∧
      gM tW g "enr" = g "enr" ∧ gM tW g "chead" = g "chead" := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (funext i; simp [gM, tW])

/-! ## The token's theorems -/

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

/-! ## The lifetime theorems -/

theorem rp2_free {p : Nat} (h : 38 ≤ p ∧ p ≤ 42) : rp2 p = 25 := by
  unfold rp2
  repeat' split
  all_goals omega

theorem rp2_push {p : Nat} (h : 190 ≤ p ∧ p ≤ 200) : rp2 p = p - 146 := by
  unfold rp2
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

/-- The link of a thread on the zombie lists (PLAN.md, X12d): for a
thread whose pusher is at its link's store (pc 194), the head that
pusher exchanged out; for any other, the word `reap_next`. -/
def link (s : Sys n) (a b : Nat) : Prop :=
  (∃ c, (s.cpu c).pc = 194 ∧ (s.cpu c).l "xt" = a ∧ (s.cpu c).l "xold" = b) ∨
  ((∀ c, (s.cpu c).pc = 194 → (s.cpu c).l "xt" ≠ a) ∧ s.g "reap_next" a = b)

/-- It is the invariant's link. -/
theorem link_eq (s : Sys n) : Threads.Life.nxK (gR s.g) (fun c => key2 (s.cpu c)) = link s := by
  have hk : ∀ c : Fin n, Threads.Life.lkK (key2 (s.cpu c)) ↔ (s.cpu c).pc = 194 := by
    intro c
    simp only [Threads.Life.lkK, key2, kpc2, pcc]
    unfold rp2
    repeat' split
    all_goals omega
  funext a b
  simp only [Threads.Life.nxK, link, hk]
  simp [key2, readL, gR, readW]

/-- No two CPUs are storing one thread's link, so the link is a
function. -/
theorem link_fun (hF : Sch2 s) (hL : Threads.Life.LL (gR s.g) (fun c => key2 (s.cpu c))) (a b b' : Nat)
    (h1 : link s a b) (h2 : link s a b') : b = b' := by
  rw [← link_eq] at h1 h2
  exact Threads.Life.nxK_fun (fun c c' hc hc' e => Classical.byContradiction fun hne =>
    xt_inj hF hL c c' hne (by unfold Threads.Life.lkK at hc; omega)
      (by unfold Threads.Life.lkK at hc'; omega) (by simpa [key2, readL] using e)) a b b' h1 h2

/-- The record at thread_free is on neither zombie list and not on
the cache: whatever list the zombie head or `reaping` begins through
`link`, or the cache's head through the word, it is not on it. -/
theorem recycle_unlisted (hn : n ≤ NCPU) (h : Reach prog (init n) s) (k : Fin n)
    (hp : 38 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 42) {Lx : List Nat}
    (hc : Chain (link s) (s.g "zombies" 0) Lx ∨ Chain (link s) (s.g "reaping" 0) Lx ∨
      Chain (nx s.g) (s.g "chead" 0) Lx) :
    (s.cpu k).l "rz" ∉ Lx := by
  obtain ⟨hL, -, -⟩ := inv_reach hn h
  have hF := sch2 hn h
  have hrec := recycle_published hn h k hp
  unfold L2 at hL
  obtain ⟨Lz, Lp, Lq, hl⟩ := hL.lists
  have hrpk : (key2 (s.cpu k)).k.rp = 25 := by
    simpa [key2, kpc2, pcc] using rp2_free hp
  have hdet := hl.det k hrpk
  have hrz : (key2 (s.cpu k)).l "rz" = (s.cpu k).l "rz" := by simp [key2, readL]
  rw [hrz] at hdet
  have hf := link_fun hF hL
  have hcz := hl.cz
  have hcp := hl.cp
  rw [link_eq] at hcz hcp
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

/-! No `sorry` beneath the theorems. -/

/-- info: 'Threads.Life2.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_reach
/-- info: 'Threads.Life2.recycle_published' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_published
/-- info: 'Threads.Life2.recycle_unlisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recycle_unlisted
/-- info: 'Threads.Life2.zombie_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zombie_states
/-- info: 'Threads.Life2.exit_marks_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit_marks_running
/-- info: 'Threads.Life2.wake_not_zombie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_not_zombie
/-- info: 'Threads.Life2.arrival_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arrival_holds
/-- info: 'Threads.Life2.exit_in_no_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit_in_no_hand
/-- info: 'Threads.Life2.cache_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cache_ok
/-- info: 'Threads.Life2.enrolled_parked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enrolled_parked
/-- info: 'Threads.Life2.exit_armed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exit_armed

end Threads.Life2
