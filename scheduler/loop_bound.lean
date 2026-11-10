-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.loop_step

/-!
# scheduler/loop_bound.lean

Two facts about scheduler/loop.lean's abstract program that its
invariant does not carry and scheduler/whole.lean's simulation needs
(PLAN.md, 7b): the thread ids in use and the membership word are
bounded, and a thread about to be put on a queue is on none.

* `Bound`: a thread with a non-zero state word is at most NTHREADS,
  and the membership word is at most NCPU. The abstract pick chooses
  its candidate below NTHREADS and its queue below NCPU; the real pick
  takes the head of a FIFO, and the simulation must show the abstract
  pick could have chosen that thread. So the threads on the FIFOs
  must be ones the abstract pick can name.
* `fresh_t`, `fresh_p`: at the abstract enqueue's first store (pc 30
  for an arrival, pc 105 for the thread switched from) the thread's
  membership word is 0 and the thread is a worker. The real enqueue
  links the thread into a FIFO; that it is on none already is what
  keeps the FIFOs duplicate-free, and it holds because the thread has
  one owner (loop.lean's `crU`, `ownU`), not because of anything the
  queue code checks.
-/

set_option warningAsError true

namespace Scheduler.Loop
open Model
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat} {s : Sys n}

/-- Thread ids and the membership word are bounded. The last two
clauses carry the arrival's `t` from its `choose` to its
compare-and-swap, across a switch. -/
structure Bound (s : Sys n) : Prop where
  st  : ∀ τ, s.g "state" τ ≠ 0 → τ ≤ NTHREADS
  inq : ∀ τ, s.g "inq" τ ≤ NCPU
  t   : ∀ k, (s.cpu k).l "t" ≤ NTHREADS ∧ ((s.cpu k).pc = 24 → (s.cpu k).l "t" < NWORK)
  ctx : ∀ τ, (s.ctx τ).l "t" ≤ NTHREADS ∧ (s.ctx τ).pc ≠ 24

theorem bound_init : Bound (init n) where
  st := fun τ h => by simp [init] at h
  inq := fun τ => by simp [init]
  t := fun k => by simp [init]
  ctx := fun τ => by simp [init]

/-- The step's frame: memory changes at one word at most, CPU `k`
alone moves, contexts as given. -/
theorem Bound.mk' (hb : Bound s) (k : Fin n) (g' : Store) (c' : Cpu) (ctx' : Nat → Ctxt)
    (hst : ∀ τ, g' "state" τ ≠ 0 → τ ≤ NTHREADS)
    (hinq : ∀ τ, g' "inq" τ ≤ NCPU)
    (ht : c'.l "t" ≤ NTHREADS ∧ (c'.pc = 24 → c'.l "t" < NWORK))
    (hctx : ∀ τ, (ctx' τ).l "t" ≤ NTHREADS ∧ (ctx' τ).pc ≠ 24) :
    Bound ({ g := g', cpu := upd s.cpu k c', ctx := ctx' } : Sys n) where
  st := hst
  inq := hinq
  t := fun j => by
    by_cases hj : j = k
    · subst hj; simpa using ht
    · simpa [hj] using hb.t j
  ctx := hctx

set_option hygiene false in
/-- A step that writes neither word. -/
macro "bound_local " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]
             refine Bound.mk' hb k _ _ _ ?_ ?_ ?_ ?_
             · first
               | exact hb.st
               | (intro τ hτ; simp [Store.set_def] at hτ; exact hb.st τ hτ)
             · first
               | exact hb.inq
               | (intro τ; simp [Store.set_def]; exact hb.inq τ)
             · have h1 := hb.t k
               simp [$hp:ident, upd_apply, NTHREADS, NWORK, NCPU] at h1 ⊢
               (try split) <;> omega
             · exact hb.ctx))

set_option maxHeartbeats 4000000 in
theorem bound_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hb : Bound s) :
    Bound (step prog s k v) := by
  have hk := h.cpu k
  have hidk := h.ids k
  have hsmall := h.small
  have hklt := k.isLt
  pc_cases (s.cpu k).pc : 119 with hp
  · bound_local hp   -- pc 0
  · bound_local hp   -- pc 1
  · bound_local hp   -- pc 2
  · step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]   -- pc 3
    have hself := hk.initSelf (by omega)
    refine Bound.mk' hb k _ _ _ ?_ hb.inq ?_ hb.ctx
    · intro τ hτ
      by_cases e : τ = (s.cpu k).l "self"
      · rw [e, hself]; simp [NTHREADS, NCPU, NWORK] at hsmall ⊢; omega
      · simp [Store.set_def, e] at hτ; exact hb.st τ hτ
    · have h1 := hb.t k
      simp [hp, NTHREADS, NWORK, NCPU] at h1 ⊢
      omega
  · bound_local hp   -- pc 4
  · bound_local hp   -- pc 5
  · bound_local hp   -- pc 6
  · bound_local hp   -- pc 7
  · bound_local hp   -- pc 8
  · bound_local hp   -- pc 9
  · bound_local hp   -- pc 10
  · bound_local hp   -- pc 11
  · bound_local hp   -- pc 12
  · bound_local hp   -- pc 13
  · bound_local hp   -- pc 14
  · bound_local hp   -- pc 15
  · bound_local hp   -- pc 16
  · bound_local hp   -- pc 17
  · bound_local hp   -- pc 18
  · bound_local hp   -- pc 19
  · bound_local hp   -- pc 20
  · bound_local hp   -- pc 21
  · bound_local hp   -- pc 22
  · step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]   -- pc 23
    refine Bound.mk' hb k _ _ _ hb.st hb.inq ?_ hb.ctx
    by_cases hv : v < 8 <;> simp [NTHREADS, NWORK, NCPU, hv]
    omega
  · bound_local hp   -- pc 24
  · step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]   -- pc 25
    have h1 := (hb.t k).1
    refine Bound.mk' hb k _ _ _ ?_ ?_ ?_ hb.ctx
    · intro τ hτ
      by_cases e : τ = (s.cpu k).l "t"
      · rw [e]; exact h1
      · by_cases e2 : s.g "state" ((s.cpu k).l "t") = 0
        · simp [e2, Store.set_def, e] at hτ; exact hb.st τ hτ
        · simp [e2] at hτ; exact hb.st τ hτ
    · intro τ
      by_cases e2 : s.g "state" ((s.cpu k).l "t") = 0
      · simp [e2, Store.set_def]; exact hb.inq τ
      · simp [e2]; exact hb.inq τ
    · simp [NTHREADS, NWORK, NCPU] at h1 ⊢
      omega
  · bound_local hp   -- pc 26
  · bound_local hp   -- pc 27
  · step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]   -- pc 28
    have h1 := (hb.t k).1
    refine Bound.mk' hb k _ _ _ hb.st hb.inq ?_ ?_
    · simp [NTHREADS, NWORK, NCPU] at h1 ⊢
      omega
    · intro τ
      by_cases e : τ = (s.cpu k).l "t"
      · rw [e]; simp; exact h1
      · simp [e]; exact hb.ctx τ
  · bound_local hp   -- pc 29
  · step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]   -- pc 30
    have hme := hk.me (by omega)
    refine Bound.mk' hb k _ _ _ ?_ ?_ ?_ hb.ctx
    · intro τ hτ; simp [Store.set_def] at hτ; exact hb.st τ hτ
    · intro τ
      simp only [Store.set_def]
      split
      · rw [hme, hidk]; simp [NCPU] at hsmall ⊢; omega
      · exact hb.inq τ
    · have h1 := hb.t k
      simp [hp, NTHREADS, NWORK, NCPU] at h1 ⊢
      omega
  · step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]   -- pc 31
    have h1 := (hb.t k).1
    refine Bound.mk' hb k _ _ _ ?_ ?_ ?_ hb.ctx
    · intro τ hτ
      by_cases e : τ = (s.cpu k).l "t"
      · rw [e]; exact h1
      · simp [Store.set_def, e] at hτ; exact hb.st τ hτ
    · intro τ; simp [Store.set_def]; exact hb.inq τ
    · have h1 := hb.t k
      simp [hp, NTHREADS, NWORK, NCPU] at h1 ⊢
      omega
  · bound_local hp   -- pc 32
  · bound_local hp   -- pc 33
  · bound_local hp   -- pc 34
  · bound_local hp   -- pc 35
  · bound_local hp   -- pc 36
  · bound_local hp   -- pc 37
  · bound_local hp   -- pc 38
  · bound_local hp   -- pc 39
  · bound_local hp   -- pc 40
  · bound_local hp   -- pc 41
  · bound_local hp   -- pc 42
  · bound_local hp   -- pc 43
  · bound_local hp   -- pc 44
  · bound_local hp   -- pc 45
  · bound_local hp   -- pc 46
  · bound_local hp   -- pc 47
  · bound_local hp   -- pc 48
  · bound_local hp   -- pc 49
  · bound_local hp   -- pc 50
  · bound_local hp   -- pc 51
  · step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]   -- pc 52
    refine Bound.mk' hb k _ _ _ ?_ ?_ ?_ hb.ctx
    · intro τ hτ
      by_cases e2 : s.g "state" ((s.cpu k).l "pt") = 2
      · by_cases e : τ = (s.cpu k).l "pt"
        · exact hb.st τ (by rw [e, e2]; decide)
        · simp [e2, Store.set_def, e] at hτ; exact hb.st τ hτ
      · simp [e2] at hτ; exact hb.st τ hτ
    · intro τ
      by_cases e2 : s.g "state" ((s.cpu k).l "pt") = 2
      · simp [e2, Store.set_def]; exact hb.inq τ
      · simp [e2]; exact hb.inq τ
    · have h1 := hb.t k
      simp [hp, NTHREADS, NWORK, NCPU] at h1 ⊢
      omega
  · bound_local hp   -- pc 53
  · step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]   -- pc 54
    refine Bound.mk' hb k _ _ _ ?_ ?_ ?_ hb.ctx
    · intro τ hτ; simp [Store.set_def] at hτ; exact hb.st τ hτ
    · intro τ
      simp only [Store.set_def]
      split
      · exact Nat.zero_le _
      · exact hb.inq τ
    · have h1 := hb.t k
      simp [hp, NTHREADS, NWORK, NCPU] at h1 ⊢
      omega
  · bound_local hp   -- pc 55
  · bound_local hp   -- pc 56
  · bound_local hp   -- pc 57
  · bound_local hp   -- pc 58
  · bound_local hp   -- pc 59
  · bound_local hp   -- pc 60
  · bound_local hp   -- pc 61
  · bound_local hp   -- pc 62
  · bound_local hp   -- pc 63
  · bound_local hp   -- pc 64
  · bound_local hp   -- pc 65
  · bound_local hp   -- pc 66
  · bound_local hp   -- pc 67
  · bound_local hp   -- pc 68
  · bound_local hp   -- pc 69
  · bound_local hp   -- pc 70
  · bound_local hp   -- pc 71
  · bound_local hp   -- pc 72
  · bound_local hp   -- pc 73
  · bound_local hp   -- pc 74
  · bound_local hp   -- pc 75
  · bound_local hp   -- pc 76
  · bound_local hp   -- pc 77
  · bound_local hp   -- pc 78
  · bound_local hp   -- pc 79
  · bound_local hp   -- pc 80
  · bound_local hp   -- pc 81
  · bound_local hp   -- pc 82
  · bound_local hp   -- pc 83
  · bound_local hp   -- pc 84
  · bound_local hp   -- pc 85
  · bound_local hp   -- pc 86
  · bound_local hp   -- pc 87
  · bound_local hp   -- pc 88
  · bound_local hp   -- pc 89
  · step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]   -- pc 90
    have h1 := (hb.t k).1
    have hc' : ∀ τ, (upd s.ctx ((s.cpu k).l "cur") { pc := 90 + 1, l := (s.cpu k).l } τ).l "t" ≤ NTHREADS ∧
        (upd s.ctx ((s.cpu k).l "cur") { pc := 90 + 1, l := (s.cpu k).l } τ).pc ≠ 24 := by
      intro τ
      by_cases e : τ = (s.cpu k).l "cur"
      · rw [e]; simp; exact h1
      · simp [e]; exact hb.ctx τ
    refine Bound.mk' hb k _ _ _ hb.st hb.inq ?_ hc'
    exact ⟨(hc' _).1, fun e => absurd e (hc' _).2⟩
  · bound_local hp   -- pc 91
  · bound_local hp   -- pc 92
  · bound_local hp   -- pc 93
  · bound_local hp   -- pc 94
  · bound_local hp   -- pc 95
  · bound_local hp   -- pc 96
  · bound_local hp   -- pc 97
  · bound_local hp   -- pc 98
  · bound_local hp   -- pc 99
  · bound_local hp   -- pc 100
  · bound_local hp   -- pc 101
  · bound_local hp   -- pc 102
  · bound_local hp   -- pc 103
  · bound_local hp   -- pc 104
  · step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]   -- pc 105
    have hme := hk.me (by omega)
    refine Bound.mk' hb k _ _ _ ?_ ?_ ?_ hb.ctx
    · intro τ hτ; simp [Store.set_def] at hτ; exact hb.st τ hτ
    · intro τ
      simp only [Store.set_def]
      split
      · rw [hme, hidk]; simp [NCPU] at hsmall ⊢; omega
      · exact hb.inq τ
    · have h1 := hb.t k
      simp [hp, NTHREADS, NWORK, NCPU] at h1 ⊢
      omega
  · step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]   -- pc 106
    have hp' : (s.cpu k).l "p" = s.g "prev" (s.cpu k).id := hk.pLoc (by omega)
    have hw := hk.prevWorker (by omega)
    have hrun : s.g "state" (s.g "prev" (s.cpu k).id) = RUNNING :=
      h.ownS k _ hw (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩))
    have hpb : (s.cpu k).l "p" ≤ NTHREADS := by
      rw [hp']; exact hb.st _ (by rw [hrun]; decide)
    refine Bound.mk' hb k _ _ _ ?_ ?_ ?_ hb.ctx
    · intro τ hτ
      by_cases e : τ = (s.cpu k).l "p"
      · rw [e]; exact hpb
      · simp [Store.set_def, e] at hτ; exact hb.st τ hτ
    · intro τ; simp [Store.set_def]; exact hb.inq τ
    · have h1 := hb.t k
      simp [hp, NTHREADS, NWORK, NCPU] at h1 ⊢
      omega
  · bound_local hp   -- pc 107
  · bound_local hp   -- pc 108
  · step_simp hp prog_eq with [stateOf, inqOf, curOf, pcntOf, prevOf, pstOf, nextOf, idleOf]   -- pc 109
    refine Bound.mk' hb k _ _ _ ?_ ?_ ?_ hb.ctx
    · intro τ hτ
      by_cases e : τ = (s.cpu k).l "p"
      · simp [Store.set_def, e] at hτ
      · simp [Store.set_def, e] at hτ; exact hb.st τ hτ
    · intro τ; simp [Store.set_def]; exact hb.inq τ
    · have h1 := hb.t k
      simp [hp, NTHREADS, NWORK, NCPU] at h1 ⊢
      omega
  · bound_local hp   -- pc 110
  · bound_local hp   -- pc 111
  · bound_local hp   -- pc 112
  · bound_local hp   -- pc 113
  · bound_local hp   -- pc 114
  · bound_local hp   -- pc 115
  · bound_local hp   -- pc 116
  · bound_local hp   -- pc 117
  · bound_local hp   -- pc 118
  · step_halted prog prog_eq hb (s.cpu k).pc

/-- The loop's invariant and the bounds, of every reachable state. -/
theorem bound_reach {s : Sys n} (hn : n ≤ NCPU) (h : Reach prog (init n) s) : Inv s ∧ Bound s :=
  Reach.inv (P := fun s => Inv s ∧ Bound s) ⟨inv_init hn, bound_init⟩
    (fun s k v hs => ⟨inv_step s k v hs.1, bound_step s k v hs.1 hs.2⟩) h

/-! ## A thread about to be enqueued is on no queue -/

/-- At the arrival's membership store the thread is a worker whose
membership word is 0: it is WAKING, and a set word means RUNNABLE or
one of three windows, each of which is another owner of the thread. -/
theorem Inv.fresh_t (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 30) :
    isWorker ((s.cpu k).l "t") ∧ s.g "inq" ((s.cpu k).l "t") = 0 := by
  have hw : isWorker ((s.cpu k).l "t") := (h.cpu k).tWorkerC (by omega)
  have hcr : creating (s.cpu k) ((s.cpu k).l "t") := ⟨rfl, Or.inr (by omega)⟩
  have hst := h.crS k _ hcr
  refine ⟨hw, Decidable.byContradiction fun hne => ?_⟩
  rcases h.inqS _ hw hne with hr | ⟨c, (⟨ht, hpc⟩ | ⟨ht, hpc⟩) | ⟨hpp, hpc⟩⟩
  · rw [hst] at hr; simp [WAKING, RUNNABLE] at hr
  · have e := h.crU c k _ ⟨ht, Or.inr (by omega)⟩ hcr
    subst e; omega
  · have hpk : picked (s.cpu c) ((s.cpu k).l "t") :=
      Or.inl ⟨ht, by rcases hpc with h1 | h1 <;> simp [h1]⟩
    have hrun := h.ownS c _ hw (Or.inr (Or.inl hpk))
    rw [hst] at hrun; simp [WAKING, RUNNING] at hrun
  · have hpl := (h.cpu c).pLoc (by omega)
    have hrun := h.ownS c _ hw (Or.inr (Or.inr ⟨hpl ▸ hpp, by omega, by omega, by omega⟩))
    rw [hst] at hrun; simp [WAKING, RUNNING] at hrun

/-- At the yielder's membership store the thread switched from is a
worker whose membership word is 0: it is RUNNING and this CPU is its
one owner. -/
theorem Inv.fresh_p (h : Inv s) (k : Fin n) (hp : (s.cpu k).pc = 105) :
    isWorker ((s.cpu k).l "p") ∧ s.g "inq" ((s.cpu k).l "p") = 0 := by
  have hpl := (h.cpu k).pLoc (by omega)
  have hw : isWorker ((s.cpu k).l "p") := by rw [hpl]; exact (h.cpu k).prevWorker (by omega)
  have hsw : switched s.g (s.cpu k) ((s.cpu k).l "p") := ⟨hpl.symm, by omega, by omega, by omega⟩
  have hown : owns s.g (s.cpu k) ((s.cpu k).l "p") := Or.inr (Or.inr hsw)
  have hst := h.ownS k _ hw hown
  refine ⟨hw, Decidable.byContradiction fun hne => ?_⟩
  rcases h.inqS _ hw hne with hr | ⟨c, (⟨ht, hpc⟩ | ⟨ht, hpc⟩) | ⟨hpp, hpc⟩⟩
  · rw [hst] at hr; simp [RUNNING, RUNNABLE] at hr
  · have hwk := h.crS c _ ⟨ht, Or.inr (by omega)⟩
    rw [hst] at hwk; simp [WAKING, RUNNING] at hwk
  · have hpk : picked (s.cpu c) ((s.cpu k).l "p") :=
      Or.inl ⟨ht, by rcases hpc with h1 | h1 <;> simp [h1]⟩
    have e := h.ownU c k _ hw (Or.inr (Or.inl hpk)) hown
    subst e; omega
  · have hpl' := (h.cpu c).pLoc (by omega)
    have e := h.ownU c k _ hw (Or.inr (Or.inr ⟨hpl' ▸ hpp, by omega, by omega, by omega⟩)) hown
    subst e; omega

/-- The switch lands at ENTRY: the thread switched to has a prepared
context, or is the thread switched from, whose context was just
saved there. -/
theorem Inv.switch_lands (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 90) :
    ((step prog s k v).cpu k).pc = ENTRY := by
  have hk := h.cpu k
  have hnz := hk.nextNZ (by omega)
  have hkind := hk.nextKind (by omega)
  have hcur := hk.curLocal (by omega)
  have hid := h.ids k
  have hpi := h.prepIdle k (by omega)
  step_simp hp prog_eq
  simp only [upd_same]
  by_cases e : (s.cpu k).l "next" = (s.cpu k).l "cur"
  · simp [e, ENTRY]
  · simp only [upd_ne _ _ _ _ e]
    rcases hkind with h0 | hi | hw
    · exact absurd h0 hnz
    · rcases hpi with hr | hpr
      · exfalso; apply e; omega
      · rw [hi, hid]; exact hpr.1
    · have hown : owns s.g (s.cpu k) ((s.cpu k).l "next") :=
        Or.inr (Or.inl (Or.inr ⟨rfl, by omega, by omega⟩))
      exact (h.prep _ hw (Or.inl (h.ownS k _ hw hown))).1

/-- info: 'Scheduler.Loop.bound_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bound_reach
/-- info: 'Scheduler.Loop.Inv.fresh_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv.fresh_t
/-- info: 'Scheduler.Loop.Inv.fresh_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Inv.fresh_p

end Scheduler.Loop
