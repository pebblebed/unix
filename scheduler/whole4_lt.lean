-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_la

/-!
# scheduler/whole4_lt.lean

The queues' locks with a lender beside the loop (Linear PEB-1171,
PEB-1165): the lock's invariant of the joined system of
scheduler/whole4_la.lean, and from it that a lender and a CPU of the
loop are never both inside one queue's section.

## How

The loop's own ticket invariant (scheduler/whole4_tickets.lean) is
`Whole3.LockInv` over a VIEW of each CPU: its phase at the lock (a
ticket held, the owner word just read, the section, or none) and
its queue, its ticket and its last reading. `LockInv` is stated of a
system of any number of parties, and so are its three step lemmas
(a step that leaves the lock's words, a ticket taken, a release).
So the joined system's invariant is the same predicate over `n + m`
parties: the CPUs' views and the lenders' (`lview`, read off
scheduler/runqueue3.lean's pcs: the ticket from its fetch-add at 81,
the owner word read at 82 and 85, the section from the second look
at 87 to the release at 89, 108 or 143).

A step of the loop's CPU keeps it by whole4_tickets.lean's own step
theorem (`tickets_step`), applied to the loop's program on `n + m`
CPUs of which the last `m` are stand-ins, each a CPU at a pc of the
enqueue's first site whose view is its lender's (`fake`, `emb`): the
theorem is of any state with the invariant, and a step of a CPU
reads no other CPU. A step of a lender keeps it by `LockInv`'s three
lemmas over the lender's text: a table for the steps that leave the
lock's words and the view's phase (`frameChecked`), and the eight
pcs that do not.

## What is here

    JSafe            the lock's invariant of the joined system, and
                     the loop's saved contexts outside the lock code
    jsafe_reach      of every state the joined system reaches
    lender_excludes  a lender in its section and a CPU of the loop
                     in a section of the same queue: never
    lenders_exclude  nor two lenders
    LENDER_TENURE_MAX  6 + REQUEUE_SECTION_MAX, 69 at the kernel's
                     NPRIO: the CEILING OF A RANK FUNCTION read off
                     the listing (`lrank_le`). NOT yet a theorem:
                     that a lender holds a section at most that
                     many of its own steps. That needs the rank to
                     fall at each of the lender's steps, which is
                     proved with the pass's ranking (PEB-1165).
                     Nobody may cite 69 as a proved tenure from
                     this module. `core_lt_lender`: the ceiling is
                     above the tenure the pass's bound allows a
                     holder, so that bound AS PROVED is not of the
                     joined system; it does not show the bound
                     false of it.

## The store the two programs share

They meet by NAME, on the loop's store (`Joint.sa`). Both texts
use, with the same indexing: the locks' `lk_next` and `lk_owner`
(by queue), the lists' `qhead` and `qtail` (by queue and level),
a thread's `qnext`, `qprev`, `qof`, `qlv`, `state` and `prio`, and
the lending counts `lent` and `back`. One side's alone: `qback`
(the lender's count of a loan taken back; the loop's listing has no
such word, the kernel's clear of it is trusted C); the loop's wake
lists, contexts and per-CPU words. This module reads the two lock
words only. A word the loop writes that runqueue3's own test had no
writer of is a case the list invariant's proof must make itself:
no theorem of runqueue3's family speaks of it.

## The count of parties

`n + m` parties at the locks. The kernel's instance is `m = n` and
the model does not tie lender `j` to CPU `j`: a CPU inside the
lender's bracket is not also in a pass, so where a bound counts the
parties ahead at a lock it will count `n + m` where the kernel has
at most `n`, an over-count (whole4_la.lean).

What is not here: anything of the lists (PEB-1171); that every
ticket outstanding at a lock has a holder among the n + m parties,
and that a lender's rank falls at each of its steps, both the
ranking's (PEB-1165); and any bound of a pass.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## A lender's view -/

/-- A lender's phase at the lock, in Whole3's pcs, by its pc in
runqueue3's listing. -/
def lph (p : Nat) : Nat :=
  if (87 ≤ p && p ≤ 89) || (94 ≤ p && p ≤ 108) || (113 ≤ p && p ≤ 143) then 46
  else if p == 83 || p == 86 then 42
  else if 82 ≤ p && p ≤ 86 then 41
  else 0

/-- The lock's view of a lender: its phase, and its queue, ticket and
reading (`q`, `tk`, `sv`) under Whole3's names. -/
def lview (c : Cpu) : Cpu :=
  { pc := lph c.pc, id := 0, l := fun x =>
      if x = "eq" then c.l "q" else if x = "ek" then c.l "tk" else c.l "sv" }

/-- A CPU of the loop's program that the lock sees as it sees the
lender: at a pc of the enqueue's first site, of the same phase. -/
def fake (c : Cpu) : Cpu :=
  { pc := (if lph c.pc = 46 then 47 else if lph c.pc = 42 then 43
           else if lph c.pc = 41 then 42 else 0),
    id := 0,
    l := fun x => if x = "eq" then c.l "q" else if x = "ek" then c.l "tk" else c.l "sv" }

theorem lph_values (p : Nat) : lph p = 46 ∨ lph p = 42 ∨ lph p = 41 ∨ lph p = 0 := by
  unfold lph; (repeat' split) <;> simp

theorem lockView_fake (c : Cpu) : lockView (fake c) = lview c := by
  rcases lph_values c.pc with h | h | h | h
  · rw [lockView_at (Or.inl ⟨rfl, rfl⟩) (by simp [fake, h])]; simp [lview, fake, h]
  · rw [lockView_at (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by simp [fake, h])]; simp [lview, fake, h]
  · rw [lockView_at (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by simp [fake, h])]
    simp [lview, fake, h]
  · rw [lockView_at (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (by simp [fake, h])]
    simp [lview, fake, h]

/-! ## The joined system as the lock sees it -/

/-- The loop's program on `n + m` CPUs, the last `m` stand-ins for
the lenders. -/
def emb (x : Joint n m) : Sys (n + m) :=
  { g := x.p.g, ctx := x.p.ctx, cpu := Fin.addCases x.p.cpu (fun j => fake (x.ag j)) }

/-- The parties' views: the CPUs', then the lenders'. -/
def jv (x : Joint n m) : Sys (n + m) :=
  { g := x.p.g, ctx := x.p.ctx,
    cpu := Fin.addCases (fun k => lockView (x.p.cpu k)) (fun j => lview (x.ag j)) }

theorem mapCpu_emb (x : Joint n m) : mapCpu lockView (emb x) = jv x := by
  refine Sys.ext' rfl ?_ rfl
  funext i
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · simp [mapCpu, emb, jv]
  · simp [mapCpu, emb, jv, lockView_fake]

/-- The lock's invariant of the joined system, and the loop's saved
contexts outside the lock code. -/
def JSafe (x : Joint n m) : Prop := Whole3.LockInv (jv x) ∧ SavedOut x.p

theorem upd_addCases_left {α : Type} (f : Fin n → α) (g : Fin m → α) (k : Fin n) (a : α) :
    upd (Fin.addCases f g) (Fin.castAdd m k) a = Fin.addCases (upd f k a) g := by
  funext i
  refine Fin.addCases (fun k' => ?_) (fun j => ?_) i
  · by_cases e : k' = k
    · subst e; simp
    · have : Fin.castAdd m k' ≠ Fin.castAdd m k := fun h =>
        e (Fin.ext (by have := congrArg Fin.val h; simpa using this))
      simp [upd_ne _ _ _ _ this, upd_ne _ _ _ _ e]
  · have : Fin.natAdd n j ≠ Fin.castAdd m k := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [upd_ne _ _ _ _ this]

theorem upd_addCases_right {α : Type} (f : Fin n → α) (g : Fin m → α) (j : Fin m) (a : α) :
    upd (Fin.addCases f g) (Fin.natAdd n j) a = Fin.addCases f (upd g j a) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun j' => ?_) i
  · have : Fin.castAdd m k ≠ Fin.natAdd n j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [upd_ne _ _ _ _ this]
  · by_cases e : j' = j
    · subst e; simp
    · have : Fin.natAdd n j' ≠ Fin.natAdd n j := fun h =>
        e (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      simp [upd_ne _ _ _ _ this, upd_ne _ _ _ _ e]

/-- A step of a CPU of the loop, in the stand-in system, is its step
in the joined one. -/
theorem emb_step (x : Joint n m) (k : Fin n) (v : Nat) :
    step prog (emb x) (Fin.castAdd m k) v = emb { x with p := step prog x.p k v } := by
  rw [step_eq, step_eq prog x.p k v]
  refine Sys.ext' ?_ ?_ ?_
  · simp [emb]
  · simp only [emb, Fin.addCases_left]; exact upd_addCases_left _ _ _ _
  · simp [emb]

/-- **A step of the loop keeps the lock's invariant of the joined
system.** -/
theorem JSafe.pstep {x : Joint n m} (h : JSafe x) (k : Fin n) (v : Nat) :
    JSafe { x with p := step prog x.p k v } := by
  refine ⟨?_, savedOut_step h.2 k v⟩
  have safe : TicketsSafe (emb x) := by rw [ticketsSafe_iff, mapCpu_emb]; exact h.1
  have saved : SavedOut (emb x) := h.2.of_ctx rfl
  have := tickets_step safe saved (Fin.castAdd m k) v
  rwa [ticketsSafe_iff, emb_step, mapCpu_emb] at this

/-! ## A lender's step -/

/-- On the lender's path. -/
def onPathB (p : Nat) : Bool :=
  (3 ≤ p && p ≤ 6) || (63 ≤ p && p ≤ 71) ||
  (74 ≤ p && p ≤ 149 && p != 78 && p != 93 && p != 102 && p != 112)

theorem onPathB_of {c : Cpu} (h : LPath c) : onPathB c.pc = true := by
  unfold LPath at h; unfold onPathB
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  omega

/-- The pcs whose step moves a lock word or the view's phase by more
than the table reads: the ticket (81), the readings (82, 85), the
test (83), and the three releases. -/
def lspecial : List Nat := [81, 82, 83, 85, 89, 108, 143]

/-- A step that writes neither lock word and either ends outside
every phase or keeps the phase and the three locals the view reads. -/
def lframe (p : Nat) (i : Instr) : Bool :=
  i.plain && i.keepsW "lk_owner" && i.keepsW "lk_next" &&
    ((i.succs p).all (fun p' => lph p' == 0) ||
     ((i.succs p).all (fun p' => lph p' == lph p) &&
      i.def? != some "q" && i.def? != some "tk" && i.def? != some "sv"))

theorem lframeChecked :
    allPcs RunQueue3.prog 190 (fun p => lspecial.contains p || !onPathB p) lframe = true := by
  decide +kernel

/-- The joined system's views after a lender's step. -/
theorem jv_lstep (x : Joint n m) (j : Fin m) (v : Nat) :
    jv (lstep x j v) =
      { g := (step RunQueue3.prog x.sa j v).g, ctx := x.p.ctx,
        cpu := upd (jv x).cpu (Fin.natAdd n j) (lview ((step RunQueue3.prog x.sa j v).cpu j)) } := by
  refine Sys.ext' (a := jv (lstep x j v)) rfl ?_ rfl
  have e2 : (fun i => lview ((step RunQueue3.prog x.sa j v).cpu i)) =
      upd (fun i => lview (x.ag i)) j (lview ((step RunQueue3.prog x.sa j v).cpu j)) := by
    funext i
    by_cases e : i = j
    · subst e; simp
    · rw [upd_ne _ _ _ _ e, step_cpu_other RunQueue3.prog x.sa j i v e]; rfl
  simp only [jv, lstep]
  rw [upd_addCases_right, e2]

theorem jv_cpu_lender (x : Joint n m) (j : Fin m) : (jv x).cpu (Fin.natAdd n j) = lview (x.ag j) := by
  simp [jv]

/-- A lender's step that the table covers. -/
theorem lframeStep {x : Joint n m} (safe : Whole3.LockInv (jv x)) (j : Fin m) (v : Nat) {i : Instr}
    (hi : RunQueue3.prog[(x.ag j).pc]? = some i) (hf : lframe (x.ag j).pc i = true) :
    Whole3.LockInv (jv (lstep x j v)) := by
  simp only [lframe, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne] at hf
  obtain ⟨⟨⟨pl, ho⟩, hn⟩, splitPC⟩ := hf
  have hi' : RunQueue3.prog[(x.sa.cpu j).pc]? = some i := hi
  have hw (name : String) (h : i.keepsW name = true) :
      ∀ q, (step RunQueue3.prog x.sa j v).g name q = x.p.g name q :=
    fun q => step_keepsW (s := x.sa) (fun _ hj => by have same := hi'.symm.trans hj; cases same; exact h) q
  rw [jv_lstep]
  have pc := step_pc_succs (v := v) hi' pl
  refine safe.local (Fin.natAdd n j) _ _ _ (hw _ ho) (hw _ hn) ?_ ?_
  · rcases splitPC with outside | ⟨⟨⟨same, hq⟩, ht⟩, hs⟩
    · have out := outside _ pc
      simp [lview, out, Whole3.LockCpu, Whole3.holding, Whole3.freshSv, Whole3.inCrit]
    · have ph := same _ pc
      have keepLocal (y : String) (h : i.def? ≠ some y) :
          ((step RunQueue3.prog x.sa j v).cpu j).l y = (x.ag j).l y := by
        rw [step_cpu hi' pl]; exact Wait.exec_keeps _ _ _ h
      have eqv : lview ((step RunQueue3.prog x.sa j v).cpu j) = lview (x.ag j) := by
        unfold lview; rw [ph, keepLocal _ hq, keepLocal _ ht, keepLocal _ hs]
      rw [eqv]
      have := safe.2.1 (Fin.natAdd n j)
      rwa [jv_cpu_lender] at this
  · rcases splitPC with outside | ⟨⟨⟨same, hq⟩, ht⟩, hs⟩
    · have out := outside _ pc
      intro hh; simp [lview, out, Whole3.holding] at hh
    · have ph := same _ pc
      have keepLocal (y : String) (h : i.def? ≠ some y) :
          ((step RunQueue3.prog x.sa j v).cpu j).l y = (x.ag j).l y := by
        rw [step_cpu hi' pl]; exact Wait.exec_keeps _ _ _ h
      have eqv : lview ((step RunQueue3.prog x.sa j v).cpu j) = lview (x.ag j) := by
        unfold lview; rw [ph, keepLocal _ hq, keepLocal _ ht, keepLocal _ hs]
      rw [eqv, jv_cpu_lender]
      exact fun hh => ⟨hh, rfl, rfl⟩

/-- The ticket's fetch-add: 81. -/
theorem ltakeStep {x : Joint n m} (safe : Whole3.LockInv (jv x)) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 81) : Whole3.LockInv (jv (lstep x j v)) := by
  rw [jv_lstep]
  have hp' : (x.sa.cpu j).pc = 81 := hp
  step_simp hp' RunQueue3.prog_eq
  apply safe.take
  all_goals simp [lview, lph, Whole3.lq, Whole3.ltk, Whole3.freshSv, Whole3.inCrit, upd_apply, jv,
    Joint.sa]

/-- The three releases: 89, 108, 143. -/
theorem lserveStep {x : Joint n m} (safe : Whole3.LockInv (jv x)) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 89 ∨ (x.ag j).pc = 108 ∨ (x.ag j).pc = 143) :
    Whole3.LockInv (jv (lstep x j v)) := by
  rw [jv_lstep]
  rcases hp with hp | hp | hp
  all_goals
    have hp' : (x.sa.cpu j).pc = _ := hp
    step_simp hp' RunQueue3.prog_eq
    apply safe.serve
    all_goals simp [lview, lph, Whole3.lq, Whole3.inCrit, Whole3.holding, upd_apply, jv, Joint.sa, hp]

/-- The readings of the owner word and the test of one: 82, 83, 85. -/
theorem lpollStep {x : Joint n m} (safe : Whole3.LockInv (jv x)) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 82 ∨ (x.ag j).pc = 83 ∨ (x.ag j).pc = 85) :
    Whole3.LockInv (jv (lstep x j v)) := by
  have prev := safe.2.1 (Fin.natAdd n j)
  rw [jv_cpu_lender] at prev
  rw [jv_lstep]
  rcases hp with hp | hp | hp
  all_goals
    have hp' : (x.sa.cpu j).pc = _ := hp
    refine safe.local (Fin.natAdd n j) _ _ _ ?_ ?_ ?_ ?_
    · intro q; step_simp hp' RunQueue3.prog_eq; rfl
    · intro q; step_simp hp' RunQueue3.prog_eq; rfl
    all_goals
      step_simp hp' RunQueue3.prog_eq
      first
      | (guard_hyp hp : (x.ag j).pc = 83; by_cases hit : (x.ag j).l "sv" = (x.ag j).l "tk")
      | skip
      all_goals
        simp [lview, lph, Whole3.LockCpu, Whole3.holding, Whole3.freshSv, Whole3.inCrit,
          Whole3.lq, Whole3.ltk, Whole3.lsv, upd_apply, jv, Joint.sa, hp, *] at prev ⊢
        all_goals omega

/-- **A lender's step keeps the lock's invariant.** -/
theorem JSafe.lstep {x : Joint n m} (h : JSafe x) (j : Fin m) (v : Nat) (hl : LPath (x.ag j)) :
    JSafe (lstep x j v) := by
  refine ⟨?_, h.2.of_ctx rfl⟩
  have hb : (x.ag j).pc < 190 := by unfold LPath at hl; omega
  by_cases hs : (x.ag j).pc ∈ lspecial
  · simp only [lspecial, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hp | hp | hp | hp | hp | hp | hp
    · exact ltakeStep h.1 j v hp
    · exact lpollStep h.1 j v (Or.inl hp)
    · exact lpollStep h.1 j v (Or.inr (Or.inl hp))
    · exact lpollStep h.1 j v (Or.inr (Or.inr hp))
    · exact lserveStep h.1 j v (Or.inl hp)
    · exact lserveStep h.1 j v (Or.inr (Or.inl hp))
    · exact lserveStep h.1 j v (Or.inr (Or.inr hp))
  · obtain ⟨ins, hi, hf⟩ := allPcs_get lframeChecked hb
      (by simp only [Bool.or_eq_false_iff, Bool.not_eq_false']
          exact ⟨by simpa using hs, onPathB_of hl⟩)
    exact lframeStep h.1 j v hi hf

/-- A lender's next call: its view is outside every phase before and
after. -/
theorem JSafe.lcall {x : Joint n m} (h : JSafe x) (j : Fin m) (hp : (x.ag j).pc = LRET) :
    JSafe (lcall x j) := by
  refine ⟨?_, h.2⟩
  have e : jv (Scheduler.Whole4.lcall x j) = jv x := by
    refine Sys.ext' (a := jv (Scheduler.Whole4.lcall x j)) rfl ?_ rfl
    have e2 : (fun i => lview ((Scheduler.Whole4.lcall x j).ag i)) = fun i => lview (x.ag i) := by
      funext i
      by_cases e : i = j
      · subst e; unfold LRET at hp
        simp [Scheduler.Whole4.lcall, lview, lph, hp]
      · simp [Scheduler.Whole4.lcall, upd_ne _ _ _ _ e]
    simp only [jv]
    rw [e2]; rfl
  rw [e]; exact h.1

theorem jsafe_init (n m : Nat) : JSafe (jinit n m) := by
  refine ⟨?_, savedOut_init n⟩
  have h0 : TicketsSafe (emb (jinit n m)) := by
    rw [ticketsSafe_iff, mapCpu_emb]
    refine ⟨fun _ => Nat.le_refl _, fun i => ?_, fun i i' _ hh => ?_⟩
    · refine Fin.addCases (fun k => ?_) (fun j => ?_) i
      · have := (tickets_safe (Reach.refl : Reach prog (init n) (init n))).2.1 k
        have e : (jv (jinit n m)).cpu (Fin.castAdd m k) = lockView ((init n).cpu k) := by
          simp [jv, jinit]
        rw [e]; exact this
      · simp [jv, jinit, lview, lph, Whole3.LockCpu, Whole3.holding, Whole3.inCrit, Whole3.freshSv]
    · revert hh
      refine Fin.addCases (fun k => ?_) (fun j => ?_) i
      · intro hh
        have := (tickets_safe (Reach.refl : Reach prog (init n) (init n))).2.1 k
        have h1 : ¬ Whole3.holding (lockView ((init n).cpu k)) := by
          rw [lockView_at (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (by simp [init])]
          simp [Whole3.holding]
        exact absurd (by simpa [jv, jinit] using hh) h1
      · intro hh; simp [jv, jinit, lview, lph, Whole3.holding] at hh
  rwa [ticketsSafe_iff, mapCpu_emb] at h0

/-- **The lock's invariant holds of every state the joined system
reaches.** -/
theorem jsafe_reach {x : Joint n m} (h : JReach x) : JSafe x := by
  induction h with
  | init => exact jsafe_init n m
  | step hr hs ih =>
    cases hs with
    | prog k v => exact ih.pstep k v
    | lender j v _ => exact ih.lstep j v (lpath_reach hr j)
    | call j hp => exact ih.lcall j hp

/-! ## Mutual exclusion -/

/-- A lender inside its lock section: from its second look to its
release (runqueue3_inv.lean's `inCrit` on the lender's path). -/
def lenderIn (c : Cpu) : Prop :=
  (87 ≤ c.pc ∧ c.pc ≤ 89) ∨ (94 ≤ c.pc ∧ c.pc ≤ 108) ∨ (113 ≤ c.pc ∧ c.pc ≤ 143)

theorem lview_crit {c : Cpu} (h : lenderIn c) :
    Whole3.inCrit (lview c) ∧ Whole3.lq (lview c) = c.l "q" := by
  have e : lph c.pc = 46 := by
    unfold lenderIn at h; unfold lph
    split
    · rfl
    · rename_i hn
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hn; omega
  simp [lview, e, Whole3.inCrit, Whole3.lq]

/-- **Two lenders are never both inside one queue's section.** -/
theorem lenders_exclude {x : Joint n m} (h : JReach x) {i j : Fin m}
    (hi : lenderIn (x.ag i)) (hj : lenderIn (x.ag j))
    (hq : (x.ag i).l "q" = (x.ag j).l "q") : i = j := by
  have safe := (jsafe_reach h).1
  have ei := jv_cpu_lender x i
  have ej := jv_cpu_lender x j
  have := safe.mutex (Fin.natAdd n i) (Fin.natAdd n j)
    (by rw [ei]; exact (lview_crit hi).1) (by rw [ej]; exact (lview_crit hj).1)
    (by rw [ei, ej, (lview_crit hi).2, (lview_crit hj).2]; exact hq)
  exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)

/-- **A lender inside a queue's section and a CPU of the loop inside
a section of the same queue: never.** The CPU's side is stated on
the lock's view of it (`lockView`; scheduler/whole4_tickets.lean's
`inTenure` and `inSec` say which pcs those are). -/
theorem lender_excludes {x : Joint n m} (h : JReach x) {j : Fin m} {k : Fin n}
    (hj : lenderIn (x.ag j)) (hk : Whole3.inCrit (lockView (x.p.cpu k)))
    (hq : Whole3.lq (lockView (x.p.cpu k)) = (x.ag j).l "q") : False := by
  have safe := (jsafe_reach h).1
  have ej := jv_cpu_lender x j
  have ek : (jv x).cpu (Fin.castAdd m k) = lockView (x.p.cpu k) := by simp [jv]
  have := safe.mutex (Fin.castAdd m k) (Fin.natAdd n j)
    (by rw [ek]; exact hk) (by rw [ej]; exact (lview_crit hj).1)
    (by rw [ek, ej, (lview_crit hj).2]; exact hq)
  have := congrArg Fin.val this
  simp at this; omega

/-! ## The lender's tenure, as a number

What a lender's ticket costs those behind it once it is being
served: the steps of its spin to see that, then its lock section.
The section's rank is scheduler/runqueue3_bound.lean's, at most
REQUEUE_SECTION_MAX; the spin's exit is at most 6 by the text below
(a reading from before the ticket came to be served, found at the
jump back), the figure the loop's own polls have
(whole4_bound.lean) and the documents use. Here only the bound of
the rank: that it FALLS at each of the lender's steps is
scheduler/whole4_jf.lean's `lender_work` (PEB-1165). -/

/-- The ceiling of a lender's rank: the first statement in Lean of
the figure the documents call the requeue's tenure. A CEILING OF A
RANK FUNCTION, by the listing; that a lender holds its section at
most this many of its own steps is not proved until the rank is
shown to fall at each step (PEB-1165). It is ABOVE the loop's
`Whole3.CORE`, which the pass's bound takes for any holder's tenure
today (`core_lt_lender`): so the pass's bound AS PROVED is not of a
system with a lender in it; that does not show it false of one. -/
def LENDER_TENURE_MAX : Nat := 6 + RunQueue3.REQUEUE_SECTION_MAX

theorem lender_tenure_eq : LENDER_TENURE_MAX = 45 + 6 * RunQueue3.NPRIO := by
  unfold LENDER_TENURE_MAX RunQueue3.REQUEUE_SECTION_MAX; omega

theorem lender_tenure_four : LENDER_TENURE_MAX = 69 := by decide

theorem core_lt_lender : Whole3.CORE < LENDER_TENURE_MAX := by decide

/-- Steps for a lender whose ticket is being served to leave its
spin. At the jump back (86) its reading may be from before its
ticket came to be served: then it tests, pauses and reads once
more, six steps. (Until 5 December 2026 this said 2 at 86 whatever
the reading, which no step-by-step fall could be proved of;
Linear PEB-1165.) -/
def lnotice (c : Cpu) : Nat :=
  if c.pc = 82 then 2
  else if c.pc = 83 then (if c.l "sv" = c.l "tk" then 1 else 5)
  else if c.pc = 84 then 4
  else if c.pc = 85 then 3
  else if c.pc = 86 then (if c.l "sv" = c.l "tk" then 2 else 6)
  else 0

/-- A lender's rank from its ticket to its release. -/
def lrank (c : Cpu) : Nat :=
  if 82 ≤ c.pc ∧ c.pc ≤ 86 then lnotice c + RunQueue3.REQUEUE_SECTION_MAX else RunQueue3.rank c

theorem lnotice_le (c : Cpu) : lnotice c ≤ 6 := by
  unfold lnotice; (repeat' split) <;> omega

/-- **A lender's rank is at most the ceiling**, wherever it holds a
ticket: a bound on the rank function's VALUE, not yet on how long a
lender holds (see `LENDER_TENURE_MAX`). -/
theorem lrank_le (c : Cpu) (h : 82 ≤ c.pc ∧ c.pc ≤ 143) : lrank c ≤ LENDER_TENURE_MAX := by
  unfold lrank LENDER_TENURE_MAX
  split
  · have := lnotice_le c; omega
  · have := RunQueue3.rank_le_requeue c (by omega); omega

/-- info: 'Scheduler.Whole4.jsafe_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jsafe_reach

/-- info: 'Scheduler.Whole4.lender_excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lender_excludes

end Scheduler.Whole4
