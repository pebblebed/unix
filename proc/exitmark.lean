-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics

/-!
# proc/exitmark.lean

The exit's released mark (proc/INVARIANTS.md, "A wait follows the
release"; PEB-1155): the word `p->released` that a group's last
thread sets once it has put the group's mm, descriptor table and
filesystem context, and wait4's test of it, written in
`model/Lang.lean`, proved against `model/Sem.lean`, and printed to
`exitmark.c` by `exitmark_gen.lean`; proc/exitmark_sim.py runs it on
random interleavings first. Until this module the store and the test
were lines of trusted C in proc/proc.c.

    proc_released_set(p)    the mark's store: 1.
    proc_collectable(p)     the state and the mark read; 1 if the
                            state is PROC_ZOMBIE and the mark is not
                            0, else 0.

The words are `st[p]` (the group's state, written by
proc/proc_tree.lean's functions; here only the zombie's store is in
the program) and `rel[p]`, the mark. The C reaches them through three
primitives named by a `call`'s text with the word's load or store as
its body (proc/exitmark_prims.h): `proc_state_get`,
`proc_released_get` and `proc_released_put`.

The test program. Every CPU, forever, one of, for any group:

* the last thread out (proc/proc.c, proc_thread_exit): the zombie's
  store (proc_tree_exit's, the first section's); then the three
  puts, each an event: a store of 1 to the group's `mmput`, `fdput`
  and `fsput` word, in the order of the C (mm_put, fdtable_put,
  fscontext_put); then `proc_released_set`;
* a wait (sys_wait4): `proc_collectable`, and where it answers so
  the collecting, an event: a store of 1 to the group's `col` word
  (proc_tree_reap in the C).

No lock is in the program, and the theorems need none: every word of
it goes from 0 to not 0 once and stays (`stays`), so what a CPU has
read to be so is so whoever runs meanwhile. The C calls both
functions with proc_lock held, which is what makes the mark and the
wake that follows it one step to a parent that tests and then
sleeps (proc/INVARIANTS.md, "No lost wakeup": read, not proved, and
not this module's). Any number of CPUs may run the exit of one
group here; the kernel has one last thread a group
(proc/proc_tree_thm.lean, `group_threads`), and the theorems do not
need it.

## What is proved

In every reachable state of any number of CPUs:

* `released_after`: a group whose mark is set has its three puts
  made.
* `collect_follows_release`: a group that has been collected has its
  mark set, so its three puts were made before the collecting.
* `collectable_released`: while a CPU holds an answer of
  `proc_collectable` that is not 0, and at the collecting, the group
  asked about has its mark set and its three puts made.
* `set_after_puts`: at the mark's store the three puts of the group
  are made.
* `stays`: no step makes a word that is not 0 a 0: no put is undone,
  no mark cleared, no zombie revived.

## What is read, not proved

* That proc/proc.c's proc_thread_exit is the first sequence: that
  mm_put, fdtable_put and fscontext_put stand between the zombie's
  section and the call of `proc_released_set`, and that this call is
  the mark's only store.
* That proc/proc.c's sys_wait4 reaps a child only where
  `proc_collectable` answered not 0, in the same section of
  proc_lock.
* That a put is what its name says (the mm's is proved,
  proc/mm_thm.lean; the table's and the context's are files/'s).
* That a record's words are 0 when its group is made (proc_new's
  memset) and the record is not used again while a CPU of this
  program is at it: a pid's record is the model's group for one
  life.
* The primitives (proc/exitmark_prims.h).

Assumptions beyond the model. One thread per CPU; the semantics is
sequentially consistent. In the C the two words are written and read
under proc_lock, plain stores under a lock (model/DRF.lean's covered
case), which this program, having no lock, does not carry to x86-TSO.
-/

namespace Proc.Exitmark
open Model
set_option warningAsError true
set_option linter.unusedSimpArgs false

/-! ## The program -/

def cZOMBIE : Expr := .sym "PROC_ZOMBIE" 2

/-- The group's state and its released mark. -/
def stOf (p : Expr) : Ref := Ref.at "st" p
def relOf (p : Expr) : Ref := Ref.at "rel" p
/-- The events: 1 once the group's mm, descriptor table and
filesystem context have been put, and once it has been collected. -/
def mmOf (p : Expr) : Ref := Ref.at "mmput" p
def fdOf (p : Expr) : Ref := Ref.at "fdput" p
def fsOf (p : Expr) : Ref := Ref.at "fsput" p
def colOf (p : Expr) : Ref := Ref.at "col" p

def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: rest => .seq a (seqs rest)
/-- `proc_released_set(p)`: the mark's store. -/
def setS : Stmt := .call "proc_released_put(p)" (.store (relOf (.var "p")) (.lit 1))
/-- `proc_collectable(p)`: `r` is 1 if the group is a zombie whose
mark is set, else 0. -/
def collS : Stmt := seqs
  [ .call "cs = proc_state_get(p)" (.load "cs" (stOf (.var "p"))),
    .call "rl = proc_released_get(p)" (.load "rl" (relOf (.var "p"))),
    .assign "r" (.lit 0),
    .ite (.and (.eq (.var "cs") cZOMBIE) (.ne (.var "rl") (.lit 0))) (.assign "r" (.lit 1)) .skip ]
/-- What every CPU in the proof runs, forever, for any group: the
last thread's exit, or a wait's test and collecting. -/
def test : Stmt :=
  .«while» .tt (seqs
    [ .choose "op" (.lit 2),
      .choose "p" (.lit 65536),
      .ite (.eq (.var "op") (.lit 0))
        (seqs [ .store (stOf (.var "p")) cZOMBIE,
                .store (mmOf (.var "p")) (.lit 1),
                .store (fdOf (.var "p")) (.lit 1),
                .store (fsOf (.var "p")) (.lit 1),
                .call "proc_released_set(p)" setS ])
        (seqs [ .call "r = proc_collectable(p)" collS,
                .ite (.ne (.var "r") (.lit 0)) (.store (colOf (.var "p")) (.lit 1)) .skip ]) ])
def prog : List Instr := compile test 0

/-- The flat program, as a literal. -/
def progL : List Instr :=
    [
      .br .tt 20,   -- 0
      .choose "op" (.lit 2),   -- 1
      .choose "p" (.lit 65536),   -- 2
      .br (.eq (.var "op") (.lit 0)) 10,   -- 3
      .store (Ref.at "st" (.var "p")) (.sym "PROC_ZOMBIE" 2),   -- 4
      .store (Ref.at "mmput" (.var "p")) (.lit 1),   -- 5
      .store (Ref.at "fdput" (.var "p")) (.lit 1),   -- 6
      .store (Ref.at "fsput" (.var "p")) (.lit 1),   -- 7
      .store (Ref.at "rel" (.var "p")) (.lit 1),   -- 8
      .jmp 19,   -- 9
      .load "cs" (Ref.at "st" (.var "p")),   -- 10
      .load "rl" (Ref.at "rel" (.var "p")),   -- 11
      .assign "r" (.lit 0),   -- 12
      .br (.and (.eq (.var "cs") (.sym "PROC_ZOMBIE" 2)) (.ne (.var "rl") (.lit 0))) 16,   -- 13
      .assign "r" (.lit 1),   -- 14
      .jmp 16,   -- 15
      .br (.ne (.var "r") (.lit 0)) 19,   -- 16
      .store (Ref.at "col" (.var "p")) (.lit 1),   -- 17
      .jmp 19,   -- 18
      .jmp 0   -- 19
    ]

theorem prog_eq : prog = progL := by decide
theorem prog_length : progL.length = 20 := by decide

/-! ## The invariant -/

variable {n : Nat} {s : Sys n}

/-- What a CPU knows by its pc: an exiting thread's puts so far (pcs
6 to 8), and a waiter's reading of the mark (pcs 12 to 17). -/
structure CpuOK (g : Store) (c : Cpu) : Prop where
  mm : 6 ≤ c.pc ∧ c.pc ≤ 8 → g "mmput" (c.l "p") = 1
  fd : 7 ≤ c.pc ∧ c.pc ≤ 8 → g "fdput" (c.l "p") = 1
  fs : c.pc = 8 → g "fsput" (c.l "p") = 1
  rl : 12 ≤ c.pc ∧ c.pc ≤ 13 → c.l "rl" ≠ 0 → g "rel" (c.l "p") ≠ 0
  r0 : c.pc = 13 → c.l "r" = 0
  r : 15 ≤ c.pc ∧ c.pc ≤ 16 → c.l "r" ≠ 0 → g "rel" (c.l "p") ≠ 0
  ok : c.pc = 14 ∨ c.pc = 17 → g "rel" (c.l "p") ≠ 0

structure Inv (s : Sys n) : Prop where
  cpu : ∀ c, CpuOK s.g (s.cpu c)
  rel : ∀ i, s.g "rel" i ≠ 0 → s.g "mmput" i = 1 ∧ s.g "fdput" i = 1 ∧ s.g "fsput" i = 1
  col : ∀ i, s.g "col" i ≠ 0 → s.g "rel" i ≠ 0

theorem inv_init : Inv (init n) where
  cpu := fun c => by constructor <;> (intro hh; simp [init] at hh ⊢)
  rel := fun i hh => by simp [init] at hh
  col := fun i hh => by simp [init] at hh

/-- A store of 1, or to the state or the collected word, leaves a
word of the puts and the mark that is 1 at 1. -/
theorem set_one {g : Store} {nm : String} {i v : Nat} {nm' : String} {j : Nat}
    (hv : nm = "st" ∨ nm = "col" ∨ v = 1) (h1 : nm' ≠ "st") (h2 : nm' ≠ "col")
    (h : g nm' j = 1) : g.set nm i v nm' j = 1 := by
  simp only [Store.set_def]; split
  · rename_i e; rcases hv with hv | hv | hv
    · exact absurd (e.1.trans hv) h1
    · exact absurd (e.1.trans hv) h2
    · exact hv
  · exact h

/-- And one that is not 0 not 0. -/
theorem set_nz {g : Store} {nm : String} {i v : Nat} {nm' : String} {j : Nat}
    (hv : nm = "st" ∨ nm = "col" ∨ v = 1) (h1 : nm' ≠ "st") (h2 : nm' ≠ "col")
    (h : g nm' j ≠ 0) : g.set nm i v nm' j ≠ 0 := by
  simp only [Store.set_def]; split
  · rename_i e; rcases hv with hv | hv | hv
    · exact absurd (e.1.trans hv) h1
    · exact absurd (e.1.trans hv) h2
    · omega
  · exact h

/-- Another CPU's store keeps this CPU's clauses. -/
theorem CpuOK.set {g : Store} {c : Cpu} (h : CpuOK g c) (nm : String) (i v : Nat)
    (hv : nm = "st" ∨ nm = "col" ∨ v = 1) : CpuOK (g.set nm i v) c where
  mm := fun hh => set_one hv (by decide) (by decide) (h.mm hh)
  fd := fun hh => set_one hv (by decide) (by decide) (h.fd hh)
  fs := fun hh => set_one hv (by decide) (by decide) (h.fs hh)
  rl := fun hh hr => set_nz hv (by decide) (by decide) (h.rl hh hr)
  r0 := h.r0
  r := fun hh hr => set_nz hv (by decide) (by decide) (h.r hh hr)
  ok := fun hh => set_nz hv (by decide) (by decide) (h.ok hh)

/-! ## The step: proc/sigfatal.lean's tactics -/

set_option hygiene false in
/-- Rewrite the step at the pc `hp` names. -/
macro "sstep" : tactic =>
  `(tactic| (simp only [step, prog_eq, progL, hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
      execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar, Ref.scalar_name,
      Ref.eval_at, Ref.at_name, eq_self, ite_true]))

/-- Open the expressions. -/
macro "evals" : tactic => `(tactic| (try simp only [Expr.eval] at *))

/-- A step that writes no shared word. -/
theorem inv_local (h : Inv s) (k : Fin n) (c' : Cpu) (hc : CpuOK s.g c') :
    Inv { s with cpu := upd s.cpu k c' } where
  cpu := fun c => by
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; exact hc
    · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c
  rel := h.rel
  col := h.col

/-- A store, of 1 or to a word of no clause. -/
theorem inv_store (h : Inv s) (k : Fin n) (c' : Cpu) (nm : String) (i v : Nat)
    (hv : nm = "st" ∨ nm = "col" ∨ v = 1) (hc : CpuOK (s.g.set nm i v) c')
    (hrel : nm = "rel" → s.g "mmput" i = 1 ∧ s.g "fdput" i = 1 ∧ s.g "fsput" i = 1)
    (hcol : nm = "col" → s.g "rel" i ≠ 0) :
    Inv { s with g := s.g.set nm i v, cpu := upd s.cpu k c' } where
  cpu := fun c => by
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]; exact hc
    · simp only [upd_ne _ _ _ _ hck]; exact (h.cpu c).set nm i v hv
  rel := fun j hj => by
    by_cases e : nm = "rel" ∧ j = i
    · obtain ⟨e1, e2⟩ := e; subst e2
      obtain ⟨a, b, c⟩ := hrel e1
      exact ⟨set_one hv (by decide) (by decide) a, set_one hv (by decide) (by decide) b,
        set_one hv (by decide) (by decide) c⟩
    · have hj' : s.g "rel" j ≠ 0 := by
        simp only [Store.set_def] at hj; split at hj
        · rename_i e'; exact absurd ⟨e'.1.symm, e'.2⟩ e
        · exact hj
      obtain ⟨a, b, c⟩ := h.rel j hj'
      exact ⟨set_one hv (by decide) (by decide) a, set_one hv (by decide) (by decide) b,
        set_one hv (by decide) (by decide) c⟩
  col := fun j hj => by
    by_cases e : nm = "col" ∧ j = i
    · obtain ⟨e1, e2⟩ := e; subst e2
      exact set_nz hv (by decide) (by decide) (hcol e1)
    · have hj' : s.g "col" j ≠ 0 := by
        simp only [Store.set_def] at hj; split at hj
        · rename_i e'; exact absurd ⟨e'.1.symm, e'.2⟩ e
        · exact hj
      exact set_nz hv (by decide) (by decide) (h.col j hj')

set_option hygiene false in
/-- The mover's clauses after a step: false at the new pc, or carried. -/
macro "clauses" : tactic =>
  `(tactic| (constructor <;>
      (intros
       (simp only [upd_apply, String.reduceEq, ite_true, ite_false, Store.set_def, false_and,
         and_false, and_true, true_and, eq_self] at *) <;>
       first
         | omega
         | assumption
         | (exact hk.mm (by omega))
         | (exact hk.fd (by omega))
         | (exact hk.fs (by omega))
         | (apply hk.rl (by omega); assumption)
         | (exact hk.r0 (by omega))
         | (apply hk.r (by omega); assumption)
         | (exact hk.ok (by omega))
         | (exact hk.rl (by omega) e)
         | (exact hk.r (by omega) e)
         | (exact absurd (hk.r0 (by omega)) (by assumption))
         | (split <;> first | omega | (exact hk.mm (by omega)) | (exact hk.fd (by omega)) | (exact hk.fs (by omega))))))

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases h20 : 20 ≤ (s.cpu k).pc
  · have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
    simp only [step, hnone]; exact h
  have hk := h.cpu k
  pc_cases (s.cpu k).pc : 20 with hp
  · sstep; evals; refine inv_local h k _ ?_; clauses
  · sstep; evals; refine inv_local h k _ ?_; clauses
  · sstep; evals; refine inv_local h k _ ?_; clauses
  · sstep; evals
    by_cases e : (s.cpu k).l "op" = 0 <;> simp only [e, ite_true, ite_false] <;>
      (refine inv_local h k _ ?_; clauses)
  · sstep; evals
    refine inv_store h k _ _ _ _ (by decide) ?_ (fun e => absurd e (by decide)) (fun e => absurd e (by decide))
    clauses
  · sstep; evals
    refine inv_store h k _ _ _ _ (by decide) ?_ (fun e => absurd e (by decide)) (fun e => absurd e (by decide))
    clauses
  · sstep; evals
    refine inv_store h k _ _ _ _ (by decide) ?_ (fun e => absurd e (by decide)) (fun e => absurd e (by decide))
    clauses
  · sstep; evals
    refine inv_store h k _ _ _ _ (by decide) ?_ (fun e => absurd e (by decide)) (fun e => absurd e (by decide))
    clauses
  · sstep; evals
    refine inv_store h k _ _ _ _ (by decide) ?_ (fun _ => ⟨hk.mm (by omega), hk.fd (by omega), hk.fs hp⟩) (fun e => absurd e (by decide))
    clauses
  · sstep; evals; refine inv_local h k _ ?_; clauses
  · sstep; evals; refine inv_local h k _ ?_; clauses
  · sstep; evals; refine inv_local h k _ ?_; clauses
  · sstep; evals; refine inv_local h k _ ?_; clauses
  · sstep; evals
    by_cases e1 : (s.cpu k).l "cs" = 2 <;> by_cases e : (s.cpu k).l "rl" = 0 <;>
      simp only [e1, e, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and, ite_true, ite_false] <;>
      (refine inv_local h k _ ?_; clauses)
  · sstep; evals; refine inv_local h k _ ?_; clauses
  · sstep; evals; refine inv_local h k _ ?_; clauses
  · sstep; evals
    by_cases e : (s.cpu k).l "r" = 0 <;>
      simp only [e, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and, ite_true, ite_false] <;>
      (refine inv_local h k _ ?_; clauses)
  · sstep; evals
    refine inv_store h k _ _ _ _ (by decide) ?_ (fun e => absurd e (by decide)) (fun _ => hk.ok (Or.inr hp))
    clauses
  · sstep; evals; refine inv_local h k _ ?_; clauses
  · sstep; evals; refine inv_local h k _ ?_; clauses
  · omega

theorem mark_inv {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## The theorems -/

/-- A group marked released has had its mm, its descriptor table and
its filesystem context put. -/
theorem released_after {s : Sys n} (h : Reach prog (init n) s) (i : Nat)
    (hr : s.g "rel" i ≠ 0) :
    s.g "mmput" i = 1 ∧ s.g "fdput" i = 1 ∧ s.g "fsput" i = 1 :=
  (mark_inv h).rel i hr

/-- A group that has been collected was marked released, so its three
puts were made before the collecting. -/
theorem collect_follows_release {s : Sys n} (h : Reach prog (init n) s) (i : Nat)
    (hc : s.g "col" i ≠ 0) :
    s.g "rel" i ≠ 0 ∧ s.g "mmput" i = 1 ∧ s.g "fdput" i = 1 ∧ s.g "fsput" i = 1 :=
  ⟨(mark_inv h).col i hc, (mark_inv h).rel i ((mark_inv h).col i hc)⟩

/-- `proc_collectable`'s answer: while a CPU holds an answer that is
not 0 (from the function's last instruction to the caller's test of
it, pcs 15 and 16), and at the collecting itself (pc 17), the group
asked about is marked released and its three puts are made. -/
theorem collectable_released {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (15 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 16 ∧ (s.cpu c).l "r" ≠ 0) ∨ (s.cpu c).pc = 17) :
    s.g "rel" ((s.cpu c).l "p") ≠ 0 ∧ s.g "mmput" ((s.cpu c).l "p") = 1 ∧
    s.g "fdput" ((s.cpu c).l "p") = 1 ∧ s.g "fsput" ((s.cpu c).l "p") = 1 := by
  have hI := mark_inv h
  have hr : s.g "rel" ((s.cpu c).l "p") ≠ 0 := by
    rcases hpc with ⟨h1, h2, h3⟩ | h1
    · exact (hI.cpu c).r ⟨h1, h2⟩ h3
    · exact (hI.cpu c).ok (Or.inr h1)
  exact ⟨hr, hI.rel _ hr⟩

/-- At the mark's store (`proc_released_put`, pc 8) the three puts of
the group are made. -/
theorem set_after_puts {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hpc : (s.cpu c).pc = 8) :
    s.g "mmput" ((s.cpu c).l "p") = 1 ∧ s.g "fdput" ((s.cpu c).l "p") = 1 ∧
    s.g "fsput" ((s.cpu c).l "p") = 1 :=
  ⟨((mark_inv h).cpu c).mm (by omega), ((mark_inv h).cpu c).fd (by omega),
    ((mark_inv h).cpu c).fs hpc⟩

/-- No step undoes a put, clears a mark, revives a zombie or
uncollects a group: a word that is not 0 stays so. -/
theorem stays (s : Sys n) (k : Fin n) (v : Nat) (nm : String) (i : Nat)
    (hne : s.g nm i ≠ 0) : (step prog s k v).g nm i ≠ 0 := by
  by_cases h20 : 20 ≤ (s.cpu k).pc
  · have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
    simp only [step, hnone]; exact hne
  pc_cases (s.cpu k).pc : 20 with hp
  all_goals first
    | omega
    | (sstep; evals
       first
         | exact hne
         | (split <;> exact hne)
         | (simp only [Store.set_def]; split
            · omega
            · exact hne))

/-- info: 'Proc.Exitmark.released_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms released_after
/-- info: 'Proc.Exitmark.collect_follows_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms collect_follows_release
/-- info: 'Proc.Exitmark.collectable_released' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms collectable_released
/-- info: 'Proc.Exitmark.set_after_puts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_after_puts
/-- info: 'Proc.Exitmark.stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stays

end Proc.Exitmark
