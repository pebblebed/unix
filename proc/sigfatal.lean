-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics
import concurrency.adaptive_spec

/-!
# proc/sigfatal.lean

The group's fatal signal (proc/INVARIANTS.md, "Signals"): the word
`p->pending` that a group dies with, written in `model/Lang.lean`,
proved against `model/Sem.lean`, and printed to `sigfatal.c` by
`sigfatal_gen.lean`; proc/sigfatal_sim.py runs it on random
interleavings first. Until this module the write was a line of
trusted C in proc/signal.c's make_fatal.

    sig_fatal_set(p, sig)   the word read; if it is 0 and sig is a
                            signal (1 to NSIG), sig stored. The first
                            fatal signal is kept.

The word is `pf[p]`, one per group. It is read and written whole, as
proc/sigmask.lean's mask is; here other CPUs write it too, so the
call is made with proc_lock held, which is the caller's to do
(proc/signal.c, trusted): the test takes the lock around it, by the
adaptive lock's specification (concurrency/adaptive_spec.lean), as
proc/sigtake.lean's does. The C reaches the word through two
primitives named by a `call`'s text with the word's load or store as
its body (proc/sigfatal_prims.h): `sig_fatal_get` and
`sig_fatal_put`. The test for a signal is the function's own, so the
proof asks nothing of the caller's `sig`, as sigmask_clean asks
nothing of a set.

The test program. Every CPU is a thread of some group and, forever,
one of: outside the lock, a read of any group's word (proc/signal.c's
leaving(), an acquire load); under the lock, `sig_fatal_set` for any
group and any number.

## What is proved

In every reachable state of any number of CPUs:

* `lock_exclusive`: no two CPUs hold proc_lock.
* `put_found_zero`: at the store (`sig_fatal_put`) the CPU holds
  proc_lock, the word it read is 0 and is still 0, and the value is a
  signal, 1 to NSIG.
* `only_put`: no other instruction of the program writes the word.
* `fatal_set`: a step that changes a group's word is that store: the
  word was 0, and becomes the sig of the call that found it 0, which
  is 1 to NSIG.
* `fatal_stays`: a word that is not 0 never changes again.

## What is read, not proved

* That the callers hold proc_lock (proc/signal.c's make_fatal), and
  that the other writes of `p->pending`, proc/proc.c's
  proc_fault_exit, post_signal and kill_thread, are this function's
  text: the same test and store under the lock. They are proc.c's
  (P2's tree row) and are not yet calls of it.
* That nothing else writes `p->pending`: a group's record starts
  zeroed (proc/proc.c's proc_new) and the word is never cleared.
* The primitives: `sig_fatal_get` reads the word, `sig_fatal_put`
  stores the value it is given (proc/sigfatal_prims.h).

Assumptions beyond the model. One thread per CPU; the semantics is
sequentially consistent. The read outside the lock (leaving(), an
acquire load of a word written under the lock by a release store) is
model/DRF.lean's open case, as for sigmask: its discipline covers
words read and written under the lock only, and the x86-TSO form of
this module is owed.
-/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Sigfatal
open Model
open Concurrency.Adaptive (initCpu)
open Concurrency.Adaptive.Spec (absAcquire absRelease)

/-! ## The program -/

def nsig1 : Expr := .sym "NSIG + 1" 65
/-- proc_lock, as the adaptive lock's specification names a lock. -/
def lockSym : Expr := .sym "&proc_lock" 1

/-- The group's fatal signal. -/
def pfOf (p : Expr) : Ref := Ref.at "pf" p

def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: rest => .seq a (seqs rest)

/-- `sig_fatal_set(p, sig)`: the word read; if it is 0 and `sig` is a
signal, `sig` stored. -/
def setS : Stmt := seqs
  [ .call "pd = sig_fatal_get(p)" (.load "pd" (pfOf (.var "p"))),
    .ite (.and (.eq (.var "pd") (.lit 0)) (.and (.lt (.lit 0) (.var "sig")) (.lt (.var "sig") nsig1)))
      (.call "sig_fatal_put(p, sig)" (.store (pfOf (.var "p")) (.var "sig")))
      .skip ]

/-- What every CPU in the proof runs, forever: a read of a group's
word outside the lock, or `sig_fatal_set` under it, for any group and
any number. -/
def test (acq rel : Stmt) : Stmt :=
  let lock : Stmt := .seq (.assign "l" lockSym) (.call "adaptive_acquire(&proc_lock)" acq)
  let unlock : Stmt := .call "adaptive_release(&proc_lock)" rel
  .seq initCpu
  (.«while» .tt (seqs
    [ .choose "op" (.lit 2),
      .choose "p" (.lit 65536),
      .choose "sig" (.lit 66),
      .ite (.eq (.var "op") (.lit 0))
        (.load "rd" (pfOf (.var "p")))
        (seqs [ lock, .call "sig_fatal_set(p, sig)" setS, unlock ]) ]))

/-- The program the proofs are of: the lock by its specification. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

/-- The flat program, as a literal. -/
def progL : List Instr :=
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 24,   -- 2
      .choose "op" (.lit 2),   -- 3
      .choose "p" (.lit 65536),   -- 4
      .choose "sig" (.lit 66),   -- 5
      .br (.eq (.var "op") (.lit 0)) 9,   -- 6
      .load "rd" (Ref.at "pf" (.var "p")),   -- 7
      .jmp 23,   -- 8
      .assign "l" (.sym "&proc_lock" 1),   -- 9
      .assign "me" .cpu,   -- 10
      .load "self" (Ref.at "current" (.var "me")),   -- 11
      .br .tt 18,   -- 12
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 13
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 17,   -- 14
      .jmp 18,   -- 15
      .jmp 17,   -- 16
      .jmp 12,   -- 17
      .load "pd" (Ref.at "pf" (.var "p")),   -- 18
      .br (.and (.eq (.var "pd") (.lit 0)) (.and (.lt (.lit 0) (.var "sig")) (.lt (.var "sig") (.sym "NSIG + 1" 65)))) 22,   -- 19
      .store (Ref.at "pf" (.var "p")) (.var "sig"),   -- 20
      .jmp 22,   -- 21
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 22
      .jmp 2   -- 23
    ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

set_option maxRecDepth 16000 in
theorem prog_length : progL.length = 24 := by decide

/-! ## The invariant -/

variable {n : Nat} {s : Sys n}

/-- This CPU's thread owns proc_lock: from the successful CAS to the
release. -/
def holdsA (c : Cpu) : Prop :=
  (c.pc = 14 ∧ c.l "old" = 0) ∨ c.pc = 15 ∨ (18 ≤ c.pc ∧ c.pc ≤ 22)

/-- What a CPU's locals say by its pc alone. -/
def Loc (c : Cpu) : Prop :=
  (10 ≤ c.pc ∧ c.pc ≤ 22 → c.l "l" = 1) ∧
  (c.pc = 11 → c.l "me" = c.id) ∧
  (12 ≤ c.pc ∧ c.pc ≤ 17 → c.l "self" = c.id + 1) ∧
  (c.pc = 20 → c.l "pd" = 0 ∧ 1 ≤ c.l "sig" ∧ c.l "sig" ≤ 64)

structure CpuOK (g : Store) (c : Cpu) : Prop where
  loc : Loc c
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  holds : holdsA c → g "owner" 1 = c.id + 1
  /-- What the holder read of the word is what is there. -/
  lpd : c.pc = 19 ∨ c.pc = 20 → c.l "pd" = g "pf" (c.l "p")

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  cpu : ∀ c, CpuOK s.g (s.cpu c)

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by
    constructor
    case loc => simp [Loc, init]
    all_goals (intro hh; simp [init, holdsA] at hh ⊢)

/-- Another CPU's step keeps this CPU's clauses if it leaves alone
this CPU's `current` word and, while this CPU holds the lock, the
owner word and the groups' words. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hcur : g' "current" c.id = g "current" c.id)
    (hown : holdsA c → g' "owner" 1 = g "owner" 1)
    (hpf : holdsA c → ∀ i, g' "pf" i = g "pf" i) :
    CpuOK g' c where
  loc := h.loc
  cur := fun hp => by rw [hcur]; exact h.cur hp
  holds := fun hh => by rw [hown hh]; exact h.holds hh
  lpd := fun hh => by
    have hA : holdsA c := Or.inr (Or.inr (by omega))
    rw [hpf hA]; exact h.lpd hh

/-- A store by another CPU: to a word of no clause, or to another's
`current`, or to a word only the lock's holder reads while this CPU
does not hold it. -/
theorem CpuOK.set {g : Store} {c : Cpu} (h : CpuOK g c) (nm : String) (i v : Nat)
    (hcur : nm = "current" → i ≠ c.id)
    (hown : nm = "owner" → ¬ holdsA c) (hpf : nm = "pf" → ¬ holdsA c) :
    CpuOK (g.set nm i v) c := by
  refine h.frame ?_ ?_ ?_
  · simp only [Store.set_def]; split
    · rename_i e; exact absurd e.2.symm (hcur e.1.symm)
    · rfl
  · intro hA; simp only [Store.set_def]; split
    · rename_i e; exact absurd hA (hown e.1.symm)
    · rfl
  · intro hA j; simp only [Store.set_def]; split
    · rename_i e; exact absurd hA (hpf e.1.symm)
    · rfl

theorem ids_upd' (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id) :
    ∀ c, (upd s.cpu k c' c).id = c.val := by
  intro c; by_cases hck : c = k
  · subst hck; simp [upd_same, hid, h.ids]
  · simp [upd_ne _ _ _ _ hck, h.ids]

theorem id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) : (s.cpu c).id ≠ (s.cpu k).id := by
  rw [h.ids, h.ids]; exact fun e => hck (Fin.ext e)

/-- Two holders of proc_lock are one CPU. -/
theorem mutex (h : Inv s) (c c' : Fin n) (hc : holdsA (s.cpu c)) (hc' : holdsA (s.cpu c')) :
    c = c' := by
  have h1 := (h.cpu c).holds hc
  have h2 := (h.cpu c').holds hc'
  rw [h2, h.ids, h.ids] at h1
  exact Fin.ext (by omega)

/-! ## The step: proc/sigtake_step.lean's tactics -/

set_option hygiene false in
/-- Rewrite the step at the pc `hp` names; the expressions are opened
after the branch is split (`evals`). -/
macro "sstep" : tactic =>
  `(tactic| (simp only [step, prog_eq, progL, hp, List.getElem?_cons_succ, List.getElem?_cons_zero,
      execInstr, Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne, Ref.eval, Ref.scalar, Ref.at, Ref.eval_scalar, Ref.scalar_name,
      Ref.eval_at, Ref.at_name, eq_self, ite_true]))

/-- Open the expressions, in the goal and in the branch's hypothesis. -/
macro "evals" : tactic => `(tactic| (try simp only [Expr.eval] at *))

set_option hygiene false in
/-- The mover's locals at its pc, as facts. -/
macro "loc_facts" : tactic =>
  `(tactic| (have hl := hk.loc
             simp only [Loc, hp, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
               and_false, true_implies, false_implies, implies_true, and_self, or_self,
               or_false, false_or, or_true, true_or] at hl))

/-- The mover's `Loc` after its step. -/
macro "loc_tail" : tactic =>
  `(tactic| (
      simp only [Loc, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true,
                 false_and, and_false, true_implies, false_implies, implies_true, and_self,
                 or_self, or_false, false_or, or_true, true_or]
        <;> (try simp only [upd_apply, String.reduceEq, ite_true, ite_false] at *)
        <;> (try split)
        <;> (try simp only [and_true, true_and])
        <;> (first | omega | trivial)))

set_option hygiene false in
/-- A clause the step neither establishes nor needs to argue: its
premise is false at the new pc, or it held before with the same
conclusion. -/
macro "carry " f:ident : tactic =>
  `(tactic| (
      intro hh
      (try simp only [hp, holdsA, upd_apply, String.reduceEq, ite_true, ite_false, Nat.reduceAdd,
                      Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and, and_false,
                      or_false, false_or, or_true, true_or, and_self, or_self, Store.set_def] at hh ⊢)
        <;> first
          | (exfalso; omega)
          | (refine hk.$f ?_ <;> (first | omega | (simp only [hp, holdsA, eq_self, true_or, or_true, true_and, and_true] <;> omega)))
          | (intros; exfalso; omega)))

macro "carry_any" : tactic =>
  `(tactic| first | carry cur | carry holds | carry lpd)

set_option hygiene false in
/-- A pc that writes no shared word and whose clauses all carry. -/
macro "plain_pc" : tactic =>
  `(tactic| (
      have hk := h.cpu k
      loc_facts
      sstep
      (try split) <;> (
        evals
        refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
        by_cases hck : c = k
        · rw [hck]; simp only [upd_same]
          constructor
          case loc => loc_tail
          all_goals carry_any
        · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c)))

set_option hygiene false in
/-- The mover after its step, every clause carried. -/
macro "mover_carry" : tactic =>
  `(tactic| (rw [hck]; simp only [upd_same]
             constructor
             case loc => loc_tail
             all_goals carry_any))

set_option hygiene false in
/-- Another CPU when the lock's holder stores: it does not hold. -/
macro "other_unheld" : tactic =>
  `(tactic| (simp only [upd_ne _ _ _ _ hck]
             have hnA : ¬ holdsA (s.cpu c) := fun hA => hck (mutex h c k hA hkA)
             exact (h.cpu c).set _ _ _ (by simp) (fun _ => hnA) (fun _ => hnA)))

set_option hygiene false in
/-- A store by the lock's holder to a group's word or the owner word:
no clause of the mover's survives its pc, no other CPU holds. -/
macro "held_store" : tactic =>
  `(tactic| (
      have hk := h.cpu k
      have hkA : holdsA (s.cpu k) := Or.inr (Or.inr (by omega))
      loc_facts
      sstep
      evals
      refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
      by_cases hck : c = k
      · mover_carry
      · other_unheld))

theorem st0 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 0) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case cur => intro _; simp only [Store.set_def, and_self, ite_true]
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]
    exact (h.cpu c).set _ _ _ (fun _ => (id_ne h hck).symm) (by simp) (by simp)

theorem st1 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 1) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
  by_cases hck : c = k
  · mover_carry
  · simp only [upd_ne _ _ _ _ hck]
    exact (h.cpu c).set _ _ _ (by simp) (by simp) (by simp)

theorem st11 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 11) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  have hc1 := hk.cur (by omega)
  rw [← hl.2] at hc1
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
  by_cases hck : c = k
  · mover_carry
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st13 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 13) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  obtain ⟨hl1, hl2⟩ := hl
  sstep
  evals
  simp only [hl1, hl2]
  by_cases e : s.g "owner" 1 = 0
  · simp only [e, ite_true]
    refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
    by_cases hck : c = k
    · rw [hck]; simp only [upd_same]
      constructor
      case loc => loc_tail
      case holds => intro _; simp only [Store.set_def, and_self, ite_true]
      all_goals carry_any
    · simp only [upd_ne _ _ _ _ hck]
      have hnA : ¬ holdsA (s.cpu c) := fun hA => by
        have := (h.cpu c).holds hA; omega
      exact (h.cpu c).set _ _ _ (by simp) (fun _ => hnA) (by simp)
  · simp only [e, ite_false]
    refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
    by_cases hck : c = k
    · mover_carry
    · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

/-- The holder's read of the word. -/
theorem st18 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 18) :
    Inv (step prog s k v) := by
  have hk := h.cpu k
  loc_facts
  sstep
  evals
  refine ⟨ids_upd' h k _ rfl, fun c => ?_⟩
  by_cases hck : c = k
  · rw [hck]; simp only [upd_same]
    constructor
    case loc => loc_tail
    case lpd => intro _; simp only [upd_apply, String.reduceEq, ite_true, ite_false]
    all_goals carry_any
  · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c

theorem st20 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 20) :
    Inv (step prog s k v) := by held_store

theorem st22 (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) (hp : (s.cpu k).pc = 22) :
    Inv (step prog s k v) := by held_store

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step prog s k v) := by
  by_cases h24 : 24 ≤ (s.cpu k).pc
  · have hnone : prog[(s.cpu k).pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; rw [prog_length]; omega
    simp only [step, hnone]; exact h
  pc_cases (s.cpu k).pc : 24 with hp
  · exact st0 s k v h hp
  · exact st1 s k v h hp
  · plain_pc
  · plain_pc
  · plain_pc
  · plain_pc
  · plain_pc
  · plain_pc
  · plain_pc
  · plain_pc
  · plain_pc
  · exact st11 s k v h hp
  · plain_pc
  · exact st13 s k v h hp
  · plain_pc
  · plain_pc
  · plain_pc
  · plain_pc
  · exact st18 s k v h hp
  · plain_pc
  · exact st20 s k v h hp
  · plain_pc
  · exact st22 s k v h hp
  · plain_pc
  · omega

theorem fatal_inv {s : Sys n} (h : Reach prog (init n) s) : Inv s :=
  Reach.inv inv_init (fun s k v hs => inv_step s k v hs) h

/-! ## The theorems -/

/-- No two CPUs hold proc_lock. -/
theorem lock_exclusive {s : Sys n} (h : Reach prog (init n) s) (c c' : Fin n)
    (hc : holdsA (s.cpu c)) (hc' : holdsA (s.cpu c')) : c = c' :=
  mutex (fatal_inv h) c c' hc hc'

/-- At the store (`sig_fatal_put`, pc 20) the CPU holds proc_lock,
the word it read is 0 and is 0 still, and the value is a signal. -/
theorem put_found_zero {s : Sys n} (h : Reach prog (init n) s) (c : Fin n)
    (hs : (s.cpu c).pc = 20) :
    holdsA (s.cpu c) ∧ s.g "owner" 1 = (s.cpu c).id + 1 ∧ (s.cpu c).l "pd" = 0 ∧
    s.g "pf" ((s.cpu c).l "p") = 0 ∧ 1 ≤ (s.cpu c).l "sig" ∧ (s.cpu c).l "sig" ≤ 64 := by
  have hc := (fatal_inv h).cpu c
  have hA : holdsA (s.cpu c) := Or.inr (Or.inr (by omega))
  have hl := hc.loc
  simp only [Loc, hs, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, and_true, false_and,
    and_false, true_implies, false_implies, implies_true, and_self] at hl
  have e := hc.lpd (Or.inr hs)
  obtain ⟨_, h1, h2, h3⟩ := hl
  exact ⟨hA, hc.holds hA, h1, by rw [← e, h1], h2, h3⟩

/-- An instruction that writes no group's word. -/
def noPf : Option Instr → Bool
  | some (.store r _) => r.name != "pf"
  | some (.xchg _ r _) => r.name != "pf"
  | some (.cas _ r _ _) => r.name != "pf"
  | some (.fetchAdd _ r _) => r.name != "pf"
  | _ => true

/-- Every instruction but the store at pc 20 writes no group's word. -/
theorem only_put : ∀ pc, pc ≠ 20 → noPf prog[pc]? = true := by
  intro pc hpc
  rw [prog_eq]
  by_cases hl : pc < 24
  · revert hpc
    have : ∀ i : Fin 24, i.val ≠ 20 → noPf progL[i.val]? = true := by decide
    exact this ⟨pc, hl⟩
  · rw [List.getElem?_eq_none (by rw [prog_length]; omega)]; rfl

/-- A step at such an instruction leaves every group's word as it was. -/
theorem step_noPf (s : Sys n) (k : Fin n) (v i : Nat) (h : noPf prog[(s.cpu k).pc]? = true) :
    (step prog s k v).g "pf" i = s.g "pf" i := by
  unfold step
  cases hi' : prog[(s.cpu k).pc]? with
  | none => rfl
  | some ins =>
    rw [hi'] at h
    cases ins <;> simp only [noPf, bne_iff_ne, ne_eq] at h <;> simp only [execInstr] <;> try rfl
    all_goals first
      | (simp only [Store.set_def]; split
         · rename_i e; exact absurd e.1.symm h
         · rfl)
      | (split <;> (try rfl) <;> simp only [Store.set_def]; split
         · rename_i e; exact absurd e.1.symm h
         · rfl)

/-- A step that changes a group's word is the store of a call that
found it 0, under proc_lock, and writes that call's `sig`, a signal. -/
theorem fatal_set {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (v i : Nat)
    (hch : (step prog s k v).g "pf" i ≠ s.g "pf" i) :
    (s.cpu k).pc = 20 ∧ holdsA (s.cpu k) ∧ i = (s.cpu k).l "p" ∧ s.g "pf" i = 0 ∧
    (step prog s k v).g "pf" i = (s.cpu k).l "sig" ∧
    1 ≤ (s.cpu k).l "sig" ∧ (s.cpu k).l "sig" ≤ 64 := by
  by_cases hp : (s.cpu k).pc = 20
  · obtain ⟨hA, _, _, hz, h1, h2⟩ := put_found_zero h k hp
    have hst : (step prog s k v).g = s.g.set "pf" ((s.cpu k).l "p") ((s.cpu k).l "sig") := by
      sstep; evals
    rw [hst] at hch ⊢
    simp only [Store.set_def, eq_self, true_and] at hch ⊢
    by_cases hi : i = (s.cpu k).l "p"
    · subst hi
      exact ⟨hp, hA, rfl, hz, by simp, h1, h2⟩
    · simp only [hi, ite_false] at hch; exact absurd rfl hch
  · exact absurd (step_noPf s k v i (only_put _ hp)) hch

/-- A group's fatal signal, once set, never changes again. -/
theorem fatal_stays {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (v i : Nat)
    (hne : s.g "pf" i ≠ 0) : (step prog s k v).g "pf" i = s.g "pf" i :=
  Classical.byContradiction fun hch => hne (fatal_set h k v i hch).2.2.2.1

/-- info: 'Proc.Sigfatal.fatal_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fatal_set
/-- info: 'Proc.Sigfatal.fatal_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fatal_stays

end Proc.Sigfatal
