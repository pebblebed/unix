-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.xcall2
import concurrency.xcall_tso
import model.Run

/-!
# concurrency/xcall2_tso.lean

The second family's cross-call under x86-TSO (PLAN.md, "Cross-calls,
realised"; "In flight", row C2, grain C2.5). concurrency/xcall_tso.lean
is the first family's and is the model of this module: its theorems
here under their names, over concurrency/xcall2.lean's program, with
the pcs moved by C2.2's table.

## How

The brief was to port xcall_tso.lean, model/Wait.lean's obligations
and all, by the pc table. They are not re-proved. The two new
instructions are `prim`s, and under model/TSO.lean a `prim` neither
stores nor drains: it moves the pc and nothing else, as under SC. So
xcall2.lean's stutter refinement holds of the TSO machine as it holds
of the SC one, with the buffers kept: every state this program's TSO
machine reaches is one xcall.lean's TSO machine reaches, with the
same memory, the same buffers and the same locals, each pc mapped by
`new2old` (`reachT_old`). A step at one of the two fresh pcs is no
step there (a stutter); any other step is the same instruction at the
mapped pc, its jump targets mapped (`okAt`, checked by `decide` over
the 70 instructions); a flush is a flush. xcall_tso.lean's theorems,
which are about every TSO-reachable state of the first program, then
read back here, the way xcall2.lean reads xcall.lean's.

What is proved, for every TSO-reachable state `T` of up to 4096 agents
(pcs as xcall2.lean's: the call 13 to 51, the count 18 and 19, the
link's store 23, the return 52; a drain's pcs through `dq`, the walk 36
to 45, the handler's call 44, the acknowledgement 45):

* `xcall_view`: an SC-reachable state with `T`'s memory as drained and
  `T`'s agents up to a drain's spin, as xcall_tso.lean's, but of
  xcall.lean's program, the agents read at `new2old` of their pcs (the
  SC state of this program is not constructed: the refinement runs one
  way). The theorems below are of `T` itself.
* `run_owed_tso`, `push_fresh_tso`, `no_use_after_return_tso` (the spin
  on a link included), `wait_covers_tso`, `count_eq_tso`,
  `pending_has_linker_tso`, `spin_waits_tso`: xcall_tso.lean's, their
  statements unweakened, at the moved pcs.
* `return_drained`: an initiator at its return (pc 52) that counted a
  mailbox has an empty store buffer.

What it does not cover: xcall_tso.lean's list, unchanged (the C11
orders of the emitted code and weaker architectures, a buffer flushed
in bounded time, the handlers, and a stub's buffer, which is
concurrency/xcall2_tso_irq.lean's).
-/

set_option warningAsError true

namespace Concurrency.XCall2
open Model Model.Wait
open Concurrency.XCall (owed)

variable {n : Nat}

/-! ## The table, as the TSO machine reads it -/

/-- What pc `p` of program `P` is to pc `new2old p` of program `Q`: a
`prim` that the map stutters over, or the same instruction with its
jump targets mapped and, where it falls through, the next pc mapped to
the next. Neither has a context switch. -/
def okAt (P Q : List Instr) (p : Nat) : Bool :=
  match P[p]? with
  | none => Q[new2old p]? == none
  | some (.br c t) =>
      decide (Q[new2old p]? = some (.br c (new2old t))) && new2old (p + 1) == new2old p + 1
  | some (.jmp t) => decide (Q[new2old p]? = some (.jmp (new2old t)))
  | some (.prim x) =>
      new2old (p + 1) == new2old p ||
        (decide (Q[new2old p]? = some (.prim x)) && new2old (p + 1) == new2old p + 1)
  | some (.switch _ _) => false
  | some (.ctxinit _ _) => false
  | some ins => decide (Q[new2old p]? = some ins) && new2old (p + 1) == new2old p + 1

set_option maxRecDepth 8000 in
theorem ok_lt : ∀ p, p < 70 → okAt prog XCall.prog p = true := by
  rw [prog_eq, XCall.prog_eq]; decide +kernel

set_option maxRecDepth 8000 in
theorem xprog_length : XCall.prog.length = 68 := by rw [XCall.prog_eq]; rfl

theorem ok_all (p : Nat) : okAt prog XCall.prog p = true := by
  by_cases hp : p < 70
  · exact ok_lt p hp
  · have h1 : prog[p]? = none := List.getElem?_eq_none (by rw [prog_length]; omega)
    have h2 : XCall.prog[new2old p]? = none :=
      List.getElem?_eq_none (by rw [xprog_length]; simp only [new2old]; (repeat' split) <;> omega)
    simp [okAt, h1, h2]

/-! ## The refinement -/

/-- A TSO state of this program seen as one of xcall.lean's: every pc
mapped by `new2old`, memory, buffers and contexts as they are. -/
def oldT (T : SysT n) : SysT n := { T with cpu := fun c => absC (T.cpu c) }

@[simp] theorem oldT_g (T : SysT n) : (oldT T).g = T.g := rfl
@[simp] theorem oldT_buf (T : SysT n) : (oldT T).buf = T.buf := rfl
@[simp] theorem oldT_cpu (T : SysT n) (c : Fin n) : (oldT T).cpu c = absC (T.cpu c) := rfl
@[simp] theorem oldT_view_g (T : SysT n) : (oldT T).view.g = T.view.g := rfl

@[simp] theorem eval_setpc (c : Cpu) (q : Nat) (e : Expr) :
    e.eval { pc := q, id := c.id, l := c.l } = e.eval c := by
  cases c; exact Run.Expr.eval_pc _ _ _ _ e
@[simp] theorem reval_setpc (c : Cpu) (q : Nat) (r : Ref) :
    r.eval { pc := q, id := c.id, l := c.l } = r.eval c := by
  cases c; exact Run.Ref.eval_pc _ _ _ _ r
@[simp] theorem ceval_setpc (c : Cpu) (q : Nat) (k : Cond) :
    k.eval { pc := q, id := c.id, l := c.l } = k.eval c := by
  cases c; exact Run.Cond.eval_pc _ _ _ _ k

@[simp] theorem absC_l (c : Cpu) : (absC c).l = c.l := rfl
@[simp] theorem absC_id (c : Cpu) : (absC c).id = c.id := rfl
@[simp] theorem absC_pc (c : Cpu) : (absC c).pc = new2old c.pc := rfl

/-- An instruction that falls through runs the same from the mapped
pc, to the mapped next pc. -/
theorem execT_abs (g : Store) (b : Buf) (c : Cpu) (v : Nat) (ins : Instr)
    (hb : ∀ k t, ins ≠ .br k t) (hj : ∀ t, ins ≠ .jmp t)
    (hpc : new2old (c.pc + 1) = new2old c.pc + 1) :
    execT g b (absC c) v ins =
      ((execT g b c v ins).1, (execT g b c v ins).2.1, absC (execT g b c v ins).2.2) := by
  cases ins with
  | br k t => exact absurd rfl (hb k t)
  | jmp t => exact absurd rfl (hj t)
  | _ => simp [execT, absC, hpc]

theorem upd_self {α : Type} {m : Nat} (f : Fin m → α) (i : Fin m) : upd f i (f i) = f := by
  funext j; by_cases h : j = i <;> simp [h]

theorem oldT_ext {A B : SysT n} (hg : A.g = B.g) (hc : A.cpu = B.cpu) (hb : A.buf = B.buf)
    (hx : A.ctx = B.ctx) : A = B := by
  cases A; cases B; simp only at hg hc hb hx; subst hg hc hb hx; rfl

theorem oldT_upd (T : SysT n) (i : Fin n) (c : Cpu) :
    (fun j => absC (upd T.cpu i c j)) = upd (fun j => absC (T.cpu j)) i (absC c) := by
  funext j; by_cases h : j = i <;> simp [h]

/-- **A step of this program is a stutter or the same step of
xcall.lean's**, on the mapped state. -/
theorem stepT_old (T : SysT n) (i : Fin n) (v : Nat) :
    oldT (stepT prog T i v) = oldT T ∨
      oldT (stepT prog T i v) = stepT XCall.prog (oldT T) i v := by
  have hok := ok_all (T.cpu i).pc
  unfold okAt at hok
  rcases hins : prog[(T.cpu i).pc]? with _ | ins
  · left; simp [stepT, hins]
  · rw [hins] at hok
    have hO : ((oldT T).cpu i).pc = new2old (T.cpu i).pc := rfl
    -- a matched instruction: both steps through `stepT_exec`
    have both : ∀ insA, XCall.prog[new2old (T.cpu i).pc]? = some insA →
        (∀ a b, ins ≠ .switch a b) → (∀ t p, ins ≠ .ctxinit t p) →
        (∀ a b, insA ≠ .switch a b) → (∀ t p, insA ≠ .ctxinit t p) →
        (execT T.g (T.buf i) (absC (T.cpu i)) v insA =
          ((execT T.g (T.buf i) (T.cpu i) v ins).1, (execT T.g (T.buf i) (T.cpu i) v ins).2.1,
            absC (execT T.g (T.buf i) (T.cpu i) v ins).2.2)) →
        oldT (stepT prog T i v) = stepT XCall.prog (oldT T) i v := by
      intro insA hA h1 h2 h3 h4 he
      rw [stepT_exec prog T i v hins h1 h2, stepT_exec XCall.prog (oldT T) i v (by rw [hO]; exact hA) h3 h4]
      simp only [oldT_g, oldT_buf]
      rw [show (oldT T).cpu i = absC (T.cpu i) from rfl, he]
      refine oldT_ext rfl ?_ rfl rfl
      exact oldT_upd T i _
    cases ins with
    | switch a b => simp at hok
    | ctxinit t p => simp at hok
    | br k t =>
      right
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨hA', hpc⟩ := hok
      refine both _ hA' (by simp) (by simp) (by simp) (by simp) ?_
      simp only [execT, absC, ceval_setpc, Prod.mk.injEq, true_and]
      split <;> simp [hpc]
    | jmp t =>
      right
      simp only [decide_eq_true_eq] at hok
      exact both _ hok (by simp) (by simp) (by simp) (by simp) (by simp [execT, absC])
    | prim x =>
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with hst | ⟨hA', hpc⟩
      · left
        rw [stepT_exec prog T i v hins (by simp) (by simp)]
        refine oldT_ext rfl ?_ (by simp only [execT]; exact upd_self T.buf i) rfl
        simp only [execT]
        show (fun j => absC (upd T.cpu i _ j)) = _
        rw [oldT_upd]
        funext j; by_cases h : j = i
        · subst h; simp [absC, hst]
        · simp [h]
      · right
        exact both _ hA' (by simp) (by simp) (by simp) (by simp)
          (execT_abs _ _ _ _ _ (by simp) (by simp) hpc)
    | _ =>
      right
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      exact both _ hok.1 (by simp) (by simp) (by simp) (by simp)
        (execT_abs _ _ _ _ _ (by simp) (by simp) hok.2)

theorem flushT_old (T : SysT n) (i : Fin n) : oldT (flushT T i) = flushT (oldT T) i := by
  unfold flushT; simp only [oldT_buf]; split <;> rfl

/-- **Every state this program's TSO machine reaches is one
xcall.lean's reaches**, with the same memory, buffers and locals, each
pc mapped by `new2old`. -/
theorem reachT_old {T : SysT n} (h : ReachT prog (initT n) T) :
    ReachT XCall.prog (initT n) (oldT T) := by
  induction h with
  | refl =>
    have : oldT (initT n) = initT n := by
      apply oldT_ext rfl _ rfl rfl
      funext c; simp [initT, absC, new2old]
    rw [this]; exact .refl
  | exec i v _ ih =>
    rcases stepT_old _ i v with e | e <;> rw [e]
    · exact ih
    · exact .exec i v ih
  | flush i _ ih => rw [flushT_old]; exact .flush i ih

/-! ## The theorems, xcall_tso.lean's under their names -/

section tso
variable {T : SysT n}

theorem view_cpu (T : SysT n) (c : Fin n) : (oldT T).view.cpu c = absC (T.view.cpu c) := rfl

/-- Every TSO-reachable state has an SC-reachable state of xcall.lean's
program with its memory as drained and its agents, each pc mapped by
`new2old`, up to the spin. -/
theorem xcall_view (hn : n ≤ 4096) (h : ReachT prog (initT n) T) :
    ∃ s : Sys n, Reach XCall.prog (init n) s ∧ s.g = T.view.g ∧
      ∀ c, Rel XCall.Sp (s.cpu c) (absC (T.cpu c)) :=
  XCall.xcall_view hn (reachT_old h)

/-- A handler runs where a run is owed, and with the request's
arguments, under TSO. -/
theorem run_owed_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hq : dq (T.cpu c) = 44) :
    T.view.g "owe" ((T.cpu c).l "cur" * 4096 + (T.cpu c).l "m") = 1 ∧
    ∃ i : Fin n, i.val + 2 = (T.cpu c).l "cur" ∧ 13 ≤ (T.cpu i).pc ∧ (T.cpu i).pc ≤ 51 ∧
      (T.cpu c).l "o" = (T.cpu i).l "op" ∧ (T.cpu c).l "a1" = (T.cpu i).l "arg" ∧
      (T.cpu c).l "a2" = (T.cpu i).l "arg2" := by
  have hq' : XCall.dq ((oldT T).cpu c) = 43 := by
    have := dq_abs (T.cpu c) (by omega); rw [oldT_cpu]; omega
  obtain ⟨ho, i, e, h1, h2, a, b, d⟩ := XCall.run_owed_tso hn (reachT_old h) c hq'
  simp only [oldT_cpu, oldT_view_g, absC_l, absC_pc] at ho e h1 h2 a b d
  have hin := (inside_iff (T.cpu i).pc).1 ⟨h1, h2⟩
  exact ⟨ho, i, e, hin.1, hin.2, a, b, d⟩

/-- A mailbox is counted once, under TSO. -/
theorem push_fresh_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.cpu c).pc = 18) :
    T.view.g "owe" ((c.val + 2) * 4096 + (T.cpu c).l "t") ≠ 1 := by
  have := XCall.push_fresh_tso hn (reachT_old h) c
    (by rw [oldT_cpu, absC_pc]; exact (new2old_eq _ 18 (by omega)).2 hp)
  simpa only [oldT_cpu, oldT_view_g, absC_l] using this

/-- The request is touched only while its frame is live, under TSO:
an agent whose drain holds a request, the spin on its link included,
holds the request of an initiator that is inside its call. -/
theorem no_use_after_return_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hq : 36 ≤ dq (T.cpu c) ∧ dq (T.cpu c) ≤ 45) :
    ∃ i : Fin n, i.val + 2 = (T.cpu c).l "cur" ∧ 13 ≤ (T.cpu i).pc ∧ (T.cpu i).pc ≤ 51 := by
  have hq' : 35 ≤ XCall.dq ((oldT T).cpu c) ∧ XCall.dq ((oldT T).cpu c) ≤ 44 := by
    have := dq_abs (T.cpu c) (by omega); rw [oldT_cpu]; omega
  obtain ⟨i, e, h1, h2⟩ := XCall.no_use_after_return_tso hn (reachT_old h) c hq'
  simp only [oldT_cpu, absC_l, absC_pc] at e h1 h2
  have hin := (inside_iff (T.cpu i).pc).1 ⟨h1, h2⟩
  exact ⟨i, e, hin.1, hin.2⟩

/-- The wait returns after the last run, under TSO. -/
theorem wait_covers_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : ¬ (13 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 51)) :
    (∀ m, m < 4096 → T.view.g "owe" ((c.val + 2) * 4096 + m) ≠ 1) ∧
    (∀ d : Fin n, 36 ≤ dq (T.cpu d) ∧ dq (T.cpu d) ≤ 45 → (T.cpu d).l "cur" ≠ c.val + 2) := by
  have hp' : ¬ (13 ≤ ((oldT T).cpu c).pc ∧ ((oldT T).cpu c).pc ≤ 49) := by
    rw [oldT_cpu, absC_pc, inside_iff]; exact hp
  obtain ⟨h1, h2⟩ := XCall.wait_covers_tso hn (reachT_old h) c hp'
  refine ⟨fun m hm => by simpa only [oldT_view_g] using h1 m hm, fun d hq => ?_⟩
  have hq' : 35 ≤ XCall.dq ((oldT T).cpu d) ∧ XCall.dq ((oldT T).cpu d) ≤ 44 := by
    have := dq_abs (T.cpu d) (by omega); rw [oldT_cpu]; omega
  simpa only [oldT_cpu, absC_l] using h2 d hq'

/-- The count, under TSO. -/
theorem count_eq_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : 13 ≤ (T.cpu c).pc ∧ (T.cpu c).pc ≤ 51) :
    T.view.g "done" (c.val + 2) + owed T.view.g (c.val + 2) 4096 + held T.view (c.val + 2)
      = (T.cpu c).l "k" + (if (T.cpu c).pc = 19 then 1 else 0) := by
  have hp' : 13 ≤ ((oldT T).cpu c).pc ∧ ((oldT T).cpu c).pc ≤ 49 := by
    rw [oldT_cpu, absC_pc, inside_iff]; exact hp
  have := XCall.count_eq_tso hn (reachT_old h) c hp'
  rw [held_old (view_cpu T) (c.val + 2)] at this
  simpa only [oldT_cpu, oldT_view_g, absC_l, absC_pc, new2old_eq _ 19 (by omega)] using this

/-- A link that reads pending once the buffers have drained has its
linker, under TSO. -/
theorem pending_has_linker_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hq : 36 ≤ dq (T.cpu c) ∧ dq (T.cpu c) ≤ 44)
    (hpend : T.view.g "next" ((T.cpu c).l "cur" * 4096 + (T.cpu c).l "m") = 1) :
    ∃ i : Fin n, i.val + 2 = (T.cpu c).l "cur" ∧ (T.cpu i).pc = 23 ∧
      (T.cpu i).l "r" = (T.cpu c).l "cur" ∧ (T.cpu i).l "t" = (T.cpu c).l "m" ∧
      (T.cpu i).l "old" ≠ 1 := by
  have hq' : 35 ≤ XCall.dq ((oldT T).cpu c) ∧ XCall.dq ((oldT T).cpu c) ≤ 43 := by
    have := dq_abs (T.cpu c) (by omega); rw [oldT_cpu]; omega
  obtain ⟨i, e, h1, h2, h3, h4⟩ := XCall.pending_has_linker_tso hn (reachT_old h) c hq'
    (by simpa only [oldT_cpu, oldT_view_g, absC_l] using hpend)
  simp only [oldT_cpu, absC_l, absC_pc] at e h1 h2 h3 h4
  exact ⟨i, e, (new2old_eq _ 23 (by omega)).1 h1, h2, h3, h4⟩

/-- What a drain's spin waits for under TSO: a link that reads
pending in memory has its initiator at the store, or the store is in
a buffer. -/
theorem spin_waits_tso (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hq : 36 ≤ dq (T.cpu c) ∧ dq (T.cpu c) ≤ 44)
    (hpend : T.g "next" ((T.cpu c).l "cur" * 4096 + (T.cpu c).l "m") = 1) :
    (∃ i : Fin n, i.val + 2 = (T.cpu c).l "cur" ∧ (T.cpu i).pc = 23 ∧
      (T.cpu i).l "r" = (T.cpu c).l "cur" ∧ (T.cpu i).l "t" = (T.cpu c).l "m") ∨
    (∃ d, ∃ e ∈ T.buf d, e.1 = "next" ∧ e.2.1 = (T.cpu c).l "cur" * 4096 + (T.cpu c).l "m") := by
  by_cases hv : T.view.g "next" ((T.cpu c).l "cur" * 4096 + (T.cpu c).l "m") = 1
  · obtain ⟨i, h1, h2, h3, h4, -⟩ := pending_has_linker_tso hn h c hq hv
    exact Or.inl ⟨i, h1, h2, h3, h4⟩
  · refine Or.inr (Classical.byContradiction fun hno => hv ?_)
    rw [SysT.view_g, drainAll_at _ _ _ _ (fun j e he hh => hno ⟨j, e, he, hh⟩)]
    exact hpend

/-- **The frame holds no buffered store at the return.** An initiator
at its return (pc 52) that counted a mailbox has an empty buffer: the
link's store, the one store of the call after its last exchange, is
in memory (xcall_tso.lean, `return_drained`, at the moved pc). -/
theorem return_drained (hn : n ≤ 4096) (h : ReachT prog (initT n) T) (c : Fin n)
    (hp : (T.cpu c).pc = 52) (hk : (T.cpu c).l "k" ≠ 0) : T.buf c = [] :=
  XCall.return_drained hn (reachT_old h) c (by rw [oldT_cpu, absC_pc, hp]; rfl) hk

end tso

/-- info: 'Concurrency.XCall2.reachT_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reachT_old

/-- info: 'Concurrency.XCall2.run_owed_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_owed_tso

/-- info: 'Concurrency.XCall2.wait_covers_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wait_covers_tso

/-- info: 'Concurrency.XCall2.pending_has_linker_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending_has_linker_tso

/-- info: 'Concurrency.XCall2.return_drained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms return_drained

end Concurrency.XCall2
