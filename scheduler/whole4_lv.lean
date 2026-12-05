-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lz

/-!
# scheduler/whole4_lv.lean

The store as runqueue3's program sees it (Linear PEB-1171): the
loop's store with every word outside runqueue3's vocabulary read as
0 and every idle thread's state word read as BLOCKED (`viewG`), and
that neither the loop's steps nor a lender's can tell. STEP LEMMAS,
and two corollaries of reachable states that only apply
scheduler/whole4_lz.lean's theorems to them; nothing here is about
the run queues' lists.

## Why

scheduler/whole4_lr.lean's relation R gives the related state `S` a
store. The loop writes words runqueue3's program has no name for
(`pcount`, `current`, `prev`, `slice`, the wake lists' words, ...).
Were `S` to hold them, each such write would change `S`'s store
with no step of `S`, and runqueue3's invariant would have to be
shown not to read them, clause by clause. So `S` does not hold
them: its store is the VIEW, and a write the view erases is no
change to it.

## The vocabulary, decided of the listing

`viewWords` is thirteen array names. `voc_in`: every instruction of
runqueue3's listing (190 pcs) but the one at 72 names a word of it.
`voc_all`: each of the thirteen is named by an instruction other
than 72's, so the list is not padded. The one left out is
`need_resched`, named at 72 alone (`voc_72`): the releaser's store,
on a path no lender takes (`LPath` excludes 72) and no seat of R
walks. The loop writes `need_resched` and runqueue3's invariant has
no clause of it; keeping it out of the view is what lets the loop's
writes to it be no change.

That nobody modelled can see the word is decided, not prose:
`need_resched_unread`, of all 284 instructions of the loop's
listing and all 190 of runqueue3's, none loads it, exchanges it,
compares it or adds to it (the loop stores 0 at 201 and 214,
runqueue3 stores 1 at 72). The KERNEL does take the arm that ends
at 72: `lend_changed` (concurrency/lend_prims.h) calls
`sched_relevel(t, t == thread_self())`, and for the caller itself
that is a store of 1 to its own CPU's `need_resched` and nothing
else. That call is not a lender of the joined system
(scheduler/whole4_la.lean says so where it lists what no model
has); it writes a word neither listing reads.

## What is here

    step_view        a step of ANY program is the same step of the
                     viewed store, if the word its instruction
                     names is not erased
    view_frame       a step whose write, if any, is to an erased
                     word leaves the view as it was
    lender_view      a lender's step, of the viewed store
    loop_view_step   the loop's step in a stretch (the three
                     enqueues to their release, the pick to its
                     release) and at 25, 31 and 274, of the viewed
                     store, IF the state word named is no idle
                     thread's
    loop_view_frame  every other step of the loop but the boot's
                     leaves the view (`loop_voc_tbl`, decided: off
                     the stretches and 3, 25, 31, 274 the loop
                     writes no word of the vocabulary)
    loop_view_boot   the boot's write is to an idle thread's state

    loop_view_reach, loop_frame_reach   the same two of every
                     reachable joint state at most MAX_CPUS CPUs,
                     the hypotheses discharged by
                     scheduler/whole4_lz.lean (`no_idle_listed`)
                     and whole4_lo.lean, whole4_li.lean

scheduler/whole4_li.lean's `maskG` is the view's second half alone;
its lemmas stand, and R uses this file's.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The vocabulary -/

/-- The arrays runqueue3's listing names, the releaser's
`need_resched` (pc 72) aside. -/
def viewWords : List String :=
  ["state", "prio", "lk_next", "lk_owner", "qhead", "qnext", "qprev", "qof", "lent", "back",
   "qlv", "qtail", "qback"]

def viewW (w : String) : Bool := viewWords.contains w

/-- Every instruction of runqueue3's listing but 72's names one. -/
theorem voc_in :
    allPcs RunQueue3.prog 190 (fun p => p == 72)
      (fun _ i => match i.ref? with
        | some r => viewW r.name
        | none => true) = true := by decide +kernel

/-- And each is named, by an instruction other than 72's. -/
theorem voc_all :
    viewWords.all (fun w => (List.range 190).any (fun p =>
      p != 72 && ((RunQueue3.prog[p]?.bind Instr.ref?).map Ref.name == some w))) = true := by
  decide +kernel

/-- 72 is the releaser's store of `need_resched`. -/
theorem voc_72 :
    (RunQueue3.prog[72]?.bind Instr.ref?).map Ref.name = some "need_resched" := by decide +kernel

/-- An instruction that reads a word (a load, or a read-modify-write)
does not read `need_resched`. -/
def unreadNR : Instr → Bool
  | .load _ r | .fetchAdd _ r _ | .cas _ r _ _ | .xchg _ r _ => r.name != "need_resched"
  | _ => true

/-- **No instruction of either listing reads `need_resched`.** -/
theorem need_resched_unread :
    allPcs prog 284 (fun _ => false) (fun _ i => unreadNR i) = true ∧
    allPcs RunQueue3.prog 190 (fun _ => false) (fun _ i => unreadNR i) = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## The view -/

/-- The view reads this word as 0. -/
def erased (w : String) (i : Nat) : Prop := viewW w = false ∨ (w = "state" ∧ Idle i)

instance (w : String) (i : Nat) : Decidable (erased w i) := by unfold erased; exact inferInstance

/-- The store as runqueue3's program sees it. -/
def viewG (g : Store) : Store := fun w i => if erased w i then 0 else g w i

/-- The system on the viewed store. -/
def viewed (s : Sys n) : Sys n := { s with g := viewG s.g }

theorem viewG_read {w : String} {i : Nat} (h : ¬ erased w i) (g : Store) :
    viewG g w i = g w i := by
  unfold viewG; split
  · next e => exact absurd e h
  · rfl

theorem viewG_set {w : String} {i : Nat} (h : ¬ erased w i) (g : Store) (v : Nat) :
    viewG (g.set w i v) = (viewG g).set w i v := by
  funext b j
  simp only [viewG, Store.set_def]
  by_cases e : b = w ∧ j = i
  · obtain ⟨rfl, rfl⟩ := e
    simp [h]
  · simp [e]

/-- A write to an erased word is not seen. -/
theorem viewG_drop {w : String} {i : Nat} (h : erased w i) (g : Store) (v : Nat) :
    viewG (g.set w i v) = viewG g := by
  funext b j
  simp only [viewG, Store.set_def]
  by_cases e : erased b j
  · simp [e]
  · have ne : ¬ (b = w ∧ j = i) := fun e' => e (e'.1 ▸ e'.2 ▸ h)
    simp [e, ne]

/-- An instruction whose word is not erased does the same on the
viewed store. -/
theorem exec_view {ins : Instr} {c : Cpu}
    (h : ∀ r, ins.ref? = some r → ¬ erased r.name (r.eval c)) (g : Store) (v : Nat) :
    execInstr (viewG g) c v ins = (viewG (execInstr g c v ins).1, (execInstr g c v ins).2) := by
  cases ins with
  | load x r =>
    have hr := h r rfl
    simp only [execInstr, viewG_read hr]
  | store r e =>
    have hr := h r rfl
    simp only [execInstr, viewG_set hr]
  | fetchAdd x r e =>
    have hr := h r rfl
    simp only [execInstr, viewG_read hr, viewG_set hr]
  | cas x r a b =>
    have hr := h r rfl
    simp only [execInstr, viewG_read hr]
    split <;> simp only [viewG_set hr]
  | xchg x r e =>
    have hr := h r rfl
    simp only [execInstr, viewG_read hr, viewG_set hr]
  | _ => rfl

/-- **A step is the same step of the viewed store**, if the word
its instruction names is not erased. -/
theorem step_view {P : List Instr} (s : Sys n) (k : Fin n) (v : Nat)
    (h : ∀ ins r, P[(s.cpu k).pc]? = some ins → ins.ref? = some r →
      ¬ erased r.name (r.eval (s.cpu k))) :
    step P (viewed s) k v = viewed (step P s k v) := by
  have hpc : P[((viewed s).cpu k).pc]? = P[(s.cpu k).pc]? := rfl
  cases hi : P[(s.cpu k).pc]? with
  | none => rw [step_none (hpc.trans hi), step_none hi]
  | some ins =>
    by_cases pl : ins.plain = true
    · rw [step_plain (hpc.trans hi) pl, step_plain hi pl]
      show ({ g := (execInstr (viewG s.g) (s.cpu k) v ins).1,
              cpu := upd s.cpu k (execInstr (viewG s.g) (s.cpu k) v ins).2, ctx := s.ctx } : Sys n) = _
      rw [exec_view (fun r hr => h ins r hi hr)]
      rfl
    · unfold step; rw [hpc, hi]
      cases ins <;> first | rfl | exact absurd rfl pl

/-- **A step whose write is to an erased word leaves the view.** -/
theorem view_frame {P : List Instr} (s : Sys n) (k : Fin n) (v : Nat)
    (h : ∀ ins r, P[(s.cpu k).pc]? = some ins → ins.wref? = some r →
      erased r.name (r.eval (s.cpu k))) :
    viewG (step P s k v).g = viewG s.g := by
  funext w i
  unfold viewG
  split
  · rfl
  · next ne =>
    cases hi : P[(s.cpu k).pc]? with
    | none => rw [step_none hi]
    | some ins =>
      exact step_g_frame P s k v hi fun r hr e => ne (e.1 ▸ e.2 ▸ h ins r hi hr)

/-! ## A lender's step -/

/-- The word an instruction on the lender's path names is not
erased. -/
theorem lender_kept {c : Cpu} (hl : LPath c) {ins : Instr} {r : Ref}
    (h' : RunQueue3.prog[c.pc]? = some ins) (hr : ins.ref? = some r) :
    ¬ erased r.name (r.eval c) := by
  have hb := lpath_pc hl
  have h72 : (c.pc == 72) = false := by
    unfold LPath at hl; simp only [beq_eq_false_iff_ne, ne_eq]; omega
  obtain ⟨i, hi, chk⟩ := allPcs_get voc_in (by omega) h72
  obtain ⟨i', hi', chk'⟩ := allPcs_get lender_off_state hb.2 (by simp [hb.1])
  rw [hi] at hi'; cases hi'
  rw [hi] at h'; cases h'
  simp only [hr] at chk
  rintro (e | ⟨e, _⟩)
  · rw [e] at chk; cases chk
  · exact offW_ref chk' hr e

/-- **A lender's step is the same step of the viewed store.** -/
theorem lender_view (s : Sys m) (j : Fin m) (v : Nat) (hl : LPath (s.cpu j)) :
    step RunQueue3.prog (viewed s) j v = viewed (step RunQueue3.prog s j v) :=
  step_view s j v fun _ _ h' hr => lender_kept hl h' hr

/-! ## The loop's steps -/

/-- The loop's stretches: the three enqueues and the pick, each
from its first instruction to its release. -/
def inStretch (p : Nat) : Bool :=
  (40 ≤ p && p ≤ 73) || (100 ≤ p && p ≤ 133) || (153 ≤ p && p ≤ 182) || (237 ≤ p && p ≤ 270)

/-- The loop's pcs whose step the related state takes with it. -/
def inStep (p : Nat) : Bool := inStretch p || p == 25 || p == 31 || p == 274

/-- Off those and the boot's write, the loop writes no word of the
vocabulary. -/
theorem loop_voc_tbl :
    allPcs prog 284 (fun p => inStep p || p == 3)
      (fun _ i => match i.wref? with
        | some r => !viewW r.name
        | none => true) = true := by decide +kernel

/-- At those, it names words of the vocabulary only. -/
theorem loop_step_tbl :
    allPcs prog 284 (fun p => !inStep p)
      (fun _ i => match i.ref? with
        | some r => viewW r.name
        | none => true) = true := by decide +kernel

/-- **Every other step of the loop but the boot's leaves the view.** -/
theorem loop_view_frame (s : Sys n) (k : Fin n) (v : Nat) (hp : inStep (s.cpu k).pc = false)
    (h3 : (s.cpu k).pc ≠ 3) : viewG (step prog s k v).g = viewG s.g := by
  refine view_frame s k v fun ins r h' hr => ?_
  by_cases bound : (s.cpu k).pc < 284
  · obtain ⟨i, hi, chk⟩ := allPcs_get loop_voc_tbl bound (by simp [hp, h3])
    rw [hi] at h'; cases h'
    rw [hr] at chk
    exact Or.inl (by simpa using chk)
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [endPC] at h'; cases h'

/-- The boot's write is to an idle thread's state word. -/
theorem loop_view_boot (s : Sys n) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 3)
    (hs : Idle ((s.cpu k).l "self")) : viewG (step prog s k v).g = viewG s.g := by
  step_simp hp prog_eq with [progL]
  exact viewG_drop (Or.inr ⟨rfl, hs⟩) _ _

/-- **The loop's step in a stretch, or at 25, 31, 274, is the same
step of the viewed store**, if the state word it names, when it
names one, is no idle thread's. -/
theorem loop_view_step (s : Sys n) (k : Fin n) (v : Nat) (hp : inStep (s.cpu k).pc = true)
    (hidle : ∀ ins r, prog[(s.cpu k).pc]? = some ins → ins.ref? = some r → r.name = "state" →
      ¬ Idle (r.eval (s.cpu k))) :
    step prog (viewed s) k v = viewed (step prog s k v) := by
  refine step_view s k v fun ins r h' hr => ?_
  by_cases bound : (s.cpu k).pc < 284
  · obtain ⟨i, hi, chk⟩ := allPcs_get loop_step_tbl bound (by simp [hp])
    have hid := hidle ins r h' hr
    rw [hi] at h'; cases h'
    simp only [hr] at chk
    rintro (e | ⟨e, e2⟩)
    · rw [e] at chk; cases chk
    · exact hid e e2
  · have endPC : prog[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [prog_length]; omega)
    rw [endPC] at h'; cases h'

/-! ## Of reachable states -/

/-- **In every reachable state, the loop's step at one of those pcs
is the same step of the viewed store.** -/
theorem loop_view_reach (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x)
    (k : Fin n) (v : Nat) (hp : inStep (x.p.cpu k).pc = true) :
    step prog (viewed x.p) k v = viewed (step prog x.p k v) := by
  obtain ⟨_, _, het, hnx, hpv, _⟩ := no_idle_listed hn h
  refine loop_view_step x.p k v hp fun ins r h' hr e => ?_
  by_cases hs : (x.p.cpu k).pc ∈ statePcs
  · simp only [statePcs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with q | q | q | q | q | q | q
    all_goals
      simp only [q, prog_eq, progL, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h'
      subst h'
      simp only [Instr.ref?, Option.some.injEq] at hr
      subst hr
      simp only [Ref.eval_at, Expr.eval]
      first
      | (rw [q] at hp; exact absurd hp (by decide))
      | (have := ((more_jreach hn h) k).t25 (by rw [q]; decide)
         simp only [Idle, Scheduler.Loop.NCPU]; omega)
      | exact het k (by omega)
      | exact hnx k (by omega)
      | exact hpv k (by omega)
  · by_cases bound : (x.p.cpu k).pc < 284
    · obtain ⟨i, hi, chk⟩ := allPcs_get loop_off_state bound (by simpa using hs)
      rw [hi] at h'; cases h'
      exact absurd e (offW_ref chk hr)
    · have endPC : prog[(x.p.cpu k).pc]? = none :=
        List.getElem?_eq_none (by rw [prog_length]; omega)
      rw [endPC] at h'; cases h'

/-- **And every other step of the loop leaves the view**, the boot's
write included. -/
theorem loop_frame_reach (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x)
    (k : Fin n) (v : Nat) (hp : inStep (x.p.cpu k).pc = false) :
    viewG (step prog x.p k v).g = viewG x.p.g := by
  by_cases h3 : (x.p.cpu k).pc = 3
  · exact loop_view_boot x.p k v h3 (boot_idle hn h k h3)
  · exact loop_view_frame x.p k v hp h3

/-- info: 'Scheduler.Whole4.loop_view_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loop_view_reach

/-- info: 'Scheduler.Whole4.lender_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lender_view

end Scheduler.Whole4
