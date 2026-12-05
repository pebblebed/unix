-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_tickets
import scheduler.runqueue3_bound
import model.Sim
import model.Tactics

/-!
# scheduler/whole4_la.lean

The lender beside the loop, as one transition system (Linear
PEB-1171, PEB-1165): its states, its steps, and that a lender stays
on the requeue's path. scheduler/whole3_qa.lean is the precedent, of
the loop before this one with scheduler/runqueue2.lean's requeue
beside it.

## Why

Since the lending switch (PEB-1099) a thread that blocks on an
adaptive lock requeues the thread it lends to: it calls
scheduler/runqueue3.lean's `relevel`, whose other arm is that
module's `requeue`, under the run-queue lock of the thread it moves.
Every theorem of the scheduler's loop (scheduler/whole4*.lean) is of
`Scheduler.Whole4.prog` ALONE: n CPUs each for ever in the loop, and
nobody else at the queues' locks or lists. Every theorem of the
requeue (scheduler/runqueue3*.lean) is of that module's own test,
whose CPUs enqueue, pick and requeue but are not the loop. The
kernel runs the two together.

## The system

`Joint n m` is a state of the loop's program on `n` CPUs and `m`
lenders on ONE store, the loop's. A lender runs
scheduler/runqueue3.lean's listing held to its lender's path: it
chooses a thread (pcs 3 to 6), moves one of that thread's lending
counts by an add (63 to 70, what concurrency/lend.lean's writers do
before they call), and calls `sched_relevel(t, 0)` (71, then 74 to
148: the requeue with its count of a loan taken back, 137 to 142,
and the look at a thread found on no queue, 146 to 148); at 149 the
call has returned and the lender calls again (`lcall`). It is a
thread in its own code: no CPU of the loop is in schedule on its
behalf, and it holds nothing of the loop's but the queue lock it
takes. A step (`JStep`) is a step of a CPU of the loop's program, a
step of a lender, or a lender's next call.

The kernel's instance is `m = n`: a lender is a CPU inside the
lender's bracket (scheduler/lender_prims.h, trusted: masked, one a
CPU). The model does not tie lender `j` to CPU `j`, so a bound that
counts parties at a lock counts `n + m` of them where the kernel
has at most `n` (a CPU inside the bracket is not also in a pass):
an over-count, said wherever such a bound is stated.

## What is here

    LPath          a lender's pc is on the path, its mode the
                   lender's and, in the call, its `self` 0
    lpath_reach    every lender of every reachable joint state is on
                   the path

## What is NOT proved of the two together

Said here because a reader meets it here; scheduler/INVARIANTS.md,
"What the lending switch assumes", has it too.

  - THE LISTS were here until 5 December 2026 and are now PROVED
    of the two together at no more than NCPU = 4 CPUs:
    scheduler/whole4_lh.lean, `queues_sound` (Linear PEB-1171): the
    run queues' lists are lists, the membership words say where a
    thread is, a lender about to unlink finds its thread where the
    words say, an enqueue's thread names no queue and is on no
    list, RUNNABLE is on a list or in a pick's or a lender's hand,
    and no thread is in two of the queues' hands. What that is
    NOT: of more than four CPUs (the kernel's MAX_CPUS is 8;
    Linear PEB-1177); and anything at an enqueue's release
    instruction about a second hand (scheduler/whole4_lq.lean,
    "Changed"). NO THREAD IN TWO PLACES OVER ALL ITS PLACES (a
    running thread, a waker's hand and the wake lists with the
    queues' three hands) is proved too, at the same numbers:
    scheduler/whole4_lm.lean, `one_place_all`. And AT LEAST ONE
    PLACE: `placed_all` there (a WAKING or RUNNING thread that is
    not idle is somewhere, a BLOCKED one nowhere). Together: at
    least one place and, but for three overlaps
    scheduler/whole4_lu.lean names, at most one; not "exactly
    one". A thread a CPU holds is RUNNING (`held_running`); a
    thread in a wake's hand or on the wake lists is WAKING, one in
    an enqueue's hand WAKING or RUNNING by whose enqueue it is,
    and a booted CPU's idle thread RUNNING
    (scheduler/whole4_je.lean, `stated_all`, `idle_running`;
    PEB-1178).
  - THE BOUNDS AND LIVENESS were here too and are now PROVED of
    the two together at the same numbers, in symbolic constants:
    a pass, an enqueue outside a pass, a lender's call and a
    pass's fairness (scheduler/whole4_jq.lean's four; PEB-1165),
    the tick's three (whole4_jr.lean; PEB-1180), root liveness'
    six and the reschedule interrupt's five (whole4_jt.lean,
    whole4_jx.lean; PEB-1179). STILL of the loop alone: the
    kernel's stated figures (SCHED_MAX_C, INTR_OFF_MAX; PEB-1165's
    last piece), the drain's takes and count of passes (PEB-1183;
    its own bound is whole4_jy.lean's `joint_drain_bounded`)
    and the x86-TSO twins (PEB-1182). The bound by level is
    proved of the two together for ONE STAY of a thread on one
    list (scheduler/whole4_jk.lean, `joint_prio_bounded`;
    PEB-1181); across a lender's requeues of the thread there is
    no bound.

What is assumed of the kernel and in no model: the bracket's mask
(the model has no interrupt flag), that lenders are at most one a
CPU, and the two primitives of the requeue (the panic past
LEND_BACK_MAX, the look), each a step that writes nothing here.

And one call the kernel makes that is a party of NO model here:
relevel's SELF arm. concurrency/lend_prims.h, `lend_changed`, calls
`sched_relevel(t, t == thread_self())`; when the thread is the
caller itself, scheduler/runqueue3.c stores 1 to its own CPU's
`need_resched` and does nothing else: no lock, no list word. A
lender of this system is held to the other arm (`LPath`, `self`
0). That is sound for the lists because `need_resched` is a word no
instruction of either listing reads (scheduler/whole4_lv.lean,
`need_resched_unread`, decided) and no clause of either invariant
names; trusted C writes it from four other places and reads it at
one (scheduler/sched.c), all outside both listings already.
-/

set_option warningAsError true
set_option maxRecDepth 4000

namespace Scheduler.Whole4
open Model

/-! ## The system -/

/-- A state of the loop's program and the lenders beside it. The
store is the program's. -/
structure Joint (n m : Nat) where
  p  : Sys n
  ag : Fin m → Cpu

variable {n m : Nat}

/-- The lenders as a system of runqueue3's program on the shared
store. -/
def Joint.sa (x : Joint n m) : Sys m := { g := x.p.g, cpu := x.ag, ctx := x.p.ctx }

/-- A lender's instruction. -/
def lstep (x : Joint n m) (j : Fin m) (v : Nat) : Joint n m :=
  { p := { x.p with g := (step RunQueue3.prog x.sa j v).g },
    ag := (step RunQueue3.prog x.sa j v).cpu }

/-- Where a lender's call has returned: after relevel's two arms. -/
def LRET : Nat := 149

/-- A lender whose call has returned calls again: it chooses its next
thread. -/
def lcall (x : Joint n m) (j : Fin m) : Joint n m :=
  { x with ag := upd x.ag j { x.ag j with pc := 3 } }

/-- A step of the joined system. -/
inductive JStep (x : Joint n m) : Joint n m → Prop
  | prog (k : Fin n) (v : Nat) : JStep x { x with p := step prog x.p k v }
  | lender (j : Fin m) (v : Nat) : (x.ag j).pc ≠ LRET → JStep x (lstep x j v)
  | call (j : Fin m) : (x.ag j).pc = LRET → JStep x (lcall x j)

/-- Initially: the program's initial state, every lender about to
choose its first thread. -/
def jinit (n m : Nat) : Joint n m :=
  { p := init n, ag := fun j => { pc := 3, id := n + j.val, l := fun _ => 0 } }

/-- The states the joined system reaches. -/
inductive JReach : Joint n m → Prop
  | init : JReach (jinit n m)
  | step {x y : Joint n m} : JReach x → JStep x y → JReach y

/-! ## The lender's path -/

/-- A lender is on its path: choosing its thread; or moving a count
and testing which arm, its mode the lender's (2); or in relevel's
other arm, `self` being 0, up to the call's return, and never at one
of the four pcs after a jump that no branch targets. -/
def LPath (c : Cpu) : Prop :=
  (3 ≤ c.pc ∧ c.pc ≤ 5) ∨
  ((c.pc = 6 ∨ (63 ≤ c.pc ∧ c.pc ≤ 70)) ∧ c.l "mode" = 2) ∨
  (c.pc = 71 ∧ c.l "self" = 0) ∨
  (74 ≤ c.pc ∧ c.pc ≤ 149 ∧ c.pc ≠ 78 ∧ c.pc ≠ 93 ∧ c.pc ≠ 102 ∧ c.pc ≠ 112)

/-- Closes a goal about one evaluated step of the lender's text. -/
macro "lclose" : tactic => `(tactic| first
  | done
  | omega
  | (simp [LPath, upd_apply]; done)
  | (simp_all [LPath, upd_apply]; done)
  | (simp [LPath, upd_apply] <;> omega)
  | (split <;> simp_all [LPath, upd_apply] <;> omega))

/-- Choosing the thread: 3 to 5. -/
theorem lpath_a (s : Sys m) (j : Fin m) (v : Nat)
    (h1 : 3 ≤ (s.cpu j).pc) (h2 : (s.cpu j).pc ≤ 5) :
    LPath ((step RunQueue3.prog s j v).cpu j) := by
  pc_cases (s.cpu j).pc : 3 .. 6 with hp
  all_goals first
    | omega
    | (step_simp hp RunQueue3.prog_eq; lclose)

/-- The count's move and the arm's test: 6 and 63 to 71. -/
theorem lpath_b (s : Sys m) (j : Fin m) (v : Nat)
    (h1 : (s.cpu j).pc = 6 ∨ (63 ≤ (s.cpu j).pc ∧ (s.cpu j).pc ≤ 70))
    (hm : (s.cpu j).l "mode" = 2) :
    LPath ((step RunQueue3.prog s j v).cpu j) := by
  rcases h1 with hp | ⟨h1, h2⟩
  · step_simp hp RunQueue3.prog_eq; lclose
  · pc_cases (s.cpu j).pc : 63 .. 71 with hp
    all_goals first
      | omega
      | (step_simp hp RunQueue3.prog_eq; lclose)

theorem lpath_c (s : Sys m) (j : Fin m) (v : Nat)
    (hp : (s.cpu j).pc = 71) (hs : (s.cpu j).l "self" = 0) :
    LPath ((step RunQueue3.prog s j v).cpu j) := by
  step_simp hp RunQueue3.prog_eq; lclose

/-- Relevel's other arm, to the call's return: 74 to 148. -/
theorem lpath_d (s : Sys m) (j : Fin m) (v : Nat)
    (h1 : 74 ≤ (s.cpu j).pc) (h2 : (s.cpu j).pc ≤ 148)
    (hd : (s.cpu j).pc ≠ 78 ∧ (s.cpu j).pc ≠ 93 ∧ (s.cpu j).pc ≠ 102 ∧ (s.cpu j).pc ≠ 112) :
    LPath ((step RunQueue3.prog s j v).cpu j) := by
  pc_cases (s.cpu j).pc : 74 .. 149 with hp
  all_goals first
    | omega
    | (step_simp hp RunQueue3.prog_eq; lclose)

/-- A lender's own step keeps it on the path, short of its return. -/
theorem lpath_step (s : Sys m) (j : Fin m) (v : Nat) (h : LPath (s.cpu j))
    (hne : (s.cpu j).pc ≠ LRET) : LPath ((step RunQueue3.prog s j v).cpu j) := by
  unfold LRET at hne
  rcases h with ⟨h1, h2⟩ | ⟨h1, hm⟩ | ⟨hp, hs⟩ | ⟨h1, h2, hd⟩
  · exact lpath_a s j v h1 h2
  · exact lpath_b s j v h1 hm
  · exact lpath_c s j v hp hs
  · exact lpath_d s j v h1 (by omega) hd

/-- **Every lender is on the requeue's path**, in every state the
joined system reaches. -/
theorem lpath_reach {x : Joint n m} (h : JReach x) : ∀ j, LPath (x.ag j) := by
  induction h with
  | init => intro j; exact Or.inl ⟨Nat.le_refl _, (by decide : (3 : Nat) ≤ 5)⟩
  | step _ hs ih =>
    cases hs with
    | prog k v => exact ih
    | lender i v hne =>
      intro j
      by_cases e : j = i
      · subst e; exact lpath_step _ j v (ih j) hne
      · show LPath ((step RunQueue3.prog _ i v).cpu j)
        rw [step_cpu_other RunQueue3.prog _ i j v e]; exact ih j
    | call i hp =>
      intro j
      by_cases e : j = i
      · subst e; simp only [lcall, upd_same]; exact Or.inl ⟨Nat.le_refl _, (by decide : (3 : Nat) ≤ 5)⟩
      · simp only [lcall, upd_ne _ _ _ _ e]; exact ih j

/-- info: 'Scheduler.Whole4.lpath_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lpath_reach

end Scheduler.Whole4
