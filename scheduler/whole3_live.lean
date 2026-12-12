-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_r
import model.Progress
import model.Count
import scheduler.whole3_cap

/-!
# scheduler/whole3_live.lean

scheduler/whole2_live.lean over the third family's program
(scheduler/whole3.lean, the scheduler loop with the wake list's drain
in batches; PLAN.md, X12b): liveness of the loop as bounds;
"eventually" is not one (INVARIANTS.md). scheduler/whole3_thm.lean
says where a thread is; this says how long the scheduler takes. The
method, the awaited CPU and the locks' part of the ranking are
whole2_live.lean's at this program's pcs. The drain's part is new,
and it is the point: **a pass is bounded by the batch and not by the
number of threads.**

The model has no scheduler of its own: any CPU may step at any time,
so nothing a CPU does is bounded in steps of the whole system. And a
CPU in `schedule` waits on others in two places: it spins for a
ticket lock behind the tickets taken before its own, and its drain
reads a link as PENDING until the pusher that exchanged the thread in
has stored it. So the bounds are in the steps of the CPU waited on
(model/Progress.lean). At every state one CPU is awaited (`Aw`): the
CPU itself; or, while it spins, the holder of the ticket being
served; or, while it reads PENDING, that link's pusher. A ranking
(`mu`) that no step of any CPU raises and every step of the awaited
CPU lowers bounds the awaited steps.

* `schedule_bounded`: from the pass's entry (the remainder's exchange
  at 70) to the return, at most `SCHED_MAX n = DRAIN_BATCH * TB n +
  11 + B118 n` awaited steps on `n` CPUs (`TB n = 41 + 53 n`): at
  most `DRAIN_BATCH` threads drained whatever is listed, five rounds
  of the pick, the switch and the finish, and a lock's wait for each
  of those that takes one. whole2_live.lean's is `THREADS_MAX * (40 +
  53 n) + 2 + B108 n`, the same `B108`.
* `drain_bounded`: the drain is over within `DRAIN_MAX n =
  DRAIN_BATCH * TB n + 11` of them.
* `drain_takes_rest`, `drain_takes`, `drain_leaves`, `drained`,
  `chain_out`: the first exchange takes the remainder the last pass
  left as the drainer's chain, and with none the second takes the
  whole list; a thread leaves the chain by the store that makes it
  RUNNABLE, on a FIFO, or with what is left of the chain by the store
  that leaves it as the remainder; the chain is empty outside the
  drain. whole2_live.lean concluded that every thread on a CPU's wake
  list when its drain begins is RUNNABLE and queued within `DRAIN_MAX
  n` awaited steps. That is false here by design, and what is true in
  its place is not proved in this module: a listed thread is made
  runnable within ceil((T - 1) / BATCH) + ceil(T / BATCH) passes of
  its list's CPU, T the threads that can be listed
  (scheduler/whole3_sim.py checks it on executions; PLAN.md, X12b,
  says what the theorem is and that it is owed).
* `tenure_bounded`: a ticket, at any of the three enqueues or the
  pick, is released within `(n + 1) * CORE` awaited steps of being
  taken, as in whole2_live.lean.
* `schedule_fair`: under a scheduler that moves every CPU in every
  `F` steps, `schedule` returns within `F * SCHED_MAX n` steps.

How the ranking is made. `rest` is what the CPU has left to do by
itself, by pc, with every wait still ahead of it budgeted at its
worst; `lockPart` is the lock it is at; `pn` is the link it waits on.
In the drain `rest` counts trips by the batch: `BATCH - wi` of them
are left at the loop's test, whatever the chain holds, where
whole2_live.lean counted the chain's length. So no length is read,
the witness of the lists is carried only because the statements built
on this module take it, and the cap on threads is in no bound here.
A step of the CPU itself is checked instruction by instruction
(`mu_own`). A step of another CPU is one of three kinds at the locks,
by a check over the program text (`lock_cases`), which now also says
that nothing inside a tenure assigns the count, and writes a link
word only in the push (`wnext_step`).

The batch. The program's `BATCH` is 2 and stands in for the kernel's
`DRAIN_BATCH` (scheduler/wakebatch.lean: 16, proposed), as its twelve
records stand in for THREADS_MAX: a batch of sixteen would never
leave a remainder among eight threads. The bounds are stated in the
kernel's constant (`DB`): before the count is set the ranking budgets
`DRAIN_BATCH` trips, and at the count's zero it needs only `BATCH ≤
DRAIN_BATCH` (`batch_le`, a `decide`, the one place the two meet).
The theorems are of this program, whose batch is 2.

What is not here. That a CPU reaches its pass: what brings it to
`schedule` is the tick, the reschedule interrupt and, for a remainder,
the drain's own call (`wakelist_rearm`, a `prim` at 116), which this
model does not have (scheduler/loop_irq3_sim.py runs the discipline;
the third family's loop_irq3 and loop_ipi3 are owed). Nor which
thread the pick returns. The bounds are counts of this program's
instructions on a sequentially consistent machine of at most NCPU
CPUs.

scheduler/whole3_sim.py checks the same ranking on random executions;
it was tried there first.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- The listing is 249 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000

namespace Scheduler.Whole3
open Model

variable {n : Nat} {s : Sys n}

instance (c : Cpu) : Decidable (holding c) := by unfold holding; infer_instance
instance (c : Cpu) : Decidable (inCrit c) := by unfold inCrit; infer_instance

/-! ## Every ticket has a holder

The queue invariant says the holders' tickets are distinct and between
the owner word and the next-ticket word. For progress the converse is
needed: every ticket in that range is held, so a CPU spinning for a
lock is waiting on someone. -/

/-- The ticket being served and every ticket taken after it are held. -/
def Tickets (s : Sys n) : Prop :=
  ∀ q t, s.g "lk_owner" q ≤ t → t < s.g "lk_next" q →
    ∃ c, holding (s.cpu c) ∧ lq (s.cpu c) = q ∧ ltk (s.cpu c) = t

def holdB (p : Nat) : Bool :=
  (decide (41 ≤ p) && decide (p ≤ 60)) || (decide (90 ≤ p) && decide (p ≤ 109)) ||
  (decide (131 ≤ p) && decide (p ≤ 158)) || (decide (216 ≤ p) && decide (p ≤ 235))
def pickB (p : Nat) : Bool := decide (129 ≤ p) && decide (p ≤ 160)
/-- Which lock code a pc is in: the three enqueues, the pick, or none. -/
def siteB (p : Nat) : Nat :=
  if 41 ≤ p ∧ p ≤ 60 then 1 else if 90 ≤ p ∧ p ≤ 109 then 2
  else if 131 ≤ p ∧ p ≤ 158 then 3 else if 216 ≤ p ∧ p ≤ 235 then 4 else 0

theorem holdB_iff (c : Cpu) : holdB c.pc = true ↔ holding c := by simp [holdB, holding, or_assoc]
theorem pickB_iff (p : Nat) : pickB p = true ↔ (129 ≤ p ∧ p ≤ 160) := by simp [pickB]

/-- An instruction that neither takes nor serves a ticket: it writes
no lock word, stays on its side of a ticket's tenure, and inside one
assigns neither the lock's index nor the ticket. -/
def chkLock (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (match ins.wref? with
   | some r => r.name != "lk_owner" && r.name != "lk_next"
   | none => true) &&
  (if holdB p then
     (ins.succs p).all (fun p' => holdB p' && (pickB p' == pickB p)) &&
     (ins.def? != some (if pickB p then "q" else "eq")) &&
     (ins.def? != some (if pickB p then "pk" else "ek")) &&
     (ins.succs p).all (fun p' => siteB p' == siteB p && (p == 108 || p' != 109)) &&
     (ins.def? != some "lim") && (ins.def? != some "rnd") && (ins.def? != some "wi")
   else (ins.succs p).all (fun p' => !holdB p'))

def Lpcs : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51,
   52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76,
   77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
   101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120,
   121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140,
   141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 159, 160,
   161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179,
   180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 193, 194, 195, 196, 197, 198, 199,
   200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 216, 217, 218, 219,
   220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 236, 237, 238, 239,
   240, 241, 242, 243, 244, 245, 246, 247, 248]

set_option maxRecDepth 100000 in
theorem tblLock : allAt chkLock Lpcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem Lpcs_ns : ∀ p ∈ Lpcs, p ≠ 60 ∧ p ≠ 109 ∧ p ≠ 158 ∧ p ≠ 235 ∧
    p ≠ 40 ∧ p ≠ 89 ∧ p ≠ 130 ∧ p ≠ 215 := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverL : ∀ p, p < 249 →
    p ∈ Lpcs ∨ p = 28 ∨ p = 192 ∨ p = 40 ∨ p = 89 ∨ p = 130 ∨ p = 215 ∨
    p = 60 ∨ p = 109 ∨ p = 158 ∨ p = 235 := by decide +kernel

/-- The lock side of a CPU: the pick's section is longer. -/
def SEC (c : Cpu) : Nat := if 129 ≤ c.pc ∧ c.pc ≤ 160 then 47 else 15

/-- A step that neither takes nor serves. -/
structure LockSame (s : Sys n) (k : Fin n) (s' : Sys n) : Prop where
  own : ∀ q, s'.g "lk_owner" q = s.g "lk_owner" q
  nxt : ∀ q, s'.g "lk_next" q = s.g "lk_next" q
  hold : holding (s'.cpu k) ↔ holding (s.cpu k)
  same : holding (s.cpu k) → lq (s'.cpu k) = lq (s.cpu k) ∧ ltk (s'.cpu k) = ltk (s.cpu k) ∧
    SEC (s'.cpu k) = SEC (s.cpu k)
  site : holding (s.cpu k) → siteB (s'.cpu k).pc = siteB (s.cpu k).pc ∧
    ((s.cpu k).pc ≠ 108 → (s'.cpu k).pc ≠ 109) ∧
    (s'.cpu k).l "lim" = (s.cpu k).l "lim" ∧ (s'.cpu k).l "rnd" = (s.cpu k).l "rnd" ∧
    (s'.cpu k).l "wi" = (s.cpu k).l "wi"
  /-- Neither a release nor a take. -/
  ns : (s.cpu k).pc ≠ 60 ∧ (s.cpu k).pc ≠ 109 ∧ (s.cpu k).pc ≠ 158 ∧ (s.cpu k).pc ≠ 235 ∧
    (s.cpu k).pc ≠ 40 ∧ (s.cpu k).pc ≠ 89 ∧ (s.cpu k).pc ≠ 130 ∧ (s.cpu k).pc ≠ 215

/-- A step that takes a ticket. -/
structure LockTake (s : Sys n) (k : Fin n) (s' : Sys n) : Prop where
  pcs : (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 130 ∨ (s.cpu k).pc = 215
  nh : ¬ holding (s.cpu k)
  h' : holding (s'.cpu k)
  tk : ltk (s'.cpu k) = s.g "lk_next" (lq (s'.cpu k))
  own : ∀ q, s'.g "lk_owner" q = s.g "lk_owner" q
  nxt : ∀ q, s'.g "lk_next" q =
    if q = lq (s'.cpu k) then s.g "lk_next" q + 1 else s.g "lk_next" q

/-- A step that serves the next ticket. -/
structure LockServe (s : Sys n) (k : Fin n) (s' : Sys n) : Prop where
  pcs : (s.cpu k).pc = 60 ∨ (s.cpu k).pc = 109 ∨ (s.cpu k).pc = 158 ∨ (s.cpu k).pc = 235
  cr : inCrit (s.cpu k)
  nh' : ¬ holding (s'.cpu k)
  own : ∀ q, s'.g "lk_owner" q =
    if q = lq (s.cpu k) then s.g "lk_owner" q + 1 else s.g "lk_owner" q
  nxt : ∀ q, s'.g "lk_next" q = s.g "lk_next" q

theorem lockSame_tbl (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hchk : chkLock (s.cpu k).pc ins = true)
    (hns : (s.cpu k).pc ≠ 60 ∧ (s.cpu k).pc ≠ 109 ∧ (s.cpu k).pc ≠ 158 ∧ (s.cpu k).pc ≠ 235 ∧
      (s.cpu k).pc ≠ 40 ∧ (s.cpu k).pc ≠ 89 ∧ (s.cpu k).pc ≠ 130 ∧ (s.cpu k).pc ≠ 215) :
    LockSame s k (step prog s k v) := by
  simp only [chkLock, Bool.and_eq_true] at hchk
  obtain ⟨⟨hpl, hw⟩, hrest⟩ := hchk
  have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by rw [e] at hpl; simp [Instr.plain] at hpl
  have hg : ∀ w, (w = "lk_owner" ∨ w = "lk_next") → ∀ q, (step prog s k v).g w q = s.g w q := by
    intro w hw' q
    refine step_g_frame prog s k v hins (fun r hr hrx => ?_)
    rw [hr] at hw
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
    rcases hw' with e | e
    · exact hw.1 (by rw [← hrx.1, e])
    · exact hw.2 (by rw [← hrx.1, e])
  have hpc := step_pc_succs (v := v) hins hpl
  have hbF : ¬ holding (s.cpu k) → holdB (s.cpu k).pc = false := fun hh => by
    cases e : holdB (s.cpu k).pc
    · rfl
    · exact absurd ((holdB_iff _).1 e) hh
  refine ⟨hg _ (Or.inl rfl), hg _ (Or.inr rfl), ?_, ?_, ?_, hns⟩
  · by_cases hh : holding (s.cpu k)
    · have hb := (holdB_iff _).2 hh
      simp only [hb, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hrest
      exact ⟨fun _ => hh, fun _ => (holdB_iff _).1 (hrest.1.1.1.1.1.1 _ hpc).1⟩
    · simp only [hbF hh, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.not_eq_true'] at hrest
      have := hrest _ hpc
      exact ⟨fun h' => by rw [(holdB_iff _).2 h'] at this; exact absurd this (by decide),
             fun h' => absurd h' hh⟩
  · intro hh
    have hb := (holdB_iff _).2 hh
    simp only [hb, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hrest
    obtain ⟨⟨⟨⟨⟨⟨hs, hd1⟩, hd2⟩, -⟩, -⟩, -⟩, -⟩ := hrest
    have hside := (hs _ hpc).2
    by_cases hpk : pickB (s.cpu k).pc = true
    · have hpk' : pickB ((step prog s k v).cpu k).pc = true := by rw [hside]; exact hpk
      simp only [hpk, ↓reduceIte] at hd1 hd2
      have e1 := step_keeps_local prog s k v hins hsw hd1
      have e2 := step_keeps_local prog s k v hins hsw hd2
      have a := (pickB_iff _).1 hpk
      have a' := (pickB_iff _).1 hpk'
      simp only [lq, ltk, SEC, a, a', and_self, ↓reduceIte, e1, e2]
    · have hpk' : ¬ pickB ((step prog s k v).cpu k).pc = true := by rw [hside]; exact hpk
      have hpkF : pickB (s.cpu k).pc = false := by
        cases e : pickB (s.cpu k).pc
        · rfl
        · exact absurd e hpk
      simp only [hpkF, Bool.false_eq_true, ↓reduceIte] at hd1 hd2
      have e1 := step_keeps_local prog s k v hins hsw hd1
      have e2 := step_keeps_local prog s k v hins hsw hd2
      have a : ¬ (129 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 160) := fun h => hpk ((pickB_iff _).2 h)
      have a' : ¬ (129 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 160) :=
        fun h => hpk' ((pickB_iff _).2 h)
      simp only [lq, ltk, SEC, a, a', and_self, ↓reduceIte, e1, e2]
  · intro hh
    have hb := (holdB_iff _).2 hh
    simp only [hb, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq, Bool.or_eq_true] at hrest
    obtain ⟨⟨⟨⟨-, hs⟩, hl⟩, hr⟩, hwi⟩ := hrest
    have h1 := hs _ hpc
    refine ⟨h1.1, fun h100 => ?_, step_keeps_local prog s k v hins hsw hl,
      step_keeps_local prog s k v hins hsw hr, step_keeps_local prog s k v hins hsw hwi⟩
    rcases h1.2 with e | e
    · exact absurd e h100
    · exact e

theorem lockTake (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 130 ∨ (s.cpu k).pc = 215) :
    LockTake s k (step prog s k v) := by
  rcases hp with hp | hp | hp | hp <;>
  · step_simp hp prog_eq with [progL]
    constructor <;> first
      | (simp [holding, lq, ltk, hp, upd_apply, Store.set_def]; done)
      | (simp [holding, lq, ltk, hp, upd_apply, Store.set_def]; intro q; split <;> simp_all)

theorem lockServe (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 60 ∨ (s.cpu k).pc = 109 ∨ (s.cpu k).pc = 158 ∨ (s.cpu k).pc = 235) :
    LockServe s k (step prog s k v) := by
  rcases hp with hp | hp | hp | hp <;>
  · step_simp hp prog_eq with [progL]
    constructor <;> first
      | (simp [holding, inCrit, lq, hp, upd_apply, Store.set_def]; done)
      | (simp [holding, inCrit, lq, hp, upd_apply, Store.set_def]; intro q; split <;> simp_all)

/-- Every step takes a ticket, serves one, or does neither. -/
theorem lock_cases {Q : Nat → List Nat} (hJ : JQ s Q) (k : Fin n) (v : Nat) :
    LockSame s k (step prog s k v) ∨ LockTake s k (step prog s k v) ∨
    LockServe s k (step prog s k v) := by
  by_cases hlt : (s.cpu k).pc < 249
  · rcases coverL _ hlt with hm | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblLock hm
      exact Or.inl (lockSame_tbl k v hins hchk (Lpcs_ns _ hm))
    · refine Or.inl ?_
      have hh0 : ¬ holding (s.cpu k) := by simp [holding, hp]
      step_simp hp prog_eq with [progL]
      exact ⟨fun _ => rfl, fun _ => rfl, by simp [holding, hp], fun hh => absurd hh hh0,
        fun hh => absurd hh hh0, by omega⟩
    · refine Or.inl ?_
      have hnh : ¬ holding ((step prog s k v).cpu k) := by
        step_simp hp prog_eq with [progL]
        simp only [upd_same]
        by_cases e : (s.cpu k).l "next" = (s.cpu k).l "cur"
        · simp [e, holding]
        · simp only [upd_ne _ _ _ _ e]
          exact fun hh => hJ.ctx ((s.cpu k).l "next") (jreg_of_holding hh)
      have hg : (step prog s k v).g = s.g := by step_simp hp prog_eq with [progL]
      have hh0 : ¬ holding (s.cpu k) := by simp [holding, hp]
      exact ⟨fun _ => by rw [hg], fun _ => by rw [hg], ⟨fun h => absurd h hnh, fun h => absurd h hh0⟩,
        fun hh => absurd hh hh0, fun hh => absurd hh hh0, by omega⟩
    · exact Or.inr (Or.inl (lockTake k v (Or.inl hp)))
    · exact Or.inr (Or.inl (lockTake k v (Or.inr (Or.inl hp))))
    · exact Or.inr (Or.inl (lockTake k v (Or.inr (Or.inr (Or.inl hp)))))
    · exact Or.inr (Or.inl (lockTake k v (Or.inr (Or.inr (Or.inr hp)))))
    · exact Or.inr (Or.inr (lockServe k v (Or.inl hp)))
    · exact Or.inr (Or.inr (lockServe k v (Or.inr (Or.inl hp))))
    · exact Or.inr (Or.inr (lockServe k v (Or.inr (Or.inr (Or.inl hp)))))
    · exact Or.inr (Or.inr (lockServe k v (Or.inr (Or.inr (Or.inr hp)))))
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    have e : step prog s k v = s := by simp only [step, hnone]
    rw [e]
    exact Or.inl ⟨fun _ => rfl, fun _ => rfl, Iff.rfl, fun _ => ⟨rfl, rfl, rfl⟩,
      fun _ => ⟨rfl, fun _ => by omega, rfl, rfl, rfl⟩, by omega⟩

theorem tickets_step {Q : Nat → List Nat} (hJ : JQ s Q) (hT : Tickets s) (k : Fin n) (v : Nat) :
    Tickets (step prog s k v) := by
  have hother : ∀ c, c ≠ k → (step prog s k v).cpu c = s.cpu c :=
    fun c hc => step_cpu_other prog s k c v hc
  rcases lock_cases hJ k v with hS | hTk | hSv
  · intro q t ho hn
    rw [hS.own] at ho; rw [hS.nxt] at hn
    obtain ⟨c, hc, hq, ht⟩ := hT q t ho hn
    by_cases e : c = k
    · subst e
      obtain ⟨e1, e2, -⟩ := hS.same hc
      exact ⟨c, hS.hold.2 hc, e1.trans hq, e2.trans ht⟩
    · exact ⟨c, by rw [hother c e]; exact ⟨hc, hq, ht⟩⟩
  · intro q t ho hn
    rw [hTk.own] at ho; rw [hTk.nxt] at hn
    by_cases e : q = lq ((step prog s k v).cpu k) ∧ t = s.g "lk_next" q
    · exact ⟨k, hTk.h', e.1.symm, by rw [hTk.tk, ← e.1]; exact e.2.symm⟩
    · have hn' : t < s.g "lk_next" q := by
        by_cases e1 : q = lq ((step prog s k v).cpu k)
        · simp only [e1, ↓reduceIte] at hn
          have : t ≠ s.g "lk_next" q := fun e2 => e ⟨e1, e2⟩
          rw [e1] at this
          rw [e1]
          omega
        · simpa [e1] using hn
      obtain ⟨c, hc, hq, ht⟩ := hT q t ho hn'
      have hne : c ≠ k := fun e' => hTk.nh (e' ▸ hc)
      exact ⟨c, by rw [hother c hne]; exact ⟨hc, hq, ht⟩⟩
  · intro q t ho hn
    rw [hSv.own] at ho; rw [hSv.nxt] at hn
    have hk := ((hJ.lock.2.1 k).2.2 hSv.cr)
    by_cases e : q = lq (s.cpu k)
    · simp only [e, ↓reduceIte] at ho
      obtain ⟨c, hc, hq, ht⟩ := hT q t (by rw [e]; omega) hn
      have hne : c ≠ k := fun e' => by subst e'; omega
      exact ⟨c, by rw [hother c hne]; exact ⟨hc, hq, ht⟩⟩
    · simp only [e, ↓reduceIte] at ho
      obtain ⟨c, hc, hq, ht⟩ := hT q t ho hn
      have hne : c ≠ k := fun e' => by subst e'; exact e hq.symm
      exact ⟨c, by rw [hother c hne]; exact ⟨hc, hq, ht⟩⟩

theorem tickets_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) : Tickets s := by
  induction h with
  | refl => intro q t ho hn'; simp [init] at hn'
  | next i v hr ih =>
    obtain ⟨a, -, -, -, Q, L, hJ, -⟩ := rel_reach hn hr
    exact tickets_step hJ ih i v

/-! ## The switch lands at ENTRY -/

set_option maxRecDepth 100000 in
theorem phi_tbl91 : ∀ p, p < 249 → phi p = 91 → p = 193 := by decide +kernel

theorem phi_eq_91 {p : Nat} (h : phi p = 91) : p = 193 := by
  by_cases hlt : p < 249
  · exact phi_tbl91 p hlt h
  · rw [phi_big (by omega)] at h; omega

/-- The thread switched to resumes at ENTRY: loop.lean's fact, read
across the simulation. -/
theorem lands (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 192) : ((step prog s k v).cpu k).pc = 193 := by
  obtain ⟨a, ha, he, -, Q, L, hJ, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have hpa : (a.cpu k).pc = 90 := by rw [he.pc k, hp]; rfl
  have h1 : ¬ inScan (s.cpu k).pc := by unfold inScan; omega
  have hins : prog[(s.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hp, prog_eq]; rfl
  have hA : Scheduler.Loop.prog[(a.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hpa, Scheduler.Loop.prog_eq]; rfl
  have hjr : ¬ jreg ((step prog s k v).cpu k).pc := by
    step_simp hp prog_eq with [progL]
    simp only [upd_same]
    by_cases e : (s.cpu k).l "next" = (s.cpu k).l "cur"
    · simp [e, jreg]
    · simp only [upd_ne _ _ _ _ e]
      exact hJ.ctx ((s.cpu k).l "next")
  have h2' : ¬ inScan ((step prog s k v).cpu k).pc := fun hs =>
    hjr (by unfold jreg; unfold inScan at hs; omega)
  have hE : E (step prog s k v) (step Scheduler.Loop.prog a k v) := by
    unfold E
    rw [mask_step s k v h1 h2']
    exact switch_rel rm he (by rw [mask_pc]; exact hins) hA (by decide) (by decide)
      (by rw [mask_pc, hp]; decide)
  have := hE.pc k
  rw [hI.switch_lands k v hpa] at this
  exact phi_eq_91 this.symm

/-! ## What holds of every reachable state -/

/-- The queue's and the list's invariants with their callers'
obligations met, every ticket held, and the switch landing at ENTRY. -/
structure Good (s : Sys n) (Q : Nat → List Nat) (L : Lists n) : Prop where
  jq : JQ s Q
  jw : JW s L
  fq : Fresh s Q
  fw : FreshW s L
  tk : Tickets s
  land : ∀ k v, (s.cpu k).pc = 192 → ((step prog s k v).cpu k).pc = 193

theorem good_reach (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) :
    ∃ Q L, Good s Q L := by
  obtain ⟨a, ha, he, hO, Q, L, hJ, hW, hS, h2, hLQ⟩ := rel_reach hn h
  obtain ⟨hI, hB⟩ := Scheduler.Loop.bound_reach hn ha
  exact ⟨Q, L, hJ, hW, fresh_of he hJ hW h2 hLQ hI, freshW_of he h2 hI hB, tickets_reach hn h,
    fun k v hp => lands hn h k v hp⟩

/-! ## The ranks

A ticket's tenure, counted in its holder's steps once the ticket is
being served: the spin's steps to see that (`notice`), then the lock
section (`rkSec`). -/

/-- A ticket's cost to those behind it, at most. -/
def CORE : Nat := 53

/-- Steps for a spinner whose ticket is being served to leave the spin. -/
def notice (c : Cpu) : Nat :=
  if c.pc = 41 ∨ c.pc = 90 ∨ c.pc = 131 ∨ c.pc = 216 then 2
  else if c.pc = 42 ∨ c.pc = 91 ∨ c.pc = 132 ∨ c.pc = 217 then (if lsv c = ltk c then 1 else 5)
  else if c.pc = 43 ∨ c.pc = 92 ∨ c.pc = 133 ∨ c.pc = 218 then 4
  else if c.pc = 44 ∨ c.pc = 93 ∨ c.pc = 134 ∨ c.pc = 219 then 3
  else (if lsv c = ltk c then 2 else 6)

/-- Steps left in the lock section, the release included. The pick's
scan is the only loop: at most eight steps a level. -/
def rkSec (c : Cpu) : Nat :=
  if c.pc ≤ 60 then 61 - c.pc
  else if c.pc ≤ 109 then 110 - c.pc
  else if c.pc = 136 then 47
  else if c.pc = 137 then 46
  else if c.pc = 138 then 13 + (4 - c.l "pp") * 8
  else if c.pc = 139 then 12 + (4 - c.l "pp") * 8
  else if c.pc = 140 then 11 + (4 - c.l "pp") * 8
  else if c.pc = 141 then 10 + (4 - c.l "pp") * 8
  else if c.pc = 142 then 17
  else if c.pc = 143 then 16
  else if c.pc = 144 then 15
  else if c.pc = 145 then 15 + (3 - c.l "pp") * 8
  else if c.pc = 146 then 14 + (4 - c.l "pp") * 8
  else if c.pc ≤ 158 then 159 - c.pc
  else 236 - c.pc

/-- Steps left in a tenure whose ticket is being served. -/
def rkOwner (c : Cpu) : Nat := if inCrit c then rkSec c else notice c + SEC c

set_option hygiene false in
/-- One step of a tenure being served lowers its rank. -/
macro "rk2_k " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             first
              | (simp [rkOwner, inCrit, notice, rkSec, SEC, lsv, ltk, lq, $hp:ident, upd_apply, *]; done)
              | (simp [rkOwner, inCrit, notice, rkSec, SEC, lsv, ltk, lq, $hp:ident, upd_apply, *]
                 omega)))

theorem rk_dec_A (k : Fin n) (v : Nat)
    (hr : 41 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 59)
    (ht : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k))) :
    rkOwner ((step prog s k v).cpu k) < rkOwner (s.cpu k) := by
  pc_cases (s.cpu k).pc : 41 .. 60 with hp
  · omega
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 41
  · clear ht   -- 42
    by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 43
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 44
  · clear ht   -- 45
    by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 46
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 47
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 48
  · clear ht   -- 49
    by_cases hc : (s.cpu k).l "eh" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 50
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 51
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 52
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 53
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 54
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 55
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 56
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 57
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 58
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 59
  · omega

theorem rk_dec_B (k : Fin n) (v : Nat)
    (hr : 90 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 108)
    (ht : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k))) :
    rkOwner ((step prog s k v).cpu k) < rkOwner (s.cpu k) := by
  pc_cases (s.cpu k).pc : 90 .. 109 with hp
  · omega
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 90
  · clear ht   -- 91
    by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 92
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 93
  · clear ht   -- 94
    by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 95
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 96
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 97
  · clear ht   -- 98
    by_cases hc : (s.cpu k).l "eh" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 99
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 100
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 101
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 102
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 103
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 104
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 105
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 106
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 107
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 108
  · omega

theorem rk_dec_P {Q : Nat → List Nat} (hJ : JQ s Q) (k : Fin n) (v : Nat)
    (hr : 131 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 157)
    (ht : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k))) :
    rkOwner ((step prog s k v).cpu k) < rkOwner (s.cpu k) := by
  have h1 := (hJ.cpu k).ppLt
  have h2 := (hJ.cpu k).fpp
  pc_cases (s.cpu k).pc : 131 .. 158 with hp
  · omega
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 131
  · clear ht; simp [hp] at h1 h2   -- 132
    by_cases hc : (s.cpu k).l "ps" = (s.cpu k).l "pk"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 133
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 134
  · clear ht; simp [hp] at h1 h2   -- 135
    by_cases hc : (s.cpu k).l "ps" = (s.cpu k).l "pk"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 136
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 137
  · clear ht; simp [hp] at h1 h2   -- 138
    by_cases hc : (s.cpu k).l "pp" < 4
    · -- on, or out at the limit (Linear PEB-726): the rank falls either way
      by_cases hw : (s.cpu k).l "pp" < (s.cpu k).l "lw" + 1
      · rk2_k hp
      · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 139
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 140
  · clear ht; simp [hp] at h1 h2   -- 141
    by_cases hc : (s.cpu k).l "next" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 142
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 143
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 144
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 145
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 146
  · clear ht; simp [hp] at h1 h2   -- 147
    by_cases hc : (s.cpu k).l "next" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 148
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 149
  · clear ht; simp [hp] at h1 h2   -- 150
    by_cases hc : (s.cpu k).l "nx" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 151
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 152
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 153
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 154
  · clear ht; simp [hp] at h1 h2   -- 155
    by_cases hc : (s.cpu k).l "next" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 156
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 157
  · omega

theorem rk_dec_C (k : Fin n) (v : Nat)
    (hr : 216 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 234)
    (ht : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k))) :
    rkOwner ((step prog s k v).cpu k) < rkOwner (s.cpu k) := by
  pc_cases (s.cpu k).pc : 216 .. 235 with hp
  · omega
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 216
  · clear ht   -- 217
    by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 218
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 219
  · clear ht   -- 220
    by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 221
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 222
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 223
  · clear ht   -- 224
    by_cases hc : (s.cpu k).l "eh" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 225
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 226
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 227
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 228
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 229
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 230
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 231
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 232
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 233
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 234
  · omega

/-- Every step of a CPU whose ticket is being served, short of the
release, lowers its rank. -/
theorem rkOwner_dec {Q : Nat → List Nat} (hJ : JQ s Q) (k : Fin n) (v : Nat)
    (hh : holding (s.cpu k)) (ht : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k)))
    (hns : (s.cpu k).pc ≠ 60 ∧ (s.cpu k).pc ≠ 109 ∧ (s.cpu k).pc ≠ 158 ∧ (s.cpu k).pc ≠ 235) :
    rkOwner ((step prog s k v).cpu k) < rkOwner (s.cpu k) := by
  unfold holding at hh
  rcases hh with hh | hh | hh | hh
  · exact rk_dec_A k v (by omega) ht
  · exact rk_dec_B k v (by omega) ht
  · exact rk_dec_P hJ k v (by omega) ht
  · exact rk_dec_C k v (by omega) ht

/-! ## The measure

A CPU `d` in `schedule`, from the drain's exchange at 72 to the return
at 248. `rest` is what it has left to do by itself, with every wait
still ahead of it budgeted at its worst; `pn` and `lockPart` are the
wait it is in. -/

theorem notice_le (c : Cpu) : notice c ≤ 6 ∧ 0 < notice c := by
  unfold notice; (repeat' split) <;> omega

theorem rkSec_bd {c : Cpu} (h : inCrit c) : 0 < rkSec c ∧ rkSec c ≤ 47 := by
  unfold inCrit at h
  by_cases h1 : c.pc ≤ 60
  · simp only [rkSec, h1, ↓reduceIte]; omega
  · by_cases h2 : c.pc ≤ 109
    · simp only [rkSec, h1, h2, ↓reduceIte]; omega
    · by_cases h3 : c.pc ≤ 158
      · pc_cases c.pc : 136 .. 159 with hp <;> first | omega | (simp [rkSec, hp] <;> omega)
      · simp only [rkSec, h1, h2, h3, show ¬ c.pc = 136 from by omega,
          show ¬ c.pc = 137 from by omega, show ¬ c.pc = 138 from by omega,
          show ¬ c.pc = 139 from by omega, show ¬ c.pc = 140 from by omega,
          show ¬ c.pc = 141 from by omega, show ¬ c.pc = 142 from by omega,
          show ¬ c.pc = 143 from by omega, show ¬ c.pc = 144 from by omega,
          show ¬ c.pc = 145 from by omega, show ¬ c.pc = 146 from by omega, ↓reduceIte]
        omega

theorem SEC_bd (c : Cpu) : 15 ≤ SEC c ∧ SEC c ≤ 47 := by unfold SEC; split <;> omega

theorem rkOwner_le (c : Cpu) : rkOwner c ≤ CORE := by
  unfold rkOwner CORE
  split
  · rename_i h; have := (rkSec_bd h).2; omega
  · have := (notice_le c).1; have := (SEC_bd c).2; omega

theorem rkOwner_pos (c : Cpu) : 0 < rkOwner c := by
  unfold rkOwner
  split
  · rename_i h; exact (rkSec_bd h).1
  · have := (notice_le c).2; omega

theorem rkOwner_spin {c : Cpu} (hn : ¬ inCrit c) : rkOwner c ≤ SEC c + 6 := by
  unfold rkOwner; simp only [hn, ↓reduceIte]; have := (notice_le c).1; omega

/-- What CPU `c` costs a CPU waiting with ticket `tk` at lock `q`
whose owner word reads `o`: nothing unless it holds an earlier ticket;
then its rank if that ticket is being served, a whole tenure if not. -/
def costAhead (o q tk : Nat) (c : Cpu) : Nat :=
  if holding c ∧ lq c = q ∧ ltk c < tk then (if ltk c = o then rkOwner c else CORE) else 0

theorem costAhead_le (o q tk : Nat) (c : Cpu) : costAhead o q tk c ≤ CORE := by
  unfold costAhead
  split
  · split
    · exact rkOwner_le c
    · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- The tenures ahead of `c` at its lock. -/
def wait (s : Sys n) (c : Cpu) : Nat :=
  cpuSum s.cpu (costAhead (s.g "lk_owner" (lq c)) (lq c) (ltk c))

theorem wait_le (s : Sys n) (c : Cpu) : wait s c ≤ n * CORE :=
  cpuSum_le_mul (fun j => costAhead_le _ _ _ (s.cpu j))

/-- A ticket's tenure for its holder `c`: its own rank once its ticket
is served; until then the section and the spin's exit to come, and the
tenures ahead. -/
def lockPart (s : Sys n) (c : Cpu) : Nat :=
  if holding c then
    (if s.g "lk_owner" (lq c) = ltk c then rkOwner c else SEC c + 6 + wait s c)
  else 0

theorem lockPart_out {c : Cpu} (h : ¬ holding c) : lockPart s c = 0 := by simp [lockPart, h]

theorem lockPart_le (s : Sys n) {c : Cpu} (hn : ¬ inCrit c) : lockPart s c ≤ SEC c + 6 + n * CORE := by
  unfold lockPart
  split
  · split
    · have := rkOwner_spin hn; omega
    · have := wait_le s c; omega
  · omega

/-- A lock: the tenures ahead, and the spin's exit. -/
def LK (n : Nat) : Nat := n * CORE + 6
/-- `sched_finish`, from ENTRY. -/
def FIN (n : Nat) : Nat := 56 + LK n
/-- From the pick's end through the switch and the finish. -/
def B168 (n : Nat) : Nat := 25 + FIN n
/-- One round of the pick: a queue's lock and its scan. -/
def RB (n : Nat) : Nat := 64 + n * CORE
/-- From the drain's end. -/
def B118 (n : Nat) : Nat := B168 n + 5 * RB n + 10
/-- One drained thread: its link, the home queue's lock, the insert,
the count. -/
def TB (n : Nat) : Nat := 41 + n * CORE

/-- The drain's batch in the program (scheduler/wakebatch.lean's
`BATCH`, the kernel's DRAIN_BATCH's stand-in): the loop's test at 76
reads it. -/
def BATCH : Nat := 2

theorem batch_is : BATCH = Scheduler.WakeBatch.BATCH := rfl

theorem batch_in_prog : prog[76]? = some (.br (.and (.ne (.var "wc") (.sym "THREAD_NONE" 0))
    (.lt (.var "wi") (.sym "DRAIN_BATCH" BATCH))) 114) := by
  rw [prog_eq]; rfl

/-- The kernel's batch (scheduler/wakebatch.lean, `DRAIN_BATCH`): what
the bounds are stated in. The program's is within it. -/
abbrev DB : Nat := Scheduler.WakeBatch.DRAIN_BATCH

theorem batch_le : BATCH ≤ DB := by decide

/-- The bound: a whole pass through `schedule` on `n` CPUs, in steps of
the CPUs waited on. At most `DRAIN_BATCH` threads drained, whatever
the list's length; five rounds of the pick; the finish. -/
def SCHED_MAX (n : Nat) : Nat := DB * TB n + 11 + B118 n

/-- What `c` has left to do itself. The drain's trips are counted by
the batch: `BATCH - wi` of them are left at the loop's test, whatever
is on the chain, so the chain's length (the second family's `ℓ`, kept
as an argument so that the statements built on this one stand) is not
read. Before the count is set the trips are budgeted at the kernel's
batch. -/
def rest (n : Nat) (c : Cpu) (_ℓ : Nat) : Nat :=
  if c.pc ≤ 75 then DB * TB n + (81 - c.pc) + B118 n
  else if c.pc = 76 then (BATCH - c.l "wi") * TB n + 5 + B118 n
  else if c.pc ≤ 80 then (BATCH - c.l "wi" - 1) * TB n + (39 + n * CORE) + B118 n
  else if c.pc ≤ 89 then (BATCH - c.l "wi" - 1) * TB n + (31 + n * CORE + (89 - c.pc)) + B118 n
  else if c.pc ≤ 108 then (BATCH - c.l "wi" - 1) * TB n + 9 + B118 n
  else if c.pc = 109 then (BATCH - c.l "wi" - 1) * TB n + 9 + B118 n
  else if c.pc ≤ 113 then
    (if c.pc = 113 then (BATCH - c.l "wi") * TB n + 6 + B118 n
     else (BATCH - c.l "wi" - 1) * TB n + (119 - c.pc) + B118 n)
  else if c.pc ≤ 117 then (118 - c.pc) + B118 n
  else if c.pc ≤ 126 then B168 n + 5 * RB n + 1 + (127 - c.pc)
  else if c.pc = 127 then B168 n + (c.l "lim" - c.l "rnd") * RB n + 1
  else if c.pc ≤ 130 then
    B168 n + (c.l "lim" - c.l "rnd" - 1) * RB n + (192 + n * CORE - c.pc)
  else if c.pc ≤ 158 then B168 n + (c.l "lim" - c.l "rnd" - 1) * RB n + 8
  else if c.pc ≤ 161 then B168 n + (c.l "lim" - c.l "rnd" - 1) * RB n + (167 - c.pc)
  else if c.pc = 162 then B168 n + (c.l "lim" - c.l "rnd") * RB n + 5
  else if c.pc = 163 then B168 n + (c.l "lim" - c.l "rnd") * RB n + 4
  else if c.pc = 164 then B168 n + (c.l "lim" - c.l "rnd") * RB n + 3
  else if c.pc = 165 then B168 n + (c.l "lim" - c.l "rnd") * RB n + 4
  else if c.pc = 166 then B168 n + (c.l "lim" - c.l "rnd") * RB n + 3
  else if c.pc = 167 then B168 n + (c.l "lim" - c.l "rnd") * RB n + 2
  else if c.pc ≤ 192 then (193 - c.pc) + FIN n
  else if c.pc ≤ 215 then (249 - c.pc) + LK n
  else if c.pc ≤ 235 then 13
  else 249 - c.pc

/-- Steps for a drainer whose thread's link is written to pass the
test for PENDING. -/
def pnotice (c : Cpu) : Nat :=
  if c.pc = 77 then 2 else if c.pc = 79 then 3
  else if c.pc = 78 then (if c.l "wn" = PENDING then 4 else 1)
  else (if c.l "wn" = PENDING then 5 else 2)

/-- The wait on a link: one step of its pusher while it reads PENDING. -/
def pn (g : Store) (c : Cpu) : Nat :=
  if 77 ≤ c.pc ∧ c.pc ≤ 80 then (if g "wnext" (c.l "wc") = PENDING then 6 else pnotice c) else 0

theorem pnotice_le (c : Cpu) : pnotice c ≤ 5 := by
  unfold pnotice; (repeat' split) <;> omega

/-- The ranking of `d`'s pass through `schedule`. -/
def mu (s : Sys n) (d : Fin n) (ℓ : Nat) : Nat :=
  rest n (s.cpu d) ℓ + pn s.g (s.cpu d) + lockPart s (s.cpu d)

/-- In `schedule`, past the test's arrivals. -/
def inSched (p : Nat) : Prop := 70 ≤ p ∧ p ≤ 248

/-- The pick's round count is at most five: what the choice of the
online count and the assignment of the limit leave in the locals. -/
def LocalInv (c : Cpu) : Prop :=
  ((119 ≤ c.pc ∧ c.pc ≤ 121) → c.l "nc" ≤ 4) ∧
  ((c.pc = 120 ∨ (122 ≤ c.pc ∧ c.pc ≤ 167)) → c.l "lim" ≤ 5) ∧
  ((77 ≤ c.pc ∧ c.pc ≤ 112) → c.l "wi" < BATCH)

/-- The CPU `d` is waiting on: the holder of the ticket being served
while `d` spins behind it; the pusher of the thread whose link `d`
reads as PENDING; otherwise `d` itself. -/
def Aw (d : Fin n) (s : Sys n) (k : Fin n) : Prop :=
  if holding (s.cpu d) ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) then
    holding (s.cpu k) ∧ lq (s.cpu k) = lq (s.cpu d) ∧
      ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d))
  else if (77 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 80) ∧
      s.g "wnext" ((s.cpu d).l "wc") = PENDING then
    linking (s.cpu k) ((s.cpu d).l "wc")
  else k = d

theorem rest_B {c : Cpu} (n ℓ : Nat) (h1 : 90 ≤ c.pc) (h2 : c.pc ≤ 108) :
    rest n c ℓ = (BATCH - c.l "wi" - 1) * TB n + 9 + B118 n := by
  unfold rest
  simp only [show ¬ c.pc ≤ 75 from by omega, show ¬ c.pc = 76 from by omega, show ¬ c.pc ≤ 80 from by omega, show ¬ c.pc ≤ 89 from by omega, h2, ↓reduceIte]

theorem rest_P {c : Cpu} (n ℓ : Nat) (h1 : 131 ≤ c.pc) (h2 : c.pc ≤ 158) :
    rest n c ℓ = B168 n + (c.l "lim" - c.l "rnd" - 1) * RB n + 8 := by
  unfold rest
  simp only [show ¬ c.pc ≤ 75 from by omega, show ¬ c.pc = 76 from by omega, show ¬ c.pc ≤ 80 from by omega, show ¬ c.pc ≤ 89 from by omega, show ¬ c.pc ≤ 108 from by omega, show ¬ c.pc = 109 from by omega, show ¬ c.pc ≤ 113 from by omega, show ¬ c.pc ≤ 117 from by omega, show ¬ c.pc ≤ 126 from by omega, show ¬ c.pc = 127 from by omega, show ¬ c.pc ≤ 130 from by omega, h2, ↓reduceIte]

theorem rest_C {c : Cpu} (n ℓ : Nat) (h1 : 216 ≤ c.pc) (h2 : c.pc ≤ 235) :
    rest n c ℓ = 13 := by
  unfold rest
  simp only [show ¬ c.pc ≤ 75 from by omega, show ¬ c.pc = 76 from by omega, show ¬ c.pc ≤ 80 from by omega, show ¬ c.pc ≤ 89 from by omega, show ¬ c.pc ≤ 108 from by omega, show ¬ c.pc = 109 from by omega, show ¬ c.pc ≤ 113 from by omega, show ¬ c.pc ≤ 117 from by omega, show ¬ c.pc ≤ 126 from by omega, show ¬ c.pc = 127 from by omega, show ¬ c.pc ≤ 130 from by omega, show ¬ c.pc ≤ 158 from by omega, show ¬ c.pc ≤ 161 from by omega, show ¬ c.pc = 162 from by omega, show ¬ c.pc = 163 from by omega, show ¬ c.pc = 164 from by omega, show ¬ c.pc = 165 from by omega, show ¬ c.pc = 166 from by omega, show ¬ c.pc = 167 from by omega, show ¬ c.pc ≤ 192 from by omega, show ¬ c.pc ≤ 215 from by omega, h2, ↓reduceIte]

/-! A list without duplicates of numbers below a bound is no longer
than the bound. -/

theorem nodup_lt : ∀ (m : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < m) → l.length ≤ m
  | 0, l, _, h => by
    cases l with
    | nil => simp
    | cons a l => exact absurd (h a List.mem_cons_self) (by omega)
  | m + 1, l, hn, h => by
    have h1 : (l.erase m).Nodup := hn.sublist List.erase_sublist
    have h2 : ∀ x ∈ l.erase m, x < m := fun x hx => by
      have hx' := hn.mem_erase_iff.1 hx
      have := h x hx'.2
      omega
    have h3 := nodup_lt m (l.erase m) h1 h2
    have h4 := List.length_erase (a := m) (l := l)
    split at h4 <;> omega

/-- A wake list is no longer than the cap on threads. -/
theorem LH_len {L : Lists n} (h : JW s L) (x : Nat) :
    (L.LH x).length ≤ Threads.THREADS_MAX := by
  have h0 : (0 : Nat) ∉ L.LH x := fun hm => Chain.mem_ne_zero (h.chH x) hm rfl
  have := nodup_lt 13 (0 :: L.LH x) (List.nodup_cons.2 ⟨h0, h.nodH x⟩) (fun y hy => by
    rcases List.mem_cons.1 hy with e | e
    · omega
    · have := h.bnd y (Or.inl ⟨x, e⟩); omega)
  simp only [List.length_cons] at this
  have := twelve_capped
  omega

theorem Lstep_LD_other {k d : Fin n} (L : Lists n) (h : d ≠ k) :
    (Lstep s k L).LD d = L.LD d := by
  unfold Lstep
  split
  · rfl
  · split
    · simp [Lists.take, upd_apply, h]
    · split
      · simp [Lists.take, upd_apply, h]
      · split
        · simp [Lists.drop, upd_apply, h]
        · split
          · simp [Lists.leave, upd_apply, h]
          · rfl

/-! ## A step of another CPU

It leaves `d`'s own record alone, so `rest` is as it was; what it can
change is the owner word of the lock `d` waits at, its own place in
that queue, and the link `d` waits on. -/

theorem cost_nh {c : Cpu} (h : ¬ holding c) (o q tk : Nat) : costAhead o q tk c = 0 := by
  simp [costAhead, h]

/-- A step that neither takes nor serves: its CPU's cost to a waiter
does not grow, and falls if its ticket is the one being served. -/
theorem cost_same {Q : Nat → List Nat} (hJ : JQ s Q) (k : Fin n) (v : Nat)
    (hS : LockSame s k (step prog s k v)) (q tk : Nat) :
    costAhead (s.g "lk_owner" q) q tk ((step prog s k v).cpu k) ≤
      costAhead (s.g "lk_owner" q) q tk (s.cpu k) ∧
    (holding (s.cpu k) → lq (s.cpu k) = q → ltk (s.cpu k) = s.g "lk_owner" q →
      ltk (s.cpu k) < tk →
      costAhead (s.g "lk_owner" q) q tk ((step prog s k v).cpu k) <
        costAhead (s.g "lk_owner" q) q tk (s.cpu k)) := by
  by_cases hk : holding (s.cpu k)
  · obtain ⟨e1, e2, -⟩ := hS.same hk
    have hk' := hS.hold.2 hk
    unfold costAhead
    rw [e1, e2]
    simp only [hk, hk', true_and]
    by_cases ha : lq (s.cpu k) = q ∧ ltk (s.cpu k) < tk
    · simp only [ha, and_self, ↓reduceIte]
      by_cases ho : ltk (s.cpu k) = s.g "lk_owner" q
      · simp only [ho, ↓reduceIte]
        have := rkOwner_dec hJ k v hk (by rw [ha.1]; exact ho)
          ⟨hS.ns.1, hS.ns.2.1, hS.ns.2.2.1, hS.ns.2.2.2.1⟩
        exact ⟨Nat.le_of_lt this, fun _ _ _ _ => this⟩
      · simp only [ho, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun _ _ h3 _ => h3.elim⟩
    · simp only [ha, ↓reduceIte]
      exact ⟨Nat.le_refl _, fun _ h2 _ h4 => absurd ⟨h2, h4⟩ ha⟩
  · have hk' : ¬ holding ((step prog s k v).cpu k) := fun h => hk (hS.hold.1 h)
    rw [cost_nh hk, cost_nh hk']
    exact ⟨Nat.le_refl _, fun h => absurd h hk⟩

/-- A ticket taken now is behind every ticket already held. -/
theorem cost_take (k : Fin n) (v : Nat) (hT : LockTake s k (step prog s k v)) (o q tk : Nat)
    (hlt : tk < s.g "lk_next" q) : costAhead o q tk ((step prog s k v).cpu k) = 0 := by
  unfold costAhead
  have : ¬ (holding ((step prog s k v).cpu k) ∧ lq ((step prog s k v).cpu k) = q ∧
      ltk ((step prog s k v).cpu k) < tk) := fun ⟨_, e, h⟩ => by
    rw [hT.tk, e] at h; omega
  simp only [this, ↓reduceIte]

/-- A ticket being served stays so until its own holder releases. -/
theorem turn_other {Q : Nat → List Nat} (hJ : JQ s Q) (d k : Fin n) (hkd : k ≠ d) (v : Nat)
    (hh : holding (s.cpu d)) (ht : s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d)) :
    (step prog s k v).g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d) := by
  rcases lock_cases hJ k v with hS | hT | hV
  · rw [hS.own]; exact ht
  · rw [hT.own]; exact ht
  · have hne : lq (s.cpu d) ≠ lq (s.cpu k) := fun e => by
      have h1 := (hJ.lock.2.1 k).2.2 hV.cr
      have := hJ.lock.2.2 k d hkd (holding_of_inCrit hV.cr) hh e.symm
      rw [← e] at h1
      exact this (h1.trans ht)
    rw [hV.own]; simp only [hne, ↓reduceIte]; exact ht

/-- A waiter's queue after another CPU's step: its turn has come, with
a tenure ahead of it just ended; or the tenures ahead did not grow, and
shrank if the CPU that stepped holds the ticket being served. -/
theorem wait_other {Q : Nat → List Nat} (hJ : JQ s Q) (d k : Fin n) (hkd : k ≠ d) (v : Nat)
    (hh : holding (s.cpu d)) (hne : s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)) :
    ((step prog s k v).g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d) ∧ 0 < wait s (s.cpu d) ∧
      ¬ inCrit (s.cpu d)) ∨
    ((step prog s k v).g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) ∧
      wait (step prog s k v) (s.cpu d) ≤ wait s (s.cpu d) ∧
      ((holding (s.cpu k) ∧ lq (s.cpu k) = lq (s.cpu d) ∧
          ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d))) →
        wait (step prog s k v) (s.cpu d) < wait s (s.cpu d))) := by
  have hL := hJ.lock
  have hd := (hL.2.1 d).1 hh
  have hother : ∀ j, j ≠ k → (step prog s k v).cpu j = s.cpu j :=
    fun j hj => step_cpu_other prog s k j v hj
  rcases lock_cases hJ k v with hS | hT | hV
  · refine Or.inr ⟨by rw [hS.own]; exact hne, ?_, ?_⟩
    · unfold wait
      rw [hS.own]
      refine cpuSum_mono (fun j => ?_)
      by_cases hj : j = k
      · subst hj; exact (cost_same hJ j v hS _ _).1
      · rw [hother j hj]; exact Nat.le_refl _
    · rintro ⟨hk, hq, ho⟩
      unfold wait
      rw [hS.own]
      refine cpuSum_lt (fun j => ?_) k ((cost_same hJ k v hS _ _).2 hk hq ho (by omega))
      by_cases hj : j = k
      · subst hj; exact (cost_same hJ j v hS _ _).1
      · rw [hother j hj]; exact Nat.le_refl _
  · refine Or.inr ⟨by rw [hT.own]; exact hne, ?_, fun h => absurd h.1 hT.nh⟩
    unfold wait
    rw [hT.own]
    refine cpuSum_mono (fun j => ?_)
    by_cases hj : j = k
    · subst hj; rw [cost_take j v hT _ _ _ hd.2]; exact Nat.zero_le _
    · rw [hother j hj]; exact Nat.le_refl _
  · have hkh := holding_of_inCrit hV.cr
    by_cases hq : lq (s.cpu k) = lq (s.cpu d)
    · have hown : (step prog s k v).g "lk_owner" (lq (s.cpu d)) =
          s.g "lk_owner" (lq (s.cpu d)) + 1 := by
        rw [hV.own]; simp only [hq, ↓reduceIte]
      have hk0 : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d)) := by
        have := (hL.2.1 k).2.2 hV.cr
        rw [hq] at this; exact this
      have kterm : costAhead (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))
          (s.cpu k) = rkOwner (s.cpu k) := by
        unfold costAhead
        have : holding (s.cpu k) ∧ lq (s.cpu k) = lq (s.cpu d) ∧ ltk (s.cpu k) < ltk (s.cpu d) :=
          ⟨hkh, hq, by omega⟩
        simp only [this, and_self, ↓reduceIte]
        simp only [hk0, ↓reduceIte]
      have hpos := rkOwner_pos (s.cpu k)
      by_cases ht' : s.g "lk_owner" (lq (s.cpu d)) + 1 = ltk (s.cpu d)
      · refine Or.inl ⟨hown.trans ht', ?_, fun hc => hne ((hL.2.1 d).2.2 hc).symm⟩
        have := cpuSum_ge s.cpu
          (costAhead (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))) k
        rw [kterm] at this
        unfold wait
        omega
      · have X : wait (step prog s k v) (s.cpu d) < wait s (s.cpu d) := by
          unfold wait
          rw [hown]
          refine cpuSum_lt (fun j => ?_) k (by rw [cost_nh hV.nh', kterm]; exact hpos)
          by_cases hj : j = k
          · subst hj; rw [cost_nh hV.nh']; exact Nat.zero_le _
          · rw [hother j hj]
            unfold costAhead
            by_cases ha : holding (s.cpu j) ∧ lq (s.cpu j) = lq (s.cpu d) ∧
                ltk (s.cpu j) < ltk (s.cpu d)
            · have hjo : ltk (s.cpu j) ≠ s.g "lk_owner" (lq (s.cpu d)) := fun e =>
                hL.2.2 j k hj ha.1 hkh (ha.2.1.trans hq.symm) (e.trans hk0.symm)
              simp only [ha, and_self, hjo, ↓reduceIte]
              split
              · exact rkOwner_le _
              · exact Nat.le_refl _
            · simp only [ha, ↓reduceIte]; exact Nat.le_refl _
        exact Or.inr ⟨by rw [hown]; exact ht', Nat.le_of_lt X, fun _ => X⟩
    · have hown : (step prog s k v).g "lk_owner" (lq (s.cpu d)) =
          s.g "lk_owner" (lq (s.cpu d)) := by
        rw [hV.own]; simp only [Ne.symm hq, ↓reduceIte]
      refine Or.inr ⟨by rw [hown]; exact hne, ?_, fun h => absurd h.2.1 hq⟩
      unfold wait
      rw [hown]
      refine cpuSum_mono (fun j => ?_)
      by_cases hj : j = k
      · subst hj; rw [cost_nh hV.nh']; exact Nat.zero_le _
      · rw [hother j hj]; exact Nat.le_refl _

theorem lockPart_other_le {Q : Nat → List Nat} (hJ : JQ s Q) (d k : Fin n) (hkd : k ≠ d)
    (v : Nat) : lockPart (step prog s k v) (s.cpu d) ≤ lockPart s (s.cpu d) := by
  by_cases hh : holding (s.cpu d)
  · by_cases ht : s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d)
    · have ht' := turn_other hJ d k hkd v hh ht
      simp only [lockPart, hh, ht, ht', ↓reduceIte]
      exact Nat.le_refl _
    · rcases wait_other hJ d k hkd v hh ht with ⟨e, hpos, hnc⟩ | ⟨e, hle, -⟩
      · simp only [lockPart, hh, ht, e, ↓reduceIte]
        have := rkOwner_spin hnc
        omega
      · simp only [lockPart, hh, ht, e, ↓reduceIte]
        omega
  · rw [lockPart_out hh, lockPart_out hh]; exact Nat.le_refl _

theorem lockPart_other_lt {Q : Nat → List Nat} (hJ : JQ s Q) (d k : Fin n) (hkd : k ≠ d)
    (v : Nat) (hh : holding (s.cpu d)) (ht : s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d))
    (hk : holding (s.cpu k) ∧ lq (s.cpu k) = lq (s.cpu d) ∧
      ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d))) :
    lockPart (step prog s k v) (s.cpu d) < lockPart s (s.cpu d) := by
  rcases wait_other hJ d k hkd v hh ht with ⟨e, hpos, hnc⟩ | ⟨e, -, hlt⟩
  · simp only [lockPart, hh, ht, e, ↓reduceIte]
    have := rkOwner_spin hnc
    omega
  · have := hlt hk
    simp only [lockPart, hh, ht, e, ↓reduceIte]
    omega

/-! The link word: written by the push only. -/

def chkNoWnext (_p : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => r.name != "wnext"
  | none => true

def NWpcs : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
   50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75,
   76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
   100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
   119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137,
   138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156,
   157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175,
   176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194,
   195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213,
   214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232,
   233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248]

set_option maxRecDepth 100000 in
theorem tblNW : allAt chkNoWnext NWpcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverNW : ∀ p, p < 249 → p ∈ NWpcs ∨ p = 64 ∨ p = 66 := by decide +kernel

theorem wnext_step (k : Fin n) (v : Nat) (x : Nat) :
    (step prog s k v).g "wnext" x =
      if (s.cpu k).pc = 64 ∧ x = (s.cpu k).l "t" then PENDING
      else if (s.cpu k).pc = 66 ∧ x = (s.cpu k).l "t" then (s.cpu k).l "wp"
      else s.g "wnext" x := by
  by_cases hlt : (s.cpu k).pc < 249
  · rcases coverNW _ hlt with hm | hp | hp
    · obtain ⟨ins, hins, hchk⟩ := allAt_mem tblNW hm
      have h60 : (s.cpu k).pc ≠ 64 := fun e => by rw [e] at hm; revert hm; decide
      have h62 : (s.cpu k).pc ≠ 66 := fun e => by rw [e] at hm; revert hm; decide
      simp only [h60, h62, false_and, ↓reduceIte]
      refine step_g_frame prog s k v hins (fun r hr hrx => ?_)
      simp only [chkNoWnext, hr, bne_iff_ne, ne_eq] at hchk
      exact hchk hrx.1.symm
    · step_simp hp prog_eq with [progL]
      simp only [hp, Store.set_def, true_and]
      by_cases e : x = (s.cpu k).l "t" <;> simp [e]
    · step_simp hp prog_eq with [progL]
      simp only [hp, Store.set_def, true_and]
      by_cases e : x = (s.cpu k).l "t" <;> simp [e]
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    have e : step prog s k v = s := by simp only [step, hnone]
    rw [e]
    simp only [show ¬ (s.cpu k).pc = 64 from by omega, show ¬ (s.cpu k).pc = 66 from by omega,
      false_and, ↓reduceIte]

/-- The link `d` waits on: another CPU's step leaves it written if it
was, and its pusher's step writes it. -/
theorem pn_other {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d k : Fin n) (v : Nat) :
    pn (step prog s k v).g (s.cpu d) ≤ pn s.g (s.cpu d) ∧
    ((77 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 80) → s.g "wnext" ((s.cpu d).l "wc") = PENDING →
      linking (s.cpu k) ((s.cpu d).l "wc") →
      pn (step prog s k v).g (s.cpu d) < pn s.g (s.cpu d)) := by
  by_cases hr : 77 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 80
  · have hmem : (s.cpu d).l "wc" ∈ L.LD d := hG.jw.wc_mem d (by omega)
    have hpn := pnotice_le (s.cpu d)
    have hP : PENDING = 65 := rfl
    simp only [pn, hr, and_self, ↓reduceIte]
    rw [wnext_step k v]
    by_cases h60 : (s.cpu k).pc = 64 ∧ (s.cpu d).l "wc" = (s.cpu k).l "t"
    · exact absurd (Or.inr ⟨d, h60.2 ▸ hmem⟩) (hG.fw.2 k (Or.inl h60.1)).2.2
    · by_cases h62 : (s.cpu k).pc = 66 ∧ (s.cpu d).l "wc" = (s.cpu k).l "t"
      · have hw : (s.cpu k).l "wp" ≠ PENDING := by
          have := ((hG.jw.cpu k).lnk h62.1).2
          omega
        have ev : (if (s.cpu k).pc = 64 ∧ (s.cpu d).l "wc" = (s.cpu k).l "t" then PENDING
            else if (s.cpu k).pc = 66 ∧ (s.cpu d).l "wc" = (s.cpu k).l "t" then (s.cpu k).l "wp"
            else s.g "wnext" ((s.cpu d).l "wc")) = (s.cpu k).l "wp" := by
          simp only [h60, ↓reduceIte]
          simp only [h62, and_self, ↓reduceIte]
        rw [ev]
        simp only [hw, ↓reduceIte]
        refine ⟨by split <;> omega, fun _ hm _ => ?_⟩
        simp only [hm, ↓reduceIte]
        omega
      · simp only [h60, h62, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun _ _ hl => absurd ⟨hl.2, hl.1.symm⟩ h62⟩
  · simp only [pn, hr, ↓reduceIte]
    exact ⟨Nat.le_refl _, fun h => h.elim⟩

/-- No step of another CPU raises `d`'s ranking, and a step of the CPU
`d` is waiting on lowers it. -/
theorem mu_other {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d k : Fin n)
    (hkd : k ≠ d) (v : Nat) :
    mu (step prog s k v) d ((Lstep s k L).LD d).length ≤ mu s d (L.LD d).length ∧
    (Aw d s k → mu (step prog s k v) d ((Lstep s k L).LD d).length < mu s d (L.LD d).length) := by
  have hc : (step prog s k v).cpu d = s.cpu d := step_cpu_other prog s k d v (Ne.symm hkd)
  unfold mu
  rw [hc, Lstep_LD_other L (Ne.symm hkd)]
  have h1 := lockPart_other_le hG.jq d k hkd v
  have h2 := (pn_other hG d k v).1
  refine ⟨by omega, fun ha => ?_⟩
  unfold Aw at ha
  split at ha
  · rename_i c1
    have := lockPart_other_lt hG.jq d k hkd v c1.1 c1.2 ha
    omega
  · split at ha
    · rename_i c2
      have := (pn_other hG d k v).2 c2.1 c2.2 ha
      omega
    · exact absurd ha hkd

/-! ## Its own steps

Outside a ticket's tenure every step of `d` lowers `rest`, except
while it waits on a link: there its steps go round the test and the
ranking stays where it is until the pusher's store. -/

theorem mul_pred (a R : Nat) (h : 0 < a) : a * R = (a - 1) * R + R := by
  cases a with
  | zero => omega
  | succ b => simp [Nat.succ_mul]

theorem pn_out {g : Store} {c : Cpu} (h : ¬ (77 ≤ c.pc ∧ c.pc ≤ 80)) : pn g c = 0 := by
  simp only [pn, h, ↓reduceIte]

/-- One step of `d` outside a tenure: it lowers `rest + pn`, or `d` is
waiting on a link and it leaves them as they were. -/
def NStep (s : Sys n) (d : Fin n) (v ℓ : Nat) : Prop :=
  inSched ((step prog s d v).cpu d).pc →
  LocalInv ((step prog s d v).cpu d) ∧
  (rest n ((step prog s d v).cpu d) ℓ + pn (step prog s d v).g ((step prog s d v).cpu d) <
      rest n (s.cpu d) ℓ + pn s.g (s.cpu d) ∨
   (rest n ((step prog s d v).cpu d) ℓ + pn (step prog s d v).g ((step prog s d v).cpu d) =
      rest n (s.cpu d) ℓ + pn s.g (s.cpu d) ∧
    (77 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 80) ∧ s.g "wnext" ((s.cpu d).l "wc") = PENDING))

set_option hygiene false in
/-- A step that lowers the ranking. -/
macro "n2_k " hp:ident : tactic =>
  `(tactic| (have hl := hloc
             simp [LocalInv, $hp:ident] at hl
             step_simp $hp prog_eq with [progL]
             intro _
             refine ⟨?_, Or.inl ?_⟩
             · first
                 | (simp [LocalInv, upd_apply, *]; done)
                 | (simp [LocalInv, upd_apply, *]; omega)
             · first
                 | (simp [rest, pn, pnotice, PENDING, B118, B168, FIN, LK, $hp:ident, upd_apply, *]
                    done)
                 | (simp [rest, pn, pnotice, PENDING, B118, B168, FIN, LK, $hp:ident, upd_apply, *]
                    omega)))

set_option hygiene false in
/-- The same, leaving the arithmetic. -/
macro "n2_s " hp:ident : tactic =>
  `(tactic| (have hl := hloc
             simp [LocalInv, $hp:ident] at hl
             step_simp $hp prog_eq with [progL]
             intro _
             refine ⟨?_, Or.inl ?_⟩
             · first
                 | (simp [LocalInv, upd_apply, *]; done)
                 | (simp [LocalInv, upd_apply, *]; omega)
             simp [rest, pn, pnotice, PENDING, B118, B168, FIN, LK, $hp:ident, upd_apply, *]))

set_option hygiene false in
/-- A step round the test of a link that still reads PENDING. -/
macro "p2_k " hp:ident : tactic =>
  `(tactic| (have hl := hloc
             simp [LocalInv, $hp:ident] at hl
             step_simp $hp prog_eq with [progL]
             intro _
             refine ⟨?_, Or.inr ⟨?_, by omega, by simpa [PENDING] using hm⟩⟩
             · first
                 | (simp [LocalInv, upd_apply, *]; done)
                 | (simp [LocalInv, upd_apply, *]; omega)
             first
               | (simp [rest, pn, pnotice, PENDING, B118, B168, FIN, LK, $hp:ident, upd_apply, *]
                  done)
               | (simp [rest, pn, pnotice, PENDING, B118, B168, FIN, LK, $hp:ident, upd_apply, *]
                  omega)))

/-- The drain's entry and its walk: the remainder's exchange and the
list's, the count's zero, the test for the end of the chain or of the
batch, the wait on a link, the home queue's choice. -/
theorem own_N1 (d : Fin n) (v : Nat) {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L)
    (hloc : LocalInv (s.cpu d))
    (hr : 70 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 88) : NStep s d v (L.LD d).length := by
  unfold NStep
  have hB2 : BATCH = 2 := rfl
  pc_cases (s.cpu d).pc : 70 .. 89 with hp
  · omega
  · n2_k hp   -- 70
  · by_cases hc : (s.cpu d).l "wr" = 0   -- 71
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 72
  · n2_k hp   -- 73
  · n2_k hp   -- 74
  · n2_s hp   -- 75
    have hBD : 2 * TB n ≤ DB * TB n := Nat.mul_le_mul_right (TB n) batch_le
    omega
  · by_cases hc : (s.cpu d).l "wc" = 0   -- 76
    · n2_k hp
    · by_cases hb : (s.cpu d).l "wi" < 2
      · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
        · n2_s hp
          have e := mul_pred (2 - (s.cpu d).l "wi") (TB n) (by omega)
          have hTB : TB n = 41 + n * CORE := rfl
          omega
        · n2_s hp
          have e := mul_pred (2 - (s.cpu d).l "wi") (TB n) (by omega)
          have hTB : TB n = 41 + n * CORE := rfl
          omega
      · n2_k hp
  · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65   -- 77
    · p2_k hp
    · n2_k hp
  · have hw := (hG.jw.cpu d).wnR (Or.inl hp)   -- 78
    simp only [PENDING] at hw
    by_cases hc : (s.cpu d).l "wn" = 65
    · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · p2_k hp
      · n2_k hp
    · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · exfalso; omega
      · n2_k hp
  · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65   -- 79
    · p2_k hp
    · n2_k hp
  · by_cases hc : (s.cpu d).l "wn" = 65   -- 80
    · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · p2_k hp
      · n2_k hp
    · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · p2_k hp
      · n2_k hp
  · n2_k hp   -- 81
  · n2_k hp   -- 82
  · n2_k hp   -- 83
  · by_cases hc : (s.cpu d).l "pin" = 1   -- 84
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 85
  · n2_k hp   -- 86
  · n2_k hp   -- 87
  · n2_k hp   -- 88
  · omega

/-- From the drained thread's release to the pick's first lock: the
count, the loop's back edge, the remainder left and the call for
another pass. -/
theorem own_N2 (d : Fin n) (v : Nat) (ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 110 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 129) : NStep s d v ℓ := by
  unfold NStep
  have hB2 : BATCH = 2 := rfl
  pc_cases (s.cpu d).pc : 110 .. 130 with hp
  · omega
  · n2_k hp   -- 110
  · n2_k hp   -- 111
  · n2_s hp   -- 112
    have e1 : (2 - ((s.cpu d).l "wi" + 1)) * TB n = (2 - (s.cpu d).l "wi" - 1) * TB n := by
      rw [Nat.sub_add_eq]
    have e2 : (1 - (s.cpu d).l "wi") * TB n = (2 - (s.cpu d).l "wi" - 1) * TB n := by
      congr 1; omega
    omega
  · n2_k hp   -- 113
  · n2_k hp   -- 114
  · by_cases hc : (s.cpu d).l "wc" = 0   -- 115
    · by_cases hb : (s.cpu d).l "wr" = 0
      · n2_k hp
      · n2_k hp
    · by_cases hb : (s.cpu d).l "wr" = 0
      · n2_k hp
      · n2_k hp
  · n2_k hp   -- 116
  · n2_k hp   -- 117
  · by_cases hv : v < 5   -- 118
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 119
  · by_cases hc : (s.cpu d).l "cur" = (s.cpu d).l "idl"   -- 120
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 121
  · n2_k hp   -- 122
  · n2_k hp   -- 123
  · n2_k hp   -- 124
  · n2_k hp   -- 125
  · have hl5 := hloc   -- 126
    simp [LocalInv, hp] at hl5
    have := Nat.mul_le_mul_right (RB n) hl5
    n2_k hp
  · by_cases hc : (s.cpu d).l "rnd" < (s.cpu d).l "lim"   -- 127
    · n2_s hp
      have e := mul_pred ((s.cpu d).l "lim" - (s.cpu d).l "rnd") (RB n) (by omega)
      have hRB : RB n = 64 + n * CORE := rfl
      omega
    · n2_k hp
  · by_cases hc : (s.cpu d).l "next" = 0   -- 128
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 129
  · omega

/-- From a round's release to the switch. -/
theorem own_N3 (d : Fin n) (v : Nat) (ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 159 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 191) : NStep s d v ℓ := by
  unfold NStep
  pc_cases (s.cpu d).pc : 159 .. 192 with hp
  · omega
  · n2_k hp   -- 159
  · n2_k hp   -- 160
  · have e : ((s.cpu d).l "lim" - ((s.cpu d).l "rnd" + 1)) * RB n =   -- 161
        ((s.cpu d).l "lim" - (s.cpu d).l "rnd" - 1) * RB n := by rw [Nat.sub_add_eq]
    n2_k hp
  · by_cases hc : (s.cpu d).l "rnd" = 1   -- 162
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 163
  · n2_k hp   -- 164
  · n2_k hp   -- 165
  · n2_k hp   -- 166
  · n2_k hp   -- 167
  · by_cases hc : (s.cpu d).l "next" = 0   -- 168
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 169
  · by_cases hc : (s.cpu d).l "cur" = (s.cpu d).l "idl"   -- 170
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 171
  · n2_k hp   -- 172
  · by_cases hc : (s.cpu d).l "st" = 1   -- 173
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 174
  · n2_k hp   -- 175
  · by_cases hc : (s.cpu d).l "keep" = 1   -- 176
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 177
  · n2_k hp   -- 178
  · n2_k hp   -- 179
  · n2_k hp   -- 180
  · n2_k hp   -- 181
  · n2_k hp   -- 182
  · n2_k hp   -- 183
  · n2_k hp   -- 184
  · n2_k hp   -- 185
  · by_cases hc : (s.cpu d).l "dosw" = 1   -- 186
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 187
  · n2_k hp   -- 188
  · n2_k hp   -- 189
  · n2_k hp   -- 190
  · n2_k hp   -- 191
  · omega

/-- `sched_finish`, to its lock. -/
theorem own_N4 (d : Fin n) (v : Nat) (ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 193 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 214) : NStep s d v ℓ := by
  unfold NStep
  pc_cases (s.cpu d).pc : 193 .. 215 with hp
  · omega
  · by_cases hc : (s.cpu d).l "fresh" = 1   -- 193
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 194
  · n2_k hp   -- 195
  · n2_k hp   -- 196
  · n2_k hp   -- 197
  · n2_k hp   -- 198
  · n2_k hp   -- 199
  · n2_k hp   -- 200
  · n2_k hp   -- 201
  · by_cases hc : (s.cpu d).l "p" = (s.cpu d).l "idl"   -- 202
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 203
  · n2_k hp   -- 204
  · by_cases hc : (s.cpu d).l "pst" = 1   -- 205
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 206
  · n2_k hp   -- 207
  · n2_k hp   -- 208
  · n2_k hp   -- 209
  · by_cases hc : (s.cpu d).l "pin" = 1   -- 210
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 211
  · n2_k hp   -- 212
  · n2_k hp   -- 213
  · n2_k hp   -- 214
  · omega

/-- `sched_finish`, from its release. -/
theorem own_N5 (d : Fin n) (v : Nat) (ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 236 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 248) : NStep s d v ℓ := by
  unfold NStep
  pc_cases (s.cpu d).pc : 236 .. 249 with hp
  · omega
  · n2_k hp   -- 236
  · n2_k hp   -- 237
  · n2_k hp   -- 238
  · n2_k hp   -- 239
  · n2_k hp   -- 240
  · n2_k hp   -- 241
  · by_cases hc : (s.cpu d).l "lk" = 0   -- 242
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 243
  · n2_k hp   -- 244
  · n2_k hp   -- 245
  · n2_k hp   -- 246
  · n2_k hp   -- 247
  · step_simp hp prog_eq with [progL]   -- 248
    intro h
    simp [inSched] at h
  · omega

/-- The switch: the thread switched to resumes at ENTRY. -/
theorem own_180 {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d : Fin n) (v ℓ : Nat)
    (hp : (s.cpu d).pc = 192) : NStep s d v ℓ := by
  unfold NStep
  have h181 := hG.land d v hp
  intro _
  refine ⟨by simp [LocalInv, h181], Or.inl ?_⟩
  simp [rest, pn, FIN, hp, h181]

/-! ## Its own steps at a lock -/

/-- Taking a ticket: the wait budgeted in `rest` becomes the wait. -/
theorem own_take (d : Fin n) (v ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hp : (s.cpu d).pc = 89 ∨ (s.cpu d).pc = 130 ∨ (s.cpu d).pc = 215) :
    LocalInv ((step prog s d v).cpu d) ∧ ¬ inCrit ((step prog s d v).cpu d) ∧
    pn s.g (s.cpu d) = 0 ∧ pn (step prog s d v).g ((step prog s d v).cpu d) = 0 ∧
    rest n ((step prog s d v).cpu d) ℓ + SEC ((step prog s d v).cpu d) + 6 + n * CORE <
      rest n (s.cpu d) ℓ := by
  rcases hp with hp | hp | hp <;>
  · have hl := hloc
    simp [LocalInv, hp] at hl
    step_simp hp prog_eq with [progL]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · first
        | (simp [LocalInv, upd_apply, *]; done)
        | (simp [LocalInv, upd_apply, *]; omega)
    · simp [inCrit]
    · simp [pn, hp]
    · simp [pn]
    · first
        | (simp [rest, SEC, B118, B168, FIN, LK, hp, upd_apply]; done)
        | (simp [rest, SEC, B118, B168, FIN, LK, hp, upd_apply]; omega)

/-- Releasing: the last step of a tenure. -/
theorem own_serve (d : Fin n) (v ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hp : (s.cpu d).pc = 109 ∨ (s.cpu d).pc = 158 ∨ (s.cpu d).pc = 235) :
    LocalInv ((step prog s d v).cpu d) ∧ rkOwner (s.cpu d) = 1 ∧
    pn s.g (s.cpu d) = 0 ∧ pn (step prog s d v).g ((step prog s d v).cpu d) = 0 ∧
    rest n ((step prog s d v).cpu d) ℓ = rest n (s.cpu d) ℓ := by
  rcases hp with hp | hp | hp <;>
  · have hl := hloc
    simp [LocalInv, hp] at hl
    step_simp hp prog_eq with [progL]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · first
        | (simp [LocalInv, upd_apply, *]; done)
        | (simp [LocalInv, upd_apply, *]; omega)
    · simp [rkOwner, inCrit, rkSec, hp]
    · simp [pn, hp]
    · simp [pn]
    · simp [rest, hp, upd_apply]

/-- The drainer's RUNNABLE store: one thread fewer on its chain, and
the trip not yet counted. -/
theorem own_100 (d : Fin n) (v ℓ : Nat) (hloc : LocalInv (s.cpu d)) (hp : (s.cpu d).pc = 108) :
    LocalInv ((step prog s d v).cpu d) ∧
    pn s.g (s.cpu d) = 0 ∧ pn (step prog s d v).g ((step prog s d v).cpu d) = 0 ∧
    rest n ((step prog s d v).cpu d) ℓ = rest n (s.cpu d) ℓ := by
  have hl := hloc.2.2 (by omega)
  step_simp hp prog_eq with [progL]
  refine ⟨by simpa [LocalInv] using hl, by simp [pn, hp], by simp [pn], by simp [rest, hp]⟩

theorem cost_self (o q tk : Nat) {c : Cpu} (h : ltk c = tk) : costAhead o q tk c = 0 := by
  unfold costAhead
  have : ¬ (holding c ∧ lq c = q ∧ ltk c < tk) := fun ⟨_, _, h'⟩ => by omega
  simp only [this, ↓reduceIte]

/-- A step of a ticket's holder short of the release: once its ticket
is served its rank falls; before that it spins and nothing moves. -/
theorem lockPart_own {Q : Nat → List Nat} (hJ : JQ s Q) (d : Fin n) (v : Nat)
    (hS : LockSame s d (step prog s d v)) (hh : holding (s.cpu d)) :
    lockPart (step prog s d v) ((step prog s d v).cpu d) ≤ lockPart s (s.cpu d) ∧
    (s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d) →
      lockPart (step prog s d v) ((step prog s d v).cpu d) < lockPart s (s.cpu d)) := by
  obtain ⟨e1, e2, e3⟩ := hS.same hh
  have hh' := hS.hold.2 hh
  by_cases ht : s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d)
  · have ht' : (step prog s d v).g "lk_owner" (lq ((step prog s d v).cpu d)) =
        ltk ((step prog s d v).cpu d) := by rw [hS.own, e1, e2]; exact ht
    have := rkOwner_dec hJ d v hh ht.symm ⟨hS.ns.1, hS.ns.2.1, hS.ns.2.2.1, hS.ns.2.2.2.1⟩
    simp only [lockPart, hh, hh', ht, ht', ↓reduceIte]
    exact ⟨Nat.le_of_lt this, fun _ => this⟩
  · have ht' : (step prog s d v).g "lk_owner" (lq ((step prog s d v).cpu d)) ≠
        ltk ((step prog s d v).cpu d) := by rw [hS.own, e1, e2]; exact ht
    have hw : wait (step prog s d v) ((step prog s d v).cpu d) = wait s (s.cpu d) := by
      unfold wait
      rw [hS.own, e1, e2]
      refine cpuSum_congr (fun j => ?_)
      by_cases hj : j = d
      · subst hj; rw [cost_self _ _ _ e2, cost_self _ _ _ rfl]
      · rw [step_cpu_other prog s d j v hj]
    simp only [lockPart, hh, hh', ht, ht', ↓reduceIte, e3, hw]
    exact ⟨Nat.le_refl _, fun h => h.elim⟩

theorem siteB_cases (p : Nat) :
    (siteB p = 2 ↔ (90 ≤ p ∧ p ≤ 109)) ∧ (siteB p = 3 ↔ (131 ≤ p ∧ p ≤ 158)) ∧
    (siteB p = 4 ↔ (216 ≤ p ∧ p ≤ 235)) := by
  unfold siteB
  (repeat' split) <;> omega

/-- Inside a tenure `rest` stands still: it is what follows the
release. -/
theorem rest_same (d : Fin n) (v ℓ : Nat) (hS : LockSame s d (step prog s d v))
    (hh : holding (s.cpu d)) (hP : inSched (s.cpu d).pc) (h100 : (s.cpu d).pc ≠ 108) :
    rest n ((step prog s d v).cpu d) ℓ = rest n (s.cpu d) ℓ ∧
    pn s.g (s.cpu d) = 0 ∧ pn (step prog s d v).g ((step prog s d v).cpu d) = 0 ∧
    (LocalInv (s.cpu d) → LocalInv ((step prog s d v).cpu d)) := by
  obtain ⟨hsite, h101, hlim, hrnd, hwi⟩ := hS.site hh
  have hns := hS.ns
  have h101' := h101 h100
  have hc := siteB_cases (s.cpu d).pc
  have hc' := siteB_cases ((step prog s d v).cpu d).pc
  unfold holding at hh
  unfold inSched at hP
  rcases hh with hh | hh | hh | hh
  · omega
  · have hr' := hc'.1.1 (hsite.trans (hc.1.2 hh))
    refine ⟨by rw [rest_B n ℓ (by omega) (by omega), rest_B n ℓ (by omega) (by omega), hwi],
      pn_out (by omega), pn_out (by omega),
      fun hl => ⟨fun h => by omega, fun h => by omega, fun _ => by rw [hwi]; exact hl.2.2 (by omega)⟩⟩
  · have hr' := hc'.2.1.1 (hsite.trans (hc.2.1.2 hh))
    refine ⟨by rw [rest_P n ℓ (by omega) (by omega), rest_P n ℓ (by omega) (by omega), hlim, hrnd],
      pn_out (by omega), pn_out (by omega), fun hl => ⟨fun h => by omega, fun _ => ?_, fun h => by omega⟩⟩
    rw [hlim]; exact hl.2.1 (Or.inr ⟨by omega, by omega⟩)
  · have hr' := hc'.2.2.1 (hsite.trans (hc.2.2.2 hh))
    refine ⟨by rw [rest_C n ℓ (by omega) (by omega), rest_C n ℓ (by omega) (by omega)],
      pn_out (by omega), pn_out (by omega),
      fun _ => ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩⟩

/-! ## The ranking

No step of `d` raises its ranking, and every step it takes while it is
not waiting on another CPU lowers it. -/

theorem mu_own {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d : Fin n) (v : Nat)
    (hloc : LocalInv (s.cpu d)) (hP : inSched (s.cpu d).pc)
    (hP' : inSched ((step prog s d v).cpu d).pc) :
    LocalInv ((step prog s d v).cpu d) ∧
    mu (step prog s d v) d ((Lstep s d L).LD d).length ≤ mu s d (L.LD d).length ∧
    (Aw d s d → mu (step prog s d v) d ((Lstep s d L).LD d).length < mu s d (L.LD d).length) := by
  have hmu : ∀ ℓ, mu (step prog s d v) d ℓ = mu (step prog s d v) d (L.LD d).length := fun _ => rfl
  rw [hmu ((Lstep s d L).LD d).length]
  have hPs := hP
  unfold inSched at hP
  rcases lock_cases hG.jq d v with hS | hT | hV
  · by_cases hh : holding (s.cpu d)
    · have hlp := lockPart_own hG.jq d v hS hh
      have hAw : Aw d s d → s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d) := by
        intro ha
        apply Classical.byContradiction
        intro hne
        unfold Aw at ha
        split at ha
        · exact hne ha.2.2.symm
        · rename_i c1; exact c1 ⟨hh, hne⟩
      have h61 : (s.cpu d).pc ≠ 65 ∧ (s.cpu d).pc ≠ 72 := by unfold holding at hh; omega
      by_cases h100 : (s.cpu d).pc = 108
      · obtain ⟨hl', hp0, hp1, hr⟩ := own_100 (s := s) d v (L.LD d).length hloc h100
        unfold mu
        rw [hr, hp0, hp1]
        exact ⟨hl', by omega, fun ha => by have := hlp.2 (hAw ha); omega⟩
      · obtain ⟨hr, hp0, hp1, hl'⟩ := rest_same d v (L.LD d).length hS hh hPs h100
        unfold mu
        rw [hr, hp0, hp1]
        exact ⟨hl' hloc, by omega, fun ha => by have := hlp.2 (hAw ha); omega⟩
    · have hh' : ¬ holding ((step prog s d v).cpu d) := fun h => hh (hS.hold.1 h)
      have hns := hS.ns
      unfold mu
      rw [lockPart_out hh, lockPart_out hh']
      · have hnh := hh
        unfold holding at hnh
        have hN : NStep s d v (L.LD d).length := by
          by_cases a1 : (s.cpu d).pc ≤ 88
          · exact own_N1 d v hG hloc (by omega)
          · by_cases a2 : (s.cpu d).pc ≤ 129
            · exact own_N2 d v _ hloc (by omega)
            · by_cases a3 : (s.cpu d).pc ≤ 191
              · exact own_N3 d v _ hloc (by omega)
              · by_cases a4 : (s.cpu d).pc = 192
                · exact own_180 hG d v _ a4
                · by_cases a5 : (s.cpu d).pc ≤ 214
                  · exact own_N4 d v _ hloc (by omega)
                  · exact own_N5 d v _ hloc (by omega)
        obtain ⟨hl', hcase⟩ := hN hP'
        refine ⟨hl', ?_, fun ha => ?_⟩
        · rcases hcase with h | ⟨h, -⟩ <;> omega
        · rcases hcase with h | ⟨-, hr, hm⟩
          · omega
          · exfalso
            unfold Aw at ha
            split at ha
            · rename_i c1; exact hh c1.1
            · split at ha
              · have := ha.2; omega
              · rename_i c2; exact c2 ⟨hr, hm⟩
  · have hp : (s.cpu d).pc = 89 ∨ (s.cpu d).pc = 130 ∨ (s.cpu d).pc = 215 := by
      rcases hT.pcs with h | h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    obtain ⟨hl', hnc, hp0, hp1, hlt⟩ := own_take (s := s) d v (L.LD d).length hloc hp
    have := lockPart_le (step prog s d v) hnc
    unfold mu
    rw [hp0, hp1, lockPart_out hT.nh]
    exact ⟨hl', by omega, fun _ => by omega⟩
  · have hp : (s.cpu d).pc = 109 ∨ (s.cpu d).pc = 158 ∨ (s.cpu d).pc = 235 := by
      rcases hV.pcs with h | h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    obtain ⟨hl', hrk, hp0, hp1, hr⟩ := own_serve (s := s) d v (L.LD d).length hloc hp
    have ht := (hG.jq.lock.2.1 d).2.2 hV.cr
    have hlp : lockPart s (s.cpu d) = 1 := by
      simp only [lockPart, holding_of_inCrit hV.cr, ht, ↓reduceIte]
      exact hrk
    unfold mu
    rw [hr, hp0, hp1, lockPart_out hV.nh', hlp]
    exact ⟨hl', by omega, fun _ => by omega⟩

/-! ## The theorems -/

theorem rest_floor {c : Cpu} (n ℓ : Nat) (h : 70 ≤ c.pc ∧ c.pc ≤ 117) : B118 n < rest n c ℓ := by
  by_cases a1 : c.pc ≤ 75
  · first
      | (simp [rest, a1]; done)
      | (simp [rest, a1]; omega)
  by_cases a2 : c.pc = 76
  · first
      | (simp [rest, a1, a2]; done)
      | (simp [rest, a1, a2]; omega)
  by_cases a3 : c.pc ≤ 80
  · first
      | (simp [rest, a1, a2, a3]; done)
      | (simp [rest, a1, a2, a3]; omega)
  by_cases a4 : c.pc ≤ 89
  · first
      | (simp [rest, a1, a2, a3, a4]; done)
      | (simp [rest, a1, a2, a3, a4]; omega)
  by_cases a5 : c.pc ≤ 108
  · first
      | (simp [rest, a1, a2, a3, a4, a5]; done)
      | (simp [rest, a1, a2, a3, a4, a5]; omega)
  by_cases a6 : c.pc = 109
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6]; omega)
  by_cases a7 : c.pc ≤ 113
  · by_cases a7' : c.pc = 113
    · first
        | (simp [rest, a1, a2, a3, a4, a5, a6, a7, a7']; done)
        | (simp [rest, a1, a2, a3, a4, a5, a6, a7, a7']; omega)
    · first
        | (simp [rest, a1, a2, a3, a4, a5, a6, a7, a7']; done)
        | (simp [rest, a1, a2, a3, a4, a5, a6, a7, a7']; omega)
  have a8 : c.pc ≤ 117 := h.2
  first
    | (simp [rest, a1, a2, a3, a4, a5, a6, a7, a8]; done)
    | (simp [rest, a1, a2, a3, a4, a5, a6, a7, a8]; omega)

theorem rest_pos {c : Cpu} (n ℓ : Nat) (h : inSched c.pc) : 0 < rest n c ℓ := by
  unfold inSched at h
  by_cases h1 : c.pc ≤ 117
  · have := rest_floor n ℓ ⟨h.1, h1⟩; omega
  have a1 : ¬ c.pc ≤ 75 := by omega
  have a7 : ¬ c.pc ≤ 113 := by omega
  have a2 : ¬ c.pc = 76 := by omega
  have a3 : ¬ c.pc ≤ 80 := by omega
  have a4 : ¬ c.pc ≤ 89 := by omega
  have a5 : ¬ c.pc ≤ 108 := by omega
  have a6 : ¬ c.pc = 109 := by omega
  by_cases b1 : c.pc ≤ 126
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1]; omega)
  by_cases b2 : c.pc = 127
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2]; omega)
  by_cases b3 : c.pc ≤ 130
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3]; omega)
  by_cases b4 : c.pc ≤ 158
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4]; omega)
  by_cases b5 : c.pc ≤ 161
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5]; omega)
  by_cases b6 : c.pc = 162
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6]; omega)
  by_cases b7 : c.pc = 163
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7]; omega)
  by_cases b8 : c.pc = 164
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8]; omega)
  by_cases b9 : c.pc = 165
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9]; omega)
  by_cases b10 : c.pc = 166
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]; omega)
  by_cases b11 : c.pc = 167
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]; omega)
  by_cases b12 : c.pc ≤ 192
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]; omega)
  by_cases b13 : c.pc ≤ 215
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]; omega)
  by_cases b14 : c.pc ≤ 235
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]; omega)
  first
    | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]; done)
    | (simp [rest, a1, a2, a3, a4, a5, a6, a7, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]; omega)

/-- `d` is in `schedule`: the goal pending is its return. -/
def InSched (d : Fin n) (s : Sys n) : Prop := inSched (s.cpu d).pc

/-- `m` is `d`'s ranking in `s`. -/
def Meas (d : Fin n) (s : Sys n) (m : Nat) : Prop :=
  ∃ L, JW s L ∧ LocalInv (s.cpu d) ∧ m = mu s d (L.LD d).length

/-- The ranking is one: positive in `schedule`, raised by no step,
lowered by every step of the CPU waited on. -/
theorem ranked (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) :
    Ranked prog (init n) (InSched d) (Aw d) (Meas d) where
  pos := by
    intro s m _ hP hm
    obtain ⟨L, -, -, e⟩ := hm
    have := rest_pos n (L.LD d).length hP
    rw [e]; unfold mu; omega
  step := by
    intro s m k v hr hP hm hP'
    obtain ⟨L, hW, hloc, e⟩ := hm
    obtain ⟨Q, L0, hG⟩ := good_reach hn hr
    have hL : L0 = L := hG.jw.unique hW
    subst hL
    have hW' := JW_step_fn hG.jw hG.fw k v
    by_cases hk : k = d
    · subst hk
      obtain ⟨hl', hle, hlt⟩ := mu_own hG k v hloc hP hP'
      exact ⟨_, ⟨_, hW', hl', rfl⟩, by rw [e]; exact hle, fun ha => by rw [e]; exact hlt ha⟩
    · obtain ⟨hle, hlt⟩ := mu_other hG d k hk v
      have hc := step_cpu_other prog s k d v (Ne.symm hk)
      exact ⟨_, ⟨_, hW', by rw [hc]; exact hloc, rfl⟩, by rw [e]; exact hle,
        fun ha => by rw [e]; exact hlt ha⟩

theorem mu_entry (d : Fin n) (ℓ : Nat) (hp : (s.cpu d).pc = 70) : mu s d ℓ = SCHED_MAX n := by
  unfold mu
  rw [lockPart_out (by simp [holding, hp]), pn_out (by omega)]
  simp [rest, hp, SCHED_MAX]

theorem meas_entry (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (hr : Reach prog (init n) s)
    (hp : (s.cpu d).pc = 70) : Meas d s (SCHED_MAX n) := by
  obtain ⟨Q, L, hG⟩ := good_reach hn hr
  exact ⟨L, hG.jw, ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩, (mu_entry d _ hp).symm⟩

/-- **`schedule` is bounded, and not by the number of threads.** From
the pass's entry (the remainder's exchange at 70), along any
execution, the CPUs that `d` waits on (itself, the holder of the
ticket being served at a lock it spins for, the pusher of a link it
reads as PENDING) take at most `SCHED_MAX n = DRAIN_BATCH * TB n + 11
+ B118 n` steps between them before `d` has returned: through the
drain's batch, the pick, the switch and the finish. The second
family's bound had THREADS_MAX where this has DRAIN_BATCH
(scheduler/whole2_live.lean). -/
theorem schedule_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 70) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (InSched d) (Aw d) s σ c) : c ≤ SCHED_MAX n :=
  (ranked hn d).bound hr (meas_entry hn d hr hp) ha

/-- In the drain. -/
def InDrain (d : Fin n) (s : Sys n) : Prop := 70 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 117

/-- The drain's bound: `DRAIN_BATCH` threads, each a link, a lock, an
insert and a count; the two exchanges and the tests around them; the
remainder's store and the call for another pass. -/
def DRAIN_MAX (n : Nat) : Nat := DB * TB n + 11

/-- **The drain is bounded by its batch.** From the pass's entry, the
CPUs `d` waits on take at most `DRAIN_MAX n` steps before the drain
is over, whatever is on the list. -/
theorem drain_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 70) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (InDrain d) (Aw d) s σ c) : c ≤ DRAIN_MAX n := by
  have := (ranked hn d).bound_above (P' := InDrain d) (lo := B118 n)
    (fun s h => ⟨h.1, Nat.le_trans h.2 (by decide)⟩)
    (fun {s m} _ hP hm => by
      obtain ⟨L, -, -, e⟩ := hm
      have := rest_floor n (L.LD d).length hP
      rw [e]; unfold mu; omega)
    hr ⟨by omega, by omega⟩ (meas_entry hn d hr hp) ha
  unfold SCHED_MAX at this
  unfold DRAIN_MAX
  omega

/-! What a drain does to the threads. Its first exchange takes the
remainder its CPU's last pass left as the drainer's chain
(`drain_takes_rest`), and when there was none its second takes the
whole list (`drain_takes`); a thread leaves the chain by the store
that makes it RUNNABLE, on a FIFO, or with the rest of the chain by
the store that leaves it as the remainder, where the next pass finds
it (`drained`, `drain_leaves`); outside the drain the chain is empty
(`chain_out`). The second family's `drained` had the first case
alone: there a drain ended with its chain empty. Here a thread on a
list is made runnable by a later pass, not by the one under way; that
it is, and within how many passes, is not a theorem of this module
(scheduler/whole3_sim.py counts the passes on executions: within
ceil((T - 1) / BATCH) + ceil(T / BATCH), T the threads that can be
listed; PLAN.md, X12b). -/

theorem drain_takes_rest (L : Lists n) (d : Fin n) (hp : (s.cpu d).pc = 70) :
    (Lstep s d L).LD d = L.LH ((s.cpu d).id + 8) := by
  simp [Lstep, hp, Lists.take, upd_same]

theorem drain_takes (L : Lists n) (d : Fin n) (hp : (s.cpu d).pc = 72) :
    (Lstep s d L).LD d = L.LH (s.cpu d).id := by
  simp [Lstep, hp, Lists.take, upd_same]

theorem drain_leaves (L : Lists n) (d : Fin n) (hp : (s.cpu d).pc = 114) :
    (Lstep s d L).LH ((s.cpu d).id + 8) = L.LD d ∧ (Lstep s d L).LD d = [] := by
  simp [Lstep, hp, Lists.leave, upd_same]

theorem chain_out {L : Lists n} (hW : JW s L) (d : Fin n) (h : ¬ wreg (s.cpu d).pc) :
    L.LD d = [] := by
  have := hW.chD d
  rw [droot_out h] at this
  exact this.zero

/-- **A thread that leaves a drainer's chain is RUNNABLE and queued,
or is left as the remainder.** The step that takes a thread off a
drainer's chain is that drainer's: its state store, after which the
thread is RUNNABLE and on a FIFO; or its store of the remainder,
after which the thread is on the list at the CPU's remainder's
word. -/
theorem drained {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d k : Fin n) (v : Nat)
    {τ : Nat} (hτ : τ ∈ L.LD d) (hτ' : τ ∉ (Lstep s k L).LD d) :
    k = d ∧
    (((s.cpu d).pc = 108 ∧ (step prog s k v).g "state" τ = 2 ∧
        ∃ Q', JQ (step prog s k v) Q' ∧ onQ Q' τ) ∨
     ((s.cpu d).pc = 114 ∧ τ ∈ (Lstep s k L).LH ((s.cpu d).id + 8))) := by
  have hkd : k = d := by
    apply Classical.byContradiction
    intro hk
    rw [Lstep_LD_other L (Ne.symm hk)] at hτ'
    exact hτ' hτ
  subst hkd
  refine ⟨rfl, ?_⟩
  by_cases h114 : (s.cpu k).pc = 114
  · exact Or.inr ⟨h114, by rw [(drain_leaves L k h114).1]; exact hτ⟩
  refine Or.inl ?_
  have h70 : (s.cpu k).pc ≠ 70 := fun h70 => by
    have := chain_out hG.jw k (by simp [wreg, h70])
    rw [this] at hτ; simp at hτ
  have h66 : (s.cpu k).pc ≠ 72 := fun h66 => by
    have := hG.jw.chD k
    rw [show droot (s.cpu k) = 0 from by simp [droot, h66]] at this
    rw [this.zero] at hτ; simp at hτ
  have h100 : (s.cpu k).pc = 108 := by
    apply Classical.byContradiction
    intro h100
    by_cases h61 : (s.cpu k).pc = 65
    · simp [Lstep, h61, Lists.push] at hτ'; exact hτ' hτ
    · rw [Lstep_same ⟨h61, h70, h66, h100, h114⟩] at hτ'; exact hτ' hτ
  have hwc := (hG.jw.cpu k).wcNZ (by omega)
  have hch := hG.jw.chD k
  have hr' : droot (s.cpu k) = (s.cpu k).l "wc" := by simp [droot, h100]
  rw [hr'] at hch
  obtain ⟨h', L', eL, -, -⟩ := hch.uncons hwc
  have hτe : τ = (s.cpu k).l "wc" := by
    simp [Lstep, h100, Lists.drop, upd_same, eL] at hτ'
    rw [eL] at hτ
    rcases List.mem_cons.1 hτ with e | e
    · exact e
    · exact absurd e hτ'
  have het := (hG.jq.cpu k).etB (by omega)
  have hlast := (hG.jq.cpu k).last (by omega)
  have hon : onQ Q τ := ⟨_, by rw [hτe, ← het]; exact mem_of_getLast? hlast⟩
  have hst : (step prog s k v).g "state" τ = 2 := by
    step_simp h100 prog_eq with [progL]
    simp [Store.set_def, het, hτe]
  obtain ⟨Q', hJ', hq⟩ := JQ_step hG.jq hG.fq k v
  have hQ : Q' = Q := by
    unfold Qrel at hq
    simpa [h100] using hq
  exact ⟨h100, hst, Q', hJ', hQ ▸ hon⟩

/-! ## A ticket's tenure

The same ranking, of a lock alone, at any of the four places a ticket
is taken: the trace form of the section bound and of the bound on
spinning. -/

theorem aw_self_turn {d : Fin n} (hh : holding (s.cpu d)) (ha : Aw d s d) :
    s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d) := by
  apply Classical.byContradiction
  intro hne
  unfold Aw at ha
  split at ha
  · exact hne ha.2.2.symm
  · rename_i c1; exact c1 ⟨hh, hne⟩

/-- `d` holds a ticket. -/
def Holding (d : Fin n) (s : Sys n) : Prop := holding (s.cpu d)

theorem ranked_tenure (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) :
    Ranked prog (init n) (Holding d) (Aw d) (fun s m => m = lockPart s (s.cpu d)) where
  pos := by
    intro s m _ hP hm
    have hP' : holding (s.cpu d) := hP
    rw [hm]
    simp only [lockPart, hP', ↓reduceIte]
    split
    · exact rkOwner_pos _
    · omega
  step := by
    intro s m k v hr hP hm hP'
    have hh : holding (s.cpu d) := hP
    obtain ⟨Q, L, hG⟩ := good_reach hn hr
    by_cases hk : k = d
    · subst hk
      rcases lock_cases hG.jq k v with hS | hT | hV
      · have h := lockPart_own hG.jq k v hS hh
        exact ⟨_, rfl, by rw [hm]; exact h.1, fun ha => by rw [hm]; exact h.2 (aw_self_turn hh ha)⟩
      · exact absurd hh hT.nh
      · exact absurd hP' hV.nh'
    · have hc := step_cpu_other prog s k d v (Ne.symm hk)
      refine ⟨_, rfl, by rw [hm, hc]; exact lockPart_other_le hG.jq d k hk v, fun ha => ?_⟩
      rw [hm, hc]
      unfold Aw at ha
      split at ha
      · rename_i c1; exact lockPart_other_lt hG.jq d k hk v c1.1 c1.2 ha
      · split at ha
        · rename_i c2
          have := c2.1
          unfold holding at hh
          omega
        · exact absurd ha hk

theorem lockPart_bound (s : Sys n) (c : Cpu) : lockPart s c ≤ (n + 1) * CORE := by
  have h1 := rkOwner_le c
  have h2 := (SEC_bd c).2
  have h3 := wait_le s c
  have h4 : (n + 1) * CORE = n * CORE + CORE := Nat.succ_mul n CORE
  have h5 : CORE = 53 := rfl
  unfold lockPart
  (repeat' split) <;> omega

/-- **A ticket's tenure is bounded.** From the fetch-and-add that
takes a ticket to the one that releases it, at any of the three
enqueues or the pick, the CPUs waited on (the holders of the tickets
ahead, one after another, then the CPU itself) take at most
`(n + 1) * CORE` steps: a section for each CPU that can be ahead, and
its own. -/
theorem tenure_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (Holding d) (Aw d) s σ c) : c ≤ (n + 1) * CORE :=
  Nat.le_trans ((ranked_tenure hn d).bound hr rfl ha) (lockPart_bound s _)

/-! ## Under a scheduler

Someone is always waited on, and stays so until it moves: so under a
scheduler that gives every CPU a step in every `F`, the awaited steps
are a bound on all steps. -/

/-- A drainer going round a link that still reads PENDING stays there. -/
theorem pend_step {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d : Fin n) (v : Nat)
    (hr : 77 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 80)
    (hm : s.g "wnext" ((s.cpu d).l "wc") = PENDING) :
    (77 ≤ ((step prog s d v).cpu d).pc ∧ ((step prog s d v).cpu d).pc ≤ 80) ∧
    ((step prog s d v).cpu d).l "wc" = (s.cpu d).l "wc" ∧ (step prog s d v).g = s.g := by
  have hw := (hG.jw.cpu d).wnR
  pc_cases (s.cpu d).pc : 77 .. 81 with hp
  · omega
  · step_simp hp prog_eq with [progL]; simp [upd_apply]
  · have hw' := hw (Or.inl hp)
    have hc : (s.cpu d).l "wn" = 65 := by
      rcases hw' with h | h
      · exact h
      · rw [← h]; exact hm
    step_simp hp prog_eq with [progL]; simp [hc]
  · step_simp hp prog_eq with [progL]; simp [upd_apply]
  · step_simp hp prog_eq with [progL]; simp
  · omega

theorem Aw_lock (d k : Fin n)
    (c1 : holding (s.cpu d) ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)) :
    Aw d s k = (holding (s.cpu k) ∧ lq (s.cpu k) = lq (s.cpu d) ∧
      ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d))) := by
  unfold Aw
  rw [ite_eq_left_of_eq_true _ _ (eq_true c1)]

theorem Aw_pend (d k : Fin n)
    (c1 : ¬ (holding (s.cpu d) ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)))
    (c2 : (77 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 80) ∧ s.g "wnext" ((s.cpu d).l "wc") = PENDING) :
    Aw d s k = linking (s.cpu k) ((s.cpu d).l "wc") := by
  unfold Aw
  rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_left_of_eq_true _ _ (eq_true c2)]

theorem Aw_self (d k : Fin n)
    (c1 : ¬ (holding (s.cpu d) ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)))
    (c2 : ¬ ((77 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 80) ∧
      s.g "wnext" ((s.cpu d).l "wc") = PENDING)) :
    Aw d s k = (k = d) := by
  unfold Aw
  rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_right_of_eq_false _ _ (eq_false c2)]

/-- Whatever `d` is doing: nothing below reads the goal, so this is of
every goal whose awaited CPU is `Aw d`'s (scheduler/loop_irq3.lean's is
"`d` is at its drain"). -/
theorem waits_of (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (P : Sys n → Prop) :
    Waits prog (init n) P (Aw d) where
  some := by
    intro s hr _
    obtain ⟨Q, L, hG⟩ := good_reach hn hr
    by_cases c1 : holding (s.cpu d) ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)
    · have hd := (hG.jq.lock.2.1 d).1 c1.1
      obtain ⟨k, hk⟩ := hG.tk (lq (s.cpu d)) (s.g "lk_owner" (lq (s.cpu d))) (Nat.le_refl _)
        (by omega)
      exact ⟨k, by rw [Aw_lock d k c1]; exact hk⟩
    · by_cases c2 : (77 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 80) ∧
          s.g "wnext" ((s.cpu d).l "wc") = PENDING
      · have hmem := hG.jw.wc_mem d (by omega)
        obtain ⟨b, hb⟩ := (hG.jw.chD d).succ_of_mem hmem
        rcases hb with ⟨hne, -⟩ | ⟨-, k, hk⟩
        · exact absurd c2.2 hne
        · exact ⟨k, by rw [Aw_pend d k c1 c2]; exact hk.1⟩
      · exact ⟨d, by rw [Aw_self d d c1 c2]⟩
  stable := by
    intro s k j v hr _ hA hjk _
    obtain ⟨Q, L, hG⟩ := good_reach hn hr
    have hL := hG.jq.lock
    have hck : (step prog s j v).cpu k = s.cpu k := step_cpu_other prog s j k v (Ne.symm hjk)
    by_cases c1 : holding (s.cpu d) ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)
    · -- `d` spins behind `k`
      rw [Aw_lock d k c1] at hA
      have hgoal : holding ((step prog s j v).cpu d) ∧
          lq ((step prog s j v).cpu d) = lq (s.cpu d) ∧
          ltk ((step prog s j v).cpu d) = ltk (s.cpu d) ∧
          (step prog s j v).g "lk_owner" (lq (s.cpu d)) = s.g "lk_owner" (lq (s.cpu d)) := by
        by_cases hjd : j = d
        · subst hjd
          rcases lock_cases hG.jq j v with hS | hT | hV
          · obtain ⟨e1, e2, -⟩ := hS.same c1.1
            exact ⟨hS.hold.2 c1.1, e1, e2, hS.own _⟩
          · exact absurd c1.1 hT.nh
          · exact absurd ((hL.2.1 j).2.2 hV.cr).symm c1.2
        · have hcd : (step prog s j v).cpu d = s.cpu d :=
            step_cpu_other prog s j d v (Ne.symm hjd)
          rw [hcd]
          refine ⟨c1.1, rfl, rfl, ?_⟩
          rcases lock_cases hG.jq j v with hS | hT | hV
          · exact hS.own _
          · exact hT.own _
          · have hne : lq (s.cpu d) ≠ lq (s.cpu j) := fun e => by
              have h1 := (hL.2.1 j).2.2 hV.cr
              have := hL.2.2 j k hjk (holding_of_inCrit hV.cr) hA.1 (e.symm.trans hA.2.1.symm)
              rw [← e] at h1
              exact this (h1.trans hA.2.2.symm)
            rw [hV.own]; simp only [hne, ↓reduceIte]
      obtain ⟨g1, g2, g3, g4⟩ := hgoal
      rw [Aw_lock d k ⟨g1, by rw [g2, g3, g4]; exact c1.2⟩, hck, g2, g4]
      exact hA
    · by_cases c2 : (77 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 80) ∧
          s.g "wnext" ((s.cpu d).l "wc") = PENDING
      · -- `d` waits on the link `k` is about to write
        rw [Aw_pend d k c1 c2] at hA
        have hnh : ¬ holding (s.cpu d) := fun h => by unfold holding at h; omega
        have hgoal : ¬ holding ((step prog s j v).cpu d) ∧
            (77 ≤ ((step prog s j v).cpu d).pc ∧ ((step prog s j v).cpu d).pc ≤ 80) ∧
            ((step prog s j v).cpu d).l "wc" = (s.cpu d).l "wc" ∧
            (step prog s j v).g "wnext" ((s.cpu d).l "wc") = PENDING := by
          by_cases hjd : j = d
          · subst hjd
            obtain ⟨p1, p2, p3⟩ := pend_step hG j v c2.1 c2.2
            exact ⟨fun h => by unfold holding at h; omega, p1, p2, by rw [p3]; exact c2.2⟩
          · have hcd : (step prog s j v).cpu d = s.cpu d :=
              step_cpu_other prog s j d v (Ne.symm hjd)
            rw [hcd]
            refine ⟨hnh, c2.1, rfl, ?_⟩
            rw [wnext_step j v]
            have h62 : ¬ ((s.cpu j).pc = 66 ∧ (s.cpu d).l "wc" = (s.cpu j).l "t") := fun h =>
              hjk (hG.jw.lnk1 j k _ ⟨h.2.symm, h.1⟩ hA)
            simp only [h62, ↓reduceIte]
            split
            · rfl
            · exact c2.2
        obtain ⟨g1, g2, g3, g4⟩ := hgoal
        rw [Aw_pend d k (fun h => g1 h.1) ⟨g2, by rw [g3]; exact g4⟩, hck, g3]
        exact hA
      · -- `d` is not waiting
        rw [Aw_self d k c1 c2] at hA
        have hjd : j ≠ d := fun e => hjk (e.trans hA.symm)
        have hcd : (step prog s j v).cpu d = s.cpu d := step_cpu_other prog s j d v (Ne.symm hjd)
        have n1 : ¬ (holding ((step prog s j v).cpu d) ∧
            (step prog s j v).g "lk_owner" (lq ((step prog s j v).cpu d)) ≠
              ltk ((step prog s j v).cpu d)) := by
          rw [hcd]
          intro h
          have ht : s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d) := by
            apply Classical.byContradiction
            intro hne; exact c1 ⟨h.1, hne⟩
          exact h.2 (turn_other hG.jq d j hjd v h.1 ht)
        have n2 : ¬ ((77 ≤ ((step prog s j v).cpu d).pc ∧ ((step prog s j v).cpu d).pc ≤ 80) ∧
            (step prog s j v).g "wnext" (((step prog s j v).cpu d).l "wc") = PENDING) := by
          rw [hcd]
          intro h
          have hmem := hG.jw.wc_mem d (by omega)
          have hv := h.2
          rw [wnext_step j v] at hv
          by_cases h60 : (s.cpu j).pc = 64 ∧ (s.cpu d).l "wc" = (s.cpu j).l "t"
          · exact (hG.fw.2 j (Or.inl h60.1)).2.2 (Or.inr ⟨d, h60.2 ▸ hmem⟩)
          · by_cases h62 : (s.cpu j).pc = 66 ∧ (s.cpu d).l "wc" = (s.cpu j).l "t"
            · have hwp := ((hG.jw.cpu j).lnk h62.1).2
              simp only [h60, ↓reduceIte] at hv
              simp only [h62, and_self, ↓reduceIte] at hv
              have hP : PENDING = 65 := rfl
              omega
            · simp only [h60, h62, ↓reduceIte] at hv
              exact c2 ⟨h.1, hv⟩
        rw [Aw_self d k n1 n2]
        exact hA

theorem waits (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) :
    Waits prog (init n) (InSched d) (Aw d) := waits_of hn d _

/-- **Under a scheduler.** If every CPU moves in every `F` consecutive
steps, `d` has returned from `schedule` within `F * SCHED_MAX n` steps
of the drain's exchange. -/
theorem schedule_fair (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {F : Nat}
    (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 70) {σ : Trace n} (hF : Fair F σ)
    (hlen : F * SCHED_MAX n ≤ σ.length) :
    ∃ τ r, σ = τ ++ r ∧ ¬ InSched d (runTrace prog s τ) :=
  (ranked hn d).fair_exit (waits hn d) _ s σ hr (by unfold InSched inSched; omega)
    (meas_entry hn d hr hp) hF hlen

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole3.schedule_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule_bounded

/-- info: 'Scheduler.Whole3.drain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drain_bounded

/-- info: 'Scheduler.Whole3.drained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drained

/-- info: 'Scheduler.Whole3.tenure_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tenure_bounded

/-- info: 'Scheduler.Whole3.schedule_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule_fair

end Scheduler.Whole3
