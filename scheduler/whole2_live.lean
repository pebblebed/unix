-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole2_r
import model.Progress
import model.Count
import scheduler.whole2_cap

/-!
# scheduler/whole2_live.lean

the first whole_live.lean over the second family's program: liveness
of the scheduler loop with the doubly linked run queue and the wake
list (`prog`, scheduler/whole2.lean), as bounds; "eventually" is not
one (INVARIANTS.md). scheduler/whole2_thm.lean says where a thread is;
this says how long the scheduler takes. The statements and the
ranking are whole_live.lean's. The constants are not: an insert is
four instructions longer and so is the pop, so a tenure costs those
behind it `CORE` = 53 steps where it cost 49 (the pick's section 47,
an enqueue's 15), and `SCHED_MAX`, `DRAIN_MAX` and the tenure bound
are larger by that.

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

* `schedule_bounded`: from the drain's exchange to the return, at
  most `SCHED_MAX n` awaited steps on `n` CPUs: `THREADS_MAX` threads
  drained, five rounds of the pick, the switch and the finish, and a
  lock's wait for each of those that takes one.
* `drain_bounded`: the drain is over within `DRAIN_MAX n` of them.
  `drain_takes`, `drained`, `chain_out`: the exchange takes the whole
  list as the drainer's chain; a thread leaves the chain only by the
  store that makes it RUNNABLE, on a FIFO; the chain is empty outside
  the drain. So every thread on a CPU's wake list when its drain
  begins is RUNNABLE and queued within `DRAIN_MAX n` awaited steps.
* `tenure_bounded`: a ticket, at any of the three enqueues or the
  pick, is released within `(n + 1) * CORE` awaited steps of being
  taken: a tenure for each CPU that can be ahead, and its own. This
  is the section bound and the bound on spinning, on traces.
* `schedule_fair`: under a scheduler that moves every CPU in every
  `F` steps, `schedule` returns within `F * SCHED_MAX n` steps. For
  that the awaited CPU must exist (`Tickets`: every ticket from the
  one being served to the last issued has a holder) and stay awaited
  until it moves (`waits`).

How the ranking is made. `rest` is what the CPU has left to do by
itself, by pc, with every wait still ahead of it budgeted at its
worst; `lockPart` is the lock it is at (its own rank once its ticket
is served; before that, for each CPU ahead, a rank or a whole
tenure); `pn` is the link it waits on. A step of the CPU itself is
checked instruction by instruction (`mu_own`). A step of another CPU
is one of three kinds at the locks, by a check over the program text
(`lock_cases`: it takes a ticket, serves one, or does neither), and
writes a link word only in the push (`wnext_step`).

What is not here. That a CPU reaches its drain: in the test a CPU may
go on arriving threads for ever, as a thread may run for ever; what
brings it to `schedule` is the tick and the reschedule interrupt (T,
IPI_MAX; arch/x86_64/INVARIANTS.md), which this model does not have.
Nor which thread the pick returns (scheduler/runqueue2_thm.lean,
`take_is_best`). The bounds are counts of this program's instructions
on a sequentially consistent machine of at most NCPU CPUs.

The drain's trips. The drain makes one trip a thread of the list its
exchange took, and the bounds hold that number as `THREADS_MAX`
(threads/threads_max.lean), the kernel's cap on live threads, not as
this program's twelve records: `SCHED_MAX n` and `DRAIN_MAX n` are
expressions in `n` and `THREADS_MAX` (PLAN.md, X11d). The ranking
reads the list's length in one place, the exchange (`own_66`), and
there needs only that a wake list is no longer than the cap
(`LH_len`); that is true of this program because its twelve records
are within the cap (whole2_cap.lean's `twelve_capped`, a `decide`,
the one place the twelve is read), and of the kernel by the cap's
enforcement
(threads/thread_alloc_cap.lean). The theorems are still of this
program, whose lists are at most twelve long: the instance is the
cap's stand-in, as scheduler/whole2_cap.lean says of it.

scheduler/whole2_sim.py checks the same ranking on random executions;
it was tried there first.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- The listing is 239 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000

namespace Scheduler.Whole2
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
  (decide (41 ≤ p) && decide (p ≤ 60)) || (decide (85 ≤ p) && decide (p ≤ 104)) ||
  (decide (121 ≤ p) && decide (p ≤ 148)) || (decide (206 ≤ p) && decide (p ≤ 225))
def pickB (p : Nat) : Bool := decide (119 ≤ p) && decide (p ≤ 150)
/-- Which lock code a pc is in: the three enqueues, the pick, or none. -/
def siteB (p : Nat) : Nat :=
  if 41 ≤ p ∧ p ≤ 60 then 1 else if 85 ≤ p ∧ p ≤ 104 then 2
  else if 121 ≤ p ∧ p ≤ 148 then 3 else if 206 ≤ p ∧ p ≤ 225 then 4 else 0

theorem holdB_iff (c : Cpu) : holdB c.pc = true ↔ holding c := by simp [holdB, holding, or_assoc]
theorem pickB_iff (p : Nat) : pickB p = true ↔ (119 ≤ p ∧ p ≤ 150) := by simp [pickB]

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
     (ins.succs p).all (fun p' => siteB p' == siteB p && (p == 103 || p' != 104)) &&
     (ins.def? != some "lim") && (ins.def? != some "rnd")
   else (ins.succs p).all (fun p' => !holdB p'))

def Lpcs : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51,
   52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76,
   77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
   101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121,
   122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140,
   141, 142, 143, 144, 145, 146, 147, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160,
   161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179,
   180, 181, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199,
   200, 201, 202, 203, 204, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219,
   220, 221, 222, 223, 224, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238]

set_option maxRecDepth 100000 in
theorem tblLock : allAt chkLock Lpcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem Lpcs_ns : ∀ p ∈ Lpcs, p ≠ 60 ∧ p ≠ 104 ∧ p ≠ 148 ∧ p ≠ 225 ∧
    p ≠ 40 ∧ p ≠ 84 ∧ p ≠ 120 ∧ p ≠ 205 := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverL : ∀ p, p < 239 →
    p ∈ Lpcs ∨ p = 28 ∨ p = 182 ∨ p = 40 ∨ p = 84 ∨ p = 120 ∨ p = 205 ∨
    p = 60 ∨ p = 104 ∨ p = 148 ∨ p = 225 := by decide +kernel

/-- The lock side of a CPU: the pick's section is longer. -/
def SEC (c : Cpu) : Nat := if 119 ≤ c.pc ∧ c.pc ≤ 150 then 47 else 15

/-- A step that neither takes nor serves. -/
structure LockSame (s : Sys n) (k : Fin n) (s' : Sys n) : Prop where
  own : ∀ q, s'.g "lk_owner" q = s.g "lk_owner" q
  nxt : ∀ q, s'.g "lk_next" q = s.g "lk_next" q
  hold : holding (s'.cpu k) ↔ holding (s.cpu k)
  same : holding (s.cpu k) → lq (s'.cpu k) = lq (s.cpu k) ∧ ltk (s'.cpu k) = ltk (s.cpu k) ∧
    SEC (s'.cpu k) = SEC (s.cpu k)
  site : holding (s.cpu k) → siteB (s'.cpu k).pc = siteB (s.cpu k).pc ∧
    ((s.cpu k).pc ≠ 103 → (s'.cpu k).pc ≠ 104) ∧
    (s'.cpu k).l "lim" = (s.cpu k).l "lim" ∧ (s'.cpu k).l "rnd" = (s.cpu k).l "rnd"
  /-- Neither a release nor a take. -/
  ns : (s.cpu k).pc ≠ 60 ∧ (s.cpu k).pc ≠ 104 ∧ (s.cpu k).pc ≠ 148 ∧ (s.cpu k).pc ≠ 225 ∧
    (s.cpu k).pc ≠ 40 ∧ (s.cpu k).pc ≠ 84 ∧ (s.cpu k).pc ≠ 120 ∧ (s.cpu k).pc ≠ 205

/-- A step that takes a ticket. -/
structure LockTake (s : Sys n) (k : Fin n) (s' : Sys n) : Prop where
  pcs : (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 84 ∨ (s.cpu k).pc = 120 ∨ (s.cpu k).pc = 205
  nh : ¬ holding (s.cpu k)
  h' : holding (s'.cpu k)
  tk : ltk (s'.cpu k) = s.g "lk_next" (lq (s'.cpu k))
  own : ∀ q, s'.g "lk_owner" q = s.g "lk_owner" q
  nxt : ∀ q, s'.g "lk_next" q =
    if q = lq (s'.cpu k) then s.g "lk_next" q + 1 else s.g "lk_next" q

/-- A step that serves the next ticket. -/
structure LockServe (s : Sys n) (k : Fin n) (s' : Sys n) : Prop where
  pcs : (s.cpu k).pc = 60 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 148 ∨ (s.cpu k).pc = 225
  cr : inCrit (s.cpu k)
  nh' : ¬ holding (s'.cpu k)
  own : ∀ q, s'.g "lk_owner" q =
    if q = lq (s.cpu k) then s.g "lk_owner" q + 1 else s.g "lk_owner" q
  nxt : ∀ q, s'.g "lk_next" q = s.g "lk_next" q

theorem lockSame_tbl (k : Fin n) (v : Nat) {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hchk : chkLock (s.cpu k).pc ins = true)
    (hns : (s.cpu k).pc ≠ 60 ∧ (s.cpu k).pc ≠ 104 ∧ (s.cpu k).pc ≠ 148 ∧ (s.cpu k).pc ≠ 225 ∧
      (s.cpu k).pc ≠ 40 ∧ (s.cpu k).pc ≠ 84 ∧ (s.cpu k).pc ≠ 120 ∧ (s.cpu k).pc ≠ 205) :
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
      exact ⟨fun _ => hh, fun _ => (holdB_iff _).1 (hrest.1.1.1.1.1 _ hpc).1⟩
    · simp only [hbF hh, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.not_eq_true'] at hrest
      have := hrest _ hpc
      exact ⟨fun h' => by rw [(holdB_iff _).2 h'] at this; exact absurd this (by decide),
             fun h' => absurd h' hh⟩
  · intro hh
    have hb := (holdB_iff _).2 hh
    simp only [hb, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hrest
    obtain ⟨⟨⟨⟨⟨hs, hd1⟩, hd2⟩, -⟩, -⟩, -⟩ := hrest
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
      have a : ¬ (119 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 150) := fun h => hpk ((pickB_iff _).2 h)
      have a' : ¬ (119 ≤ ((step prog s k v).cpu k).pc ∧ ((step prog s k v).cpu k).pc ≤ 150) :=
        fun h => hpk' ((pickB_iff _).2 h)
      simp only [lq, ltk, SEC, a, a', and_self, ↓reduceIte, e1, e2]
  · intro hh
    have hb := (holdB_iff _).2 hh
    simp only [hb, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq, Bool.or_eq_true] at hrest
    obtain ⟨⟨⟨-, hs⟩, hl⟩, hr⟩ := hrest
    have h1 := hs _ hpc
    refine ⟨h1.1, fun h95 => ?_, step_keeps_local prog s k v hins hsw hl,
      step_keeps_local prog s k v hins hsw hr⟩
    rcases h1.2 with e | e
    · exact absurd e h95
    · exact e

theorem lockTake (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 84 ∨ (s.cpu k).pc = 120 ∨ (s.cpu k).pc = 205) :
    LockTake s k (step prog s k v) := by
  rcases hp with hp | hp | hp | hp <;>
  · step_simp hp prog_eq with [progL]
    constructor <;> first
      | (simp [holding, lq, ltk, hp, upd_apply, Store.set_def]; done)
      | (simp [holding, lq, ltk, hp, upd_apply, Store.set_def]; intro q; split <;> simp_all)

theorem lockServe (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 60 ∨ (s.cpu k).pc = 104 ∨ (s.cpu k).pc = 148 ∨ (s.cpu k).pc = 225) :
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
  by_cases hlt : (s.cpu k).pc < 239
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
      fun _ => ⟨rfl, fun _ => by omega, rfl, rfl⟩, by omega⟩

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
theorem phi_tbl91 : ∀ p, p < 239 → phi p = 91 → p = 183 := by decide +kernel

theorem phi_eq_91 {p : Nat} (h : phi p = 91) : p = 183 := by
  by_cases hlt : p < 239
  · exact phi_tbl91 p hlt h
  · rw [phi_big (by omega)] at h; omega

/-- The thread switched to resumes at ENTRY: loop.lean's fact, read
across the simulation. -/
theorem lands (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) s) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 182) : ((step prog s k v).cpu k).pc = 183 := by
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
  land : ∀ k v, (s.cpu k).pc = 182 → ((step prog s k v).cpu k).pc = 183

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
  if c.pc = 41 ∨ c.pc = 85 ∨ c.pc = 121 ∨ c.pc = 206 then 2
  else if c.pc = 42 ∨ c.pc = 86 ∨ c.pc = 122 ∨ c.pc = 207 then (if lsv c = ltk c then 1 else 5)
  else if c.pc = 43 ∨ c.pc = 87 ∨ c.pc = 123 ∨ c.pc = 208 then 4
  else if c.pc = 44 ∨ c.pc = 88 ∨ c.pc = 124 ∨ c.pc = 209 then 3
  else (if lsv c = ltk c then 2 else 6)

/-- Steps left in the lock section, the release included. The pick's
scan is the only loop: at most eight steps a level. -/
def rkSec (c : Cpu) : Nat :=
  if c.pc ≤ 60 then 61 - c.pc
  else if c.pc ≤ 104 then 105 - c.pc
  else if c.pc = 126 then 47
  else if c.pc = 127 then 46
  else if c.pc = 128 then 13 + (4 - c.l "pp") * 8
  else if c.pc = 129 then 12 + (4 - c.l "pp") * 8
  else if c.pc = 130 then 11 + (4 - c.l "pp") * 8
  else if c.pc = 131 then 10 + (4 - c.l "pp") * 8
  else if c.pc = 132 then 17
  else if c.pc = 133 then 16
  else if c.pc = 134 then 15
  else if c.pc = 135 then 15 + (3 - c.l "pp") * 8
  else if c.pc = 136 then 14 + (4 - c.l "pp") * 8
  else if c.pc ≤ 148 then 149 - c.pc
  else 226 - c.pc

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
    (hr : 85 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 103)
    (ht : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k))) :
    rkOwner ((step prog s k v).cpu k) < rkOwner (s.cpu k) := by
  pc_cases (s.cpu k).pc : 85 .. 104 with hp
  · omega
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 85
  · clear ht   -- 86
    by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 87
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 88
  · clear ht   -- 89
    by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 90
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 91
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 92
  · clear ht   -- 93
    by_cases hc : (s.cpu k).l "eh" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 94
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 95
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 96
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 97
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 98
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 99
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 100
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 101
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 102
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 103
  · omega

theorem rk_dec_P {Q : Nat → List Nat} (hJ : JQ s Q) (k : Fin n) (v : Nat)
    (hr : 121 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 147)
    (ht : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k))) :
    rkOwner ((step prog s k v).cpu k) < rkOwner (s.cpu k) := by
  have h1 := (hJ.cpu k).ppLt
  have h2 := (hJ.cpu k).fpp
  pc_cases (s.cpu k).pc : 121 .. 148 with hp
  · omega
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 121
  · clear ht; simp [hp] at h1 h2   -- 122
    by_cases hc : (s.cpu k).l "ps" = (s.cpu k).l "pk"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 123
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 124
  · clear ht; simp [hp] at h1 h2   -- 125
    by_cases hc : (s.cpu k).l "ps" = (s.cpu k).l "pk"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 126
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 127
  · clear ht; simp [hp] at h1 h2   -- 128
    by_cases hc : (s.cpu k).l "pp" < 4
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 129
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 130
  · clear ht; simp [hp] at h1 h2   -- 131
    by_cases hc : (s.cpu k).l "next" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 132
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 133
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 134
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 135
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 136
  · clear ht; simp [hp] at h1 h2   -- 137
    by_cases hc : (s.cpu k).l "next" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 138
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 139
  · clear ht; simp [hp] at h1 h2   -- 140
    by_cases hc : (s.cpu k).l "nx" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 141
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 142
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 143
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 144
  · clear ht; simp [hp] at h1 h2   -- 145
    by_cases hc : (s.cpu k).l "next" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 146
  · simp [ltk, lq, hp] at ht; simp [hp] at h1 h2; rk2_k hp   -- 147
  · omega

theorem rk_dec_C (k : Fin n) (v : Nat)
    (hr : 206 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 224)
    (ht : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k))) :
    rkOwner ((step prog s k v).cpu k) < rkOwner (s.cpu k) := by
  pc_cases (s.cpu k).pc : 206 .. 225 with hp
  · omega
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 206
  · clear ht   -- 207
    by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 208
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 209
  · clear ht   -- 210
    by_cases hc : (s.cpu k).l "es" = (s.cpu k).l "ek"
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 211
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 212
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 213
  · clear ht   -- 214
    by_cases hc : (s.cpu k).l "eh" = 0
    · rk2_k hp
    · rk2_k hp
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 215
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 216
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 217
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 218
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 219
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 220
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 221
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 222
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 223
  · simp [ltk, lq, hp] at ht; rk2_k hp   -- 224
  · omega

/-- Every step of a CPU whose ticket is being served, short of the
release, lowers its rank. -/
theorem rkOwner_dec {Q : Nat → List Nat} (hJ : JQ s Q) (k : Fin n) (v : Nat)
    (hh : holding (s.cpu k)) (ht : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k)))
    (hns : (s.cpu k).pc ≠ 60 ∧ (s.cpu k).pc ≠ 104 ∧ (s.cpu k).pc ≠ 148 ∧ (s.cpu k).pc ≠ 225) :
    rkOwner ((step prog s k v).cpu k) < rkOwner (s.cpu k) := by
  unfold holding at hh
  rcases hh with hh | hh | hh | hh
  · exact rk_dec_A k v (by omega) ht
  · exact rk_dec_B k v (by omega) ht
  · exact rk_dec_P hJ k v (by omega) ht
  · exact rk_dec_C k v (by omega) ht

/-! ## The measure

A CPU `d` in `schedule`, from the drain's exchange at 70 to the return
at 238. `rest` is what it has left to do by itself, with every wait
still ahead of it budgeted at its worst; `pn` and `lockPart` are the
wait it is in. -/

theorem notice_le (c : Cpu) : notice c ≤ 6 ∧ 0 < notice c := by
  unfold notice; (repeat' split) <;> omega

theorem rkSec_bd {c : Cpu} (h : inCrit c) : 0 < rkSec c ∧ rkSec c ≤ 47 := by
  unfold inCrit at h
  by_cases h1 : c.pc ≤ 60
  · simp only [rkSec, h1, ↓reduceIte]; omega
  · by_cases h2 : c.pc ≤ 104
    · simp only [rkSec, h1, h2, ↓reduceIte]; omega
    · by_cases h3 : c.pc ≤ 148
      · pc_cases c.pc : 126 .. 149 with hp <;> first | omega | (simp [rkSec, hp] <;> omega)
      · simp only [rkSec, h1, h2, h3, show ¬ c.pc = 126 from by omega,
          show ¬ c.pc = 127 from by omega, show ¬ c.pc = 128 from by omega,
          show ¬ c.pc = 129 from by omega, show ¬ c.pc = 130 from by omega,
          show ¬ c.pc = 131 from by omega, show ¬ c.pc = 132 from by omega,
          show ¬ c.pc = 133 from by omega, show ¬ c.pc = 134 from by omega,
          show ¬ c.pc = 135 from by omega, show ¬ c.pc = 136 from by omega, ↓reduceIte]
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
def B158 (n : Nat) : Nat := 25 + FIN n
/-- One round of the pick: a queue's lock and its scan. -/
def RB (n : Nat) : Nat := 64 + n * CORE
/-- From the drain's end. -/
def B108 (n : Nat) : Nat := B158 n + 5 * RB n + 10
/-- One drained thread: its link, the home queue's lock, the insert. -/
def TB (n : Nat) : Nat := 40 + n * CORE

/-- The bound: a whole pass through `schedule` on `n` CPUs, in steps of
the CPUs waited on. At most `THREADS_MAX` threads drained, five rounds
of the pick, the finish. -/
def SCHED_MAX (n : Nat) : Nat := Threads.THREADS_MAX * TB n + 2 + B108 n

/-- What `c` has left to do itself, with `ℓ` threads on its chain. -/
def rest (n : Nat) (c : Cpu) (ℓ : Nat) : Nat :=
  if c.pc = 70 then Threads.THREADS_MAX * TB n + 2 + B108 n
  else if c.pc = 71 then ℓ * TB n + 1 + B108 n
  else if c.pc ≤ 75 then (ℓ - 1) * TB n + (34 + n * CORE) + B108 n
  else if c.pc ≤ 84 then (ℓ - 1) * TB n + (26 + n * CORE + (84 - c.pc)) + B108 n
  else if c.pc ≤ 103 then (ℓ - 1) * TB n + 4 + B108 n
  else if c.pc = 104 then ℓ * TB n + 4 + B108 n
  else if c.pc ≤ 107 then ℓ * TB n + (109 - c.pc) + B108 n
  else if c.pc ≤ 116 then B158 n + 5 * RB n + 1 + (117 - c.pc)
  else if c.pc = 117 then B158 n + (c.l "lim" - c.l "rnd") * RB n + 1
  else if c.pc ≤ 120 then
    B158 n + (c.l "lim" - c.l "rnd" - 1) * RB n + (182 + n * CORE - c.pc)
  else if c.pc ≤ 148 then B158 n + (c.l "lim" - c.l "rnd" - 1) * RB n + 8
  else if c.pc ≤ 151 then B158 n + (c.l "lim" - c.l "rnd" - 1) * RB n + (157 - c.pc)
  else if c.pc = 152 then B158 n + (c.l "lim" - c.l "rnd") * RB n + 5
  else if c.pc = 153 then B158 n + (c.l "lim" - c.l "rnd") * RB n + 4
  else if c.pc = 154 then B158 n + (c.l "lim" - c.l "rnd") * RB n + 3
  else if c.pc = 155 then B158 n + (c.l "lim" - c.l "rnd") * RB n + 4
  else if c.pc = 156 then B158 n + (c.l "lim" - c.l "rnd") * RB n + 3
  else if c.pc = 157 then B158 n + (c.l "lim" - c.l "rnd") * RB n + 2
  else if c.pc ≤ 182 then (183 - c.pc) + FIN n
  else if c.pc ≤ 205 then (239 - c.pc) + LK n
  else if c.pc ≤ 225 then 13
  else 239 - c.pc

/-- Steps for a drainer whose thread's link is written to pass the
test for PENDING. -/
def pnotice (c : Cpu) : Nat :=
  if c.pc = 72 then 2 else if c.pc = 74 then 3
  else if c.pc = 73 then (if c.l "wn" = PENDING then 4 else 1)
  else (if c.l "wn" = PENDING then 5 else 2)

/-- The wait on a link: one step of its pusher while it reads PENDING. -/
def pn (g : Store) (c : Cpu) : Nat :=
  if 72 ≤ c.pc ∧ c.pc ≤ 75 then (if g "wnext" (c.l "wc") = PENDING then 6 else pnotice c) else 0

theorem pnotice_le (c : Cpu) : pnotice c ≤ 5 := by
  unfold pnotice; (repeat' split) <;> omega

/-- The ranking of `d`'s pass through `schedule`. -/
def mu (s : Sys n) (d : Fin n) (ℓ : Nat) : Nat :=
  rest n (s.cpu d) ℓ + pn s.g (s.cpu d) + lockPart s (s.cpu d)

/-- In `schedule`, past the test's arrivals. -/
def inSched (p : Nat) : Prop := 70 ≤ p ∧ p ≤ 238

/-- The pick's round count is at most five: what the choice of the
online count and the assignment of the limit leave in the locals. -/
def LocalInv (c : Cpu) : Prop :=
  ((109 ≤ c.pc ∧ c.pc ≤ 111) → c.l "nc" ≤ 4) ∧
  ((c.pc = 110 ∨ (112 ≤ c.pc ∧ c.pc ≤ 157)) → c.l "lim" ≤ 5)

/-- The CPU `d` is waiting on: the holder of the ticket being served
while `d` spins behind it; the pusher of the thread whose link `d`
reads as PENDING; otherwise `d` itself. -/
def Aw (d : Fin n) (s : Sys n) (k : Fin n) : Prop :=
  if holding (s.cpu d) ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) then
    holding (s.cpu k) ∧ lq (s.cpu k) = lq (s.cpu d) ∧
      ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d))
  else if (72 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 75) ∧
      s.g "wnext" ((s.cpu d).l "wc") = PENDING then
    linking (s.cpu k) ((s.cpu d).l "wc")
  else k = d

theorem rest_B {c : Cpu} (n ℓ : Nat) (h1 : 85 ≤ c.pc) (h2 : c.pc ≤ 103) :
    rest n c ℓ = (ℓ - 1) * TB n + 4 + B108 n := by
  unfold rest
  simp only [show ¬ c.pc = 70 from by omega, show ¬ c.pc = 71 from by omega, show ¬ c.pc ≤ 75 from by omega, show ¬ c.pc ≤ 84 from by omega, h2, ↓reduceIte]

theorem rest_P {c : Cpu} (n ℓ : Nat) (h1 : 121 ≤ c.pc) (h2 : c.pc ≤ 148) :
    rest n c ℓ = B158 n + (c.l "lim" - c.l "rnd" - 1) * RB n + 8 := by
  unfold rest
  simp only [show ¬ c.pc = 70 from by omega, show ¬ c.pc = 71 from by omega, show ¬ c.pc ≤ 75 from by omega, show ¬ c.pc ≤ 84 from by omega, show ¬ c.pc ≤ 103 from by omega, show ¬ c.pc = 104 from by omega, show ¬ c.pc ≤ 107 from by omega, show ¬ c.pc ≤ 116 from by omega, show ¬ c.pc = 117 from by omega, show ¬ c.pc ≤ 120 from by omega, h2, ↓reduceIte]

theorem rest_C {c : Cpu} (n ℓ : Nat) (h1 : 206 ≤ c.pc) (h2 : c.pc ≤ 225) :
    rest n c ℓ = 13 := by
  unfold rest
  simp only [show ¬ c.pc = 70 from by omega, show ¬ c.pc = 71 from by omega, show ¬ c.pc ≤ 75 from by omega, show ¬ c.pc ≤ 84 from by omega, show ¬ c.pc ≤ 103 from by omega, show ¬ c.pc = 104 from by omega, show ¬ c.pc ≤ 107 from by omega, show ¬ c.pc ≤ 116 from by omega, show ¬ c.pc = 117 from by omega, show ¬ c.pc ≤ 120 from by omega, show ¬ c.pc ≤ 148 from by omega, show ¬ c.pc ≤ 151 from by omega, show ¬ c.pc = 152 from by omega, show ¬ c.pc = 153 from by omega, show ¬ c.pc = 154 from by omega, show ¬ c.pc = 155 from by omega, show ¬ c.pc = 156 from by omega, show ¬ c.pc = 157 from by omega, show ¬ c.pc ≤ 182 from by omega, show ¬ c.pc ≤ 205 from by omega, h2, ↓reduceIte]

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
      · simp [Lists.drop, upd_apply, h]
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
   233, 234, 235, 236, 237, 238]

set_option maxRecDepth 100000 in
theorem tblNW : allAt chkNoWnext NWpcs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverNW : ∀ p, p < 239 → p ∈ NWpcs ∨ p = 64 ∨ p = 66 := by decide +kernel

theorem wnext_step (k : Fin n) (v : Nat) (x : Nat) :
    (step prog s k v).g "wnext" x =
      if (s.cpu k).pc = 64 ∧ x = (s.cpu k).l "t" then PENDING
      else if (s.cpu k).pc = 66 ∧ x = (s.cpu k).l "t" then (s.cpu k).l "wp"
      else s.g "wnext" x := by
  by_cases hlt : (s.cpu k).pc < 239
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
    ((72 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 75) → s.g "wnext" ((s.cpu d).l "wc") = PENDING →
      linking (s.cpu k) ((s.cpu d).l "wc") →
      pn (step prog s k v).g (s.cpu d) < pn s.g (s.cpu d)) := by
  by_cases hr : 72 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 75
  · have hmem : (s.cpu d).l "wc" ∈ L.LD d := hG.jw.wc_mem d (by omega)
    have hpn := pnotice_le (s.cpu d)
    have hP : PENDING = 65 := rfl
    simp only [pn, hr, and_self, ↓reduceIte]
    rw [wnext_step k v]
    by_cases h60 : (s.cpu k).pc = 64 ∧ (s.cpu d).l "wc" = (s.cpu k).l "t"
    · exact absurd (Or.inr ⟨d, h60.2 ▸ hmem⟩) (hG.fw k (Or.inl h60.1)).2.2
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

theorem pn_out {g : Store} {c : Cpu} (h : ¬ (72 ≤ c.pc ∧ c.pc ≤ 75)) : pn g c = 0 := by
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
    (72 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 75) ∧ s.g "wnext" ((s.cpu d).l "wc") = PENDING))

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
                 | (simp [rest, pn, pnotice, PENDING, B108, B158, FIN, LK, $hp:ident, upd_apply, *]
                    done)
                 | (simp [rest, pn, pnotice, PENDING, B108, B158, FIN, LK, $hp:ident, upd_apply, *]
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
             simp [rest, pn, pnotice, PENDING, B108, B158, FIN, LK, $hp:ident, upd_apply, *]))

set_option hygiene false in
/-- A step round the test of a link that still reads PENDING. -/
macro "p2_k " hp:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq with [progL]
             intro _
             refine ⟨?_, Or.inr ⟨?_, by omega, by simpa [PENDING] using hm⟩⟩
             · first
                 | (simp [LocalInv, upd_apply, *]; done)
                 | (simp [LocalInv, upd_apply, *]; omega)
             first
               | (simp [rest, pn, pnotice, PENDING, B108, B158, FIN, LK, $hp:ident, upd_apply, *]
                  done)
               | (simp [rest, pn, pnotice, PENDING, B108, B158, FIN, LK, $hp:ident, upd_apply, *]
                  omega)))

/-- The drain's walk: the test for the end of the chain, the wait on
a link, the home queue's choice. -/
theorem own_N1 (d : Fin n) (v : Nat) {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L)
    (hloc : LocalInv (s.cpu d))
    (hr : 71 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 83) : NStep s d v (L.LD d).length := by
  unfold NStep
  pc_cases (s.cpu d).pc : 71 .. 84 with hp
  · omega
  · have hch := hG.jw.chD d   -- 71
    by_cases hc : (s.cpu d).l "wc" = 0
    · n2_k hp
    · have hpos : 0 < (L.LD d).length := by
        have hr' : droot (s.cpu d) = (s.cpu d).l "wc" := by simp [droot, hp]
        rw [hr'] at hch
        exact List.length_pos_of_mem (hch.head_mem hc)
      by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · n2_s hp
        have e := mul_pred (L.LD d).length (TB n) hpos
        have hTB : TB n = 40 + n * CORE := rfl
        omega
      · n2_s hp
        have e := mul_pred (L.LD d).length (TB n) hpos
        have hTB : TB n = 40 + n * CORE := rfl
        omega
  · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65   -- 72
    · p2_k hp
    · n2_k hp
  · have hw := (hG.jw.cpu d).wnR (Or.inl hp)   -- 73
    simp only [PENDING] at hw
    by_cases hc : (s.cpu d).l "wn" = 65
    · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · p2_k hp
      · n2_k hp
    · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · exfalso; omega
      · n2_k hp
  · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65   -- 74
    · p2_k hp
    · n2_k hp
  · by_cases hc : (s.cpu d).l "wn" = 65   -- 75
    · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · p2_k hp
      · n2_k hp
    · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
      · p2_k hp
      · n2_k hp
  · n2_k hp   -- 76
  · n2_k hp   -- 77
  · n2_k hp   -- 78
  · by_cases hc : (s.cpu d).l "pin" = 1   -- 79
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 80
  · n2_k hp   -- 81
  · n2_k hp   -- 82
  · n2_k hp   -- 83
  · omega

/-- From the drained thread's release to the pick's first lock. -/
theorem own_N2 (d : Fin n) (v : Nat) (ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 105 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 119) : NStep s d v ℓ := by
  unfold NStep
  pc_cases (s.cpu d).pc : 105 .. 120 with hp
  · omega
  · n2_k hp   -- 105
  · n2_k hp   -- 106
  · n2_k hp   -- 107
  · by_cases hv : v < 5   -- 108
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 109
  · by_cases hc : (s.cpu d).l "cur" = (s.cpu d).l "idl"   -- 110
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 111
  · n2_k hp   -- 112
  · n2_k hp   -- 113
  · n2_k hp   -- 114
  · n2_k hp   -- 115
  · have hl5 := hloc   -- 116
    simp [LocalInv, hp] at hl5
    have := Nat.mul_le_mul_right (RB n) hl5
    n2_k hp
  · by_cases hc : (s.cpu d).l "rnd" < (s.cpu d).l "lim"   -- 117
    · n2_s hp
      have e := mul_pred ((s.cpu d).l "lim" - (s.cpu d).l "rnd") (RB n) (by omega)
      have hRB : RB n = 64 + n * CORE := rfl
      omega
    · n2_k hp
  · by_cases hc : (s.cpu d).l "next" = 0   -- 118
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 119
  · omega

/-- From a round's release to the switch. -/
theorem own_N3 (d : Fin n) (v : Nat) (ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 149 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 181) : NStep s d v ℓ := by
  unfold NStep
  pc_cases (s.cpu d).pc : 149 .. 182 with hp
  · omega
  · n2_k hp   -- 149
  · n2_k hp   -- 150
  · have e : ((s.cpu d).l "lim" - ((s.cpu d).l "rnd" + 1)) * RB n =   -- 151
        ((s.cpu d).l "lim" - (s.cpu d).l "rnd" - 1) * RB n := by rw [Nat.sub_add_eq]
    n2_k hp
  · by_cases hc : (s.cpu d).l "rnd" = 1   -- 152
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 153
  · n2_k hp   -- 154
  · n2_k hp   -- 155
  · n2_k hp   -- 156
  · n2_k hp   -- 157
  · by_cases hc : (s.cpu d).l "next" = 0   -- 158
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 159
  · by_cases hc : (s.cpu d).l "cur" = (s.cpu d).l "idl"   -- 160
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 161
  · n2_k hp   -- 162
  · by_cases hc : (s.cpu d).l "st" = 1   -- 163
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 164
  · n2_k hp   -- 165
  · by_cases hc : (s.cpu d).l "keep" = 1   -- 166
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 167
  · n2_k hp   -- 168
  · n2_k hp   -- 169
  · n2_k hp   -- 170
  · n2_k hp   -- 171
  · n2_k hp   -- 172
  · n2_k hp   -- 173
  · n2_k hp   -- 174
  · n2_k hp   -- 175
  · by_cases hc : (s.cpu d).l "dosw" = 1   -- 176
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 177
  · n2_k hp   -- 178
  · n2_k hp   -- 179
  · n2_k hp   -- 180
  · n2_k hp   -- 181
  · omega

/-- `sched_finish`, to its lock. -/
theorem own_N4 (d : Fin n) (v : Nat) (ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 183 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 204) : NStep s d v ℓ := by
  unfold NStep
  pc_cases (s.cpu d).pc : 183 .. 205 with hp
  · omega
  · by_cases hc : (s.cpu d).l "fresh" = 1   -- 183
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 184
  · n2_k hp   -- 185
  · n2_k hp   -- 186
  · n2_k hp   -- 187
  · n2_k hp   -- 188
  · n2_k hp   -- 189
  · n2_k hp   -- 190
  · n2_k hp   -- 191
  · by_cases hc : (s.cpu d).l "p" = (s.cpu d).l "idl"   -- 192
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 193
  · n2_k hp   -- 194
  · by_cases hc : (s.cpu d).l "pst" = 1   -- 195
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 196
  · n2_k hp   -- 197
  · n2_k hp   -- 198
  · n2_k hp   -- 199
  · by_cases hc : (s.cpu d).l "pin" = 1   -- 200
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 201
  · n2_k hp   -- 202
  · n2_k hp   -- 203
  · n2_k hp   -- 204
  · omega

/-- `sched_finish`, from its release. -/
theorem own_N5 (d : Fin n) (v : Nat) (ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 226 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 238) : NStep s d v ℓ := by
  unfold NStep
  pc_cases (s.cpu d).pc : 226 .. 239 with hp
  · omega
  · n2_k hp   -- 226
  · n2_k hp   -- 227
  · n2_k hp   -- 228
  · n2_k hp   -- 229
  · n2_k hp   -- 230
  · n2_k hp   -- 231
  · by_cases hc : (s.cpu d).l "lk" = 0   -- 232
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 233
  · n2_k hp   -- 234
  · n2_k hp   -- 235
  · n2_k hp   -- 236
  · n2_k hp   -- 237
  · step_simp hp prog_eq with [progL]   -- 238
    intro h
    simp [inSched] at h
  · omega

/-- The switch: the thread switched to resumes at ENTRY. -/
theorem own_170 {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d : Fin n) (v ℓ : Nat)
    (hp : (s.cpu d).pc = 182) : NStep s d v ℓ := by
  unfold NStep
  have h171 := hG.land d v hp
  intro _
  refine ⟨by simp [LocalInv, h171], Or.inl ?_⟩
  simp [rest, pn, FIN, hp, h171]

/-- The drain's exchange: at most `THREADS_MAX` threads to drain. -/
theorem own_66 {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d : Fin n) (v : Nat)
    (hp : (s.cpu d).pc = 70) :
    LocalInv ((step prog s d v).cpu d) ∧
    rest n ((step prog s d v).cpu d) (L.LH (s.cpu d).id).length +
        pn (step prog s d v).g ((step prog s d v).cpu d) <
      rest n (s.cpu d) (L.LD d).length + pn s.g (s.cpu d) := by
  have hlen := Nat.mul_le_mul_right (TB n) (LH_len hG.jw (s.cpu d).id)
  step_simp hp prog_eq with [progL]
  refine ⟨by simp [LocalInv], ?_⟩
  simp [rest, pn, hp]
  omega

/-! ## Its own steps at a lock -/

/-- Taking a ticket: the wait budgeted in `rest` becomes the wait. -/
theorem own_take (d : Fin n) (v ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hp : (s.cpu d).pc = 84 ∨ (s.cpu d).pc = 120 ∨ (s.cpu d).pc = 205) :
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
        | (simp [rest, SEC, B108, B158, FIN, LK, hp, upd_apply]; done)
        | (simp [rest, SEC, B108, B158, FIN, LK, hp, upd_apply]; omega)

/-- Releasing: the last step of a tenure. -/
theorem own_serve (d : Fin n) (v ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hp : (s.cpu d).pc = 104 ∨ (s.cpu d).pc = 148 ∨ (s.cpu d).pc = 225) :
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

/-- The drainer's RUNNABLE store: one thread fewer on its chain. -/
theorem own_95 (d : Fin n) (v ℓ : Nat) (hp : (s.cpu d).pc = 103) :
    LocalInv ((step prog s d v).cpu d) ∧
    pn s.g (s.cpu d) = 0 ∧ pn (step prog s d v).g ((step prog s d v).cpu d) = 0 ∧
    rest n ((step prog s d v).cpu d) (ℓ - 1) = rest n (s.cpu d) ℓ := by
  step_simp hp prog_eq with [progL]
  refine ⟨by simp [LocalInv], by simp [pn, hp], by simp [pn], by simp [rest, hp]⟩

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
    (siteB p = 2 ↔ (85 ≤ p ∧ p ≤ 104)) ∧ (siteB p = 3 ↔ (121 ≤ p ∧ p ≤ 148)) ∧
    (siteB p = 4 ↔ (206 ≤ p ∧ p ≤ 225)) := by
  unfold siteB
  (repeat' split) <;> omega

/-- Inside a tenure `rest` stands still: it is what follows the
release. -/
theorem rest_same (d : Fin n) (v ℓ : Nat) (hS : LockSame s d (step prog s d v))
    (hh : holding (s.cpu d)) (hP : inSched (s.cpu d).pc) (h95 : (s.cpu d).pc ≠ 103) :
    rest n ((step prog s d v).cpu d) ℓ = rest n (s.cpu d) ℓ ∧
    pn s.g (s.cpu d) = 0 ∧ pn (step prog s d v).g ((step prog s d v).cpu d) = 0 ∧
    (LocalInv (s.cpu d) → LocalInv ((step prog s d v).cpu d)) := by
  obtain ⟨hsite, h96, hlim, hrnd⟩ := hS.site hh
  have hns := hS.ns
  have h96' := h96 h95
  have hc := siteB_cases (s.cpu d).pc
  have hc' := siteB_cases ((step prog s d v).cpu d).pc
  unfold holding at hh
  unfold inSched at hP
  rcases hh with hh | hh | hh | hh
  · omega
  · have hr' := hc'.1.1 (hsite.trans (hc.1.2 hh))
    refine ⟨by rw [rest_B n ℓ (by omega) (by omega), rest_B n ℓ (by omega) (by omega)],
      pn_out (by omega), pn_out (by omega), fun _ => ⟨fun h => by omega, fun h => by omega⟩⟩
  · have hr' := hc'.2.1.1 (hsite.trans (hc.2.1.2 hh))
    refine ⟨by rw [rest_P n ℓ (by omega) (by omega), rest_P n ℓ (by omega) (by omega), hlim, hrnd],
      pn_out (by omega), pn_out (by omega), fun hl => ⟨fun h => by omega, fun _ => ?_⟩⟩
    rw [hlim]; exact hl.2 (Or.inr ⟨by omega, by omega⟩)
  · have hr' := hc'.2.2.1 (hsite.trans (hc.2.2.2 hh))
    refine ⟨by rw [rest_C n ℓ (by omega) (by omega), rest_C n ℓ (by omega) (by omega)],
      pn_out (by omega), pn_out (by omega), fun _ => ⟨fun h => by omega, fun h => by omega⟩⟩

/-! ## The ranking

No step of `d` raises its ranking, and every step it takes while it is
not waiting on another CPU lowers it. -/

theorem mu_own {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d : Fin n) (v : Nat)
    (hloc : LocalInv (s.cpu d)) (hP : inSched (s.cpu d).pc)
    (hP' : inSched ((step prog s d v).cpu d).pc) :
    LocalInv ((step prog s d v).cpu d) ∧
    mu (step prog s d v) d ((Lstep s d L).LD d).length ≤ mu s d (L.LD d).length ∧
    (Aw d s d → mu (step prog s d v) d ((Lstep s d L).LD d).length < mu s d (L.LD d).length) := by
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
      have h61 : (s.cpu d).pc ≠ 65 ∧ (s.cpu d).pc ≠ 70 := by unfold holding at hh; omega
      by_cases h95 : (s.cpu d).pc = 103
      · obtain ⟨hl', hp0, hp1, hr⟩ := own_95 (s := s) d v (L.LD d).length h95
        have hℓ : ((Lstep s d L).LD d).length = (L.LD d).length - 1 := by
          simp [Lstep, h95, Lists.drop, upd_same]
        unfold mu
        rw [hℓ, hr, hp0, hp1]
        exact ⟨hl', by omega, fun ha => by have := hlp.2 (hAw ha); omega⟩
      · obtain ⟨hr, hp0, hp1, hl'⟩ := rest_same d v (L.LD d).length hS hh hPs h95
        have hℓ : Lstep s d L = L := Lstep_same ⟨h61.1, h61.2, h95⟩
        unfold mu
        rw [hℓ, hr, hp0, hp1]
        exact ⟨hl' hloc, by omega, fun ha => by have := hlp.2 (hAw ha); omega⟩
    · have hh' : ¬ holding ((step prog s d v).cpu d) := fun h => hh (hS.hold.1 h)
      have hns := hS.ns
      unfold mu
      rw [lockPart_out hh, lockPart_out hh']
      by_cases h66 : (s.cpu d).pc = 70
      · obtain ⟨hl', hlt⟩ := own_66 hG d v h66
        have hℓ : ((Lstep s d L).LD d).length = (L.LH (s.cpu d).id).length := by
          simp [Lstep, h66, Lists.take, upd_same]
        rw [hℓ]
        exact ⟨hl', by omega, fun _ => by omega⟩
      · have hnh := hh
        unfold holding at hnh
        have hℓ : Lstep s d L = L := Lstep_same ⟨by omega, h66, by omega⟩
        rw [hℓ]
        have hN : NStep s d v (L.LD d).length := by
          by_cases a1 : (s.cpu d).pc ≤ 83
          · exact own_N1 d v hG hloc (by omega)
          · by_cases a2 : (s.cpu d).pc ≤ 119
            · exact own_N2 d v _ hloc (by omega)
            · by_cases a3 : (s.cpu d).pc ≤ 181
              · exact own_N3 d v _ hloc (by omega)
              · by_cases a4 : (s.cpu d).pc = 182
                · exact own_170 hG d v _ a4
                · by_cases a5 : (s.cpu d).pc ≤ 204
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
  · have hp : (s.cpu d).pc = 84 ∨ (s.cpu d).pc = 120 ∨ (s.cpu d).pc = 205 := by
      rcases hT.pcs with h | h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    obtain ⟨hl', hnc, hp0, hp1, hlt⟩ := own_take (s := s) d v (L.LD d).length hloc hp
    have hℓ : Lstep s d L = L := Lstep_same ⟨by omega, by omega, by omega⟩
    have := lockPart_le (step prog s d v) hnc
    unfold mu
    rw [hℓ, hp0, hp1, lockPart_out hT.nh]
    exact ⟨hl', by omega, fun _ => by omega⟩
  · have hp : (s.cpu d).pc = 104 ∨ (s.cpu d).pc = 148 ∨ (s.cpu d).pc = 225 := by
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
    have hℓ : Lstep s d L = L := Lstep_same ⟨by omega, by omega, by omega⟩
    unfold mu
    rw [hℓ, hr, hp0, hp1, lockPart_out hV.nh', hlp]
    exact ⟨hl', by omega, fun _ => by omega⟩

/-! ## The theorems -/

theorem rest_floor {c : Cpu} (n ℓ : Nat) (h : 70 ≤ c.pc ∧ c.pc ≤ 107) : B108 n < rest n c ℓ := by
  by_cases a1 : c.pc = 70
  · first
      | (simp [rest, a1]; done)
      | (simp [rest, a1]; omega)
  by_cases a2 : c.pc = 71
  · first
      | (simp [rest, a1, a2]; done)
      | (simp [rest, a1, a2]; omega)
  by_cases a3 : c.pc ≤ 75
  · first
      | (simp [rest, a1, a2, a3]; done)
      | (simp [rest, a1, a2, a3]; omega)
  by_cases a4 : c.pc ≤ 84
  · first
      | (simp [rest, a1, a2, a3, a4]; done)
      | (simp [rest, a1, a2, a3, a4]; omega)
  by_cases a5 : c.pc ≤ 103
  · first
      | (simp [rest, a1, a2, a3, a4, a5]; done)
      | (simp [rest, a1, a2, a3, a4, a5]; omega)
  by_cases a6 : c.pc = 104
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6]; omega)
  by_cases a7 : c.pc ≤ 107
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, a7]; omega)
  omega

theorem rest_pos {c : Cpu} (n ℓ : Nat) (h : inSched c.pc) : 0 < rest n c ℓ := by
  unfold inSched at h
  by_cases h1 : c.pc ≤ 107
  · have := rest_floor n ℓ ⟨h.1, h1⟩; omega
  have a1 : ¬ c.pc = 70 := by omega
  have a2 : ¬ c.pc = 71 := by omega
  have a3 : ¬ c.pc ≤ 75 := by omega
  have a4 : ¬ c.pc ≤ 84 := by omega
  have a5 : ¬ c.pc ≤ 103 := by omega
  have a6 : ¬ c.pc = 104 := by omega
  by_cases b1 : c.pc ≤ 116
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1]; omega)
  by_cases b2 : c.pc = 117
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2]; omega)
  by_cases b3 : c.pc ≤ 120
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3]; omega)
  by_cases b4 : c.pc ≤ 148
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4]; omega)
  by_cases b5 : c.pc ≤ 151
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5]; omega)
  by_cases b6 : c.pc = 152
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6]; omega)
  by_cases b7 : c.pc = 153
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7]; omega)
  by_cases b8 : c.pc = 154
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8]; omega)
  by_cases b9 : c.pc = 155
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9]; omega)
  by_cases b10 : c.pc = 156
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]; omega)
  by_cases b11 : c.pc = 157
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]; omega)
  by_cases b12 : c.pc ≤ 182
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]; omega)
  by_cases b13 : c.pc ≤ 205
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]; omega)
  by_cases b14 : c.pc ≤ 225
  · first
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]; done)
      | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]; omega)
  first
    | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]; done)
    | (simp [rest, a1, a2, a3, a4, a5, a6, h1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]; omega)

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
  exact ⟨L, hG.jw, ⟨fun h => by omega, fun h => by omega⟩, (mu_entry d _ hp).symm⟩

/-- **`schedule` is bounded.** From the drain's exchange, along any
execution, the CPUs that `d` waits on (itself, the holder of the
ticket being served at a lock it spins for, the pusher of a link it
reads as PENDING) take at most `SCHED_MAX n` steps between them
before `d` has returned: through the drain, the pick, the switch and
the finish. -/
theorem schedule_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 70) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (InSched d) (Aw d) s σ c) : c ≤ SCHED_MAX n :=
  (ranked hn d).bound hr (meas_entry hn d hr hp) ha

/-- In the drain. -/
def InDrain (d : Fin n) (s : Sys n) : Prop := 70 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 107

/-- The drain's bound: `THREADS_MAX` threads, each a link, a lock and
an insert. -/
def DRAIN_MAX (n : Nat) : Nat := Threads.THREADS_MAX * TB n + 2

/-- **The drain is bounded.** From its exchange, the CPUs `d` waits on
take at most `DRAIN_MAX n` steps before the drain is over. -/
theorem drain_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hr : Reach prog (init n) s) (hp : (s.cpu d).pc = 70) {σ : Trace n} {c : Nat}
    (ha : Awaited prog (InDrain d) (Aw d) s σ c) : c ≤ DRAIN_MAX n := by
  have := (ranked hn d).bound_above (P' := InDrain d) (lo := B108 n)
    (fun s h => ⟨h.1, Nat.le_trans h.2 (by decide)⟩)
    (fun {s m} _ hP hm => by
      obtain ⟨L, -, -, e⟩ := hm
      have := rest_floor n (L.LD d).length hP
      rw [e]; unfold mu; omega)
    hr ⟨by omega, by omega⟩ (meas_entry hn d hr hp) ha
  unfold SCHED_MAX at this
  unfold DRAIN_MAX
  omega

/-! What the drain's end means for the threads: the exchange takes the
whole list as the drainer's chain; a thread leaves the chain only by
the store that makes it RUNNABLE, on a FIFO; outside the drain the
chain is empty. -/

theorem drain_takes (L : Lists n) (d : Fin n) (hp : (s.cpu d).pc = 70) :
    (Lstep s d L).LD d = L.LH (s.cpu d).id := by
  simp [Lstep, hp, Lists.take, upd_same]

theorem chain_out {L : Lists n} (hW : JW s L) (d : Fin n) (h : ¬ wreg (s.cpu d).pc) :
    L.LD d = [] := by
  have := hW.chD d
  rw [droot_out h] at this
  exact this.zero

/-- **A drained thread is RUNNABLE and queued.** The step that takes a
thread off a drainer's chain is that drainer's state store, and after
it the thread is RUNNABLE and on a FIFO. -/
theorem drained {Q : Nat → List Nat} {L : Lists n} (hG : Good s Q L) (d k : Fin n) (v : Nat)
    {τ : Nat} (hτ : τ ∈ L.LD d) (hτ' : τ ∉ (Lstep s k L).LD d) :
    k = d ∧ (s.cpu d).pc = 103 ∧ (step prog s k v).g "state" τ = 2 ∧
    ∃ Q', JQ (step prog s k v) Q' ∧ onQ Q' τ := by
  have hkd : k = d := by
    apply Classical.byContradiction
    intro hk
    rw [Lstep_LD_other L (Ne.symm hk)] at hτ'
    exact hτ' hτ
  subst hkd
  have h66 : (s.cpu k).pc ≠ 70 := fun h66 => by
    have := chain_out hG.jw k (by simp [wreg, h66])
    rw [this] at hτ; simp at hτ
  have h95 : (s.cpu k).pc = 103 := by
    apply Classical.byContradiction
    intro h95
    by_cases h61 : (s.cpu k).pc = 65
    · simp [Lstep, h61, Lists.push] at hτ'; exact hτ' hτ
    · rw [Lstep_same ⟨h61, h66, h95⟩] at hτ'; exact hτ' hτ
  have hwc := (hG.jw.cpu k).wcNZ (by omega)
  have hch := hG.jw.chD k
  have hr' : droot (s.cpu k) = (s.cpu k).l "wc" := by simp [droot, h95]
  rw [hr'] at hch
  obtain ⟨h', L', eL, -, -⟩ := hch.uncons hwc
  have hτe : τ = (s.cpu k).l "wc" := by
    simp [Lstep, h95, Lists.drop, upd_same, eL] at hτ'
    rw [eL] at hτ
    rcases List.mem_cons.1 hτ with e | e
    · exact e
    · exact absurd e hτ'
  have het := (hG.jq.cpu k).etB (by omega)
  have hlast := (hG.jq.cpu k).last (by omega)
  have hon : onQ Q τ := ⟨_, by rw [hτe, ← het]; exact mem_of_getLast? hlast⟩
  have hst : (step prog s k v).g "state" τ = 2 := by
    step_simp h95 prog_eq with [progL]
    simp [Store.set_def, het, hτe]
  obtain ⟨Q', hJ', hq⟩ := JQ_step hG.jq hG.fq k v
  have hQ : Q' = Q := by
    unfold Qrel at hq
    simpa [h95] using hq
  exact ⟨rfl, h95, hst, Q', hJ', hQ ▸ hon⟩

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
    (hr : 72 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 75)
    (hm : s.g "wnext" ((s.cpu d).l "wc") = PENDING) :
    (72 ≤ ((step prog s d v).cpu d).pc ∧ ((step prog s d v).cpu d).pc ≤ 75) ∧
    ((step prog s d v).cpu d).l "wc" = (s.cpu d).l "wc" ∧ (step prog s d v).g = s.g := by
  have hw := (hG.jw.cpu d).wnR
  pc_cases (s.cpu d).pc : 72 .. 76 with hp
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
    (c2 : (72 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 75) ∧ s.g "wnext" ((s.cpu d).l "wc") = PENDING) :
    Aw d s k = linking (s.cpu k) ((s.cpu d).l "wc") := by
  unfold Aw
  rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_left_of_eq_true _ _ (eq_true c2)]

theorem Aw_self (d k : Fin n)
    (c1 : ¬ (holding (s.cpu d) ∧ s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)))
    (c2 : ¬ ((72 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 75) ∧
      s.g "wnext" ((s.cpu d).l "wc") = PENDING)) :
    Aw d s k = (k = d) := by
  unfold Aw
  rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_right_of_eq_false _ _ (eq_false c2)]

/-- Whatever `d` is doing: nothing below reads the goal, so this is of
every goal whose awaited CPU is `Aw d`'s (scheduler/loop_irq2.lean's is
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
    · by_cases c2 : (72 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 75) ∧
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
    · by_cases c2 : (72 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 75) ∧
          s.g "wnext" ((s.cpu d).l "wc") = PENDING
      · -- `d` waits on the link `k` is about to write
        rw [Aw_pend d k c1 c2] at hA
        have hnh : ¬ holding (s.cpu d) := fun h => by unfold holding at h; omega
        have hgoal : ¬ holding ((step prog s j v).cpu d) ∧
            (72 ≤ ((step prog s j v).cpu d).pc ∧ ((step prog s j v).cpu d).pc ≤ 75) ∧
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
        have n2 : ¬ ((72 ≤ ((step prog s j v).cpu d).pc ∧ ((step prog s j v).cpu d).pc ≤ 75) ∧
            (step prog s j v).g "wnext" (((step prog s j v).cpu d).l "wc") = PENDING) := by
          rw [hcd]
          intro h
          have hmem := hG.jw.wc_mem d (by omega)
          have hv := h.2
          rw [wnext_step j v] at hv
          by_cases h60 : (s.cpu j).pc = 64 ∧ (s.cpu d).l "wc" = (s.cpu j).l "t"
          · exact (hG.fw j (Or.inl h60.1)).2.2 (Or.inr ⟨d, h60.2 ▸ hmem⟩)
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

/-- info: 'Scheduler.Whole2.schedule_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule_bounded

/-- info: 'Scheduler.Whole2.drain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drain_bounded

/-- info: 'Scheduler.Whole2.drained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drained

/-- info: 'Scheduler.Whole2.tenure_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tenure_bounded

/-- info: 'Scheduler.Whole2.schedule_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule_fair

end Scheduler.Whole2
