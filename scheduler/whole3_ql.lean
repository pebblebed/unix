-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_q
import scheduler.whole3_live
import model.Actors

/-!
# scheduler/whole3_ql.lean

The third family's twin of scheduler/whole2_ql.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

scheduler/whole3_live.lean's bounds, of the loop with requeues beside
it (PLAN.md, row B1b, G7): the joined system of scheduler/
whole3_qa.lean, `Joint n m`, the scheduler's program on `n` CPUs and
`m` agents each forever calling `sched_requeue`.

What a requeue changes for the loop's liveness is one thing: an agent
takes a queue's lock, so a CPU that spins for that lock may be behind
an agent's ticket, and then nothing it or any other CPU does brings
its turn. Of the bare system the bounds are therefore false in the
form that counts all steps, and empty in the form that counts the
steps of the CPUs waited on: behind an agent's ticket a CPU waits on
no CPU. So who is waited on is here a CPU or an agent (`Actor`,
`AwJ`): the CPU itself; while it spins, the holder of the ticket being
served, of either kind; while it reads a link as PENDING, the pusher.
And the ranking counts an agent's tenure as it counts a CPU's
(`acost`, `wait`): the spin's exit, at most 6 steps, and the requeue's
section, which goes forward only and is at most 41 (scheduler/
runqueue2_bound.lean's count), so 47 against the 53 a CPU's tenure
costs those behind it (`CORE`). Every constant of whole3_live then
stands with `n + m` for `n`: an agent is one more party at a lock.

* `Whole3Q.schedule_bounded`: from the drain's exchange to the return,
  at most `SCHED_MAX (n + m)` steps of the CPUs and agents waited on.
* `Whole3Q.tenure_bounded`: a CPU's ticket is released within
  `(n + m + 1) * CORE` of them.
* `Whole3Q.schedule_fair`: where every CPU and every agent moves in
  every `F` steps, `schedule` returns within `F * SCHED_MAX (n + m)`
  steps of all of them.
* `Whole3Q.behind_agent`: behind an agent's ticket a CPU waits on no
  CPU, which is why the agents are among those waited on.

How. The loop's half of a joined state is a `Sys n` and the agents a
function beside it, and a step of the program changes the first only:
so whole3_live's statements about a step of the program are restated
with the agents as a parameter (`s`, `ag`), the queue invariant
`JQF s Q (srcOf ag)` where it was `JQ s Q`, and their proofs are that
module's (generated from its text; what does not mention the lock
waits is used as it stands). What is new is an agent's step
(`AStep`): by a check of the requeue's text it takes a ticket, serves
one, or does neither and then keeps its place, moving toward its
release if its ticket is the one being served (`ark`); it writes no
link of a wake list and no CPU's record, so of a CPU's ranking it can
change only the wait at a lock (`lockPart_agent`, `mu_agent`).

model/Actors.lean is model/Progress.lean and model/Pace.lean over any
transition system, which this one needs: a step is a CPU's or an
agent's (`jstep`), and `JReach` is its reachability (`jreach_iff`).

scheduler/whole3_rq_sim.py checks the ranking after every step of its
runs, with the agents counted and (`--cpus`) without, where it fails
at the first CPU behind a requeue's ticket; it was run first.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- The listing is 249 instructions: a simp that walks it to a pc needs more than the default depth.
set_option maxRecDepth 2000

namespace Scheduler.Whole3Q
open Model Scheduler.Whole3

variable {n m : Nat} {s : Sys n} {ag : Fin m → Cpu}

instance (c : Cpu) : Decidable (RunQueue2.holding c) := by unfold RunQueue2.holding; infer_instance
instance (c : Cpu) : Decidable (RunQueue2.inCrit c) := by unfold RunQueue2.inCrit; infer_instance

/-! ## An agent's tenure -/

/-- Steps for a spinning agent whose ticket is being served to leave
the spin (pcs 14 to 18 of scheduler/runqueue2.lean's listing). -/
def anotice (c : Cpu) : Nat :=
  if c.pc = 14 then 2
  else if c.pc = 15 then (if c.l "sv" = c.l "tk" then 1 else 5)
  else if c.pc = 16 then 4
  else if c.pc = 17 then 3
  else (if c.l "sv" = c.l "tk" then 2 else 6)

/-- Steps left in an agent's tenure once its ticket is being served:
the requeue's section goes forward only, to the release at 59 at the
latest. -/
def ark (c : Cpu) : Nat := if RunQueue2.inCrit c then 60 - c.pc else anotice c + 41

theorem anotice_le (c : Cpu) : anotice c ≤ 6 ∧ 0 < anotice c := by
  unfold anotice; (repeat' split) <;> omega

theorem ark_le {c : Cpu} (h : c.pc ≤ 62) : ark c ≤ CORE := by
  unfold ark CORE
  split
  · rename_i hc; unfold RunQueue2.inCrit at hc; omega
  · have := (anotice_le c).1; omega

theorem ark_pos {c : Cpu} (h : c.pc ≤ 62) : 0 < ark c := by
  unfold ark
  split
  · rename_i hc; unfold RunQueue2.inCrit at hc; omega
  · omega

/-- What agent `c` costs a CPU waiting with ticket `tk` at lock `q`
whose owner word reads `o`: whole3_live's `costAhead`, of an agent. -/
def acost (o q tk : Nat) (c : Cpu) : Nat :=
  if RunQueue2.holding c ∧ c.l "q" = q ∧ c.l "tk" < tk then (if c.l "tk" = o then ark c else CORE)
  else 0

theorem acost_le (o q tk : Nat) {c : Cpu} (h : c.pc ≤ 62) : acost o q tk c ≤ CORE := by
  unfold acost
  split
  · split
    · exact ark_le h
    · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem acost_nh {c : Cpu} (h : ¬ RunQueue2.holding c) (o q tk : Nat) : acost o q tk c = 0 := by
  simp [acost, h]

/-! ## Every ticket has a holder, a CPU or an agent -/

/-- The ticket being served and every ticket taken after it are held. -/
def Tickets (ag : Fin m → Cpu) (s : Sys n) : Prop :=
  ∀ q t, s.g "lk_owner" q ≤ t → t < s.g "lk_next" q →
    (∃ c, holding (s.cpu c) ∧ lq (s.cpu c) = q ∧ ltk (s.cpu c) = t) ∨
    (∃ j, RunQueue2.holding (ag j) ∧ (ag j).l "q" = q ∧ (ag j).l "tk" = t)
/-- Every step takes a ticket, serves one, or does neither. -/
theorem lock_cases {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag)) (k : Fin n) (v : Nat) :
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

theorem tickets_step {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag)) (hT : Tickets ag s) (k : Fin n)
    (v : Nat) : Tickets ag (step prog s k v) := by
  have hother : ∀ c, c ≠ k → (step prog s k v).cpu c = s.cpu c :=
    fun c hc => step_cpu_other prog s k c v hc
  rcases lock_cases hJ k v with hS | hTk | hSv
  · intro q t ho hn
    rw [hS.own] at ho; rw [hS.nxt] at hn
    rcases hT q t ho hn with ⟨c, hc, hq, ht⟩ | hag
    · refine Or.inl ?_
      by_cases e : c = k
      · subst e
        obtain ⟨e1, e2, -⟩ := hS.same hc
        exact ⟨c, hS.hold.2 hc, e1.trans hq, e2.trans ht⟩
      · exact ⟨c, by rw [hother c e]; exact ⟨hc, hq, ht⟩⟩
    · exact Or.inr hag
  · intro q t ho hn
    rw [hTk.own] at ho; rw [hTk.nxt] at hn
    by_cases e : q = lq ((step prog s k v).cpu k) ∧ t = s.g "lk_next" q
    · exact Or.inl ⟨k, hTk.h', e.1.symm, by rw [hTk.tk, ← e.1]; exact e.2.symm⟩
    · have hn' : t < s.g "lk_next" q := by
        by_cases e1 : q = lq ((step prog s k v).cpu k)
        · simp only [e1, ↓reduceIte] at hn
          have : t ≠ s.g "lk_next" q := fun e2 => e ⟨e1, e2⟩
          rw [e1] at this
          rw [e1]
          omega
        · simpa [e1] using hn
      rcases hT q t ho hn' with ⟨c, hc, hq, ht⟩ | hag
      · have hne : c ≠ k := fun e' => hTk.nh (e' ▸ hc)
        exact Or.inl ⟨c, by rw [hother c hne]; exact ⟨hc, hq, ht⟩⟩
      · exact Or.inr hag
  · intro q t ho hn
    rw [hSv.own] at ho; rw [hSv.nxt] at hn
    have hk := ((hJ.lock.2.1 k).2.2 hSv.cr)
    by_cases e : q = lq (s.cpu k)
    · simp only [e, ↓reduceIte] at ho
      rcases hT q t (by rw [e]; omega) hn with ⟨c, hc, hq, ht⟩ | hag
      · have hne : c ≠ k := fun e' => by subst e'; omega
        exact Or.inl ⟨c, by rw [hother c hne]; exact ⟨hc, hq, ht⟩⟩
      · exact Or.inr hag
    · simp only [e, ↓reduceIte] at ho
      rcases hT q t ho hn with ⟨c, hc, hq, ht⟩ | hag
      · have hne : c ≠ k := fun e' => by subst e'; exact e hq.symm
        exact Or.inl ⟨c, by rw [hother c hne]; exact ⟨hc, hq, ht⟩⟩
      · exact Or.inr hag

/-! ## What holds of every reachable state -/

/-- The queue's and the list's invariants with their callers'
obligations met, the agents' tickets against the lock words, every
ticket held, and the switch landing at ENTRY. -/
structure Good (ag : Fin m → Cpu) (s : Sys n) (Q : Nat → List Nat) (L : Lists n) : Prop where
  jq : JQF s Q (srcOf ag)
  jw : JW s L
  fq : Fresh s Q
  fw : FreshW s L
  tk : Tickets ag s
  land : ∀ k v, (s.cpu k).pc = 192 → ((step prog s k v).cpu k).pc = 193
  alk : AgLock s.g ag
  rng : ∀ j, 3 ≤ (ag j).pc ∧ (ag j).pc ≤ 62

theorem rk_dec_P {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag)) (k : Fin n) (v : Nat)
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
    · by_cases hw : (s.cpu k).l "pp" < (s.cpu k).l "lw" + 1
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

/-- Every step of a CPU whose ticket is being served, short of the
release, lowers its rank. -/
theorem rkOwner_dec {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag)) (k : Fin n) (v : Nat)
    (hh : holding (s.cpu k)) (ht : ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu k)))
    (hns : (s.cpu k).pc ≠ 60 ∧ (s.cpu k).pc ≠ 109 ∧ (s.cpu k).pc ≠ 158 ∧ (s.cpu k).pc ≠ 235) :
    rkOwner ((step prog s k v).cpu k) < rkOwner (s.cpu k) := by
  unfold holding at hh
  rcases hh with hh | hh | hh | hh
  · exact rk_dec_A k v (by omega) ht
  · exact rk_dec_B k v (by omega) ht
  · exact rk_dec_P hJ k v (by omega) ht
  · exact rk_dec_C k v (by omega) ht

/-- The tenures ahead of `c` at its lock: the CPUs' and the agents'. -/
def wait (ag : Fin m → Cpu) (s : Sys n) (c : Cpu) : Nat :=
  cpuSum s.cpu (costAhead (s.g "lk_owner" (lq c)) (lq c) (ltk c)) +
  cpuSum ag (acost (s.g "lk_owner" (lq c)) (lq c) (ltk c))

theorem wait_le (hr : ∀ j, (ag j).pc ≤ 62) (s : Sys n) (c : Cpu) : wait ag s c ≤ (n + m) * CORE := by
  have h1 : cpuSum s.cpu (costAhead (s.g "lk_owner" (lq c)) (lq c) (ltk c)) ≤ n * CORE :=
    cpuSum_le_mul (fun j => costAhead_le _ _ _ (s.cpu j))
  have h2 : cpuSum ag (acost (s.g "lk_owner" (lq c)) (lq c) (ltk c)) ≤ m * CORE :=
    cpuSum_le_mul (fun j => acost_le _ _ _ (hr j))
  unfold wait
  rw [Nat.add_mul]
  omega

/-- A ticket's tenure for its holder `c`: its own rank once its ticket
is served; until then the section and the spin's exit to come, and the
tenures ahead. -/
def lockPart (ag : Fin m → Cpu) (s : Sys n) (c : Cpu) : Nat :=
  if holding c then
    (if s.g "lk_owner" (lq c) = ltk c then rkOwner c else SEC c + 6 + wait ag s c)
  else 0

theorem lockPart_out {c : Cpu} (h : ¬ holding c) : lockPart ag s c = 0 := by simp [lockPart, h]

theorem lockPart_le (hr : ∀ j, (ag j).pc ≤ 62) (s : Sys n) {c : Cpu} (hn : ¬ inCrit c) :
    lockPart ag s c ≤ SEC c + 6 + (n + m) * CORE := by
  unfold lockPart
  split
  · split
    · have := rkOwner_spin hn; omega
    · have := wait_le hr s c; omega
  · omega

/-- The ranking of `d`'s pass through `schedule`, the agents' tenures
in its waits and `n + m` parties budgeted at each lock ahead. -/
def mu (ag : Fin m → Cpu) (s : Sys n) (d : Fin n) (ℓ : Nat) : Nat :=
  rest (n + m) (s.cpu d) ℓ + pn s.g (s.cpu d) + lockPart ag s (s.cpu d)

/-- A step that neither takes nor serves: its CPU's cost to a waiter
does not grow, and falls if its ticket is the one being served. -/
theorem cost_same {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag)) (k : Fin n) (v : Nat)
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

/-- A ticket being served stays so until its own holder releases. -/
theorem turn_other {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag)) (d k : Fin n) (hkd : k ≠ d) (v : Nat)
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

/-- A step of the program and an agent's cost: its record is as it
was, so the cost can change only with the owner word, and a ticket
that comes to be served costs its rank, no more than a tenure. -/
theorem acost_serve {o q tk : Nat} {c : Cpu} (hr : c.pc ≤ 62)
    (hne : RunQueue2.holding c → c.l "q" = q → c.l "tk" ≠ o) :
    acost (o + 1) q tk c ≤ acost o q tk c := by
  unfold acost
  by_cases ha : RunQueue2.holding c ∧ c.l "q" = q ∧ c.l "tk" < tk
  · have := hne ha.1 ha.2.1
    simp only [ha, and_self, this, ↓reduceIte]
    split
    · exact ark_le hr
    · exact Nat.le_refl _
  · simp only [ha, ↓reduceIte]; exact Nat.le_refl _

/-- The same of a CPU's cost. -/
theorem cost_serve {o q tk : Nat} {c : Cpu} (hne : holding c → lq c = q → ltk c ≠ o) :
    costAhead (o + 1) q tk c ≤ costAhead o q tk c := by
  unfold costAhead
  by_cases ha : holding c ∧ lq c = q ∧ ltk c < tk
  · have := hne ha.1 ha.2.1
    simp only [ha, and_self, this, ↓reduceIte]
    split
    · exact rkOwner_le _
    · exact Nat.le_refl _
  · simp only [ha, ↓reduceIte]; exact Nat.le_refl _

/-- A waiter's queue after another CPU's step: its turn has come, with
a tenure ahead of it just ended; or the tenures ahead did not grow, and
shrank if the CPU that stepped holds the ticket being served. -/
theorem wait_other {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag)) (hrng : ∀ j, (ag j).pc ≤ 62)
    (d k : Fin n) (hkd : k ≠ d) (v : Nat)
    (hh : holding (s.cpu d)) (hne : s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d)) :
    ((step prog s k v).g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d) ∧ 0 < wait ag s (s.cpu d) ∧
      ¬ inCrit (s.cpu d)) ∨
    ((step prog s k v).g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d) ∧
      wait ag (step prog s k v) (s.cpu d) ≤ wait ag s (s.cpu d) ∧
      ((holding (s.cpu k) ∧ lq (s.cpu k) = lq (s.cpu d) ∧
          ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d))) →
        wait ag (step prog s k v) (s.cpu d) < wait ag s (s.cpu d))) := by
  have hL := hJ.lock
  have hd := (hL.2.1 d).1 hh
  have hother : ∀ j, j ≠ k → (step prog s k v).cpu j = s.cpu j :=
    fun j hj => step_cpu_other prog s k j v hj
  rcases lock_cases hJ k v with hS | hT | hV
  · refine Or.inr ⟨by rw [hS.own]; exact hne, ?_, ?_⟩
    · unfold wait
      rw [hS.own]
      refine Nat.add_le_add_right (cpuSum_mono (fun j => ?_)) _
      by_cases hj : j = k
      · subst hj; exact (cost_same hJ j v hS _ _).1
      · rw [hother j hj]; exact Nat.le_refl _
    · rintro ⟨hk, hq, ho⟩
      unfold wait
      rw [hS.own]
      refine Nat.add_lt_add_right
        (cpuSum_lt (fun j => ?_) k ((cost_same hJ k v hS _ _).2 hk hq ho (by omega))) _
      by_cases hj : j = k
      · subst hj; exact (cost_same hJ j v hS _ _).1
      · rw [hother j hj]; exact Nat.le_refl _
  · refine Or.inr ⟨by rw [hT.own]; exact hne, ?_, fun h => absurd h.1 hT.nh⟩
    unfold wait
    rw [hT.own]
    refine Nat.add_le_add_right (cpuSum_mono (fun j => ?_)) _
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
      -- no agent holds the ticket `k` is serving
      have hag : ∀ j, acost (s.g "lk_owner" (lq (s.cpu d)) + 1) (lq (s.cpu d)) (ltk (s.cpu d)) (ag j) ≤
          acost (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d)) (ag j) := fun j =>
        acost_serve (hrng j) (fun hj hjq hjt =>
          hJ.fl.1 k hkh ⟨j, hj, hjq.trans hq.symm, hjt.trans hk0.symm⟩)
      by_cases ht' : s.g "lk_owner" (lq (s.cpu d)) + 1 = ltk (s.cpu d)
      · refine Or.inl ⟨hown.trans ht', ?_, fun hc => hne ((hL.2.1 d).2.2 hc).symm⟩
        have := cpuSum_ge s.cpu
          (costAhead (s.g "lk_owner" (lq (s.cpu d))) (lq (s.cpu d)) (ltk (s.cpu d))) k
        rw [kterm] at this
        unfold wait
        omega
      · have X : wait ag (step prog s k v) (s.cpu d) < wait ag s (s.cpu d) := by
          unfold wait
          rw [hown]
          refine Nat.add_lt_add_of_lt_of_le
            (cpuSum_lt (fun j => ?_) k (by rw [cost_nh hV.nh', kterm]; exact hpos))
            (cpuSum_mono hag)
          by_cases hj : j = k
          · subst hj; rw [cost_nh hV.nh']; exact Nat.zero_le _
          · rw [hother j hj]
            exact cost_serve (fun hjh hjq hjt =>
              hL.2.2 j k hj hjh hkh (hjq.trans hq.symm) (hjt.trans hk0.symm))
        exact Or.inr ⟨by rw [hown]; exact ht', Nat.le_of_lt X, fun _ => X⟩
    · have hown : (step prog s k v).g "lk_owner" (lq (s.cpu d)) =
          s.g "lk_owner" (lq (s.cpu d)) := by
        rw [hV.own]; simp only [Ne.symm hq, ↓reduceIte]
      refine Or.inr ⟨by rw [hown]; exact hne, ?_, fun h => absurd h.2.1 hq⟩
      unfold wait
      rw [hown]
      refine Nat.add_le_add_right (cpuSum_mono (fun j => ?_)) _
      by_cases hj : j = k
      · subst hj; rw [cost_nh hV.nh']; exact Nat.zero_le _
      · rw [hother j hj]; exact Nat.le_refl _

theorem lockPart_other_le {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag))
    (hrng : ∀ j, (ag j).pc ≤ 62) (d k : Fin n) (hkd : k ≠ d)
    (v : Nat) : lockPart ag (step prog s k v) (s.cpu d) ≤ lockPart ag s (s.cpu d) := by
  by_cases hh : holding (s.cpu d)
  · by_cases ht : s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d)
    · have ht' := turn_other hJ d k hkd v hh ht
      simp only [lockPart, hh, ht, ht', ↓reduceIte]
      exact Nat.le_refl _
    · rcases wait_other hJ hrng d k hkd v hh ht with ⟨e, hpos, hnc⟩ | ⟨e, hle, -⟩
      · simp only [lockPart, hh, ht, e, ↓reduceIte]
        have := rkOwner_spin hnc
        omega
      · simp only [lockPart, hh, ht, e, ↓reduceIte]
        omega
  · rw [lockPart_out hh, lockPart_out hh]; exact Nat.le_refl _

theorem lockPart_other_lt {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag))
    (hrng : ∀ j, (ag j).pc ≤ 62) (d k : Fin n) (hkd : k ≠ d)
    (v : Nat) (hh : holding (s.cpu d)) (ht : s.g "lk_owner" (lq (s.cpu d)) ≠ ltk (s.cpu d))
    (hk : holding (s.cpu k) ∧ lq (s.cpu k) = lq (s.cpu d) ∧
      ltk (s.cpu k) = s.g "lk_owner" (lq (s.cpu d))) :
    lockPart ag (step prog s k v) (s.cpu d) < lockPart ag s (s.cpu d) := by
  rcases wait_other hJ hrng d k hkd v hh ht with ⟨e, hpos, hnc⟩ | ⟨e, -, hlt⟩
  · simp only [lockPart, hh, ht, e, ↓reduceIte]
    have := rkOwner_spin hnc
    omega
  · have := hlt hk
    simp only [lockPart, hh, ht, e, ↓reduceIte]
    omega

/-- The link `d` waits on: another CPU's step leaves it written if it
was, and its pusher's step writes it. -/
theorem pn_other {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (d k : Fin n) (v : Nat) :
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
theorem mu_other {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (d k : Fin n)
    (hkd : k ≠ d) (v : Nat) :
    mu ag (step prog s k v) d ((Lstep s k L).LD d).length ≤ mu ag s d (L.LD d).length ∧
    (Aw d s k → mu ag (step prog s k v) d ((Lstep s k L).LD d).length < mu ag s d (L.LD d).length) := by
  have hc : (step prog s k v).cpu d = s.cpu d := step_cpu_other prog s k d v (Ne.symm hkd)
  unfold mu
  rw [hc, Lstep_LD_other L (Ne.symm hkd)]
  have h1 := lockPart_other_le hG.jq (fun j => (hG.rng j).2) d k hkd v
  have h2 := (pn_other hG d k v).1
  refine ⟨by omega, fun ha => ?_⟩
  unfold Aw at ha
  split at ha
  · rename_i c1
    have := lockPart_other_lt hG.jq (fun j => (hG.rng j).2) d k hkd v c1.1 c1.2 ha
    omega
  · split at ha
    · rename_i c2
      have := (pn_other hG d k v).2 c2.1 c2.2 ha
      omega
    · exact absurd ha hkd

/-- One step of `d` outside a tenure: it lowers `rest + pn`, or `d` is
waiting on a link and it leaves them as they were. -/
def NStep (m : Nat) (s : Sys n) (d : Fin n) (v ℓ : Nat) : Prop :=
  inSched ((step prog s d v).cpu d).pc →
  LocalInv ((step prog s d v).cpu d) ∧
  (rest (n + m) ((step prog s d v).cpu d) ℓ + pn (step prog s d v).g ((step prog s d v).cpu d) <
      rest (n + m) (s.cpu d) ℓ + pn s.g (s.cpu d) ∨
   (rest (n + m) ((step prog s d v).cpu d) ℓ + pn (step prog s d v).g ((step prog s d v).cpu d) =
      rest (n + m) (s.cpu d) ℓ + pn s.g (s.cpu d) ∧
    (77 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 80) ∧ s.g "wnext" ((s.cpu d).l "wc") = PENDING))

/-- The drain's walk: the test for the end of the chain, the wait on
a link, the home queue's choice. -/
theorem own_N1 (d : Fin n) (v : Nat) {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L)
    (hloc : LocalInv (s.cpu d))
    (hr : 70 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 88) : NStep m s d v (L.LD d).length := by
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
    have hBD : 2 * TB (n + m) ≤ DB * TB (n + m) := Nat.mul_le_mul_right (TB (n + m)) batch_le
    omega
  · by_cases hc : (s.cpu d).l "wc" = 0   -- 76
    · n2_k hp
    · by_cases hb : (s.cpu d).l "wi" < 2
      · by_cases hm : s.g "wnext" ((s.cpu d).l "wc") = 65
        · n2_s hp
          have e := mul_pred (2 - (s.cpu d).l "wi") (TB (n + m)) (by omega)
          have hTB : TB (n + m) = 41 + (n + m) * CORE := rfl
          omega
        · n2_s hp
          have e := mul_pred (2 - (s.cpu d).l "wi") (TB (n + m)) (by omega)
          have hTB : TB (n + m) = 41 + (n + m) * CORE := rfl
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
    (hr : 110 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 129) : NStep m s d v ℓ := by
  unfold NStep
  have hB2 : BATCH = 2 := rfl
  pc_cases (s.cpu d).pc : 110 .. 130 with hp
  · omega
  · n2_k hp   -- 110
  · n2_k hp   -- 111
  · n2_s hp   -- 112
    have e1 : (2 - ((s.cpu d).l "wi" + 1)) * TB (n + m) = (2 - (s.cpu d).l "wi" - 1) * TB (n + m) := by
      rw [Nat.sub_add_eq]
    have e2 : (1 - (s.cpu d).l "wi") * TB (n + m) = (2 - (s.cpu d).l "wi" - 1) * TB (n + m) := by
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
    have := Nat.mul_le_mul_right (RB (n + m)) hl5
    n2_k hp
  · by_cases hc : (s.cpu d).l "rnd" < (s.cpu d).l "lim"   -- 127
    · n2_s hp
      have e := mul_pred ((s.cpu d).l "lim" - (s.cpu d).l "rnd") (RB (n + m)) (by omega)
      have hRB : RB (n + m) = 64 + (n + m) * CORE := rfl
      omega
    · n2_k hp
  · by_cases hc : (s.cpu d).l "next" = 0   -- 128
    · n2_k hp
    · n2_k hp
  · n2_k hp   -- 129
  · omega

/-- From a round's release to the switch. -/
theorem own_N3 (d : Fin n) (v : Nat) (ℓ : Nat) (hloc : LocalInv (s.cpu d))
    (hr : 159 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 191) : NStep m s d v ℓ := by
  unfold NStep
  pc_cases (s.cpu d).pc : 159 .. 192 with hp
  · omega
  · n2_k hp   -- 159
  · n2_k hp   -- 160
  · have e : ((s.cpu d).l "lim" - ((s.cpu d).l "rnd" + 1)) * RB (n + m) =   -- 161
        ((s.cpu d).l "lim" - (s.cpu d).l "rnd" - 1) * RB (n + m) := by rw [Nat.sub_add_eq]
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
    (hr : 193 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 214) : NStep m s d v ℓ := by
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
    (hr : 236 ≤ (s.cpu d).pc ∧ (s.cpu d).pc ≤ 248) : NStep m s d v ℓ := by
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
theorem own_180 {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (d : Fin n) (v ℓ : Nat)
    (hp : (s.cpu d).pc = 192) : NStep m s d v ℓ := by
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
    rest (n + m) ((step prog s d v).cpu d) ℓ + SEC ((step prog s d v).cpu d) + 6 + (n + m) * CORE <
      rest (n + m) (s.cpu d) ℓ := by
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
    rest (n + m) ((step prog s d v).cpu d) ℓ = rest (n + m) (s.cpu d) ℓ := by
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
    rest (n + m) ((step prog s d v).cpu d) ℓ = rest (n + m) (s.cpu d) ℓ := by
  have hl := hloc.2.2 (by omega)
  step_simp hp prog_eq with [progL]
  refine ⟨by simpa [LocalInv] using hl, by simp [pn, hp], by simp [pn], by simp [rest, hp]⟩

/-- A step of a ticket's holder short of the release: once its ticket
is served its rank falls; before that it spins and nothing moves. -/
theorem lockPart_own {Q : Nat → List Nat} (hJ : JQF s Q (srcOf ag)) (d : Fin n) (v : Nat)
    (hS : LockSame s d (step prog s d v)) (hh : holding (s.cpu d)) :
    lockPart ag (step prog s d v) ((step prog s d v).cpu d) ≤ lockPart ag s (s.cpu d) ∧
    (s.g "lk_owner" (lq (s.cpu d)) = ltk (s.cpu d) →
      lockPart ag (step prog s d v) ((step prog s d v).cpu d) < lockPart ag s (s.cpu d)) := by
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
    have hw : wait ag (step prog s d v) ((step prog s d v).cpu d) = wait ag s (s.cpu d) := by
      unfold wait
      rw [hS.own, e1, e2]
      congr 1
      refine cpuSum_congr (fun j => ?_)
      by_cases hj : j = d
      · subst hj; rw [cost_self _ _ _ e2, cost_self _ _ _ rfl]
      · rw [step_cpu_other prog s d j v hj]
    simp only [lockPart, hh, hh', ht, ht', ↓reduceIte, e3, hw]
    exact ⟨Nat.le_refl _, fun h => h.elim⟩

/-- Inside a tenure `rest` stands still: it is what follows the
release. -/
theorem rest_same (d : Fin n) (v ℓ : Nat) (hS : LockSame s d (step prog s d v))
    (hh : holding (s.cpu d)) (hP : inSched (s.cpu d).pc) (h100 : (s.cpu d).pc ≠ 108) :
    rest (n + m) ((step prog s d v).cpu d) ℓ = rest (n + m) (s.cpu d) ℓ ∧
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
    refine ⟨by rw [rest_B (n + m) ℓ (by omega) (by omega), rest_B (n + m) ℓ (by omega) (by omega), hwi],
      pn_out (by omega), pn_out (by omega),
      fun hl => ⟨fun h => by omega, fun h => by omega, fun _ => by rw [hwi]; exact hl.2.2 (by omega)⟩⟩
  · have hr' := hc'.2.1.1 (hsite.trans (hc.2.1.2 hh))
    refine ⟨by rw [rest_P (n + m) ℓ (by omega) (by omega), rest_P (n + m) ℓ (by omega) (by omega), hlim, hrnd],
      pn_out (by omega), pn_out (by omega), fun hl => ⟨fun h => by omega, fun _ => ?_, fun h => by omega⟩⟩
    rw [hlim]; exact hl.2.1 (Or.inr ⟨by omega, by omega⟩)
  · have hr' := hc'.2.2.1 (hsite.trans (hc.2.2.2 hh))
    refine ⟨by rw [rest_C (n + m) ℓ (by omega) (by omega), rest_C (n + m) ℓ (by omega) (by omega)],
      pn_out (by omega), pn_out (by omega),
      fun _ => ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩⟩

theorem mu_own {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (d : Fin n) (v : Nat)
    (hloc : LocalInv (s.cpu d)) (hP : inSched (s.cpu d).pc)
    (hP' : inSched ((step prog s d v).cpu d).pc) :
    LocalInv ((step prog s d v).cpu d) ∧
    mu ag (step prog s d v) d ((Lstep s d L).LD d).length ≤ mu ag s d (L.LD d).length ∧
    (Aw d s d → mu ag (step prog s d v) d ((Lstep s d L).LD d).length < mu ag s d (L.LD d).length) := by
  have hmu : ∀ ℓ, mu ag (step prog s d v) d ℓ = mu ag (step prog s d v) d (L.LD d).length := fun _ => rfl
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
      · obtain ⟨hl', hp0, hp1, hr⟩ := own_100 (s := s) (m := m) d v (L.LD d).length hloc h100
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
        have hN : NStep m s d v (L.LD d).length := by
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
    obtain ⟨hl', hnc, hp0, hp1, hlt⟩ := own_take (s := s) (m := m) d v (L.LD d).length hloc hp
    have := lockPart_le (fun j => (hG.rng j).2) (step prog s d v) hnc
    unfold mu
    rw [hp0, hp1, lockPart_out hT.nh]
    exact ⟨hl', by omega, fun _ => by omega⟩
  · have hp : (s.cpu d).pc = 109 ∨ (s.cpu d).pc = 158 ∨ (s.cpu d).pc = 235 := by
      rcases hV.pcs with h | h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    obtain ⟨hl', hrk, hp0, hp1, hr⟩ := own_serve (s := s) (m := m) d v (L.LD d).length hloc hp
    have ht := (hG.jq.lock.2.1 d).2.2 hV.cr
    have hlp : lockPart ag s (s.cpu d) = 1 := by
      simp only [lockPart, holding_of_inCrit hV.cr, ht, ↓reduceIte]
      exact hrk
    unfold mu
    rw [hr, hp0, hp1, lockPart_out hV.nh', hlp]
    exact ⟨hl', by omega, fun _ => by omega⟩

/-! ## An agent's step

By a check of the requeue's text (pcs 3 to 61 of scheduler/
runqueue2.lean's listing, the three no branch reaches aside): but for
the fetch-and-add that takes a ticket (13) and the three that serve
one (21, 28, 59), an instruction writes no lock word and no wake
list's link, keeps the agent on its side of a tenure, inside one
assigns neither the queue's index nor the ticket, and inside the
section goes forward. -/

/-- An agent holds a ticket at this pc of the requeue. -/
def aholdB (p : Nat) : Bool :=
  (decide (14 ≤ p) && decide (p ≤ 21)) || (decide (26 ≤ p) && decide (p ≤ 28)) ||
  (decide (33 ≤ p) && decide (p ≤ 59))

/-- It is inside the section. -/
def acritB (p : Nat) : Bool :=
  (decide (19 ≤ p) && decide (p ≤ 21)) || (decide (26 ≤ p) && decide (p ≤ 28)) ||
  (decide (33 ≤ p) && decide (p ≤ 59))

theorem aholdB_iff {c : Cpu} (h : c.pc ≤ 62) : aholdB c.pc = true ↔ RunQueue2.holding c := by
  simp only [aholdB, RunQueue2.holding, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have := h
  omega

theorem acritB_iff {c : Cpu} (h : c.pc ≤ 62) : acritB c.pc = true ↔ RunQueue2.inCrit c := by
  simp only [acritB, RunQueue2.inCrit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have := h
  omega

def chkAg (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (match ins.wref? with
   | some r => r.name != "lk_owner" && r.name != "lk_next" && r.name != "wnext" && r.name != "qhead"
   | none => true) &&
  (ins.succs p).all (fun p' => (aholdB p' == aholdB p) && decide (p' ≤ 62)) &&
  (!aholdB p || (ins.def? != some "q" && ins.def? != some "tk")) &&
  (!acritB p || (ins.succs p).all (fun p' => acritB p' && decide (p < p')))

/-- The requeue's pcs but the four at the lock words, the two that
store a head (38, 51) and the three no branch reaches. -/
def agPcs : List Nat :=
  (List.range 62).filter fun p => decide (3 ≤ p) && p != 10 && p != 13 && p != 21 && p != 25 &&
    p != 28 && p != 32 && p != 38 && p != 51 && p != 59

def agCheck : Bool :=
  agPcs.all fun p => match RunQueue2.prog[p]? with
    | some i => chkAg p i
    | none => false

set_option maxRecDepth 100000 in
theorem ag_check : agCheck = true := by decide +kernel

theorem ag_mem {p : Nat} (hp : p ∈ agPcs) :
    ∃ ins, RunQueue2.prog[p]? = some ins ∧ chkAg p ins = true := by
  have := List.all_eq_true.1 ag_check p hp
  cases hi : RunQueue2.prog[p]? with
  | none => rw [hi] at this; simp at this
  | some i => rw [hi] at this; exact ⟨i, rfl, this⟩

set_option maxRecDepth 100000 in
theorem ag_cover : ∀ p, p < 62 → 3 ≤ p →
    p ∈ agPcs ∨ p = 10 ∨ p = 13 ∨ p = 21 ∨ p = 25 ∨ p = 28 ∨ p = 32 ∨ p = 38 ∨ p = 51 ∨ p = 59 := by
  decide +kernel

variable {x y : Joint n m} {a : Sys n} {Q : Nat → List Nat} {L : Lists n}

/-- An agent's step that neither takes nor serves: it keeps its place,
and moves toward its release if its ticket is the one being served. -/
structure ASame (x : Joint n m) (j : Fin m) (y : Joint n m) : Prop where
  own : ∀ q, y.p.g "lk_owner" q = x.p.g "lk_owner" q
  nxt : ∀ q, y.p.g "lk_next" q = x.p.g "lk_next" q
  hold : RunQueue2.holding (y.ag j) ↔ RunQueue2.holding (x.ag j)
  same : RunQueue2.holding (x.ag j) →
    (y.ag j).l "q" = (x.ag j).l "q" ∧ (y.ag j).l "tk" = (x.ag j).l "tk"
  dec : RunQueue2.holding (x.ag j) → (x.ag j).l "tk" = x.p.g "lk_owner" ((x.ag j).l "q") →
    ark (y.ag j) < ark (x.ag j)

/-- An agent's step that takes a ticket. -/
structure ATake (x : Joint n m) (j : Fin m) (y : Joint n m) : Prop where
  nh : ¬ RunQueue2.holding (x.ag j)
  h' : RunQueue2.holding (y.ag j)
  tk : (y.ag j).l "tk" = x.p.g "lk_next" ((y.ag j).l "q")
  own : ∀ q, y.p.g "lk_owner" q = x.p.g "lk_owner" q
  nxt : ∀ q, y.p.g "lk_next" q =
    if q = (y.ag j).l "q" then x.p.g "lk_next" q + 1 else x.p.g "lk_next" q

/-- An agent's step that serves the next ticket. -/
structure AServe (x : Joint n m) (j : Fin m) (y : Joint n m) : Prop where
  cr : RunQueue2.inCrit (x.ag j)
  nh' : ¬ RunQueue2.holding (y.ag j)
  own : ∀ q, y.p.g "lk_owner" q =
    if q = (x.ag j).l "q" then x.p.g "lk_owner" q + 1 else x.p.g "lk_owner" q
  nxt : ∀ q, y.p.g "lk_next" q = x.p.g "lk_next" q

/-- What an agent's step leaves alone, and what it does at the locks. -/
structure AStep (x : Joint n m) (j : Fin m) (y : Joint n m) : Prop where
  cpu : y.p.cpu = x.p.cpu
  ctx : y.p.ctx = x.p.ctx
  oth : ∀ j', j' ≠ j → y.ag j' = x.ag j'
  wn : ∀ τ, y.p.g "wnext" τ = x.p.g "wnext" τ
  /-- A head is written only inside the section of its queue. -/
  qh : ∀ i, y.p.g "qhead" i = x.p.g "qhead" i ∨
    (RunQueue2.inCrit (x.ag j) ∧ ∃ p', p' < 4 ∧ i = (x.ag j).l "q" * 4 + p')
  lock : ASame x j y ∨ ATake x j y ∨ AServe x j y

/-- A spinning agent whose ticket is being served is on its way out of
the spin. -/
theorem aspin_dec (j : Fin m) (v : Nat)
    (hr : 14 ≤ (x.ag j).pc ∧ (x.ag j).pc ≤ 18)
    (ht : (x.ag j).l "tk" = x.p.g "lk_owner" ((x.ag j).l "q")) :
    ark ((astep x j v).ag j) < ark (x.ag j) := by
  have hn : ¬ RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hpc : (x.ag j).pc = 14 ∨ (x.ag j).pc = 15 ∨ (x.ag j).pc = 16 ∨ (x.ag j).pc = 17 ∨
      (x.ag j).pc = 18 := by omega
  rcases hpc with hp | hp | hp | hp | hp
  · have hp' : (x.sa.cpu j).pc = 14 := hp
    have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 15, l := upd (x.ag j).l "sv" (x.p.g "lk_owner" ((x.ag j).l "q")) } } := by
      step_simp hp' <;> rfl
    rw [astep_of e]
    simp [ark, anotice, RunQueue2.inCrit, hp, upd_apply, ht]
  · have hp' : (x.sa.cpu j).pc = 15 := hp
    by_cases hc : (x.ag j).l "sv" = (x.ag j).l "tk"
    · have e : step RunQueue2.prog x.sa j v =
          { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 19 } } := by
        have hc' : (x.sa.cpu j).l "sv" = (x.sa.cpu j).l "tk" := hc
        step_simp hp' <;> simp [hc'] <;> rfl
      rw [astep_of e]
      simp [ark, anotice, RunQueue2.inCrit, hp, upd_apply, hc]
    · have e : step RunQueue2.prog x.sa j v =
          { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 16 } } := by
        have hc' : ¬ (x.sa.cpu j).l "sv" = (x.sa.cpu j).l "tk" := hc
        step_simp hp' <;> simp [hc'] <;> rfl
      rw [astep_of e]
      simp [ark, anotice, RunQueue2.inCrit, hp, upd_apply, hc]
  · have hp' : (x.sa.cpu j).pc = 16 := hp
    have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 17 } } := by
      step_simp hp' <;> rfl
    rw [astep_of e]
    simp [ark, anotice, RunQueue2.inCrit, hp, upd_apply]
  · have hp' : (x.sa.cpu j).pc = 17 := hp
    have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 18, l := upd (x.ag j).l "sv" (x.p.g "lk_owner" ((x.ag j).l "q")) } } := by
      step_simp hp' <;> rfl
    rw [astep_of e]
    simp [ark, anotice, RunQueue2.inCrit, hp, upd_apply, ht]
  · have hp' : (x.sa.cpu j).pc = 18 := hp
    have e : step RunQueue2.prog x.sa j v =
        { x.sa with cpu := upd x.sa.cpu j { x.ag j with pc := 15 } } := by
      step_simp hp' <;> rfl
    rw [astep_of e]
    by_cases hc : (x.ag j).l "sv" = (x.ag j).l "tk"
    · simp [ark, anotice, RunQueue2.inCrit, hp, upd_apply, hc]
    · simp [ark, anotice, RunQueue2.inCrit, hp, upd_apply, hc]

/-- An instruction the check passes neither takes nor serves. -/
theorem astep_tbl (h : QI x a Q L) (j : Fin m) (v : Nat) (hm : (x.ag j).pc ∈ agPcs) :
    AStep x j (astep x j v) := by
  obtain ⟨ins, hins, hchk⟩ := ag_mem hm
  have hins' : RunQueue2.prog[(x.sa.cpu j).pc]? = some ins := hins
  simp only [chkAg, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hpl, hw⟩, hsucc⟩, hdef⟩, hfwd⟩ := hchk
  have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by
    rw [e] at hpl; simp [Instr.plain] at hpl
  have hr := (h.rng j).2
  have hg : ∀ w, (w = "lk_owner" ∨ w = "lk_next" ∨ w = "wnext" ∨ w = "qhead") → ∀ q,
      (step RunQueue2.prog x.sa j v).g w q = x.p.g w q := by
    intro w hw' q
    refine step_g_frame RunQueue2.prog x.sa j v hins' (fun r hr' hrx => ?_)
    rw [hr'] at hw
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
    rcases hw' with e | e | e | e
    · exact hw.1.1.1 (by rw [← hrx.1, e])
    · exact hw.1.1.2 (by rw [← hrx.1, e])
    · exact hw.1.2 (by rw [← hrx.1, e])
    · exact hw.2 (by rw [← hrx.1, e])
  have hpc : ((step RunQueue2.prog x.sa j v).cpu j).pc ∈ ins.succs (x.ag j).pc :=
    step_pc_succs (v := v) hins' hpl
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsucc
  obtain ⟨hside, hr'⟩ := hsucc _ hpc
  have hr'' : ((astep x j v).ag j).pc ≤ 62 := hr'
  refine ⟨rfl, rfl, fun j' hj' => step_cpu_other RunQueue2.prog x.sa j j' v hj',
    hg _ (Or.inr (Or.inr (Or.inl rfl))), fun i => Or.inl (hg _ (Or.inr (Or.inr (Or.inr rfl))) i),
    Or.inl ⟨hg _ (Or.inl rfl), hg _ (Or.inr (Or.inl rfl)), ?_, ?_, ?_⟩⟩
  · rw [← aholdB_iff hr, ← aholdB_iff hr'']; exact Eq.to_iff (congrArg (· = true) hside)
  · intro hh
    have hb := (aholdB_iff hr).2 hh
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hdef
    exact ⟨step_keeps_local RunQueue2.prog x.sa j v hins' hsw hdef.1,
      step_keeps_local RunQueue2.prog x.sa j v hins' hsw hdef.2⟩
  · intro hh ht
    by_cases hc : RunQueue2.inCrit (x.ag j)
    · have hb := (acritB_iff hr).2 hc
      simp only [hb, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hfwd
      obtain ⟨hc1, hlt⟩ := hfwd _ hpc
      have hc' : RunQueue2.inCrit ((astep x j v).ag j) := (acritB_iff hr'').1 hc1
      have hlt' : (x.ag j).pc < ((astep x j v).ag j).pc := hlt
      have h59 : ((astep x j v).ag j).pc ≤ 59 := by unfold RunQueue2.inCrit at hc'; omega
      simp only [ark, hc, hc', ↓reduceIte]
      omega
    · exact aspin_dec j v (by unfold RunQueue2.holding at hh; unfold RunQueue2.inCrit at hc; omega) ht

/-- The two stores of a head: no lock word, no link of a wake list. -/
theorem astep_head (h : QI x a Q L) (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 38 ∨ (x.ag j).pc = 51) : AStep x j (astep x j v) := by
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have hK := h.ag j
  have hidx : ∃ p', p' < 4 ∧ (x.ag j).l "i" = (x.ag j).l "q" * 4 + p' := by
    rcases hp with hp | hp
    · obtain ⟨e1, e2⟩ := hK.iRm (by omega)
      exact ⟨_, e2, e1⟩
    · exact ⟨_, hK.pRq (by omega), hK.iIns (by omega)⟩
  have hqh : ∀ (w : Nat) (i : Nat), (x.p.g.set "qhead" ((x.ag j).l "i") w) "qhead" i = x.p.g "qhead" i ∨
      (RunQueue2.inCrit (x.ag j) ∧ ∃ p', p' < 4 ∧ i = (x.ag j).l "q" * 4 + p') := fun w i => by
    by_cases hi : i = (x.ag j).l "i"
    · obtain ⟨p', h1, h2⟩ := hidx
      exact Or.inr ⟨hcr, p', h1, hi.trans h2⟩
    · exact Or.inl (by simp [Store.set_def, hi])
  rcases hp with hp | hp
  · have hp' : (x.sa.cpu j).pc = 38 := hp
    have e : step RunQueue2.prog x.sa j v =
        { x.sa with g := x.p.g.set "qhead" ((x.ag j).l "i") ((x.ag j).l "nx"), cpu := upd x.sa.cpu j { x.ag j with pc := 39 } } := by
      step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
    rw [astep_of' e]
    refine ⟨rfl, rfl, fun j' hj' => upd_ne _ _ _ _ hj', fun τ => by simp [Store.set_def], hqh _,
      Or.inl ⟨fun q => by simp [Store.set_def], fun q => by simp [Store.set_def], ?_, ?_, ?_⟩⟩
    · simp [RunQueue2.holding, hp, upd_apply]
    · intro _; simp [upd_apply]
    · intro _ _; simp [ark, RunQueue2.inCrit, hp, upd_apply]
  · have hp' : (x.sa.cpu j).pc = 51 := hp
    have e : step RunQueue2.prog x.sa j v =
        { x.sa with g := x.p.g.set "qhead" ((x.ag j).l "i") ((x.ag j).l "t"), cpu := upd x.sa.cpu j { x.ag j with pc := 52 } } := by
      step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
    rw [astep_of' e]
    refine ⟨rfl, rfl, fun j' hj' => upd_ne _ _ _ _ hj', fun τ => by simp [Store.set_def], hqh _,
      Or.inl ⟨fun q => by simp [Store.set_def], fun q => by simp [Store.set_def], ?_, ?_, ?_⟩⟩
    · simp [RunQueue2.holding, hp, upd_apply]
    · intro _; simp [upd_apply]
    · intro _ _; simp [ark, RunQueue2.inCrit, hp, upd_apply]

/-- The fetch-and-add that takes a ticket. -/
theorem astep_take (j : Fin m) (v : Nat) (hp : (x.ag j).pc = 13) : AStep x j (astep x j v) := by
  have hp' : (x.sa.cpu j).pc = 13 := hp
  have e : step RunQueue2.prog x.sa j v =
      { x.sa with g := gT x.p.g ((x.ag j).l "q"), cpu := upd x.sa.cpu j { x.ag j with pc := 14, l := upd (x.ag j).l "tk" (x.p.g "lk_next" ((x.ag j).l "q")) } } := by
    step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩
  rw [astep_of' e]
  refine ⟨rfl, rfl, fun j' hj' => upd_ne _ _ _ _ hj', fun τ => by simp [gT, Store.set_def],
    fun i => Or.inl (by simp [gT, Store.set_def]),
    Or.inr (Or.inl ⟨by simp [RunQueue2.holding, hp], by simp [RunQueue2.holding, upd_apply],
      by simp [upd_apply], fun q => by simp [gT, Store.set_def], fun q => ?_⟩)⟩
  simp only [upd_same, upd_apply, gT, Store.set_def]
  by_cases hq : q = (x.ag j).l "q" <;> simp [hq]

/-- The three that serve the next. -/
theorem astep_serve (j : Fin m) (v : Nat)
    (hp : (x.ag j).pc = 21 ∨ (x.ag j).pc = 28 ∨ (x.ag j).pc = 59) : AStep x j (astep x j v) := by
  have hcr : RunQueue2.inCrit (x.ag j) := by unfold RunQueue2.inCrit; omega
  have key : ∀ pc', (pc' = 22 ∨ pc' = 29 ∨ pc' = 60) →
      step RunQueue2.prog x.sa j v =
        { x.sa with g := gS x.p.g ((x.ag j).l "q"), cpu := upd x.sa.cpu j { x.ag j with pc := pc', l := upd (x.ag j).l "_" (x.p.g "lk_owner" ((x.ag j).l "q")) } } →
      AStep x j (astep x j v) := by
    intro pc' hpc' e
    rw [astep_of' e]
    refine ⟨rfl, rfl, fun j' hj' => upd_ne _ _ _ _ hj', fun τ => by simp [gS, Store.set_def],
      fun i => Or.inl (by simp [gS, Store.set_def]),
      Or.inr (Or.inr ⟨hcr, ?_, fun q => ?_, fun q => by simp [gS, Store.set_def]⟩)⟩
    · simp only [upd_same, RunQueue2.holding]; omega
    · simp only [gS, Store.set_def]
      by_cases hq : q = (x.ag j).l "q" <;> simp [hq]
  rcases hp with hp | hp | hp
  · have hp' : (x.sa.cpu j).pc = 21 := hp
    exact key 22 (Or.inl rfl) (by step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩)
  · have hp' : (x.sa.cpu j).pc = 28 := hp
    exact key 29 (Or.inr (Or.inl rfl)) (by step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩)
  · have hp' : (x.sa.cpu j).pc = 59 := hp
    exact key 60 (Or.inr (Or.inr rfl)) (by step_simp hp' <;> first | rfl | exact ⟨rfl, rfl⟩)

/-! ## The joined system's steps -/

/-- Who steps: a CPU of the loop, or an agent. -/
abbrev Actor (n m : Nat) := Fin n ⊕ Fin m

/-- A step of the joined system, as a function: a CPU's instruction;
an agent's instruction, or its next call if it has returned. -/
def jstep (x : Joint n m) : Actor n m → Nat → Joint n m
  | .inl k, v => { x with p := step prog x.p k v }
  | .inr j, v => if (x.ag j).pc = 62 then acall x j else astep x j v

/-- `JReach` is this function's reachability. -/
theorem jreach_iff {x : Joint n m} : JReach x ↔ Actors.Reach jstep (jinit n m) x := by
  constructor
  · intro h
    induction h with
    | init => exact .refl
    | step _ hs ih =>
      cases hs with
      | prog k v => exact ih.next (.inl k) v
      | agent j v hne =>
        rename_i x0 _
        have e : jstep x0 (.inr j) v = astep x0 j v := by simp only [jstep, hne, ↓reduceIte]
        exact e ▸ ih.next (.inr j) v
      | call j hp =>
        rename_i x0 _
        have e : jstep x0 (.inr j) 0 = acall x0 j := by simp only [jstep, hp, ↓reduceIte]
        exact e ▸ ih.next (.inr j) 0
  · intro h
    induction h with
    | refl => exact .init
    | @next x b v _ ih =>
      cases b with
      | inl k => exact ih.step (.prog k v)
      | inr j =>
        by_cases hp : (x.ag j).pc = 62
        · have e : jstep x (.inr j) v = acall x j := by simp only [jstep, hp, ↓reduceIte]
          rw [e]; exact ih.step (.call j hp)
        · have e : jstep x (.inr j) v = astep x j v := by simp only [jstep, hp, ↓reduceIte]
          rw [e]; exact ih.step (.agent j v hp)

/-- **What an agent's step does**, whichever it is. -/
theorem agent_step (h : QI x a Q L) (j : Fin m) (v : Nat) : AStep x j (jstep x (.inr j) v) := by
  by_cases hp : (x.ag j).pc = 62
  · have e : jstep x (.inr j) v = acall x j := by simp only [jstep, hp, ↓reduceIte]
    rw [e]
    have hnh : ¬ RunQueue2.holding (x.ag j) := by unfold RunQueue2.holding; omega
    refine ⟨rfl, rfl, fun j' hj' => upd_ne _ _ _ _ hj', fun _ => rfl, fun _ => Or.inl rfl,
      Or.inl ⟨fun _ => rfl, fun _ => rfl, ?_, fun hh => absurd hh hnh, fun hh => absurd hh hnh⟩⟩
    simp [acall, RunQueue2.holding, hp, upd_apply]
  · have e : jstep x (.inr j) v = astep x j v := by simp only [jstep, hp, ↓reduceIte]
    rw [e]
    have hr := h.rng j
    have hd := (h.ag j).dead
    rcases ag_cover _ (by omega) hr.1 with hm | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact astep_tbl h j v hm
    · omega
    · exact astep_take j v h1
    · exact astep_serve j v (Or.inl h1)
    · omega
    · exact astep_serve j v (Or.inr (Or.inl h1))
    · omega
    · exact astep_head h j v (Or.inl h1)
    · exact astep_head h j v (Or.inr h1)
    · exact astep_serve j v (Or.inr (Or.inr h1))

/-! ## An agent's step and a CPU's wait -/

theorem acost_same {j : Fin m} (hS : ASame x j y) (q tk : Nat) :
    acost (x.p.g "lk_owner" q) q tk (y.ag j) ≤ acost (x.p.g "lk_owner" q) q tk (x.ag j) ∧
    (RunQueue2.holding (x.ag j) → (x.ag j).l "q" = q → (x.ag j).l "tk" = x.p.g "lk_owner" q →
      (x.ag j).l "tk" < tk →
      acost (x.p.g "lk_owner" q) q tk (y.ag j) < acost (x.p.g "lk_owner" q) q tk (x.ag j)) := by
  by_cases hk : RunQueue2.holding (x.ag j)
  · obtain ⟨e1, e2⟩ := hS.same hk
    have hk' := hS.hold.2 hk
    unfold acost
    rw [e1, e2]
    simp only [hk, hk', true_and]
    by_cases ha : (x.ag j).l "q" = q ∧ (x.ag j).l "tk" < tk
    · simp only [ha, and_self, ↓reduceIte]
      by_cases ho : (x.ag j).l "tk" = x.p.g "lk_owner" q
      · simp only [ho, ↓reduceIte]
        have := hS.dec hk (by rw [ha.1]; exact ho)
        exact ⟨Nat.le_of_lt this, fun _ _ _ _ => this⟩
      · simp only [ho, ↓reduceIte]
        exact ⟨Nat.le_refl _, fun _ _ h3 _ => h3.elim⟩
    · simp only [ha, ↓reduceIte]
      exact ⟨Nat.le_refl _, fun _ h2 _ h4 => absurd ⟨h2, h4⟩ ha⟩
  · have hk' : ¬ RunQueue2.holding (y.ag j) := fun h => hk (hS.hold.1 h)
    rw [acost_nh hk, acost_nh hk']
    exact ⟨Nat.le_refl _, fun h => absurd h hk⟩

/-- An agent holds the ticket being served: no CPU and no other agent
holds it. -/
theorem served_by_agent {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) {j : Fin m}
    (hj : RunQueue2.holding (ag j)) (ht : (ag j).l "tk" = s.g "lk_owner" ((ag j).l "q")) :
    (∀ c, holding (s.cpu c) → lq (s.cpu c) = (ag j).l "q" →
      ltk (s.cpu c) ≠ s.g "lk_owner" ((ag j).l "q")) ∧
    (∀ j', j' ≠ j → RunQueue2.holding (ag j') → (ag j').l "q" = (ag j).l "q" →
      (ag j').l "tk" ≠ s.g "lk_owner" ((ag j).l "q")) :=
  ⟨fun c hc hq e => hG.jq.fl.1 c hc ⟨j, hj, hq.symm, ht.trans e.symm⟩,
   fun j' hne hj' hq e => hG.alk.2 j' j hne hj' hj hq (e.trans ht.symm)⟩

/-- A waiter's queue after an agent's step: its turn has come, a
tenure ahead of it just ended; or the tenures ahead did not grow, and
shrank if the agent holds the ticket being served. -/
theorem wait_agent (hG : Good x.ag x.p Q L) {j : Fin m} (hA : AStep x j y) (d : Fin n)
    (hh : holding (x.p.cpu d)) (ht : x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d)) :
    (y.p.g "lk_owner" (lq (x.p.cpu d)) = ltk (x.p.cpu d) ∧ 0 < wait x.ag x.p (x.p.cpu d)) ∨
    (y.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d) ∧
      wait y.ag y.p (x.p.cpu d) ≤ wait x.ag x.p (x.p.cpu d) ∧
      ((RunQueue2.holding (x.ag j) ∧ (x.ag j).l "q" = lq (x.p.cpu d) ∧
          (x.ag j).l "tk" = x.p.g "lk_owner" (lq (x.p.cpu d))) →
        wait y.ag y.p (x.p.cpu d) < wait x.ag x.p (x.p.cpu d))) := by
  have hL := hG.jq.lock
  have hrng : ∀ j', (x.ag j').pc ≤ 62 := fun j' => (hG.rng j').2
  have hd := (hL.2.1 d).1 hh
  have hw : wait y.ag y.p (x.p.cpu d) =
      cpuSum x.p.cpu (costAhead (y.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d)) (ltk (x.p.cpu d))) +
      cpuSum y.ag (acost (y.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d)) (ltk (x.p.cpu d))) :=
    by unfold wait; rw [hA.cpu]
  have hw0 : wait x.ag x.p (x.p.cpu d) =
      cpuSum x.p.cpu (costAhead (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d)) (ltk (x.p.cpu d))) +
      cpuSum x.ag (acost (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d)) (ltk (x.p.cpu d))) := rfl
  rw [hw, hw0]
  rcases hA.lock with hS | hT | hV
  · -- neither: the owner word stands, the agent's own cost does not grow
    have hle : ∀ j', acost (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
        (ltk (x.p.cpu d)) (y.ag j') ≤ acost (x.p.g "lk_owner" (lq (x.p.cpu d)))
        (lq (x.p.cpu d)) (ltk (x.p.cpu d)) (x.ag j') := fun j' => by
      by_cases hj : j' = j
      · subst hj; exact (acost_same hS _ _).1
      · rw [hA.oth j' hj]; exact Nat.le_refl _
    rw [hS.own]
    refine Or.inr ⟨ht, Nat.add_le_add_left (cpuSum_mono hle) _, fun hk => ?_⟩
    exact Nat.add_lt_add_left
      (cpuSum_lt hle j ((acost_same hS _ _).2 hk.1 hk.2.1 hk.2.2 (by omega))) _
  · -- a ticket taken now is behind `d`'s
    have hle : ∀ j', acost (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
        (ltk (x.p.cpu d)) (y.ag j') ≤ acost (x.p.g "lk_owner" (lq (x.p.cpu d)))
        (lq (x.p.cpu d)) (ltk (x.p.cpu d)) (x.ag j') := fun j' => by
      by_cases hj : j' = j
      · subst hj
        have : ¬ (RunQueue2.holding (y.ag j') ∧ (y.ag j').l "q" = lq (x.p.cpu d) ∧
            (y.ag j').l "tk" < ltk (x.p.cpu d)) := fun ⟨_, e1, e2⟩ => by
          rw [hT.tk, e1] at e2; omega
        simp only [acost, this, ↓reduceIte]; exact Nat.zero_le _
      · rw [hA.oth j' hj]; exact Nat.le_refl _
    rw [hT.own]
    exact Or.inr ⟨ht, Nat.add_le_add_left (cpuSum_mono hle) _, fun hk => absurd hk.1 hT.nh⟩
  · -- the agent serves the next ticket of its queue
    have hjh := ag_holding_of_inCrit hV.cr
    have hjt : (x.ag j).l "tk" = x.p.g "lk_owner" ((x.ag j).l "q") := (hG.alk.1 j).2.2 hV.cr
    obtain ⟨hno1, hno2⟩ := served_by_agent hG hjh hjt
    by_cases hq : (x.ag j).l "q" = lq (x.p.cpu d)
    · have hown : y.p.g "lk_owner" (lq (x.p.cpu d)) = x.p.g "lk_owner" (lq (x.p.cpu d)) + 1 := by
        rw [hV.own]; simp only [hq, ↓reduceIte]
      have hjt' : (x.ag j).l "tk" = x.p.g "lk_owner" (lq (x.p.cpu d)) := by rw [← hq]; exact hjt
      have jterm : acost (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d)) (ltk (x.p.cpu d))
          (x.ag j) = ark (x.ag j) := by
        have : RunQueue2.holding (x.ag j) ∧ (x.ag j).l "q" = lq (x.p.cpu d) ∧
            (x.ag j).l "tk" < ltk (x.p.cpu d) := ⟨hjh, hq, by omega⟩
        unfold acost
        simp only [this, and_self, ↓reduceIte]
        simp only [hjt', ↓reduceIte]
      have hpos := ark_pos (hrng j)
      have hcle : cpuSum x.p.cpu (costAhead (x.p.g "lk_owner" (lq (x.p.cpu d)) + 1)
          (lq (x.p.cpu d)) (ltk (x.p.cpu d))) ≤ cpuSum x.p.cpu
          (costAhead (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d)) (ltk (x.p.cpu d))) :=
        cpuSum_mono (fun c => cost_serve (fun hc hcq => by
          rw [← hq]; exact hno1 c hc (hcq.trans hq.symm)))
      have hale : ∀ j', acost (x.p.g "lk_owner" (lq (x.p.cpu d)) + 1) (lq (x.p.cpu d))
          (ltk (x.p.cpu d)) (y.ag j') ≤ acost (x.p.g "lk_owner" (lq (x.p.cpu d)))
          (lq (x.p.cpu d)) (ltk (x.p.cpu d)) (x.ag j') := fun j' => by
        by_cases hj : j' = j
        · subst hj; rw [acost_nh hV.nh']; exact Nat.zero_le _
        · rw [hA.oth j' hj]
          exact acost_serve (hrng j') (fun hj' hjq => by
            rw [← hq]; exact hno2 j' hj hj' (hjq.trans hq.symm))
      have halt := cpuSum_lt hale j (by rw [acost_nh hV.nh', jterm]; exact hpos)
      rw [hown]
      by_cases ht' : x.p.g "lk_owner" (lq (x.p.cpu d)) + 1 = ltk (x.p.cpu d)
      · refine Or.inl ⟨ht', ?_⟩
        have hge := cpuSum_ge x.ag (acost (x.p.g "lk_owner" (lq (x.p.cpu d)))
          (lq (x.p.cpu d)) (ltk (x.p.cpu d))) j
        rw [jterm] at hge
        omega
      · exact Or.inr ⟨ht', by omega, fun _ => by omega⟩
    · have hown : y.p.g "lk_owner" (lq (x.p.cpu d)) = x.p.g "lk_owner" (lq (x.p.cpu d)) := by
        rw [hV.own]; simp only [Ne.symm hq, ↓reduceIte]
      have hle : ∀ j', acost (x.p.g "lk_owner" (lq (x.p.cpu d))) (lq (x.p.cpu d))
          (ltk (x.p.cpu d)) (y.ag j') ≤ acost (x.p.g "lk_owner" (lq (x.p.cpu d)))
          (lq (x.p.cpu d)) (ltk (x.p.cpu d)) (x.ag j') := fun j' => by
        by_cases hj : j' = j
        · subst hj; rw [acost_nh hV.nh']; exact Nat.zero_le _
        · rw [hA.oth j' hj]; exact Nat.le_refl _
      rw [hown]
      exact Or.inr ⟨ht, Nat.add_le_add_left (cpuSum_mono hle) _, fun hk => absurd hk.2.1 hq⟩

/-- While `d`'s ticket is being served no agent serves at its lock. -/
theorem turn_agent (hG : Good x.ag x.p Q L) {j : Fin m} (hA : AStep x j y) (d : Fin n)
    (hh : holding (x.p.cpu d)) (ht : x.p.g "lk_owner" (lq (x.p.cpu d)) = ltk (x.p.cpu d)) :
    y.p.g "lk_owner" (lq (x.p.cpu d)) = ltk (x.p.cpu d) := by
  rcases hA.lock with hS | hT | hV
  · rw [hS.own]; exact ht
  · rw [hT.own]; exact ht
  · have hne : lq (x.p.cpu d) ≠ (x.ag j).l "q" := fun e => by
      have h1 := (hG.alk.1 j).2.2 hV.cr
      exact hG.jq.fl.1 d hh ⟨j, ag_holding_of_inCrit hV.cr, e.symm, by rw [h1, ← e, ht]⟩
    rw [hV.own]; simp only [hne, ↓reduceIte]; exact ht

/-- **An agent's step and a waiting CPU.** It does not raise the
CPU's wait at its lock, and lowers it if the agent holds the ticket
being served there. -/
theorem lockPart_agent (hG : Good x.ag x.p Q L) {j : Fin m} (hA : AStep x j y) (d : Fin n) :
    lockPart y.ag y.p (x.p.cpu d) ≤ lockPart x.ag x.p (x.p.cpu d) ∧
    (((holding (x.p.cpu d) ∧ x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d)) ∧
        RunQueue2.holding (x.ag j) ∧ (x.ag j).l "q" = lq (x.p.cpu d) ∧
        (x.ag j).l "tk" = x.p.g "lk_owner" (lq (x.p.cpu d))) →
      lockPart y.ag y.p (x.p.cpu d) < lockPart x.ag x.p (x.p.cpu d)) := by
  by_cases hh : holding (x.p.cpu d)
  · by_cases ht : x.p.g "lk_owner" (lq (x.p.cpu d)) = ltk (x.p.cpu d)
    · have ht' := turn_agent hG hA d hh ht
      refine ⟨?_, fun h => absurd ht h.1.2⟩
      simp only [lockPart, hh, ht, ht', ↓reduceIte]
      exact Nat.le_refl _
    · have hnc : ¬ inCrit (x.p.cpu d) := fun hc => ht ((hG.jq.lock.2.1 d).2.2 hc).symm
      have hsp := rkOwner_spin hnc
      rcases wait_agent hG hA d hh ht with ⟨e, hpos⟩ | ⟨e, hle, hlt⟩
      · refine ⟨?_, fun _ => ?_⟩ <;> simp only [lockPart, hh, ht, e, ↓reduceIte] <;> omega
      · refine ⟨?_, fun h => ?_⟩
        · simp only [lockPart, hh, ht, e, ↓reduceIte]; omega
        · have := hlt h.2
          simp only [lockPart, hh, ht, e, ↓reduceIte]; omega
  · rw [lockPart_out hh, lockPart_out hh]
    exact ⟨Nat.le_refl _, fun h => absurd h.1.1 hh⟩

/-- Every ticket still has a holder after an agent's step. -/
theorem tickets_agent (hG : Good x.ag x.p Q L) {j : Fin m} (hA : AStep x j y) :
    Tickets y.ag y.p := by
  have hT := hG.tk
  have hcpu : ∀ {q t}, (∃ c, holding (x.p.cpu c) ∧ lq (x.p.cpu c) = q ∧ ltk (x.p.cpu c) = t) →
      ∃ c, holding (y.p.cpu c) ∧ lq (y.p.cpu c) = q ∧ ltk (y.p.cpu c) = t := fun h => by
    rw [hA.cpu]; exact h
  rcases hA.lock with hS | hTk | hSv
  · intro q t ho hn
    rw [hS.own] at ho; rw [hS.nxt] at hn
    rcases hT q t ho hn with hc | ⟨j', hj', hq, ht⟩
    · exact Or.inl (hcpu hc)
    · refine Or.inr ?_
      by_cases e : j' = j
      · subst e
        obtain ⟨e1, e2⟩ := hS.same hj'
        exact ⟨j', hS.hold.2 hj', e1.trans hq, e2.trans ht⟩
      · exact ⟨j', by rw [hA.oth j' e]; exact ⟨hj', hq, ht⟩⟩
  · intro q t ho hn
    rw [hTk.own] at ho; rw [hTk.nxt] at hn
    by_cases e : q = (y.ag j).l "q" ∧ t = x.p.g "lk_next" q
    · exact Or.inr ⟨j, hTk.h', e.1.symm, by rw [hTk.tk, ← e.1]; exact e.2.symm⟩
    · have hn' : t < x.p.g "lk_next" q := by
        by_cases e1 : q = (y.ag j).l "q"
        · simp only [e1, ↓reduceIte] at hn
          have : t ≠ x.p.g "lk_next" q := fun e2 => e ⟨e1, e2⟩
          rw [e1] at this
          rw [e1]
          omega
        · simpa [e1] using hn
      rcases hT q t ho hn' with hc | ⟨j', hj', hq, ht⟩
      · exact Or.inl (hcpu hc)
      · have hne : j' ≠ j := fun e' => hTk.nh (e' ▸ hj')
        exact Or.inr ⟨j', by rw [hA.oth j' hne]; exact ⟨hj', hq, ht⟩⟩
  · intro q t ho hn
    rw [hSv.own] at ho; rw [hSv.nxt] at hn
    have hk := (hG.alk.1 j).2.2 hSv.cr
    by_cases e : q = (x.ag j).l "q"
    · simp only [e, ↓reduceIte] at ho
      rcases hT q t (by rw [e]; omega) hn with hc | ⟨j', hj', hq, ht⟩
      · exact Or.inl (hcpu hc)
      · have hne : j' ≠ j := fun e' => by subst e'; omega
        exact Or.inr ⟨j', by rw [hA.oth j' hne]; exact ⟨hj', hq, ht⟩⟩
    · simp only [e, ↓reduceIte] at ho
      rcases hT q t ho hn with hc | ⟨j', hj', hq, ht⟩
      · exact Or.inl (hcpu hc)
      · have hne : j' ≠ j := fun e' => by subst e'; exact e hq.symm
        exact Or.inr ⟨j', by rw [hA.oth j' hne]; exact ⟨hj', hq, ht⟩⟩

theorem mu_entry (d : Fin n) (ℓ : Nat) (hp : (s.cpu d).pc = 70) : mu ag s d ℓ = SCHED_MAX (n + m) := by
  unfold mu
  rw [lockPart_out (by simp [holding, hp]), pn_out (by omega)]
  simp [rest, hp, SCHED_MAX]

/-- A drainer going round a link that still reads PENDING stays there. -/
theorem pend_step {Q : Nat → List Nat} {L : Lists n} (hG : Good ag s Q L) (d : Fin n) (v : Nat)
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

/-! ## Every reachable state -/

/-- The thread switched to resumes at ENTRY: loop.lean's fact, read
across the simulation. -/
theorem lands {F : Src} (hn : n ≤ Scheduler.Loop.NCPU) (ha : Reach Scheduler.Loop.prog (init n) a)
    (he : E s a) (hJ : JQF s Q F) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 192) : ((step prog s k v).cpu k).pc = 193 := by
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

theorem good_of (hn : n ≤ Scheduler.Loop.NCPU) (h : QI x a Q L) (hT : Tickets x.ag x.p) :
    Good x.ag x.p Q L := by
  obtain ⟨hI, hB⟩ := Scheduler.Loop.bound_reach hn h.ra
  exact ⟨h.jq, h.jw, freshF_of h.e h.jq h.jw h.j2 h.lqc hI, freshWF_of h.e h.j2 hI hB, hT,
    fun k v hp => lands hn h.ra h.e h.jq k v hp, h.alk, h.rng⟩

/-- A step of the joined system keeps its invariant; an agent's step
leaves the wake lists' witness as it was. -/
theorem qi_jstep (hn : n ≤ Scheduler.Loop.NCPU) (h : QI x a Q L) (b : Actor n m) (v : Nat) :
    ∃ a' Q' L', QI (jstep x b v) a' Q' L' ∧ (∀ j, b = .inr j → L' = L) := by
  cases b with
  | inl k =>
    obtain ⟨a', Q', L', hq'⟩ := h.pstep hn k v
    exact ⟨a', Q', L', hq', fun j e => by cases e⟩
  | inr j =>
    by_cases hp : (x.ag j).pc = 62
    · have e : jstep x (.inr j) v = acall x j := by simp only [jstep, hp, ↓reduceIte]
      rw [e]; exact ⟨a, Q, L, h.acall j hp, fun _ _ => rfl⟩
    · have e : jstep x (.inr j) v = astep x j v := by simp only [jstep, hp, ↓reduceIte]
      rw [e]
      obtain ⟨Q', hq'⟩ := h.astep hn j v hp
      exact ⟨a, Q', L, hq', fun _ _ => rfl⟩

theorem tickets_init : Tickets (jinit n m).ag (jinit n m).p := by
  intro q t ho hn'; simp [jinit, init] at hn'

/-- Every state the joined system reaches has its invariant, and every
ticket a holder. -/
theorem good_reach (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m}
    (h : Actors.Reach jstep (jinit n m) x) : ∃ a Q L, QI x a Q L ∧ Good x.ag x.p Q L := by
  induction h with
  | refl => exact ⟨_, _, _, qi_init, good_of hn qi_init tickets_init⟩
  | @next x b v _ ih =>
    obtain ⟨a, Q, L, hq, hG⟩ := ih
    obtain ⟨a', Q', L', hq', -⟩ := qi_jstep hn hq b v
    refine ⟨a', Q', L', hq', good_of hn hq' ?_⟩
    cases b with
    | inl k => exact tickets_step hq.jq hG.tk k v
    | inr j => exact tickets_agent hG (agent_step hq j v)

/-! ## The ranking, of the joined system -/

/-- Whom CPU `d` is waiting on: a CPU as whole3_live's `Aw` has it, or
the agent that holds the ticket being served while `d` spins behind
it. -/
def AwJ (d : Fin n) (x : Joint n m) : Actor n m → Prop
  | .inl k => Aw d x.p k
  | .inr j => (holding (x.p.cpu d) ∧ x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d)) ∧
      RunQueue2.holding (x.ag j) ∧ (x.ag j).l "q" = lq (x.p.cpu d) ∧
      (x.ag j).l "tk" = x.p.g "lk_owner" (lq (x.p.cpu d))

/-- `d` is in `schedule`: the goal pending is its return. -/
def InSchedJ (d : Fin n) (x : Joint n m) : Prop := inSched (x.p.cpu d).pc

/-- `r` is `d`'s ranking in `x`. -/
def Meas (d : Fin n) (x : Joint n m) (r : Nat) : Prop :=
  ∃ L, JW x.p L ∧ LocalInv (x.p.cpu d) ∧ r = mu x.ag x.p d (L.LD d).length

/-- An agent's step and a CPU's ranking: it is not raised, and it is
lowered if the agent is the one waited on. -/
theorem mu_agent (hG : Good x.ag x.p Q L) {j : Fin m} (hA : AStep x j y) (d : Fin n) (ℓ : Nat) :
    mu y.ag y.p d ℓ ≤ mu x.ag x.p d ℓ ∧ (AwJ d x (.inr j) → mu y.ag y.p d ℓ < mu x.ag x.p d ℓ) := by
  have hc : y.p.cpu d = x.p.cpu d := by rw [hA.cpu]
  have hpn : pn y.p.g (x.p.cpu d) = pn x.p.g (x.p.cpu d) := by simp only [pn, hA.wn]
  obtain ⟨h1, h2⟩ := lockPart_agent hG hA d
  unfold mu
  rw [hc, hpn]
  exact ⟨by omega, fun ha => by have := h2 ha; omega⟩

/-- One step of the joined system and the pass's ranking. -/
theorem meas_step (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (d : Fin n)
    (hr : Actors.Reach jstep (jinit n m) x) (b : Actor n m) (v : Nat) {r : Nat}
    (hP : InSchedJ d x) (hm : Meas d x r) (hP' : InSchedJ d (jstep x b v)) :
    ∃ r', Meas d (jstep x b v) r' ∧ r' ≤ r ∧ (AwJ d x b → r' < r) := by
  obtain ⟨L, hW, hloc, e⟩ := hm
  obtain ⟨a, Q, L0, hq, hG⟩ := good_reach hn hr
  have hL : L0 = L := hG.jw.unique hW
  subst hL
  cases b with
  | inl k =>
    have hW' := JW_step_fn hG.jw hG.fw k v
    by_cases hk : k = d
    · subst hk
      obtain ⟨hl', hle, hlt⟩ := mu_own hG k v hloc hP hP'
      exact ⟨_, ⟨_, hW', hl', rfl⟩, by rw [e]; exact hle, fun ha => by rw [e]; exact hlt ha⟩
    · obtain ⟨hle, hlt⟩ := mu_other hG d k hk v
      have hc := step_cpu_other prog x.p k d v (Ne.symm hk)
      have hloc' : LocalInv ((step prog x.p k v).cpu d) := by rw [hc]; exact hloc
      exact ⟨_, ⟨_, hW', hloc', rfl⟩, by rw [e]; exact hle, fun ha => by rw [e]; exact hlt ha⟩
  | inr j =>
    have hA := agent_step hq j v
    obtain ⟨a', Q', L', hq', hL'⟩ := qi_jstep hn hq (.inr j) v
    have := hL' j rfl
    subst this
    obtain ⟨hle, hlt⟩ := mu_agent hG hA d (L'.LD d).length
    have hc : (jstep x (.inr j) v).p.cpu d = x.p.cpu d := by rw [hA.cpu]
    exact ⟨_, ⟨L', hq'.jw, by rw [hc]; exact hloc, rfl⟩, by rw [e]; exact hle,
      fun ha => by rw [e]; exact hlt ha⟩

/-- The ranking is one: positive in `schedule`, raised by no step of a
CPU or an agent, lowered by every step of whoever is waited on. -/
theorem ranked (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) :
    Actors.PRanked jstep (Actors.Pace.free : Actors.Pace (Joint n m) (Actor n m) Unit) ()
      (jinit n m) (InSchedJ d) (AwJ d) (fun _ => Meas d) where
  pos := by
    intro _ x r _ hP hm
    obtain ⟨L, -, -, e⟩ := hm
    have := rest_pos (n + m) (L.LD d).length hP
    rw [e]; unfold mu; omega
  step := by
    intro _ _ x r b v hr hP hm _ _ hP'
    exact meas_step hn d hr.reach b v hP hm hP'

theorem meas_entry (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {x : Joint n m}
    (hr : Actors.Reach jstep (jinit n m) x) (hp : (x.p.cpu d).pc = 70) :
    Meas d x (SCHED_MAX (n + m)) := by
  obtain ⟨a, Q, L, -, hG⟩ := good_reach hn hr
  exact ⟨L, hG.jw, ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩, (mu_entry d _ hp).symm⟩

/-- **`schedule` is bounded, requeues beside it.** From the drain's
exchange, along any execution of the joined system, those `d` waits on
(itself; the holder of the ticket being served at a lock it spins for,
a CPU or an agent in a requeue; the pusher of a link it reads as
PENDING) take at most `SCHED_MAX (n + m)` steps between them before
`d` has returned. -/
theorem schedule_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {x : Joint n m}
    (hr : JReach x) (hp : (x.p.cpu d).pc = 70) {σ : Actors.Trace (Actor n m)} {c : Nat}
    (ha : Actors.Awaited jstep (InSchedJ d) (AwJ d) x σ c) : c ≤ SCHED_MAX (n + m) :=
  (ranked hn d).bound (Actors.Reach.free (jreach_iff.1 hr)) (meas_entry hn d (jreach_iff.1 hr) hp)
    (Actors.Paced.free jstep x σ) ha

/-! ## A ticket's tenure -/

/-- `d` holds a ticket. -/
def HoldingJ (d : Fin n) (x : Joint n m) : Prop := holding (x.p.cpu d)

theorem ranked_tenure (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) :
    Actors.PRanked jstep (Actors.Pace.free : Actors.Pace (Joint n m) (Actor n m) Unit) ()
      (jinit n m) (HoldingJ d) (AwJ d) (fun _ x r => r = lockPart x.ag x.p (x.p.cpu d)) where
  pos := by
    intro _ x r _ hP hm
    have hP' : holding (x.p.cpu d) := hP
    rw [hm]
    simp only [lockPart, hP', ↓reduceIte]
    split
    · exact rkOwner_pos _
    · omega
  step := by
    intro _ _ x r b v hr hP hm _ _ hP'
    have hh : holding (x.p.cpu d) := hP
    obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hr.reach
    cases b with
    | inl k =>
      by_cases hk : k = d
      · subst hk
        rcases lock_cases hG.jq k v with hS | hT | hV
        · have h := lockPart_own hG.jq k v hS hh
          exact ⟨_, rfl, by rw [hm]; exact h.1,
            fun ha => by rw [hm]; exact h.2 (aw_self_turn hh ha)⟩
        · exact absurd hh hT.nh
        · exact absurd hP' hV.nh'
      · have hc := step_cpu_other prog x.p k d v (Ne.symm hk)
        have hrng : ∀ j, (x.ag j).pc ≤ 62 := fun j => (hG.rng j).2
        refine ⟨_, rfl, ?_, fun ha => ?_⟩
        · rw [hm]
          show lockPart x.ag (step prog x.p k v) ((step prog x.p k v).cpu d) ≤ _
          rw [hc]; exact lockPart_other_le hG.jq hrng d k hk v
        · rw [hm]
          show lockPart x.ag (step prog x.p k v) ((step prog x.p k v).cpu d) < _
          rw [hc]
          have ha' : Aw d x.p k := ha
          unfold Aw at ha'
          split at ha'
          · rename_i c1; exact lockPart_other_lt hG.jq hrng d k hk v c1.1 c1.2 ha'
          · split at ha'
            · rename_i c2
              have := c2.1
              unfold holding at hh
              omega
            · exact absurd ha' hk
    | inr j =>
      have hA := agent_step hq j v
      obtain ⟨h1, h2⟩ := lockPart_agent hG hA d
      have hc : (jstep x (.inr j) v).p.cpu d = x.p.cpu d := by rw [hA.cpu]
      exact ⟨_, rfl, by rw [hm, hc]; exact h1, fun ha => by rw [hm, hc]; exact h2 ha⟩

theorem lockPart_bound (hr : ∀ j, (ag j).pc ≤ 62) (s : Sys n) (c : Cpu) :
    lockPart ag s c ≤ (n + m + 1) * CORE := by
  have h1 := rkOwner_le c
  have h2 := (SEC_bd c).2
  have h3 := wait_le hr s c
  have h4 : (n + m + 1) * CORE = (n + m) * CORE + CORE := Nat.succ_mul (n + m) CORE
  have h5 : CORE = 53 := rfl
  unfold lockPart
  (repeat' split) <;> omega

/-- **A ticket's tenure is bounded, requeues beside it.** From the
fetch-and-add that takes a CPU's ticket to the one that releases it,
those waited on (the holders of the tickets ahead, CPUs and agents,
one after another, then the CPU itself) take at most `(n + m + 1) *
CORE` steps: a section for each CPU and each agent that can be ahead,
and its own. -/
theorem tenure_bounded (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {x : Joint n m}
    (hr : JReach x) {σ : Actors.Trace (Actor n m)} {c : Nat}
    (ha : Actors.Awaited jstep (HoldingJ d) (AwJ d) x σ c) : c ≤ (n + m + 1) * CORE := by
  obtain ⟨a, Q, L, -, hG⟩ := good_reach hn (jreach_iff.1 hr)
  exact Nat.le_trans ((ranked_tenure hn d).bound (Actors.Reach.free (jreach_iff.1 hr)) rfl
    (Actors.Paced.free jstep x σ) ha) (lockPart_bound (fun j => (hG.rng j).2) x.p _)

/-! ## Under a scheduler

Someone is always waited on, a CPU or an agent, and stays so until it
moves: so under a scheduler that gives every CPU and every agent a
step in every `F`, the awaited steps are a bound on all steps. -/

theorem AwJ_agent (d : Fin n) (x : Joint n m) (j : Fin m) :
    AwJ d x (.inr j) = ((holding (x.p.cpu d) ∧ x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d)) ∧
      RunQueue2.holding (x.ag j) ∧ (x.ag j).l "q" = lq (x.p.cpu d) ∧
      (x.ag j).l "tk" = x.p.g "lk_owner" (lq (x.p.cpu d))) := rfl

/-- Whatever `d` is doing: nothing below reads the goal, so this is of
every goal whose awaited actor is `AwJ d`'s. -/
theorem waits_of (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) (P : Joint n m → Prop) :
    Actors.Waits jstep (jinit n m) P (AwJ d) where
  some := by
    intro x hr _
    obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hr
    by_cases c1 : holding (x.p.cpu d) ∧ x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d)
    · have hd := (hG.jq.lock.2.1 d).1 c1.1
      rcases hG.tk (lq (x.p.cpu d)) (x.p.g "lk_owner" (lq (x.p.cpu d))) (Nat.le_refl _)
        (by omega) with ⟨k, hk⟩ | ⟨j, hj⟩
      · exact ⟨.inl k, by show Aw d x.p k; rw [Aw_lock d k c1]; exact hk⟩
      · exact ⟨.inr j, c1, hj⟩
    · by_cases c2 : (77 ≤ (x.p.cpu d).pc ∧ (x.p.cpu d).pc ≤ 80) ∧
          x.p.g "wnext" ((x.p.cpu d).l "wc") = PENDING
      · have hmem := hG.jw.wc_mem d (by omega)
        obtain ⟨b, hb⟩ := (hG.jw.chD d).succ_of_mem hmem
        rcases hb with ⟨hne, -⟩ | ⟨-, k, hk⟩
        · exact absurd c2.2 hne
        · exact ⟨.inl k, by show Aw d x.p k; rw [Aw_pend d k c1 c2]; exact hk.1⟩
      · exact ⟨.inl d, by show Aw d x.p d; rw [Aw_self d d c1 c2]⟩
  stable := by
    intro x w b v hr _ hA hbw _
    obtain ⟨a, Q, L, hq, hG⟩ := good_reach hn hr
    have hL := hG.jq.lock
    by_cases c1 : holding (x.p.cpu d) ∧ x.p.g "lk_owner" (lq (x.p.cpu d)) ≠ ltk (x.p.cpu d)
    · -- `d` spins behind `w`: `w` holds the ticket being served, and only `w` serves it
      have hw : (∃ k, w = .inl k ∧ holding (x.p.cpu k) ∧ lq (x.p.cpu k) = lq (x.p.cpu d) ∧
            ltk (x.p.cpu k) = x.p.g "lk_owner" (lq (x.p.cpu d))) ∨
          (∃ j, w = .inr j ∧ RunQueue2.holding (x.ag j) ∧ (x.ag j).l "q" = lq (x.p.cpu d) ∧
            (x.ag j).l "tk" = x.p.g "lk_owner" (lq (x.p.cpu d))) := by
        cases w with
        | inl k =>
          have hA' : Aw d x.p k := hA
          rw [Aw_lock d k c1] at hA'
          exact Or.inl ⟨k, rfl, hA'⟩
        | inr j => exact Or.inr ⟨j, rfl, hA.2⟩
      -- after the step `d` still spins there, the owner word as it was
      have hgoal : holding ((jstep x b v).p.cpu d) ∧
          lq ((jstep x b v).p.cpu d) = lq (x.p.cpu d) ∧
          ltk ((jstep x b v).p.cpu d) = ltk (x.p.cpu d) ∧
          (jstep x b v).p.g "lk_owner" (lq (x.p.cpu d)) = x.p.g "lk_owner" (lq (x.p.cpu d)) := by
        cases b with
        | inl k' =>
          show holding ((step prog x.p k' v).cpu d) ∧ lq ((step prog x.p k' v).cpu d) = _ ∧
            ltk ((step prog x.p k' v).cpu d) = _ ∧ (step prog x.p k' v).g "lk_owner" _ = _
          by_cases hjd : k' = d
          · subst hjd
            rcases lock_cases hG.jq k' v with hS | hT | hV
            · obtain ⟨e1, e2, -⟩ := hS.same c1.1
              exact ⟨hS.hold.2 c1.1, e1, e2, hS.own _⟩
            · exact absurd c1.1 hT.nh
            · exact absurd ((hL.2.1 k').2.2 hV.cr).symm c1.2
          · have hcd : (step prog x.p k' v).cpu d = x.p.cpu d :=
              step_cpu_other prog x.p k' d v (Ne.symm hjd)
            rw [hcd]
            refine ⟨c1.1, rfl, rfl, ?_⟩
            rcases lock_cases hG.jq k' v with hS | hT | hV
            · exact hS.own _
            · exact hT.own _
            · have hne : lq (x.p.cpu d) ≠ lq (x.p.cpu k') := fun e => by
                have h1 := (hL.2.1 k').2.2 hV.cr
                rw [← e] at h1
                rcases hw with ⟨k, ew, hk1, hk2, hk3⟩ | ⟨j, ew, hj1, hj2, hj3⟩
                · have hkk : k' ≠ k := fun e' => hbw (by rw [ew, e'])
                  exact hL.2.2 k' k hkk (holding_of_inCrit hV.cr) hk1 (e.symm.trans hk2.symm)
                    (h1.trans hk3.symm)
                · exact hG.jq.fl.1 k' (holding_of_inCrit hV.cr)
                    ⟨j, hj1, hj2.trans e, by rw [hj3, h1]⟩
              rw [hV.own]; simp only [hne, ↓reduceIte]
        | inr j' =>
          have hS := agent_step hq j' v
          have hcd : (jstep x (.inr j') v).p.cpu d = x.p.cpu d := by rw [hS.cpu]
          rw [hcd]
          refine ⟨c1.1, rfl, rfl, ?_⟩
          rcases hS.lock with hS' | hT | hV
          · exact hS'.own _
          · exact hT.own _
          · have hne : lq (x.p.cpu d) ≠ (x.ag j').l "q" := fun e => by
              have h1 := (hG.alk.1 j').2.2 hV.cr
              rw [← e] at h1
              have hj'h := ag_holding_of_inCrit hV.cr
              rcases hw with ⟨k, ew, hk1, hk2, hk3⟩ | ⟨j, ew, hj1, hj2, hj3⟩
              · exact hG.jq.fl.1 k hk1 ⟨j', hj'h, e.symm.trans hk2.symm, by rw [h1, hk3]⟩
              · have hjj : j' ≠ j := fun e' => hbw (by rw [ew, e'])
                exact hG.alk.2 j' j hjj hj'h hj1 (e.symm.trans hj2.symm) (h1.trans hj3.symm)
            rw [hV.own]; simp only [hne, ↓reduceIte]
      obtain ⟨g1, g2, g3, g4⟩ := hgoal
      have c1' : holding ((jstep x b v).p.cpu d) ∧
          (jstep x b v).p.g "lk_owner" (lq ((jstep x b v).p.cpu d)) ≠
            ltk ((jstep x b v).p.cpu d) := ⟨g1, by rw [g2, g3, g4]; exact c1.2⟩
      rcases hw with ⟨k, ew, hk⟩ | ⟨j, ew, hj⟩
      · subst ew
        have hck : (jstep x b v).p.cpu k = x.p.cpu k := by
          cases b with
          | inl k' =>
            exact step_cpu_other prog x.p k' k v (fun e => hbw (by rw [e]))
          | inr j' => rw [(agent_step hq j' v).cpu]
        show Aw d (jstep x b v).p k
        rw [Aw_lock d k c1', hck, g2, g4]
        exact hk
      · subst ew
        have hcj : (jstep x b v).ag j = x.ag j := by
          cases b with
          | inl k' => rfl
          | inr j' => exact (agent_step hq j' v).oth j (fun e => hbw (by rw [e]))
        rw [AwJ_agent, hcj, g2, g4]
        exact ⟨⟨g1, by rw [g3]; exact c1.2⟩, hj⟩
    · -- not behind a ticket: the awaited is a CPU
      cases w with
      | inr j => exact absurd hA.1 c1
      | inl k =>
        have hA' : Aw d x.p k := hA
        show Aw d (jstep x b v).p k
        by_cases c2 : (77 ≤ (x.p.cpu d).pc ∧ (x.p.cpu d).pc ≤ 80) ∧
            x.p.g "wnext" ((x.p.cpu d).l "wc") = PENDING
        · -- `d` waits on the link `k` is about to write
          rw [Aw_pend d k c1 c2] at hA'
          have hnh : ¬ holding (x.p.cpu d) := fun h => by unfold holding at h; omega
          have hgoal : ¬ holding ((jstep x b v).p.cpu d) ∧
              (77 ≤ ((jstep x b v).p.cpu d).pc ∧ ((jstep x b v).p.cpu d).pc ≤ 80) ∧
              ((jstep x b v).p.cpu d).l "wc" = (x.p.cpu d).l "wc" ∧
              (jstep x b v).p.g "wnext" ((x.p.cpu d).l "wc") = PENDING ∧
              (jstep x b v).p.cpu k = x.p.cpu k := by
            cases b with
            | inl j' =>
              have hjk : j' ≠ k := fun e => hbw (by rw [e])
              have hck : (step prog x.p j' v).cpu k = x.p.cpu k :=
                step_cpu_other prog x.p j' k v (Ne.symm hjk)
              show ¬ holding ((step prog x.p j' v).cpu d) ∧
                (77 ≤ ((step prog x.p j' v).cpu d).pc ∧ ((step prog x.p j' v).cpu d).pc ≤ 80) ∧
                ((step prog x.p j' v).cpu d).l "wc" = (x.p.cpu d).l "wc" ∧
                (step prog x.p j' v).g "wnext" ((x.p.cpu d).l "wc") = PENDING ∧
                (step prog x.p j' v).cpu k = x.p.cpu k
              by_cases hjd : j' = d
              · subst hjd
                obtain ⟨p1, p2, p3⟩ := pend_step hG j' v c2.1 c2.2
                exact ⟨fun h => by unfold holding at h; omega, p1, p2, by rw [p3]; exact c2.2, hck⟩
              · have hcd : (step prog x.p j' v).cpu d = x.p.cpu d :=
                  step_cpu_other prog x.p j' d v (Ne.symm hjd)
                rw [hcd]
                refine ⟨hnh, c2.1, rfl, ?_, hck⟩
                rw [wnext_step j' v]
                have h62 : ¬ ((x.p.cpu j').pc = 66 ∧ (x.p.cpu d).l "wc" = (x.p.cpu j').l "t") :=
                  fun h => hjk (hG.jw.lnk1 j' k _ ⟨h.2.symm, h.1⟩ hA')
                simp only [h62, ↓reduceIte]
                split
                · rfl
                · exact c2.2
            | inr j' =>
              have hS := agent_step hq j' v
              have hcd : ∀ c, (jstep x (.inr j') v).p.cpu c = x.p.cpu c := fun c => by rw [hS.cpu]
              rw [hcd, hcd]
              exact ⟨hnh, c2.1, rfl, by rw [hS.wn]; exact c2.2, rfl⟩
          obtain ⟨g1, g2, g3, g4, g5⟩ := hgoal
          rw [Aw_pend d k (fun h => g1 h.1) ⟨g2, by rw [g3]; exact g4⟩, g5, g3]
          exact hA'
        · -- `d` is not waiting
          rw [Aw_self d k c1 c2] at hA'
          subst hA'
          have hcd : (jstep x b v).p.cpu k = x.p.cpu k := by
            cases b with
            | inl j' => exact step_cpu_other prog x.p j' k v (fun e => hbw (by rw [e]))
            | inr j' => rw [(agent_step hq j' v).cpu]
          have n1 : ¬ (holding ((jstep x b v).p.cpu k) ∧
              (jstep x b v).p.g "lk_owner" (lq ((jstep x b v).p.cpu k)) ≠
                ltk ((jstep x b v).p.cpu k)) := by
            rw [hcd]
            intro h
            have ht : x.p.g "lk_owner" (lq (x.p.cpu k)) = ltk (x.p.cpu k) := by
              apply Classical.byContradiction
              intro hne; exact c1 ⟨h.1, hne⟩
            cases b with
            | inl j' =>
              exact h.2 (turn_other hG.jq k j' (fun e => hbw (by rw [e])) v h.1 ht)
            | inr j' => exact h.2 (turn_agent hG (agent_step hq j' v) k h.1 ht)
          have n2 : ¬ ((77 ≤ ((jstep x b v).p.cpu k).pc ∧ ((jstep x b v).p.cpu k).pc ≤ 80) ∧
              (jstep x b v).p.g "wnext" (((jstep x b v).p.cpu k).l "wc") = PENDING) := by
            rw [hcd]
            intro h
            cases b with
            | inl j' =>
              have hmem := hG.jw.wc_mem k (by omega)
              have hv : (step prog x.p j' v).g "wnext" ((x.p.cpu k).l "wc") = PENDING := h.2
              rw [wnext_step j' v] at hv
              by_cases h60 : (x.p.cpu j').pc = 64 ∧ (x.p.cpu k).l "wc" = (x.p.cpu j').l "t"
              · exact (hG.fw.2 j' (Or.inl h60.1)).2.2 (Or.inr ⟨k, h60.2 ▸ hmem⟩)
              · by_cases h62 : (x.p.cpu j').pc = 66 ∧ (x.p.cpu k).l "wc" = (x.p.cpu j').l "t"
                · have hwp := ((hG.jw.cpu j').lnk h62.1).2
                  simp only [h60, ↓reduceIte] at hv
                  simp only [h62, and_self, ↓reduceIte] at hv
                  have hP : PENDING = 65 := rfl
                  omega
                · simp only [h60, h62, ↓reduceIte] at hv
                  exact c2 ⟨h.1, hv⟩
            | inr j' =>
              have hv := h.2
              rw [(agent_step hq j' v).wn] at hv
              exact c2 ⟨h.1, hv⟩
          rw [Aw_self k k n1 n2]

/-- **Under a scheduler.** If every CPU and every agent moves in every
`F` consecutive steps, `d` has returned from `schedule` within `F *
SCHED_MAX (n + m)` steps of the drain's exchange. -/
theorem schedule_fair (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {F : Nat} {x : Joint n m}
    (hr : JReach x) (hp : (x.p.cpu d).pc = 70) {σ : Actors.Trace (Actor n m)}
    (hF : Actors.Fair F σ) (hlen : F * SCHED_MAX (n + m) ≤ σ.length) :
    ∃ τ ρ, σ = τ ++ ρ ∧ ¬ InSchedJ d (Actors.runTrace jstep x τ) :=
  (ranked hn d).fair_exit (waits_of hn d _) _ () x σ (Actors.Reach.free (jreach_iff.1 hr))
    (by unfold InSchedJ inSched; omega) (meas_entry hn d (jreach_iff.1 hr) hp)
    (Actors.Paced.free jstep x σ) hF hlen

/-- **Behind a requeue's ticket a CPU waits on no CPU.** Where `d`
spins for a lock whose ticket being served is an agent's, whole3_live's
`Aw d`, which names CPUs only, names nobody: a bound in the steps of
the CPUs waited on says nothing of that wait, and no scheduler of the
CPUs alone ends it. This is why the agents are among the actors. -/
theorem behind_agent (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (hr : JReach x) (d : Fin n)
    (j : Fin m) (ha : AwJ d x (.inr j)) : ∀ k, ¬ Aw d x.p k := by
  obtain ⟨a, Q, L, -, hG⟩ := good_reach hn (jreach_iff.1 hr)
  obtain ⟨c1, hj, hq, ht⟩ := ha
  intro k hk
  rw [Aw_lock d k c1] at hk
  exact hG.jq.fl.1 k hk.1 ⟨j, hj, hq.trans hk.2.1.symm, ht.trans hk.2.2.symm⟩

/-! No `sorry` beneath the theorems. -/

/-- info: 'Scheduler.Whole3Q.schedule_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule_bounded

/-- info: 'Scheduler.Whole3Q.tenure_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tenure_bounded

/-- info: 'Scheduler.Whole3Q.schedule_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule_fair

/-- info: 'Scheduler.Whole3Q.behind_agent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms behind_agent

end Scheduler.Whole3Q
