-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lc

/-!
# scheduler/whole4_lx.lean

RE-SEATING (Linear PEB-1171): runqueue3's invariant does not read
the locals of a CPU standing at the first pc of its pick (19) or of
an enqueue (153), but for the enqueue's thread. NO STEP OF THE
JOINED SYSTEM IS SHOWN TO KEEP R HERE, and no entry of a stretch is
proved here.

## Why it is needed

scheduler/whole4_lr.lean's R says that through a stretch the loop's
CPU and its seat in the related state `S` have CORRESPONDING LOCALS
over the stretch's whole vocabulary (`Corr`), and
scheduler/whole4_lc.lean proves each step of a stretch keeps that.
But a seat arriving at 19 or 153 by its walk has the locals of ITS
history, and the loop's CPU arriving at 153, 40, 100 or 237 has the
locals of its own: the dead ones (a loop index of the last pick, a
saved ticket) differ, and nothing either program does makes them
equal. A set of "locals assigned so far" does not mend it:
runqueue3's pc 39 reads `i`, assigned at 29 inside the loop it
closes, so that `i` is assigned at 39 is a fact of values and not
of the text.

So at an entry the proof REPLACES the seat's locals by the loop's
(renamed), and this file says the replacement costs nothing:

    inv_reseat   Inv S, CPU i of S at pc 19 or 153, c' any CPU with
                 the SAME PC and the SAME ID and, when the pc is
                 153, the SAME LOCAL `t`
                 ⟹ Inv of S with CPU i replaced by c'

The side conditions, exactly: the store, the saved contexts and
every other CPU are as they were; the replaced CPU keeps its pc and
its id; at 153 it keeps `t`, the thread it is to enqueue (the role
`enq` reads it); at 19 nothing but pc and id is kept. No other
local is read by any clause of `RunQueue3.Inv` at either pc: not
`mode` (read by the program at 63 and later, by no clause here),
not `q`, `sv`, `tk` (a CPU at 19 or 153 holds no lock, is in no
critical section and has no fresh ticket: `Reseat.notHolding`).
Each role is shown to hold of the one CPU exactly when of the other
(`Reseat.own` and its eleven fellows), and `inv_reseat` is then a
congruence over the invariant's fields with the same witness of
the lists.

## What this makes of S

A re-seated `S` is NOT a state runqueue3's program reaches from its
own initial state, and is not claimed to be: it is a state HAVING
THE INVARIANT. scheduler/whole4_lr.lean's header says why that is
enough.

## Owed elsewhere

The LENT LAYER (scheduler/runqueue3_lent_step.lean, `LL`) is not
part of `RunQueue3.Inv`; its theorems are stated of runqueue3's
reachable states (`ll_reach`, `lent_queued`, `lent_on_list`). If
PEB-1165 wants the lent layer of the related state, it owes this
same lemma of `LL`, and `LL`'s step in the form `inv_step` has.
Not attempted here.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.RunQueue3
open Model

/-- A CPU at the first pc of the pick (19) or of an enqueue (153),
and another with the same pc and, at 153, the same thread. -/
structure Reseat (c c' : Cpu) : Prop where
  at_ : c.pc = 19 ∨ c.pc = 153
  pc : c'.pc = c.pc
  id : c'.id = c.id
  t : c.pc = 153 → c'.l "t" = c.l "t"

variable {c c' : Cpu}

/-- Closes "this role holds of the one CPU exactly when of the
other": at 19 no role holds; at 153 only `enq`, which reads `t`. -/
local macro "same_role" h:ident : tactic => `(tactic|
  (rcases ($h).at_ with e | e <;>
     simp [arr, popped, run, pre, enq, own, insDone, moving, linking, unlinked, stale, prevStale,
       holding, freshSv, inCrit, ($h).pc, e, ($h).t]))

theorem Reseat.own (h : Reseat c c') (τ : Nat) : own c' τ ↔ own c τ := by same_role h
theorem Reseat.arr (h : Reseat c c') (τ : Nat) : arr c' τ ↔ arr c τ := by same_role h
theorem Reseat.popped (h : Reseat c c') (τ : Nat) : popped c' τ ↔ popped c τ := by same_role h
theorem Reseat.run (h : Reseat c c') (τ : Nat) : run c' τ ↔ run c τ := by same_role h
theorem Reseat.pre (h : Reseat c c') (τ : Nat) : pre c' τ ↔ pre c τ := by same_role h
theorem Reseat.enq (h : Reseat c c') (τ : Nat) : enq c' τ ↔ enq c τ := by same_role h
theorem Reseat.insDone (h : Reseat c c') (τ : Nat) : insDone c' τ ↔ insDone c τ := by same_role h
theorem Reseat.moving (h : Reseat c c') (τ : Nat) : moving c' τ ↔ moving c τ := by same_role h
theorem Reseat.linking (h : Reseat c c') (τ : Nat) : linking c' τ ↔ linking c τ := by same_role h
theorem Reseat.unlinked (h : Reseat c c') (τ : Nat) : unlinked c' τ ↔ unlinked c τ := by same_role h
theorem Reseat.stale (h : Reseat c c') (i : Nat) : stale c' i ↔ stale c i := by same_role h
theorem Reseat.prevStale (h : Reseat c c') (b : Nat) : prevStale c' b ↔ prevStale c b := by
  same_role h
theorem Reseat.notHolding (h : Reseat c c') : ¬ holding c' ∧ ¬ freshSv c' ∧ ¬ inCrit c' := by
  same_role h

/-- **RE-SEATING.** runqueue3's invariant holds of a state with one
CPU, at the first pc of the pick or of an enqueue, given other
locals: the same pc and id and, at the enqueue's, the same thread.
No clause of the invariant reads any other local of a CPU there. -/
theorem inv_reseat {N : Nat} {S : Sys N} (inv : Inv S) (i : Fin N) (c' : Cpu)
    (h : Reseat (S.cpu i) c') : Inv { S with cpu := upd S.cpu i c' } := by
  -- every role of every CPU is as it was
  have r_own : ∀ c τ, own (upd S.cpu i c' c) τ ↔ own (S.cpu c) τ := fun c τ => by
    by_cases hc : c = i
    · subst hc; rw [upd_same]; exact h.own τ
    · rw [upd_ne _ _ _ _ hc]
  have r_arr : ∀ c τ, arr (upd S.cpu i c' c) τ ↔ arr (S.cpu c) τ := fun c τ => by
    by_cases hc : c = i
    · subst hc; rw [upd_same]; exact h.arr τ
    · rw [upd_ne _ _ _ _ hc]
  have r_popped : ∀ c τ, popped (upd S.cpu i c' c) τ ↔ popped (S.cpu c) τ := fun c τ => by
    by_cases hc : c = i
    · subst hc; rw [upd_same]; exact h.popped τ
    · rw [upd_ne _ _ _ _ hc]
  have r_run : ∀ c τ, run (upd S.cpu i c' c) τ ↔ run (S.cpu c) τ := fun c τ => by
    by_cases hc : c = i
    · subst hc; rw [upd_same]; exact h.run τ
    · rw [upd_ne _ _ _ _ hc]
  have r_pre : ∀ c τ, pre (upd S.cpu i c' c) τ ↔ pre (S.cpu c) τ := fun c τ => by
    by_cases hc : c = i
    · subst hc; rw [upd_same]; exact h.pre τ
    · rw [upd_ne _ _ _ _ hc]
  have r_enq : ∀ c τ, enq (upd S.cpu i c' c) τ ↔ enq (S.cpu c) τ := fun c τ => by
    by_cases hc : c = i
    · subst hc; rw [upd_same]; exact h.enq τ
    · rw [upd_ne _ _ _ _ hc]
  have r_ins : ∀ c τ, insDone (upd S.cpu i c' c) τ ↔ insDone (S.cpu c) τ := fun c τ => by
    by_cases hc : c = i
    · subst hc; rw [upd_same]; exact h.insDone τ
    · rw [upd_ne _ _ _ _ hc]
  have r_mov : ∀ c τ, moving (upd S.cpu i c' c) τ ↔ moving (S.cpu c) τ := fun c τ => by
    by_cases hc : c = i
    · subst hc; rw [upd_same]; exact h.moving τ
    · rw [upd_ne _ _ _ _ hc]
  have r_lnk : ∀ c τ, linking (upd S.cpu i c' c) τ ↔ linking (S.cpu c) τ := fun c τ => by
    by_cases hc : c = i
    · subst hc; rw [upd_same]; exact h.linking τ
    · rw [upd_ne _ _ _ _ hc]
  have r_unl : ∀ c τ, unlinked (upd S.cpu i c' c) τ ↔ unlinked (S.cpu c) τ := fun c τ => by
    by_cases hc : c = i
    · subst hc; rw [upd_same]; exact h.unlinked τ
    · rw [upd_ne _ _ _ _ hc]
  have r_stale : ∀ c j, stale (upd S.cpu i c' c) j ↔ stale (S.cpu c) j := fun c j => by
    by_cases hc : c = i
    · subst hc; rw [upd_same]; exact h.stale j
    · rw [upd_ne _ _ _ _ hc]
  have r_pst : ∀ c b, prevStale (upd S.cpu i c' c) b ↔ prevStale (S.cpu c) b := fun c b => by
    by_cases hc : c = i
    · subst hc; rw [upd_same]; exact h.prevStale b
    · rw [upd_ne _ _ _ _ hc]
  obtain ⟨nh, nf, nc⟩ := h.notHolding
  obtain ⟨Q, hQ⟩ := inv.q
  refine
    { ids := fun c => ?_
      lock := ⟨inv.lock.1, fun c => ?_, fun c c2 hne h1 h2 hq => ?_⟩
      roles := fun c => ?_
      actO := fun τ hs => ?_
      ownU := fun c c2 τ h1 h2 => inv.ownU c c2 τ ((r_own c τ).1 h1) ((r_own c2 τ).1 h2)
      movO := fun c c2 τ h1 h2 => inv.movO c c2 τ ((r_mov c τ).1 h1) ((r_own c2 τ).1 h2)
      movU := fun c c2 τ h1 h2 => inv.movU c c2 τ ((r_mov c τ).1 h1) ((r_mov c2 τ).1 h2)
      prio := inv.prio
      q := ⟨Q,
        { chain := hQ.chain
          nodup := hQ.nodup
          disj := hQ.disj
          tail := fun j a hl hns => hQ.tail j a hl (fun c hst => hns c ((r_stale c j).2 hst))
          mirror := fun j l1 b l2 e hns =>
            hQ.mirror j l1 b l2 e (fun c hst => hns c ((r_pst c b).2 hst))
          memOf := fun q p τ hp hm hnl =>
            hQ.memOf q p τ hp hm (fun c hl => hnl c ((r_lnk c τ).2 hl))
          ofMem := fun τ h0 hnu => hQ.ofMem τ h0 (fun c hu => hnu c ((r_unl c τ).2 hu))
          memS := fun j τ hm hni => by
            obtain ⟨e1, e2⟩ := hQ.memS j τ hm (fun c hi => hni c ((r_ins c τ).2 hi))
            exact ⟨e1, fun c ho => e2 c ((r_own c τ).1 ho)⟩
          runQ := fun τ hs => by
            rcases hQ.runQ τ hs with e | ⟨c, e⟩ | ⟨c, e⟩
            · exact Or.inl e
            · exact Or.inr (Or.inl ⟨c, (r_popped c τ).2 e⟩)
            · exact Or.inr (Or.inr ⟨c, (r_mov c τ).2 e⟩)
          ownNQ := fun c τ j ho hni =>
            hQ.ownNQ c τ j ((r_own c τ).1 ho) (fun hi => hni ((r_ins c τ).2 hi))
          movNQ := fun c τ j hm => hQ.movNQ c τ j ((r_mov c τ).1 hm)
          cpus := fun c => ?_ }⟩ }
  · -- ids
    show (upd S.cpu i c' c).id = c.val
    by_cases hc : c = i
    · subst hc; rw [upd_same, h.id]; exact inv.ids c
    · rw [upd_ne _ _ _ _ hc]; exact inv.ids c
  · -- one CPU's ticket
    show LockCpu (S.g "lk_owner" ((upd S.cpu i c' c).l "q"))
      (S.g "lk_next" ((upd S.cpu i c' c).l "q")) (upd S.cpu i c' c)
    by_cases hc : c = i
    · subst hc; rw [upd_same]
      exact ⟨fun hh => absurd hh nh, fun hh => absurd hh nf, fun hh => absurd hh nc⟩
    · rw [upd_ne _ _ _ _ hc]; exact inv.lock.2.1 c
  · -- two holders
    have e1 : ∀ c, holding (upd S.cpu i c' c) → c ≠ i := fun c hh hc => by
      subst hc; rw [upd_same] at hh; exact nh hh
    have n1 := e1 c h1
    have n2 := e1 c2 h2
    simp only [upd_ne _ _ _ _ n1, upd_ne _ _ _ _ n2] at h1 h2 hq ⊢
    exact inv.lock.2.2 c c2 hne h1 h2 hq
  · -- roles
    obtain ⟨a1, a2, a3, a4, a5⟩ := inv.roles c
    exact ⟨fun τ hh => a1 τ ((r_arr c τ).1 hh), fun τ hh => a2 τ ((r_popped c τ).1 hh),
      fun τ hh => a3 τ ((r_run c τ).1 hh),
      fun τ hh => a4 τ (hh.imp (r_pre c τ).1 (r_enq c τ).1),
      fun τ hh => a5 τ ((r_mov c τ).1 hh)⟩
  · obtain ⟨c, hc⟩ := inv.actO τ hs
    exact ⟨c, (r_own c τ).2 hc⟩
  · -- the per-pc clauses
    show CpuOK S.g Q (upd S.cpu i c' c)
    by_cases hc : c = i
    · subst hc; rw [upd_same]
      have old := cpuOK_iff.1 (hQ.cpus c)
      rw [cpuOK_iff]
      rcases h.at_ with e | e
      · simp [h.pc, e]
      · simp [h.pc, e, h.t e]
        simpa [e] using old
    · rw [upd_ne _ _ _ _ hc]; exact hQ.cpus c

/-- info: 'Scheduler.RunQueue3.inv_reseat' depends on axioms: [propext] -/
#guard_msgs in
#print axioms inv_reseat

end Scheduler.RunQueue3
