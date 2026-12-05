-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_lc
import scheduler.runqueue3_lent_step

/-!
# scheduler/whole4_lx.lean

RE-SEATING AND MOVING (Linear PEB-1171): runqueue3's invariant
does not read the locals of a CPU standing at the first pc of its
pick (19) or of an enqueue (153), but for the enqueue's thread; and
it does not tell CPUs apart but by their being different, so a
CPU's place may be moved to a CPU at rest. NO STEP OF THE JOINED
SYSTEM IS SHOWN TO KEEP R HERE, and no entry of a stretch is proved
here.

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

## Moving

`inv_reseat` changes one CPU's locals. The second lemma changes
which CPU has a place:

    inv_move   Inv S, CPU b at pc 0, `f` an assignment of CPUs with
               f a  at pc 0, with a's id
               f b  = a's old CPU (its pc and its locals), with
                      b's id
               f c  = S's, for every other c
               ⟹ Inv of S with CPUs `f`

Proved as stated (not derived from a general exchange of two CPUs:
`b` is at rest, which is all that is needed and makes the pair
clauses one-sided). The side conditions, exactly: the store and
the saved contexts are as they were; every CPU keeps its own id;
`b`'s old locals are dropped; `a` is put at pc 0 with ANY locals
(the callers leave it its old ones). The invariant reads none
there: no role holds at pc 0 (each role's pcs are 11 and above), a
CPU at pc 0 holds no lock, and `CpuOK`'s clauses at pc 0 are empty
(`cpuOK_iff`, by evaluation).

Why it holds: `RunQueue3.Inv` reads a CPU's id in its clause `ids`
alone. Every other clause is of one CPU's pc and locals (`roles`,
the lock's ticket, `CpuOK`), of two DIFFERENT CPUs (`ownU`, `movO`,
`movU`, two holders of one lock), or of SOME CPU (`actO`, `runQ`,
and the excuses of `tail`, `mirror`, `memOf`, `ofMem`, `memS`).
The proof carries each across the map "new CPU c is old CPU
`src c`" (`b` to `a`, the rest to themselves, `a` to nothing), one
lemma (`gen`) for all twelve roles. No clause told CPUs apart
otherwise. runqueue3's listing names the CPU's number at pc 72
alone (`need_resched`), where no seat stands
(scheduler/whole4_lv.lean); that is of the program, not of the
invariant, and `inv_move` does not depend on it.

## What this makes of S

A re-seated `S`, or one in which a place has been moved, is NOT a
state runqueue3's program reaches from its own initial state, and
is not claimed to be: it is a state HAVING THE INVARIANT.
scheduler/whole4_lr.lean's header says why that is enough.

## Owed elsewhere

The LENT LAYER (scheduler/runqueue3_lent_step.lean, `LL`) is not
part of `RunQueue3.Inv`; its theorems are stated of runqueue3's
reachable states (`ll_reach`, `lent_queued`, `lent_on_list`). If
PEB-1165 wants the lent layer of the related state, it owes this
same two lemmas of `LL`, and `LL`'s step in the form `inv_step`
has. They are at the end of this file (`ll_reseat`, `ll_move`;
Linear PEB-1176); `LL`'s step is runqueue3_lent_step.lean's
`lent_step`, which is of any state with the invariant.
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

/-! ## Moving a CPU's place to a CPU at rest -/

set_option maxHeartbeats 1600000 in
/-- **MOVING.** runqueue3's invariant holds of a state in which a
CPU at rest (`b`, at pc 0) has been given another's (`a`'s) pc and
locals, and that other put at pc 0: the invariant tells CPUs apart
by nothing but their being different. `f` is the new assignment of
CPUs: `a`'s at pc 0 with `a`'s id, `b`'s is `a`'s old one with `b`'s
id, every other as it was. -/
theorem inv_move {N : Nat} {S : Sys N} (inv : Inv S) (a b : Fin N) (hb : (S.cpu b).pc = 0)
    (f : Fin N → Cpu) (hfa : (f a).pc = 0) (hfi : (f a).id = (S.cpu a).id)
    (hfb : f b = { S.cpu a with id := (S.cpu b).id })
    (hf : ∀ c, c ≠ a → c ≠ b → f c = S.cpu c) : Inv { S with cpu := f } := by
  by_cases hab : a = b
  · -- nothing to move: `a` was at rest already
    subst hab
    have e : f = S.cpu := by
      funext c
      by_cases hc : c = a
      · subst hc; rw [hfb]
      · exact hf c hc hc
    rw [e]; exact inv
  let src : Fin N → Fin N := fun c => if c = b then a else c
  have src_b : src b = a := by simp [src]
  have src_o : ∀ c, c ≠ b → src c = c := fun c h => by simp [src, h]
  have src_inj : ∀ c c2, c ≠ a → c2 ≠ a → src c = src c2 → c = c2 := fun c c2 h1 h2 he => by
    by_cases e1 : c = b <;> by_cases e2 : c2 = b
    · rw [e1, e2]
    · rw [e1, src_b, src_o c2 e2] at he; exact absurd he.symm h2
    · rw [e2, src_b, src_o c e1] at he; exact absurd he h1
    · rw [src_o c e1, src_o c2 e2] at he; exact he
  have e : ∀ c, c ≠ a → f c = { S.cpu (src c) with id := (S.cpu c).id } := fun c hc => by
    by_cases hcb : c = b
    · subst hcb; rw [hfb, src_b]
    · rw [hf c hc hcb, src_o c hcb]
  -- a predicate of pc and locals: of the new CPU `c` what it was of `src c`
  have gen : ∀ P : Cpu → Nat → Prop, (∀ τ, ¬ P (f a) τ) → (∀ τ, ¬ P (S.cpu b) τ) →
      (∀ c i τ, P { c with id := i } τ ↔ P c τ) →
      (∀ c τ, P (f c) τ → c ≠ a ∧ P (S.cpu (src c)) τ) ∧
      (∀ c0 τ, P (S.cpu c0) τ → ∃ c, c ≠ a ∧ src c = c0 ∧ P (f c) τ) := by
    intro P hz hb0 hcong
    refine ⟨fun c τ hP => ?_, fun c0 τ hP => ?_⟩
    · by_cases hc : c = a
      · subst hc; exact absurd hP (hz τ)
      · rw [e c hc] at hP; exact ⟨hc, (hcong _ _ _).1 hP⟩
    · by_cases h0 : c0 = a
      · subst h0
        exact ⟨b, fun h => hab h.symm, src_b, by rw [e b (fun h => hab h.symm), src_b]; exact (hcong _ _ _).2 hP⟩
      · have h1 : c0 ≠ b := fun h => by subst h; exact hb0 τ hP
        exact ⟨c0, h0, src_o c0 h1, by rw [e c0 h0, src_o c0 h1]; exact (hcong _ _ _).2 hP⟩
  have g_own := gen own (fun τ => by simp [own, arr, popped, run, pre, enq, hfa])
    (fun τ => by simp [own, arr, popped, run, pre, enq, hb]) (fun _ _ _ => Iff.rfl)
  have g_arr := gen arr (fun τ => by simp [arr, hfa]) (fun τ => by simp [arr, hb])
    (fun _ _ _ => Iff.rfl)
  have g_popped := gen popped (fun τ => by simp [popped, hfa]) (fun τ => by simp [popped, hb])
    (fun _ _ _ => Iff.rfl)
  have g_run := gen run (fun τ => by simp [run, hfa]) (fun τ => by simp [run, hb])
    (fun _ _ _ => Iff.rfl)
  have g_pre := gen pre (fun τ => by simp [pre, hfa]) (fun τ => by simp [pre, hb])
    (fun _ _ _ => Iff.rfl)
  have g_enq := gen enq (fun τ => by simp [enq, hfa]) (fun τ => by simp [enq, hb])
    (fun _ _ _ => Iff.rfl)
  have g_ins := gen insDone (fun τ => by simp [insDone, hfa]) (fun τ => by simp [insDone, hb])
    (fun _ _ _ => Iff.rfl)
  have g_mov := gen moving (fun τ => by simp [moving, hfa]) (fun τ => by simp [moving, hb])
    (fun _ _ _ => Iff.rfl)
  have g_lnk := gen linking (fun τ => by simp [linking, hfa]) (fun τ => by simp [linking, hb])
    (fun _ _ _ => Iff.rfl)
  have g_unl := gen unlinked (fun τ => by simp [unlinked, hfa]) (fun τ => by simp [unlinked, hb])
    (fun _ _ _ => Iff.rfl)
  have g_stale := gen stale (fun τ => by simp [stale, hfa]) (fun τ => by simp [stale, hb])
    (fun _ _ _ => Iff.rfl)
  have g_pst := gen prevStale (fun τ => by simp [prevStale, hfa])
    (fun τ => by simp [prevStale, hb]) (fun _ _ _ => Iff.rfl)
  have nh : ¬ holding (f a) := by simp [holding, hfa]
  have nf : ¬ freshSv (f a) := by simp [freshSv, hfa]
  have nc : ¬ inCrit (f a) := by simp [inCrit, hfa]
  obtain ⟨Q, hQ⟩ := inv.q
  refine
    { ids := fun c => ?_
      lock := ⟨inv.lock.1, fun c => ?_, fun c c2 hne h1 h2 hq => ?_⟩
      roles := fun c => ?_
      actO := fun τ hs => ?_
      ownU := fun c c2 τ h1 h2 => by
        obtain ⟨n1, o1⟩ := g_own.1 c τ h1
        obtain ⟨n2, o2⟩ := g_own.1 c2 τ h2
        exact src_inj c c2 n1 n2 (inv.ownU _ _ τ o1 o2)
      movO := fun c c2 τ h1 h2 => by
        obtain ⟨_, o1⟩ := g_mov.1 c τ h1
        obtain ⟨_, o2⟩ := g_own.1 c2 τ h2
        exact inv.movO _ _ τ o1 o2
      movU := fun c c2 τ h1 h2 => by
        obtain ⟨n1, o1⟩ := g_mov.1 c τ h1
        obtain ⟨n2, o2⟩ := g_mov.1 c2 τ h2
        exact src_inj c c2 n1 n2 (inv.movU _ _ τ o1 o2)
      prio := inv.prio
      q := ⟨Q,
        { chain := hQ.chain
          nodup := hQ.nodup
          disj := hQ.disj
          tail := fun j x hl hns => hQ.tail j x hl (fun c0 hst => by
            obtain ⟨c, _, _, hc⟩ := g_stale.2 c0 j hst; exact hns c hc)
          mirror := fun j l1 x l2 e' hns => hQ.mirror j l1 x l2 e' (fun c0 hst => by
            obtain ⟨c, _, _, hc⟩ := g_pst.2 c0 x hst; exact hns c hc)
          memOf := fun q p τ hp hm hnl => hQ.memOf q p τ hp hm (fun c0 hl => by
            obtain ⟨c, _, _, hc⟩ := g_lnk.2 c0 τ hl; exact hnl c hc)
          ofMem := fun τ h0 hnu => hQ.ofMem τ h0 (fun c0 hu => by
            obtain ⟨c, _, _, hc⟩ := g_unl.2 c0 τ hu; exact hnu c hc)
          memS := fun j τ hm hni => by
            obtain ⟨e1, e2⟩ := hQ.memS j τ hm (fun c0 hi => by
              obtain ⟨c, _, _, hc⟩ := g_ins.2 c0 τ hi; exact hni c hc)
            exact ⟨e1, fun c ho => e2 _ (g_own.1 c τ ho).2⟩
          runQ := fun τ hs => by
            rcases hQ.runQ τ hs with e' | ⟨c0, e'⟩ | ⟨c0, e'⟩
            · exact Or.inl e'
            · obtain ⟨c, _, _, hc⟩ := g_popped.2 c0 τ e'; exact Or.inr (Or.inl ⟨c, hc⟩)
            · obtain ⟨c, _, _, hc⟩ := g_mov.2 c0 τ e'; exact Or.inr (Or.inr ⟨c, hc⟩)
          ownNQ := fun c τ j ho hni =>
            hQ.ownNQ _ τ j (g_own.1 c τ ho).2 (fun hi => by
              have hca := (g_own.1 c τ ho).1
              apply hni
              show insDone (f c) τ
              rw [e c hca]; exact hi)
          movNQ := fun c τ j hm => hQ.movNQ _ τ j (g_mov.1 c τ hm).2
          cpus := fun c => ?_ }⟩ }
  · -- ids
    show (f c).id = c.val
    by_cases hc : c = a
    · subst hc; rw [hfi]; exact inv.ids c
    · rw [e c hc]; exact inv.ids c
  · -- one CPU's ticket
    show LockCpu (S.g "lk_owner" ((f c).l "q")) (S.g "lk_next" ((f c).l "q")) (f c)
    by_cases hc : c = a
    · subst hc
      exact ⟨fun hh => absurd hh nh, fun hh => absurd hh nf, fun hh => absurd hh nc⟩
    · rw [e c hc]; exact inv.lock.2.1 (src c)
  · -- two holders
    have h1' : holding (f c) := h1
    have h2' : holding (f c2) := h2
    have hq' : (f c).l "q" = (f c2).l "q" := hq
    have n1 : c ≠ a := fun h => by subst h; exact nh h1'
    have n2 : c2 ≠ a := fun h => by subst h; exact nh h2'
    show (f c).l "tk" ≠ (f c2).l "tk"
    rw [e c n1] at h1' hq' ⊢
    rw [e c2 n2] at h2' hq' ⊢
    exact inv.lock.2.2 (src c) (src c2) (fun h => hne (src_inj c c2 n1 n2 h)) h1' h2' hq'
  · -- roles
    show RoleOK S.g (f c)
    by_cases hc : c = a
    · subst hc
      exact ⟨fun τ hh => absurd (g_arr.1 c τ hh).1 (fun h => h rfl),
        fun τ hh => absurd (g_popped.1 c τ hh).1 (fun h => h rfl),
        fun τ hh => absurd (g_run.1 c τ hh).1 (fun h => h rfl),
        fun τ hh => by
          rcases hh with hh | hh
          · exact absurd (g_pre.1 c τ hh).1 (fun h => h rfl)
          · exact absurd (g_enq.1 c τ hh).1 (fun h => h rfl),
        fun τ hh => absurd (g_mov.1 c τ hh).1 (fun h => h rfl)⟩
    · rw [e c hc]; exact inv.roles (src c)
  · obtain ⟨c0, hc0⟩ := inv.actO τ hs
    obtain ⟨c, _, _, hc⟩ := g_own.2 c0 τ hc0
    exact ⟨c, hc⟩
  · -- the per-pc clauses
    show CpuOK S.g Q (f c)
    by_cases hc : c = a
    · subst hc
      rw [cpuOK_iff]
      simp [hfa]
    · have old := cpuOK_iff.1 (hQ.cpus (src c))
      rw [e c hc, cpuOK_iff]; exact old

/-- info: 'Scheduler.RunQueue3.inv_move' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inv_move

/-! ## The lent layer survives both

`LL` (scheduler/runqueue3_lent.lean: what is stale is owed) reads of
a CPU its pc, its thread and its scan's locals, and only while the
CPU is a lender past its add (`Owing`, pcs 68 to 88) or inside a
section with the thread (`phase`, from 94). A CPU at the pick's or
an enqueue's first pc is neither, and a CPU at rest is neither; and
no clause reads a CPU's id. So both adjustments are frame arguments
for `LL` (Linear PEB-1176). -/

theorem Reseat.quiet {g : Store} (h : Reseat c c') :
    ¬ phase c ∧ ¬ Owing g c ∧ ¬ phase c' ∧ ¬ Owing g c' := by
  have h1 := h.at_
  have h2 := h.pc
  unfold phase Owing
  omega

/-- `LL` survives re-seating. -/
theorem ll_reseat {N : Nat} {S : Sys N} (ll : LL S) (i : Fin N) (c' : Cpu)
    (h : Reseat (S.cpu i) c') : LL { S with cpu := upd S.cpu i c' } := by
  obtain ⟨np, no, np', no'⟩ := h.quiet (g := S.g)
  intro τ hτ
  have hτ' : Stale S.g τ ∨ ∃ c, BadC S.g (S.cpu c) τ := by
    rcases hτ with hs | ⟨c, hb⟩
    · exact Or.inl hs
    · refine Or.inr ⟨c, ?_⟩
      by_cases hc : c = i
      · subst hc
        have hb' : BadC S.g c' τ := by simpa [upd_same] using hb
        exact absurd hb'.2.1 np'
      · have hb' : BadC S.g (S.cpu c) τ := by simpa [upd_ne _ _ _ _ hc] using hb
        exact hb'
  obtain ⟨c, hc⟩ := ll τ hτ'
  have hci : c ≠ i := fun e => by
    subst e
    rcases hc.2 with ho | ⟨hp, -⟩
    · exact no ho
    · exact np hp
  exact ⟨c, by show PendC S.g (upd S.cpu i c' c) τ; rw [upd_ne _ _ _ _ hci]; exact hc⟩

/-- A CPU at rest is neither owing nor in a section. -/
theorem rest_quiet {g : Store} {c : Cpu} (h : c.pc = 0) : ¬ phase c ∧ ¬ Owing g c := by
  unfold phase Owing; omega

/-- `LL` survives moving a seat's place to a seat at rest. -/
theorem ll_move {N : Nat} {S : Sys N} (ll : LL S) (a b : Fin N) (hb : (S.cpu b).pc = 0)
    (f : Fin N → Cpu) (hfa : (f a).pc = 0)
    (hfb : f b = { S.cpu a with id := (S.cpu b).id })
    (hf : ∀ c, c ≠ a → c ≠ b → f c = S.cpu c) : LL { S with cpu := f } := by
  have qa := rest_quiet (g := S.g) hfa
  have qb := rest_quiet (g := S.g) hb
  have same_bad : ∀ τ, BadC S.g (f b) τ ↔ BadC S.g (S.cpu a) τ := fun τ => by rw [hfb]; exact Iff.rfl
  have same_pend : ∀ τ, PendC S.g (f b) τ ↔ PendC S.g (S.cpu a) τ := fun τ => by rw [hfb]; exact Iff.rfl
  intro τ hτ
  have hτ' : Stale S.g τ ∨ ∃ c, BadC S.g (S.cpu c) τ := by
    rcases hτ with hs | ⟨c, hbad⟩
    · exact Or.inl hs
    · have hbad' : BadC S.g (f c) τ := hbad
      by_cases hcb : c = b
      · subst hcb; exact Or.inr ⟨a, (same_bad τ).1 hbad'⟩
      · by_cases hca : c = a
        · subst hca; exact absurd hbad'.2.1 qa.1
        · rw [hf c hca hcb] at hbad'; exact Or.inr ⟨c, hbad'⟩
  obtain ⟨c, hc⟩ := ll τ hτ'
  by_cases hca : c = a
  · subst hca; exact ⟨b, (same_pend τ).2 hc⟩
  · by_cases hcb : c = b
    · subst hcb
      rcases hc.2 with ho | ⟨hp, -⟩
      · exact absurd ho qb.2
      · exact absurd hp qb.1
    · exact ⟨c, by show PendC S.g (f c) τ; rw [hf c hca hcb]; exact hc⟩

/-- The invariant with its lent layer survives re-seating. -/
theorem invl_reseat {N : Nat} {S : Sys N} (inv : InvL S) (i : Fin N) (c' : Cpu)
    (h : Reseat (S.cpu i) c') : InvL { S with cpu := upd S.cpu i c' } :=
  { toInv := inv_reseat inv.toInv i c' h, ll := ll_reseat inv.ll i c' h }

/-- And moving a seat's place to a seat at rest. -/
theorem invl_move {N : Nat} {S : Sys N} (inv : InvL S) (a b : Fin N) (hb : (S.cpu b).pc = 0)
    (f : Fin N → Cpu) (hfa : (f a).pc = 0) (hfi : (f a).id = (S.cpu a).id)
    (hfb : f b = { S.cpu a with id := (S.cpu b).id })
    (hf : ∀ c, c ≠ a → c ≠ b → f c = S.cpu c) : InvL { S with cpu := f } :=
  { toInv := inv_move inv.toInv a b hb f hfa hfi hfb hf, ll := ll_move inv.ll a b hb f hfa hfb hf }

end Scheduler.RunQueue3
