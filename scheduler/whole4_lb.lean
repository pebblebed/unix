-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_le

/-!
# scheduler/whole4_lb.lean

Twelve of the loop's BOUNDARY pcs as cases of "every step keeps R"
(Linear PEB-1171), each with the related state `S` LEFT AS IT WAS
(at three of them the CPU's two seats change places, which is R's
`∃ b` and not a change of `S`). scheduler/whole4_lf.lean lists the
twenty-three; the seven entries are scheduler/whole4_le.lean's;
30 and 25, 31, 289 are scheduler/whole4_lk.lean's; 78, 91 and 94
(the wake lists) are not done, and NO REACHABLE-STATE THEOREM OF
THE LISTS FOLLOWS FROM THIS FILE.

Each theorem is of a reachable state `x` with `R Wk x S` and a step
of CPU `k` at the pc, and concludes R of the state after with the
same `S`. They are against R as scheduler/whole4_lr.lean now
writes it.

    R_b4     `current[me] := self`. The seat is at rest holding
             NONE (`cur0_jreach`, below) and now holds the idle
             thread, which is also rest.
    R_b162   `next := NONE`: the other seat, at rest, holds NONE.
    R_b221   `next := idl`: `next` was NONE (no thread picked,
             scheduler/whole4_le.lean's `ent_jreach`), so the
             other seat is at rest, and rest is where the idle
             thread is held.
    R_b225   to the switch, the same clause on; or out, and then no
             thread was picked (scheduler/whole4_lo.lean, `dz`) and
             the other seat is at rest.
    R_b231   the switch. The CPU lands at the entry
             (scheduler/whole4_lz.lean, `switch_lands`); the thread
             held is `prev[k]`, which the stores before the switch
             made `current[k]`, and the other seat's is `next[k]`,
             which they made the local `next` (whole4_lo.lean, `pc`
             and `nl`).
    R_b242   `current[me] := n` after a switch from the idle
             thread (`p = idl`, `ent_jreach`): the seats change
             places, and the one that held `prev[k]` is at rest.
    R_b245   the same store before the yield's enqueue: the seats
             change places; the one that held `prev[k]` still
             holds it (to enqueue it).
    R_b290   the same store after the block: the seats change
             places; the one that held the blocked thread is at
             rest (R's `nDone`, established at 289:
             scheduler/whole4_lk.lean).
    R_b28    `ctxinit`: nothing R reads changes.
    R_b26    the test of the wake's compare-and-swap: won, the hand
             goes on; lost, there was no hand.
    R_b33    to the enqueue or to the push: the same hand.
    R_b34    `et := t`: the same hand.

The last four keep a wake hand, which the compare-and-swap at 25
establishes (scheduler/whole4_lk.lean).

## One fact of the store

`cur0_jreach`: a CPU that has not yet made its boot's store of
`current` (pc at most 4) has NONE there, of every reachable state
of the two together. No other CPU and no lender writes the word
(scheduler/whole4_lw.lean), and the CPU itself comes back below 5
from nowhere: the switch lands at the entry.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Scheduler.Whole4
open Model Scheduler.Whole

variable {n m : Nat}

/-! ## Before the boot's store, `current[k]` is NONE -/

private theorem cur0_tbl :
    allPcs prog 299 (fun p => p == 28 || p == 231)
      (fun p i => i.plain &&
        (i.succs p).all (fun q => !decide (q ≤ 4) || (decide (p ≤ 3) && i.keepsW "current"))) =
      true := by decide +kernel

/-- **A CPU that has not yet stored its idle thread as current has
NONE there**, of every state the joined system reaches. -/
theorem cur0_jreach (hn : n ≤ Scheduler.Loop.NCPU) {x : Joint n m} (h : JReach x) :
    ∀ k, (x.p.cpu k).pc ≤ 4 → x.p.g "current" (x.p.cpu k).id = 0 := by
  induction h with
  | init => intro k _; rfl
  | @step x0 y0 hr hs ih =>
    obtain ⟨ids, _, _⟩ := boot_jreach hr
    cases hs with
    | prog k v =>
      intro j hj
      by_cases e : j = k
      · subst e
        by_cases bound : (x0.p.cpu j).pc < 299
        · by_cases h231 : (x0.p.cpu j).pc = 231
          · have := switch_lands hn hr j v h231
            have hj' : ((step prog x0.p j v).cpu j).pc ≤ 4 := hj
            rw [this] at hj'; simp [ENTRY] at hj'
          by_cases h28 : (x0.p.cpu j).pc = 28
          · have hc : (step prog x0.p j v).cpu j = walkC (x0.p.cpu j) 29 (x0.p.cpu j).l := by
              simp [step, h28, entry_is.2, walkC]
            have hj' : ((step prog x0.p j v).cpu j).pc ≤ 4 := hj
            rw [hc] at hj'; simp [walkC] at hj'
          obtain ⟨i, hi, chk⟩ := allPcs_get cur0_tbl bound (by simp [h231, h28])
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, decide_eq_false_iff_not] at chk
          obtain ⟨pl, hall⟩ := chk
          have hj' : ((step prog x0.p j v).cpu j).pc ≤ 4 := hj
          rcases hall _ (step_pc_succs (v := v) hi pl) with f | ⟨f, kc⟩
          · exact absurd hj' f
          · show (step prog x0.p j v).g "current" ((step prog x0.p j v).cpu j).id = 0
            rw [step_cpu hi pl, exec_id,
              step_keepsW (fun ins h' => by rw [hi] at h'; cases h'; exact kc)]
            exact ih j (by omega)
        · have endPC : prog[(x0.p.cpu j).pc]? = none :=
            List.getElem?_eq_none (by rw [prog_length]; omega)
          have hj' : ((step prog x0.p j v).cpu j).pc ≤ 4 := hj
          rw [step_none endPC] at hj'; omega
      · have hj' : ((step prog x0.p k v).cpu j).pc ≤ 4 := hj
        show (step prog x0.p k v).g "current" ((step prog x0.p k v).cpu j).id = 0
        rw [step_cpu_other prog x0.p k j v e] at hj' ⊢
        rw [own_frame ids (own_jreach hr) k v rfl
          (by rw [ids j]; exact fun e' => e (Fin.ext e'))]
        exact ih j hj'
    | lender j v _ =>
      intro k hk
      have hl := lpath_reach hr j
      obtain ⟨i, hi, chk⟩ := allPcs_get lender_own (lpath_pc hl).2 (by simp [(lpath_pc hl).1])
      simp only [Bool.and_eq_true] at chk
      have keep : ∀ y, (lstep x0 j v).p.g "current" y = x0.p.g "current" y := fun y =>
        step_keepsW (s := x0.sa) (fun ins h' => by
          have h'' : RunQueue3.prog[(x0.ag j).pc]? = some ins := h'
          rw [hi] at h''; cases h''; exact chk.1.1.1) y
      show (lstep x0 j v).p.g "current" (x0.p.cpu k).id = 0
      rw [keep]; exact ih k hk
    | call j _ => exact ih

/-! ## Helpers -/

theorem holds_rest {i τ : Nat} {c : Cpu} (h : τ = 0 ∨ τ = i + 1) : Holds i τ c ↔ Rest c := by
  unfold Holds; simp [h]

theorem nSeat_not (b : Bool) (k : Fin n) : (nSeat (!b) k : Fin (Seats n m)) = oSeat b k := by
  cases b <;> rfl

theorem oSeat_not (b : Bool) (k : Fin n) : (oSeat (!b) k : Fin (Seats n m)) = nSeat b k := by
  cases b <;> rfl

/-- R after a step of the loop with the related state as it was. -/
theorem R_stay {Wk : Nat → Prop} {x : Joint n m} {S : Sys (Seats n m)} (hr : JReach x)
    (h : R Wk x S) (k : Fin n) (v : Nat)
    (hv : viewG (step prog x.p k v).g = viewG x.p.g) (b' : Bool)
    (hseat : LoopSeats (step prog x.p k v).g ((step prog x.p k v).cpu k)
      (S.cpu (nSeat b' k)) (S.cpu (oSeat b' k)))
    (hhand : ∀ w, WakeHand ((step prog x.p k v).cpu k) (workerOf w) (S.cpu (seatT w)))
    (hkeep : ∀ τ, inWakeHand (x.p.cpu k) τ → inWakeHand ((step prog x.p k v).cpu k) τ)
    (hback : ∀ τ, inWakeHand ((step prog x.p k v).cpu k) τ → inWakeHand (x.p.cpu k) τ) :
    R Wk { x with p := step prog x.p k v } S :=
  R_of_seats hr h k v true (by rw [hv]; exact h.store) (fun _ _ _ => rfl) ⟨b', hseat⟩ hhand
    hkeep hback

/-- The clauses a pc outside every range leaves empty. -/
local macro "vac" : tactic => `(tactic| (intro hq'; omega))

/-! ## The pick's surroundings: 162, 221, 225 -/

/-- 162, `next := NONE`: the other seat, at rest, holds NONE. -/
theorem R_b162 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 162) : R Wk { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  have hi : prog[(x.p.cpu k).pc]? = some (.assign "next" (.sym "THREAD_NONE" 0)) := by
    rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hgE : (step prog x.p k v).g = x.p.g := by rw [step_plain hi rfl]; rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hpc : ((step prog x.p k v).cpu k).pc = 163 := by rw [hc]; simp [execInstr, hp]
  have hnx : ((step prog x.p k v).cpu k).l "next" = 0 := by
    rw [hc]; simp [execInstr, Expr.eval]
  refine R_stay hr h k v (loop_frame_reach hn hr k v (by rw [hp]; decide)) b ?_
    (fun w => by constructor <;> intro hq' <;> omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  constructor
  · intro _; rw [hid, hgE]; exact hb.nCur (by omega)
  · vac
  · vac
  · vac
  · intro _; rw [hnx]; exact (holds_rest (Or.inl rfl)).2 (hb.oRest (by omega))
  · vac
  · vac
  · vac
  · vac
  · intro hq'; omega
  · intro hq'; omega

/-- 221, `next := idl`: the other seat holds NONE, at rest, and so
holds the idle thread. -/
theorem R_b221 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 221) : R Wk { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  have hi : prog[(x.p.cpu k).pc]? = some (.assign "next" (.var "idl")) := by
    rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hgE : (step prog x.p k v).g = x.p.g := by rw [step_plain hi rfl]; rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hpc : ((step prog x.p k v).cpu k).pc = 222 := by rw [hc]; simp [execInstr, hp]
  have hnx : ((step prog x.p k v).cpu k).l "next" = (x.p.cpu k).l "idl" := by
    rw [hc]; simp [execInstr, Expr.eval]
  have hidl : (x.p.cpu k).l "idl" = (x.p.cpu k).id + 1 :=
    (own_jreach hr k).idl (by rw [hp]; decide)
  have hn0 : (x.p.cpu k).l "next" = 0 := (ent_jreach hr k).nk (by rw [hp]; decide)
  refine R_stay hr h k v (loop_frame_reach hn hr k v (by rw [hp]; decide)) b ?_
    (fun w => by constructor <;> intro hq' <;> omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  constructor
  · intro _; rw [hid, hgE]; exact hb.nCur (by omega)
  · vac
  · vac
  · vac
  · intro _; rw [hid, hnx]
    exact (holds_rest (Or.inr hidl)).2 ((holds_rest (Or.inl hn0)).1 (hb.oNext (by omega)))
  · vac
  · vac
  · vac
  · vac
  · intro hq'; omega
  · intro hq'; omega

/-- 225, to the switch or out: out, no thread was picked and the
other seat is at rest. -/
theorem R_b225 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 225) : R Wk { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  have hi : prog[(x.p.cpu k).pc]? = some (.br (.eq (.var "dosw") (.lit 1)) 298) := by
    rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hgE : (step prog x.p k v).g = x.p.g := by rw [step_plain hi rfl]; rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hl : ∀ y, ((step prog x.p k v).cpu k).l y = (x.p.cpu k).l y := fun y => by rw [hc]; rfl
  have hv := loop_frame_reach hn hr k v (by rw [hp]; decide)
  by_cases e : (x.p.cpu k).l "dosw" = 1
  · have hpc : ((step prog x.p k v).cpu k).pc = 226 := by
      rw [hc]; simp [execInstr, Cond.eval, Expr.eval, e, hp]
    refine R_stay hr h k v hv b ?_
      (fun w => by constructor <;> intro hq' <;> omega)
      (fun τ hτ => by unfold inWakeHand at hτ; omega)
      (fun τ hτ => by unfold inWakeHand at hτ; omega)
    constructor
    · intro _; rw [hid, hgE]; exact hb.nCur (by omega)
    · vac
    · vac
    · vac
    · intro _; rw [hid, hl]; exact hb.oNext (by omega)
    · vac
    · vac
    · vac
    · vac
    · intro hq'; omega
    · intro hq'; omega
  · have hpc : ((step prog x.p k v).cpu k).pc = 298 := by
      rw [hc]; simp [execInstr, Cond.eval, Expr.eval, e, hp]
    have hn0 : (x.p.cpu k).l "next" = 0 :=
      ((more_jreach hn hr) k).dz (by rw [hp]; decide) e
    refine R_stay hr h k v hv b ?_
      (fun w => by constructor <;> intro hq' <;> omega)
      (fun τ hτ => by unfold inWakeHand at hτ; omega)
      (fun τ hτ => by unfold inWakeHand at hτ; omega)
    constructor
    · intro _; rw [hid, hgE]; exact hb.nCur (by omega)
    · vac
    · vac
    · intro _; exact (holds_rest (Or.inl hn0)).1 (hb.oNext (by omega))
    · vac
    · vac
    · vac
    · vac
    · vac
    · intro hq'; omega
    · intro hq'; omega

/-! ## The switch: 231 -/

/-- 231, the switch: the thread held is now `prev[k]`, which the
stores before made `current[k]`; the other seat's is `next[k]`. -/
theorem R_b231 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 231) : R Wk { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  have hsw : prog[(x.p.cpu k).pc]? = some (.switch (.var "cur") (.var "next")) := by
    rw [hp]; exact entry_is.1
  have hpc : ((step prog x.p k v).cpu k).pc = 232 := switch_lands hn hr k v hp
  have hgE : (step prog x.p k v).g = x.p.g := by simp only [step, hsw]
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by simp [step, hsw]
  have more := (more_jreach hn hr) k
  refine R_stay hr h k v (loop_frame_reach hn hr k v (by rw [hp]; decide)) b ?_
    (fun w => by constructor <;> intro hq' <;> omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  constructor
  · vac
  · intro _; rw [hid, hgE, more.pc (by rw [hp]; decide)]; exact hb.nCur (by omega)
  · vac
  · vac
  · vac
  · vac
  · intro _; rw [hid, hgE, more.nl (by rw [hp]; decide)]; exact hb.oNext (by omega)
  · vac
  · vac
  · intro hq'; omega
  · intro hq'; omega

/-! ## The stores of `current[k]`: 4, 242, 245, 290 -/

/-- 4, `current[me] := self`: the seat, at rest with NONE, holds the
idle thread. -/
theorem R_b4 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 4) : R Wk { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  have own := own_jreach hr k
  have hme : (x.p.cpu k).l "me" = (x.p.cpu k).id := own.me (by rw [hp]; decide)
  have hself : (x.p.cpu k).l "self" = (x.p.cpu k).id + 1 := own.self (by rw [hp]; decide)
  have hi : prog[(x.p.cpu k).pc]? =
      some (.store { name := "current", idx := some (.var "me") } (.var "self")) := by
    rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hpc : ((step prog x.p k v).cpu k).pc = 5 := by rw [hc]; simp [execInstr, hp]
  have hcur : (step prog x.p k v).g "current" (x.p.cpu k).id = (x.p.cpu k).id + 1 := by
    rw [step_plain hi rfl]; simp [execInstr, Ref.eval, Expr.eval, hme, hself]
  refine R_stay hr h k v (loop_frame_reach hn hr k v (by rw [hp]; decide)) b ?_
    (fun w => by constructor <;> intro hq' <;> omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  constructor
  · intro _; rw [hid, hcur]
    exact (holds_rest (Or.inr rfl)).2
      ((holds_rest (Or.inl (cur0_jreach hn hr k (by omega)))).1 (hb.nCur (by omega)))
  · vac
  · vac
  · intro _; exact hb.oRest (by omega)
  · vac
  · vac
  · vac
  · vac
  · vac
  · intro hq'; omega
  · intro hq'; omega

/-- 242, `current[me] := n` after a switch from the idle thread: the
seats change places; the one that held the idle thread is at rest. -/
theorem R_b242 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 242) : R Wk { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  have own := own_jreach hr k
  have hme : (x.p.cpu k).l "me" = (x.p.cpu k).id := own.me (by rw [hp]; decide)
  have hnn : (x.p.cpu k).l "n" = x.p.g "next" (x.p.cpu k).id := own.n (by rw [hp]; decide)
  have hpi : x.p.g "prev" (x.p.cpu k).id = (x.p.cpu k).id + 1 := by
    rw [← own.p (by rw [hp]; decide), (ent_jreach hr k).pi (by rw [hp]; decide),
      own.idl (by rw [hp]; decide)]
  have hi : prog[(x.p.cpu k).pc]? =
      some (.store { name := "current", idx := some (.var "me") } (.var "n")) := by
    rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hpc : ((step prog x.p k v).cpu k).pc = 243 := by rw [hc]; simp [execInstr, hp]
  have hcur : (step prog x.p k v).g "current" (x.p.cpu k).id = x.p.g "next" (x.p.cpu k).id := by
    rw [step_plain hi rfl]; simp [execInstr, Ref.eval, Expr.eval, hme, hnn]
  refine R_stay hr h k v (loop_frame_reach hn hr k v (by rw [hp]; decide)) (!b) ?_
    (fun w => by constructor <;> intro hq' <;> omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  rw [nSeat_not, oSeat_not]
  constructor
  · intro _; rw [hid, hcur]; exact hb.oNew (by omega)
  · vac
  · vac
  · intro _; exact (holds_rest (Or.inr hpi)).1 (hb.nPrev (by omega))
  · vac
  · vac
  · vac
  · vac
  · vac
  · intro hq'; omega
  · intro hq'; omega

/-- 245, `current[me] := n` before the yield's enqueue: the seats
change places; the one that held the thread switched from still
holds it, to enqueue it. -/
theorem R_b245 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 245) : R Wk { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  have own := own_jreach hr k
  have hme : (x.p.cpu k).l "me" = (x.p.cpu k).id := own.me (by rw [hp]; decide)
  have hnn : (x.p.cpu k).l "n" = x.p.g "next" (x.p.cpu k).id := own.n (by rw [hp]; decide)
  have hi : prog[(x.p.cpu k).pc]? =
      some (.store { name := "current", idx := some (.var "me") } (.var "n")) := by
    rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hpc : ((step prog x.p k v).cpu k).pc = 246 := by rw [hc]; simp [execInstr, hp]
  have hcur : (step prog x.p k v).g "current" (x.p.cpu k).id = x.p.g "next" (x.p.cpu k).id := by
    rw [step_plain hi rfl]; simp [execInstr, Ref.eval, Expr.eval, hme, hnn]
  have hprev : ∀ z, (step prog x.p k v).g "prev" z = x.p.g "prev" z := fun z => by
    rw [step_plain hi rfl]; simp [execInstr]
  refine R_stay hr h k v (loop_frame_reach hn hr k v (by rw [hp]; decide)) (!b) ?_
    (fun w => by constructor <;> intro hq' <;> omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  rw [nSeat_not, oSeat_not]
  constructor
  · intro _; rw [hid, hcur]; exact hb.oNew (by omega)
  · vac
  · vac
  · vac
  · vac
  · vac
  · vac
  · intro _; rw [hid, hprev]; exact hb.nPrev (by omega)
  · vac
  · intro hq'; omega
  · intro hq'; omega

/-- 290, `current[me] := n` after the block: the seats change
places; the one that held the blocked thread is at rest. -/
theorem R_b290 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 290) : R Wk { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  have own := own_jreach hr k
  have hme : (x.p.cpu k).l "me" = (x.p.cpu k).id := own.me (by rw [hp]; decide)
  have hnn : (x.p.cpu k).l "n" = x.p.g "next" (x.p.cpu k).id := own.n (by rw [hp]; decide)
  have hi : prog[(x.p.cpu k).pc]? =
      some (.store { name := "current", idx := some (.var "me") } (.var "n")) := by
    rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hpc : ((step prog x.p k v).cpu k).pc = 291 := by rw [hc]; simp [execInstr, hp]
  have hcur : (step prog x.p k v).g "current" (x.p.cpu k).id = x.p.g "next" (x.p.cpu k).id := by
    rw [step_plain hi rfl]; simp [execInstr, Ref.eval, Expr.eval, hme, hnn]
  refine R_stay hr h k v (loop_frame_reach hn hr k v (by rw [hp]; decide)) (!b) ?_
    (fun w => by constructor <;> intro hq' <;> omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
    (fun τ hτ => by unfold inWakeHand at hτ; omega)
  rw [nSeat_not, oSeat_not]
  constructor
  · intro _; rw [hid, hcur]; exact hb.oNew (by omega)
  · vac
  · vac
  · intro _; exact hb.nDone hp
  · vac
  · vac
  · vac
  · vac
  · vac
  · intro hq'; omega
  · intro hq'; omega

/-! ## The wake's hand, the worker's seat as it was: 26, 28, 33, 34 -/

/-- The first hand: from the compare-and-swap's win to the enqueue. -/
private theorem hand1 {lc : Cpu} {τ : Nat} (h1 : 26 ≤ lc.pc) (h2 : lc.pc ≤ 39)
    (ht : lc.l "t" = τ) (ho : lc.pc = 26 → lc.l "old" = 0) : inWakeHand lc τ :=
  Or.inl ⟨h1, h2, ht, ho⟩

/-- 28, `ctxinit`: nothing R reads changes. -/
theorem R_b28 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 28) : R Wk { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  have hc : (step prog x.p k v).cpu k = walkC (x.p.cpu k) 29 (x.p.cpu k).l := by
    simp [step, hp, entry_is.2, walkC]
  have hgE : (step prog x.p k v).g = x.p.g := by simp [step, hp, entry_is.2]
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc]; rfl
  have hpc : ((step prog x.p k v).cpu k).pc = 29 := by rw [hc]; rfl
  have hl : ∀ y, ((step prog x.p k v).cpu k).l y = (x.p.cpu k).l y := fun y => by rw [hc]; rfl
  refine R_stay hr h k v (loop_frame_reach hn hr k v (by rw [hp]; decide)) b ?_ (fun w => ?_)
    (fun τ hτ => ?_) (fun τ hτ => ?_)
  · constructor
    · intro _; rw [hid, hgE]; exact hb.nCur (by omega)
    · vac
    · vac
    · intro _; exact hb.oRest (by omega)
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
  · constructor
    case won =>
      rintro ⟨_, _, a3, _⟩
      exact (h.hands k w).won ⟨by omega, by omega, by rw [← hl]; exact a3, fun e => by omega⟩
    all_goals vac
  · rcases hτ with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
    all_goals first
      | omega
      | exact hand1 (by omega) (by omega) (by rw [hl]; exact a3) (fun e => by omega)
  · rcases hτ with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
    all_goals first
      | omega
      | exact hand1 (by omega) (by omega) (by rw [← hl]; exact a3) (fun e => by omega)

/-- 26, the test of the compare-and-swap: won, the hand goes on;
lost, there was no hand. -/
theorem R_b26 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 26) : R Wk { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  have hi : prog[(x.p.cpu k).pc]? = some (.br (.eq (.var "old") (.lit 0)) 81) := by
    rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hgE : (step prog x.p k v).g = x.p.g := by rw [step_plain hi rfl]; rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hl : ∀ y, ((step prog x.p k v).cpu k).l y = (x.p.cpu k).l y := fun y => by rw [hc]; rfl
  have hv := loop_frame_reach hn hr k v (by rw [hp]; decide)
  have seats : ∀ q, ((step prog x.p k v).cpu k).pc = q → (q = 27 ∨ q = 81) →
      LoopSeats (step prog x.p k v).g ((step prog x.p k v).cpu k) (S.cpu (nSeat b k))
        (S.cpu (oSeat b k)) := fun q hpc hq => by
    constructor
    · intro _; rw [hid, hgE]; exact hb.nCur (by omega)
    · vac
    · vac
    · intro _; exact hb.oRest (by omega)
    · vac
    · vac
    · vac
    · vac
    · vac
    · intro hq'; omega
    · intro hq'; omega
  by_cases e : (x.p.cpu k).l "old" = 0
  · have hpc : ((step prog x.p k v).cpu k).pc = 27 := by
      rw [hc]; simp [execInstr, Cond.eval, Expr.eval, e, hp]
    refine R_stay hr h k v hv b (seats 27 hpc (by omega)) (fun w => ?_) (fun τ hτ => ?_)
      (fun τ hτ => ?_)
    · constructor
      case won =>
        rintro ⟨_, _, a3, _⟩
        exact (h.hands k w).won ⟨by omega, by omega, by rw [← hl]; exact a3, fun _ => e⟩
      all_goals vac
    · rcases hτ with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
      all_goals first
        | omega
        | exact hand1 (by omega) (by omega) (by rw [hl]; exact a3) (fun e => by omega)
    · rcases hτ with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
      all_goals first
        | omega
        | exact hand1 (by omega) (by omega) (by rw [← hl]; exact a3) (fun _ => e)
  · have hpc : ((step prog x.p k v).cpu k).pc = 81 := by
      rw [hc]; simp [execInstr, Cond.eval, Expr.eval, e, hp]
    refine R_stay hr h k v hv b (seats 81 hpc (by omega))
      (fun w => by constructor <;> intro hq' <;> omega) (fun τ hτ => ?_)
      (fun τ hτ => by unfold inWakeHand at hτ; omega)
    rcases hτ with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
    all_goals first
      | omega
      | exact absurd (a4 hp) e

/-- 33, to the enqueue or to the push: the hand is the same hand. -/
theorem R_b33 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 33) : R Wk { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  have hi : prog[(x.p.cpu k).pc]? = some (.br (.eq (.var "kind") (.lit 0)) 76) := by
    rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hgE : (step prog x.p k v).g = x.p.g := by rw [step_plain hi rfl]; rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hl : ∀ y, ((step prog x.p k v).cpu k).l y = (x.p.cpu k).l y := fun y => by rw [hc]; rfl
  have hpc : ((step prog x.p k v).cpu k).pc = 34 ∨ ((step prog x.p k v).cpu k).pc = 76 := by
    rw [hc]
    by_cases e : (x.p.cpu k).l "kind" = 0 <;> simp [execInstr, Cond.eval, Expr.eval, e, hp]
  refine R_stay hr h k v (loop_frame_reach hn hr k v (by rw [hp]; decide)) b ?_ (fun w => ?_)
    (fun τ hτ => ?_) (fun τ hτ => ?_)
  · constructor
    · intro _; rw [hid, hgE]; exact hb.nCur (by omega)
    · vac
    · vac
    · intro _; exact hb.oRest (by omega)
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
  · constructor
    case hand =>
      rintro ⟨_, a3⟩
      exact (h.hands k w).hand ⟨by omega, by rw [← hl]; exact a3⟩
    all_goals vac
  · rcases hτ with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
    all_goals first
      | omega
      | (rcases hpc with q | q
         · exact hand1 (by omega) (by omega) (by rw [hl]; exact a3) (fun e => by omega)
         · exact Or.inr (Or.inl ⟨by omega, by omega, by rw [hl]; exact a3⟩))
  · rcases hτ with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
    all_goals first
      | omega
      | exact hand1 (by omega) (by omega) (by rw [← hl]; exact a3) (fun e => by omega)

/-- 34, `et := t`: the hand is the same hand. -/
theorem R_b34 (hn : n ≤ Scheduler.Loop.NCPU) {Wk : Nat → Prop} {x : Joint n m}
    {S : Sys (Seats n m)} (hr : JReach x) (h : R Wk x S) (k : Fin n) (v : Nat)
    (hp : (x.p.cpu k).pc = 34) : R Wk { x with p := step prog x.p k v } S := by
  obtain ⟨b, hb⟩ := h.loop k
  have hi : prog[(x.p.cpu k).pc]? = some (.assign "et" (.var "t")) := by
    rw [hp, prog_eq]; rfl
  have hc := step_cpu (v := v) hi rfl
  have hgE : (step prog x.p k v).g = x.p.g := by rw [step_plain hi rfl]; rfl
  have hid : ((step prog x.p k v).cpu k).id = (x.p.cpu k).id := by rw [hc, exec_id]
  have hl : ((step prog x.p k v).cpu k).l "t" = (x.p.cpu k).l "t" := by
    rw [hc]; simp [execInstr, Expr.eval, upd_apply]
  have hpc : ((step prog x.p k v).cpu k).pc = 35 := by rw [hc]; simp [execInstr, hp]
  refine R_stay hr h k v (loop_frame_reach hn hr k v (by rw [hp]; decide)) b ?_ (fun w => ?_)
    (fun τ hτ => ?_) (fun τ hτ => ?_)
  · constructor
    · intro _; rw [hid, hgE]; exact hb.nCur (by omega)
    · vac
    · vac
    · intro _; exact hb.oRest (by omega)
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
    · vac
  · constructor
    case hand =>
      rintro ⟨_, a3⟩
      exact (h.hands k w).hand ⟨by omega, by rw [← hl]; exact a3⟩
    all_goals vac
  · rcases hτ with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
    all_goals first
      | omega
      | exact hand1 (by omega) (by omega) (by rw [hl]; exact a3) (fun e => by omega)
  · rcases hτ with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩
    all_goals first
      | omega
      | exact hand1 (by omega) (by omega) (by rw [← hl]; exact a3) (fun e => by omega)

/-- info: 'Scheduler.Whole4.R_b4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b4

/-- info: 'Scheduler.Whole4.R_b26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b26

/-- info: 'Scheduler.Whole4.R_b28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b28

/-- info: 'Scheduler.Whole4.R_b33' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b33

/-- info: 'Scheduler.Whole4.R_b34' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b34

/-- info: 'Scheduler.Whole4.R_b162' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b162

/-- info: 'Scheduler.Whole4.R_b221' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b221

/-- info: 'Scheduler.Whole4.R_b225' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b225

/-- info: 'Scheduler.Whole4.R_b231' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b231

/-- info: 'Scheduler.Whole4.R_b242' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b242

/-- info: 'Scheduler.Whole4.R_b245' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b245

/-- info: 'Scheduler.Whole4.R_b290' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms R_b290

end Scheduler.Whole4
