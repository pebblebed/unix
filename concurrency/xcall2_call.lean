-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.xcall2_bound_t
import concurrency.xcall2_owe

/-!
# concurrency/xcall2_call.lean

# concurrency/xcall2_call.lean

The bound on a cross-call of the second family (PLAN.md, "In flight",
row C2, grain C2.4d; the decision is "Cross-calls, realised", the
owner's of 2026-11-12): on every schedule xcall2_bound.lean's
discipline `arrive IPI` allows, issuer `i`'s call, from pc 3 to the
return (pc 52), takes at most

    CALL IPI n = ISSUE n + (n - 1) WAIT IPI n + FIN n

steps of the agents it awaits, with `ISSUE n = 19 + 14 (n - 1)`,
`WAIT IPI n = IPI + 2 H (n - 2) + 21` (C2.4c's) and
`FIN n = 11 + H (n - 1)`, `H = 16`: 93, 220 and 411 at IPI = 12 for 2, 3
and 4 CPUs, concurrency/xcall2_bound_sim.py's constant.

## The ranking

`mu` is the simulator's (xcall2_bound_sim.py, `mu`), over C2.4b's lists
and C2.4c's parts:

* in the issue (pcs 3 to 29), what the issue has left (`issueR`, the
  online count budgeted at `n` until it is chosen), each target
  budgeted at `WAIT`, and `FIN`;
* in the wait, while some target owes the request (`Owes`), the sum of
  the owing targets' parts (`W`, C2.4c's) and `FIN`;
* once none does, the issuer's own remainder (`finOwn`): the reload of
  `done`, the poll budgeted at `POLL = 7 + H (n - 1)` until its
  exchange, then its walk of its own mailbox's chain.

The awaited agents (`AwC`): in the issue, the issuer; in the wait, any
agent C2.4c's `Aw` names for a target that still owes, or, once none
does, the issuer, or the linker its own poll spins on.

## What is proved

* `call_bounded`: the bound, from any state the discipline reaches at
  the call's first pc, by model/Pace.lean's `PRanked.bound`
  (`call_ranked`, from `mu_step`).
* `done_eq`: in the wait, with no target owing the request, its `done`
  word reads the count `k`. This is C2.4c's debt: the lists' `Owes`
  and the `owe` word agree in the wait. A word that reads 1 has its
  request on a list (concurrency/xcall2_owe.lean, `OweP`), and a list
  of a mailbox beyond the CPUs is never pushed (`PInv`: the online
  count is at most `n` while it is used); so xcall.lean's `count_eq`
  leaves nothing but `done`.
* `owes_back`: no step makes a target owe the request again while its
  issuer waits (C2.4c's other debt).
* `W_pos`, `W_stub0`: a target's part is at least 1, and the stub's
  first step lowers it while the request is on an unmasked CPU's
  mailbox.
* `issue_step`, `fin_self`, `fin_other`: the issuer's own steps, and
  other agents' steps once nothing is owed.

## Changed from the brief

* The module. The brief named xcall2_bound.lean, but that module is
  imported by C2.4c's xcall2_bound_t.lean, whose parts the ranking
  sums; the call is proved here, beside it, with xcall2_owe.lean for
  the invariant `OweP`.
* The awaited set. model/Pace.lean's awaited predicate sees the state,
  not the monitor, and C2.4c's `Aw` reads the clock in one case: with
  the request on an unmasked CPU's mailbox and its stub idle, the
  thread level is awaited until the clock reaches `IPI`, and the stub
  after. `AwX` names both levels there. Each lowers the part: the
  thread level may step only while the clock is short of `IPI`
  (the discipline), where `Aw` names it, and the stub's first step
  lowers the front (`W_stub0`). So more steps are counted, not fewer.
* The constant is C2.4a's, unchanged.

Tried on executions first, by a scratch script over
xcall2_bound_sim.py (n = 2, 3, 4, four runs of 20000 steps each): every
step of an agent of `AwC` lowered `mu`, `Owes` read off the lists
equalled the simulator's `owed` in every state of the wait, and `done`
read `k` whenever nothing was owed.

Assumptions: xcall2_bound.lean's, xcall2_lists.lean's and
xcall2_bound_t.lean's, unchanged; at most 4096 agents. SC; the TSO
form of what this module reads is grain C2.5's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.XCall2
open Model
open Concurrency.XCall (Lists ListsOK Inv prep mb droot thr stub thr_ne_stub thr_inj stub_inj owed)

/-! ## Two facts of the discipline

The online count is at most `n` while it is used, so no `owe` word of a
mailbox beyond the CPUs is ever set. -/

section PInv
variable {n : Nat}

structure PInv (s : Sys (n + n)) : Prop where
  onl : ∀ c : Fin n, 14 ≤ (s.cpu (thr c)).pc → (s.cpu (thr c)).pc ≤ 28 →
    (s.cpu (thr c)).l "online" ≤ n
  owe : ∀ ρ j, j < 4096 → n ≤ j → s.g "owe" (ρ * 4096 + j) ≠ 1

/-- What an instruction does to `PInv`'s words: it assigns `online`
only at pc 13, writes `owe` only at 18, 44 and 65, and enters the
issue's loop (pcs 14 to 28) only from pc 13 or inside it. -/
def pinvChk (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.def? != some "online" || p == 13) &&
  (ins.wref?.all (fun r => r.name != "owe") || p == 18 || p == 44 || p == 65) &&
  (ins.succs p).all (fun q => q < 14 || 28 < q || (13 ≤ p && p ≤ 28))

set_option maxRecDepth 8000 in
theorem pinvTbl : (List.range 70).all (fun p => match prog[p]? with
    | some ins => pinvChk p ins
    | none => false) = true := by
  rw [prog_eq]; decide +kernel

theorem pinv_init : PInv (init (n + n)) :=
  ⟨fun c h _ => by simp [Model.init] at h, fun ρ j _ _ => by simp [Model.init]⟩

theorem agent_lt {M : Nat → Prop} {s : Sys (n + n)} (h : IReach M s) (a : Fin (n + n)) :
    (s.cpu a).pc < 70 := by
  rcases thr_or_stub a with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · have := (h.thrAt c).1; omega
  · have := h.stubAt c; simp only [StubAt] at this; omega

theorem pinv_step {IPI : Nat} (hn : n + n ≤ 4096) {m : Sent n} {s : Sys (n + n)}
    (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s) (hP : PInv s)
    (a : Fin (n + n)) (v : Nat) (hok : (arrive IPI : Pace (n + n) (Sent n)).ok m s a v) :
    PInv (Model.step prog s a v) := by
  have h := ireach_of hr
  have hI := inv2 hn h.reach
  have hlt := agent_lt h a
  have hall := List.all_eq_true.1 pinvTbl _ (List.mem_range.2 hlt)
  obtain ⟨ins, hins⟩ : ∃ ins, prog[(s.cpu a).pc]? = some ins := by
    rcases e : prog[(s.cpu a).pc]? with _ | ins
    · rw [e] at hall; simp at hall
    · exact ⟨ins, rfl⟩
  rw [hins] at hall
  simp only [pinvChk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at hall
  obtain ⟨⟨⟨hpl, hdef⟩, hw⟩, hsu⟩ := hall
  have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by subst e; simp [Instr.plain] at hpl
  constructor
  · intro c h1 h2
    by_cases hac : a = thr c
    · subst hac
      have hpc := hsu _ (step_pc_succs (v := v) hins hpl)
      have h13 : 13 ≤ (s.cpu (thr c)).pc ∧ (s.cpu (thr c)).pc ≤ 28 := by
        rcases hpc with (e | e) | e <;> omega
      by_cases e13 : (s.cpu (thr c)).pc = 13
      · have hv := hok.2.2 c rfl e13
        step_simp e13 prog_eq
        simp only [upd_same, upd_apply, ite_true]
        by_cases hv' : v < 4097 <;> simp [hv'] <;> omega
      · rw [step_keeps_local _ _ _ _ hins hsw (fun e => by
          rcases hdef with h | h
          · exact h e
          · exact e13 h)]
        exact hP.onl c (by omega) (by omega)
    · have e := step_other s a (thr c) v (fun e => hac e.symm)
      rw [e] at h1 h2 ⊢
      exact hP.onl c h1 h2
  · intro ρ j hj hnj
    by_cases h18 : (s.cpu a).pc = 18
    · rcases thr_or_stub a with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · have hini := hI.ini (thr c)
        have k1 := hini.onl (by rw [oldS_pc]; simp [new2old, h18])
        have k2 := hini.tlt (by rw [oldS_pc]; simp [new2old, h18])
        rw [oldS_l] at k1; rw [oldS_l, oldS_l] at k2
        have k3 := hP.onl c (by omega) (by omega)
        step_simp h18 prog_eq
        simp only [Store.set_def]; split
        · rename_i hx; omega
        · exact hP.owe ρ j hj hnj
      · have := h.stubAt c; simp only [StubAt] at this; omega
    by_cases h44 : (s.cpu a).pc = 44 ∨ (s.cpu a).pc = 65
    · rcases h44 with e | e
      · step_simp e prog_eq; simp only [Store.set_def]; split
        · omega
        · exact hP.owe ρ j hj hnj
      · step_simp e prog_eq; simp only [Store.set_def]; split
        · omega
        · exact hP.owe ρ j hj hnj
    · have hw' : ins.wref?.all (fun r => r.name != "owe") = true := by
        rcases hw with ((hw | e) | e) | e
        · exact hw
        · exact absurd e h18
        · exact absurd (Or.inl e) h44
        · exact absurd (Or.inr e) h44
      rw [step_g_frame _ _ _ _ hins (fun r hr ⟨e, _⟩ => by
        rw [hr] at hw'; simp only [Option.all_some, bne_iff_ne, ne_eq] at hw'; exact hw' e.symm)]
      exact hP.owe ρ j hj hnj

theorem pinv_reach {IPI : Nat} (hn : n + n ≤ 4096) {m : Sent n} {s : Sys (n + n)}
    (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s) : PInv s := by
  induction hr with
  | refl => exact pinv_init
  | next a v hr' hok _ ih => exact pinv_step hn hr' ih a v hok

end PInv

/-! ## Nothing owed: every acknowledgement made -/

section Done
variable {n : Nat} {s : Sys (n + n)} {L : Lists (n + n)}

theorem owed_none {g : Store} {ρ : Nat} :
    ∀ M, (∀ j, j < M → g "owe" (ρ * 4096 + j) ≠ 1) → owed g ρ M = 0
  | 0, _ => rfl
  | M + 1, h => by
    simp only [owed, owed_none M (fun j hj => h j (by omega)), h M (by omega), ite_false]

/-- A request on the chain of a level is in its walk. -/
theorem ld_wl (hL : ListsOK (oldS s) L) (d : Fin (n + n)) {g : Store} {t x : Nat}
    (hx : x ∈ L.LD d) : x ∈ (wl g t (s.cpu d) (L.LD d)).map Prod.fst := by
  rcases wl_cases g t (s.cpu d) (L.LD d) with ⟨h1, h2, h0, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ |
      ⟨hq, h45, h46, h47, e⟩
  · rw [e]
    have hD := ld_cons hL d ⟨h1, h2⟩ h0
    rw [hD] at hx
    simp only [List.map_cons, List.mem_cons, mem_fl]
    rcases List.mem_cons.1 hx with e' | e'
    · exact Or.inl e'
    · exact Or.inr e'
  · rw [e]; simp only [List.map_cons, List.mem_cons, mem_fl]; exact Or.inr hx
  · rw [e]; simp only [List.map_cons, List.mem_cons, mem_fl]; exact Or.inr hx
  · rw [e]; simp only [List.map_cons, List.mem_cons, mem_fl]; exact Or.inr hx
  · exfalso
    by_cases hlo : dq (s.cpu d) < 35
    · rw [LD_nil hL d hlo] at hx; simp at hx
    · have hle : dq (s.cpu d) ≤ 47 := by simp only [dq]; (repeat' split) <;> omega
      have hhi : dq (s.cpu d) ≤ 44 := by omega
      have h0 : (s.cpu d).l "cur" = 0 := Classical.byContradiction fun h0 => hq ⟨by omega, hhi, h0⟩
      rw [ld_zero hL d (Or.inl ⟨by omega, hhi⟩) h0] at hx; simp at hx

/-- A request on a mailbox of a CPU is owed by that CPU. -/
theorem on_owes (hn : n + n ≤ 4096) (h : IReach masked s) (hL : ListsOK (oldS s) L) {i : Fin n}
    {j : Nat} (hj : j < n) (hon : L.on (oldS s) (i.val + 2) j) : Owes s L i ⟨j, hj⟩ := by
  rcases hon with hx | ⟨d, hdm, hx⟩
  · exact Or.inr (Or.inr hx)
  · have hq : 35 ≤ dq (s.cpu d) := Classical.byContradiction fun hq => by
      rw [LD_nil hL d (by omega)] at hx; simp at hx
    rcases thr_or_stub d with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · have hm := lv_m hn h c (thr c) (Or.inl rfl) hq
      rw [mb_old, hm] at hdm
      have : c = ⟨j, hj⟩ := Fin.ext hdm
      subst this
      exact Or.inl (by unfold wT; exact ld_wl hL _ hx)
    · have hm := lv_m hn h c (stub c) (Or.inr rfl) hq
      rw [mb_old, hm] at hdm
      have : c = ⟨j, hj⟩ := Fin.ext hdm
      subst this
      exact Or.inr (Or.inl (by unfold wS; exact ld_wl hL _ hx))

/-- An agent at an acknowledgement holds a request its CPU owes. -/
theorem hold_zero {i : Fin n} (hno : ∀ t, ¬ Owes s L i t)
    (d : Fin (n + n)) : XCall.hold (i.val + 2) ((oldS s).cpu d) = 0 := by
  unfold XCall.hold; split
  · rename_i hh; exfalso
    obtain ⟨h44, hc⟩ := hh
    have hq : dq (s.cpu d) = 45 := (odq_iff s d 44 (by omega)).1 h44
    rw [oldS_l] at hc
    rcases thr_or_stub d with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · apply hno c; left; unfold wT; rw [wl_45 hq]; simp [hc]
    · apply hno c; right; left; unfold wS; rw [wl_45 hq]; simp [hc]
  · rfl

/-- **Nothing owed, every acknowledgement made.** In the wait, with no
CPU owing issuer `i`'s request, its `done` word reads the count `k`. -/
theorem done_eq {IPI : Nat} {m : Sent n} (hn : n + n ≤ 4096)
    (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s) (hL : ListsOK (oldS s) L)
    {i : Fin n} (hi : 30 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 51)
    (hno : ∀ t, ¬ Owes s L i t) : s.g "done" (i.val + 2) = (s.cpu (thr i)).l "k" := by
  have h := ireach_of hr
  have hR := h.reach
  have hI := inv2 hn hR
  have hP := pinv_reach hn hr
  have hpo : 30 ≤ ((oldS s).cpu (thr i)).pc ∧ ((oldS s).cpu (thr i)).pc ≤ 49 := by
    rw [oldS_pc]; simp only [new2old]; (repeat' split) <;> omega
  have hc := XCall.count_eq (by omega) (reach_oldS hR) (thr i) ⟨by omega, hpo.2⟩
  have hthr : (thr i).val = i.val := rfl
  rw [hthr] at hc
  have hz1 : owed (oldS s).g (i.val + 2) 4096 = 0 := owed_none 4096 (fun j hj e => by
    rcases owe2 (by omega) hR hL _ _ hj e with hon | ⟨c, hpc⟩
    · by_cases hjn : j < n
      · exact hno _ (on_owes hn h hL hjn hon)
      · rw [oldS_g] at e; exact hP.owe _ j hj (by omega) e
    · obtain ⟨p1, p2, pr, _⟩ := hpc
      have hs := (hI.ini c).self (by omega)
      rw [hI.ids c] at hs
      have : c = thr i := Fin.ext (by simp only [thr]; omega)
      subst this; omega)
  have hz2 : XCall.held (oldS s) (i.val + 2) = 0 := cpuSum_eq_zero (fun d => hold_zero hno d)
  rw [hz1, hz2] at hc
  have h19 : ((oldS s).cpu (thr i)).pc ≠ 19 := by omega
  simp only [h19, ite_false] at hc
  rw [oldS_g, oldS_l] at hc
  omega

end Done

/-! ## No step makes a CPU owe a request again -/

section Back
variable {n : Nat} {s : Sys (n + n)} {L : Lists (n + n)}

theorem wl_fst (g g' : Store) (t : Nat) (c : Cpu) (D : List Nat) :
    (wl g' t c D).map Prod.fst = (wl g t c D).map Prod.fst := by
  unfold wl; (repeat' split) <;> simp [fl, Function.comp_def]

/-- A push's request is its issuer's own. -/
theorem push_own (hn : n + n ≤ 4096) (h : IReach masked s) (a : Fin (n + n))
    (hp : (s.cpu a).pc = 22) : ∃ c : Fin n, a = thr c ∧ (s.cpu a).l "r" = c.val + 2 := by
  rcases thr_or_stub a with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · refine ⟨c, rfl, ?_⟩
    have hI := inv2 hn h.reach
    have hs := (hI.ini (thr c)).self (by rw [oldS_pc]; simp [new2old, hp])
    rw [oldS_l, hI.ids (thr c)] at hs
    exact hs
  · have := h.stubAt c; simp only [StubAt] at this; omega

/-- The acknowledgements (pcs 45 and 66) are entered only from the
handlers' runs (44 and 65). -/
def succChk (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (ins.succs p).all (fun q => (q != 45 || p == 44) && (q != 66 || p == 65))

set_option maxRecDepth 8000 in
theorem succTbl : (List.range 70).all (fun p => match prog[p]? with
    | some ins => succChk p ins
    | none => false) = true := by
  rw [prog_eq]; decide +kernel

theorem ack_from {M : Nat → Prop} (h : IReach M s) (d : Fin (n + n)) (v : Nat)
    (h45 : dq ((Model.step prog s d v).cpu d) = 45) : dq (s.cpu d) = 44 := by
  have hlt := agent_lt h d
  have hall := List.all_eq_true.1 succTbl _ (List.mem_range.2 hlt)
  rcases hins : prog[(s.cpu d).pc]? with _ | ins
  · rw [hins] at hall; simp at hall
  rw [hins] at hall
  simp only [succChk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hall
  have hq := hall.2 _ (step_pc_succs (v := v) hins hall.1)
  revert h45 hq; simp only [dq]; (repeat' split) <;> omega

/-- A level's walk after its own step, from outside its walk: what its
exchange took off the mailbox, or nothing. -/
theorem enter_walk (hn : n + n ≤ 4096) (h : IReach masked s) (hL : ListsOK (oldS s) L) (t : Fin n)
    (d : Fin (n + n)) (hd : d = thr t ∨ d = stub t) (hq : dq (s.cpu d) < 35) (v : Nat) {x : Nat}
    (hx0 : x ≠ 0)
    (hx : x ∈ (wl (Model.step prog s d v).g t.val ((Model.step prog s d v).cpu d)
      ((Lstep s d L).LD d)).map Prod.fst) : x ∈ L.LH t.val := by
  have hL' := lists_step hn h.reach hL d v
  have hLD : L.LD d = [] := LD_nil hL d hq
  have hmb := h.mb hn t
  rcases lv_wl_mem hL' d hx with e | hx' | ⟨h45, _⟩
  · exact absurd e hx0
  · unfold Lstep at hx'
    split at hx'
    · simp [lpush, hLD] at hx'
    split at hx'
    · rename_i hp
      have hm : (s.cpu d).l "m" = t.val := by
        rcases hd with rfl | rfl
        · have := (h.thrAt t).1
          rcases hp with e | e
          · exact hmb.1 (by omega) (by omega)
          · omega
        · have := h.stubAt t
          simp only [StubAt] at this
          rcases hp with e | e
          · omega
          · exact hmb.2 (by omega) (by omega)
      simpa [ltake, hm] using hx'
    split at hx'
    · rename_i hp; exfalso; rcases hp with e | e <;> simp [dq, e] at hq
    · rw [hLD] at hx'; simp at hx'
  · have := ack_from h d v h45; omega

/-- **No step makes a CPU owe a request again** while its issuer waits:
only the issuer pushes it, and a level's walk gains only what its
exchange takes off the mailbox. -/
theorem owes_back (hn : n + n ≤ 4096) (h : IReach masked s) (hL : ListsOK (oldS s) L) {i t : Fin n}
    (hi : 30 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 51) (a : Fin (n + n)) (v : Nat)
    (ho' : Owes (Model.step prog s a v) (Lstep s a L) i t) : Owes s L i t := by
  have hr0 : i.val + 2 ≠ 0 := by omega
  have lv : ∀ d, (d = thr t ∨ d = stub t) →
      i.val + 2 ∈ (wl (Model.step prog s a v).g t.val ((Model.step prog s a v).cpu d)
        ((Lstep s a L).LD d)).map Prod.fst →
      i.val + 2 ∈ (wl s.g t.val (s.cpu d) (L.LD d)).map Prod.fst ∨ i.val + 2 ∈ L.LH t.val := by
    intro d hd hx
    by_cases had : a = d
    · subst had
      by_cases hq : 35 ≤ dq (s.cpu a)
      · obtain ⟨_, _, hws⟩ := walk_step hn h hL t a hd hq v
        rcases hws with hw | ⟨_, hd0⟩
        · exact Or.inl (hw.mem hr0 hx)
        · rw [wl_out (by omega)] at hx; simp at hx
      · exact Or.inr (enter_walk hn h hL t a hd (by omega) v hr0 hx)
    · left
      rw [step_other s a d v (fun e => had e.symm), LD_step s a L d (fun e => had e.symm),
        wl_fst s.g] at hx
      exact hx
  rcases ho' with hx | hx | hx
  · rcases lv _ (Or.inl rfl) hx with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
  · rcases lv _ (Or.inr rfl) hx with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · right; right
    rcases LH_step s a L t.val with e | ⟨h22, ht⟩ | ⟨h34, hm⟩
    · rwa [e] at hx
    · obtain ⟨c, rfl, hrc⟩ := push_own hn h a h22
      have e : (Lstep s (thr c) L).LH t.val = (s.cpu (thr c)).l "r" :: L.LH t.val := by
        simp [Lstep, h22, lpush, ht]
      rw [e] at hx
      rcases List.mem_cons.1 hx with e' | e'
      · exfalso
        have : c = i := Fin.ext (by omega)
        subst this; omega
      · exact e'
    · have e : (Lstep s a L).LH t.val = [] := by
        have h22 : (s.cpu a).pc ≠ 22 := by omega
        simp [Lstep, h22, h34, ltake, hm]
      rw [e] at hx; simp at hx

end Back

/-! ## A target's part is positive, and the stub's first step lowers it -/

section Pos
variable {n : Nat} {IPI : Nat} {m m' : Sent n} {s : Sys (n + n)} {L : Lists (n + n)}

theorem wl_ge3 (g : Store) (t : Nat) (c : Cpu) (D : List Nat) :
    ∀ p ∈ wl g t c D, p.1 ≠ 0 → 3 ≤ p.2 := by
  have hfl : ∀ p ∈ fl g t D.tail ++ fl g t D, 3 ≤ p.2 := by
    intro p hp
    simp only [fl, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> (simp only [full, H]; split <;> omega)
  intro p hp h0
  rcases wl_cases g t c D with ⟨h1, h2, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ <;>
    rw [e] at hp
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact Nat.le_trans (by omega) (part_ge g t c h1 h2)
    · exact hfl p (List.mem_append_left _ hp)
  · rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · exact hfl p (List.mem_append_right _ hp)
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact absurd rfl h0
    · exact hfl p (List.mem_append_right _ hp)
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact absurd rfl h0
    · exact hfl p (List.mem_append_right _ hp)
  · simp at hp

theorem wto_pos {r : Nat} (hr : r ≠ 0) :
    ∀ {w : List (Nat × Nat)}, (∀ p ∈ w, p.1 ≠ 0 → 3 ≤ p.2) → r ∈ w.map Prod.fst → 1 ≤ wto r w
  | [], _, h => by simp at h
  | (x, k) :: w, hg, h => by
    simp only [wto]
    split
    · rename_i e; subst e; have := hg (x, k) List.mem_cons_self hr; simp only at this; omega
    · rename_i e
      have h' : r ∈ w.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h; exact h.resolve_left (fun e' => e e'.symm)
      have := wto_pos hr (fun p hp => hg p (List.mem_cons_of_mem _ hp)) h'
      omega

/-- **A target's part is at least 1** while it owes the request. -/
theorem W_pos (i t : Fin n) : 1 ≤ W IPI s m L i t := by
  unfold W
  split
  · exact wto_pos (by omega) (wl_ge3 _ _ _ _) (by assumption)
  split
  · exact wto_pos (by omega) (wl_ge3 _ _ _ _) (by assumption)
  · unfold OWN; omega

/-- **The stub's start lowers a target's part**: with `r` on the
mailbox, out of both walks, the stub idle and the thread level
unmasked, the stub's first step (pc 0 to 1) lowers `W`. -/
theorem W_stub0 (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    {i t : Fin n} (h0 : (s.cpu (stub t)).pc = 0) (hum : ¬ masked (s.cpu (thr t)).pc) (v : Nat) :
    W IPI (Model.step prog s (stub t) v) m' (Lstep s (stub t) L) i t < W IPI s m L i t := by
  have h := ireach_of hr
  have hR := h.reach
  have hst := h.stubAt t
  have ht := (h.thrAt t).1
  have e1 : (Model.step prog s (stub t) v).cpu (thr t) = s.cpu (thr t) :=
    step_other _ _ _ _ (thr_ne_stub t t)
  have hdT : dq (s.cpu (thr t)) < 35 := by
    unfold masked at hum; simp only [dq]; (repeat' split) <;> omega
  obtain ⟨w0, -, -, -, -⟩ := stub_way t v hst
  have c1 : i.val + 2 ∉ (wT s L t).map Prod.fst := by unfold wT; rw [wl_out hdT]; simp
  have c1' : i.val + 2 ∉ (wT (Model.step prog s (stub t) v) (Lstep s (stub t) L) t).map Prod.fst := by
    unfold wT; rw [e1, wl_out hdT]; simp
  have c2 : i.val + 2 ∉ (wS s L t).map Prod.fst := by
    unfold wS; rw [wl_out (by simp [dq, h0])]; simp
  have c2' : i.val + 2 ∉ (wS (Model.step prog s (stub t) v) (Lstep s (stub t) L) t).map Prod.fst := by
    unfold wS; rw [wl_out (by simp [dq, w0 h0])]; simp
  have hLH : (Lstep s (stub t) L).LH t.val = L.LH t.val := by
    rcases LH_step s (stub t) L t.val with e | ⟨h22, _⟩ | ⟨h34, _⟩
    · exact e
    · omega
    · omega
  have hP : PendLe (Model.step prog s (stub t) v).g s.g t.val (L.LH t.val) := by
    intro y _ h1
    rcases next_one hn hR (stub t) v _ h1 with h2 | ⟨hp21, _⟩
    · exact h2
    · omega
  have hout : ¬ (35 ≤ (s.cpu (thr t)).pc ∧ (s.cpu (thr t)).pc ≤ 48) := by unfold masked at hum; omega
  have hf : frontT IPI (Model.step prog s (stub t) v) m' (Lstep s (stub t) L) t < frontT IPI s m L t := by
    have := front_unmasked (IPI := IPI) hum ((m t).getD 0)
    simp only [frontT, w0 h0, h0, ite_true, hout, ite_false, show ¬ ((0 : Nat) = 1) from by omega,
      show ¬ ((0 : Nat) = 2) from by omega, show ¬ ((0 : Nat) = 54) from by omega,
      show ¬ ((0 : Nat) = 55) from by omega, ne_eq, not_true_eq_false]
    unfold ARRIVE at this; omega
  exact (W_front (m := m) c1 c2 c1' c2' hLH hP (Nat.le_of_lt hf)).2 hf

end Pos

/-! ## The issuer's own part -/

section Issue
variable {n : Nat}

/-- The poll from its exchange (pc 34) with the chain budgeted, to the
loop's top again. -/
def POLL (n : Nat) : Nat := 7 + H * (n - 1)
/-- What the issuer has left once nothing is owed, at most. -/
def FIN (n : Nat) : Nat := 11 + H * (n - 1)
/-- The issue, pcs 3 to 30. -/
def ISSUE (n : Nat) : Nat := 19 + 14 * (n - 1)
/-- **The bound on a call**, in awaited steps. -/
def CALL (IPI n : Nat) : Nat := ISSUE n + (n - 1) * WAIT IPI n + FIN n

/-- The issue's loop body for mailbox `t`: the push, or the skip of the
issuer's own. -/
def body (i t : Nat) : Nat := if t = i then 4 else 13

/-- The issue's loop from its test (pc 15) with `t` next, to pc 29. -/
def loopR (i t on : Nat) : Nat := 2 + 14 * (on - t) - (if t ≤ i ∧ i < on then 9 else 0)

/-- The issue's remainder (xcall2_bound_sim.py's `issue_rem`), the
online count budgeted at `n` before its choice. -/
def issueR (n i : Nat) (c : Cpu) : Nat :=
  if c.pc ≤ 13 then 14 - c.pc + 1 + loopR i 0 n
  else if c.pc = 14 then 1 + loopR i 0 (c.l "online")
  else if c.pc = 15 then loopR i (c.l "t") (c.l "online")
  else if c.pc = 29 then 1
  else if c.pc = 16 ∨ c.pc = 17 then body i (c.l "t") - (c.pc - 16) + loopR i (c.l "t" + 1) (c.l "online")
  else if c.pc = 28 then 1 + loopR i (c.l "t") (c.l "online")
  else 29 - c.pc + loopR i (c.l "t" + 1) (c.l "online")

theorem c_lt_true (c : Cpu) (a b : Expr) : (Cond.eval c (.lt a b) = true) = (a.eval c < b.eval c) := by
  simp [Cond.eval]
theorem c_ne_true (c : Cpu) (a b : Expr) : (Cond.eval c (.ne a b) = true) = (a.eval c ≠ b.eval c) := by
  simp [Cond.eval]
theorem c_eq_true (c : Cpu) (a b : Expr) : (Cond.eval c (.eq a b) = true) = (a.eval c = b.eval c) := by
  simp [Cond.eval]
theorem c_and_true (c : Cpu) (a b : Cond) :
    (Cond.eval c (.and a b) = true) = (Cond.eval c a = true ∧ Cond.eval c b = true) := by
  simp [Cond.eval]

theorem loop_succ {i t on : Nat} (h : t < on) : loopR i t on = 1 + body i t + loopR i (t + 1) on := by
  unfold loopR body; split <;> split <;> split <;> omega

theorem loop_end {i t on : Nat} (h : ¬ t < on) : loopR i t on = 2 := by
  unfold loopR; split <;> omega

theorem loop_mono {i on n : Nat} (hi : i < n) (h : on ≤ n) : loopR i 0 on ≤ loopR i 0 n := by
  unfold loopR; split <;> split <;> omega

theorem issueR_three {i : Nat} (hi : i < n) {c : Cpu} (h : c.pc = 3) : issueR n i c = ISSUE n := by
  unfold issueR loopR ISSUE; simp only [h]; split <;> split <;> omega

theorem issue15 (i : Fin n) {s : Sys (n + n)} (v : Nat) (hp : (s.cpu (thr i)).pc = 15) :
    ((Model.step prog s (thr i) v).cpu (thr i)).pc ≤ 29 ∧
    issueR n i.val ((Model.step prog s (thr i) v).cpu (thr i)) < issueR n i.val (s.cpu (thr i)) := by
  step_simp hp prog_eq with [↓c_lt_true]
  split <;> rename_i hc <;> (try simp only [Expr.eval] at hc)
  · have := loop_succ (i := i.val) hc
    have hb : 4 ≤ body i.val ((s.cpu (thr i)).l "t") := by unfold body; split <;> omega
    simp [issueR, upd_apply, hp]; omega
  · have := loop_end (i := i.val) hc; simp [issueR, upd_apply, hp]; omega

theorem issue17 (i : Fin n) {s : Sys (n + n)} (v : Nat) (hid : (s.cpu (thr i)).id = i.val)
    (hp : (s.cpu (thr i)).pc = 17) :
    ((Model.step prog s (thr i) v).cpu (thr i)).pc ≤ 29 ∧
    issueR n i.val ((Model.step prog s (thr i) v).cpu (thr i)) < issueR n i.val (s.cpu (thr i)) := by
  have hb : 4 ≤ body i.val ((s.cpu (thr i)).l "t") := by unfold body; split <;> omega
  step_simp hp prog_eq with [↓c_and_true, ↓c_ne_true]
  split <;> rename_i hc <;> (try simp only [Expr.eval, hid] at hc)
  · have : body i.val ((s.cpu (thr i)).l "t") = 13 := by unfold body; simp [hc.1]
    simp [issueR, upd_apply, hp]; omega
  · simp [issueR, upd_apply, hp]; omega

set_option maxHeartbeats 4000000 in
/-- **The issue's step**: the issuer's own step at pcs 3 to 28 lowers
its remainder and stays in the issue; the online count it chooses at
pc 13 is at most `n`. -/
theorem issue_step (i : Fin n) {s : Sys (n + n)} (v : Nat) (hid : (s.cpu (thr i)).id = i.val)
    (hv : (s.cpu (thr i)).pc = 13 → v ≤ n) (h3 : 3 ≤ (s.cpu (thr i)).pc) (h28 : (s.cpu (thr i)).pc ≤ 28) :
    ((Model.step prog s (thr i) v).cpu (thr i)).pc ≤ 29 ∧
    issueR n i.val ((Model.step prog s (thr i) v).cpu (thr i)) < issueR n i.val (s.cpu (thr i)) := by
  have hi := i.isLt
  pc_cases (s.cpu (thr i)).pc : 3 .. 29 with hp
  all_goals first
    | omega
    | (step_simp hp prog_eq; simp [issueR, upd_apply, hp]; done)
    | (step_simp hp prog_eq; simp [issueR, upd_apply, hp]; omega)
    | (step_simp hp prog_eq
       have hv' := hv hp
       by_cases hv2 : v < 4097 <;> simp [issueR, upd_apply, hp, hv2]
       · have := loop_mono (i := i.val) hi hv'; omega
       · have := loop_mono (i := i.val) hi (on := 0) (by omega); omega)
    | (step_simp hp prog_eq
       have hb : 4 ≤ body i.val ((s.cpu (thr i)).l "t") := by unfold body; split <;> omega
       simp [issueR, upd_apply, hp]; omega)
    | exact issue15 i v hp
    | exact issue17 i v hid hp

end Issue

/-! ## The issuer's remainder once nothing is owed -/

section Fin
variable {n : Nat}

/-- The issuer's own remainder (xcall2_bound_sim.py's `fin_own`) from
its wait's pc, with `w` its own poll's walk. -/
def finC (n : Nat) (c : Cpu) (w : List (Nat × Nat)) : Nat :=
  if c.pc = 30 then 2
  else if c.pc = 31 then (if c.l "d" = c.l "k" then 1 else 3 + POLL n)
  else if c.pc ≤ 34 then 34 - c.pc + POLL n
  else if c.pc ≤ 48 then walkAll c w + 4
  else if c.pc = 49 then 4
  else if c.pc = 50 then 3
  else if c.l "d" = c.l "k" then 2 else 4 + POLL n

def finOwn (n : Nat) (s : Sys (n + n)) (L : Lists (n + n)) (i : Fin n) : Nat :=
  finC n (s.cpu (thr i)) (wT s L i)

theorem finC_pos (c : Cpu) (w : List (Nat × Nat)) : 1 ≤ finC n c w := by
  unfold finC walkAll POLL; (repeat' split) <;> omega

theorem sumC_wl_le {g : Store} {t : Nat} {c : Cpu} {D : List Nat}
    (hD : 35 ≤ dq c → dq c ≤ 44 → c.l "cur" ≠ 0 → D = c.l "cur" :: D.tail) :
    sumC (wl g t c D) ≤ 3 + H * D.length := by
  have h1 := fl_sum_le g t D
  have h2 := fl_sum_le g t D.tail
  rcases wl_cases g t c D with ⟨q1, q2, h0, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, _, e⟩ <;>
    rw [e] <;> (try simp only [sumC_cons, sumC_fl])
  · have hp := part_le g t c (dq c) q1
    have hl : D.length = D.tail.length + 1 := by rw [hD q1 q2 h0]; simp
    rw [hl, Nat.mul_succ]; omega
  · omega
  · omega
  · omega
  · simp [sumC]

/-- The issuer's own walk costs at most `3 + H (n - 1)`. -/
theorem wT_le (hn : n + n ≤ 4096) {s : Sys (n + n)} (h : IReach masked s) {L : Lists (n + n)}
    (hL : ListsOK (oldS s) L) (i : Fin n) : sumC (wT s L i) ≤ 3 + H * (n - 1) := by
  unfold wT
  by_cases hq : 35 ≤ dq (s.cpu (thr i))
  · have hm := lv_m hn h i (thr i) (Or.inl rfl) hq
    have hlen := (len_le hn h hL i).2 (thr i) (by rw [mb_old, hm])
    have := sumC_wl_le (g := s.g) (t := i.val) (fun h1 h2 h0 => ld_cons hL (thr i) ⟨h1, h2⟩ h0)
    have := Nat.mul_le_mul_left H hlen
    omega
  · rw [wl_out (by omega)]; simp [sumC]

theorem finC_le {c : Cpu} {w : List (Nat × Nat)} (hp : 30 ≤ c.pc) (hw : sumC w ≤ 3 + H * (n - 1)) :
    finC n c w ≤ FIN n := by
  unfold finC walkAll FIN POLL; (repeat' split) <;> omega

theorem finC_walk {c : Cpu} {w : List (Nat × Nat)} (h1 : 35 ≤ c.pc) (h2 : c.pc ≤ 48) :
    finC n c w = walkAll c w + 4 := by
  unfold finC; (repeat' split) <;> first | rfl | omega

theorem walkAll_le' (c : Cpu) (w : List (Nat × Nat)) : walkAll c w ≤ sumC w + 2 := by
  unfold walkAll; split <;> omega

section FinStep
variable {n : Nat} {IPI : Nat} {m : Sent n} {s : Sys (n + n)} {L : Lists (n + n)}

theorem fin31 (i : Fin n) (hp : (s.cpu (thr i)).pc = 31) (v : Nat) :
    ((Model.step prog s (thr i) v).cpu (thr i)).pc ≤ 51 →
    finOwn n (Model.step prog s (thr i) v) (Lstep s (thr i) L) i ≤ finOwn n s L i ∧
    (¬ Spin s.g i.val (s.cpu (thr i)) →
      finOwn n (Model.step prog s (thr i) v) (Lstep s (thr i) L) i < finOwn n s L i) := by
  step_simp hp prog_eq with [↓c_ne_true]
  intro h51
  split at h51 <;> rename_i hc
  · try simp only [Expr.eval] at hc
    simp [finOwn, finC, upd_apply, hp, hc, POLL]
  · simp [upd_apply] at h51

theorem fin34 (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) (i : Fin n) (hp : (s.cpu (thr i)).pc = 34) (v : Nat) :
    ((Model.step prog s (thr i) v).cpu (thr i)).pc ≤ 51 →
    finOwn n (Model.step prog s (thr i) v) (Lstep s (thr i) L) i ≤ finOwn n s L i ∧
    (¬ Spin s.g i.val (s.cpu (thr i)) →
      finOwn n (Model.step prog s (thr i) v) (Lstep s (thr i) L) i < finOwn n s L i) := by
  have h := ireach_of hr
  have hm := (h.mb hn i).1 (by omega) (by omega)
  have hLd : (Lstep s (thr i) L).LD (thr i) = L.LH i.val := by simp [Lstep, hp, ltake, hm]
  have f1 : ((Model.step prog s (thr i) v).cpu (thr i)).pc = 35 := by
    step_simp hp prog_eq; simp [upd_apply]
  have f2 : ((Model.step prog s (thr i) v).cpu (thr i)).l "cur" = s.g "head" i.val := by
    step_simp hp prog_eq; simp [upd_apply, hm]
  have f3 : ∀ y, (Model.step prog s (thr i) v).g "next" y = s.g "next" y := by
    intro y; step_simp hp prog_eq; simp [Store.set_def]
  intro _
  unfold finOwn
  rw [finC_walk (by omega) (by omega)]
  have hfc : finC n (s.cpu (thr i)) (wT s L i) = POLL n := by unfold finC; simp [hp]
  rw [hfc]
  unfold wT; rw [hLd]
  have hlen := (len_le hn h hL i).1
  have hsum : sumC (wl (Model.step prog s (thr i) v).g i.val ((Model.step prog s (thr i) v).cpu (thr i))
      (L.LH i.val)) ≤ H * (n - 1) := by
    by_cases hh0 : s.g "head" i.val = 0
    · have e : wl (Model.step prog s (thr i) v).g i.val ((Model.step prog s (thr i) v).cpu (thr i))
          (L.LH i.val) = [] := wl_nil (by simp [dq, f1, f2, hh0]) (by simp [dq, f1])
      rw [e]; simp [sumC]
    · have hD : L.LH i.val = s.g "head" i.val :: (L.LH i.val).tail := by
        have hc := hL.chH i.val; rw [oldS_g] at hc
        obtain ⟨_, L'', e, _, _⟩ := hc.uncons hh0; rw [e]; rfl
      rw [take_wl f3 (by simp [dq, f1]) (by rw [f2]; exact hh0) (by rw [f2]; exact hD), sumC_fl]
      exact Nat.le_trans (fl_sum_le _ _ _) (Nat.mul_le_mul_left H hlen)
  have hwa := walkAll_le' ((Model.step prog s (thr i) v).cpu (thr i))
    (wl (Model.step prog s (thr i) v).g i.val ((Model.step prog s (thr i) v).cpu (thr i)) (L.LH i.val))
  unfold POLL; exact ⟨by omega, fun _ => by omega⟩

set_option maxHeartbeats 4000000 in
/-- **The issuer's own step once nothing is owed** lowers its
remainder, or leaves it on a spin, or returns (pc 52). -/
theorem fin_self (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) (i : Fin n) (hi : 30 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 51)
    (hno : ∀ t, ¬ Owes s L i t) (v : Nat) :
    ((Model.step prog s (thr i) v).cpu (thr i)).pc ≤ 51 →
    finOwn n (Model.step prog s (thr i) v) (Lstep s (thr i) L) i ≤ finOwn n s L i ∧
    (¬ Spin s.g i.val (s.cpu (thr i)) →
      finOwn n (Model.step prog s (thr i) v) (Lstep s (thr i) L) i < finOwn n s L i) := by
  have h := ireach_of hr
  have hI := inv2 hn h.reach
  have hdone := done_eq hn hr hL hi hno
  have hrr : (s.cpu (thr i)).l "r" = i.val + 2 := by
    have := (hI.ini (thr i)).self (by rw [oldS_pc]; simp only [new2old]; (repeat' split) <;> omega)
    rw [oldS_l, oldS_id, ids2 hn h.reach] at this; exact this
  by_cases hw : 35 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 47
  · intro _
    have hq : 35 ≤ dq (s.cpu (thr i)) := by simp only [dq]; split <;> omega
    obtain ⟨_, _, hws⟩ := walk_step hn h hL i (thr i) (Or.inl rfl) hq v
    have hpc' := (walk_pc (s := s) (thr i) v).1 hw
    have hq0 : dq (s.cpu (thr i)) ≠ 0 := by omega
    unfold finOwn
    rw [finC_walk hpc'.1 hpc'.2, finC_walk hw.1 (by omega)]
    unfold wT
    have ha := walkAll_le' ((Model.step prog s (thr i) v).cpu (thr i))
      (wl (Model.step prog s (thr i) v).g i.val ((Model.step prog s (thr i) v).cpu (thr i))
        ((Lstep s (thr i) L).LD (thr i)))
    have hb : walkAll (s.cpu (thr i)) (wl s.g i.val (s.cpu (thr i)) (L.LD (thr i))) =
        sumC (wl s.g i.val (s.cpu (thr i)) (L.LD (thr i))) + 2 := by
      unfold walkAll; simp [hq0]
    rcases hws with hw' | ⟨he, hd0⟩
    · rcases hw'.sum_lt with hl | ⟨he, hs⟩
      · exact ⟨by omega, fun _ => by omega⟩
      · rw [he] at ha ⊢; exact ⟨by omega, fun hns => absurd hs hns⟩
    · have : walkAll ((Model.step prog s (thr i) v).cpu (thr i))
          (wl (Model.step prog s (thr i) v).g i.val ((Model.step prog s (thr i) v).cpu (thr i))
            ((Lstep s (thr i) L).LD (thr i))) = 1 := by unfold walkAll; simp [hd0]
      have h0 : sumC (wl s.g i.val (s.cpu (thr i)) (L.LD (thr i))) = 0 := by rw [he]; rfl
      exact ⟨by omega, fun _ => by omega⟩
  have hfin : ∀ (c : Cpu) (w w' : List (Nat × Nat)), finC n c w' = finC n c w ∨ 35 ≤ c.pc := by
    intro c w w'
    by_cases hc : 35 ≤ c.pc
    · exact Or.inr hc
    · left; unfold finC; (repeat' split) <;> first | rfl | omega
  pc_cases (s.cpu (thr i)).pc : 30 .. 52 with hp
  all_goals first
    | omega
    | (step_simp hp prog_eq; intro h51
       simp [finOwn, finC, upd_apply, hp, hrr, hdone, POLL]; done)
    | (step_simp hp prog_eq; intro h51
       simp [finOwn, finC, upd_apply, hp, hrr, hdone, POLL]; split <;> omega)
    | (step_simp hp prog_eq; intro _
       simp [finOwn, finC, upd_apply, hp, walkAll, dq]; done)
    | exact fin31 i hp v
    | exact fin34 hn hr hL i hp v

/-- **Another agent's step once nothing is owed** raises nothing, and
lowers the issuer's remainder if it is the linker its poll spins on. -/
theorem fin_other (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) (i : Fin n) (a : Fin (n + n)) (v : Nat) (ha : a ≠ thr i) :
    finOwn n (Model.step prog s a v) (Lstep s a L) i ≤ finOwn n s L i ∧
    (Res s i (thr i) a → finOwn n (Model.step prog s a v) (Lstep s a L) i < finOwn n s L i) := by
  have h := ireach_of hr
  have hR := h.reach
  have hI := inv2 hn hR
  have e1 : (Model.step prog s a v).cpu (thr i) = s.cpu (thr i) := step_other s a (thr i) v (Ne.symm ha)
  have hPT : PendLe (Model.step prog s a v).g s.g i.val (L.LD (thr i)) := by
    intro x hx h1
    rcases next_one hn hR a v _ h1 with h2 | ⟨hp21, hslot⟩
    · exact h2
    · exfalso
      have hini := hI.ini a
      have ht : (s.cpu a).l "t" < 4096 := by
        have k1 := hini.onl (by rw [oldS_pc]; simp [new2old, hp21])
        have k2 := hini.tlt (by rw [oldS_pc]; simp [new2old, hp21])
        rw [oldS_l] at k1; rw [oldS_l, oldS_l] at k2; omega
      have hx1 : x = (s.cpu a).l "r" := by omega
      have ht1 : i.val = (s.cpu a).l "t" := by omega
      refine hL.memP x i.val a (ld_on hn h hL i _ (Or.inl rfl) hx) ⟨?_, ?_, ?_, ?_⟩
      · rw [oldS_pc]; simp [new2old, hp21]
      · rw [oldS_pc]; simp [new2old, hp21]
      · rw [oldS_l]; exact hx1.symm
      · rw [oldS_l]; exact ht1.symm
  have hT : WLe (wT (Model.step prog s a v) (Lstep s a L) i) (wT s L i) := by
    unfold wT; rw [e1, LD_step _ _ _ _ (Ne.symm ha)]
    exact wl_le (fun h1 h2 h0 => ld_cons hL _ ⟨h1, h2⟩ h0) hPT
  have mono : ∀ (c : Cpu) (w' w : List (Nat × Nat)), WLe w' w → finC n c w' ≤ finC n c w := by
    intro c w' w hw
    have := walkAll_le_of (c := c) rfl hw
    unfold finC; (repeat' split) <;> omega
  unfold finOwn; rw [e1]
  refine ⟨mono _ _ _ hT, fun hres => ?_⟩
  rcases hres with ⟨hs, e⟩ | ⟨_, e⟩
  · have hm := lv_m hn h i (thr i) (Or.inl rfl) (by have := hs.1; omega)
    obtain ⟨i', e', h1, h2, h3, h4⟩ := pending_has_linker hn hR (thr i) ⟨by have := hs.1; omega,
      by have := hs.2.1; omega⟩ (by rw [hm]; exact hs.2.2.2)
    have : i' = a := Fin.ext (by omega)
    subst this
    have hc' : (Model.step prog s i' v).g "next" ((s.cpu (thr i)).l "cur" * 4096 + i.val) ≠ 1 := by
      step_simp h1 prog_eq; simp [Store.set_def, h2, h3, h4, hm]
    have h0 : (s.cpu (thr i)).l "cur" ≠ 0 := by omega
    have hlt := wl_lt_spin hPT hs h0 hc'
    have hq0 : dq (s.cpu (thr i)) ≠ 0 := by have := hs.1; omega
    have hpc : 35 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 48 := by
      have q1 := hs.1; have q2 := hs.2.1; have ht := (h.thrAt i).1
      revert q1 q2; simp only [dq]; (repeat' split) <;> omega
    rw [finC_walk hpc.1 hpc.2, finC_walk hpc.1 hpc.2]
    have := walkAll_lt_of (c := s.cpu (thr i)) rfl hq0 hlt
    unfold wT; rw [LD_step _ _ _ _ (Ne.symm ha), e1]
    omega
  · exact absurd e ha

end FinStep

end Fin

/-! ## The call's ranking -/

section Sum

/-- The sum of `f` below `k`. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumN f k + f k

theorem sumN_le {f g : Nat → Nat} : ∀ k, (∀ j, j < k → f j ≤ g j) → sumN f k ≤ sumN g k
  | 0, _ => Nat.le_refl _
  | k + 1, h => by
    have := sumN_le k (fun j hj => h j (by omega)); have := h k (by omega)
    simp only [sumN]; omega

theorem sumN_lt {f g : Nat → Nat} : ∀ k, (∀ j, j < k → f j ≤ g j) → ∀ j0, j0 < k → f j0 < g j0 →
    sumN f k < sumN g k
  | 0, _, _, h0, _ => absurd h0 (Nat.not_lt_zero _)
  | k + 1, h, j0, h0, hlt => by
    simp only [sumN]
    by_cases e : j0 = k
    · subst e; have := sumN_le j0 (fun j hj => h j (by omega)); omega
    · have := sumN_lt k (fun j hj => h j (by omega)) j0 (by omega) hlt; have := h k (by omega); omega

theorem sumN_ge {f : Nat → Nat} : ∀ k j0, j0 < k → f j0 ≤ sumN f k
  | 0, _, h0 => absurd h0 (Nat.not_lt_zero _)
  | k + 1, j0, h0 => by
    simp only [sumN]
    by_cases e : j0 = k
    · subst e; omega
    · have := sumN_ge (f := f) k j0 (by omega); omega

theorem sumN_bnd {f : Nat → Nat} {B : Nat} : ∀ k, (∀ j, j < k → f j ≤ B) → sumN f k ≤ k * B
  | 0, _ => by simp [sumN]
  | k + 1, h => by
    have := sumN_bnd k (fun j hj => h j (by omega)); have := h k (by omega)
    simp only [sumN, Nat.succ_mul]; omega

theorem sumN_bnd0 {f : Nat → Nat} {B : Nat} : ∀ k, (∀ j, j < k → f j ≤ B) → ∀ j0, j0 < k → f j0 = 0 →
    sumN f k + B ≤ k * B
  | 0, _, _, h0, _ => absurd h0 (Nat.not_lt_zero _)
  | k + 1, h, j0, h0, hz => by
    simp only [sumN, Nat.succ_mul]
    by_cases e : j0 = k
    · subst e; have := sumN_bnd j0 (fun j hj => h j (by omega)); omega
    · have := sumN_bnd0 k (fun j hj => h j (by omega)) j0 (by omega) hz; have := h k (by omega); omega

end Sum

section Rank
variable {n : Nat}

open Classical in
/-- Target `j`'s term of the wait: `W` while it owes the request. -/
noncomputable def term (IPI : Nat) (s : Sys (n + n)) (m : Sent n) (L : Lists (n + n)) (i : Fin n)
    (j : Nat) : Nat :=
  if h : j < n then (if Owes s L i ⟨j, h⟩ then W IPI s m L i ⟨j, h⟩ else 0) else 0

open Classical in
/-- **The call's ranking** (xcall2_bound_sim.py's `mu`): in the issue,
its remainder and each target budgeted at `WAIT`; in the wait, the
targets still owing their parts, or the issuer's own remainder once
none is. -/
noncomputable def mu (IPI : Nat) (i : Fin n) (s : Sys (n + n)) (m : Sent n) (L : Lists (n + n)) : Nat :=
  if (s.cpu (thr i)).pc < 30 then issueR n i.val (s.cpu (thr i)) + (n - 1) * WAIT IPI n + FIN n
  else if ∃ t, Owes s L i t then sumN (term IPI s m L i) n + FIN n
  else finOwn n s L i

/-- The awaited agents for target `t` (C2.4c's `Aw`), with the clock's
choice between the two levels read as both. -/
def AwX (s : Sys (n + n)) (L : Lists (n + n)) (i t : Fin n) (a : Fin (n + n)) : Prop :=
  if i.val + 2 ∈ (wT s L t).map Prod.fst then Res s t (thr t) a
  else if i.val + 2 ∈ (wS s L t).map Prod.fst then Res s t (stub t) a
  else if (s.cpu (stub t)).pc ≠ 0 then Res s t (stub t) a
  else if masked (s.cpu (thr t)).pc then Res s t (thr t) a
  else a = stub t ∨ a = thr t

/-- **The agents a call awaits**: in the issue, the issuer; in the
wait, any agent awaited for a target that still owes, or, once none
does, the issuer, or the linker its own poll spins on. -/
def AwC (i : Fin n) (s : Sys (n + n)) (a : Fin (n + n)) : Prop :=
  ((s.cpu (thr i)).pc < 30 ∧ a = thr i) ∨
  (30 ≤ (s.cpu (thr i)).pc ∧ ∃ L, ListsOK (oldS s) L ∧
    ((∃ t, Owes s L i t ∧ AwX s L i t a) ∨ ((∀ t, ¬ Owes s L i t) ∧ Res s i (thr i) a)))

/-- Issuer `i` is in its call: from pc 3 to the return (pc 52). -/
def InCall (i : Fin n) (s : Sys (n + n)) : Prop := 3 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 51

def CMeas (IPI : Nat) (i : Fin n) (m : Sent n) (s : Sys (n + n)) (r : Nat) : Prop :=
  ∃ L, ListsOK (oldS s) L ∧ r = mu IPI i s m L

/-- What `AwX` is: `Aw` for any clock, or one of the two levels while
`r` is on an unmasked CPU's mailbox with its stub idle. -/
theorem awx_cases {s : Sys (n + n)} {L : Lists (n + n)} {i t : Fin n} {a : Fin (n + n)}
    (hA : AwX s L i t a) :
    (∀ IPI m, Aw IPI s m L i t a) ∨
    ((i.val + 2 ∉ (wT s L t).map Prod.fst ∧ i.val + 2 ∉ (wS s L t).map Prod.fst ∧
      (s.cpu (stub t)).pc = 0 ∧ ¬ masked (s.cpu (thr t)).pc) ∧ (a = stub t ∨ a = thr t)) := by
  unfold AwX at hA
  by_cases c1 : i.val + 2 ∈ (wT s L t).map Prod.fst
  · simp only [c1, ite_true] at hA; left; intro IPI m; unfold Aw; simp only [c1, ite_true]; exact hA
  simp only [c1, ite_false] at hA
  by_cases c2 : i.val + 2 ∈ (wS s L t).map Prod.fst
  · simp only [c2, ite_true] at hA; left; intro IPI m; unfold Aw; simp only [c1, c2, ite_true, ite_false]
    exact hA
  simp only [c2, ite_false] at hA
  by_cases c3 : (s.cpu (stub t)).pc ≠ 0
  · simp only [c3, ite_true, ne_eq, not_false_eq_true] at hA; left; intro IPI m; unfold Aw
    simp only [c1, c2, c3, ite_true, ite_false, ne_eq, not_false_eq_true]; exact hA
  have c3' : (s.cpu (stub t)).pc = 0 := by omega
  simp only [c3, ite_false] at hA
  by_cases c4 : masked (s.cpu (thr t)).pc
  · simp only [c4, ite_true] at hA; left; intro IPI m; unfold Aw
    simp only [c1, c2, c3', c4, ite_true, ite_false, ne_eq, not_true_eq_false]; exact hA
  simp only [c4, ite_false] at hA
  exact Or.inr ⟨⟨c1, c2, c3', c4⟩, hA⟩

end Rank

/-! ## The ranking holds -/

section Step
variable {n : Nat} {IPI : Nat} {m m' : Sent n} {s : Sys (n + n)} {L : Lists (n + n)}

theorem ite_t {α : Type} {p : Prop} {_ : Decidable p} {a b : α} (h : p) : (if p then a else b) = a := by
  simp [h]
theorem ite_f {α : Type} {p : Prop} {_ : Decidable p} {a b : α} (h : ¬ p) : (if p then a else b) = b := by
  simp [h]

/-- The wait's steps stay in it or return (pcs 30 to 52). -/
def waitChk (p : Nat) (ins : Instr) : Bool :=
  ins.plain && (p < 30 || 51 < p || (ins.succs p).all (fun q => 30 ≤ q && q ≤ 52))

set_option maxRecDepth 8000 in
theorem waitTbl : (List.range 70).all (fun p => match prog[p]? with
    | some ins => waitChk p ins
    | none => false) = true := by
  rw [prog_eq]; decide +kernel

theorem wait_pc {M : Nat → Prop} (h : IReach M s) (a : Fin (n + n)) (v : Nat)
    (hi : 30 ≤ (s.cpu a).pc ∧ (s.cpu a).pc ≤ 51) :
    30 ≤ ((Model.step prog s a v).cpu a).pc ∧ ((Model.step prog s a v).cpu a).pc ≤ 52 := by
  have hlt := agent_lt h a
  have hall := List.all_eq_true.1 waitTbl _ (List.mem_range.2 hlt)
  rcases hins : prog[(s.cpu a).pc]? with _ | ins
  · rw [hins] at hall; simp at hall
  rw [hins] at hall
  simp only [waitChk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hall
  obtain ⟨hpl, (h1 | h1) | h1⟩ := hall
  · omega
  · omega
  · have := h1 _ (step_pc_succs (v := v) hins hpl); omega

/-- In the wait, the targets' parts are at most `WAIT` each, and the
issuer's own is none: their sum and one `WAIT` more are at most `n`
of them. -/
theorem sum_wait (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) (i : Fin n) :
    sumN (term IPI s m L i) n + WAIT IPI n ≤ n * WAIT IPI n := by
  have h := ireach_of hr
  refine sumN_bnd0 n (fun j hj => ?_) i.val i.isLt ?_
  · unfold term; simp only [hj, dite_true]
    split
    · exact W_wait hn hr hL (by assumption)
    · exact Nat.zero_le _
  · unfold term; simp only [i.isLt, dite_true, Fin.eta]
    split
    · exfalso; exact owes_ne hn h hL (by assumption) rfl
    · rfl

theorem wait_mul (W : Nat) (hn : 1 ≤ n) : (n - 1) * W + W = n * W := by
  have e : n = (n - 1) + 1 := by omega
  conv => rhs; rw [e]
  rw [Nat.succ_mul]

set_option maxHeartbeats 1000000 in
/-- **No allowed step raises the call's ranking, and an awaited one
lowers it**, while the call goes on. -/
theorem mu_step (hn : n + n ≤ 4096) (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s)
    (hL : ListsOK (oldS s) L) (i : Fin n) (hP : InCall i s) (a : Fin (n + n)) (v : Nat)
    (hok : (arrive IPI : Pace (n + n) (Sent n)).ok m s a v)
    (hnx : (arrive IPI : Pace (n + n) (Sent n)).next m s a v m')
    (hP' : InCall i (Model.step prog s a v)) :
    mu IPI i (Model.step prog s a v) m' (Lstep s a L) ≤ mu IPI i s m L ∧
    (AwC i s a → mu IPI i (Model.step prog s a v) m' (Lstep s a L) < mu IPI i s m L) := by
  have h := ireach_of hr
  have hr' : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m' (Model.step prog s a v) :=
    hr.next a v hok hnx
  have hL' := lists_step_irq hn h hL a v
  have huniq : ∀ L0, ListsOK (oldS s) L0 → L0 = L := fun L0 h0 => lists_unique hn h.reach h0 hL
  have hn1 : 1 ≤ n := by have := i.isLt; omega
  by_cases hp30 : (s.cpu (thr i)).pc < 30
  · -- the issue
    by_cases ha : a = thr i
    · subst ha
      have hid : (s.cpu (thr i)).id = i.val := ids2 hn h.reach (thr i)
      by_cases h29 : (s.cpu (thr i)).pc = 29
      · have hp' : ((Model.step prog s (thr i) v).cpu (thr i)).pc = 30 := by
          step_simp h29 prog_eq; simp [upd_apply]
        have hmu : mu IPI i s m L = 1 + (n - 1) * WAIT IPI n + FIN n := by
          simp [mu, hp30, issueR, h29]
        have hle : mu IPI i (Model.step prog s (thr i) v) m' (Lstep s (thr i) L) ≤
            (n - 1) * WAIT IPI n + FIN n := by
          unfold mu
          simp only [hp', show ¬ ((30 : Nat) < 30) from by omega, ite_false]
          split
          · have := sum_wait hn hr' hL' i
            have := wait_mul (WAIT IPI n) hn1
            omega
          · have := finC_le (n := n) (c := (Model.step prog s (thr i) v).cpu (thr i))
              (w := wT (Model.step prog s (thr i) v) (Lstep s (thr i) L) i) (by omega)
              (wT_le hn (ireach_of hr') hL' i)
            unfold finOwn; omega
        exact ⟨by omega, fun _ => by omega⟩
      · obtain ⟨hp', hlt⟩ := issue_step i v hid (fun e => hok.2.2 i rfl e) hP.1 (by omega)
        have e1 : ((Model.step prog s (thr i) v).cpu (thr i)).pc < 30 := by omega
        unfold mu; simp only [hp30, e1, ite_true]
        exact ⟨by omega, fun _ => by omega⟩
    · have e1 := step_other s a (thr i) v (Ne.symm ha)
      have e : mu IPI i (Model.step prog s a v) m' (Lstep s a L) = mu IPI i s m L := by
        unfold mu; rw [e1]; simp [hp30]
      refine ⟨Nat.le_of_eq e, fun hA => ?_⟩
      rcases hA with ⟨_, e⟩ | ⟨h30, _⟩
      · exact absurd e ha
      · omega
  -- the wait
  have hi : 30 ≤ (s.cpu (thr i)).pc ∧ (s.cpu (thr i)).pc ≤ 51 := ⟨by omega, hP.2⟩
  have hi' : 30 ≤ ((Model.step prog s a v).cpu (thr i)).pc := by
    by_cases ha : a = thr i
    · subst ha; exact (wait_pc h _ v hi).1
    · rw [step_other s a (thr i) v (Ne.symm ha)]; exact hi.1
  have hp30' : ¬ ((Model.step prog s a v).cpu (thr i)).pc < 30 := by omega
  have hfin' := finC_le (n := n) (c := (Model.step prog s a v).cpu (thr i))
    (w := wT (Model.step prog s a v) (Lstep s a L) i) hi' (wT_le hn (ireach_of hr') hL' i)
  by_cases hO : ∃ t, Owes s L i t
  · obtain ⟨t0, ho0⟩ := hO
    have hmu : mu IPI i s m L = sumN (term IPI s m L i) n + FIN n := by
      unfold mu; simp only [hp30, ite_false]; rw [ite_t ⟨t0, ho0⟩]
    have hterm : ∀ (t : Fin n), Owes s L i t → term IPI s m L i t.val = W IPI s m L i t := by
      intro t ht; unfold term; simp only [t.isLt, dite_true, Fin.eta, ht, ite_true]
    have hge : W IPI s m L i t0 + FIN n ≤ mu IPI i s m L := by
      rw [hmu]; have := sumN_ge (f := term IPI s m L i) n t0.val t0.isLt; rw [hterm t0 ho0] at this; omega
    have hW1 := W_pos (IPI := IPI) (s := s) (m := m) (L := L) i t0
    by_cases hO' : ∃ t, Owes (Model.step prog s a v) (Lstep s a L) i t
    · have hmu' : mu IPI i (Model.step prog s a v) m' (Lstep s a L) =
          sumN (term IPI (Model.step prog s a v) m' (Lstep s a L) i) n + FIN n := by
        unfold mu; simp only [hp30', ite_false]; rw [ite_t hO']
      have hle : ∀ j, j < n → term IPI (Model.step prog s a v) m' (Lstep s a L) i j ≤ term IPI s m L i j := by
        intro j hj
        unfold term; simp only [hj, dite_true]
        by_cases ho' : Owes (Model.step prog s a v) (Lstep s a L) i ⟨j, hj⟩
        · have ho := owes_back hn h hL hi a v ho'
          rw [ite_t ho', ite_t ho]
          exact (W_step hn hr hL hi ho a v hok hnx).1 ho'
        · rw [ite_f ho']; exact Nat.zero_le _
      refine ⟨by rw [hmu, hmu']; have := sumN_le n hle; omega, fun hA => ?_⟩
      rcases hA with ⟨h30, _⟩ | ⟨_, L0, hL0, hA⟩
      · omega
      rw [huniq L0 hL0] at hA
      rcases hA with ⟨t1, ho1, hx⟩ | ⟨hno, _⟩
      · have hlt1 : term IPI (Model.step prog s a v) m' (Lstep s a L) i t1.val < term IPI s m L i t1.val := by
          rw [hterm t1 ho1]
          unfold term; simp only [t1.isLt, dite_true, Fin.eta]
          by_cases ho1' : Owes (Model.step prog s a v) (Lstep s a L) i t1
          · rw [ite_t ho1']
            rcases awx_cases hx with hAw | ⟨⟨c1, c2, c3, c4⟩, hab⟩
            · exact (W_step hn hr hL hi ho1 a v hok hnx).2 (hAw IPI m) ho1'
            · have hrL : i.val + 2 ∈ L.LH t1.val := by
                rcases ho1 with e | e | e
                · exact absurd e c1
                · exact absurd e c2
                · exact e
              rcases hab with rfl | rfl
              · exact W_stub0 hn hr c3 c4 v
              · have hb : busy s t1 := ⟨head_ne hL hrL, c3⟩
                obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (busy_sent hr t1 hb)
                have hlt : ¬ IPI ≤ x := fun hge => c4 (hok.2.1 t1 rfl x hx hge hb)
                have hAw : Aw IPI s m L i t1 (thr t1) := by
                  unfold Aw; simp [c1, c2, c3, c4, hx, hlt]
                exact (W_step hn hr hL hi ho1 (thr t1) v hok hnx).2 hAw ho1'
          · rw [ite_f ho1']; exact W_pos i t1
        rw [hmu, hmu']; have := sumN_lt n hle t1.val t1.isLt hlt1; omega
      · exact absurd ho0 (hno t0)
    · have hmu' : mu IPI i (Model.step prog s a v) m' (Lstep s a L) =
          finOwn n (Model.step prog s a v) (Lstep s a L) i := by
        unfold mu; simp only [hp30', ite_false]; rw [ite_f hO']
      rw [hmu']; unfold finOwn; exact ⟨by omega, fun _ => by omega⟩
  · have hno : ∀ t, ¬ Owes s L i t := fun t ht => hO ⟨t, ht⟩
    have hO' : ¬ ∃ t, Owes (Model.step prog s a v) (Lstep s a L) i t :=
      fun ⟨t, ht⟩ => hno t (owes_back hn h hL hi a v ht)
    have hmu : mu IPI i s m L = finOwn n s L i := by
      unfold mu; simp only [hp30, ite_false]; rw [ite_f hO]
    have hmu' : mu IPI i (Model.step prog s a v) m' (Lstep s a L) =
        finOwn n (Model.step prog s a v) (Lstep s a L) i := by
      unfold mu; simp only [hp30', ite_false]; rw [ite_f hO']
    rw [hmu, hmu']
    have hres : AwC i s a → Res s i (thr i) a := by
      rintro (⟨h30, _⟩ | ⟨_, L0, hL0, hA⟩)
      · omega
      · rw [huniq L0 hL0] at hA
        rcases hA with ⟨t, ho, _⟩ | ⟨_, hr0⟩
        · exact absurd ho (hno t)
        · exact hr0
    by_cases ha : a = thr i
    · subst ha
      obtain ⟨f1, f2⟩ := fin_self hn hr hL i hi hno v hP'.2
      exact ⟨f1, fun hA => f2 (res_self hn h hL (Or.inl rfl) (hres hA))⟩
    · obtain ⟨f1, f2⟩ := fin_other hn hr hL i a v ha
      exact ⟨f1, fun hA => f2 (hres hA)⟩

end Step

/-! ## The theorems -/

section Main
variable {n : Nat} {IPI : Nat}

theorem call_ranked (hn : n + n ≤ 4096) (i : Fin n) :
    PRanked prog (arrive IPI) (fun _ => none) (init (n + n)) (InCall i) (AwC i) (CMeas IPI i) where
  pos := by
    intro m s r _ _ hm
    obtain ⟨L, _, rfl⟩ := hm
    unfold mu
    split
    · unfold FIN; omega
    split
    · unfold FIN; omega
    · unfold finOwn; exact finC_pos _ _
  step := by
    intro m m' s r a v hr hP hm hok hnx hP'
    obtain ⟨L, hL, rfl⟩ := hm
    obtain ⟨h1, h2⟩ := mu_step hn hr hL i hP a v hok hnx hP'
    exact ⟨_, ⟨_, lists_step_irq hn (ireach_of hr) hL a v, rfl⟩, h1, h2⟩

/-- **A cross-call returns within `CALL IPI n` awaited steps.** On every
schedule the discipline `arrive IPI` allows, from any state it reaches
where issuer `i`'s thread level starts a call (pc 3), the agents the
call awaits (`AwC`) take at most `CALL IPI n` steps between them before
the call returns (pc 52): `ISSUE n + (n - 1) * WAIT IPI n + FIN n`,
with `ISSUE n = 19 + 14 (n - 1)`, `WAIT IPI n = IPI + 32 (n - 2) + 21`
and `FIN n = 11 + 16 (n - 1)`. -/
theorem call_bounded (hn : n + n ≤ 4096) (i : Fin n) {m : Sent n} {s : Sys (n + n)}
    (hr : PReach prog (arrive IPI) (fun _ => none) (init (n + n)) m s) (h3 : (s.cpu (thr i)).pc = 3)
    {σ : Trace (n + n)} {c : Nat} (hd : Paced prog (arrive IPI) m s σ)
    (ha : Awaited prog (InCall i) (AwC i) s σ c) : c ≤ CALL IPI n := by
  obtain ⟨L, hL⟩ := lists_exist hn (ireach_of hr).reach
  have hb := (call_ranked hn i).bound hr ⟨L, hL, rfl⟩ hd ha
  have e : mu IPI i s m L = CALL IPI n := by
    unfold mu CALL
    simp only [h3, show (3 : Nat) < 30 from by omega, ite_true, issueR_three i.isLt h3]
  omega

end Main

/-! No `sorry` beneath the theorems. -/

/-- info: 'Concurrency.XCall2.call_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call_bounded

end Concurrency.XCall2
