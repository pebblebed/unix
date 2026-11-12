-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.xcall2_lists
import model.Lag
import model.Sim

/-!
# concurrency/xcall2_owe.lean

An `owe` word that reads 1 has its request on a list (PLAN.md, "In
flight", row C2, grain C2.4d; the decision is "Cross-calls, realised",
the owner's of 2026-11-12). xcall.lean's `ListsOK.memO` says one way:
a request on a mailbox (on its list, or on the private chain of an
agent draining it) is owed by that mailbox. Grain C2.4d needs the other
way, so that in the wait a request that is on no list is owed by no
mailbox, and the count (xcall.lean's `count_eq`) then says the
acknowledgements are all made. `OweP s L`:

* if `owe[ρ * 4096 + j]` reads 1, then `ρ` is on mailbox `j` under the
  lists `L`, or its initiator has counted `j` and not yet pushed it
  (xcall.lean's `prep`, pcs 19 to 22).

On xcall.lean's program, for any number of agents up to 4096, by cases
on the pc (`owe_step`): an instruction that writes no `owe` word, keeps
the agent's mailbox while its chain is not empty and keeps a counted
request's `r` and `t` while it moves inside the count is a frame
(`owe_frame`, checked of every such pc by `decide`, `oweTbl`); the six
others are the count (pc 18, which makes the agent `prep`), the push
(22, which puts the request on the list), the two exchanges (33 and 53,
which move a list to a chain) and the two handlers' runs (43 and 63,
which clear the word with the chain's head). The lists after a step
are xcall2_lists.lean's `LstepO`, so `owe_reach` holds of every list
witness. `owe2` reads it at xcall2.lean's pcs, through xcall2_lists.lean's
`oldS`.

Assumptions: xcall.lean's, unchanged; at most 4096 agents. SC.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.XCall2
open Model
open Concurrency.XCall (Lists ListsOK Inv prep mb droot)

section Owe
variable {N : Nat}

/-- An `owe` word that reads 1 has its request on that mailbox, or its
initiator between the count and the push. -/
def OweP (s : Sys N) (L : Lists N) : Prop :=
  ∀ ρ j, j < 4096 → s.g "owe" (ρ * 4096 + j) = 1 → L.on s ρ j ∨ ∃ c, prep (s.cpu c) ρ j

/-- The pcs whose step is not a frame for `OweP`. -/
def oweSpecial (p : Nat) : Bool := p == 18 || p == 22 || p == 33 || p == 53 || p == 43 || p == 63

/-- What a frame pc does not do: write an `owe` word, assign `m` (but
at pcs 32 and 52, where the chain is empty), or, inside the count,
leave it other than to the next pc or assign `r` or `t`. -/
def oweChk (p : Nat) (ins : Instr) : Bool :=
  oweSpecial p ||
  (ins.plain && ins.wref?.all (fun r => r.name != "owe") &&
    (ins.def? != some "m" || p == 32 || p == 52) &&
    (p < 19 || 21 < p || (ins.succs p == [p + 1] && ins.def? != some "r" && ins.def? != some "t")))

set_option maxRecDepth 8000 in
theorem oweTbl : (List.range 68).all (fun p => match XCall.prog[p]? with
    | some ins => oweChk p ins
    | none => false) = true := by
  rw [XCall.prog_eq]; decide +kernel

theorem on_congr {s s' : Sys N} {L : Lists N} (hm : ∀ c, mb (s'.cpu c) = mb (s.cpu c)) {ρ j : Nat}
    (h : L.on s ρ j) : L.on s' ρ j := by
  rcases h with hx | ⟨c, hc, hx⟩
  · exact Or.inl hx
  · exact Or.inr ⟨c, by rw [hm c]; exact hc, hx⟩

/-- Another agent's step leaves this one as it was. -/
theorem stepO_other (s : Sys N) {k c : Fin N} (v : Nat) (h : c ≠ k) :
    (Model.step XCall.prog s k v).cpu c = s.cpu c := by
  unfold Model.step; split <;> simp [upd_apply, h]

/-- An agent outside its drain has an empty chain. -/
theorem ld_out {s : Sys N} {L : Lists N} (hL : ListsOK s L) (k : Fin N) (h0 : droot (s.cpu k) = 0) :
    L.LD k = [] := by
  have hc := hL.chD k; rw [h0] at hc; exact hc.zero

/-- **A frame pc keeps `OweP`.** -/
theorem owe_frame {s : Sys N} {L : Lists N} (hL : ListsOK s L) (ho : OweP s L) (k : Fin N) (v : Nat)
    {ins : Instr} (hins : XCall.prog[(s.cpu k).pc]? = some ins)
    (hc : oweChk (s.cpu k).pc ins = true) (hsp : oweSpecial (s.cpu k).pc = false) :
    OweP (Model.step XCall.prog s k v) L := by
  simp only [oweChk, hsp, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hpl, hw⟩, hm⟩, hpr⟩ := hc
  have hsw : ∀ a b, ins ≠ Instr.switch a b := fun a b e => by subst e; simp [Instr.plain] at hpl
  have howe : ∀ x, (Model.step XCall.prog s k v).g "owe" x = s.g "owe" x := fun x =>
    step_g_frame _ _ _ _ hins (fun r hr ⟨e, _⟩ => by
      rw [hr] at hw; simp only [Option.all_some, bne_iff_ne, ne_eq] at hw; exact hw e.symm)
  have hmb : ∀ c, L.LD c ≠ [] → mb ((Model.step XCall.prog s k v).cpu c) = mb (s.cpu c) := by
    intro c hne
    by_cases hck : c = k
    · subst hck
      by_cases hdm : ins.def? = some "m"
      · exfalso
        have hp : (s.cpu c).pc = 32 ∨ (s.cpu c).pc = 52 := by
          rcases hm with (h | h) | h
          · exact absurd hdm h
          · exact Or.inl h
          · exact Or.inr h
        exact hne (ld_out hL c (by rcases hp with e | e <;> simp [droot, XCall.dq, e]))
      · unfold mb; exact step_keeps_local _ _ _ _ hins hsw (fun e => hdm e)
    · unfold mb; rw [stepO_other _ _ hck]
  intro ρ j hj h1
  rw [howe] at h1
  rcases ho ρ j hj h1 with hon | ⟨c, hpc⟩
  · left
    rcases hon with hx | ⟨c, hcm, hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨c, by rw [hmb c (List.ne_nil_of_mem hx)]; exact hcm, hx⟩
  · right; refine ⟨c, ?_⟩
    by_cases hck : c = k
    · subst hck
      obtain ⟨h19, h22, hr, ht⟩ := hpc
      have h22' : (s.cpu c).pc ≠ 22 := fun e => by simp [oweSpecial, e] at hsp
      rcases hpr with (h | h) | ⟨⟨hsu, hdr⟩, hdt⟩
      · omega
      · omega
      have hs := step_pc_succs (v := v) hins hpl
      rw [hsu] at hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [step_keeps_local _ _ _ _ hins hsw (fun e => hdr e)]; exact hr
      · rw [step_keeps_local _ _ _ _ hins hsw (fun e => hdt e)]; exact ht
    · rw [stepO_other _ _ hck]; exact hpc

/-- The count (pc 18): the word it sets is the agent's own, now `prep`. -/
theorem owe_count {s : Sys N} {L : Lists N} (h : Inv s) (ho : OweP s L) (k : Fin N) (v : Nat)
    (hp : (s.cpu k).pc = 18) : OweP (Model.step XCall.prog s k v) L := by
  have hi := h.ini k
  have ht : (s.cpu k).l "t" < 4096 := by have := hi.onl (by omega); have := hi.tlt (by omega); omega
  step_simp hp XCall.prog_eq
  intro ρ j hj h1
  by_cases he : ρ * 4096 + j = (s.cpu k).l "r" * 4096 + (s.cpu k).l "t"
  · right; refine ⟨k, ?_⟩
    simp only [prep, upd_same]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · simp only [Store.set_def, he, and_false, ite_false] at h1
    rcases ho ρ j hj h1 with hon | ⟨c, hpc⟩
    · left; exact on_congr (fun c => by by_cases hck : c = k <;> simp [mb, upd_apply, hck]) hon
    · right; refine ⟨c, ?_⟩
      by_cases hck : c = k
      · subst hck; simp only [prep] at hpc; omega
      · simpa [upd_apply, hck] using hpc

/-- The push (pc 22): the request counted is on the list now. -/
theorem owe_push {s : Sys N} {L : Lists N} (ho : OweP s L) (k : Fin N) (v : Nat)
    (hp : (s.cpu k).pc = 22) :
    OweP (Model.step XCall.prog s k v) (lpush L ((s.cpu k).l "t") ((s.cpu k).l "r")) := by
  step_simp hp XCall.prog_eq
  intro ρ j hj h1
  simp only [Store.set_def, String.reduceEq, false_and, ite_false] at h1
  rcases ho ρ j hj h1 with hon | ⟨c, hpc⟩
  · left; rcases hon with hx | ⟨c, hc, hx⟩
    · left; simp only [lpush]; split <;> simp [hx]
    · right; refine ⟨c, ?_, hx⟩
      by_cases hck : c = k
      · subst hck; simpa [mb, upd_apply] using hc
      · simpa [mb, upd_apply, hck] using hc
  · by_cases hck : c = k
    · subst hck
      obtain ⟨_, _, hr, ht⟩ := hpc
      left; left; simp [lpush, ← ht, ← hr]
    · right; exact ⟨c, by simpa [upd_apply, hck] using hpc⟩

/-- A drain's exchange (pcs 33 and 53): the mailbox's list is the
agent's chain now. -/
theorem owe_take {s : Sys N} {L : Lists N} (hL : ListsOK s L) (ho : OweP s L) (k : Fin N) (v : Nat)
    (hp : (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 53) :
    OweP (Model.step XCall.prog s k v) (ltake L k ((s.cpu k).l "m")) := by
  have hLD : L.LD k = [] := ld_out hL k (by rcases hp with e | e <;> simp [droot, XCall.dq, e])
  have key : ∀ (g' : Store) (c' : Cpu), (∀ x, g' "owe" x = s.g "owe" x) →
      c'.l "m" = (s.cpu k).l "m" → ¬ (19 ≤ c'.pc ∧ c'.pc ≤ 22) →
      OweP { s with g := g', cpu := upd s.cpu k c' } (ltake L k ((s.cpu k).l "m")) := by
    intro g' c' hg hm hc
    intro ρ j hj h1
    simp only at h1 ⊢
    rw [hg] at h1
    rcases ho ρ j hj h1 with hon | ⟨c, hpc⟩
    · left; rcases hon with hx | ⟨c, hcm, hx⟩
      · by_cases hj' : j = (s.cpu k).l "m"
        · right; refine ⟨k, ?_, ?_⟩
          · simp [mb, upd_apply, hm, hj']
          · simp [ltake, ← hj', hx]
        · left; simp [ltake, hj', hx]
      · by_cases hck : c = k
        · subst hck; rw [hLD] at hx; simp at hx
        · right; exact ⟨c, by simpa [mb, upd_apply, hck] using hcm, by simp [ltake, hck, hx]⟩
    · right; refine ⟨c, ?_⟩
      by_cases hck : c = k
      · subst hck; simp only [prep] at hpc; rcases hp with e | e <;> omega
      · simpa [upd_apply, hck] using hpc
  rcases hp with hp | hp
  · step_simp hp XCall.prog_eq
    exact key _ _ (fun x => by simp [Store.set_def]) (by simp [upd_apply]) (by simp)
  · step_simp hp XCall.prog_eq
    exact key _ _ (fun x => by simp [Store.set_def]) (by simp [upd_apply]) (by simp)

/-- A handler's run (pcs 43 and 63): the word cleared is the chain's
head's, which leaves the chain. -/
theorem owe_run {s : Sys N} {L : Lists N} (h : Inv s) (hL : ListsOK s L) (ho : OweP s L) (k : Fin N)
    (v : Nat) (hp : (s.cpu k).pc = 43 ∨ (s.cpu k).pc = 63) :
    OweP (Model.step XCall.prog s k v) (ldrop L k) := by
  have hd := h.drn k
  have hq : XCall.dq (s.cpu k) = 43 := by rcases hp with e | e <;> simp [XCall.dq, e]
  have hm : (s.cpu k).l "m" < 4096 := hd.mlt (by omega)
  have h0 : (s.cpu k).l "cur" ≠ 0 := hd.cur0 (by omega)
  have hD : L.LD k = (s.cpu k).l "cur" :: (L.LD k).tail := by
    have hc := hL.chD k
    have e : droot (s.cpu k) = (s.cpu k).l "cur" := by simp [droot, hq]
    rw [e] at hc
    obtain ⟨_, L', e, _, _⟩ := hc.uncons h0
    rw [e]; rfl
  have key : ∀ (g' : Store) (c' : Cpu),
      (∀ x, g' "owe" x = if x = (s.cpu k).l "cur" * 4096 + (s.cpu k).l "m" then 0 else s.g "owe" x) →
      c'.l "m" = (s.cpu k).l "m" → ¬ (19 ≤ c'.pc ∧ c'.pc ≤ 22) →
      OweP { s with g := g', cpu := upd s.cpu k c' } (ldrop L k) := by
    intro g' c' hg hmc hc
    intro ρ j hj h1
    simp only [hg] at h1
    split at h1
    · simp at h1
    rename_i hne
    rcases ho ρ j hj h1 with hon | ⟨c, hpc⟩
    · left; rcases hon with hx | ⟨c, hcm, hx⟩
      · left; simpa [ldrop] using hx
      · right
        by_cases hck : c = k
        · subst hck
          refine ⟨c, by simpa [mb, upd_apply, hmc] using hcm, ?_⟩
          rw [hD] at hx
          rcases List.mem_cons.1 hx with e | e
          · exfalso; apply hne; simp only [mb] at hcm; rw [e, ← hcm]
          · simpa [ldrop] using e
        · exact ⟨c, by simpa [mb, upd_apply, hck] using hcm, by simpa [ldrop, hck] using hx⟩
    · right; refine ⟨c, ?_⟩
      by_cases hck : c = k
      · subst hck; simp only [prep] at hpc; rcases hp with e | e <;> omega
      · simpa [upd_apply, hck] using hpc
  rcases hp with hp | hp
  · step_simp hp XCall.prog_eq
    exact key _ _ (fun x => by simp only [Store.set_def]; split <;> simp_all) (by simp [upd_apply]) (by simp)
  · step_simp hp XCall.prog_eq
    exact key _ _ (fun x => by simp only [Store.set_def]; split <;> simp_all) (by simp [upd_apply]) (by simp)

/-- **`OweP` after a step**, of the lists after it. -/
theorem owe_stepO {s : Sys N} {L : Lists N} (h : Inv s) (hL : ListsOK s L) (ho : OweP s L)
    (k : Fin N) (v : Nat) : OweP (Model.step XCall.prog s k v) (LstepO s k L) := by
  by_cases h18 : (s.cpu k).pc = 18
  · have e : LstepO s k L = L := by simp [LstepO, h18]
    rw [e]; exact owe_count h ho k v h18
  by_cases h22 : (s.cpu k).pc = 22
  · have e : LstepO s k L = lpush L ((s.cpu k).l "t") ((s.cpu k).l "r") := by simp [LstepO, h22]
    rw [e]; exact owe_push ho k v h22
  by_cases h33 : (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 53
  · have e : LstepO s k L = ltake L k ((s.cpu k).l "m") := by simp [LstepO, h22, h33]
    rw [e]; exact owe_take hL ho k v h33
  by_cases h43 : (s.cpu k).pc = 43 ∨ (s.cpu k).pc = 63
  · have e : LstepO s k L = ldrop L k := by simp [LstepO, h22, h33, h43]
    rw [e]; exact owe_run h hL ho k v h43
  have e : LstepO s k L = L := by simp [LstepO, h22, h33, h43]
  rw [e]
  have hsp : oweSpecial (s.cpu k).pc = false := by
    simp only [oweSpecial, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega
  by_cases hlt : (s.cpu k).pc < 68
  · have hall := List.all_eq_true.1 oweTbl _ (List.mem_range.2 hlt)
    rcases hins : XCall.prog[(s.cpu k).pc]? with _ | ins
    · rw [hins] at hall; simp at hall
    · rw [hins] at hall
      exact owe_frame hL ho k v hins hall hsp
  · have hnone : XCall.prog[(s.cpu k).pc]? = none := by
      rw [XCall.prog_eq]; apply List.getElem?_eq_none; simp; omega
    simp only [Model.step, hnone]; exact ho

/-- **`OweP` holds of every list witness** of every state xcall.lean's
program reaches. -/
theorem owe_reach (hn : N ≤ 4096) {s : Sys N} (h : Reach XCall.prog (init N) s) :
    ∀ L, ListsOK s L → OweP s L := by
  refine (Reach.inv (P := fun s => Inv s ∧ ∀ L, ListsOK s L → OweP s L)
    ⟨XCall.Inv.init N, fun L _ ρ j _ h1 => by simp [Model.init] at h1⟩ ?_ h).2
  intro s k v ⟨hI, ho⟩
  have hI' := XCall.Inv.step hn s k v hI
  refine ⟨hI', fun L' hL' => ?_⟩
  obtain ⟨L, hL⟩ := hI.lists
  have hQ := lists_stepO hn hI hL k v
  rw [Chains.eq hI' hQ (lists_chains hL')]
  exact owe_stepO hI hL (ho L hL) k v

/-- `OweP` at xcall2.lean's pcs: of every state it reaches, seen as
xcall.lean's (`oldS`). -/
theorem owe2 (hn : N ≤ 4096) {s : Sys N} (h : Reach prog (init N) s) {L : Lists N}
    (hL : ListsOK (oldS s) L) : OweP (oldS s) L :=
  owe_reach hn (reach_oldS h) L hL

end Owe

/-! No `sorry` beneath the theorems. -/

/-- info: 'Concurrency.XCall2.owe2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owe2

end Concurrency.XCall2
