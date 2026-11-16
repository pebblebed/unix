-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_wait
import model.Frame

/-!
# time/callout_pass.lean

What a CPU's list does while that CPU is in its pass (PLAN.md, t1):
the tools of time/callout_pass_rank.lean's two theorems, "the pass
ends" and "a due callout is run by the pass".

* `fore L x`: how many callouts of a list are at or past `x`, the
  part of the list a pass standing at `x` has not examined.
* `list_step`: one step of any CPU leaves a list as it was, or
  unlinks one callout from it, and then that CPU is inside the list's
  section; no step but a set by the list's own CPU links a callout
  into it (`h121`).
* `keeps`: the words each instruction writes, by a check of the
  program's text: who may write a list's head, its links, its cursor,
  a deadline, a tick count, a hint.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-! ## A list's part ahead of a place -/

/-- The callouts of `L` at `x` and past it: none if `x` is not on it. -/
def fore (L : List Nat) (x : Nat) : Nat := (L.dropWhile (fun a => a != x)).length

theorem fore_nil (x : Nat) : fore [] x = 0 := rfl

theorem fore_self (x : Nat) (L : List Nat) : fore (x :: L) x = L.length + 1 := by
  simp [fore]

theorem fore_ne {a x : Nat} (L : List Nat) (h : a ≠ x) : fore (a :: L) x = fore L x := by
  simp [fore, List.dropWhile_cons, h]

theorem fore_le : ∀ (L : List Nat) (x : Nat), fore L x ≤ L.length
  | [], _ => by simp [fore]
  | a :: L, x => by
    by_cases h : a = x
    · subst h; rw [fore_self]; simp
    · rw [fore_ne L h]; have := fore_le L x; simp; omega

/-- At a cut, what is ahead is the part after it. -/
theorem fore_cut : ∀ (A B : List Nat), (∀ a ∈ A, a ≠ head0 B) →
    fore (A ++ B) (head0 B) = B.length
  | [], [], _ => rfl
  | [], b :: r, _ => by simp only [List.nil_append, head0]; rw [fore_self]; simp
  | a :: A, B, h => by
    rw [List.cons_append, fore_ne _ (h a List.mem_cons_self)]
    exact fore_cut A B (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

/-- An unlink of a callout that is not the place leaves no more ahead
of it. -/
theorem fore_unlink {x p : Nat} (hx : x ≠ p) : ∀ (A B : List Nat),
    fore (A ++ B) p ≤ fore (A ++ x :: B) p
  | [], B => by simp only [List.nil_append]; rw [fore_ne B hx]; exact Nat.le_refl _
  | a :: A, B => by
    by_cases h : a = p
    · subst h; simp only [List.cons_append]; rw [fore_self, fore_self]; simp
    · simp only [List.cons_append]; rw [fore_ne _ h, fore_ne _ h]; exact fore_unlink hx A B

/-- A list of the invariant cut at a place: what is ahead is the part
after the cut. -/
theorem Inv.fore_of_cut {Q : Nat → List Nat} (h : Inv s Q) {q cu : Nat} {A B : List Nat}
    (hc : Cut (Q q) cu A B) : fore (Q q) cu = B.length := by
  obtain ⟨hQ, hcu⟩ := hc
  have hnd := h.nodup q
  have hnz : ∀ a ∈ Q q, a ≠ 0 := fun a ha => (h.chain q).mem_ne_zero ha
  rw [hQ] at hnd hnz
  rw [hQ, hcu]
  refine fore_cut A B (fun a ha he => ?_)
  cases B with
  | nil => exact hnz a (List.mem_append_left _ ha) he
  | cons b r =>
    simp only [head0] at he; subst he
    exact (List.nodup_append.1 hnd).2.2 a ha a List.mem_cons_self rfl

/-! ## Who writes what -/

/-- Every instruction but those at `ex` writes no word named `w`. -/
def keeps (w : String) (ex : List Nat) : Bool :=
  (List.range progL.length).all fun pc =>
    decide (pc ∈ ex) ||
    match progL[pc]? with
    | none => true
    | some ins =>
      match ins.wref? with
      | some r => r.name != w
      | none => true

theorem keeps_frame {w : String} {ex : List Nat} (hk : keeps w ex = true) (j : Fin n) (v : Nat)
    (hp : (s.cpu j).pc ∉ ex) (x : Nat) : (step prog s j v).g w x = s.g w x := by
  rcases hins : prog[(s.cpu j).pc]? with _ | ins
  · unfold step; rw [hins]
  · refine step_g_frame prog s j v hins (fun r hr ⟨e, _⟩ => ?_)
    rw [prog_eq] at hins
    have hlt : (s.cpu j).pc < progL.length := (List.getElem?_eq_some_iff.1 hins).1
    have := List.all_eq_true.1 hk _ (List.mem_range.2 hlt)
    simp only [hins, hr, ← e, hp, decide_false, bne_self_eq_false, Bool.false_or] at this
    exact absurd this (by decide)

set_option maxRecDepth 100000 in
theorem keeps_chead : keeps "chead" [54, 121, 152] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem keeps_cnext : keeps "cnext" [56, 115, 154] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem keeps_cscan : keeps "cscan" [52, 66, 149] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem keeps_dl : keeps "dl" [106] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem keeps_ticks : keeps "ticks" [4] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem keeps_cmin : keeps "cmin" [29, 41, 112] = true := by decide +kernel

/-- A store's step, its memory. -/
theorem step_store {j : Fin n} {v : Nat} {r : Ref} {e : Expr}
    (hi : prog[(s.cpu j).pc]? = some (.store r e)) :
    (step prog s j v).g = s.g.set r.name (r.eval (s.cpu j)) (e.eval (s.cpu j)) := by
  unfold step; rw [hi]; rfl

/-- The instruction at a pc, read from the listing. -/
theorem ins_at {j : Fin n} {p : Nat} (hp : (s.cpu j).pc = p) {ins : Instr}
    (he : progL[p]? = some ins) : prog[(s.cpu j).pc]? = some ins := by
  rw [hp, prog_eq]; exact he


/-- The instructions that assign a local `y` are those at `ex`, and
none switches: a check of the program's text. -/
def defCheck (y : String) (ex : List Nat) : Bool :=
  (List.range progL.length).all fun p =>
    decide (p ∈ ex) ||
    match progL[p]? with
    | none => true
    | some ins => ins.plain && ins.def? != some y

theorem keeps_local {y : String} {ex : List Nat} (hk : defCheck y ex = true) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc ∉ ex) : ((step prog s k v).cpu k).l y = (s.cpu k).l y := by
  rcases hins : prog[(s.cpu k).pc]? with _ | ins
  · simp only [step, hins]
  · have hins' := hins
    rw [prog_eq] at hins'
    have hlt : (s.cpu k).pc < progL.length := (List.getElem?_eq_some_iff.1 hins').1
    have := List.all_eq_true.1 hk _ (List.mem_range.2 hlt)
    simp only [hp, decide_false, Bool.false_or, hins', Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    refine step_keeps_local prog s k v hins (fun a b e => ?_) this.2
    subst e; simp [Instr.plain] at this

/-! ## A list across one step -/

/-- A step that writes neither a list's head nor the link of a
callout on it leaves the list as it was. -/
theorem list_same {Q Q' : Nat → List Nat} (h : Inv s Q) {s' : Sys n} (h' : Inv s' Q') (q : Nat)
    (hh : s'.g "chead" q = s.g "chead" q) (hnx : ∀ a ∈ Q q, s'.g "cnext" a = s.g "cnext" a) :
    Q' q = Q q := by
  have hc : Chain (Nxt s'.g) (s'.g "chead" q) (Q q) := by
    rw [hh]; exact (h.chain q).mono_on (fun a ha b hr => by unfold Nxt at *; rw [hnx a ha]; exact hr)
  exact (list_is h' hc).symm

/-- One callout unlinked from list `q` by CPU `j`, inside the list's
section, the list's cursor elsewhere. -/
def Unl (s : Sys n) (Q Q' : Nat → List Nat) (j : Fin n) (q : Nat) : Prop :=
  ∃ A x B, Q q = A ++ x :: B ∧ Q' q = A ++ B ∧ inCrit (s.cpu j) ∧ lq (s.cpu j) = q ∧
    s.g "cscan" q ≠ x ∧ (s.cpu j).l "nx" = head0 B ∧
    ((s.cpu j).pc = 54 ∨ (s.cpu j).pc = 56 ∨ (s.cpu j).pc = 152 ∨ (s.cpu j).pc = 154)

set_option maxHeartbeats 1600000 in
/-- **A list across one step of any CPU**: as it was, or one callout
unlinked by the holder of its lock. No step links a callout into it
but a set by the list's own CPU, which `h121` excludes. -/
theorem list_step {Q Q' : Nat → List Nat} (h : Inv s Q) (j : Fin n) (v : Nat)
    (h' : Inv (step prog s j v) Q') (q : Nat)
    (h121 : (s.cpu j).pc = 121 → (s.cpu j).l "me" ≠ q) :
    Q' q = Q q ∨ Unl s Q Q' j q := by
  have hc := h.cpu j
  by_cases hx : (s.cpu j).pc ∉ [54, 121, 152] ∧ (s.cpu j).pc ∉ [56, 115, 154]
  · left
    exact list_same h h' q (keeps_frame keeps_chead j v hx.1 q)
      (fun a _ => keeps_frame keeps_cnext j v hx.2 a)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, not_and, Classical.not_not] at hx
  by_cases h54 : (s.cpu j).pc = 54
  · have hg := step_store (v := v) (ins_at h54 rfl)
    simp only [Ref.at_name, Ref.eval_at, Expr.eval] at hg
    have hme := hc.me (by omega)
    by_cases hq : (s.cpu j).l "me" = q
    · right
      have hcrit : inCrit (s.cpu j) := Or.inl ⟨by omega, by omega⟩
      have hlq : lq (s.cpu j) = (s.cpu j).id := (lq_me (Or.inl (by omega))).trans hme
      have hon := hc.rcOn (by omega)
      have hpk := h.prev_ok j hcrit (by unfold prevWin; omega)
      rw [hlq] at hpk
      obtain ⟨A, B, hQ, hpvA, hnxB, -⟩ := h.at_gap hon hpk
      have hpv : (s.cpu j).l "pv" = last0 A := (hc.pPv (by omega)).trans hpvA
      have hnx : (s.cpu j).l "nx" = head0 B := (hc.pNx (by omega)).trans hnxB
      have hAnz : ∀ a ∈ A, a ≠ 0 := fun a ha =>
        (h.chain _).mem_ne_zero (hQ ▸ List.mem_append_left _ ha)
      have hA : A = [] := last0_nil hAnz (hpv ▸ hc.pHead h54)
      subst hA
      obtain ⟨l1, -, -, -⟩ := h.unlink_lists
        (g' := s.g.set "chead" ((s.cpu j).id) ((s.cpu j).l "nx")) hQ
        (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
        (by simp [Store.set_def, hnx]) (fun q hq => by simp [Store.set_def, hq])
        (fun a _ _ => by simp [Store.set_def]) (fun hA => absurd rfl hA)
      subst hq
      have e1 := list_is h' (c := (s.cpu j).id) (by rw [hg, hme]; exact l1 _)
      rw [setQ_same] at e1
      exact ⟨[], (s.cpu j).l "rc", B, hme ▸ hQ, hme ▸ e1.symm, hcrit, hlq.trans hme.symm,
        hme ▸ hc.pScNe (by omega), hnx, Or.inl h54⟩
    · left
      refine list_same h h' q (by rw [hg]; simp [Store.set_def, Ne.symm hq]) (fun a _ => ?_)
      rw [hg]; simp [Store.set_def]
  by_cases h121' : (s.cpu j).pc = 121
  · left
    have hg := step_store (v := v) (ins_at h121' rfl)
    simp only [Ref.at_name, Ref.eval_at, Expr.eval] at hg
    refine list_same h h' q (by rw [hg]; simp [Store.set_def, Ne.symm (h121 h121')]) (fun a _ => ?_)
    rw [hg]; simp [Store.set_def]
  by_cases h152 : (s.cpu j).pc = 152
  · have hg := step_store (v := v) (ins_at h152 rfl)
    simp only [Ref.at_name, Ref.eval_at, Expr.eval] at hg
    by_cases hq : (s.cpu j).l "cc" = q
    · right
      have hcrit : inCrit (s.cpu j) := Or.inr (Or.inr ⟨by omega, by omega⟩)
      have hlq : lq (s.cpu j) = (s.cpu j).l "cc" := lq_cc (by omega) (by omega)
      have hon := hc.cOn (by omega)
      have hpk := h.prev_ok j hcrit (by unfold prevWin; omega)
      rw [hlq] at hpk
      obtain ⟨A, B, hQ, hpvA, hnxB, -⟩ := h.at_gap hon hpk
      have hpv : (s.cpu j).l "pv" = last0 A := (hc.cPv (by omega)).trans hpvA
      have hnx : (s.cpu j).l "nx" = head0 B := (hc.cNx (by omega)).trans hnxB
      have hAnz : ∀ a ∈ A, a ≠ 0 := fun a ha =>
        (h.chain _).mem_ne_zero (hQ ▸ List.mem_append_left _ ha)
      have hA : A = [] := last0_nil hAnz (hpv ▸ hc.cPvH h152)
      subst hA
      obtain ⟨l1, -, -, -⟩ := h.unlink_lists
        (g' := s.g.set "chead" ((s.cpu j).l "cc") ((s.cpu j).l "nx")) hQ
        (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
        (by simp [Store.set_def, hnx]) (fun q hq => by simp [Store.set_def, hq])
        (fun a _ _ => by simp [Store.set_def]) (fun hA => absurd rfl hA)
      subst hq
      have e1 := list_is h' (c := (s.cpu j).l "cc") (by rw [hg]; exact l1 _)
      rw [setQ_same] at e1
      exact ⟨[], (s.cpu j).l "co", B, hQ, e1.symm, hcrit, hlq,
        hc.cScNe (by omega), hnx, Or.inr (Or.inr (Or.inl h152))⟩
    · left
      refine list_same h h' q (by rw [hg]; simp [Store.set_def, Ne.symm hq]) (fun a _ => ?_)
      rw [hg]; simp [Store.set_def]
  by_cases h115 : (s.cpu j).pc = 115
  · left
    have hg := step_store (v := v) (ins_at h115 rfl)
    simp only [Ref.at_name, Ref.eval_at, Expr.eval] at hg
    have hun := h.unlisted (h.setFresh j _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩ (by omega)).1
    refine list_same h h' q (by rw [hg]; simp [Store.set_def]) (fun a ha => ?_)
    rw [hg]; simp only [Store.set_def]
    have : a ≠ (s.cpu j).l "co" := fun e => hun q (e ▸ ha)
    simp [this]
  by_cases h56 : (s.cpu j).pc = 56
  · have hg := step_store (v := v) (ins_at h56 rfl)
    simp only [Ref.at_name, Ref.eval_at, Expr.eval] at hg
    have hme := hc.me (by omega)
    have hcrit : inCrit (s.cpu j) := Or.inl ⟨by omega, by omega⟩
    have hlq : lq (s.cpu j) = (s.cpu j).id := (lq_me (Or.inl (by omega))).trans hme
    have hon := hc.rcOn (by omega)
    have hpk := h.prev_ok j hcrit (by unfold prevWin; omega)
    rw [hlq] at hpk
    obtain ⟨A, B, hQ, hpvA, hnxB, -⟩ := h.at_gap hon hpk
    have hpv : (s.cpu j).l "pv" = last0 A := (hc.pPv (by omega)).trans hpvA
    have hnx : (s.cpu j).l "nx" = head0 B := (hc.pNx (by omega)).trans hnxB
    have hA : A ≠ [] := fun e => hc.pMid h56 (by rw [hpv, e]; rfl)
    have hpvm : (s.cpu j).l "pv" ∈ Q ((s.cpu j).id) := by
      rw [hQ, hpv]; exact List.mem_append_left _ (last0_mem hA)
    by_cases hq : (s.cpu j).id = q
    · right
      obtain ⟨l1, -, -, -⟩ := h.unlink_lists
        (g' := s.g.set "cnext" ((s.cpu j).l "pv") ((s.cpu j).l "nx")) hQ
        (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
        (by simp [Store.set_def, hA]) (fun q hq => by simp [Store.set_def])
        (fun a _ hne => by simp [Store.set_def, hpv, hne]) (fun _ => by simp [Store.set_def, hpv, hnx])
      subst hq
      have e1 := list_is h' (c := (s.cpu j).id) (by rw [hg]; exact l1 _)
      rw [setQ_same] at e1
      exact ⟨A, (s.cpu j).l "rc", B, hQ, e1.symm, hcrit, hlq,
        hme ▸ hc.pScNe (by omega), hnx, Or.inr (Or.inl h56)⟩
    · left
      refine list_same h h' q (by rw [hg]; simp [Store.set_def]) (fun a ha => ?_)
      rw [hg]; simp only [Store.set_def]
      have : a ≠ (s.cpu j).l "pv" := fun e => hq (h.list_of hpvm (e ▸ ha))
      simp [this]
  have h154 : (s.cpu j).pc = 154 := by omega
  have hg := step_store (v := v) (ins_at h154 rfl)
  simp only [Ref.at_name, Ref.eval_at, Expr.eval] at hg
  have hcrit : inCrit (s.cpu j) := Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hlq : lq (s.cpu j) = (s.cpu j).l "cc" := lq_cc (by omega) (by omega)
  have hon := hc.cOn (by omega)
  have hpk := h.prev_ok j hcrit (by unfold prevWin; omega)
  rw [hlq] at hpk
  obtain ⟨A, B, hQ, hpvA, hnxB, -⟩ := h.at_gap hon hpk
  have hpv : (s.cpu j).l "pv" = last0 A := (hc.cPv (by omega)).trans hpvA
  have hnx : (s.cpu j).l "nx" = head0 B := (hc.cNx (by omega)).trans hnxB
  have hA : A ≠ [] := fun e => hc.cPvM h154 (by rw [hpv, e]; rfl)
  have hpvm : (s.cpu j).l "pv" ∈ Q ((s.cpu j).l "cc") := by
    rw [hQ, hpv]; exact List.mem_append_left _ (last0_mem hA)
  by_cases hq : (s.cpu j).l "cc" = q
  · right
    obtain ⟨l1, -, -, -⟩ := h.unlink_lists
      (g' := s.g.set "cnext" ((s.cpu j).l "pv") ((s.cpu j).l "nx")) hQ
      (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
      (by simp [Store.set_def, hA]) (fun q hq => by simp [Store.set_def])
      (fun a _ hne => by simp [Store.set_def, hpv, hne]) (fun _ => by simp [Store.set_def, hpv, hnx])
    subst hq
    have e1 := list_is h' (c := (s.cpu j).l "cc") (by rw [hg]; exact l1 _)
    rw [setQ_same] at e1
    exact ⟨A, (s.cpu j).l "co", B, hQ, e1.symm, hcrit, hlq,
      hc.cScNe (by omega), hnx, Or.inr (Or.inr (Or.inr h154))⟩
  · left
    refine list_same h h' q (by rw [hg]; simp [Store.set_def]) (fun a ha => ?_)
    rw [hg]; simp only [Store.set_def]
    have : a ≠ (s.cpu j).l "pv" := fun e => hq (h.list_of hpvm (e ▸ ha))
    simp [this]

end Time.Callout
