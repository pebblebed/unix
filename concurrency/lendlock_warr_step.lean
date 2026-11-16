-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_warr

/-!
# concurrency/lendlock_warr_step.lean

The step theorem of lendlock_warr.lean's `Xa`, of
concurrency/lendlock.lean's listing (PLAN.md, "G8h"):
lend_walk2_warr_step.lean's cases at this listing's pcs. 312 of the
351 instructions keep the invariant by lendlock_warr.lean's table
(`Xa.table`); the 39 here are a case each over that module's frame
lemmas: the thread's own scan and the store of its level (50 to 62,
77), the lenders' counts and words (117 to 147, 323 to 330), the
waive (134, 135), the witness's way to the raise (159 to 191), the
raise (212), the writes of `on` (38, 279) and of a base (4).

What each case reads of the state before is `XPre`: the layers
proved of the listing (PLAN.md, "G8a" to "G8f", and lendlock_move.
lean's), the count's (`EpInv`) and the hop's (`WHop`).

The cases the family has not: the comparison is one branch on two
tests (178), where the family's `prog` has two and a map; the move's
own test (191), which lendlock_move.lean's `upq` decides; and the
release's lend to the thread it popped (324, 329, 330) is of a thread
whose `on` word the pop has cleared (`popped_on`), where the family
reads its own clause `tWk`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Concurrency.LendLock
open Model
open Concurrency.LendWalk2.Base (lk lockSum)

variable {n : Nat} {s : Sys n}
variable {F F' : Fin n → Nat → Prop} {T T' : Nat → Prop} {Lv Lv' : Fin n → Nat → Prop}

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-! ## The cases: helpers -/

set_option hygiene false in
/-- The stepping CPU's own clauses, where its new pc has none. -/
macro "xl_vac" : tactic => `(tactic| (
  intro _ _
  refine ⟨?_, ?_, ?_⟩ <;> simp [wants, upd_same]))

/-- The discharges of `Xa.frame` that say nothing at this pc. -/
macro "xl_on" : tactic => `(tactic| (first | rfl | (funext y; simp [Store.set_def])))
macro "xl_tp" : tactic => `(tactic| (intro w _; first | rfl | simp [Store.set_def]))
macro "xl_base" : tactic => `(tactic| (intro w _; first | rfl | simp [Store.set_def]))
macro "xl_inh" : tactic => `(tactic| (
  intro j b _ _ hi _
  exact ⟨by first | exact hi | simpa [Store.set_def] using hi, by first | rfl | simp [Store.set_def]⟩))
macro "xl_bk" : tactic => `(tactic| (
  intro w _ _ _ _; exact Or.inl (by first | rfl | simp [Store.set_def])))
macro "xl_no" : tactic => `(tactic| simp)
macro "xl_r" : tactic => `(tactic| (
  intro j _ _ _ r
  first | (have := r.pc; simp at this; done) | (simp [RShape, wLate] at r; done)))
set_option hygiene false in
macro "xl_a" : tactic => `(tactic| (intro w q _ _ a; exact absurd a (by rw [hp]; decide)))
set_option hygiene false in
macro "xl_w" : tactic => `(tactic| (
  intro w b q _ _ _ _ _ wt _ p124
  first | omega | (have := wt.pc; omega)))

set_option hygiene false in
/-- A walker at 124 to 157 stays the witness it was. -/
macro "xl_w1" : tactic => `(tactic| (
  intro w b q _ _ _ _ _ wt f _
  obtain ⟨w1, w2, w3, w4⟩ := wt
  exact ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2, by simpa [upd_apply] using w3,
    Or.inl (by simp [wEarly])⟩, H.fk _ w2 f, by simp⟩))

set_option hygiene false in
/-- A witness past its read of its thread's lock stays one. -/
macro "xl_wl" : tactic => `(tactic| (
  obtain ⟨w1, w2, w3, w4⟩ := wt
  have hl2 : (s.cpu k).l "l2" = s.g "on" (w.val + 1) := by rcases w4 with a | a | a <;> omega
  exact ⟨⟨w1, w2, w3, Or.inr (Or.inl ⟨by simp [wLate], hl2⟩)⟩, H.fk _ w2 f, by simp⟩))

/-! ## The thread's own scan -/

/-- A base is chosen: of a thread enrolled nowhere. -/
theorem x_at_4 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 4) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (P.asl k hne).1; omega

  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (fun w hw => ?_) (by xl_inh)
      (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w) (fun hw _ => absurd hoff hw)
  have hne : w.val ≠ k.val := fun e => hw (by rw [e]; exact hoff)
  simp [Store.set_def, hid, hne]

theorem x_at_50 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 50) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hself := (P.inv.cpu k).selfId (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (by xl_inh)
      (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w) (fun _ _ => ?_)
  refine ⟨?_, ?_, ?_⟩ <;> simp [wants, upd_same, upd_apply, hself, hid]

theorem x_at_53 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 53) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have ht := (P.ep k).tS (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (by xl_inh)
      (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w) (fun hw hTw => ?_)
  have old := h.ex k hw (hT' _ hTw)
  have hb := old.bs (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simp [upd_same, upd_apply]; exact hb
  · simp [upd_same, upd_apply, ht, hid]
  · simp [wants, upd_same]

/-- The scan reads `lent`: a count that differs from `back` is a
record's, a lender's, or a lowering walker's. -/
theorem x_at_54 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 54) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have ht := (P.ep k).tS (by omega)
  have hqb := (P.inv.cpu k).qB (by omega)
  have hbb : (s.cpu k).l "b" < 4 := by
    simpa [NPRIO, Concurrency.Lend.NPRIO] using (P.inv.cpu k).bB (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (by xl_inh)
      (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w) (fun hw hTw => ?_)
  have hT := hT' _ hTw
  have old := h.ex k hw hT
  have hb := old.bs (by omega)
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · simp [upd_same, upd_apply]; exact hb
  · simp [upd_same]
  · have hq' : (s.cpu k).l "bk" ≠ s.g "lent" ((k.val + 1) * 4 + (s.cpu k).l "q") ∧
        q = (s.cpu k).l "q" := by
      simpa [wants, upd_same, upd_apply, ht, hid] using hq
    obtain ⟨hne, hqe⟩ := hq'
    rw [hqe]
    rcases old.bk hp with hbk | hbk
    · -- the count differs from `back`: someone holds it
      have hc := P.cnt.cnt (k.val + 1) ((s.cpu k).l "q") (by omega) (by omega)
      rw [← hbk] at hc
      by_cases hls : lockSum s.g (k.val + 1) ((s.cpu k).l "q") NLOCKS = 0
      · have hcs : cpuSum s.cpu (J (k.val + 1) ((s.cpu k).l "q")) ≠ 0 := by omega
        obtain ⟨c, hJ⟩ := w_cpuSum_pos hcs
        have hck : c ≠ k := fun e => by
          rw [e] at hJ; simp [J, hp] at hJ
        have hidc := P.inv.ids c
        unfold J at hJ
        split at hJ
        · rename_i hJ'
          rcases hJ' with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
          · refine Or.inr (Or.inl ⟨c, ?_, ?_, ?_⟩)
            · show wjA (upd s.cpu k _ c).pc
              rw [upd_ne _ _ _ _ hck]; exact a1
            · show (upd s.cpu k _ c).l "t" = _
              rw [upd_ne _ _ _ _ hck]; exact a2.symm
            · show (upd s.cpu k _ c).l "p" = _
              rw [upd_ne _ _ _ _ hck]; exact a3.symm
          · rcases a1 with a1 | a1 | a1 | a1 | a1
            · exfalso
              have e1 := (P.cand.cpu c).tSelf (Or.inl ⟨by omega, by omega⟩)
              exact hck (Fin.ext (by omega))
            · -- a walker has lowered the loan and owes the count back
              have hx := (P.inv.cpu c).xB (by omega)
              have htsx := (P.fin.cpu c).tsX (by omega)
              have hmine := (P.cov.cpu c).mine (Or.inl ⟨by omega, by omega⟩)
              have hto := (P.cand.cpu c).tO (Or.inl ⟨by omega, by omega⟩)
              have hte := (P.cov.cpu c).tepEq (Or.inr (Or.inl a1))
              have hpe := h.pe c (by omega)
              rw [htsx] at hmine hte
              refine Or.inr (Or.inr ⟨(s.cpu c).l "x", c, hx.1, hx.2, by show s.g "inh" _ = _; omega,
                by show s.g "tepri" _ < _; omega, ?_, H.fo c _ hck (by omega), ?_⟩)
              · show WWit (s.g "on") (s.g "tepri") (upd s.cpu k _ c) _ _
                rw [upd_ne _ _ _ _ hck]
                exact ⟨rfl, by omega, by omega, Or.inl ⟨Or.inr (by omega), by omega⟩⟩
              · show 124 ≤ (upd s.cpu k _ c).pc
                rw [upd_ne _ _ _ _ hck]; omega
            · exact absurd (Or.inr ⟨by omega, by omega⟩) (P.cov.cpu c).never
            · exfalso
              have e1 := (P.cand.cpu c).tSelf (Or.inr ⟨by omega, by omega⟩)
              exact hck (Fin.ext (by omega))
            · exfalso
              have e0 := popped_on P.pop c (by omega)
              rw [← a2] at e0; exact hw e0
          · exact absurd (h.owed c k a1 a2.symm hw) hT
        · exact absurd rfl hJ
      · obtain ⟨b, b1, b2, b3, b4⟩ := w_lockSum_pos _ _ _ _ hls
        exact Or.inl (Or.inr ⟨b, b1, b2, b3, b4⟩)
    · exact Or.inr (Or.inr (hbk.keep k _ _ (fun b bi => ⟨bi, rfl⟩) rfl (fun c hc => H.fa' h39 c k hc)
        (fun b _ _ _ _ p124 => by omega)))

theorem x_at_55 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 55) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (by xl_inh)
      (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w) (fun hw hTw => ?_)
    have old := h.ex k hw (hT' _ hTw)
    have hb := old.bs (by omega)
    have hne : (s.cpu k).l "bk" ≠ (s.cpu k).l "ln" := by simpa using hc
    have hwq := old.warr ((s.cpu k).l "q") (Or.inl ⟨hp, hne, rfl⟩)
    refine ⟨fun _ => by simpa [upd_same] using hb, by simp [upd_same], fun q hq => ?_⟩
    have hq' : q = (s.cpu k).l "q" := by simpa [wants, upd_same] using hq
    rw [hq']
    exact hwq.quiet k _ _ rfl rfl rfl rfl (fun c hc => H.fa' h39 c k hc) (by rw [hp]; decide) (by omega)
  · refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (by xl_inh)
      (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w) (fun hw hTw => ?_)
    have old := h.ex k hw (hT' _ hTw)
    have hb := old.bs (by omega)
    exact ⟨fun _ => by simpa [upd_same] using hb, by simp [upd_same], by simp [wants, upd_same]⟩

theorem x_at_56 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 56) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (by xl_inh)
      (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w) (fun hw hTw => ?_)
  have old := h.ex k hw (hT' _ hTw)
  have hb := old.bs (by omega)
  have hwq := old.warr ((s.cpu k).l "q") (Or.inr (Or.inl ⟨hp, rfl⟩))
  refine ⟨fun _ => by simpa [upd_same, upd_apply] using hb, by simp [upd_same], fun q hq => ?_⟩
  have hq' : q = (s.cpu k).l "q" := by simpa [wants, upd_same, upd_apply] using hq
  rw [hq']
  exact hwq.quiet k _ _ rfl rfl rfl rfl (fun c hc => H.fa' h39 c k hc) (by rw [hp]; decide) (by omega)

theorem x_at_61 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 61) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (by xl_inh)
      (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w) (fun hw hTw => ?_)
  have old := h.ex k hw (hT' _ hTw)
  have hb := old.bs (by omega)
  refine ⟨by simp [upd_same], by simp [upd_same], fun q hq => ?_⟩
  have hq' : q = (s.cpu k).l "b" := by simpa [wants, upd_same, upd_apply] using hq
  rw [hq', hb]
  exact Or.inl (Or.inl rfl)

theorem x_at_62 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 62) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (by xl_inh)
      (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w) (fun hw hTw => ?_)
  have old := h.ex k hw (hT' _ hTw)
  have hwq := old.warr ((s.cpu k).l "r") (Or.inr (Or.inr (Or.inl ⟨Or.inr hp, rfl⟩)))
  refine ⟨by simp [upd_same], by simp [upd_same], fun q hq => ?_⟩
  have hq' : q = (s.cpu k).l "r" := by simpa [wants, upd_same, upd_apply] using hq
  rw [hq']
  exact hwq.quiet k _ _ rfl rfl rfl rfl (fun c hc => H.fa' h39 c k hc) (by rw [hp]; decide) (by omega)

/-- The level is stored: it is the level in hand. -/
theorem x_at_77 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 77) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hself := (P.inv.cpu k).selfId (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (fun w hw => ?_) (by xl_base) (by xl_inh)
      (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w) (fun hw hTw => ?_)
  · have hne : w.val ≠ k.val := fun e => hw (Fin.ext e)
    simp [Store.set_def, hself, hid, hne]
  · have old := h.ex k hw (hT' _ hTw)
    have hwq := old.warr ((s.cpu k).l "p")
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, rfl⟩))))
    refine ⟨by simp [upd_same], by simp [upd_same], fun q hq => ?_⟩
    have hq' : q = (s.cpu k).l "p" := by
      simpa [wants, upd_same, Store.set_def, hself, hid] using hq
    rw [hq']
    exact hwq.quiet k _ _ (by xl_on) (by xl_on) (by xl_on) (by xl_on) (fun c hc => H.fa' h39 c k hc) (by rw [hp]; decide)
      (by omega)

/-! ## lend_return -/

/-- The block gives back its own loan at the lock it enrols on: no
walker's loan to it stands there, the lock being the one it sleeps
on. -/
theorem x_at_47 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 47) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hts := (P.fin.cpu k).tsBlk (by omega)
  have hi1 := (P.cov.cpu k).iRd (by omega)
  have hi2 := (P.cov.cpu k).iMine (by omega)
  have hi3 := (P.cand.cpu k).tSelf (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (fun j b hon hT hi hx => ?_)
      (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w) (by xl_vac)
  by_cases hb : b = (s.cpu k).l "ts"
  · exfalso
    have hjk : j = k := Fin.ext (by rw [hb] at hi; omega)
    rcases hx with hx | ⟨c, r, ex⟩
    · exact hx hjk
    · rw [hjk] at r hon
      have hl := (P.asl k hon).2
      have h2 := (P.ord c).l2Above (by have := r.pc; omega)
      have r2 := r.2.1
      omega
  · exact ⟨by simpa [Store.set_def, hb] using hi, by simp [Store.set_def]⟩

theorem x_at_48 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 48) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hi3 := (P.cand.cpu k).tSelf (by omega)
  have heB := (P.cnt.cpu k).eB (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (by xl_inh)
    (fun w hwk _ _ hw54 => Or.inl ?_) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w)
    (by xl_vac)
  have hqb := (P.inv.cpu w).qB (by omega)
  have hbb : (s.cpu w).l "b" < 4 := by
    simpa [NPRIO, Concurrency.Lend.NPRIO] using (P.inv.cpu w).bB (by omega)
  have hne : w.val ≠ k.val := fun e => hwk (Fin.ext e)
  have hidx : (w.val + 1) * 4 + (s.cpu w).l "q" ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
  simp [Store.set_def, hidx]

theorem x_at_256 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 256) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (P.asl k hne).1; omega
  have hi1 := (P.cov.cpu k).iRd (by omega)
  have hi2 := (P.cov.cpu k).iMine (by omega)
  have hi3 := (P.cand.cpu k).tSelf (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (fun j b hon hT hi hx => ?_)
      (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w)
    (fun hw _ => absurd hoff hw)
  by_cases hb : b = (s.cpu k).l "ts"
  · exfalso
    have hjk : j = k := Fin.ext (by rw [hb] at hi; omega)
    rw [hjk] at hon; exact hon hoff
  · exact ⟨by simpa [Store.set_def, hb] using hi, by simp [Store.set_def]⟩

theorem x_at_257 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 257) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hi3 := (P.cand.cpu k).tSelf (by omega)
  have heB := (P.cnt.cpu k).eB (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (by xl_inh)
    (fun w hwk _ _ hw54 => Or.inl ?_) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w)
    (fun hw _ => ?_)
  · have hqb := (P.inv.cpu w).qB (by omega)
    have hbb : (s.cpu w).l "b" < 4 := by
      simpa [NPRIO, Concurrency.Lend.NPRIO] using (P.inv.cpu w).bB (by omega)
    have hne : w.val ≠ k.val := fun e => hwk (Fin.ext e)
    have hidx : (w.val + 1) * 4 + (s.cpu w).l "q" ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by
      omega
    simp [Store.set_def, hidx]
  · have := (P.asl k hw).1; omega

/-! ## The lenders -/

theorem x_at_117 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 117) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hts := (P.fin.cpu k).tsX (by omega)
  have h0 := (P.cov.cpu k).none (by omega)
  rw [hts] at h0
  step_simp hp prog_eq
  refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => by simp [Store.set_def]) (by xl_base)
    (fun j b _ _ hi => ?_) (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r)
    (fun w q _ _ _ t p => ?_) (by xl_w)
  · have hb : b ≠ (s.cpu k).l "x" := fun e => by rw [e, h0] at hi; omega
    exact ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def, hts, hb]⟩
  · exact Or.inl ⟨by simp [wjA], by simpa [upd_apply] using t, by simpa [upd_apply] using p⟩

theorem x_at_146 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 146) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hts := (P.fin.cpu k).tsX (by omega)
  have h0 := (P.cov.cpu k).none (by omega)
  rw [hts] at h0
  step_simp hp prog_eq
  refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => by simp [Store.set_def]) (by xl_base)
    (fun j b _ _ hi => ?_) (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r)
    (fun w q _ _ _ t p => ?_) (fun w b q _ _ _ bi _ wt _ _ => ?_)
  · have hb : b ≠ (s.cpu k).l "x" := fun e => by rw [e, h0] at hi; omega
    exact ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def, hts, hb]⟩
  · exact Or.inl ⟨by simp [wjA], by simpa [upd_apply] using t, by simpa [upd_apply] using p⟩
  · have := wt.1
    rw [← this, h0] at bi; omega

theorem x_at_118 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 118) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hts := (P.fin.cpu k).tsX (by omega)
  have h0 := (P.cov.cpu k).none (by omega)
  have hte := (P.cov.cpu k).tepEq (by omega)
  have hto := (P.cand.cpu k).tO (by omega)
  have hx := (P.inv.cpu k).xB (by omega)
  rw [hts] at h0 hte
  step_simp hp prog_eq
  refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => by simp [Store.set_def]) (by xl_base)
    (fun j b _ _ hi => ?_) (by xl_bk) (by xl_no) (by xl_no)
    (fun _ => Or.inr (by simpa [upd_apply] using h0)) (by xl_r)
    (fun w q _ _ _ t p => ?_) (by xl_w)
  · have hb : b ≠ (s.cpu k).l "x" := fun e => by rw [e, h0] at hi; omega
    exact ⟨by simpa [Store.set_def, hts, hb] using hi, by simp [Store.set_def]⟩
  · exact Or.inr (Or.inr ⟨(s.cpu k).l "x", hx.1, hx.2, by simp [Store.set_def, hts, t],
      by simp [Store.set_def]; omega⟩)

theorem x_at_147 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 147) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hts := (P.fin.cpu k).tsX (by omega)
  have h0 := (P.cov.cpu k).none (by omega)
  have hte := (P.cov.cpu k).tepEq (by omega)
  have hto := (P.cand.cpu k).tO (by omega)
  have hx := (P.inv.cpu k).xB (by omega)
  rw [hts] at h0 hte
  step_simp hp prog_eq
  refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => by simp [Store.set_def]) (by xl_base)
    (fun j b _ _ hi => ?_) (by xl_bk) (by xl_no) (by xl_no)
    (by xl_no) (by xl_r)
    (fun w q _ _ _ t p => ?_) (fun w b q _ _ _ bi _ wt _ _ => ?_)
  · have hb : b ≠ (s.cpu k).l "x" := fun e => by rw [e, h0] at hi; omega
    exact ⟨by simpa [Store.set_def, hts, hb] using hi, by simp [Store.set_def]⟩
  · exact Or.inr (Or.inr ⟨(s.cpu k).l "x", hx.1, hx.2, by simp [Store.set_def, hts, t],
      by simp [Store.set_def]; omega⟩)
  · have := wt.1
    rw [← this, h0] at bi; omega

theorem x_at_121 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 121) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  step_simp hp prog_eq
  split <;> rename_i hc
  · have hlt : (s.cpu k).l "p" < (s.cpu k).l "e" := of_decide_eq_true hc
    refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => rfl) (by xl_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by xl_bk) (fun _ => hlt) (by xl_no) (by xl_no) (by xl_r) (by xl_a)
      (by xl_w)
  · refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => rfl) (by xl_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a)
      (by xl_w)

/-- A lowering: a warrant by the record's old level becomes the
lowering walker's, which is then at 124. -/
theorem x_at_123 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 123) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hts := (P.fin.cpu k).tsX (by omega)
  have hmine := (P.cov.cpu k).mine (by omega)
  have hto := (P.cand.cpu k).tO (by omega)
  have her := (P.cov.cpu k).eRd (by omega)
  have hpe := h.pe k (by omega)
  have hx := (P.inv.cpu k).xB (by omega)
  rw [hts] at hmine her
  step_simp hp prog_eq
  refine ⟨fun c => ?_, ?_, ?_, fun w hw hTw => ?_⟩
  · by_cases e : c = k
    · rw [e]; simp only [upd_same]; intro _; simpa [upd_apply] using hpe
    · simp only [upd_ne _ _ _ _ e]; exact h.pe c
  · exact h.owed.wr k _ _ (fun j a => by simpa [Store.set_def] using a) hTk (by xl_no)
  · refine h.stands.wr k _ _ H.lv
      (fun j a b _ => ⟨by simpa [Store.set_def] using a, hT' _ b, by simp [Store.set_def]⟩)
      (fun j b _ _ hi _ => ⟨by simpa [Store.set_def] using hi, ?_⟩) (by xl_no) (by xl_r)
    by_cases hb : b = (s.cpu k).l "x"
    · simp [Store.set_def, hts, hb]; omega
    · simp [Store.set_def, hts, hb]
  · have hw0 : s.g "on" (w.val + 1) ≠ 0 := by simpa [Store.set_def] using hw
    have old := h.ex w hw0 (hT' _ hTw)
    refine old.stepQ k _ _ (by omega) (by simp) (by simp [Store.set_def]) (by simp [Store.set_def])
      (by xl_on) (fun q a => ?_) (fun q a => ?_)
    · exact Hopw.lower k _ _ ((s.cpu k).l "x") hx.1 hx.2 (by xl_on) (by xl_on)
        (fun y hy => by simp [Store.set_def, hts, hy]) (by simp [Store.set_def, hts]; omega) (fun c hc => H.fa' h39 c w hc)
        (by omega)
        (fun hi => ⟨⟨by simp [upd_apply], by simp [upd_apply]; omega,
          by simp [Store.set_def, upd_apply, hts], Or.inl (by simp [wEarly])⟩, H.fn (by omega) _,
          by simp⟩) (Or.inl a)
    · exact Warr.lower k _ _ ((s.cpu k).l "x") hx.1 hx.2 (by xl_on) (by xl_on) (by xl_on)
        (fun y hy => by simp [Store.set_def, hts, hy]) (by simp [Store.set_def, hts]; omega) (fun c hc => H.fa' h39 c w hc)
        (by omega)
        (fun hi => ⟨⟨by simp [upd_apply], by simp [upd_apply]; omega,
          by simp [Store.set_def, upd_apply, hts], Or.inl (by simp [wEarly])⟩, H.fn (by omega) _,
          by simp⟩)
        (fun _ t p => ⟨by omega, by simp [Store.set_def, hts]; omega⟩) a

/-- The old level is given back after a lowering: a scan that reads
`back` now stale has the lowering walker for its witness. -/
theorem x_at_124 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 124) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hts := (P.fin.cpu k).tsX (by omega)
  have hmine := (P.cov.cpu k).mine (by omega)
  have hto := (P.cand.cpu k).tO (by omega)
  have hte := (P.cov.cpu k).tepEq (by omega)
  have hpe := h.pe k (by omega)
  have heB := (P.cnt.cpu k).eB (by omega)
  have hx := (P.inv.cpu k).xB (by omega)
  rw [hts] at hmine hte
  step_simp hp prog_eq
  refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => by simp [Store.set_def]) (by xl_base)
    (fun j b _ _ hi => ⟨by first | exact hi | simpa [Store.set_def] using hi,
      by first | rfl | simp [Store.set_def]⟩)
    (fun w hwk hw hTw hw54 => ?_) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w1)
  have hqb := (P.inv.cpu w).qB (by omega)
  have hbb : (s.cpu w).l "b" < 4 := by
    simpa [NPRIO, Concurrency.Lend.NPRIO] using (P.inv.cpu w).bB (by omega)
  by_cases e : (s.cpu k).l "t" = w.val + 1 ∧ (s.cpu k).l "e" = (s.cpu w).l "q"
  · refine Or.inr ⟨(s.cpu k).l "x", k, hx.1, hx.2, ?_, ?_, ?_, H.fn (by omega) _, ?_⟩
    · simp [Store.set_def]; omega
    · simp [Store.set_def]; omega
    · simp only [upd_same]
      exact ⟨by simp [upd_apply], by simp [upd_apply]; omega,
        by simp [Store.set_def, upd_apply]; omega, Or.inl (by simp [wEarly])⟩
    · simp [upd_same]
  · have hidx : (w.val + 1) * 4 + (s.cpu w).l "q" ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by
      omega
    exact Or.inl (by simp [Store.set_def, hidx])

/-- The waive: the thread it takes the loan from is marked. -/
theorem x_at_134 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 134) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hts := (P.fin.cpu k).tsX (by omega)
  have hi0 := (P.cov.cpu k).iRd (by omega)
  have hT134 := H.t134 hp
  step_simp hp prog_eq
  refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => by simp [Store.set_def]) (by xl_base)
    (fun j b _ hT hi => ?_) (by xl_bk) (by xl_no) (fun _ => Or.inr (fun j hj => ?_)) (by xl_no) (by xl_r)
    (by xl_a) (by xl_w1)
  · have hb : b ≠ (s.cpu k).l "x" := fun e => hT (by rw [e] at hi; rw [← hi]; exact hT134)
    exact ⟨by simpa [Store.set_def, hts, hb] using hi, by simp [Store.set_def]⟩
  · have e : (s.cpu k).l "i" = j.val + 1 := by simpa [upd_apply] using hj
    rw [← e, hi0, hts]; exact hT134

theorem x_at_135 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 135) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have heB := (P.cnt.cpu k).eB (by omega)
  step_simp hp prog_eq
  refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => by simp [Store.set_def]) (by xl_base)
    (fun j b _ _ hi => ⟨by first | exact hi | simpa [Store.set_def] using hi,
      by first | rfl | simp [Store.set_def]⟩)
    (fun w hwk hw hTw hw54 => ?_) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w1)
  have hqb := (P.inv.cpu w).qB (by omega)
  have hbb : (s.cpu w).l "b" < 4 := by
    simpa [NPRIO, Concurrency.Lend.NPRIO] using (P.inv.cpu w).bB (by omega)
  by_cases e : (s.cpu k).l "i" = w.val + 1
  · exact absurd (hTk _ (h.owed k w hp e hw)) hTw
  · have hidx : (w.val + 1) * 4 + (s.cpu w).l "q" ≠ (s.cpu k).l "i" * 4 + (s.cpu k).l "e" := by
      omega
    exact Or.inl (by simp [Store.set_def, hidx])

theorem x_at_323 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 323) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (P.asl k hne).1; omega
  have h0 := (P.cov.cpu k).none (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (fun j b _ _ hi _ => ?_)
    (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (fun w q _ _ _ t p => ?_) (by xl_w)
    (fun hw _ => absurd hoff hw)
  · have hb : b ≠ (s.cpu k).l "ts" := fun e => by rw [e, h0] at hi; omega
    exact ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def, hb]⟩
  · exact Or.inl ⟨by simp [wjA], by simpa [upd_apply] using t, by simpa [upd_apply] using p⟩

theorem x_at_324 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 324) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (P.asl k hne).1; omega
  have h0 := (P.cov.cpu k).none (by omega)
  have e0 := popped_on P.pop k (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (fun j b _ _ hi _ => ?_)
    (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (fun w q hw _ _ t _ => ?_) (by xl_w)
    (fun hw _ => absurd hoff hw)
  · have hb : b ≠ (s.cpu k).l "ts" := fun e => by rw [e, h0] at hi; omega
    exact ⟨by simpa [Store.set_def, hb] using hi, by simp [Store.set_def]⟩
  · exfalso
    rw [t] at e0; exact hw e0

theorem x_at_329 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 329) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (P.asl k hne).1; omega
  have hm := (P.cov.cpu k).mine (by omega)
  have e0 := popped_on P.pop k (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (fun j b hon _ hi _ => ?_)
    (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (fun w q hw _ _ t _ => ?_) (by xl_w)
    (fun hw _ => absurd hoff hw)
  · have hb : b ≠ (s.cpu k).l "ts" := fun e => by
      rw [e, hm] at hi
      rw [hi] at e0; exact hon e0
    exact ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def, hb]⟩
  · exfalso
    rw [t] at e0; exact hw e0

theorem x_at_330 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 330) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (P.asl k hne).1; omega
  have heB := (P.cnt.cpu k).eB (by omega)
  have e0 := popped_on P.pop k (by omega)
  step_simp hp prog_eq
  refine h.frame k _ _ H.faw hTk H.lv (by xl_on) (by xl_tp) (by xl_base) (by xl_inh)
    (fun w hwk hw _ hw54 => Or.inl ?_) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a) (by xl_w)
    (fun hw _ => absurd hoff hw)
  have hqb := (P.inv.cpu w).qB (by omega)
  have hbb : (s.cpu w).l "b" < 4 := by
    simpa [NPRIO, Concurrency.Lend.NPRIO] using (P.inv.cpu w).bB (by omega)
  have hne : (s.cpu k).l "t" ≠ w.val + 1 := fun e => by rw [e] at e0; exact hw e0
  have hidx : (w.val + 1) * 4 + (s.cpu w).l "q" ≠ (s.cpu k).l "t" * 4 + (s.cpu k).l "e" := by omega
  simp [Store.set_def, hidx]

/-! ## The witness's way to the raise -/

/-- The walker reads the lock its thread sleeps on: its loan stands,
for it holds the chain of the lock it lent at. -/
theorem x_at_159 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 159) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hgood := (P.cov.cpu k).good (by omega)
  step_simp hp prog_eq
  refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => rfl) (by xl_base)
    (fun j b _ _ hi => ⟨hi, rfl⟩) (by xl_bk) (by xl_no) (by xl_no) (by xl_no)
    (fun j _ _ _ r => Or.inr ?_) (by xl_a) (fun w b q _ _ _ _ _ wt f _ => ?_)
  · have ho : (s.cpu k).l "o" = j.val + 1 := by simpa [upd_apply] using r.1
    refine ⟨by simp [upd_apply]; omega, by simp [upd_apply]; exact hgood.2,
      fun c2 hc2 p119 ex => ?_⟩
    have ex' : (s.cpu c2).l "x" = (s.cpu k).l "x" := by simpa [upd_apply] using ex
    exact hc2 (P.inv.chains.one c2 k _ (holds_x (Or.inr ⟨by omega, by omega⟩))
      (by rw [ex']; exact holds_x (Or.inr ⟨by omega, by omega⟩)))
  · obtain ⟨w1, w2, w3, w4⟩ := wt
    exact ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2,
      by simpa [upd_apply] using w3,
      Or.inr (Or.inl ⟨by simp [wLate], by simp [upd_apply, w2]⟩)⟩, H.fk _ w2 f, by simp⟩

theorem x_at_165 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 165) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  step_simp hp prog_eq
  split <;> rename_i hc
  · have h0 : (s.cpu k).l "l2" = 0 := by simpa using hc
    refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => rfl) (by xl_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a)
      (fun w b q hw _ _ _ _ wt f _ => ?_)
    exfalso
    obtain ⟨w1, w2, w3, w4⟩ := wt
    have hl2 : (s.cpu k).l "l2" = s.g "on" (w.val + 1) := by rcases w4 with a | a | a <;> omega
    omega
  · refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => rfl) (by xl_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by xl_bk) (by xl_no) (by xl_no) (by xl_no)
      (fun j _ _ _ r => Or.inl ⟨⟨r.1, r.2.1, Or.inl (by simp [wLate, hp])⟩, rfl, rfl⟩) (by xl_a)
      (fun w b q hw _ _ _ _ wt f _ => ?_)
    xl_wl

theorem x_at_176 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 176) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  step_simp hp prog_eq
  refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => rfl) (by xl_base)
    (fun j b _ _ hi => ⟨hi, rfl⟩) (by xl_bk) (by xl_no) (by xl_no) (by xl_no)
    (fun j _ _ _ r => Or.inl ?_) (by xl_a) (fun w b q hw _ _ _ _ wt f _ => ?_)
  · obtain ⟨r1, r2, r3⟩ := r
    have r1' : (s.cpu k).l "o" = j.val + 1 := by simpa [upd_apply] using r1
    have r2' : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by simpa [upd_apply] using r2
    exact ⟨⟨r1', r2', Or.inl (by simp [wLate, hp])⟩, by simp [upd_apply], by simp [upd_apply]⟩
  · obtain ⟨w1, w2, w3, w4⟩ := wt
    have hl2 : (s.cpu k).l "l2" = s.g "on" (w.val + 1) := by rcases w4 with a | a | a <;> omega
    exact ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2,
      by simpa [upd_apply] using w3,
      Or.inr (Or.inr ⟨by simp, by simpa [upd_apply] using hl2, by simp [upd_apply, w2, hl2]⟩)⟩,
      H.fk _ w2 f, by simp⟩

theorem x_at_177 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 177) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  step_simp hp prog_eq
  refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => rfl) (by xl_base)
    (fun j b _ _ hi => ⟨hi, rfl⟩) (by xl_bk) (by xl_no) (by xl_no) (by xl_no)
    (fun j _ _ _ r => Or.inl ?_) (by xl_a) (fun w b q hw _ _ _ _ wt f _ => ?_)
  · obtain ⟨r1, r2, r3⟩ := r
    have r1' : (s.cpu k).l "o" = j.val + 1 := by simpa [upd_apply] using r1
    have r2' : (s.cpu k).l "l2" = s.g "on" (j.val + 1) := by simpa [upd_apply] using r2
    have r3' : (s.cpu k).l "ml" = (s.cpu k).l "l2" := by
      rcases r3 with a | a
      · exfalso; simp [wLate] at a
      · simpa [upd_apply] using a.2
    exact ⟨⟨r1', r2', Or.inr ⟨Or.inl hp, r3'⟩⟩, by simp [upd_apply], by simp [upd_apply]⟩
  · obtain ⟨w1, w2, w3, w4⟩ := wt
    have hx : (s.cpu k).l "l2" = s.g "on" (w.val + 1) ∧ (s.cpu k).l "ml" = (s.cpu k).l "l2" := by
      rcases w4 with a | a | a <;> omega
    exact ⟨⟨by simpa [upd_apply] using w1, by simpa [upd_apply] using w2,
      by simpa [upd_apply] using w3,
      Or.inr (Or.inr ⟨by simp, by simpa [upd_apply] using hx.1, by simpa [upd_apply] using hx.2⟩)⟩,
      H.fk _ w2 f, by simp⟩

/-- The comparison: a walker that leaves was no witness, its reading
of the count being stale or its thread enrolled elsewhere. -/
theorem x_at_178 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 178) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  step_simp hp prog_eq
  split <;> rename_i hc
  · have hc' : (s.cpu k).l "e1" ≠ (s.cpu k).l "e0" ∨ (s.cpu k).l "ml" ≠ (s.cpu k).l "l2" := by
      simpa [Bool.or_eq_true, bne_iff_ne] using hc
    refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => rfl) (by xl_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a)
      (fun w b q hw _ _ _ _ wt f _ => ?_)
    exact absurd f (H.n178 hp hc' b _ wt)
  · have hc' : (s.cpu k).l "e1" = (s.cpu k).l "e0" ∧ (s.cpu k).l "ml" = (s.cpu k).l "l2" := by
      simpa [Bool.or_eq_true, bne_iff_ne, not_or] using hc
    refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => rfl) (by xl_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by xl_bk) (by xl_no) (by xl_no) (by xl_no)
      (fun j _ _ _ r => Or.inl ⟨⟨r.1, r.2.1, Or.inr ⟨Or.inr hp, hc'.2⟩⟩, rfl, rfl⟩) (by xl_a)
      (fun w b q hw _ _ _ _ wt f _ => ?_)
    xl_wl

theorem x_at_184 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 184) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hq := (P.mv k).qRead hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => rfl) (by xl_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by xl_bk) (by xl_no) (by xl_no) (by xl_no)
      (fun j _ _ _ r => Or.inl ⟨⟨r.1, r.2.1, Or.inl (by simp [wLate, hp])⟩, rfl, rfl⟩) (by xl_a)
      (fun w b q hw _ _ _ _ wt f _ => ?_)
    xl_wl
  · have hqp : ¬ (s.cpu k).l "p" < (s.cpu k).l "q" := fun hlt => hc (decide_eq_true hlt)
    refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => rfl) (by xl_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by xl_bk) (by xl_no) (by xl_no) (by xl_no) (by xl_r) (by xl_a)
      (fun w b q hw _ hint bi bt wt f _ => ?_)
    exfalso
    obtain ⟨w1, w2, w3, w4⟩ := wt
    have hl2 : (s.cpu k).l "l2" = s.g "on" (w.val + 1) := by rcases w4 with a | a | a <;> omega
    have hjk := wwit_ne P.asl P.ord (k := k) (j := w) (by omega) hl2 hw
    have hpast := w_asleep_past P.inv P.asl hjk hw
      (by rw [← hl2]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩))
    rw [w2] at hq
    unfold wants at hint
    omega

/-- The move's own test: the walk's has excluded it. -/
theorem x_at_191 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 191) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hu := (P.mv k).upq (by omega)
  step_simp hp prog_eq
  split <;> rename_i hc
  · exfalso
    have : (s.cpu k).l "q" = (s.cpu k).l "p" := by simpa using hc
    omega
  · refine h.frameQ k _ _ (by omega) (by simp) (H.fa' h39) hTk H.lv (by xl_on) (fun w => rfl) (by xl_base)
      (fun j b _ _ hi => ⟨hi, rfl⟩) (by xl_bk) (by xl_no) (by xl_no) (by xl_no)
      (fun j _ _ _ r => Or.inl ⟨⟨r.1, r.2.1, Or.inl (by simp [wLate, hp])⟩, rfl, rfl⟩) (by xl_a)
      (fun w b q hw _ _ _ _ wt f _ => ?_)
    xl_wl

/-! ## The writes of `on`, and the raise -/

/-- The thread enrols: its mark is cleared, or set with a waive's
count owed to it; no walker is live for it. -/
theorem x_at_38 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 38) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hself := (P.inv.cpu k).selfId (by omega)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hTo : ∀ j : Fin n, j ≠ k → ¬ T' (j.val + 1) → ¬ T (j.val + 1) := fun j e a x =>
    (H.tk _ x).elim a (fun y => e (Fin.ext (by omega)))
  step_simp hp prog_eq
  refine ⟨fun c => ?_, ?_, ?_, fun w hw hTw => ?_⟩
  · by_cases e : c = k
    · rw [e]; simp [upd_same]
    · simp only [upd_ne _ _ _ _ e]; exact h.pe c
  · intro c j hp' hi ho
    have hck' : c ≠ k := fun e => by rw [e] at hp'; simp [upd_same] at hp'
    simp [upd_ne _ _ _ _ hck'] at hp' hi
    by_cases e : j = k
    · rw [e]; exact H.t38 hp c hp' (by rw [e] at hi; exact hi)
    · have hne : j.val ≠ k.val := fun e' => e (Fin.ext e')
      have ho' : s.g "on" (j.val + 1) ≠ 0 := by simpa [Store.set_def, hself, hid, hne] using ho
      exact Classical.byContradiction fun a => hTo j e a (h.owed c j hp' hi ho')
  · refine h.stands.wr k _ _ H.lv (fun j a b hc => ?_)
      (fun j b _ _ hi _ => ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def]⟩) (by xl_no)
      (by xl_r)
    obtain ⟨c, hc⟩ := hc
    by_cases e : j = k
    · rw [e] at hc; exact absurd hc (H.l38 hp c)
    · have hne : j.val ≠ k.val := fun e' => e (Fin.ext e')
      exact ⟨by simpa [Store.set_def, hself, hid, hne] using a, hTo j e b,
        by simp [Store.set_def, hself, hid, hne]⟩
  · by_cases e : w = k
    · rw [e]; refine ⟨?_, ?_, ?_⟩ <;> simp [wants, upd_same]
    · have hne : w.val ≠ k.val := fun e' => e (Fin.ext e')
      have hw0 : s.g "on" (w.val + 1) ≠ 0 := by simpa [Store.set_def, hself, hid, hne] using hw
      have old := h.ex w hw0 (hTo w e hTw)
      refine old.other k _ _ e (by simp [Store.set_def]) (by simp [Store.set_def])
        (fun _ => Or.inl (by simp [Store.set_def])) (fun q _ a => ?_) (fun q _ a => ?_)
      · exact a.keep k _ _ (fun b bi => ⟨by simpa [Store.set_def] using bi, by simp [Store.set_def]⟩)
          (by simp [Store.set_def, hself, hid, hne]) (fun c hc => H.fa' h39 c w hc) (fun b _ _ _ _ p124 => by omega)
      · exact a.keep k _ _ (by simp [Store.set_def])
          (fun b bi => ⟨by simpa [Store.set_def] using bi, by simp [Store.set_def]⟩)
          (by simp [Store.set_def, hself, hid, hne]) (fun c hc => H.fa' h39 c w hc) (fun x => absurd x (by rw [hp]; decide))
          (fun b _ _ _ _ p124 => by omega)

/-- The pop's clear of the thread's `on` word. -/
theorem x_at_279 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 279) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hoff : s.g "on" (k.val + 1) = 0 := Classical.byContradiction fun hne => by
    have := (P.asl k hne).1; omega
  step_simp hp prog_eq
  refine ⟨fun c => ?_, ?_, ?_, fun w hw hTw => ?_⟩
  · by_cases e : c = k
    · rw [e]; simp [upd_same]
    · simp only [upd_ne _ _ _ _ e]; exact h.pe c
  · exact h.owed.wr k _ _ (fun j a => by simp [Store.set_def] at a; exact a.2) hTk (by xl_no)
  · refine h.stands.wr k _ _ H.lv (fun j a b _ => ?_)
      (fun j b _ _ hi _ => ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def]⟩) (by xl_no)
      (by xl_r)
    have a' : ¬ (j.val + 1 = (s.cpu k).l "t") ∧ ¬ s.g "on" (j.val + 1) = 0 := by
      simpa [Store.set_def] using a
    exact ⟨a'.2, hT' _ b, by simp [Store.set_def, a'.1]⟩
  · have a' : ¬ (w.val + 1 = (s.cpu k).l "t") ∧ ¬ s.g "on" (w.val + 1) = 0 := by
      simpa [Store.set_def] using hw
    have old := h.ex w a'.2 (hT' _ hTw)
    have e : w ≠ k := fun e => a'.2 (by rw [e]; exact hoff)
    refine old.other k _ _ e (by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => Or.inl (by simp [Store.set_def])) (fun q _ a => ?_) (fun q _ a => ?_)
    · exact a.keep k _ _ (fun b bi => ⟨by simpa [Store.set_def] using bi, by simp [Store.set_def]⟩)
        (by simp [Store.set_def, a'.1]) (fun c hc => H.fa' h39 c w hc)
        (fun b _ _ wt _ _ => by have := wt.pc; omega)
    · exact a.keep k _ _ (by simp [Store.set_def])
        (fun b bi => ⟨by simpa [Store.set_def] using bi, by simp [Store.set_def]⟩)
        (by simp [Store.set_def, a'.1]) (fun c hc => H.fa' h39 c w hc) (fun x => absurd x (by rw [hp]; decide))
        (fun b _ _ wt _ _ => by have := wt.pc; omega)

/-- **The raise.** The thread is queued at the walker's level: the
loan stands at the lock the walker lent at (`Stands`), at that
level, or at a better one with a walker from 124 on (`WHop`). -/
theorem x_at_212 (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k) (v : Nat)
    (hp : (s.cpu k).pc = 212) : Xa F' T' Lv' (step prog s k v) := by
  have hid := P.inv.ids k
  have hTk := H.tk' (s := s) (k := k) (by omega)
  have hT' : ∀ t, ¬ T' t → ¬ T t := fun t a b => a (hTk t b)
  have h39 : (s.cpu k).pc ≠ 39 := by omega
  have hoo := P.won k (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have hpq := (P.mv k).up (Or.inr ⟨by omega, by omega⟩)
  have hl2 := (P.inv.cpu k).l2Pos (by omega)
  have hono : s.g "on" ((s.cpu k).l "o") ≠ 0 := by rw [hoo]; exact hl2
  obtain ⟨j0, hj0⟩ := w_on_thread P.cand hono
  have hon0 : s.g "on" (j0.val + 1) ≠ 0 := by rw [hj0]; exact hono
  have hjk : j0 ≠ k :=
    wwit_ne P.asl P.ord (k := k) (j := j0) (by omega) (by rw [hj0]; exact hoo.symm) hon0
  have hpast := w_asleep_past P.inv P.asl hjk hon0
    (by rw [hj0, hoo]; exact Or.inr (Or.inl ⟨by unfold hopNewP; omega, rfl⟩))
  have hx := (P.inv.cpu k).xB (by omega)
  have hLk := H.l212 hp
  step_simp hp prog_eq
  refine ⟨fun c => ?_, ?_, ?_, fun w hw hTw => ?_⟩
  · by_cases e : c = k
    · rw [e]; simp [upd_same]
    · simp only [upd_ne _ _ _ _ e]; exact h.pe c
  · exact h.owed.wr k _ _ (fun j a => by simpa [Store.set_def] using a) hTk (by xl_no)
  · exact h.stands.wr k _ _ H.lv
      (fun j a b _ => ⟨by simpa [Store.set_def] using a, hT' _ b, by simp [Store.set_def]⟩)
      (fun j b _ _ hi _ => ⟨by simpa [Store.set_def] using hi, by simp [Store.set_def]⟩) (by xl_no)
      (by xl_r)
  · have hw0 : s.g "on" (w.val + 1) ≠ 0 := by simpa [Store.set_def] using hw
    have hT := hT' _ hTw
    have old := h.ex w hw0 hT
    by_cases e0 : w = j0
    · -- the thread raised: the loan stands, at the walker's level or with a witness
      rw [e0] at hT ⊢
      have r : RShape (s.g "on") (s.cpu k) (j0.val + 1) :=
        ⟨hj0.symm, by rw [hj0]; exact hoo.symm, Or.inl (by simp [wLate, hp])⟩
      obtain ⟨s1, s2, s3⟩ := h.stands k j0 hon0 hT (by rw [hj0]; exact hLk) r
      refine ⟨?_, ?_, fun q hq' => ?_⟩
      · simp only [upd_ne _ _ _ _ hjk]; intro a; omega
      · simp only [upd_ne _ _ _ _ hjk]; intro a; omega
      · have hq2 : q = (s.cpu k).l "p" := by
          simp only [upd_ne _ _ _ _ hjk] at hq'
          unfold wants at hq'
          have : (s.g.set "tpri" ((s.cpu k).l "o") ((s.cpu k).l "p")) "tpri" (j0.val + 1) =
              (s.cpu k).l "p" := by simp [Store.set_def, hj0]
          omega
        rw [hq2]
        by_cases et : s.g "tepri" ((s.cpu k).l "x") = (s.cpu k).l "p"
        · exact Or.inl (Or.inr ⟨(s.cpu k).l "x", hx.1, hx.2, by simpa [Store.set_def] using s1,
            by simpa [Store.set_def] using et⟩)
        · rcases P.hop _ j0 s1 hon0 with d | ⟨c2, wN, f⟩
          · exfalso
            have := d.queued ⟨by omega, by omega⟩
            rw [← hj0] at hpq
            omega
          · have hc2 : c2 ≠ k := fun e => by rw [e] at wN; have := wN.2.2.1; omega
            have h119 : (s.cpu c2).pc ≠ 119 := fun e => s3 c2 e wN.1
            have h124 : 124 ≤ (s.cpu c2).pc := by obtain ⟨_, _, _, w4⟩ := wN; omega
            refine Or.inr (Or.inr ⟨(s.cpu k).l "x", c2, hx.1, hx.2, by simpa [Store.set_def] using s1,
              by simp [Store.set_def]; omega, ?_, H.fa' h39 c2 j0 hc2 (H.fh _ _ f), ?_⟩)
            · simp only [upd_ne _ _ _ _ hc2]
              exact wN.congr (by simp [Store.set_def]) (by simp [Store.set_def])
            · simp only [upd_ne _ _ _ _ hc2]; exact h124
    · -- any other thread: its level is as it was, and the walker was no witness of its
      have hne0 : (s.cpu k).l "o" ≠ w.val + 1 := fun e => e0 (Fin.ext (by omega))
      refine old.stepQ k _ _ (by omega) (by simp) (by simp [Store.set_def])
        (by simp [Store.set_def]; omega) (by xl_on) (fun q a => ?_) (fun q a => ?_)
      · exact a.keep k _ _ (fun b bi => ⟨by simpa [Store.set_def] using bi, by simp [Store.set_def]⟩)
          (by simp [Store.set_def]) (fun c hc => H.fa' h39 c w hc) (fun b _ _ wt _ _ => absurd wt.2.1 hne0)
      · exact a.keep k _ _ (by simp [Store.set_def])
          (fun b bi => ⟨by simpa [Store.set_def] using bi, by simp [Store.set_def]⟩)
          (by simp [Store.set_def]) (fun c hc => H.fa' h39 c w hc) (fun x => absurd x (by rw [hp]; decide))
          (fun b _ _ wt _ _ => absurd wt.2.1 hne0)

/-! ## Every step -/

theorem xa_init : Xa F T Lv (init n) :=
  ⟨fun c a => by simp [init] at a, fun c j a => by simp [init] at a,
    fun c j a => by simp [init] at a, fun w a => by simp [init] at a⟩

/-- **The invariant across a step**, the parameters as the caller
keeps them. -/
theorem xa_step (P : XPre s) (h : Xa F T Lv s) (k : Fin n) (H : XH F F' T T' Lv Lv' s k)
    (v : Nat) (hN : (s.cpu k).pc < 351) : Xa F' T' Lv' (step prog s k v) := by
  cases hx : xX.contains (s.cpu k).pc with
  | false => exact h.table k H v hN hx
  | true =>
    simp only [xX, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hx
    have hnv := (P.cov.cpu k).never
    have hdd := (P.inv.cpu k).dead
    rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    all_goals first
      | exact x_at_4 P h k H v hp
      | exact x_at_38 P h k H v hp
      | exact x_at_47 P h k H v hp
      | exact x_at_48 P h k H v hp
      | exact x_at_50 P h k H v hp
      | exact x_at_53 P h k H v hp
      | exact x_at_54 P h k H v hp
      | exact x_at_55 P h k H v hp
      | exact x_at_56 P h k H v hp
      | exact x_at_61 P h k H v hp
      | exact x_at_62 P h k H v hp
      | exact x_at_77 P h k H v hp
      | exact x_at_117 P h k H v hp
      | exact x_at_118 P h k H v hp
      | exact x_at_121 P h k H v hp
      | exact x_at_123 P h k H v hp
      | exact x_at_124 P h k H v hp
      | exact x_at_134 P h k H v hp
      | exact x_at_135 P h k H v hp
      | exact x_at_146 P h k H v hp
      | exact x_at_147 P h k H v hp
      | exact x_at_159 P h k H v hp
      | exact x_at_165 P h k H v hp
      | exact x_at_176 P h k H v hp
      | exact x_at_177 P h k H v hp
      | exact x_at_178 P h k H v hp
      | exact x_at_184 P h k H v hp
      | exact x_at_191 P h k H v hp
      | exact x_at_212 P h k H v hp
      | exact x_at_256 P h k H v hp
      | exact x_at_257 P h k H v hp
      | exact x_at_279 P h k H v hp
      | exact x_at_323 P h k H v hp
      | exact x_at_324 P h k H v hp
      | exact x_at_329 P h k H v hp
      | exact x_at_330 P h k H v hp
      | exact absurd (Or.inr ⟨by omega, by omega⟩) hnv | exact absurd (Or.inr hp) hdd

end Concurrency.LendLock
