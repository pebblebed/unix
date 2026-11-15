-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_step

/-!
# concurrency/lend_walk2_cover.lean

The walk under the release that wakes one
(CONFIRMED by the owner, 2026-11-12, PLAN.md):
what it leaves lent, and with that the invariant of every reachable
state. A second invariant, `Cov`, beside lend_walk2_inv.lean's `Inv`:
what a CPU knows of the two words of a turnstile at each pc of
lend_inherit, lend_waive and lend_return, in the walk, in the block
path and in the release (`CovOK`), and that a turnstile lends only to
a candidate of its lock (`LendsCand`). The two are proved together
(`reach`): the walk reads the inheritor of a free lock, so `Inv`'s
step needs `LendsCand` before the step, and `Cov`'s step needs `Inv`
for the chain locks that keep another CPU's words still.

Of every reachable state, on n ≤ NTHREADS CPUs:

  `lock_order`       a chain lock is waited for only above every
                     chain lock held: no deadlock by the ranks
  `two_chains`, `chain_exclusive`, `hop_bound`
                     as in the first family
  `wake_finds_blocked`
                     the thread a release wakes is BLOCKED, in its
                     sleep loop on the releaser's lock
  `hop_lends`        done with lend_inherit at a lock, and while it
                     holds that lock's chain: the turnstile lends to
                     the thread the walk read there (the owner, or
                     at a free lock the inheritor), at a level at
                     least as good as the level the walk carries
  `second_inherit_accepts`
                     one refusal to a hop at most
  `own_lent`         the caller's own lock stays lent, at its own
                     level or better, to its sleep
  `lends_to_cand`    a turnstile lends to the owner, to a releaser
                     that has not yet given its loan back, or to a
                     thread in transit

and `lock_order`, `hop_bound`, `wake_finds_blocked`, `lends_to_cand`
under x86-TSO.

The counts in this program are lend_walk2_count.lean's. Owed: the
cover with no chain lock held: while a lock has sleepers and no
chain lock section is open on it, its turnstile lends, at a level at
least every sleeper's (lend_walk2_sim.py checks it at quiescence).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk2.Base
open Model

variable {n : Nat} {s : Sys n}

/-- What a CPU knows of the lending words of the hop `x` it stands
at and of its own lock `l`, by pc. `inh` and `tep` are the two words
of every turnstile. -/
structure CovOK (inh tep : Nat → Nat) (c : Cpu) : Prop where
  tsX : (84 ≤ c.pc ∧ c.pc ≤ 132) → c.l "ts" = c.l "x"
  tsL : ((35 ≤ c.pc ∧ c.pc ≤ 43) ∨ (193 ≤ c.pc ∧ c.pc ≤ 252)) → c.l "ts" = c.l "l"
  tO : ((85 ≤ c.pc ∧ c.pc ≤ 103) ∨ (114 ≤ c.pc ∧ c.pc ≤ 132)) → c.l "t" = c.l "o"
  tSelf : ((36 ≤ c.pc ∧ c.pc ≤ 43) ∨ (194 ≤ c.pc ∧ c.pc ≤ 201)) → c.l "t" = c.l "self"
  tWk : (234 ≤ c.pc ∧ c.pc ≤ 251) → c.l "t" = c.l "wk"
  oPos : (72 ≤ c.pc ∧ c.pc ≤ 164) → c.l "o" ≠ 0
  oNone : (65 ≤ c.pc ∧ c.pc ≤ 70) → c.l "o" = 0
  pLe : (57 ≤ c.pc ∧ c.pc ≤ 167) → c.l "p" ≤ c.l "r"
  qLt : c.pc = 78 → c.l "q" < c.l "p"
  iRd : (c.pc = 86 ∨ c.pc = 90 ∨ c.pc = 105 ∨ c.pc = 108 ∨ c.pc = 109 ∨ c.pc = 115 ∨
    c.pc = 119) → c.l "i" = inh (c.l "x")
  iOk : c.pc = 90 → c.l "i" = 0 ∨ c.l "i" = c.l "o"
  none : ((91 ≤ c.pc ∧ c.pc ≤ 93) ∨ c.pc = 106 ∨ (110 ≤ c.pc ∧ c.pc ≤ 115) ∨
    (119 ≤ c.pc ∧ c.pc ≤ 122)) → inh (c.l "x") = 0
  tepEq : (c.pc = 93 ∨ c.pc = 99 ∨ c.pc = 122) → tep (c.l "x") = c.l "p"
  mine : (95 ≤ c.pc ∧ c.pc ≤ 99) → inh (c.l "x") = c.l "o"
  eRd : (96 ≤ c.pc ∧ c.pc ≤ 98) → c.l "e" = tep (c.l "x")
  eW : c.pc = 109 → c.l "e" = tep (c.l "x")
  good : (c.pc = 94 ∨ (100 ≤ c.pc ∧ c.pc ≤ 102) ∨ c.pc = 123 ∨ (130 ≤ c.pc ∧ c.pc ≤ 133) ∨
    (134 ≤ c.pc ∧ c.pc ≤ 136 ∧ c.l "x" ≠ c.l "l")) →
    inh (c.l "x") = c.l "o" ∧ tep (c.l "x") ≤ c.l "p"
  ok : (c.pc = 88 ∨ c.pc = 103) → c.l "ok" ≠ 0 →
    inh (c.l "x") = c.l "o" ∧ tep (c.l "x") ≤ c.l "p"
  never : ¬ ((116 ≤ c.pc ∧ c.pc ≤ 118) ∨ (124 ≤ c.pc ∧ c.pc ≤ 129))
  moved : c.pc = 164 → c.l "x" ≠ c.l "l"
  own : ((134 ≤ c.pc ∧ c.pc ≤ 164) ∨ (59 ≤ c.pc ∧ c.pc ≤ 133 ∧ c.l "x" ≠ c.l "l") ∨
    (165 ≤ c.pc ∧ c.pc ≤ 167 ∧ (c.l "x" ≠ c.l "l" ∨ c.l "o" ≠ 0))) →
    inh (c.l "l") ≠ 0 ∧ tep (c.l "l") ≤ c.l "r"
  /-- lend_return, in the block path and in the release. -/
  iG : (c.pc = 37 ∨ c.pc = 40 ∨ c.pc = 41 ∨ c.pc = 195 ∨ c.pc = 198 ∨ c.pc = 199) →
    c.l "i" = inh (c.l "l")
  iMine : (c.pc = 40 ∨ c.pc = 41 ∨ c.pc = 198 ∨ c.pc = 199) → c.l "i" = c.l "t"
  eG : (c.pc = 41 ∨ c.pc = 199) → c.l "e" = tep (c.l "l")
  gNot : (c.pc = 38 ∨ c.pc = 196) → inh (c.l "l") ≠ c.l "self"
  /-- The release's lend_inherit for the popped thread. -/
  iR : (c.pc = 235 ∨ c.pc = 239) → c.l "i" = inh (c.l "l")
  iOkR : c.pc = 239 → c.l "i" = 0 ∨ c.l "i" = c.l "wk"
  noneR : (240 ≤ c.pc ∧ c.pc ≤ 242) → inh (c.l "l") = 0
  tepEqR : (c.pc = 242 ∨ c.pc = 248) → tep (c.l "l") = c.l "p"
  mineR : (244 ≤ c.pc ∧ c.pc ≤ 248) → inh (c.l "l") = c.l "wk"
  eRdR : (245 ≤ c.pc ∧ c.pc ≤ 247) → c.l "e" = tep (c.l "l")

/-- A turnstile lends only to a candidate of its lock. -/
def LendsCand {n : Nat} (s : Sys n) : Prop :=
  ∀ b, s.g "inh" b ≠ 0 → Cand s (s.g "inh" b) b

structure Cov {n : Nat} (s : Sys n) : Prop where
  cpu : ∀ c, CovOK (s.g "inh") (s.g "tepri") (s.cpu c)
  lo : LendsCand s

theorem holds_x {c : Cpu} (h : 72 ≤ c.pc ∧ c.pc ≤ 136) : Holds c (c.l "x") := by
  by_cases e : c.l "x" = c.l "l"
  · exact Or.inl ⟨Or.inl (Or.inr ⟨by omega, by omega⟩), e⟩
  · exact Or.inr (Or.inr ⟨⟨Or.inr (Or.inr ⟨by omega, by omega⟩), e⟩, rfl⟩)

theorem holds_l {c : Cpu} (h : 33 ≤ c.pc ∧ c.pc ≤ 167) : Holds c (c.l "l") :=
  Or.inl ⟨Or.inl (Or.inr h), rfl⟩

theorem holds_rel {c : Cpu} (h : 192 ≤ c.pc ∧ c.pc ≤ 255) : Holds c (c.l "l") :=
  Or.inl ⟨Or.inr h, rfl⟩

/-- A CPU's clauses across a write to the words of a chain it does not
hold. -/
theorem CovOK.frame {inh tep inh' tep' : Nat → Nat} {c : Cpu} (h : CovOK inh tep c)
    (hf : ∀ y, Holds c y → inh' y = inh y ∧ tep' y = tep y) : CovOK inh' tep' c := by
  have hx : (72 ≤ c.pc ∧ c.pc ≤ 136) →
      inh' (c.l "x") = inh (c.l "x") ∧ tep' (c.l "x") = tep (c.l "x") :=
    fun a => hf _ (holds_x a)
  have hl : ((33 ≤ c.pc ∧ c.pc ≤ 167) ∨ (192 ≤ c.pc ∧ c.pc ≤ 255)) →
      inh' (c.l "l") = inh (c.l "l") ∧ tep' (c.l "l") = tep (c.l "l") := fun a => by
    rcases a with a | a
    · exact hf _ (holds_l a)
    · exact hf _ (holds_rel a)
  constructor
  · exact h.tsX
  · exact h.tsL
  · exact h.tO
  · exact h.tSelf
  · exact h.tWk
  · exact h.oPos
  · exact h.oNone
  · exact h.pLe
  · exact h.qLt
  · intro hp; rw [(hx (by omega)).1]; exact h.iRd hp
  · exact h.iOk
  · intro hp; rw [(hx (by omega)).1]; exact h.none hp
  · intro hp; rw [(hx (by omega)).2]; exact h.tepEq hp
  · intro hp; rw [(hx (by omega)).1]; exact h.mine hp
  · intro hp; rw [(hx (by omega)).2]; exact h.eRd hp
  · intro hp; rw [(hx (by omega)).2]; exact h.eW hp
  · intro hp
    obtain ⟨e1, e2⟩ := hx (by omega)
    rw [e1, e2]; exact h.good hp
  · intro hp
    obtain ⟨e1, e2⟩ := hx (by omega)
    rw [e1, e2]; exact h.ok hp
  · exact h.never
  · exact h.moved
  · intro hp
    obtain ⟨e1, e2⟩ := hl (by omega)
    rw [e1, e2]; exact h.own hp
  · intro hp; rw [(hl (by omega)).1]; exact h.iG hp
  · exact h.iMine
  · intro hp; rw [(hl (by omega)).2]; exact h.eG hp
  · intro hp; rw [(hl (by omega)).1]; exact h.gNot hp
  · intro hp; rw [(hl (by omega)).1]; exact h.iR hp
  · exact h.iOkR
  · intro hp; rw [(hl (by omega)).1]; exact h.noneR hp
  · intro hp; rw [(hl (by omega)).2]; exact h.tepEqR hp
  · intro hp; rw [(hl (by omega)).1]; exact h.mineR hp
  · intro hp; rw [(hl (by omega)).2]; exact h.eRdR hp

theorem cov_upd {P : Cpu → Prop} (h : ∀ c : Fin n, P (s.cpu c)) (k : Fin n) (c' : Cpu)
    (hc : P c') : ∀ c, P (upd s.cpu k c' c) := by
  intro c
  by_cases e : c = k
  · subst e; rw [upd_same]; exact hc
  · rw [upd_ne _ _ _ _ e]; exact h c

/-- A step that writes no lending word and no owner word. -/
theorem Cov.keep (hI : Inv s) (h : Cov s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hO : ∀ y, g' "owner" y = s.g "owner" y)
    (hon0 : ∀ u, s.g "on" u = 0 → u ≠ k.val + 1 → g' "on" u = 0)
    (hc : CovOK (s.g "inh") (s.g "tepri") c')
    (hC : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      s.g "inh" ((s.cpu k).l "l") = k.val + 1 →
      ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      g' "owner" ((s.cpu k).l "l") = k.val + 1) :
    Cov { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨?_, fun b hb => ?_⟩
  · show ∀ c, CovOK (g' "inh") (g' "tepri") (upd s.cpu k c' c)
    rw [hi, ht]; exact cov_upd h.cpu k c' hc
  · replace hb : g' "inh" b ≠ 0 := hb
    show Cand _ (g' "inh" b) b
    rw [hi] at hb ⊢
    exact Cand.keep (h.lo b hb) hI.ids k c' g' hO hon0 (fun e3 et eb => hC e3 (by rw [eb]; exact et.symm))

/-- A write to the lending words of chain `b`, which the writer holds. -/
theorem Cov.write (hI : Inv s) (h : Cov s) (k : Fin n) (c' : Cpu) (g' : Store) (b : Nat)
    (hO : ∀ y, g' "owner" y = s.g "owner" y) (hN : ∀ u, g' "on" u = s.g "on" u)
    (hi : ∀ y, y ≠ b → g' "inh" y = s.g "inh" y)
    (ht : ∀ y, y ≠ b → g' "tepri" y = s.g "tepri" y)
    (hH : Holds (s.cpu k) b)
    (hc : CovOK (g' "inh") (g' "tepri") c')
    (hw : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      (s.cpu k).l "l" = b ∨ ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l"))
    (hb : ∀ t, g' "inh" b = t → t ≠ 0 →
      Cand { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t b) :
    Cov { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨fun c => ?_, fun y hy => ?_⟩
  · show CovOK (g' "inh") (g' "tepri") (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hc
    · rw [upd_ne _ _ _ _ e]
      refine (h.cpu c).frame (fun y hy => ?_)
      have : y ≠ b := fun e' => e (hI.chains.one c k b (e' ▸ hy) hH)
      exact ⟨hi y this, ht y this⟩
  · replace hy : g' "inh" y ≠ 0 := hy
    show Cand _ (g' "inh" y) y
    by_cases e : y = b
    · subst e; exact hb _ rfl hy
    · rw [hi y e] at hy ⊢
      refine Cand.keep (h.lo y hy) hI.ids k c' g' hO (fun u a _ => by rw [hN]; exact a)
        (fun e3 _ eb => ?_)
      rcases hw e3 with a | a
      · exact absurd (eb.symm.trans a) e
      · exact Or.inl a

/-- A candidate across a write to an owner word. -/
theorem Cand.own {t b : Nat} (h : Cand s t b) (ht : t ≠ 0) (k : Fin n) (c' : Cpu) (g' : Store)
    (hN : ∀ u, g' "on" u = s.g "on" u)
    (hown : ∀ t b, t ≠ 0 → s.g "owner" b = t →
      g' "owner" b = t ∨ (k.val + 1 = t ∧ c'.l "l" = b ∧ relWin c'))
    (hC : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      (relWin c' ∨ tranWin s.g c') ∧ c'.l "l" = (s.cpu k).l "l") :
    Cand { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t b := by
  have hTW : ∀ c, tranWin g' c ↔ tranWin s.g c := fun c => by unfold tranWin; rw [hN]
  rcases h with a | ⟨k2, e1, e2, e3⟩
  · rcases hown _ _ ht a with b1 | ⟨b1, b2, b3⟩
    · exact Or.inl b1
    · exact Or.inr ⟨k, b1, by
        show (upd s.cpu k c' k).l "l" = _ ∧ (relWin (upd s.cpu k c' k) ∨ tranWin g' (upd s.cpu k c' k))
        rw [upd_same]; exact ⟨b2, Or.inl b3⟩⟩
  · refine Or.inr ⟨k2, e1, ?_⟩
    show (upd s.cpu k c' k2).l "l" = _ ∧ (relWin (upd s.cpu k c' k2) ∨ tranWin g' (upd s.cpu k c' k2))
    by_cases ek : k2 = k
    · subst ek
      rw [upd_same]
      obtain ⟨a1, a2⟩ := hC e3
      exact ⟨a2.trans e2, by rw [hTW]; exact a1⟩
    · rw [upd_ne _ _ _ _ ek]; exact ⟨e2, by rw [hTW]; exact e3⟩

/-- A write to an owner word. -/
theorem Cov.owner (h : Cov s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hi : g' "inh" = s.g "inh") (ht : g' "tepri" = s.g "tepri")
    (hN : ∀ u, g' "on" u = s.g "on" u)
    (hc : CovOK (s.g "inh") (s.g "tepri") c')
    (hown : ∀ t b, t ≠ 0 → s.g "owner" b = t →
      g' "owner" b = t ∨ (k.val + 1 = t ∧ c'.l "l" = b ∧ relWin c'))
    (hC : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      (relWin c' ∨ tranWin s.g c') ∧ c'.l "l" = (s.cpu k).l "l") :
    Cov { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  refine ⟨?_, fun b hb => ?_⟩
  · show ∀ c, CovOK (g' "inh") (g' "tepri") (upd s.cpu k c' c)
    rw [hi, ht]; exact cov_upd h.cpu k c' hc
  · replace hb : g' "inh" b ≠ 0 := hb
    show Cand _ (g' "inh" b) b
    rw [hi] at hb ⊢
    exact Cand.own (h.lo b hb) hb k c' g' hN hown hC

set_option hygiene false in
macro "cv_close " hp:ident : tactic => `(tactic| (
  constructor
  all_goals (first
      | (simp [upd_apply, Store.set_def, $hp:ident]; done)
      | (simp [upd_apply, Store.set_def, $hp:ident] <;> omega)
      | (have hf := hk.tsX; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.tsL; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.tO; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.tSelf; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.tWk; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.oPos; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.oNone; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.pLe; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.qLt; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.iRd; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.iOk; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.none; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.tepEq; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.mine; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.eRd; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.eW; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.good; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.ok; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.moved; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.own; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.iG; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.iMine; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.eG; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.gNot; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.iR; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.iOkR; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.noneR; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.tepEqR; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.mineR; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | (have hf := hk.eRdR; simp [$hp:ident] at hf; simpa [upd_apply, Store.set_def, $hp:ident] using hf)
      | skip)))

set_option hygiene false in
macro "cw_c " hp:ident : tactic => `(tactic| (
  first
  | (simp [relWin, tranWin, $hp:ident, upd_apply, Store.set_def]; done)
  | (intro _ hin; exact absurd hin hnot)
  | (intro _ _; refine Or.inr ?_; have hwn := hik.won hpu; rw [hI.ids k] at hwn; exact hwn)
  | (intro hw _; refine Or.inl ?_; simp [relWin, tranWin, $hp:ident, upd_apply, Store.set_def] at hw ⊢
     first | done | exact hw | omega)))

set_option hygiene false in
macro "cv_fin " hp:ident : tactic => `(tactic| (
  refine Cov.keep hI h k _ _ (by first | rfl | (funext y; simp [Store.set_def]))
    (by first | rfl | (funext y; simp [Store.set_def]))
    (fun y => by simp [Store.set_def]) (fun u a _ => by simpa [Store.set_def] using a) ?_
    (by cw_c $hp)
  cv_close $hp))

set_option hygiene false in
macro "cv_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog0_eq
  cv_fin $hp))

set_option hygiene false in
macro "cb_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog0_eq
  split <;> rename_i hc))

set_option hygiene false in
macro "own_w " hp:ident : tactic => `(tactic| (
  intro hq
  have hx : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa [upd_apply, $hp:ident] using hq
  have a := hk.own (Or.inr (Or.inl ⟨by omega, by omega, hx⟩))
  have hne : (s.cpu k).l "l" ≠ (s.cpu k).l "x" := fun e => hx e.symm
  simpa [upd_apply, Store.set_def, hts, hne] using a))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cov_step_0_59 (hI : Inv s) (h : Cov s) (k : Fin n) (v : Nat)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 59) : Cov (step prog0 s k v) := by
  have hik := hI.cpu k
  pc_cases (s.cpu k).pc : 0 .. 59 with hp
  · omega
  · cv_k hp   -- 0
  · cv_k hp   -- 1
  · cv_k hp   -- 2
  · cv_k hp   -- 3
  · cb_k hp   -- 4
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 5
  · cb_k hp   -- 6
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 7
  · cv_k hp   -- 8
  · cb_k hp   -- 9
    · cv_fin hp
    · cv_fin hp
  · cb_k hp   -- 10
    · cv_fin hp
    · simp at hc
  · have hk := h.cpu k   -- 11
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
    · step_simp hp prog0_eq
      simp only [h0, ↓reduceIte]
      refine h.owner k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
        (fun u => by simp [Store.set_def]) ?_
        (fun t b ht hb => Or.inl (by
          have : b ≠ (s.cpu k).l "l" := fun e => ht (by rw [← hb, e, h0])
          simp [Store.set_def, this, hb]))
        (fun _ => ⟨Or.inr (by simp [tranWin]), by simp [upd_apply]⟩)
      cv_close hp
    · step_simp hp prog0_eq
      simp only [h0, ↓reduceIte]
      cv_fin hp
  · cb_k hp   -- 12
    · have hpu : pushing (s.cpu k) := Or.inl ⟨by omega, by simpa using hc⟩
      cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 13
  · cv_k hp   -- 14
  · cv_k hp   -- 15
  · exact absurd hp (by have := hik.dead; omega)   -- 16
  · cv_k hp   -- 17
  · cv_k hp   -- 18
  · cv_k hp   -- 19
  · cv_k hp   -- 20
  · cb_k hp   -- 21
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 22
  · cv_k hp   -- 23
  · cv_k hp   -- 24
  · have hk := h.cpu k   -- 25
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
    · step_simp hp prog0_eq
      simp only [h0, ↓reduceIte]
      refine h.owner k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
        (fun u => by simp [Store.set_def]) ?_
        (fun t b ht hb => Or.inl (by
          have : b ≠ (s.cpu k).l "l" := fun e => ht (by rw [← hb, e, h0])
          simp [Store.set_def, this, hb]))
        (fun _ => ⟨Or.inr (by simp [tranWin]), by simp [upd_apply]⟩)
      cv_close hp
    · step_simp hp prog0_eq
      simp only [h0, ↓reduceIte]
      cv_fin hp
  · cb_k hp   -- 26
    · have hpu : pushing (s.cpu k) := Or.inl ⟨by omega, by simpa using hc⟩
      cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 27
  · cv_k hp   -- 28
  · cv_k hp   -- 29
  · cv_k hp   -- 30
  · cv_k hp   -- 31
  · exact absurd hp (by have := hik.dead; omega)   -- 32
  · have hk := h.cpu k   -- 33
    step_simp hp prog0_eq
    refine Cov.keep hI h k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y => by simp [Store.set_def]) (fun u a hu => by
        have : u ≠ (s.cpu k).l "self" := by rw [hik.self (by omega), hI.ids k]; exact hu
        simpa [Store.set_def, this] using a) ?_ (by cw_c hp)
    cv_close hp
  · cv_k hp   -- 34
  · cv_k hp   -- 35
  · cv_k hp   -- 36
    · intro _; simp [upd_apply, hk.tsL (by omega)]
  · cb_k hp   -- 37
    · have hit : (s.cpu k).l "i" ≠ (s.cpu k).l "t" := by simpa using hc
      have e1 := hk.iG (by omega)
      have e2 := hk.tSelf (by omega)
      have e3 := hik.self (by omega)
      have hnot : ¬ s.g "inh" ((s.cpu k).l "l") = k.val + 1 := by
        rw [← e1, ← hI.ids k, ← e3, ← e2]; exact hit
      cv_fin hp
    · have hit : (s.cpu k).l "i" = (s.cpu k).l "t" := by simpa using hc
      cv_fin hp
  · have hk := h.cpu k   -- 38
    have hnot : ¬ s.g "inh" ((s.cpu k).l "l") = k.val + 1 := by
      have := hk.gNot (Or.inl hp); rw [hik.self (by omega), hI.ids k] at this; exact this
    step_simp hp prog0_eq
    cv_fin hp
  · exact absurd hp (by have := hik.dead; omega)   -- 39
  · cv_k hp   -- 40
    · intro _; simp [upd_apply, hk.tsL (by omega)]
  · have hk := h.cpu k   -- 41
    have hts := hk.tsL (by omega)
    have hid := hI.ids k
    step_simp hp prog0_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "l") (fun y => by simp [Store.set_def])
      (fun u => by simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_l (by omega)) ?_ (fun _ => Or.inl rfl) (fun t et ht => ?_)
    · cv_close hp
    · exact absurd et (by simp [Store.set_def, hts]; exact fun e => ht e.symm)
  · cv_k hp   -- 42
  · cv_k hp   -- 43
  · cv_k hp   -- 44
  · cv_k hp   -- 45
  · cb_k hp   -- 46
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 47
  · cv_k hp   -- 48
  · cb_k hp   -- 49
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 50
  · cv_k hp   -- 51
  · exact absurd hp (by have := hik.dead; omega)   -- 52
  · cv_k hp   -- 53
  · cv_k hp   -- 54
  · cv_k hp   -- 55
  · cv_k hp   -- 56
  · cv_k hp   -- 57
  · cv_k hp   -- 58
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cov_step_59_99 (hI : Inv s) (h : Cov s) (k : Fin n) (v : Nat)
    (hlo : 59 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 99) : Cov (step prog0 s k v) := by
  have hik := hI.cpu k
  pc_cases (s.cpu k).pc : 59 .. 99 with hp
  · omega
  · cb_k hp   -- 59
    · cv_fin hp
    · exact (hc (by simp)).elim
  · cv_k hp   -- 60
  · cb_k hp   -- 61
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 62
  · cv_k hp   -- 63
  · cb_k hp   -- 64
    · have h0 : (s.cpu k).l "o" = 0 := by simpa using hc
      cv_fin hp
    · have hne : (s.cpu k).l "o" ≠ 0 := by simpa using hc
      cv_fin hp
  · cb_k hp   -- 65
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 66
  · cv_k hp   -- 67
  · cv_k hp   -- 68
  · cv_k hp   -- 69
  · cv_k hp   -- 70
    · intro hq
      have ho := hk.oNone (by omega)
      have hx : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa [upd_apply, hp, ho] using hq
      simpa [upd_apply] using hk.own (Or.inr (Or.inl ⟨by omega, by omega, hx⟩))
  · exact absurd hp (by have := hik.dead; omega)   -- 71
  · cv_k hp   -- 72
  · cb_k hp   -- 73
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 74
  · cb_k hp   -- 75
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 76
  · cb_k hp   -- 77
    · have hlt : (s.cpu k).l "q" < (s.cpu k).l "p" := of_decide_eq_true hc
      cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 78
    · intro _
      have a := hk.qLt hp
      have b := hk.pLe (by omega)
      simp [upd_apply]
      omega
  · cv_k hp   -- 79
  · cv_k hp   -- 80
  · cv_k hp   -- 81
  · cv_k hp   -- 82
  · cv_k hp   -- 83
  · cv_k hp   -- 84
  · cv_k hp   -- 85
    · intro _; simp [upd_apply, hk.tsX (by omega)]
  · cb_k hp   -- 86
    · cv_fin hp
    · cv_fin hp
      · intro _
        have e := hk.tO (by omega)
        have hc' : (s.cpu k).l "i" ≠ 0 → (s.cpu k).l "i" = (s.cpu k).l "t" := by simpa using hc
        show (s.cpu k).l "i" = 0 ∨ (s.cpu k).l "i" = (s.cpu k).l "o"
        by_cases z : (s.cpu k).l "i" = 0
        · exact Or.inl z
        · exact Or.inr (by rw [hc' z, e])
  · cv_k hp   -- 87
  · cv_k hp   -- 88
  · exact absurd hp (by have := hik.dead; omega)   -- 89
  · cb_k hp   -- 90
    · cv_fin hp
      · intro _
        have e := hk.iRd (by omega)
        have h0 : (s.cpu k).l "i" = 0 := by simpa using hc
        show s.g "inh" ((s.cpu k).l "x") = 0
        omega
    · cv_fin hp
      · intro _
        have e := hk.iRd (by omega)
        have e2 := hk.iOk hp
        have h0 : (s.cpu k).l "i" ≠ 0 := by simpa using hc
        show s.g "inh" ((s.cpu k).l "x") = (s.cpu k).l "o"
        omega
  · cv_k hp   -- 91
  · have hk := h.cpu k   -- 92
    have hts := hk.tsX (by omega)
    have z := hk.none (by omega)
    step_simp hp prog0_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "x") (fun y => by simp [Store.set_def])
      (fun u => by simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_x (by omega)) ?_ (fun hw => by exfalso; unfold relWin tranWin at hw; omega) (fun t et ht => ?_)
    · cv_close hp
      · own_w hp
    · exact absurd et (by simp [Store.set_def, z]; exact fun e => ht e.symm)
  · have hk := h.cpu k   -- 93
    have hts := hk.tsX (by omega)
    have htO := hk.tO (by omega)
    have hpin := hI.pinned k (Or.inr ⟨by omega, by omega⟩) (hk.oPos (by omega))
    step_simp hp prog0_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "x") (fun y => by simp [Store.set_def])
      (fun u => by simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_x (by omega)) ?_ (fun hw => by exfalso; unfold relWin tranWin at hw; omega) (fun t et ht => ?_)
    · cv_close hp
      · intro _
        have e := hk.tepEq (by omega)
        simp [upd_apply, Store.set_def, hts, htO]
        omega
      · own_w hp
    · have e : t = (s.cpu k).l "o" := by rw [← et]; simp [Store.set_def, hts, htO]
      rw [e]
      exact Cand.keep hpin hI.ids k _ _ (fun y => by simp [Store.set_def])
        (fun u a _ => by simpa [Store.set_def] using a)
        (fun e3 _ _ => by exfalso; unfold relWin tranWin at e3; omega)
  · cv_k hp   -- 94
  · cv_k hp   -- 95
    · intro _; simp [upd_apply, hk.tsX (by omega)]
  · cb_k hp   -- 96
    · cv_fin hp
    · cv_fin hp
      · intro _
        have a := hk.mine (by omega)
        have b := hk.eRd (by omega)
        have hc' : ¬ (s.cpu k).l "p" < (s.cpu k).l "e" := fun hlt => hc (decide_eq_true hlt)
        exact ⟨a, by show s.g "tepri" ((s.cpu k).l "x") ≤ (s.cpu k).l "p"; omega⟩
  · cv_k hp   -- 97
  · have hk := h.cpu k   -- 98
    have hts := hk.tsX (by omega)
    have hm := hk.mine (by omega)
    step_simp hp prog0_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "x") (fun y => by simp [Store.set_def])
      (fun u => by simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_x (by omega)) ?_ (fun hw => by exfalso; unfold relWin tranWin at hw; omega) (fun t et ht => ?_)
    · cv_close hp
      · own_w hp
    · have e : s.g "inh" ((s.cpu k).l "x") = t := by rw [← et]; simp [Store.set_def]
      rw [← e]
      exact Cand.keep (h.lo _ (by rw [e]; exact ht)) hI.ids k _ _ (fun y => by simp [Store.set_def])
        (fun u a _ => by simpa [Store.set_def] using a)
        (fun e3 _ _ => by exfalso; unfold relWin tranWin at e3; omega)
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cov_step_99_140 (hI : Inv s) (h : Cov s) (k : Fin n) (v : Nat)
    (hlo : 99 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 140) : Cov (step prog0 s k v) := by
  have hik := hI.cpu k
  pc_cases (s.cpu k).pc : 99 .. 140 with hp
  · omega
  · cv_k hp   -- 99
    · intro _
      simpa [upd_apply] using And.intro (hk.mine (by omega)) (Nat.le_of_eq (hk.tepEq (by omega)))
  · cv_k hp   -- 100
  · cv_k hp   -- 101
  · cv_k hp   -- 102
  · cb_k hp   -- 103
    · cv_fin hp
    · have hne : (s.cpu k).l "ok" ≠ 0 := by simpa using hc
      cv_fin hp
      · intro _; exact hk.ok (by omega) hne
  · cv_k hp   -- 104
    · intro _; simp [upd_apply, hk.tsX (by omega)]
  · cb_k hp   -- 105
    · cv_fin hp
      · intro _
        have e := hk.iRd (by omega)
        have h0 : (s.cpu k).l "i" = 0 := by simpa using hc
        show s.g "inh" ((s.cpu k).l "x") = 0
        omega
    · cv_fin hp
  · cv_k hp   -- 106
  · exact absurd hp (by have := hik.dead; omega)   -- 107
  · cv_k hp   -- 108
    · intro _; simp [upd_apply, hk.tsX (by omega)]
  · have hk := h.cpu k   -- 109
    have hts := hk.tsX (by omega)
    have hid := hI.ids k
    step_simp hp prog0_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "x") (fun y => by simp [Store.set_def])
      (fun u => by simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_x (by omega)) ?_ (fun hw => by exfalso; unfold relWin tranWin at hw; omega) (fun t et ht => ?_)
    · cv_close hp
      · own_w hp
    · exact absurd et (by simp [Store.set_def, hts]; exact fun e => ht e.symm)
  · cv_k hp   -- 110
  · cv_k hp   -- 111
  · cv_k hp   -- 112
  · cv_k hp   -- 113
  · cv_k hp   -- 114
    · intro _; simp [upd_apply, hk.tsX (by omega)]
  · cb_k hp   -- 115
    · exfalso
      have e := hk.iRd (by omega)
      have z := hk.none (by omega)
      have hc' : (s.cpu k).l "i" ≠ 0 ∧ (s.cpu k).l "i" ≠ (s.cpu k).l "t" := by simpa using hc
      omega
    · cv_fin hp
  · exact ((h.cpu k).never (by omega)).elim   -- 116
  · exact ((h.cpu k).never (by omega)).elim   -- 117
  · exact absurd hp (by have := hik.dead; omega)   -- 118
  · cb_k hp   -- 119
    · cv_fin hp
    · exfalso
      have e := hk.iRd (by omega)
      have z := hk.none (by omega)
      have hc' : (s.cpu k).l "i" ≠ 0 := by simpa using hc
      omega
  · cv_k hp   -- 120
  · have hk := h.cpu k   -- 121
    have hts := hk.tsX (by omega)
    have z := hk.none (by omega)
    step_simp hp prog0_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "x") (fun y => by simp [Store.set_def])
      (fun u => by simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_x (by omega)) ?_ (fun hw => by exfalso; unfold relWin tranWin at hw; omega) (fun t et ht => ?_)
    · cv_close hp
      · own_w hp
    · exact absurd et (by simp [Store.set_def, z]; exact fun e => ht e.symm)
  · have hk := h.cpu k   -- 122
    have hts := hk.tsX (by omega)
    have htO := hk.tO (by omega)
    have hpin := hI.pinned k (Or.inr ⟨by omega, by omega⟩) (hk.oPos (by omega))
    step_simp hp prog0_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "x") (fun y => by simp [Store.set_def])
      (fun u => by simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_x (by omega)) ?_ (fun hw => by exfalso; unfold relWin tranWin at hw; omega) (fun t et ht => ?_)
    · cv_close hp
      · intro _
        have e := hk.tepEq (by omega)
        simp [upd_apply, Store.set_def, hts, htO]
        omega
      · own_w hp
    · have e : t = (s.cpu k).l "o" := by rw [← et]; simp [Store.set_def, hts, htO]
      rw [e]
      exact Cand.keep hpin hI.ids k _ _ (fun y => by simp [Store.set_def])
        (fun u a _ => by simpa [Store.set_def] using a)
        (fun e3 _ _ => by exfalso; unfold relWin tranWin at e3; omega)
  · cv_k hp   -- 123
  · exact ((h.cpu k).never (by omega)).elim   -- 124
  · exact ((h.cpu k).never (by omega)).elim   -- 125
  · exact ((h.cpu k).never (by omega)).elim   -- 126
  · exact ((h.cpu k).never (by omega)).elim   -- 127
  · exact ((h.cpu k).never (by omega)).elim   -- 128
  · exact ((h.cpu k).never (by omega)).elim   -- 129
  · cv_k hp   -- 130
  · cv_k hp   -- 131
  · cv_k hp   -- 132
  · cv_k hp   -- 133
    · intro _
      simpa [upd_apply] using hk.good (by omega)
    · intro _
      by_cases e : (s.cpu k).l "x" = (s.cpu k).l "l"
      · have a := hk.good (by omega)
        have o := hk.oPos (by omega)
        have ple := hk.pLe (by omega)
        rw [e] at a
        simpa [upd_apply] using
          (show s.g "inh" ((s.cpu k).l "l") ≠ 0 ∧ s.g "tepri" ((s.cpu k).l "l") ≤ (s.cpu k).l "r" from
            ⟨by rw [a.1]; exact o, by omega⟩)
      · simpa [upd_apply] using hk.own (Or.inr (Or.inl ⟨by omega, by omega, e⟩))
  · cb_k hp   -- 134
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 135
  · cv_k hp   -- 136
  · cv_k hp   -- 137
  · cv_k hp   -- 138
  · cb_k hp   -- 139
    · cv_fin hp
    · cv_fin hp
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cov_step_140_200 (hI : Inv s) (h : Cov s) (k : Fin n) (v : Nat)
    (hlo : 140 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 200) : Cov (step prog0 s k v) := by
  have hik := hI.cpu k
  pc_cases (s.cpu k).pc : 140 .. 200 with hp
  · omega
  · cv_k hp   -- 140
    · intro _
      simpa [upd_apply] using hk.own (Or.inl ⟨by omega, by omega⟩)
  · exact absurd hp (by have := hik.dead; omega)   -- 141
  · cv_k hp   -- 142
  · cv_k hp   -- 143
  · cv_k hp   -- 144
  · cv_k hp   -- 145
  · cb_k hp   -- 146
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 147
  · cv_k hp   -- 148
  · cv_k hp   -- 149
  · cv_k hp   -- 150
  · cb_k hp   -- 151
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 152
  · cv_k hp   -- 153
  · cv_k hp   -- 154
    · intro _
      simpa [upd_apply] using hk.own (Or.inl ⟨by omega, by omega⟩)
  · exact absurd hp (by have := hik.dead; omega)   -- 155
  · cv_k hp   -- 156
  · cb_k hp   -- 157
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 158
  · cv_k hp   -- 159
  · cv_k hp   -- 160
  · cv_k hp   -- 161
    · intro _
      simpa [upd_apply] using hk.own (Or.inl ⟨by omega, by omega⟩)
  · cv_k hp   -- 162
  · cv_k hp   -- 163
    · intro _
      have a := hik.xAbove (by omega)
      have b := hik.l2Above (by omega)
      have c := hik.l2Pos (by omega)
      simp [upd_apply]
      omega
  · cv_k hp   -- 164
    · intro _
      simpa [upd_apply] using hk.own (Or.inl ⟨by omega, by omega⟩)
  · cv_k hp   -- 165
  · cv_k hp   -- 166
  · cv_k hp   -- 167
  · cv_k hp   -- 168
  · cv_k hp   -- 169
  · cb_k hp   -- 170
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 171
  · cv_k hp   -- 172
  · cv_k hp   -- 173
  · have hk := h.cpu k   -- 174
    step_simp hp prog0_eq
    refine Cov.keep hI h k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y => by simp [Store.set_def]) (fun u a _ => by by_cases e : u = (s.cpu k).l "self" <;> simp [Store.set_def, e, a]) ?_ (by cw_c hp)
    cv_close hp
  · cv_k hp   -- 175
  · cv_k hp   -- 176
  · cv_k hp   -- 177
  · cv_k hp   -- 178
  · cb_k hp   -- 179
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 180
  · cv_k hp   -- 181
  · cv_k hp   -- 182
  · have hk := h.cpu k   -- 183
    have hr := hik.relL (by omega)
    have hto := hik.topOwned (by rw [← hr.1]; exact hr.2) (by omega)
    have hidk := hI.ids k
    step_simp hp prog0_eq
    refine h.owner k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun u => by simp [Store.set_def]) ?_
      (fun t b ht hb => by
        by_cases e : b = (s.cpu k).l "l"
        · right
          refine ⟨?_, by simp [upd_apply, e], by simp [relWin]⟩
          rw [← hb, e, hr.1, hto, hidk]
        · left; simp [Store.set_def, e, hb])
      (fun hw => by exfalso; unfold relWin tranWin at hw; omega)
    cv_close hp
  · cv_k hp   -- 184
  · cv_k hp   -- 185
  · cv_k hp   -- 186
  · cv_k hp   -- 187
  · cb_k hp   -- 188
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 189
  · cv_k hp   -- 190
  · cv_k hp   -- 191
  · cv_k hp   -- 192
  · cv_k hp   -- 193
  · cv_k hp   -- 194
    · intro _; simp [upd_apply, hk.tsL (by omega)]
  · cb_k hp   -- 195
    · have hit : (s.cpu k).l "i" ≠ (s.cpu k).l "t" := by simpa using hc
      have e1 := hk.iG (by omega)
      have e2 := hk.tSelf (by omega)
      have e3 := hik.self (by omega)
      have hnot : ¬ s.g "inh" ((s.cpu k).l "l") = k.val + 1 := by
        rw [← e1, ← hI.ids k, ← e3, ← e2]; exact hit
      cv_fin hp
    · have hit : (s.cpu k).l "i" = (s.cpu k).l "t" := by simpa using hc
      cv_fin hp
  · have hk := h.cpu k   -- 196
    have hnot : ¬ s.g "inh" ((s.cpu k).l "l") = k.val + 1 := by
      have := hk.gNot (Or.inr hp); rw [hik.self (by omega), hI.ids k] at this; exact this
    step_simp hp prog0_eq
    cv_fin hp
  · exact absurd hp (by have := hik.dead; omega)   -- 197
  · cv_k hp   -- 198
    · intro _; simp [upd_apply, hk.tsL (by omega)]
  · have hk := h.cpu k   -- 199
    have hts := hk.tsL (by omega)
    have hid := hI.ids k
    step_simp hp prog0_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "l") (fun y => by simp [Store.set_def])
      (fun u => by simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_rel (by omega)) ?_ (fun _ => Or.inl rfl) (fun t et ht => ?_)
    · cv_close hp
    · exact absurd et (by simp [Store.set_def, hts]; exact fun e => ht e.symm)
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cov_step_200_259 (hI : Inv s) (h : Cov s) (k : Fin n) (v : Nat)
    (hlo : 200 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 259) : Cov (step prog0 s k v) := by
  have hik := hI.cpu k
  pc_cases (s.cpu k).pc : 200 .. 259 with hp
  · omega
  · cv_k hp   -- 200
  · cv_k hp   -- 201
  · cv_k hp   -- 202
  · cv_k hp   -- 203
  · cv_k hp   -- 204
  · cb_k hp   -- 205
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 206
  · cb_k hp   -- 207
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 208
  · cb_k hp   -- 209
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 210
  · cv_k hp   -- 211
  · cv_k hp   -- 212
  · cv_k hp   -- 213
  · cv_k hp   -- 214
  · cv_k hp   -- 215
  · cb_k hp   -- 216
    · cv_fin hp
    · cv_fin hp
  · have hk := h.cpu k   -- 217
    step_simp hp prog0_eq
    refine Cov.keep hI h k _ _ (by funext y; simp [Store.set_def]) (by funext y; simp [Store.set_def])
      (fun y => by simp [Store.set_def]) (fun u a _ => by by_cases e : u = (s.cpu k).l "wk" <;> simp [Store.set_def, e, a]) ?_ (by cw_c hp)
    cv_close hp
  · cv_k hp   -- 218
  · cb_k hp   -- 219
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 220
  · cv_k hp   -- 221
  · cb_k hp   -- 222
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 223
  · cb_k hp   -- 224
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 225
  · cb_k hp   -- 226
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 227
  · cv_k hp   -- 228
  · cv_k hp   -- 229
  · cv_k hp   -- 230
  · cv_k hp   -- 231
  · cb_k hp   -- 232
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 233
  · cv_k hp   -- 234
    · intro _; simp [upd_apply, hk.tsL (by omega)]
  · cb_k hp   -- 235
    · cv_fin hp
    · cv_fin hp
      · intro _
        have e := hk.tWk (by omega)
        have hc' : (s.cpu k).l "i" ≠ 0 → (s.cpu k).l "i" = (s.cpu k).l "t" := by simpa using hc
        show (s.cpu k).l "i" = 0 ∨ (s.cpu k).l "i" = (s.cpu k).l "wk"
        by_cases z : (s.cpu k).l "i" = 0
        · exact Or.inl z
        · exact Or.inr (by rw [hc' z, e])
  · cv_k hp   -- 236
  · cv_k hp   -- 237
  · exact absurd hp (by have := hik.dead; omega)   -- 238
  · cb_k hp   -- 239
    · cv_fin hp
      · intro _
        have e := hk.iR (by omega)
        have h0 : (s.cpu k).l "i" = 0 := by simpa using hc
        show s.g "inh" ((s.cpu k).l "l") = 0
        omega
    · cv_fin hp
      · intro _
        have e := hk.iR (by omega)
        have e2 := hk.iOkR hp
        have h0 : (s.cpu k).l "i" ≠ 0 := by simpa using hc
        show s.g "inh" ((s.cpu k).l "l") = (s.cpu k).l "wk"
        omega
  · cv_k hp   -- 240
  · have hk := h.cpu k   -- 241
    have hts := hk.tsL (by omega)
    have z := hk.noneR (by omega)
    step_simp hp prog0_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "l") (fun y => by simp [Store.set_def])
      (fun u => by simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_rel (by omega)) ?_ (fun hw => by exfalso; unfold relWin tranWin at hw; omega) (fun t et ht => ?_)
    · cv_close hp
    · exact absurd et (by simp [Store.set_def, z]; exact fun e => ht e.symm)
  · have hk := h.cpu k   -- 242
    have hts := hk.tsL (by omega)
    have htw := hk.tWk (by omega)
    have hpop := hI.popped k (by omega)
    step_simp hp prog0_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "l") (fun y => by simp [Store.set_def])
      (fun u => by simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_rel (by omega)) ?_ (fun hw => by exfalso; unfold relWin tranWin at hw; omega) (fun t et ht => ?_)
    · cv_close hp
    · have e : t = (s.cpu k).l "wk" := by rw [← et]; simp [Store.set_def, hts, htw]
      rw [e]
      obtain ⟨k2, e1, p1, p2, el, eon, _⟩ := hpop (by rw [← e]; exact ht)
      have hcand : Cand s ((s.cpu k).l "wk") ((s.cpu k).l "l") :=
        Or.inr ⟨k2, e1, el, Or.inr (Or.inl ⟨p1, by omega, by rw [hI.ids k2, e1]; exact eon⟩)⟩
      exact Cand.keep hcand hI.ids k _ _ (fun y => by simp [Store.set_def])
        (fun u a _ => by simpa [Store.set_def] using a)
        (fun e3 _ _ => by exfalso; unfold relWin tranWin at e3; omega)
  · cv_k hp   -- 243
  · cv_k hp   -- 244
    · intro _; simp [upd_apply, hk.tsL (by omega)]
  · cb_k hp   -- 245
    · cv_fin hp
    · cv_fin hp
  · cv_k hp   -- 246
  · have hk := h.cpu k   -- 247
    have hts := hk.tsL (by omega)
    have hm := hk.mineR (by omega)
    step_simp hp prog0_eq
    refine Cov.write hI h k _ _ ((s.cpu k).l "l") (fun y => by simp [Store.set_def])
      (fun u => by simp [Store.set_def])
      (fun y hy => by simp [Store.set_def, hts, hy]) (fun y hy => by simp [Store.set_def, hts, hy])
      (holds_rel (by omega)) ?_ (fun hw => by exfalso; unfold relWin tranWin at hw; omega) (fun t et ht => ?_)
    · cv_close hp
    · have e : s.g "inh" ((s.cpu k).l "l") = t := by rw [← et]; simp [Store.set_def]
      rw [← e]
      exact Cand.keep (h.lo _ (by rw [e]; exact ht)) hI.ids k _ _ (fun y => by simp [Store.set_def])
        (fun u a _ => by simpa [Store.set_def] using a)
        (fun e3 _ _ => by exfalso; unfold relWin tranWin at e3; omega)
  · cv_k hp   -- 248
  · cv_k hp   -- 249
  · cv_k hp   -- 250
  · cv_k hp   -- 251
  · cv_k hp   -- 252
  · have hk := h.cpu k   -- 253
    step_simp hp prog0_eq
    by_cases hb : s.g "state" ((s.cpu k).l "wk") = 0 <;> simp only [hb, ↓reduceIte] <;> cv_fin hp
  · cv_k hp   -- 254
  · cv_k hp   -- 255
  · cv_k hp   -- 256
  · cv_k hp   -- 257
  · cv_k hp   -- 258
  · omega

/-! ## Every reachable state -/

theorem cov_init : Cov (init n) :=
  ⟨fun c => by constructor <;> simp [init], fun b hb => absurd rfl hb⟩

theorem cov_step (hI : Inv s) (h : Cov s) (k : Fin n) (v : Nat) : Cov (step prog0 s k v) := by
  have hmax := (hI.cpu k).pcMax
  by_cases h1 : (s.cpu k).pc < 59
  · exact cov_step_0_59 hI h k v (by omega) h1
  by_cases h2 : (s.cpu k).pc < 99
  · exact cov_step_59_99 hI h k v (by omega) h2
  by_cases h3 : (s.cpu k).pc < 140
  · exact cov_step_99_140 hI h k v (by omega) h3
  by_cases h4 : (s.cpu k).pc < 200
  · exact cov_step_140_200 hI h k v (by omega) h4
  · exact cov_step_200_259 hI h k v (by omega) (by omega)

/-- The two invariants, of every reachable state: each step of one
uses the other's state before the step. -/
theorem reach (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) : Inv s ∧ Cov s :=
  Reach.inv (P := fun s => Inv s ∧ Cov s) ⟨inv_init hn, cov_init⟩
    (fun _ i v hP => ⟨inv_step hP.1 hP.2.lo i v, cov_step hP.1 hP.2 i v⟩) h

theorem inv_reach (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) : Inv s := (reach hn h).1
theorem cov_reach (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) : Cov s := (reach hn h).2

/-! ## The theorems -/

/-- **No deadlock by the ranks.** A CPU waits for a chain lock only
while every chain lock it holds has a lower index. -/
theorem lock_order (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) : LockOrder s := by
  intro c hw b hb
  have hc := (inv_reach hn h).cpu c
  unfold waiting at hw
  unfold Holds outer rel hopNew hopOld at hb
  rcases hw with hw | hw | hw
  · omega
  · have h1 := hc.xAbove (by omega)
    have h2 := hc.l2Above (by omega)
    have h3 := hc.l2Pos (by omega)
    have h4 := hc.chHop (by omega)
    omega
  · omega

/-- **Two chains at most.** A CPU holding two chain locks holds its
own lock's as the lower. -/
theorem two_chains (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) : TwoChains s := by
  intro c b b' hb hb' hlt
  have hc := (inv_reach hn h).cpu c
  unfold Holds outer rel hopNew hopOld at hb hb'
  unfold outer
  by_cases hx : 59 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 164
  · have h1 := hc.xAbove hx
    by_cases hl : 134 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 163
    · have h2 := hc.l2Above hl
      by_cases hq : 142 ≤ (s.cpu c).pc
      · have h3 := hc.l2Pos ⟨hq, hl.2⟩
        omega
      · omega
    · omega
  · omega

/-- **The walk ends.** A walk stands at a lock at or above its own
and at most the last, and each hop moves it strictly up. -/
theorem hop_bound (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) : HopBound s :=
  fun c hc => ((inv_reach hn h).cpu c).xAbove hc

/-- **One holder to a chain.** -/
theorem chain_exclusive (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (c c' : Fin n) (b : Nat)
    (hb : Holds (s.cpu c) b) (hb' : Holds (s.cpu c') b) : c = c' :=
  (inv_reach hn h).chains.one c c' b hb hb'

/-- **A wake finds its thread asleep.** The thread a release wakes
is in its sleep loop on the releaser's lock, and BLOCKED. -/
theorem wake_finds_blocked (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) :
    WakeFindsBlocked s := fun c hp hwk => by
  obtain ⟨_, _, _, _, _, _, est⟩ := (inv_reach hn h).popped c (by omega) hwk
  exact est

/-- **What a hop leaves.** When the walk has done with lend_inherit at
the lock `x` it stands at, and for as long as it holds that lock's
chain, the lock's turnstile lends to the thread `o` the walk read
(the owner, or at a free lock the inheritor), at a level at least as
good as the level `p` the walk carries. -/
theorem hop_lends (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (c : Fin n)
    (hp : (s.cpu c).pc = 133 ∨
      (134 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 136 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l")) :
    s.g "inh" ((s.cpu c).l "x") = (s.cpu c).l "o" ∧ (s.cpu c).l "o" ≠ 0 ∧
      s.g "tepri" ((s.cpu c).l "x") ≤ (s.cpu c).l "p" := by
  have hc := (cov_reach hn h).cpu c
  have a := hc.good (by omega)
  exact ⟨a.1, hc.oPos (by omega), a.2⟩

/-- **One refusal to a hop.** After lend_waive the turnstile lends to
nobody, so the second lend_inherit is never refused. -/
theorem second_inherit_accepts (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (c : Fin n) :
    ¬ ((116 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 118) ∨ (124 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 129)) :=
  ((cov_reach hn h).cpu c).never

/-- **The caller's lock stays lent.** From the first hop's
lend_inherit to the caller's serve of its chain lock before it
sleeps, its own lock's turnstile lends to some thread at a level at
least as good as the caller's own (`r`, what lend_epri returned);
but for a walk that found its lock free and lent to nobody. -/
theorem own_lent (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) (c : Fin n)
    (hp : (134 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 164) ∨
      (59 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 133 ∧ (s.cpu c).l "x" ≠ (s.cpu c).l "l") ∨
      (165 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 167 ∧
        ((s.cpu c).l "x" ≠ (s.cpu c).l "l" ∨ (s.cpu c).l "o" ≠ 0))) :
    s.g "inh" ((s.cpu c).l "l") ≠ 0 ∧ s.g "tepri" ((s.cpu c).l "l") ≤ (s.cpu c).l "r" :=
  ((cov_reach hn h).cpu c).own hp

/-- **A turnstile lends to a candidate of its lock**: the owner, a
releaser that has cleared the owner word and not yet given the loan
back, or a thread in transit, popped by a release and not yet owner
nor enrolled again and through its own lend_return. -/
theorem lends_to_cand (hn : n ≤ NTHREADS) (h : Reach prog0 (init n) s) : LendsCand s :=
  (cov_reach hn h).lo

/-! ## Under x86-TSO -/

theorem lock_order_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog0 (initT n) T) :
    LockOrder T.toSC :=
  lock_order hn (ReachT_storeFree prog0_storeFree h).1

theorem hop_bound_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog0 (initT n) T) :
    HopBound T.toSC :=
  hop_bound hn (ReachT_storeFree prog0_storeFree h).1

theorem wake_finds_blocked_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog0 (initT n) T) :
    WakeFindsBlocked T.toSC :=
  wake_finds_blocked hn (ReachT_storeFree prog0_storeFree h).1

theorem lends_to_cand_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog0 (initT n) T) :
    LendsCand T.toSC :=
  lends_to_cand hn (ReachT_storeFree prog0_storeFree h).1

/-- info: 'Concurrency.LendWalk2.Base.lock_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_order
/-- info: 'Concurrency.LendWalk2.Base.two_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_chains
/-- info: 'Concurrency.LendWalk2.Base.hop_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_bound
/-- info: 'Concurrency.LendWalk2.Base.chain_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_exclusive
/-- info: 'Concurrency.LendWalk2.Base.wake_finds_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_finds_blocked
/-- info: 'Concurrency.LendWalk2.Base.hop_lends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_lends
/-- info: 'Concurrency.LendWalk2.Base.second_inherit_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms second_inherit_accepts
/-- info: 'Concurrency.LendWalk2.Base.own_lent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_lent
/-- info: 'Concurrency.LendWalk2.Base.lends_to_cand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_to_cand
/-- info: 'Concurrency.LendWalk2.Base.lock_order_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_order_tso
/-- info: 'Concurrency.LendWalk2.Base.hop_bound_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_bound_tso
/-- info: 'Concurrency.LendWalk2.Base.wake_finds_blocked_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_finds_blocked_tso
/-- info: 'Concurrency.LendWalk2.Base.lends_to_cand_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lends_to_cand_tso

/-- The cover across the walk's end at the count's comparison
(lend_walk2.lean's `leave`). -/
theorem cov_leave (hI : Inv s) (h : Cov s) (k : Fin n) (hp : (s.cpu k).pc = 151) :
    Cov (leave s k) := by
  have hk := h.cpu k
  unfold leave
  cv_fin hp

/-- info: 'Concurrency.LendWalk2.Base.cov_leave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cov_leave

end Concurrency.LendWalk2.Base
